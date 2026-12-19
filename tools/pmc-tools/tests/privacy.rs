//! `pmc-tools privacy-check`. What each rule catches is assembled from pieces, so that this file
//! passes the check itself.

mod common;

use common::{git, repository, write};
use pmc_tools::privacy::{Checker, Private};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

const PATTERNS: &str = r#"{"words": ["Zorb"], "phrases": ["blue (house)"], "except": {"Zorb": ["docs/*.md", "x[0-9]?"], "blue (house)": ["*"]}}"#;

fn findings(check: impl FnOnce(&mut Checker)) -> Vec<String> {
    let mut checker = Checker::new(Private::parse(PATTERNS).unwrap());
    check(&mut checker);
    checker.findings.into_iter().collect()
}

/// The rule of each finding in `text`, the pieces joined.
fn rules(text: &[&str]) -> Vec<String> {
    findings(|c| c.text("t", &text.concat(), None)).iter().map(|f| f.strip_prefix("t: rule ").unwrap().split(": ").next().unwrap().to_string()).collect()
}

#[test]
fn every_rule_catches_its_kind() {
    for (rule, text) in [
        ("1 personal path", ["/home/", "someone/x"].as_slice()),
        ("1 personal path", &["/Users/", "Someone/x"]),
        ("1 personal path", &["C:", "\\Users\\x"]),
        ("1 personal path", &["~", "/.cache/x"]),
        ("2 private name", &["myZorbBox"]),
        ("2 private name", &["ZORBServer2"]),
        ("3 tailscale", &["100.", "101.1.2"]),
        ("3 tailscale", &["box.TS", ".net"]),
        ("4 agent or thread id", &["mcp:", "launch:0123abcd"]),
        ("4 agent or thread id", &["Claude-", "Session: x"]),
        ("5 brief or transcript", &["delegaciones", "-1.json"]),
        ("6 email", &["a.b", "@example.org"]),
        ("7 credential", &["gh", "p_", &"a1B2".repeat(9)]),
        ("7 credential", &["-----BEGIN ", "PRIVATE KEY-----"]),
        ("7 credential", &["api_k", "ey = 'a1b2c3d4e5f6g7h8i9j0'"]),
        ("9 home or own hardware", &["32 GB", " of RAM"]),
        ("10 DNI or NIE", &["1234567", "8Z"]),
        ("10 DNI or NIE", &["X123", "4567L"]),
        ("10 IBAN", &["ES91 2100 ", "0418 4502 0005 1332"]),
        ("10 phone", &["+34 ", "612 345 678"]),
    ] {
        assert_eq!(rules(text), [rule], "{text:?}");
    }
}

#[test]
fn what_only_resembles_a_rule_passes() {
    for text in [
        ["/home/", "x"].as_slice(),
        &["1.100.", "101.1.2"],
        &["100.", "101.1.2.3"],
        &["100.", "128.1.2"],
        &["Zorbing zorbs"],
        &["noreply", "@anthropic.com"],
        &["key = ", "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"],
        &["1234567", "8A"],
        &["ES92 2100 ", "0418 4502 0005 1332"],
        &["+34 ", "612 345 6789"],
    ] {
        assert_eq!(rules(text), [""; 0], "{text:?}");
    }
}

#[test]
fn a_finding_quotes_what_it_found_and_shows_the_text_around_it() {
    let path = ["/home/", "someone/"].concat();
    let text = format!("{}\né {path}'x\n{}", "a".repeat(50), "b".repeat(50));
    let want = format!("t: rule 1 personal path: \"{path}\" in …{} é {path}'x {}…", "a".repeat(37), "b".repeat(37));
    assert_eq!(findings(|c| c.text("t", &text, None)), [want]);
}

#[test]
fn exceptions_and_test_material_go_by_path() {
    let names = |path| findings(|c| c.text("t", "the Zorb in a BLUE (HOUSE)", path)).len();
    assert_eq!([names(None), names(Some("docs/a/b.md")), names(Some("x7y")), names(Some("xay"))], [2, 0, 0, 1]);
    let secret = ["k: x, op", "c: 'e8ed289deba952e4283b54e88e6183ca'"].concat();
    let secrets = |path: &str| findings(|c| c.text("t", &secret, Some(path))).len();
    assert_eq!([secrets("src/x"), secrets("test-vectors/a/b"), secrets("e2e/edge.toml")], [1, 0, 0]);
    let pem = ["-----BEGIN ", "PRIVATE KEY-----"].concat();
    let keys = |path: &str| findings(|c| c.text("t", &pem, Some(path))).len();
    assert_eq!([keys("test-vectors/x.key"), keys("test-vectors/capture/setup/hnet/curve25519-1.key")], [1, 0]);
}

fn gzip(data: &[u8]) -> Vec<u8> {
    let mut out = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::default());
    out.write_all(data).unwrap();
    out.finish().unwrap()
}

fn bzip2(data: &[u8]) -> Vec<u8> {
    let mut out = bzip2::write::BzEncoder::new(Vec::new(), bzip2::Compression::default());
    out.write_all(data).unwrap();
    out.finish().unwrap()
}

fn zipped(name: &str, data: &[u8]) -> Vec<u8> {
    let mut out = zip::ZipWriter::new(std::io::Cursor::new(Vec::new()));
    out.start_file(name, zip::write::SimpleFileOptions::default()).unwrap();
    out.write_all(data).unwrap();
    out.finish().unwrap().into_inner()
}

/// The places findings are in and their rules, without the binary rule's.
fn places(data: &[u8]) -> Vec<String> {
    let all = findings(|c| c.blob("f", data, "f"));
    all.iter().filter(|f| !f.ends_with("is not in BINARIES")).map(|f| f.split(": ").take(2).collect::<Vec<_>>().join(": ")).collect()
}

#[test]
fn archives_and_base64_are_opened_four_levels_down() {
    use base64::Engine;
    let leak = ["see /home/", "someone/secrets and more text to fill a line of base64"].concat();
    let leak = leak.as_bytes();
    let base64 = |data: &[u8]| base64::engine::general_purpose::STANDARD.encode(data).into_bytes();
    assert_eq!(places(&gzip(leak)), ["f!gzip: rule 1 personal path"]);
    assert_eq!(places(&[gzip(b"first"), vec![0; 3], gzip(leak), vec![0]].concat()), ["f!gzip: rule 1 personal path"]);
    assert_eq!(places(&[bzip2(b"first"), vec![0; 3], bzip2(leak), vec![0]].concat()), ["f!bzip2: rule 1 personal path"]);
    assert_eq!(places(&zipped("in/ner.txt", leak)), ["f!in/ner.txt: rule 1 personal path"]);
    assert_eq!(places(&base64(leak)), ["f!base64: rule 1 personal path"]);
    let nested = |n: usize| (0..n).fold(leak.to_vec(), |data, _| gzip(&data));
    assert_eq!(places(&nested(4)), ["f!gzip!gzip!gzip!gzip: rule 1 personal path"]);
    assert_eq!(places(&nested(5)), [""; 0]);
}

#[test]
fn an_archive_it_cannot_read_is_a_finding() {
    let reasons = |data: &[u8]| {
        let all = findings(|c| c.blob("f", data, "f"));
        all.iter().filter_map(|f| f.strip_prefix("f: rule 11 binary: ")).filter(|f| f.contains("archive")).map(String::from).collect::<Vec<_>>()
    };
    let (gz, bz) = (gzip(b"some text"), bzip2(b"some text"));
    let broken: [&[u8]; 5] = [&gz[..gz.len() - 5], &bz[..bz.len() - 5], b"BZhello world, not bzip2 at all", b"\xfd7zXZ\0\0\0\0\0\0\0\0\0\0\0", b"PK\x03\x04 and nothing more"];
    for data in broken {
        assert!(matches!(reasons(data).as_slice(), [one] if one.starts_with("unreadable archive (")), "{data:?}: {:?}", reasons(data));
    }
    assert_eq!(reasons(&[&bz[..], b"\0\0junk"].concat()), ["unreadable archive (4 bytes after the last stream)"]);
    assert_eq!(reasons(b"(\xb5/\xfd"), ["zstd or 7z archive, not inspected"]);
}

#[test]
fn an_xz_stream_wanting_more_memory_than_the_cap_is_refused_before_it_is_decoded() {
    let crc = |bytes: &[u8]| {
        let mut crc = flate2::Crc::new();
        crc.update(bytes);
        crc.sum().to_le_bytes()
    };
    let flags = [0, 1];
    let block = [2, 0, 0x21, 1, 30, 0, 0, 0];
    let xz = [&b"\xfd7zXZ\0"[..], &flags, &crc(&flags), &block, &crc(&block)].concat();
    let found = findings(|c| c.blob("f", &xz, "f"));
    assert!(found.iter().any(|f| f.contains("unreadable archive") && f.contains("memory")), "an LZMA2 block of 128 MiB of dictionary: {found:?}");
}

fn block(kind: u32, body: &[u8]) -> Vec<u8> {
    let length = (12 + body.len() as u32).to_le_bytes();
    [&kind.to_le_bytes()[..], &length, body, &length].concat()
}

fn option(code: u16, value: &[u8]) -> Vec<u8> {
    let padding = vec![0; value.len().next_multiple_of(4) - value.len()];
    [&code.to_le_bytes()[..], &(value.len() as u16).to_le_bytes(), value, &padding].concat()
}

fn packet(data: &[u8], options: &[u8]) -> Vec<u8> {
    let size = (data.len() as u32).to_le_bytes();
    let padding = vec![0; data.len().next_multiple_of(4) - data.len()];
    block(6, &[&[0; 12][..], &size, &size, data, &padding, options].concat())
}

/// An Ethernet frame of this type with the two addresses where IPv4 has them.
fn frame(ethertype: &[u8], from: [u8; 4], to: [u8; 4]) -> Vec<u8> {
    [&[0; 12][..], ethertype, &[0; 12], &from, &to].concat()
}

#[test]
fn a_capture_holds_only_the_test_bench() {
    let path = "test-vectors/capture/x.pcapng";
    let capture = |blocks: &[Vec<u8>]| findings(|c| c.blob(path, &blocks.concat(), "x")).iter().map(|f| f.strip_prefix("x: rule 11 capture: ").unwrap_or(f).to_string()).collect::<Vec<_>>();
    let section = |options: Vec<u8>| block(0x0a0d0d0a, &[vec![0; 16], options].concat());
    let interface = |link: u8, options: Vec<u8>| block(1, &[vec![link, 0, 0, 0, 0, 0, 0, 0], options].concat());
    let (bench, outside) = ([10, 33, 0, 11], [192, 168, 1, 1]);
    let good = [section(option(4, b"Dumpcap")), interface(1, option(2, b"br-5gcap")), packet(&frame(&[8, 0], bench, [10, 45, 0, 2]), &[]), packet(&frame(&[8, 6], outside, outside), &[]), block(5, &[0; 12])];
    assert_eq!(capture(&good), [""; 0]);
    assert_eq!(capture(&[section([option(3, b"Linux 6"), option(0, b""), option(2, b"x")].concat())]), ["OS option \"Linux 6\""]);
    assert_eq!(capture(&[interface(1, option(15, b"it's"))]), ["hardware option \"it's\""]);
    assert_eq!(capture(&[good[1].clone(), packet(&frame(&[8, 0], bench, outside), &option(1, b"hi"))]), ["address 192.168.1.1 outside the test bench", "comment option \"hi\""]);
    assert_eq!(capture(&[good[1].clone(), packet(&frame(&[0x81, 0, 0, 1, 0x86, 0xdd], bench, bench), &[])]), ["ethertype 0x86dd not allowed"]);
    assert_eq!(capture(&[good[1].clone(), packet(&[0; 13], &[])]), ["truncated packet at 32"]);
    assert_eq!(capture(&[interface(113, vec![]), packet(&[0; 40], &[])]), ["link type 113 not allowed"]);
    assert_eq!(capture(&[packet(&[0; 40], &[])]), ["link type -1 not allowed"]);
    assert_eq!(capture(&[good[1].clone(), block(10, b""), good[1][..16].to_vec()]), ["block type 0xa not allowed", "malformed block at 44"]);
    assert_eq!(findings(|c| c.blob("other.pcapng", &good.concat(), "x")), ["x: rule 11 binary: other.pcapng is not in BINARIES"]);
}

/// The check run in `repo`: its exit code and what it printed on standard error.
fn check(repo: &Path, args: &[&str], pushed: &str) -> (Option<i32>, String) {
    let patterns = repo.join(".git/patterns.json");
    std::fs::write(&patterns, PATTERNS).unwrap();
    let mut child = Command::new(env!("CARGO_BIN_EXE_pmc-tools"))
        .current_dir(repo)
        .arg("privacy-check")
        .args(args)
        .env("PMC_PRIVACY_PATTERNS", &patterns)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(pushed.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    (out.status.code(), String::from_utf8(out.stderr).unwrap())
}

fn commit(repo: &Path, path: &str, content: &str, message: &str) -> String {
    write(repo, path, content);
    git(repo, &["add", "-A"]);
    git(repo, &["commit", "-qm", message]);
    git(repo, &["rev-parse", "HEAD"])
}

#[test]
fn a_push_is_checked_for_what_it_adds_only() {
    let repo = repository("privacy-push");
    let zero = "0".repeat(40);
    let first = commit(&repo, "a", &["/home/", "someone/"].concat(), "published already");
    git(&repo, &["update-ref", "refs/remotes/origin/main", &first]);
    let second = commit(&repo, "dir/b", "clean", "clean");
    let push = |local: &str, remote: &str| check(&repo, &["origin", "url"], &format!("refs/heads/x {local} refs/heads/x {remote}\n"));
    assert_eq!(push(&second, &first), (Some(0), String::new()));
    assert_eq!(push(&second, &zero), (Some(0), String::new()));
    assert_eq!(push(&zero, &first), (Some(0), String::new()), "a deletion");
    let third = commit(&repo, "dir/c", "the Zorb", "by Zorb");
    let blob = git(&repo, &["rev-parse", "HEAD:dir/c"]);
    let report = format!(
        "dir/c ({}): rule 2 private name: \"Zorb\" in …the Zorb…\ncommit {} message: rule 2 private name: \"Zorb\" in …by Zorb …\n\nprivacy-check: 2 findings; nothing was pushed. See AGENTS.md § Publishing.\n",
        &blob[..10],
        &third[..10]
    );
    assert_eq!(push(&third, &first), (Some(1), report.clone()));
    assert_eq!(push(&third, &"1".repeat(40)), (Some(1), report), "a remote tip this clone lacks");
    assert_eq!(check(&repo, &["origin"], "not a ref line").0, Some(1));
}

#[test]
fn all_reads_every_commit_and_ref() {
    let repo = repository("privacy-all");
    let id = commit(&repo, "notes.jsonl", "", "fine");
    git(&repo, &["branch", "zorb"]);
    git(&repo, &["-c", "user.name=x", "commit", "-q", "--amend", "--no-edit", "--author", "Someone <noreply@anthropic.com>"]);
    let amended = git(&repo, &["rev-parse", "HEAD"]);
    let (code, report) = check(&repo, &["--all"], "");
    let lines: Vec<&str> = report.lines().collect();
    let blob = git(&repo, &["rev-parse", "HEAD:notes.jsonl"]);
    assert_eq!(code, Some(1), "{id}");
    assert_eq!(
        lines,
        [
            &format!("notes.jsonl ({}): rule 5 brief or transcript: path notes.jsonl", &blob[..10]),
            &format!("commit {}: rule 6 identity: Someone <noreply@anthropic.com>", &amended[..10]),
            "ref refs/heads/zorb: rule 2 private name: \"zorb\" in …refs/heads/zorb…",
            "",
            "privacy-check: 3 findings; nothing was pushed. See AGENTS.md § Publishing."
        ]
    );
}

#[test]
fn without_arguments_it_explains_itself_and_fails() {
    assert_eq!(check(&repository("privacy-usage"), &[], "").0, Some(2));
}

#[test]
fn a_malformed_glob_in_the_pattern_file_is_an_error_not_a_panic() {
    assert!(Private::parse(r#"{"words": ["x"], "except": {"x": ["[z-a]"]}}"#).is_err());
}
