//! Blocks a push that would publish personal or orchestration data.
//!
//! With a remote's name it is the pre-push hook, the ref lines on its standard input; with
//! `--all` it reads every object, message and ref in the repository. It looks at new blobs (also
//! inside gzip, bzip2, xz, ZIP and base64), their paths, commit messages, author and committer,
//! and ref names. The rules here are generic. Literal private names (machines, users, known ids)
//! come from a pattern file outside the repo, read when it exists; its path is
//! $PMC_PRIVACY_PATTERNS or ~/.config/proven-mobile-core/privacy-patterns.json:
//!
//! ```text
//! {"words": [...],     whole tokens, also inside camelCase identifiers
//!  "phrases": [...],   case-insensitive text
//!  "except": {"<phrase or word>": ["<path glob>", ...]}}
//! ```

use crate::pcapng::{blocks, u16_at, Packet, ETHERNET, INTERFACE, PACKET, SECTION, STATISTICS};
use crate::pyfmt::{bytes_repr, str_repr};
use crate::repo::{git, Objects};
use crate::rx;
use base64::alphabet::STANDARD;
use base64::engine::general_purpose::{GeneralPurpose, GeneralPurposeConfig};
use base64::Engine;
use indexmap::{IndexMap, IndexSet};
use regex::{bytes, Match, Regex};
use serde_json::Value;
use std::collections::HashMap;
use std::io::{BufRead, Cursor, Read};
use std::net::Ipv4Addr;
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::LazyLock;

type Result<T> = std::result::Result<T, String>;

const NO_COMMIT: &str = "0000000000000000000000000000000000000000";
const IDENTITIES: [&str; 2] = ["Elies <68759092+eliesgalvira@users.noreply.github.com>", "Claude <noreply@anthropic.com>"];
const EMAILS: [&str; 3] = ["68759092+eliesgalvira@users.noreply.github.com", "noreply@anthropic.com", "verylongusername1@3gpp.com"];
/// The first commits each 2026-11-16 history rewrite changed, for session trailers and for the
/// LICENSE; nothing that contains them goes back up.
const OLD_HISTORY: [&str; 3] = ["ac754fd424d255827ccf5049d2ffe2de4c29a4df", "faa0aa210d454a8cf7a82156f9b0626ac7fdeb23", "dc4fb46b723687c3c68af1460119c6cf27c662ae"];
const BINARIES: [&str; 1] = ["test-vectors/capture/*.pcapng"];
/// The test bench's networks, as address and prefix length.
const CAPTURE_NETS: [(Ipv4Addr, u32); 3] = [(Ipv4Addr::new(10, 33, 0, 0), 24), (Ipv4Addr::new(10, 45, 0, 0), 16), (Ipv4Addr::new(127, 0, 0, 0), 8)];
/// The test bench's own key material, published with it so the captures can be reproduced
/// (test-vectors/capture/NOTES.md).
const KEY_FILES: [&str; 1] = ["test-vectors/capture/setup/hnet/curve25519-1.key"];
const TEST_SECRETS: [&str; 3] = ["test-vectors/*", "e2e/edge.toml", "edge/config.example.toml"];
const BRIEF_PATHS: [&str; 2] = ["*ENCARGO*", "*.jsonl"];

/// The generic rules. Literals carry a [x] class so that this file passes its own check.
static RULES: LazyLock<[(&str, Regex); 6]> = LazyLock::new(|| {
    [
        ("1 personal path", rule(r"/home/[a-z_][a-z0-9_.-]*/|/Users/[A-Za-z][^/\s]*/|file:///hom[e]/|[A-Za-z]:\\Users\\|~/(?:Repos|Documents|Sandbox|\.cache|\.agents|\.claude|\.t3)\b")),
        ("3 tailscale", rule(r"(?i)100\.(?:6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.\d{1,3}\.\d{1,3}|\.ts\.net\b")),
        ("4 agent or thread id", rule(r"(?i)\bmcp:(?:launch:)?[0-9a-f]{8}|t3cod[e]://|t3-threa[d]://|T3 Code threa[d]|Claude-Sessio[n]:|claude\.ai/code/session_")),
        ("5 brief or transcript", rule(r"(?i)Encargo de Elie[s]|Elies, litera[l]|\.cache/coordinado[r]|delegaciones[\w-]*\.json")),
        ("7 credential", rule(r"\bgh[pousr]_[A-Za-z0-9]{36}|github_pat_\w{22,}|\bsk-ant-[\w-]{20,}|\bsk-(?:proj-)?[A-Za-z0-9]{32,}|\btskey-[\w-]{10,}|\bAKIA[0-9A-Z]{16}\b|\bxox[abprs]-[\w-]{10,}|\bglpat-[\w-]{20}|\bAIza[\w-]{35}")),
        ("9 home or own hardware", rule(r"(?i)misma cas[a]|mismaCas[a]|mismo ?propietari[o]|same (?:house|owner)\b|sin swa[p]|\b\d+(?:[.,]\d+)?\s*Gi?B\s+(?:de\s+)?(?:RAM|memoria|of RAM|of memory|swap)\b")),
    ]
});
static PRIVATE_KEY: LazyLock<Regex> = LazyLock::new(|| rule(r"-----BEGIN (?:[A-Z]+ )?PRIVATE KEY-----"));
static ASSIGNED_SECRET: LazyLock<Regex> = LazyLock::new(|| {
    rule(r#"(?i)(?:api[_-]?key|secret|token|passw(?:or)?d|private[_-]?key|access[_-]?key|bearer|\bkey|\bopc)["']?\s*[:=]\s*["']?([A-Za-z0-9+/_=-]{20,})"#)
});
static EMAIL: LazyLock<Regex> = LazyLock::new(|| rule(r"[A-Za-z0-9._%+-]+@[A-Za-z0-9.-]+\.[A-Za-z]{2,}"));
static DNI: LazyLock<Regex> = LazyLock::new(|| rule(r"\b([0-9XYZ])([0-9]{7})([A-Z])\b"));
static IBAN: LazyLock<Regex> = LazyLock::new(|| rule(r"\bES[0-9]{2}(?: ?[0-9]{4}){5}\b"));
static PHONE: LazyLock<Regex> = LazyLock::new(|| rule(r"\+34[ -]?[6-9]\d{2}[ -]?\d{3}[ -]?\d{3}"));
static TOKEN: LazyLock<Regex> = LazyLock::new(|| rx(r"[\p{L}\p{N}]+"));
static DIGIT: LazyLock<Regex> = LazyLock::new(|| rx(r"\d"));
static BASE64_RUN: LazyLock<bytes::Regex> = LazyLock::new(|| bytes::Regex::new(r"[A-Za-z0-9+/]{40,}={0,2}").expect("a valid pattern"));
const BASE64: GeneralPurpose = GeneralPurpose::new(&STANDARD, GeneralPurposeConfig::new().with_decode_allow_trailing_bits(true));

/// A rule's pattern, with Python's `\w` and `\s`, and an ASCII `\b`: a secret that another
/// script's letter touches is still one.
fn rule(pattern: &str) -> Regex {
    rx(&pattern.replace(r"\w", r"[\p{L}\p{N}_]").replace(r"\s", r"[\s\x1c-\x1f]").replace(r"\b", r"(?-u:\b)"))
}

/// A shell glob whose `*` also crosses `/`.
fn glob(pattern: &str) -> Result<Regex> {
    let mut out = String::new();
    let mut rest = pattern;
    while let Some(c) = rest.chars().next() {
        rest = &rest[c.len_utf8()..];
        let class = rest.char_indices().skip(1 + usize::from(rest.starts_with('!'))).find(|(_, c)| *c == ']').map(|(end, _)| end);
        match (c, class) {
            ('*', _) => out.push_str(".*"),
            ('?', _) => out.push('.'),
            ('[', Some(end)) => {
                let (not, set) = rest[..end].strip_prefix('!').map_or(("", &rest[..end]), |set| ("^", set));
                let set: String = set.chars().map(|c| if c == '-' { "-".into() } else { regex::escape(&c.to_string()) }).collect();
                out.push_str(&format!("[{not}{set}]"));
                rest = &rest[end + 1..];
            }
            _ => out.push_str(&regex::escape(&c.to_string())),
        }
    }
    Regex::new(&format!(r"(?s)\A(?:{out})\z")).map_err(|e| format!("glob {pattern:?}: {e}"))
}

fn matches<S: AsRef<str>>(globs: &[S], path: &str) -> bool {
    globs.iter().any(|g| glob(g.as_ref()).expect("a valid static glob").is_match(path))
}

/// Bits per character.
fn entropy(text: &str) -> f64 {
    let mut counts: HashMap<char, f64> = HashMap::new();
    for c in text.chars() {
        *counts.entry(c).or_default() += 1.0;
    }
    let total: f64 = counts.values().sum();
    -counts.values().map(|n| n / total * (n / total).log2()).sum::<f64>()
}

/// The words of an identifier: fooBar has foo and Bar, HTTPServer has HTTP and Server.
fn words(identifier: &str) -> Vec<&str> {
    #[derive(PartialEq, Clone, Copy)]
    enum Class {
        Upper,
        Digit,
        Other,
    }
    use Class::{Digit, Other, Upper};
    let class = |c: char| match c {
        'A'..='Z' => Upper,
        _ if DIGIT.is_match(c.encode_utf8(&mut [0; 4])) => Digit,
        _ => Other,
    };
    let chars: Vec<(usize, Class)> = identifier.char_indices().map(|(i, c)| (i, class(c))).collect();
    let starts = chars.windows(2).enumerate().filter(|(i, pair)| match (pair[0].1, pair[1].1) {
        (Other, Upper) => true,
        (Upper, Upper) => chars.get(i + 2).is_some_and(|next| next.1 == Other),
        (a, b) => (a == Digit) != (b == Digit),
    });
    let mut cuts = vec![0];
    cuts.extend(starts.map(|(_, pair)| pair[1].0));
    cuts.push(identifier.len());
    cuts.windows(2).map(|w| &identifier[w[0]..w[1]]).collect()
}

/// Whether the letter is the one a DNI or NIE's number asks for.
fn is_dni(first: &str, digits: &str, letter: &str) -> bool {
    let first = "XYZ".find(first).map_or(first.into(), |n| n.to_string());
    let number: usize = format!("{first}{digits}").parse().expect("eight digits");
    "TRWAGMYFPDXBNJZSQVHLCKE"[number % 23..].starts_with(letter)
}

fn is_iban(text: &str) -> bool {
    let digits = text.replace(' ', "");
    format!("{}1428{}", &digits[4..], &digits[2..4]).parse::<u128>().expect("26 digits") % 97 == 1
}

/// The names a pattern file gives beside the generic rules.
#[derive(Default)]
pub struct Private {
    /// Each word by its lower case.
    words: HashMap<String, String>,
    phrases: Vec<(String, Regex)>,
    exceptions: HashMap<String, Vec<Regex>>,
}

impl Private {
    pub fn parse(text: &str) -> Result<Private> {
        let file: Value = serde_json::from_str(text).map_err(|e| e.to_string())?;
        let list = |key: &str, value: Option<&Value>| match value {
            None => Ok(Vec::new()),
            Some(v) => serde_json::from_value::<Vec<String>>(v.clone()).map_err(|e| format!("{key}: {e}")),
        };
        let except = match file.get("except") {
            None => HashMap::new(),
            Some(v) => v
                .as_object()
                .ok_or("except: not an object")?
                .iter()
                .map(|(k, v)| Ok((k.clone(), list(k, Some(v))?.iter().map(|p| glob(p)).collect::<Result<Vec<_>>>()?)))
                .collect::<Result<_>>()?,
        };
        Ok(Private {
            words: list("words", file.get("words"))?.into_iter().map(|w| (w.to_lowercase(), w)).collect(),
            phrases: list("phrases", file.get("phrases"))?.into_iter().map(|p| (p.clone(), rx(&format!("(?i){}", regex::escape(&p))))).collect(),
            exceptions: except,
        })
    }

    fn load() -> Result<Private> {
        let path = match std::env::var_os("PMC_PRIVACY_PATTERNS").filter(|p| !p.is_empty()) {
            Some(path) => PathBuf::from(path),
            None => PathBuf::from(std::env::var_os("HOME").ok_or("HOME is not set")?).join(".config/proven-mobile-core/privacy-patterns.json"),
        };
        if !path.is_file() {
            return Ok(Private::default());
        }
        crate::repo::read(&path).and_then(|text| Private::parse(&text)).map_err(|e| format!("{}: {e}", path.display()))
    }

    fn allows(&self, literal: &str, path: Option<&str>) -> bool {
        path.is_some_and(|path| self.exceptions.get(literal).is_some_and(|globs| globs.iter().any(|g| g.is_match(path))))
    }
}

/// Cap on total decompressed bytes per archive unpack, preventing archive bombs from exhausting memory.
const MAX_DECOMPRESSED: u64 = 64 * 1024 * 1024;
const XZ_MEM_LIMIT: u32 = 64 * 1024 * 1024;

fn read_capped(reader: &mut impl Read, out: &mut Vec<u8>, remaining: u64) -> std::io::Result<()> {
    let start = out.len();
    reader.take(remaining.saturating_add(1)).read_to_end(out)?;
    if (out.len() - start) as u64 > remaining {
        return Err(std::io::Error::new(std::io::ErrorKind::InvalidData, "decompressed archive exceeds 64 MiB limit"));
    }
    Ok(())
}

/// What an archive holds: a label for each member, and its bytes.
type Members = Vec<(String, Vec<u8>)>;

/// The streams of a bzip2 or xz file one after another, up to the first that is not one.
fn streams<'a, R: Read>(mut data: &'a [u8], magic: &[u8], corrupt: &str, decoder: impl Fn(&'a [u8]) -> R, rest: impl Fn(R) -> &'a [u8]) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    let whole = data.len();
    while !data.is_empty() && magic.iter().zip(data).all(|(a, b)| a == b) {
        let mut stream = decoder(data);
        let mut decoded = Vec::new();
        let remaining = MAX_DECOMPRESSED.saturating_sub(out.len() as u64);
        match read_capped(&mut stream, &mut decoded, remaining) {
            Ok(()) => out.append(&mut decoded),
            Err(e) if e.kind() == std::io::ErrorKind::UnexpectedEof => return Err("Compressed data ended before the end-of-stream marker was reached".into()),
            Err(e) if e.to_string().contains("64 MiB limit") => return Err(e.to_string()),
            Err(_) if data.len() < whole => break,
            Err(_) => return Err(corrupt.into()),
        }
        data = rest(stream);
    }
    Ok(out)
}

/// The members of a gzip file, which zeros may follow.
fn gunzip(mut data: &[u8]) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    while !data.is_empty() {
        if !data.starts_with(GZIP) {
            return Err(format!("Not a gzipped file ({})", bytes_repr(&data[..data.len().min(2)])));
        }
        let mut member = flate2::bufread::GzDecoder::new(data);
        let remaining = MAX_DECOMPRESSED.saturating_sub(out.len() as u64);
        read_capped(&mut member, &mut out, remaining).map_err(|e| match e.kind() {
            std::io::ErrorKind::UnexpectedEof => "Compressed file ended before the end-of-stream marker was reached".into(),
            _ => e.to_string(),
        })?;
        data = member.into_inner();
        data = &data[data.iter().take_while(|b| **b == 0).count()..];
    }
    Ok(out)
}

fn unzip(data: &[u8]) -> Result<Members> {
    let mut archive = zip::ZipArchive::new(Cursor::new(data)).map_err(|e| e.to_string())?;
    let mut total: u64 = 0;
    let mut out = Vec::with_capacity(archive.len());
    for i in 0..archive.len() {
        let mut file = archive.by_index(i).map_err(|e| e.to_string())?;
        let mut content = Vec::new();
        let remaining = MAX_DECOMPRESSED.saturating_sub(total);
        read_capped(&mut file, &mut content, remaining).map_err(|e| e.to_string())?;
        total = total.saturating_add(content.len() as u64);
        let name = file.name().map_err(|e| e.to_string())?.into_owned();
        out.push((name, content));
    }
    Ok(out)
}

const GZIP: &[u8] = b"\x1f\x8b";
const BZIP2: &[u8] = b"BZh";
const XZ: &[u8] = b"\xfd7zXZ\0";
const ZIP: &[u8] = b"PK\x03\x04";
const UNSUPPORTED: [&[u8]; 2] = [b"(\xb5/\xfd", b"7z\xbc\xaf"];

fn unpack(data: &[u8]) -> Result<Members> {
    let one = |label: &str, content: Result<Vec<u8>>| content.map(|c| vec![(label.to_string(), c)]);
    if data.starts_with(GZIP) {
        one("gzip", gunzip(data))
    } else if data.starts_with(BZIP2) {
        one("bzip2", streams(data, BZIP2, "Invalid data stream", bzip2::bufread::BzDecoder::new, |d| d.into_inner()))
    } else if data.starts_with(XZ) {
        one("xz", streams(data, XZ, "Corrupt input data", |d| lzma_rust2::XzReader::new_mem_limit(d, false, XZ_MEM_LIMIT), |d| d.into_inner()))
    } else if data.starts_with(ZIP) {
        unzip(data)
    } else {
        Ok(Vec::new())
    }
}

fn unbase64(run: &[u8]) -> Option<Vec<u8>> {
    let decoded = BASE64.decode(run).ok()?;
    let printable = decoded.iter().filter(|b| matches!(b, b' '..=b'~' | b'\t' | b'\n' | b'\r')).count();
    let is_archive = decoded.starts_with(GZIP) || decoded.starts_with(ZIP);
    (is_archive || printable as f64 > 0.9 * decoded.len() as f64).then_some(decoded)
}

pub struct Checker {
    private: Private,
    /// Each finding once, in the order they were found.
    pub findings: IndexSet<String>,
}

impl Checker {
    pub fn new(private: Private) -> Checker {
        Checker { private, findings: IndexSet::new() }
    }

    fn find(&mut self, finding: String) {
        self.findings.insert(finding);
    }

    /// A finding at `at` in `text`, shown with 40 characters around it.
    fn report(&mut self, rule: &str, place: &str, text: &str, at: Range<usize>) {
        let start = text[..at.start].char_indices().rev().take(40).last().map_or(at.start, |(i, _)| i);
        let end = text[at.end..].char_indices().nth(40).map_or(text.len(), |(i, _)| at.end + i);
        self.find(format!("{place}: rule {rule}: {} in …{}…", str_repr(&text[at]), text[start..end].replace('\n', " ")));
    }

    fn report_each<'t>(&mut self, rule: &str, place: &str, text: &'t str, found: impl Iterator<Item = Match<'t>>) {
        for m in found {
            self.report(rule, place, text, m.range());
        }
    }

    /// Rules 1-10 on one piece of text; path is the file it came from, if any.
    pub fn text(&mut self, place: &str, text: &str, path: Option<&str>) {
        let is_digit = |c: Option<char>| c.is_some_and(|c| DIGIT.is_match(c.encode_utf8(&mut [0; 4])));
        let digit_follows = |m: &Match| is_digit(text[m.end()..].chars().next());
        let in_longer_number = |m: &Match| {
            let before = text[..m.start()].chars().next_back();
            before == Some('.') || is_digit(before) || text[m.end()..].starts_with('.') || digit_follows(m)
        };
        for (rule, pattern) in RULES.iter() {
            let found = pattern.find_iter(text).filter(|m| *rule != "3 tailscale" || m.as_str().starts_with('.') || !in_longer_number(m));
            self.report_each(rule, place, text, found);
        }
        self.private_names(place, text, path);
        self.report_each("6 email", place, text, EMAIL.find_iter(text).filter(|m| !EMAILS.contains(&m.as_str().to_lowercase().as_str())));
        if !path.is_some_and(|p| KEY_FILES.contains(&p)) {
            self.report_each("7 credential", place, text, PRIVATE_KEY.find_iter(text));
        }
        let assigned = ASSIGNED_SECRET.captures_iter(text).filter(|c| entropy(&c[1]) > 3.0 && !path.is_some_and(|p| matches(&TEST_SECRETS, p)));
        self.report_each("7 credential", place, text, assigned.filter_map(|c| c.get(0)));
        let dnis = DNI.captures_iter(text).filter(|c| is_dni(&c[1], &c[2], &c[3]));
        self.report_each("10 DNI or NIE", place, text, dnis.filter_map(|c| c.get(0)));
        self.report_each("10 IBAN", place, text, IBAN.find_iter(text).filter(|m| is_iban(m.as_str())));
        self.report_each("10 phone", place, text, PHONE.find_iter(text).filter(|m| !digit_follows(m)));
    }

    fn private_names(&mut self, place: &str, text: &str, path: Option<&str>) {
        let lower = if self.private.words.is_empty() { String::new() } else { text.to_lowercase() };
        let mut found = Vec::new();
        if self.private.words.keys().any(|w| lower.contains(w)) {
            for m in TOKEN.find_iter(text) {
                let names = words(m.as_str()).into_iter().filter_map(|t| self.private.words.get(&t.to_lowercase()));
                found.extend(names.filter(|w| !self.private.allows(w, path)).map(|_| ("2 private name", m.range())));
            }
        }
        for (_, pattern) in self.private.phrases.iter().filter(|(p, _)| !self.private.allows(p, path)) {
            found.extend(pattern.find_iter(text).map(|m| ("8 private name", m.range())));
        }
        for (rule, at) in found {
            self.report(rule, place, text, at);
        }
    }

    pub fn blob(&mut self, path: &str, data: &[u8], place: &str) {
        self.text(&format!("{place} (path)"), path, Some(path));
        if matches(&BRIEF_PATHS, path) {
            self.find(format!("{place}: rule 5 brief or transcript: path {path}"));
        }
        if data.iter().take(8000).any(|b| *b == 0) && !matches(&BINARIES, path) {
            self.find(format!("{place}: rule 11 binary: {path} is not in BINARIES"));
        }
        if path.ends_with(".pcapng") {
            self.capture(place, data);
        }
        self.content(place, data, path, 0);
    }

    /// Checks `data` as text, then what it holds compressed or in base64, four levels down.
    fn content(&mut self, place: &str, data: &[u8], path: &str, depth: usize) {
        self.text(place, &String::from_utf8_lossy(data), Some(path));
        if depth > 3 {
            return;
        }
        if UNSUPPORTED.iter().any(|magic| data.starts_with(magic)) {
            self.find(format!("{place}: rule 11 binary: zstd or 7z archive, not inspected"));
        }
        let mut members = unpack(data).unwrap_or_else(|e| {
            self.find(format!("{place}: rule 11 binary: unreadable archive ({e})"));
            Vec::new()
        });
        members.extend(BASE64_RUN.find_iter(data).filter_map(|m| Some(("base64".into(), unbase64(m.as_bytes())?))));
        for (label, member) in members {
            self.content(&format!("{place}!{label}"), &member, path, depth + 1);
        }
    }

    /// Rule 11 for captures: no host, OS, app or comment options, and only the test bench's addresses.
    fn capture(&mut self, place: &str, data: &[u8]) {
        let mut links: Vec<Option<u16>> = Vec::new();
        for block in blocks(data) {
            let block = match block {
                Ok(block) => block,
                Err(offset) => return self.find(format!("{place}: rule 11 capture: malformed block at {offset}")),
            };
            let options = |from: usize| block.body.get(from..).unwrap_or_default();
            match block.kind {
                SECTION => self.options(place, options(16), &[(1, "comment"), (2, "hardware"), (3, "OS")], Some((4, "application"))),
                INTERFACE => {
                    links.push(u16_at(block.body, 0));
                    self.options(place, options(8), &[(1, "comment"), (3, "description"), (12, "OS"), (15, "hardware")], Some((2, "interface name")));
                }
                PACKET => {
                    let Some(packet) = Packet::parse(block.body) else {
                        self.find(format!("{place}: rule 11 capture: truncated packet at {}", block.offset));
                        continue;
                    };
                    if self.packet(place, links.get(packet.interface).copied().flatten(), packet.data).is_none() {
                        self.find(format!("{place}: rule 11 capture: truncated packet at {}", block.offset));
                    }
                    self.options(place, packet.options, &[(1, "comment")], None);
                }
                STATISTICS => {}
                kind => self.find(format!("{place}: rule 11 capture: block type {kind:#x} not allowed")),
            }
        }
    }

    /// Reports the options in `banned`, and checks the text of the allowed one.
    fn options(&mut self, place: &str, mut options: &[u8], banned: &[(u16, &str)], allowed: Option<(u16, &str)>) {
        while let (Some(code @ 1..), Some(length)) = (u16_at(options, 0), u16_at(options, 2)) {
            let length = usize::from(length);
            let value = &options[4..options.len().min(4 + length)];
            if let Some((_, name)) = banned.iter().find(|(c, _)| *c == code) {
                self.find(format!("{place}: rule 11 capture: {name} option {}", bytes_repr(&value[..value.len().min(60)])));
            }
            if let Some((_, name)) = allowed.filter(|(c, _)| *c == code) {
                self.text(&format!("{place} (capture {name})"), &String::from_utf8_lossy(value), None);
            }
            options = options.get(4 + length.next_multiple_of(4)..).unwrap_or_default();
        }
    }

    /// None if the packet ends before its addresses.
    fn packet(&mut self, place: &str, link: Option<u16>, packet: &[u8]) -> Option<()> {
        if link != Some(ETHERNET) {
            let link = link.map_or(-1, i32::from);
            self.find(format!("{place}: rule 11 capture: link type {link} not allowed"));
            return Some(());
        }
        let field = |at| u16_at(packet, at).map(u16::swap_bytes);
        let (mut ethertype, mut at) = (field(12)?, 14);
        while [0x8100, 0x88a8].contains(&ethertype) {
            (ethertype, at) = (field(at + 2)?, at + 4);
        }
        match ethertype {
            0x0806 => {}
            0x0800 => {
                for start in [at + 12, at + 16] {
                    let address = Ipv4Addr::from(<[u8; 4]>::try_from(packet.get(start..start + 4)?).ok()?);
                    if !CAPTURE_NETS.iter().any(|(net, length)| (u32::from(address) ^ u32::from(*net)) >> (32 - length) == 0) {
                        self.find(format!("{place}: rule 11 capture: address {address} outside the test bench"));
                    }
                }
            }
            _ => self.find(format!("{place}: rule 11 capture: ethertype {ethertype:#06x} not allowed")),
        }
        Some(())
    }

    fn commit(&mut self, id: &str, author: &str, committer: &str, message: &str) {
        for who in [author, committer] {
            if !IDENTITIES.contains(&who) {
                self.find(format!("commit {}: rule 6 identity: {who}", &id[..10]));
            }
        }
        self.text(&format!("commit {} message", &id[..10]), message, None);
    }

    /// The blobs and commits `revisions` reach, as `git rev-list` reads them.
    fn revisions(&mut self, dir: &Path, revisions: &[&str]) -> Result<()> {
        let listed = git(dir, &[&["rev-list", "--objects"], revisions].concat())?;
        let mut paths: IndexMap<&str, &str> = IndexMap::new();
        for (id, path) in listed.lines().filter_map(|row| row.split_once(' ')).filter(|(_, path)| !path.is_empty()) {
            paths.entry(id).or_insert(path);
        }
        let mut objects = Objects::of(dir)?;
        for (id, path) in paths {
            if let Some(data) = objects.blob(id)? {
                self.blob(path, &data, &format!("{path} ({})", &id[..10]));
            }
        }
        let log = git(dir, &[&["log", "--format=%H%x00%an <%ae>%x00%cn <%ce>%x00%B%x01"], revisions].concat())?;
        for record in log.split('\x01') {
            if let [id, author, committer, message] = record.trim_start_matches('\n').split('\0').collect::<Vec<_>>()[..] {
                self.commit(id, author, committer, message);
            }
        }
        Ok(())
    }

    fn reference(&mut self, dir: &Path, name: &str, tip: &str) {
        self.text(&format!("ref {name}"), name, None);
        for old in OLD_HISTORY.iter().filter(|c| succeeds(dir, &["cat-file", "-e", &format!("{c}^{{commit}}")]) && succeeds(dir, &["merge-base", "--is-ancestor", c, tip])) {
            self.find(format!("{name}: rule 12 old history: contains {}, from before the history rewrite", &old[..10]));
        }
    }
}

fn succeeds(dir: &Path, args: &[&str]) -> bool {
    Command::new("git").current_dir(dir).args(args).stderr(Stdio::null()).status().is_ok_and(|s| s.success())
}

/// `pmc-tools privacy-check <remote>` on the ref lines git gives a pre-push hook, or `--all`.
pub fn run(dir: &Path, remote: &str, pushed: impl BufRead) -> Result<bool> {
    let mut checker = Checker::new(Private::load()?);
    if remote == "--all" {
        checker.revisions(dir, &["--all"])?;
        for name in git(dir, &["for-each-ref", "--format=%(refname)"])?.lines() {
            checker.reference(dir, name, name);
        }
    } else {
        for line in pushed.lines() {
            let line = line.map_err(|e| format!("the pushed refs: {e}"))?;
            let [_, local, name, known] = line.split_whitespace().collect::<Vec<_>>()[..] else {
                return Err(format!("not a pushed ref: {line}"));
            };
            if local == NO_COMMIT {
                continue;
            }
            checker.reference(dir, name, local);
            let remotes = format!("--remotes={remote}");
            let mut revisions = vec![local, "--not", &remotes];
            revisions.extend((known != NO_COMMIT && succeeds(dir, &["cat-file", "-e", known])).then_some(known));
            checker.revisions(dir, &revisions)?;
        }
    }
    for finding in &checker.findings {
        eprintln!("{finding}");
    }
    if !checker.findings.is_empty() {
        eprintln!("\nprivacy-check: {} findings; nothing was pushed. See AGENTS.md § Publishing.", checker.findings.len());
    }
    Ok(checker.findings.is_empty())
}
