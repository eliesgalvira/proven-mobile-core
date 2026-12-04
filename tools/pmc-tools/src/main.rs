//! `pmc-tools`: the repository's tools, one subcommand each.

use pmc_tools::{acceptance, capture, frame_client, gen_vectors, ngap, privacy, repo};

use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::Duration;

const USAGE: &str = "usage:
  pmc-tools ngap gen ASN_DIR OUT_DIR        emit kernel/ngap/gen/ from the pinned ASN.1
  pmc-tools ngap check ASN_DIR GEN_DIR      regenerate and compare byte for byte with GEN_DIR
  pmc-tools ngap ies ASN_DIR MESSAGE...     IEs of each message and the named types they reach
  pmc-tools ngap closure ASN_DIR            type closure of the milestone message set, by tier
  pmc-tools ngap schema ASN_DIR             the generated types as JSON, for the pycrate oracle
  pmc-tools ngap extract ZIP_OR_DOCX OUT_DIR  the ASN.1 modules of TS 38.413, one file each
  pmc-tools gen-vectors [--check]           kernel/tests/vectors/ from test-vectors/**/*.json, or whether it is current
  pmc-tools acceptance [--strict] [--base REF]  the advisories' laws are stated and proven, and none changed meaning unlisted since REF
  pmc-tools acceptance --self-test          the same checker on synthetic trees
  pmc-tools acceptance --deps LAW           the definitions a law means, each with its hash
  pmc-tools frame-client                    build/kernel answers the captured NG Setup Request as Open5GS did
  pmc-tools privacy-check REMOTE            what a push adds publishes nothing private; ref lines on stdin, as in a pre-push hook
  pmc-tools privacy-check --all             the same for every object, message and ref in the repository
  pmc-tools capture run registration|handover OUT_DIR [--keep-up]  a new capture and its vectors; needs docker and nix
  pmc-tools capture extract registration|handover PCAPNG SETUP_DIR OUT_JSON  a capture's vectors; needs tshark
  pmc-tools capture pfcp-probe PCAP         what eUPF does with odd PFCP, as JSON; runs in the SMF's network namespace";

fn capture_run(scenario: &str, out: &str, keep_up: bool) -> Result<bool, String> {
    let host = capture::run::Host { path: std::env::var_os("PATH").unwrap_or_default(), second: Duration::from_secs(1) };
    capture::run::run(&host, &repo::root()?.join("test-vectors/capture/setup"), scenario, Path::new(out), keep_up).map(|()| true)
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    let result = match args.as_slice() {
        ["ngap", "gen", asn, out] => ngap::gen::write(&PathBuf::from(asn), &PathBuf::from(out)).map(|summary| {
            println!("{summary}");
            true
        }),
        ["ngap", "check", asn, dir] => ngap::gen::check(&PathBuf::from(asn), &PathBuf::from(dir)),
        ["ngap", "ies", asn, msgs @ ..] if !msgs.is_empty() => {
            ngap::model::Model::load(&PathBuf::from(asn)).and_then(|m| m.ies(msgs, &mut std::io::stdout().lock())).map(|()| true)
        }
        ["ngap", "closure", asn] => ngap::model::Model::load(&PathBuf::from(asn)).and_then(|m| m.closure_report()).map(|out| {
            print!("{out}");
            true
        }),
        ["ngap", "schema", asn] => ngap::gen::Gen::build(&PathBuf::from(asn)).map(|g| {
            print!("{}", ngap::schema::schema(&g));
            true
        }),
        ["ngap", "extract", src, out] => ngap::extract::extract(&PathBuf::from(src), &PathBuf::from(out)).map(|report| {
            for line in report {
                println!("{line}");
            }
            true
        }),
        ["gen-vectors"] => repo::root().and_then(|root| gen_vectors::run(&root, false)),
        ["gen-vectors", "--check"] => repo::root().and_then(|root| gen_vectors::run(&root, true)),
        ["acceptance", "--self-test"] => acceptance::self_test(),
        ["acceptance", args @ ..] => repo::root().and_then(|root| acceptance::run(&root, args)),
        ["frame-client"] => repo::root().and_then(|root| frame_client::run(&root)),
        ["privacy-check", remote, ..] => privacy::run(Path::new("."), remote, std::io::stdin().lock()),
        ["capture", "run", scenario, out] => capture_run(scenario, out, false),
        ["capture", "run", scenario, out, "--keep-up"] => capture_run(scenario, out, true),
        ["capture", "extract", scenario, pcapng, setup, out] => capture::extract::run(Path::new("tshark"), scenario, Path::new(pcapng), Path::new(setup), Path::new(out)).map(|summary| {
            println!("{summary}");
            true
        }),
        ["capture", "pfcp-probe", pcap] => capture::pfcp_probe::run(Path::new(pcap)).map(|report| {
            println!("{report}");
            true
        }),
        _ => {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
    };
    match result {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::FAILURE,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}
