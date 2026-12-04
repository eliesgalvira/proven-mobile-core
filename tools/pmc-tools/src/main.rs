//! `pmc-tools`: the repository's tools, one subcommand each.

use pmc_tools::{gen_vectors, ngap, repo};

use std::path::PathBuf;
use std::process::ExitCode;

const USAGE: &str = "usage:
  pmc-tools ngap gen ASN_DIR OUT_DIR        emit kernel/ngap/gen/ from the pinned ASN.1
  pmc-tools ngap check ASN_DIR GEN_DIR      regenerate and compare byte for byte with GEN_DIR
  pmc-tools ngap ies ASN_DIR MESSAGE...     IEs of each message and the named types they reach
  pmc-tools ngap closure ASN_DIR            type closure of the milestone message set, by tier
  pmc-tools ngap schema ASN_DIR             the generated types as JSON, for the pycrate oracle
  pmc-tools ngap extract ZIP_OR_DOCX OUT_DIR  the ASN.1 modules of TS 38.413, one file each
  pmc-tools gen-vectors [--check]           kernel/tests/vectors/ from test-vectors/**/*.json, or whether it is current";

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
