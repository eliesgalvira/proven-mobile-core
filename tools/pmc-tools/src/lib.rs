//! The repository's tools, one module per `pmc-tools` subcommand. `ngap` generates the Bend
//! NGAP codec in kernel/ngap/gen/ from TS 38.413's ASN.1, which `asn1` parses.

pub mod acceptance;
pub mod asn1;
pub mod capture;
pub mod cursor;
pub mod frame_client;
pub mod gen_vectors;
pub mod ngap;
pub mod pcapng;
pub mod privacy;
pub mod pyfmt;
pub mod repo;

/// A pattern from this crate's own source.
fn rx(pattern: &str) -> regex::Regex {
    regex::Regex::new(pattern).expect("a valid pattern")
}
