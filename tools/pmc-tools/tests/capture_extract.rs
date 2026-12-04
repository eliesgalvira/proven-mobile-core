//! `pmc-tools capture extract` on the committed captures. tests/tshark/ is what Wireshark 4.6.9's
//! `tshark -o nas-5gs.null_decipher:TRUE -T json -x --no-duplicate-keys` says about them, less
//! what the extractor does not read: every layer but NGAP and PFCP, and every value but the
//! NAS-PDUs' bytes, the IEIs and the PFCP IE types.

use pmc_tools::capture::extract::vectors;
use std::path::{Path, PathBuf};

const CAPTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../test-vectors/capture");

fn read(path: PathBuf) -> Vec<u8> {
    std::fs::read(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

struct Case {
    scenario: &'static str,
    pcapng: &'static str,
    capture: Vec<u8>,
    tshark: Vec<u8>,
}

impl Case {
    fn new(scenario: &'static str, pcapng: &'static str) -> Case {
        let tshark = read(Path::new(env!("CARGO_MANIFEST_DIR")).join(format!("tests/tshark/{scenario}.json")));
        Case { scenario, pcapng, capture: read(Path::new(CAPTURES).join(pcapng)), tshark }
    }

    fn vectors(&self) -> Result<(String, String), String> {
        vectors(self.scenario, self.pcapng, &self.capture, &self.tshark, &Path::new(CAPTURES).join("setup"))
    }

    /// The error when the last byte of `field`, wherever the capture has it, is another.
    fn altered(mut self, field: &str) -> String {
        let old = hex::decode(field).unwrap();
        let mut new = old.clone();
        *new.last_mut().unwrap() ^= 1;
        let places: Vec<usize> = (0..self.capture.len() - old.len()).filter(|i| self.capture[*i..].starts_with(&old)).collect();
        assert!(!places.is_empty());
        for place in places {
            self.capture[place..][..new.len()].copy_from_slice(&new);
        }
        self.tshark = String::from_utf8(self.tshark).unwrap().replace(field, &hex::encode(new)).into_bytes();
        self.vectors().expect_err("a capture whose keys do not fit")
    }
}

fn registration() -> Case {
    Case::new("registration", "registration-pdu.pcapng")
}

fn handover() -> Case {
    Case::new("handover", "handover.pcapng")
}

fn assert_committed(case: Case, vectors: &str, summary: &str) {
    let (text, said) = case.vectors().unwrap();
    assert_eq!(said, summary);
    let committed = String::from_utf8(read(Path::new(CAPTURES).join(vectors))).unwrap();
    for (i, (ours, theirs)) in text.lines().zip(committed.lines()).enumerate() {
        assert_eq!(ours, theirs, "line {}", i + 1);
    }
    assert!(text == committed, "{vectors} and the extracted vectors differ in length or line endings");
}

#[test]
fn the_registration_vectors_are_the_committed_ones() {
    let checks = "53 messages; checks: suci_profile_a_mac_and_decrypt=ok, autn_mac_a=ok, res_star=ok, nas_mac_nia2=ok (7 messages, BEARER=1), kgnb_from_kamf=ok (UL NAS COUNT 0)";
    assert_committed(registration(), "vectors.json", checks);
}

#[test]
fn the_handover_vectors_are_the_committed_ones() {
    let checks = "86 messages; checks: suci_profile_a_mac_and_decrypt=ok, autn_mac_a=ok, res_star=ok, nas_mac_nia2=ok (8 messages, BEARER=1), kgnb_from_kamf=ok (UL NAS COUNT 0), nh_ncc_chain=ok (3 Security Contexts)";
    assert_committed(handover(), "handover.json", checks);
}

/// The values are vectors.json's and handover.json's own.
#[test]
fn a_capture_whose_keys_do_not_fit_is_refused() {
    let committed: serde_json::Value = serde_json::from_slice(&read(Path::new(CAPTURES).join("vectors.json"))).unwrap();
    let secret = |path: &str| committed["secrets"].pointer(path).unwrap().as_str().unwrap().to_string();
    assert_eq!(registration().altered(&secret("/k_gnb/value")), "K_gNB");
    assert_eq!(registration().altered(&secret("/res_star/value")), "RES*");
    assert_eq!(registration().altered(&secret("/autn/value")), "AUTN MAC-A");
    assert_eq!(registration().altered(&secret("/suci/mac_tag")), "SUCI MAC tag");
    let handovers: serde_json::Value = serde_json::from_slice(&read(Path::new(CAPTURES).join("handover.json"))).unwrap();
    let context = &handovers["secrets"]["handovers"]["security_contexts"][1];
    let error = handover().altered(context["nh"].as_str().unwrap());
    assert_eq!(error, format!("message {}: NH is not on the chain from K_gNB", context["index"]));
}

#[test]
fn tshark_must_be_about_the_same_capture() {
    let other = Case { tshark: handover().tshark, ..registration() };
    assert_eq!(other.vectors().unwrap_err(), "frame count differs from tshark");
    let mut renamed = registration();
    renamed.tshark = String::from_utf8(renamed.tshark).unwrap().replacen("7e004179", "7e004178", 1).into_bytes();
    assert_eq!(renamed.vectors().unwrap_err(), "frame 21: tshark NAS-PDU not inside NGAP bytes");
    assert_eq!(vectors("other", "", &[], b"[]", Path::new(CAPTURES)).unwrap_err(), "other is neither registration nor handover");
}

#[test]
fn a_capture_cut_anywhere_is_refused_and_never_a_panic() {
    for case in [registration(), handover()] {
        for length in (0..case.capture.len()).step_by(97) {
            let cut = Case { capture: case.capture[..length].to_vec(), tshark: case.tshark.clone(), ..case };
            assert!(cut.vectors().is_err(), "{length}");
        }
    }
}
