//! The front end and the generator on the pinned TS 38.413 V17.15.0 modules. That the output
//! is kernel/ngap/gen/ byte for byte is `pmc-tools ngap check`, run by the gate and the flake.

use pmc_tools::ngap::gen::{Gen, K};
use pmc_tools::ngap::model::{Model, MESSAGES, TRANSFERS};
use std::path::Path;

fn asn() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../ngap-gen/asn"))
}

fn model() -> Model {
    Model::load(asn()).unwrap()
}

fn render(m: &Model, name: &str) -> String {
    m.render(m.find(name).unwrap()).unwrap()
}

#[test]
fn constants_resolve_by_value() {
    let m = model();
    assert_eq!(m.constants("ProtocolIE-ID").unwrap()[&38], "id-NAS-PDU");
    assert_eq!(m.constants("ProcedureCode").unwrap()[&9], "id-ErrorIndication");
}

#[test]
fn procedures_bind_each_outcome_of_both_classes() {
    let procs = model().procedures().unwrap();
    assert_eq!(procs[&(0, 12)], "HandoverRequired");
    assert_eq!(procs[&(1, 12)], "HandoverCommand");
    assert_eq!(procs[&(2, 12)], "HandoverPreparationFailure");
    assert_eq!(procs[&(0, 15)], "InitialUEMessage");
    assert!(!procs.contains_key(&(1, 15)), "class 2 procedures have no outcome");
}

#[test]
fn constraints_keep_wide_bounds_unions_and_extensions() {
    let m = model();
    assert_eq!(render(&m, "AMF-UE-NGAP-ID"), "INTEGER (0..1099511627775)");
    assert_eq!(render(&m, "ExpectedActivityPeriod"), "INTEGER (1..30, 40, 50, 60, 80, 100, 120, 150, 180, 181, ...)");
    assert_eq!(render(&m, "TransportLayerAddress"), "BIT STRING (SIZE(1..160, ...))");
    assert_eq!(render(&m, "DRBStatusUL18"), "SEQUENCE { uL-COUNTValue COUNTValueForPDCP-SN18, receiveStatusOfUL-PDCP-SDUs BIT STRING (SIZE(1..131072)) OPTIONAL, iE-Extension <ProtocolExtensionContainer (SIZE(1..65535)): 0 known rows> OPTIONAL, ... }");
}

#[test]
fn rows_carry_inline_types_with_their_containing_constraint() {
    let m = model();
    let rows = m.message_ies("PDUSessionResourceReleaseResponse").unwrap();
    assert_eq!(rows.iter().map(|r| r.id).collect::<Vec<_>>(), [10, 85, 70, 121, 19]);
    let ext = render(&m, "PDUSessionResourceReleasedItemRelRes");
    assert!(ext.contains("pDUSessionResourceReleaseResponseTransfer OCTET STRING (CONTAINING PDUSessionResourceReleaseResponseTransfer)"), "{ext}");
}

#[test]
fn tiers_grow_and_reach_the_transfers_through_containing() {
    let m = model();
    let roots: Vec<&str> = MESSAGES.iter().chain(TRANSFERS.iter()).copied().collect();
    let sizes: Vec<usize> = "MROX".chars().map(|t| m.closure(&roots, t).unwrap().len()).collect();
    assert_eq!(sizes, [223, 234, 412, 590]);
    let m_only = m.closure(&["PDUSessionResourceSetupRequest"], 'M').unwrap();
    assert!(m_only.iter().any(|n| n == "PDUSessionResourceSetupRequestTransfer"));
}

#[test]
fn the_generator_describes_every_reached_type() {
    let mut g = Gen::build(asn()).unwrap();
    assert_eq!((g.topo.len(), g.messages.len()), (263, 32));
    assert!(g.topo.iter().all(|&t| !matches!(g.types[t].kind, K::Pending | K::Pseudo { .. })));
    let files = g.files().unwrap();
    assert_eq!(files.iter().map(|f| f.0).collect::<Vec<_>>(), ["types.bend", "views.bend", "laws.bend", "proofs.bend", "show.bend"]);
    assert!(files.iter().all(|(_, text)| text.ends_with('\n') && !text.ends_with("\n\n")));
}
