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

/// The generator on the pinned modules with one definition replaced.
fn gen_with(old: &str, new: &str) -> Result<Gen, String> {
    let mut texts = Model::read(asn()).unwrap();
    let ies = texts.iter_mut().find(|(f, _)| f.ends_with("NGAP-IEs.asn")).unwrap();
    assert_eq!(ies.1.matches(old).count(), 1, "{old}");
    ies.1 = ies.1.replace(old, new);
    Gen::from_model(Model::from_texts(&texts)?)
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
    assert_eq!(sizes, [226, 237, 412, 590]);
    let m_only = m.closure(&["PDUSessionResourceSetupRequest"], 'M').unwrap();
    assert!(m_only.iter().any(|n| n == "PDUSessionResourceSetupRequestTransfer"));
}

#[test]
fn the_generator_refuses_bounds_it_would_get_wrong() {
    let err = |old, new| gen_with(old, new).err().unwrap_or_default();
    assert!(err("RAN-UE-NGAP-ID ::= INTEGER (0..4294967295)", "RAN-UE-NGAP-ID ::= INTEGER (0..30|40, ...)").contains("union"));
    assert!(err("RAN-UE-NGAP-ID ::= INTEGER (0..4294967295)", "RAN-UE-NGAP-ID ::= INTEGER (0..100) (0..7)").contains("more than one value constraint"));
    assert!(err("PLMNIdentity ::= OCTET STRING (SIZE(3))", "PLMNIdentity ::= SEQUENCE { ... }").contains("no root components"));
}

#[test]
fn a_named_containing_type_brings_in_what_it_holds() {
    let roots: Vec<&str> = MESSAGES.iter().chain(TRANSFERS.iter()).copied().collect();
    assert!(!model().closure(&roots, 'R').unwrap().iter().any(|n| n == "TimeToWait"));
    let mut g = gen_with("NAS-PDU ::= OCTET STRING", "NAS-PDU ::= OCTET STRING (CONTAINING TimeToWait)").unwrap();
    assert!(g.topo.iter().any(|&t| g.types[t].name == "TimeToWait"));
    let show = g.files().unwrap().pop().unwrap().1;
    assert!(show.contains("def NAS_PDU.show(v: G.NAS_PDU()) -> String:\n  TimeToWait.show_rd("), "NAS-PDU prints what it holds");
}

#[test]
fn the_generator_describes_every_reached_type() {
    let mut g = Gen::build(asn()).unwrap();
    assert_eq!((g.topo.len(), g.messages.len()), (267, 32));
    assert!(g.topo.iter().all(|&t| !matches!(g.types[t].kind, K::Pending | K::Pseudo { .. })));
    let files = g.files().unwrap();
    assert_eq!(files.iter().map(|f| f.0).collect::<Vec<_>>(), ["types.bend", "views.bend", "laws.bend", "proofs.bend", "show.bend"]);
    assert!(files.iter().all(|(_, text)| text.ends_with('\n') && !text.ends_with("\n\n")));
}

#[test]
fn the_handover_command_names_the_sessions_to_release() {
    let m = model();
    assert_eq!(m.constants("ProtocolIE-ID").unwrap()[&78], "id-PDUSessionResourceToReleaseListHOCmd");
    let row = m.message_ies("HandoverCommand").unwrap().into_iter().find(|r| r.id == 78).unwrap();
    assert_eq!((row.criticality.as_str(), row.presence.as_str()), ("ignore", "optional"));
    assert_eq!(render(&m, "PDUSessionResourceToReleaseListHOCmd"), "SEQUENCE (SIZE(1..256)) OF PDUSessionResourceToReleaseItemHOCmd");
    let item = render(&m, "PDUSessionResourceToReleaseItemHOCmd");
    assert!(item.contains("handoverPreparationUnsuccessfulTransfer OCTET STRING (CONTAINING HandoverPreparationUnsuccessfulTransfer)"), "{item}");
    let generated = ["PDUSessionResourceToReleaseListHOCmd", "PDUSessionResourceToReleaseItemHOCmd", "HandoverPreparationUnsuccessfulTransfer"];
    let reached = m.closure(&["HandoverCommand"], 'M').unwrap();
    assert!(generated.iter().all(|t| reached.iter().any(|n| n == t)), "an optional IE the milestones need is reached from its message alone");

    let mut g = Gen::build(asn()).unwrap();
    assert_eq!(g.view_rows("HandoverCommand").iter().map(|r| (r.0, r.3)).collect::<Vec<_>>(), [(10, true), (85, true), (29, true), (59, false), (78, false), (106, true), (19, false)]);
    let transfer = g.ty("PDUSessionResourceToReleaseItemHOCmd-handoverPreparationUnsuccessfulTransfer").unwrap();
    assert_eq!(transfer.contains.as_deref(), Some("HandoverPreparationUnsuccessfulTransfer"));
    let files: std::collections::HashMap<_, _> = g.files().unwrap().into_iter().collect();
    assert!(files["types.bend"].contains("def Id.PDUSessionResourceToReleaseListHOCmd() -> U32:\n  78\n"));
    assert!(files["views.bend"].contains("pdusessionresourcetoreleaselisthocmd: Maybe<&2, G.PDUSessionResourceToReleaseListHOCmd()>"));
    assert!(files["show.bend"].contains("def PDUSessionResourceToReleaseItemHOCmd_handoverPreparationUnsuccessfulTransfer.show(v: G.PDUSessionResourceToReleaseItemHOCmd_handoverPreparationUnsuccessfulTransfer()) -> String:\n  HandoverPreparationUnsuccessfulTransfer.show_rd("));
    for t in generated {
        for law in ["roundtrip", "decode_valid", "suffix"] {
            assert!(files["laws.bend"].contains(&format!("law ngap.{t}.{law}:\n")), "{t}.{law} is stated");
            assert!(files["proofs.bend"].contains(&format!("def GL.ngap.{t}.{law}(")), "{t}.{law} is proven");
        }
    }
}

