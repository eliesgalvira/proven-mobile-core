//! The front end and the generator on the pinned TS 38.413 V17.15.0 modules. That the output
//! is kernel/ngap/gen/ byte for byte is `pmc-tools ngap check`, run by the gate and the flake.

use pmc_tools::ngap::gen::{Gen, Prim, K};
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

/// The bounds a length, a count or a value changes its coding at.
const BOUNDS: [i128; 11] = [0, 1, 127, 128, 255, 256, 16383, 16384, 65535, 65536, 131072];

/// How the generator codes the type `name` once `old` is defined as `new`: the primitive's
/// name, whether its length or value is octet-aligned, its bits, its lower bound and its range.
fn coding(old: &str, new: &str, name: &str) -> Result<(&'static str, bool, u32, i128, i128), String> {
    let g = gen_with(old, new)?;
    Ok(match &g.ty(name).unwrap().kind {
        K::Alias(a) => match a.prim {
            Prim::Sized { name, size } => (name, size.al, size.n, size.lo, size.diff),
            Prim::WBitStr { lo, diff } => ("WBitStr", true, 0, lo, diff),
            Prim::Fixed { name, n } => (name, false, 0, n, 0),
            Prim::XBits { n } => ("XBits", false, 0, n, 0),
            Prim::Int { aligned, n, diff } => (a.prim.name(), aligned, n, a.lb, diff),
            Prim::Big { n, diff } => ("Big", true, n, a.lb, diff),
            other => panic!("{other:?}"),
        },
        K::List { size, .. } => ("List", size.al, size.n, size.lo, size.diff),
        other => panic!("{other:?}"),
    })
}

/// X.691 §11.5.7: literal expected (aligned, bits) independent of the production `bitlen`.
fn width(diff: i128) -> (bool, u32) {
    match diff {
        0 => (false, 0),
        1 => (false, 1),
        2..=3 => (false, 2),
        4..=7 => (false, 3),
        8..=15 => (false, 4),
        16..=31 => (false, 5),
        32..=63 => (false, 6),
        64..=127 => (false, 7),
        128..=254 => (false, 8),
        255 => (true, 8),
        _ => (true, 16),
    }
}

fn pairs() -> impl Iterator<Item = (i128, i128)> {
    BOUNDS.iter().flat_map(|&lb| BOUNDS.iter().filter(move |&&ub| lb <= ub).map(move |&ub| (lb, ub)))
}

#[test]
fn a_bit_string_is_coded_by_where_its_size_ends() {
    let old = "TransportLayerAddress ::= BIT STRING (SIZE(1..160, ...))";
    for (lb, ub) in pairs() {
        let got = coding(old, &format!("TransportLayerAddress ::= BIT STRING (SIZE({lb}..{ub}))"), "TransportLayerAddress");
        let (al, n) = width(ub - lb);
        let want = match (lb, ub) {
            (_, 65536..) => ("WBitStr", true, 0, lb, ub - lb),
            (_, _) if lb == ub => (if ub <= 16 { "Bits" } else { "ABits" }, false, 0, ub, 0),
            _ => ("BitStr", al, n, lb, ub - lb),
        };
        assert_eq!(got, Ok(want), "SIZE({lb}..{ub})");
        let extensible = coding(old, &format!("TransportLayerAddress ::= BIT STRING (SIZE({lb}..{ub}, ...))"), "TransportLayerAddress");
        match (lb, ub) {
            (_, _) if lb == ub && ub <= 16 => assert_eq!(extensible, Ok(("XBits", false, 0, ub, 0)), "SIZE({ub}, ...)"),
            (_, _) if lb == ub => assert!(extensible.is_err(), "SIZE({ub}, ...): {extensible:?}"),
            (_, 65536..) => assert!(extensible.is_err(), "SIZE({lb}..{ub}, ...): {extensible:?}"),
            _ => assert_eq!(extensible, Ok(("XBitStr", al, n, lb, ub - lb)), "SIZE({lb}..{ub}, ...)"),
        }
    }
}

#[test]
fn a_length_of_64k_or_more_is_never_a_constrained_one() {
    for (lb, ub) in pairs() {
        let (al, n) = width(ub - lb);
        let octets = coding("PLMNIdentity ::= OCTET STRING (SIZE(3))", &format!("PLMNIdentity ::= OCTET STRING (SIZE({lb}..{ub}))"), "PLMNIdentity");
        let list = coding(
            "PDUSessionResourceToReleaseListHOCmd ::= SEQUENCE (SIZE(1..maxnoofPDUSessions)) OF",
            &format!("PDUSessionResourceToReleaseListHOCmd ::= SEQUENCE (SIZE({lb}..{ub})) OF"),
            "PDUSessionResourceToReleaseListHOCmd",
        );
        match (lb, ub) {
            (_, 65536..) => assert!(octets.is_err() && list.is_err(), "SIZE({lb}..{ub}): {octets:?}, {list:?}"),
            _ => {
                let fixed = (if ub <= 2 { "Octets" } else { "AOctets" }, false, 0, ub, 0);
                assert_eq!(octets, Ok(if lb == ub { fixed } else { ("OctStr", al, n, lb, ub - lb) }), "OCTET STRING (SIZE({lb}..{ub}))");
                assert_eq!(list, Ok(("List", al, n, lb, ub - lb)), "SEQUENCE (SIZE({lb}..{ub})) OF");
            }
        }
    }
}

#[test]
fn a_whole_number_is_coded_by_its_range() {
    for (lb, ub) in pairs() {
        let got = coding("RAN-UE-NGAP-ID ::= INTEGER (0..4294967295)", &format!("RAN-UE-NGAP-ID ::= INTEGER ({lb}..{ub})"), "RAN-UE-NGAP-ID");
        let (al, n) = width(ub - lb);
        match (lb, ub - lb) {
            (_, 0..=65535) => assert_eq!(got, Ok((if al { "AInt" } else { "Int" }, al, n, lb, ub - lb)), "INTEGER ({lb}..{ub})"),
            (0, _) => assert_eq!(got, Ok(("Big", true, 2, 0, 2)), "INTEGER (0..{ub}): a length of one to three octets"),
            _ => assert!(got.is_err(), "INTEGER ({lb}..{ub}): {got:?}"),
        }
    }
}

#[test]
fn the_pdcp_receive_statuses_end_on_either_side_of_64k() {
    let mut g = Gen::build(asn()).unwrap();
    let prim = |g: &Gen, name: &str| match &g.ty(name).unwrap().kind {
        K::Alias(a) => a.prim,
        other => panic!("{other:?}"),
    };
    assert!(matches!(prim(&g, "DRBStatusUL12-receiveStatusOfUL-PDCP-SDUs"), Prim::Sized { name: "BitStr", size } if (size.al, size.n, size.lo, size.diff) == (true, 16, 1, 2047)));
    assert!(matches!(prim(&g, "DRBStatusUL18-receiveStatusOfUL-PDCP-SDUs"), Prim::WBitStr { lo: 1, diff: 131071 }));
    let types = g.files().unwrap().remove(0).1;
    assert!(types.contains("def DRBStatusUL18_receiveStatusOfUL_PDCP_SDUs.read(c: Ap.Cur) -> Ap.Rd(DRBStatusUL18_receiveStatusOfUL_PDCP_SDUs()):\n  Ap.WBitStr.read(1n, 131071n, c)\n"));
    assert!(types.contains("def DRBStatusUL18_receiveStatusOfUL_PDCP_SDUs.write(+v: DRBStatusUL18_receiveStatusOfUL_PDCP_SDUs(), +rem: Nat, +rest: Ap.Bits()) -> Ap.Bits():\n  Ap.UBitStr.write(v, rem, rest)\n"));
    let schema: serde_json::Value = serde_json::from_str(&pmc_tools::ngap::schema::schema(&g)).unwrap();
    assert_eq!(schema["DRBStatusUL18-receiveStatusOfUL-PDCP-SDUs"]["prim"], "WBitStr", "the oracle prints it as a bit string");
}

#[test]
fn a_printable_string_refuses_unaligned_short_and_64k_sizes() {
    let old = "AMFName ::= PrintableString (SIZE(1..150, ...))";
    for (lb, ub) in [(0, 0), (1, 1), (2, 2), (0, 1), (1, 65536), (0, 65536), (65536, 65536)] {
        assert!(coding(old, &format!("AMFName ::= PrintableString (SIZE({lb}..{ub}))"), "AMFName").is_err(), "SIZE({lb}..{ub})");
    }
    assert_eq!(coding(old, "AMFName ::= PrintableString (SIZE(0..2))", "AMFName"), Ok(("Str", false, 2, 0, 2)));
    assert_eq!(coding(old, "AMFName ::= PrintableString (SIZE(3..3))", "AMFName"), Ok(("Str", false, 0, 3, 0)));
    assert_eq!(coding(old, "AMFName ::= PrintableString (SIZE(1..65535, ...))", "AMFName"), Ok(("XStr", true, 16, 1, 65534)));
}

