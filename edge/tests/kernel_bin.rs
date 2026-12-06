//! The compiled kernel behind the edge's own link (`edge::kernel`), replaying
//! the handover capture with two UEs on gNB 1: B is released by its gNB, A
//! moves to gNB 2 by Xn, then gNB 1 goes down, then gNB 2. Every NGAP and PFCP
//! message the kernel sends is decoded here, apart from the kernel's codecs,
//! and its recipient checked: association, stream, AMF and RAN UE NGAP IDs,
//! SEID. Each check is run again on mutated copies of what was sent (another
//! association, ID or SEID, a wrong length) and must fail on every one.
//!
//! Runs when KERNEL_BIN names the binary (`bend kernel/main.bend -o
//! build/kernel`, as scripts/check.nu does); without it the test says so and
//! passes, unless REQUIRE_KERNEL=1.

use std::net::{Ipv4Addr, TcpListener};
use std::path::Path;

use edge::config::Config;
use edge::frame::{self, Action, Event};
use edge::kernel::{Link, Process};
use serde_json::Value;

/// The captured RAND, the captured uplink TEID at 20 and local SEID 6 at 24.
const ENTROPY: [u8; 32] = [241, 242, 186, 93, 34, 185, 229, 167, 11, 146, 225, 106, 25, 144, 34, 79, 0, 0, 0, 7, 0, 0, 104, 224, 0, 0, 0, 6, 0, 0, 0, 0];
const LOCAL_SEID: u64 = 6;
/// The UP SEID the UPF answers with, put in place of the captured one so that
/// it differs from every other number in play.
const UP_SEID: u64 = 0x1122_3344_5566_7788;

// NGAP, as far as recipients go
// -----------------------------

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (head, tail) = self.0.split_at_checked(n).ok_or(format!("{n} octets wanted, {} left", self.0.len()))?;
        self.0 = tail;
        Ok(head)
    }

    fn u8(&mut self) -> Result<u8, String> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> Result<u16, String> {
        Ok(u16::from_be_bytes(self.take(2)?.try_into().unwrap()))
    }

    fn uint(&mut self, n: usize) -> Result<u64, String> {
        Ok(self.take(n)?.iter().fold(0, |acc, &b| acc << 8 | u64::from(b)))
    }

    /// An APER length determinant, unfragmented (X.691 §11.9.3.6-7).
    fn len(&mut self) -> Result<usize, String> {
        match self.u8()? {
            n @ 0..=0x7F => Ok(usize::from(n)),
            hi @ 0x80..=0xBF => Ok(usize::from(hi & 0x3F) << 8 | usize::from(self.u8()?)),
            _ => Err("a fragmented length".into()),
        }
    }

    fn end(&self) -> Result<(), String> {
        match self.0.len() {
            0 => Ok(()),
            n => Err(format!("{n} octets left over")),
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
struct Ie {
    id: u16,
    crit: u8,
    value: Vec<u8>,
}

/// An NGAP-PDU: its kind (0 initiating, 1 successful, 2 unsuccessful), procedure
/// code, criticality and protocol IEs, each value left encoded.
#[derive(Debug, Clone, PartialEq)]
struct Pdu {
    kind: u8,
    code: u8,
    crit: u8,
    ies: Vec<Ie>,
}

fn ngap(bytes: &[u8]) -> Result<Pdu, String> {
    let mut r = Reader(bytes);
    let first = r.u8()?;
    let (kind, code, crit) = (first >> 5, r.u8()?, r.u8()?);
    if first & 0x9F != 0 || kind > 2 || crit & 0x3F != 0 || crit > 0x80 {
        return Err(format!("not an NGAP-PDU header: {:02x?}", &bytes[..3]));
    }
    let n = r.len()?;
    let mut v = Reader(r.take(n)?);
    r.end()?;
    if v.u8()? != 0 {
        return Err("the message's extension bit or padding is set".into());
    }
    let count = v.u16()?;
    let mut ies = Vec::new();
    for _ in 0..count {
        let (id, crit) = (v.u16()?, v.u8()?);
        let n = v.len()?;
        ies.push(Ie { id, crit, value: v.take(n)?.to_vec() });
    }
    v.end()?;
    Ok(Pdu { kind, code, crit, ies })
}

fn len_bytes(n: usize) -> Vec<u8> {
    match u8::try_from(n) {
        Ok(n @ 0..=0x7F) => vec![n],
        _ => u16::try_from(n | 0x8000).expect("under 16384").to_be_bytes().to_vec(),
    }
}

fn ngap_bytes(p: &Pdu) -> Vec<u8> {
    let mut value = vec![0];
    value.extend(u16::try_from(p.ies.len()).unwrap().to_be_bytes());
    for ie in &p.ies {
        value.extend(ie.id.to_be_bytes());
        value.push(ie.crit);
        value.extend(len_bytes(ie.value.len()));
        value.extend(&ie.value);
    }
    let mut out = vec![p.kind << 5, p.code, p.crit];
    out.extend(len_bytes(value.len()));
    out.extend(value);
    out
}

/// An APER whole number whose octet count, less one, takes the first `bits`
/// bits: AMF-UE-NGAP-ID 3, RAN-UE-NGAP-ID 2.
fn id_of(value: &[u8], bits: u32) -> Result<u64, String> {
    let mut r = Reader(value);
    let first = r.u8()?;
    if first & (0xFF >> bits) != 0 {
        return Err(format!("padding set in {value:02x?}"));
    }
    let id = r.uint(usize::from(first >> (8 - bits)) + 1)?;
    r.end()?;
    Ok(id)
}

fn octets(id: u64) -> Vec<u8> {
    let bytes = id.to_be_bytes();
    let first = bytes.iter().position(|&b| b != 0).unwrap_or(7);
    bytes[first..].to_vec()
}

fn id_value(id: u64, bits: u32) -> Vec<u8> {
    let o = octets(id);
    [vec![u8::try_from(o.len() - 1).unwrap() << (8 - bits)], o].concat()
}

/// UE-NGAP-IDs (IE 114) as its uE-NGAP-ID-pair, the one alternative the kernel sends.
fn pair_of(value: &[u8]) -> Result<(u64, u64), String> {
    let mut r = Reader(value);
    let first = r.u8()?;
    if first & 0xF1 != 0 {
        return Err(format!("UE-NGAP-IDs is not a plain pair: {value:02x?}"));
    }
    let amf = r.uint(usize::from(first >> 1) + 1)?;
    Ok((amf, id_of(r.0, 2)?))
}

fn pair_value(amf: u64, ran: u64) -> Vec<u8> {
    let o = octets(amf);
    [vec![u8::try_from(o.len() - 1).unwrap() << 1], o, id_value(ran, 2)].concat()
}

fn ie(p: &Pdu, id: u16) -> Result<Option<&[u8]>, String> {
    let mut found = p.ies.iter().filter(|ie| ie.id == id);
    match (found.next(), found.next()) {
        (one, None) => Ok(one.map(|ie| ie.value.as_slice())),
        _ => Err(format!("IE {id} twice")),
    }
}

/// The AMF and RAN UE NGAP IDs a PDU names: IEs 10 and 85, or the pair of IE 114.
fn ids(p: &Pdu) -> Result<(u64, u64), String> {
    match (ie(p, 10)?, ie(p, 85)?, ie(p, 114)?) {
        (Some(amf), Some(ran), None) => Ok((id_of(amf, 3)?, id_of(ran, 2)?)),
        (None, None, Some(pair)) => pair_of(pair),
        _ => Err(format!("procedure {} names no UE", p.code)),
    }
}

fn with_ids(p: &Pdu, amf: u64, ran: u64) -> Pdu {
    let ies = p.ies.iter().map(|ie| match ie.id {
        10 => Ie { value: id_value(amf, 3), ..ie.clone() },
        85 => Ie { value: id_value(ran, 2), ..ie.clone() },
        114 => Ie { value: pair_value(amf, ran), ..ie.clone() },
        _ => ie.clone(),
    });
    Pdu { ies: ies.collect(), ..p.clone() }
}

// PFCP header and IEs
// -------------------

#[derive(Debug, Clone, PartialEq)]
struct Pfcp {
    kind: u8,
    seid: Option<u64>,
    seq: u32,
    ies: Vec<(u16, Vec<u8>)>,
}

fn pfcp(bytes: &[u8]) -> Result<Pfcp, String> {
    let mut r = Reader(bytes);
    let (flags, kind, len) = (r.u8()?, r.u8()?, usize::from(r.u16()?));
    if flags & 0xFE != 0x20 {
        return Err(format!("flags {flags:#04x}: not version 1 with no MP"));
    }
    if len != r.0.len() {
        return Err(format!("length {len}, {} octets follow", r.0.len()));
    }
    let seid = if flags & 1 == 1 { Some(r.uint(8)?) } else { None };
    let seq = u32::try_from(r.uint(3)?).unwrap();
    if r.u8()? != 0 {
        return Err("the spare octet is set".into());
    }
    let mut ies = Vec::new();
    while !r.0.is_empty() {
        let (t, n) = (r.u16()?, usize::from(r.u16()?));
        ies.push((t, r.take(n)?.to_vec()));
    }
    Ok(Pfcp { kind, seid, seq, ies })
}

fn pfcp_bytes(p: &Pfcp) -> Vec<u8> {
    let mut body: Vec<u8> = p.seid.map(u64::to_be_bytes).iter().flatten().copied().collect();
    body.extend(&p.seq.to_be_bytes()[1..]);
    body.push(0);
    for (t, v) in &p.ies {
        body.extend(t.to_be_bytes());
        body.extend(u16::try_from(v.len()).unwrap().to_be_bytes());
        body.extend(v);
    }
    let mut out = vec![0x20 | u8::from(p.seid.is_some()), p.kind];
    out.extend(u16::try_from(body.len()).unwrap().to_be_bytes());
    out.extend(body);
    out
}

/// The SEID of an F-SEID (IE 57): flags, then eight octets.
fn fseid(p: &Pfcp) -> Option<u64> {
    let (_, v) = p.ies.iter().find(|(t, _)| *t == 57)?;
    Some(u64::from_be_bytes(v.get(1..9)?.try_into().ok()?))
}

// Checks, and the mutants each must refuse
// ----------------------------------------

#[derive(Clone, Copy, Debug)]
struct Ue {
    assoc: u32,
    stream: u16,
    amf: u64,
    ran: u64,
}

/// An NGAP message of `(kind, code)` to `ue`, on its association and stream, naming its IDs.
fn to_ue(a: &Action, kind: u8, code: u8, ue: Ue) -> Result<(), String> {
    let Action::NgapSend { assoc, stream, bytes } = a else { return Err(format!("not an NGAP send: {a:?}")) };
    if (*assoc, *stream) != (ue.assoc, ue.stream) {
        return Err(format!("to association {assoc} stream {stream}, not {} {}", ue.assoc, ue.stream));
    }
    let p = ngap(bytes)?;
    if (p.kind, p.code) != (kind, code) {
        return Err(format!("NGAP ({}, {}), not ({kind}, {code})", p.kind, p.code));
    }
    let named = ids(&p)?;
    if named != (ue.amf, ue.ran) {
        return Err(format!("names UE {named:?}, not ({}, {})", ue.amf, ue.ran));
    }
    Ok(())
}

/// A PFCP message of `kind` with header SEID `seid` (none for a node message).
fn to_upf(a: &Action, kind: u8, seid: Option<u64>) -> Result<Pfcp, String> {
    let Action::PfcpSend(bytes) = a else { return Err(format!("not a PFCP send: {a:?}")) };
    let p = pfcp(bytes)?;
    if (p.kind, p.seid) != (kind, seid) {
        return Err(format!("PFCP type {} SEID {:?}, not {kind} {seid:?}", p.kind, p.seid));
    }
    Ok(p)
}

fn mutants(a: &Action) -> Vec<(&'static str, Action)> {
    let longer = |b: &[u8], at: usize| {
        let mut b = b.to_vec();
        b[at] = b[at].wrapping_add(1);
        b
    };
    match a {
        Action::NgapSend { assoc, stream, bytes } => {
            let send = |bytes: Vec<u8>| Action::NgapSend { assoc: *assoc, stream: *stream, bytes };
            let mut out = vec![
                ("another association", Action::NgapSend { assoc: assoc.wrapping_add(1), stream: *stream, bytes: bytes.clone() }),
                ("another stream", Action::NgapSend { assoc: *assoc, stream: stream.wrapping_add(1), bytes: bytes.clone() }),
                ("a longer PDU length", send(longer(bytes, 3))),
                ("an octet short", send(bytes[..bytes.len() - 1].to_vec())),
            ];
            if let Some((p, (amf, ran))) = ngap(bytes).ok().and_then(|p| ids(&p).ok().map(|i| (p, i))) {
                out.push(("another AMF UE NGAP ID", send(ngap_bytes(&with_ids(&p, amf + 2, ran)))));
                out.push(("another RAN UE NGAP ID", send(ngap_bytes(&with_ids(&p, amf, ran + 1)))));
            }
            out
        }
        Action::PfcpSend(bytes) => {
            let mut out = vec![("a longer PFCP length", Action::PfcpSend(longer(bytes, 3))), ("an octet short", Action::PfcpSend(bytes[..bytes.len() - 1].to_vec()))];
            if let Ok(p @ Pfcp { seid: Some(seid), .. }) = pfcp(bytes) {
                out.push(("another SEID", Action::PfcpSend(pfcp_bytes(&Pfcp { seid: Some(seid ^ 1), ..p }))));
            }
            out
        }
        _ => Vec::new(),
    }
}

/// `check` holds of `a`, and of none of its mutants.
fn holds<T>(what: &str, a: &Action, check: impl Fn(&Action) -> Result<T, String>) -> T {
    let out = check(a).unwrap_or_else(|e| panic!("{what}: {e}"));
    for (how, m) in mutants(a) {
        assert!(check(&m).is_err(), "{what}: the check passed on a copy with {how}");
    }
    out
}

fn ngap_sends(actions: &[Action]) -> Vec<&Action> {
    actions.iter().filter(|a| matches!(a, Action::NgapSend { .. })).collect()
}

fn pfcp_sends(actions: &[Action]) -> Vec<&Action> {
    actions.iter().filter(|a| matches!(a, Action::PfcpSend(_))).collect()
}

fn one<'a>(what: &str, sends: Vec<&'a Action>) -> &'a Action {
    match sends.as_slice() {
        [a] => a,
        _ => panic!("{what}: {} sends, one wanted: {sends:?}", sends.len()),
    }
}

// The run
// -------

struct Capture(Vec<Value>);

impl Capture {
    fn hex(&self, i: usize) -> Vec<u8> {
        let s = self.0[i]["hex"].as_str().unwrap();
        (0..s.len()).step_by(2).map(|j| u8::from_str_radix(&s[j..j + 2], 16).unwrap()).collect()
    }

    fn ngap(&self, i: usize) -> Pdu {
        ngap(&self.hex(i)).unwrap()
    }

    /// The captured answer `i`, under `seq`, with our SEID in its header and
    /// `UP_SEID` in its F-SEID.
    fn answer(&self, i: usize, seq: u32) -> Event {
        let mut p = pfcp(&self.hex(i)).unwrap();
        p.seq = seq;
        p.seid = p.seid.map(|_| LOCAL_SEID);
        for (t, v) in &mut p.ies {
            if *t == 57 {
                v[1..9].copy_from_slice(&UP_SEID.to_be_bytes());
            }
        }
        Event::PfcpData(pfcp_bytes(&p))
    }
}

struct Kernel {
    link: Link,
    _process: Process,
}

impl Kernel {
    fn step(&mut self, event: Event) -> Vec<Action> {
        self.link.step(&ENTROPY, &event).unwrap_or_else(|e| panic!("{event:?}: {e}"))
    }

    fn on(&mut self, assoc: u32, stream: u16, bytes: Vec<u8>) -> Vec<Action> {
        self.step(Event::NgapData { assoc, stream, bytes })
    }
}

fn free_port() -> u16 {
    TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap().local_addr().unwrap().port()
}

#[test]
fn the_compiled_kernel_addresses_every_message_to_its_ue() {
    let Ok(path) = std::env::var("KERNEL_BIN") else {
        assert!(std::env::var("REQUIRE_KERNEL").as_deref() != Ok("1"), "REQUIRE_KERNEL=1 and no KERNEL_BIN");
        println!("SKIP: KERNEL_BIN names no kernel binary");
        return;
    };
    let doc: Value = serde_json::from_str(&std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/../test-vectors/capture/handover.json")).unwrap()).unwrap();
    let cap = Capture(doc["messages"].as_array().unwrap().clone());

    // The decoders read every captured message back to its bytes.
    for (i, m) in cap.0.iter().enumerate() {
        match m["protocol"].as_str() {
            Some("NGAP") => assert_eq!(ngap_bytes(&cap.ngap(i)), cap.hex(i), "NGAP message {i}"),
            Some("PFCP") => assert_eq!(pfcp_bytes(&pfcp(&cap.hex(i)).unwrap()), cap.hex(i), "PFCP message {i}"),
            _ => {}
        }
    }

    // The capture bench (edge/config.example.toml), with NEA0 and the captured SQN.
    let mut config = Config::load(Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/config.example.toml"))).unwrap();
    config.nas.ciphering = vec![0];
    config.subscriber[0].sqn = "000000000020".into();
    let (process, link) = Process::spawn(&path, free_port(), || {}).unwrap();
    let mut k = Kernel { link, _process: process };

    let actions = k.step(Event::Config(config.tlvs().unwrap()));
    let setup = holds("Association Setup Request", one("Config", pfcp_sends(&actions)), |a| to_upf(a, 5, None));
    let mut answer = pfcp(&cap.hex(1)).unwrap();
    answer.seq = setup.seq;
    assert!(ngap_sends(&k.step(Event::PfcpData(pfcp_bytes(&answer)))).is_empty());

    for (assoc, request) in [(1, 8), (2, 10)] {
        assert!(k.step(Event::NgapAssocUp(assoc)).is_empty());
        let actions = k.on(assoc, 0, cap.hex(request));
        let response = one("NG Setup", ngap_sends(&actions));
        let on_assoc = |a: &Action| match a {
            Action::NgapSend { assoc: to, stream: 0, bytes } if *to == assoc && ngap(bytes)? == cap.ngap(9) => Ok(()),
            _ => Err(format!("not the captured NG Setup Response on association {assoc}: {a:?}")),
        };
        holds("NG Setup Response", response, on_assoc);
    }

    // UE A registers on gNB 1, stream 1, and sets up a PDU session.
    let a = Ue { assoc: 1, stream: 1, amf: 1, ran: 1 };
    for (request, answer) in [(12, Some(4)), (16, Some(4)), (20, Some(14)), (25, None), (26, None)] {
        let actions = k.on(1, 1, cap.hex(request));
        for send in ngap_sends(&actions) {
            let p = ngap(match send {
                Action::NgapSend { bytes, .. } => bytes,
                _ => unreachable!(),
            })
            .unwrap();
            holds("to UE A", send, |s| to_ue(s, 0, p.code, a));
        }
        if let Some(code) = answer {
            holds("UE A's answer", one("registration", ngap_sends(&actions)), |s| to_ue(s, 0, code, a));
        }
        assert!(pfcp_sends(&actions).is_empty(), "message {request}: PFCP {actions:?}");
    }
    let actions = k.on(1, 1, cap.hex(28));
    let establish = holds("Session Establishment Request", one("PDU session", pfcp_sends(&actions)), |s| to_upf(s, 50, Some(0)));
    assert_eq!(fseid(&establish), Some(LOCAL_SEID), "the CP F-SEID");
    let actions = k.step(cap.answer(36, establish.seq));
    holds("PDU Session Resource Setup Request", one("Establishment Response", ngap_sends(&actions)), |s| to_ue(s, 0, 29, a));
    let actions = k.on(1, 1, cap.hex(40));
    let modify = holds("Session Modification Request", one("Setup Response", pfcp_sends(&actions)), |s| to_upf(s, 52, Some(UP_SEID)));
    assert!(ngap_sends(&k.step(cap.answer(42, modify.seq))).is_empty());

    // UE B: the same Registration Request from another RAN-UE-NGAP-ID, stream 2.
    let mut initial = cap.ngap(12);
    initial.ies.iter_mut().filter(|ie| ie.id == 85).for_each(|ie| ie.value = id_value(2, 2));
    let actions = k.on(1, 2, ngap_bytes(&initial));
    let challenge = one("UE B's Registration Request", ngap_sends(&actions));
    let Action::NgapSend { bytes, .. } = challenge else { unreachable!() };
    let (amf_b, _) = ids(&ngap(bytes).unwrap()).unwrap();
    assert_ne!(amf_b, a.amf, "UE B under UE A's AMF-UE-NGAP-ID");
    let b = Ue { assoc: 1, stream: 2, amf: amf_b, ran: 2 };
    holds("UE B's Authentication Request", challenge, |s| to_ue(s, 0, 4, b));

    // B's gNB releases it: the command names B, and the complete forgets it.
    let cause = cap.ngap(64).ies.into_iter().find(|ie| ie.id == 15).unwrap();
    let request = Pdu { kind: 0, code: 42, crit: 0x40, ies: vec![Ie { id: 10, crit: 0, value: id_value(b.amf, 3) }, Ie { id: 85, crit: 0, value: id_value(b.ran, 2) }, cause] };
    let actions = k.on(1, 2, ngap_bytes(&request));
    holds("UE Context Release Command", one("Release Request", ngap_sends(&actions)), |s| to_ue(s, 0, 41, b));
    let actions = k.on(1, 2, ngap_bytes(&with_ids(&cap.ngap(65), b.amf, b.ran)));
    assert!(ngap_sends(&actions).is_empty() && pfcp_sends(&actions).is_empty(), "Release Complete: {actions:?}");
    let actions = k.on(1, 2, ngap_bytes(&with_ids(&cap.ngap(16), b.amf, b.ran)));
    assert!(pfcp_sends(&actions).is_empty(), "B gone: {actions:?}");
    for send in ngap_sends(&actions) {
        let Action::NgapSend { bytes, .. } = send else { unreachable!() };
        let p = ngap(bytes).unwrap();
        assert_eq!((p.kind, p.code), (0, 9), "B gone: only an Error Indication may answer, not {p:?}");
    }

    // Xn: gNB 2 takes A, its downlink moved at the UPF under A's SEID.
    let switch = cap.ngap(51);
    let a2 = Ue { assoc: 2, stream: 3, amf: a.amf, ran: id_of(ie(&switch, 85).unwrap().unwrap(), 2).unwrap() };
    let actions = k.on(2, 3, ngap_bytes(&switch));
    let modify = holds("Path Switch's Session Modification Request", one("Path Switch Request", pfcp_sends(&actions)), |s| to_upf(s, 52, Some(UP_SEID)));
    assert!(ngap_sends(&actions).is_empty(), "Path Switch Request before the UPF answers: {actions:?}");
    let actions = k.step(cap.answer(53, modify.seq));
    holds("Path Switch Request Acknowledge", one("Modification Response", ngap_sends(&actions)), |s| to_ue(s, 1, 25, a2));

    // gNB 1 goes: A is gNB 2's now, so nothing is sent for it.
    let actions = k.step(Event::NgapAssocDown(1));
    assert!(ngap_sends(&actions).is_empty() && pfcp_sends(&actions).is_empty(), "gNB 1 down after Xn: {actions:?}");

    // gNB 2 goes: A's session is deleted at the UPF under its SEID.
    let actions = k.step(Event::NgapAssocDown(2));
    assert!(ngap_sends(&actions).is_empty(), "gNB 2 down: {actions:?}");
    holds("Session Deletion Request", one("gNB 2 down", pfcp_sends(&actions)), |s| to_upf(s, 54, Some(UP_SEID)));
    println!("one context and one session given up in {} octets of Actions body", frame::actions_body(&actions).unwrap().len());
}
