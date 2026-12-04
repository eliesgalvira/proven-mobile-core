//! Turns a capture into its vectors JSON.
//!
//! Bytes come from this crate's own parsing of pcapng, Ethernet, IPv4, SCTP DATA chunks and UDP,
//! plus the top level of NGAP APER, the NAS security header and PFCP TLVs. tshark (Wireshark 4.6)
//! only supplies human-readable names and the location of NAS-PDUs nested deep inside NGAP, each
//! of which must be in the NGAP bytes parsed here.
//!
//! The crypto chain (Milenage, RES*, KAUSF..KAMF, K_NASint, K_gNB, NIA2 MACs, SUCI Profile A) is
//! recomputed from K, OPc and the home-network key and checked against the captured bytes:
//! AUTN's MAC-A, the UE's RES*, every NAS MAC, the K_gNB in InitialContextSetupRequest and the
//! SUCI MAC tag. Every NH sent in a Security Context (Path Switch Request Acknowledge, Handover
//! Request) is placed on the NH chain from K_AMF and K_gNB, at a position whose NCC it carries.
//! A mismatch is an error.

use super::crypto::{aes_ctr, hmac_sha256, kdf, low, milenage, nia2, x963_kdf, xor, Block};
use super::tshark::{self, each, nas_ies};
use super::wire::{self, gtpu, nas_optional, ngap, pfcp, pfcp_ies, segments, NgapIe, Segment, Transport, GTPU_PORT, PFCP_PORT};
use crate::cursor::Cursor;
use crate::pyfmt::float_repr;
use crate::repo::read;
use crate::rx;
use base64::engine::general_purpose::STANDARD;
use base64::Engine;
use serde::Serialize;
use serde_json::{json, Map, Number, Value};
use sha2::{Digest, Sha256};
use std::net::Ipv4Addr;
use std::path::Path;
use x25519_dalek::{PublicKey, StaticSecret};

type Result<T> = std::result::Result<T, String>;

const NGAP_PPID: u32 = 60;
const SMF: Ipv4Addr = Ipv4Addr::new(10, 33, 0, 12);
const GNB1: Ipv4Addr = Ipv4Addr::new(10, 33, 0, 30);
const GNB2: Ipv4Addr = Ipv4Addr::new(10, 33, 0, 31);
const PLMN: [&str; 2] = ["001", "01"];
const SERVING_NETWORK: &str = "5G:mnc001.mcc001.3gppnetwork.org";
/// Security Context and Security Key, and the procedure that carries the first K_gNB.
const SECURITY_CONTEXT: u16 = 93;
const SECURITY_KEY: u16 = 94;
const INITIAL_CONTEXT_SETUP: u8 = 14;

const REGISTRATION_REQUEST: u8 = 0x41;
const AUTHENTICATION_REQUEST: u8 = 0x56;
const AUTHENTICATION_RESPONSE: u8 = 0x57;
const SECURITY_MODE_COMMAND: u8 = 0x5d;
const SECURITY_MODE_COMPLETE: u8 = 0x5e;
const UL_NAS_TRANSPORT: u8 = 0x67;
const DL_NAS_TRANSPORT: u8 = 0x68;
const SESSION_ESTABLISHMENT_ACCEPT: u8 = 0xc2;

/// What sets one capture apart: the bench is otherwise the same.
struct Scenario {
    description: &'static str,
    gnbs: &'static [Ipv4Addr],
    simulator: &'static str,
    rrc: &'static str,
}

fn scenario(name: &str) -> Result<Scenario> {
    match name {
        "registration" => Ok(Scenario {
            description: "UERANSIM 3.3.0 UE registration + IPv4 PDU session against Open5GS 2.8.0 \
                          (AMF/SMF) and eUPF v0.7.2, captured on the Docker bridge. NAS ciphering NEA0, \
                          integrity NIA2, SUCI Profile A. See NOTES.md and INVENTORY.md.",
            gnbs: &[GNB1],
            simulator: "UERANSIM",
            rrc: "RRC: UERANSIM's radio link is simulated over UDP 4997 and was not captured",
        }),
        "handover" => Ok(Scenario {
            description: "PacketRusher v2.0.0 (patched to send Handover Cancel) UE registration + IPv4 PDU \
                          session on gNB 1, Xn handover to gNB 2 (Path Switch), N2 handover back to gNB 1 \
                          cancelled after the Handover Command, then N2 handover back to gNB 1, against \
                          Open5GS 2.8.0 (AMF/SMF) and eUPF v0.7.2, captured on the Docker bridge. NAS \
                          ciphering NEA0, integrity NIA2, SUCI Profile A. See NOTES.md.",
            gnbs: &[GNB1, GNB2],
            simulator: "PacketRusher",
            rrc: "RRC and Xn: PacketRusher simulates the radio and the gNB-to-gNB link inside one process",
        }),
        _ => Err(format!("{name} is neither registration nor handover")),
    }
}

/// The scenario's entry in `network`: its one gNB, or all of them.
fn gnbs(scenario: &Scenario) -> (&'static str, Value) {
    let gnb = |(i, ip): (usize, &Ipv4Addr)| json!({"ip": ip, "gnb_id": format!("{:#08x}", i + 1), "gnb_id_bits": 32, "nci": format!("{:#011x}", (i + 1) << 4)});
    let mut all: Vec<Value> = scenario.gnbs.iter().enumerate().map(gnb).collect();
    if all.len() == 1 {
        ("gnb", all.remove(0))
    } else {
        ("gnbs", all.into())
    }
}

fn security_header(kind: u8) -> String {
    let names = [
        "plain",
        "integrity protected",
        "integrity protected and ciphered",
        "integrity protected with new 5G NAS security context",
        "integrity protected and ciphered with new 5G NAS security context",
    ];
    names.get(usize::from(kind)).map_or_else(|| kind.to_string(), |n| n.to_string())
}

fn mm_message(kind: u8) -> String {
    let name = match kind {
        REGISTRATION_REQUEST => "Registration request",
        0x42 => "Registration accept",
        0x43 => "Registration complete",
        0x44 => "Registration reject",
        0x45 => "Deregistration request (UE originating)",
        0x46 => "Deregistration accept (UE originating)",
        0x4c => "Service request",
        0x54 => "Configuration update command",
        0x55 => "Configuration update complete",
        AUTHENTICATION_REQUEST => "Authentication request",
        AUTHENTICATION_RESPONSE => "Authentication response",
        0x58 => "Authentication reject",
        0x59 => "Authentication failure",
        0x5a => "Authentication result",
        0x5b => "Identity request",
        0x5c => "Identity response",
        SECURITY_MODE_COMMAND => "Security mode command",
        SECURITY_MODE_COMPLETE => "Security mode complete",
        0x5f => "Security mode reject",
        0x64 => "5GMM status",
        UL_NAS_TRANSPORT => "UL NAS transport",
        DL_NAS_TRANSPORT => "DL NAS transport",
        _ => return format!("{kind:#x}"),
    };
    name.into()
}

fn sm_message(kind: u8) -> String {
    let name = match kind {
        0xc1 => "PDU session establishment request",
        SESSION_ESTABLISHMENT_ACCEPT => "PDU session establishment accept",
        0xc3 => "PDU session establishment reject",
        0xc9 => "PDU session modification request",
        0xcb => "PDU session modification command",
        0xd1 => "PDU session release request",
        0xd3 => "PDU session release command",
        0xd6 => "5GSM status",
        _ => return format!("{kind:#x}"),
    };
    name.into()
}

fn pfcp_message(kind: u8) -> String {
    let name = match kind {
        1 => "Heartbeat Request",
        2 => "Heartbeat Response",
        5 => "Association Setup Request",
        6 => "Association Setup Response",
        50 => "Session Establishment Request",
        51 => "Session Establishment Response",
        52 => "Session Modification Request",
        53 => "Session Modification Response",
        54 => "Session Deletion Request",
        55 => "Session Deletion Response",
        56 => "Session Report Request",
        57 => "Session Report Response",
        _ => return kind.to_string(),
    };
    name.into()
}

/// What the crypto chain reads of a message.
enum Content<'a> {
    Ngap { starts_context: bool, ies: Vec<NgapIe<'a>> },
    Mm { plain: &'a [u8], protected: Option<&'a [u8]>, uplink: bool },
    Sm { plain: &'a [u8] },
    Other,
}

/// A message's entry in the vectors, and its content.
struct Message<'a> {
    entry: Map<String, Value>,
    content: Content<'a>,
}

#[derive(Default)]
struct Messages<'a>(Vec<Message<'a>>);

impl<'a> Messages<'a> {
    /// Adds a message whose entry is `place`'s fields and then its own, and gives its index.
    fn add(&mut self, place: &Map<String, Value>, fields: Value, content: Content<'a>) -> usize {
        let index = self.0.len();
        let Value::Object(fields) = fields else { unreachable!("an entry is an object") };
        let entry = [("index".to_string(), json!(index))].into_iter().chain(place.clone()).chain(fields).collect();
        self.0.push(Message { entry, content });
        index
    }

    fn mm(&self) -> impl Iterator<Item = (&Message<'a>, &'a [u8], Option<&'a [u8]>, bool)> {
        self.0.iter().filter_map(|m| match m.content {
            Content::Mm { plain, protected, uplink } => Some((m, plain, protected, uplink)),
            _ => None,
        })
    }

    /// The first 5GMM message of this type, plain, from its first IE on.
    fn first_mm(&self, kind: u8) -> Result<Cursor<'a>> {
        self.mm().find(|(_, plain, ..)| plain[2] == kind).map(|(_, plain, ..)| Cursor(&plain[3..])).ok_or_else(|| format!("no {} in the capture", mm_message(kind)))
    }

    fn ngap(&self) -> impl Iterator<Item = (&Message<'a>, bool, &Vec<NgapIe<'a>>)> {
        self.0.iter().filter_map(|m| match &m.content {
            Content::Ngap { starts_context, ies } => Some((m, *starts_context, ies)),
            _ => None,
        })
    }

    /// Adds a NAS-PDU, and the NAS message it contains if any.
    fn add_nas(&mut self, place: &Map<String, Value>, carried_in: usize, uplink: bool, pdu: &'a [u8], tree: &Value) -> Result<()> {
        let mut rest = Cursor(pdu);
        rest.take(1)?;
        let security = rest.u8()? & 0x0f;
        let direction = if uplink { "UL" } else { "DL" };
        let mut fields = json!({"protocol": "NAS-5GMM", "direction": direction, "carried_in": carried_in,
            "security_header_type": security, "security_header": security_header(security)});
        let (plain, protected) = if security == 0 {
            (pdu, None)
        } else {
            fields["outer_hex"] = json!(hex::encode(pdu));
            fields["mac"] = json!(hex::encode(rest.take(4)?));
            fields["nas_sequence_number"] = json!(rest.u8()?);
            (rest.0, Some(pdu))
        };
        let plain_tree = &tree["Plain NAS 5GS Message"];
        let mut body = Cursor(plain);
        body.take(2)?;
        let kind = body.u8()?;
        fields["plaintext_hex"] = json!(hex::encode(plain));
        fields["message_type"] = json!(kind);
        fields["message"] = json!(mm_message(kind));
        fields["ies"] = nas_ies(plain_tree).into();
        let is_transport = [UL_NAS_TRANSPORT, DL_NAS_TRANSPORT].contains(&kind);
        let container = if is_transport { body.u8()? & 0x0f } else { 0 };
        if is_transport {
            fields["payload_container_type"] = json!(container);
        }
        let index = self.add(place, fields, Content::Mm { plain, protected, uplink });
        if container == 1 {
            let payload = body.sized(2)?;
            let mut header = Cursor(payload);
            header.take(1)?;
            let (session, transaction, kind) = (header.u8()?, header.u8()?, header.u8()?);
            let tree = each(plain_tree.get("Payload container")).first().map_or(&Value::Null, |t| &t["Plain NAS 5GS Message"]);
            let fields = json!({"protocol": "NAS-5GSM", "direction": direction, "carried_in": index, "hex": hex::encode(payload),
                "pdu_session_id": session, "pti": transaction, "message_type": kind, "message": sm_message(kind), "ies": nas_ies(tree)});
            self.add(place, fields, Content::Sm { plain: payload });
        }
        let inner = if kind == SECURITY_MODE_COMPLETE { nas_optional(body.0, None)?.get(&0x71).copied() } else { None };
        if let Some(plain) = inner {
            let kind = *plain.get(2).ok_or("a NAS message container shorter than a header")?;
            let tree = &plain_tree["NAS message container"]["nas-5gs"]["Plain NAS 5GS Message"];
            let fields = json!({"protocol": "NAS-5GMM", "direction": "UL", "carried_in": index, "security_header_type": 0,
                "security_header": "plain (inside NAS message container)", "plaintext_hex": hex::encode(plain),
                "message_type": kind, "message": mm_message(kind), "ies": nas_ies(tree)});
            self.add(place, fields, Content::Mm { plain, protected: None, uplink: true });
        }
        Ok(())
    }

    fn add_ngap(&mut self, place: &Map<String, Value>, segment: &Segment<'a>, stream: u16, uplink: bool, tree: &Value) -> Result<()> {
        let message = ngap(segment.payload)?;
        let names = tshark::ngap(tree).ok_or("no NGAP message in tshark's tree")?;
        if names.ies.len() != message.ies.len() {
            return Err(format!("IE count {} vs tshark {}", message.ies.len(), names.ies.len()));
        }
        let ies: Vec<Value> = message.ies.iter().zip(&names.ies).map(|(ie, name)| json!({"id": ie.id, "name": name, "criticality": ie.criticality})).collect();
        let fields = json!({"protocol": "NGAP", "direction": if uplink { "gNB->AMF" } else { "AMF->gNB" }, "message": names.message,
            "pdu": message.pdu, "procedure_code": message.procedure, "criticality": message.criticality, "sctp_stream": stream,
            "hex": hex::encode(segment.payload), "ies": ies});
        let starts_context = message.procedure == INITIAL_CONTEXT_SETUP && message.pdu == "initiatingMessage";
        let index = self.add(place, fields, Content::Ngap { starts_context, ies: message.ies });
        for (pdu, tree) in names.nas {
            let pdu = hex::decode(pdu).map_err(|e| format!("tshark NAS-PDU: {e}"))?;
            let inside = segment.payload.windows(pdu.len().max(1)).find(|w| *w == pdu).ok_or("tshark NAS-PDU not inside NGAP bytes")?;
            self.add_nas(place, index, uplink, inside, tree)?;
        }
        Ok(())
    }
}

/// Every message of the capture in wire order.
fn messages<'a>(capture: &'a [u8], layers: &[&Value], gnbs: &[Ipv4Addr]) -> Result<Messages<'a>> {
    let packets = wire::packets(capture)?;
    if packets.len() != layers.len() {
        return Err("frame count differs from tshark".into());
    }
    let names = tshark::pfcp(layers);
    let seconds = |microseconds: u64| microseconds as f64 * 1e-6;
    let mut out = Messages::default();
    for (i, ((time, frame), layer)) in packets.iter().zip(layers).enumerate() {
        let frame_error = |e: String| format!("frame {}: {e}", i + 1);
        let time = format!("{:.6}", seconds(*time) - seconds(packets[0].0)).parse().expect("a number");
        let mut ngap_trees = each(layer.get("ngap")).iter();
        for segment in segments(frame).map_err(frame_error)? {
            let place = Map::from_iter([
                ("frame".into(), json!(i + 1)),
                ("time".into(), Value::Number(Number::from_string_unchecked(float_repr(time)))),
                ("src".into(), json!(segment.from)),
                ("dst".into(), json!(segment.to)),
            ]);
            let from_gnb = gnbs.contains(&segment.from);
            match segment.transport {
                Transport::Sctp { stream, protocol: NGAP_PPID } => {
                    let tree = ngap_trees.next().ok_or_else(|| frame_error("tshark NGAP count mismatch".into()))?;
                    out.add_ngap(&place, &segment, stream, from_gnb, tree).map_err(frame_error)?;
                }
                Transport::Udp { ports } if ports.contains(&PFCP_PORT) => {
                    let message = pfcp(segment.payload).map_err(frame_error)?;
                    let mut fields = json!({"protocol": "PFCP", "direction": if segment.from == SMF { "SMF->UPF" } else { "UPF->SMF" },
                        "message": pfcp_message(message.kind), "version": message.flags >> 5, "s": message.flags & 1, "message_type": message.kind});
                    if let Some(seid) = message.seid {
                        fields["seid"] = json!(format!("{seid:016x}"));
                    }
                    fields["sequence"] = json!(message.sequence);
                    fields["hex"] = json!(hex::encode(segment.payload));
                    fields["ies"] = pfcp_ies(message.ies, &names).map_err(frame_error)?.into();
                    out.add(&place, fields, Content::Other);
                }
                Transport::Udp { ports } if ports.contains(&GTPU_PORT) => {
                    let mut fields = json!({"protocol": "GTP-U", "direction": if from_gnb { "gNB->UPF" } else { "UPF->gNB" }});
                    for (key, value) in gtpu(segment.payload).map_err(frame_error)? {
                        fields[key] = value;
                    }
                    fields["hex"] = json!(hex::encode(segment.payload));
                    out.add(&place, fields, Content::Other);
                }
                _ => {}
            }
        }
        if ngap_trees.next().is_some() {
            return Err(frame_error("tshark NGAP count mismatch".into()));
        }
    }
    Ok(out)
}

/// What precedes the key in an X25519 private key (RFC 8410): version 0, algorithm id-X25519 and
/// the heads of two nested OCTET STRINGs.
const X25519_KEY: &[u8] = b"\x30\x2e\x02\x01\x00\x30\x05\x06\x03\x2b\x65\x6e\x04\x22\x04\x20";

/// The subscriber and the home network, as the bench was configured.
struct Configured {
    k: Block,
    opc: Block,
    amf_field: [u8; 2],
    imsi: String,
    sqn: u64,
    home_network: StaticSecret,
}

fn array<const N: usize>(bytes: &[u8]) -> Result<[u8; N]> {
    bytes.try_into().map_err(|_| format!("{} bytes where {N} are expected", bytes.len()))
}

impl Configured {
    fn read(setup: &Path) -> Result<Configured> {
        let subscriber = read(&setup.join("subscriber.js"))?;
        let field = |key: &str| {
            let pattern = rx(&format!(r"{key}: (?:NumberLong\()?'?([0-9A-Fa-f]+)"));
            pattern.captures(&subscriber).map(|c| c[1].to_string()).ok_or_else(|| format!("subscriber.js has no {key}"))
        };
        let bytes = |key: &str| hex::decode(field(key)?).map_err(|e| format!("subscriber.js {key}: {e}"));
        let pem = read(&setup.join("hnet/curve25519-1.key"))?;
        let body: String = pem.lines().filter(|l| !l.starts_with("-----")).collect();
        let der = STANDARD.decode(body).map_err(|e| format!("curve25519-1.key: {e}"))?;
        let key = der.strip_prefix(X25519_KEY).ok_or("curve25519-1.key is not an X25519 private key")?;
        Ok(Configured {
            k: array(&bytes("k")?)?,
            opc: array(&bytes("opc")?)?,
            amf_field: array(&bytes("amf")?)?,
            imsi: field("imsi")?,
            sqn: field("sqn")?.parse().map_err(|e| format!("subscriber.js sqn: {e}"))?,
            home_network: StaticSecret::from(array::<32>(key)?),
        })
    }
}

/// The digits of TS 24.501's BCD, without its fillers.
fn bcd(bytes: &[u8]) -> String {
    bytes.iter().flat_map(|b| [b & 0x0f, b >> 4]).filter(|n| *n != 0x0f).map(|n| n.to_string()).collect()
}

/// The IPv4 address in a PDU session establishment accept's PDU address IE.
fn pdu_address(accept: &[u8]) -> Result<Ipv4Addr> {
    let mut rest = Cursor(accept);
    rest.take(5)?;
    rest.sized(2)?;
    rest.sized(1)?;
    if rest.0.first() == Some(&0x59) {
        rest.take(2)?;
    }
    let (iei, _, kind) = (rest.u8()?, rest.u8()?, rest.u8()?);
    if iei != 0x29 || kind & 7 != 1 {
        return Err("PDU session establishment accept has no IPv4 PDU address after its mandatory IEs".into());
    }
    wire::ipv4(&mut rest)
}

/// `error` unless the check holds.
fn check(holds: bool, error: impl Into<String>) -> Result<()> {
    if holds {
        Ok(())
    } else {
        Err(error.into())
    }
}

/// Recomputes the capture's keys and checks them against its bytes. Gives `secrets` and `checks`,
/// and adds its NAS COUNT to each protected message.
fn secrets(messages: &mut Messages, scenario: &Scenario, configured: &Configured) -> Result<(Value, Map<String, Value>)> {
    let mut checks = Map::new();
    let mut passed = |name: &str, how: String| checks.insert(name.into(), how.into());
    let Configured { k, opc, amf_field, imsi, .. } = configured;

    let mut registration = messages.first_mm(REGISTRATION_REQUEST)?;
    registration.take(1)?;
    let mobile_identity = registration.sized(2)?;
    let mut suci = Cursor(mobile_identity);
    check(suci.u8()? & 7 == 1, "initial Registration request does not carry a SUCI")?;
    suci.take(3)?;
    let routing_indicator = suci.take(2)?;
    let (scheme, key_id) = (suci.u8()? & 0x0f, suci.u8()?);
    let ephemeral: [u8; 32] = array(suci.take(32)?)?;
    let ciphertext = suci.take(suci.0.len().saturating_sub(8))?;
    let tag = suci.0;
    let shared = configured.home_network.diffie_hellman(&PublicKey::from(ephemeral));
    let keys: [u8; 64] = x963_kdf(shared.as_bytes(), &ephemeral);
    let (enc_key, icb, mac_key): (Block, Block, &[u8]) = (array(&keys[..16])?, array(&keys[16..32])?, &keys[32..]);
    check(hmac_sha256(mac_key, ciphertext)[..8] == *tag, "SUCI MAC tag")?;
    let msin = bcd(&aes_ctr(&enc_key, &icb, ciphertext));
    let supi = format!("imsi-{imsi}");
    let decrypted = format!("imsi-{}{msin}", PLMN.concat());
    check(decrypted == supi, format!("SUCI decrypts to {decrypted}, expected {supi}"))?;
    passed("suci_profile_a_mac_and_decrypt", "ok".into());

    let mut request = messages.first_mm(AUTHENTICATION_REQUEST)?;
    let ngksi = request.u8()?;
    let abba = request.sized(1)?;
    let optional = nas_optional(request.0, Some(0x21))?;
    let rand: Block = array(optional.get(&0x21).ok_or("no RAND")?)?;
    let autn: Block = array(optional.get(&0x20).ok_or("no AUTN")?)?;
    let sqn_xor_ak: [u8; 6] = array(&autn[..6])?;
    let autn_amf: [u8; 2] = array(&autn[6..8])?;
    let sqn = xor(sqn_xor_ak, milenage(k, *opc, rand, [0; 6], *amf_field).ak);
    let m = milenage(k, *opc, rand, sqn, autn_amf);
    check(m.mac_a == autn[8..], "AUTN MAC-A")?;
    check(autn_amf == *amf_field, "AUTN AMF field")?;
    check(Cursor(&sqn).number(6)? == configured.sqn, format!("SQN {} is not the subscriber's provisioned {}", hex::encode(sqn), configured.sqn))?;
    passed("autn_mac_a", "ok".into());
    let ck_ik = [m.ck, m.ik].concat();
    let network = SERVING_NETWORK.as_bytes();
    let res_star = low(kdf(&ck_ik, 0x6b, &[network, &rand, &m.res]));
    let response = nas_optional(messages.first_mm(AUTHENTICATION_RESPONSE)?.0, None)?;
    check(response.get(&0x2d) == Some(&&res_star[..]), "RES*")?;
    passed("res_star", "ok".into());
    let hres_star = low(Sha256::digest([rand, res_star].concat()).into());
    let k_ausf = kdf(&ck_ik, 0x6a, &[network, &sqn_xor_ak]);
    let k_seaf = kdf(&k_ausf, 0x6c, &[network]);
    let k_amf = kdf(&k_seaf, 0x6d, &[imsi.as_bytes(), abba]);

    let algorithms = messages.first_mm(SECURITY_MODE_COMMAND)?.u8()?;
    let (nea, nia) = (algorithms >> 4, algorithms & 0x0f);
    let k_nas_enc = low(kdf(&k_amf, 0x69, &[&[1], &[nea]]));
    let k_nas_int = low(kdf(&k_amf, 0x69, &[&[2], &[nia]]));
    check(nia == 2, "selected NIA is not NIA2")?;
    let verifies = |bearer: u8| messages.mm().all(|(_, _, protected, uplink)| protected.is_none_or(|p| nia2(&k_nas_int, p[6].into(), bearer, !uplink, &p[6..]) == p[2..6]));
    let bearer = [1, 0].into_iter().find(|b| verifies(*b)).ok_or("NAS MAC (NIA2) did not verify with BEARER 0 or 1")?;
    let mut counts = Vec::new();
    for message in &mut messages.0 {
        if let Content::Mm { protected: Some(protected), .. } = message.content {
            message.entry.insert("nas_count".into(), json!(protected[6]));
            message.entry.insert("mac_verified".into(), json!(true));
            counts.push(json!({"index": message.entry["index"], "direction": message.entry["direction"], "message": message.entry["message"], "count": protected[6]}));
        }
    }
    passed("nas_mac_nia2", format!("ok ({} messages, BEARER={bearer})", counts.len()));

    let value = |ies: &[NgapIe], id: u16| ies.iter().find(|ie| ie.id == id).map(|ie| ie.value.to_vec());
    let k_gnb = messages.ngap().find(|(_, starts, _)| *starts).and_then(|(_, _, ies)| value(ies, SECURITY_KEY)).ok_or("no K_gNB in the capture")?;
    let uplink_count = (0..4u32).find(|c| kdf(&k_amf, 0x6e, &[&c.to_be_bytes(), &[1]]) == k_gnb[..]).ok_or("K_gNB")?;
    passed("kgnb_from_kamf", format!("ok (UL NAS COUNT {uplink_count})"));

    let next_hops: Vec<Vec<u8>> = std::iter::successors(Some(k_gnb.clone()), |previous| Some(kdf(&k_amf, 0x6f, &[previous]).to_vec())).take(17).collect();
    let mut contexts = Vec::new();
    for (message, _, ies) in messages.ngap() {
        let Some(context) = value(ies, SECURITY_CONTEXT) else {
            continue;
        };
        let (index, name) = (&message.entry["index"], &message.entry["message"]);
        check(context.len() == 33, format!("message {index}: Security Context is not NCC + 256-bit NH"))?;
        let (ncc, nh) = (context[0] >> 3 & 7, &context[1..]);
        let position = (1..next_hops.len()).find(|i| next_hops[*i] == nh).ok_or_else(|| format!("message {index}: NH is not on the chain from K_gNB"))?;
        check(position % 8 == usize::from(ncc), format!("message {index}: NH {position} sent with NCC {ncc}"))?;
        contexts.push(json!({"index": index, "message": name, "ncc": ncc, "nh": hex::encode(nh), "nh_chain_position": position}));
    }
    if !contexts.is_empty() {
        passed("nh_ncc_chain", format!("ok ({} Security Contexts)", contexts.len()));
    }

    let accept = messages.0.iter().find_map(|m| match m.content {
        Content::Sm { plain } if plain[3] == SESSION_ESTABLISHMENT_ACCEPT => Some(plain),
        _ => None,
    });
    let accept = accept.ok_or("no PDU session establishment accept in the capture")?;
    let mut secrets = json!({
        "note": "Values marked 'captured' are on the wire in this capture. 'configured' values come from the \
                 setup files. 'derived' values were computed by setup/extract.py (an independent Python \
                 implementation of TS 35.206 Milenage and TS 33.501 Annex A) and confirmed against captured bytes \
                 as listed under 'checks'. None of them came from the kernel's own code.",
        "supi": {"value": supi, "source": "configured; also the decrypted SUCI"},
        "k": {"value": hex::encode(k), "source": "configured"},
        "opc": {"value": hex::encode(opc), "source": "configured"},
        "amf_field": {"value": hex::encode(amf_field), "source": "configured; equals AUTN octets 7-8"},
        "sqn": {"value": hex::encode(sqn),
                "source": format!("derived: AUTN[0:6] xor AK; equals the Open5GS subscriber's provisioned SQN ({})", configured.sqn),
                "sqn_xor_ak": hex::encode(sqn_xor_ak)},
        "rand": {"value": hex::encode(rand), "source": "captured (Authentication request)"},
        "autn": {"value": hex::encode(autn), "source": "captured (Authentication request)"},
        "abba": {"value": hex::encode(abba), "source": "captured (Authentication request)"},
        "ngksi": {"value": format!("{ngksi:02x}"), "source": "captured (Authentication request octet 4)"},
        "milenage": {"source": "derived", "mac_a": hex::encode(m.mac_a), "res": hex::encode(m.res), "ck": hex::encode(m.ck),
                     "ik": hex::encode(m.ik), "ak": hex::encode(m.ak), "ak_star": hex::encode(m.ak_star), "mac_s": hex::encode(m.mac_s)},
        "res_star": {"value": hex::encode(res_star), "source": "captured (Authentication response) and derived; equal"},
        "hres_star": {"value": hex::encode(hres_star), "source": "derived; HRES*/HXRES* travel only on SBI, not captured"},
        "serving_network_name": SERVING_NETWORK,
        "k_ausf": {"value": hex::encode(k_ausf), "source": "derived"},
        "k_seaf": {"value": hex::encode(k_seaf), "source": "derived"},
        "k_amf": {"value": hex::encode(k_amf), "source": "derived; confirmed by NAS MACs and K_gNB"},
        "k_nas_int": {"value": hex::encode(k_nas_int), "source": "derived; verifies every NAS MAC in the capture"},
        "k_nas_enc": {"value": hex::encode(k_nas_enc), "source": "derived (unused on the wire: NEA0)"},
        "k_gnb": {"value": hex::encode(k_gnb),
                  "source": format!("captured (InitialContextSetupRequest Security Key) and derived from K_AMF with UL NAS COUNT {uplink_count}")},
        "nas_algorithms": {"ciphering": format!("NEA{nea}"), "integrity": format!("NIA{nia}"), "source": "captured (Security mode command)"},
        "nas_bearer_for_mac": bearer,
        "nas_counts": counts,
        "nas_count_overflow": 0,
        "home_network_key": {"scheme": "Profile A (X25519)", "key_id": 1,
                             "private": hex::encode(configured.home_network.to_bytes()),
                             "public": hex::encode(PublicKey::from(&configured.home_network).to_bytes()),
                             "source": "configured (setup/hnet/curve25519-1.key; UE homeNetworkPublicKey)"},
        "suci": {"mobile_identity_hex": hex::encode(mobile_identity), "routing_indicator": bcd(routing_indicator), "protection_scheme": scheme,
                 "home_network_public_key_id": key_id, "ue_ephemeral_public_key": hex::encode(ephemeral),
                 "ciphertext": hex::encode(ciphertext), "mac_tag": hex::encode(tag), "decrypted_msin": msin,
                 "ecies": {"shared_secret": hex::encode(shared.as_bytes()), "enc_key": hex::encode(enc_key), "icb": hex::encode(icb),
                           "mac_key": hex::encode(mac_key)},
                 "ue_ephemeral_private_key": format!("not recoverable ({} generates it per SUCI and does not log it)", scenario.simulator),
                 "source": "captured; ECIES values derived with the home-network private key"},
        "pdu_session": {"pdu_session_id": accept[1], "ue_ipv4": pdu_address(accept)?, "dnn": "internet", "sst": 1},
        "not_recoverable": ["UE ephemeral X25519 private key for the SUCI",
                            "SBI (HTTP/2) messages between AMF, AUSF, UDM, SMF: not captured by design",
                            scenario.rrc],
    });
    if !contexts.is_empty() {
        secrets["handovers"] = json!({
            "source": "captured (Security Context: NCC and NH) and derived: NH_1 = KDF(K_AMF, 0x6F, K_gNB), \
                       NH_i+1 = KDF(K_AMF, 0x6F, NH_i) (TS 33.501 A.10); nh_chain_position is i",
            "security_contexts": contexts});
    }
    Ok((secrets, checks))
}

/// The vectors of a capture, given tshark's JSON for it, and a line on what was checked.
pub fn vectors(name: &str, file_name: &str, capture: &[u8], tshark: &[u8], setup: &Path) -> Result<(String, String)> {
    let scenario = scenario(name)?;
    let configured = Configured::read(setup)?;
    let dissected: Vec<Value> = serde_json::from_slice(tshark).map_err(|e| format!("tshark's JSON: {e}"))?;
    let layers: Vec<&Value> = dissected.iter().map(|p| &p["_source"]["layers"]).collect();
    let mut messages = messages(capture, &layers, scenario.gnbs)?;
    let (secrets, checks) = secrets(&mut messages, &scenario, &configured)?;
    let mut network = json!({"plmn": {"mcc": PLMN[0], "mnc": PLMN[1]}, "tac": 1,
        "amf": {"region_id": 2, "set_id": 1, "pointer": 0, "name": "speck-amf0", "ngap_ip": "10.33.0.11"}});
    let (key, gnbs) = gnbs(&scenario);
    network[key] = gnbs;
    let rest = json!({"smf_n4_ip": SMF, "upf_n4_ip": "10.33.0.20", "upf_n3_ip": "10.33.0.20", "data_network_ip": "10.33.0.40",
        "dnn": "internet", "s_nssai": {"sst": 1}, "ue_pool": "10.45.0.0/16"});
    network.as_object_mut().expect("an object").extend(rest.as_object().expect("an object").clone());
    let summary: Vec<String> = checks.iter().map(|(k, v)| format!("{k}={}", v.as_str().unwrap_or_default())).collect();
    let summary = format!("{} messages; checks: {}", messages.0.len(), summary.join(", "));
    let out = json!({
        "description": scenario.description,
        "pcapng": file_name,
        "pcapng_sha256": hex::encode(Sha256::digest(capture)),
        "network": network,
        "conventions": {
            "direction": "sender->receiver at the interface (gNB, AMF, SMF, UPF); NAS direction is \
                          'UL' (UE->network) or 'DL'.",
            "hex": "lowercase, no separators; NGAP 'hex' is the whole NGAP-PDU (one SCTP DATA chunk, PPID 60); \
                    PFCP and GTP-U 'hex' is the UDP payload.",
            "nas": "Every NAS message gets its own entry after the NGAP message that carries it ('carried_in'). \
                    Protected messages give 'outer_hex' (whole security-protected message) and \
                    'plaintext_hex' (the inner plain 5GMM message). 5GSM messages and the Registration request \
                    inside the NAS message container are separate entries with 'carried_in' pointing at \
                    their 5GMM container.",
            "ies": "NGAP: top-level ProtocolIE ids in wire order. NAS: top-level IE labels as Wireshark 4.6 names \
                    them, with the IEI for optional IEs. PFCP: every IE with its type, nested for grouped IEs.",
        },
        "messages": messages.0.into_iter().map(|m| m.entry).collect::<Vec<_>>(),
        "secrets": secrets,
        "checks": checks,
    });
    let mut text = Vec::new();
    let format = serde_json::ser::PrettyFormatter::with_indent(b" ");
    out.serialize(&mut serde_json::Serializer::with_formatter(&mut text, format)).expect("JSON in memory");
    text.push(b'\n');
    Ok((String::from_utf8(text).expect("JSON is UTF-8"), summary))
}

/// `pmc-tools capture extract`, with this tshark.
pub fn run(tshark: &Path, scenario: &str, capture: &Path, setup: &Path, out: &Path) -> Result<String> {
    let failed = |e: String| format!("capture extract: CHECK FAILED: {e}");
    let bytes = std::fs::read(capture).map_err(|e| format!("{}: {e}", capture.display()))?;
    let file_name = capture.file_name().unwrap_or_default().to_string_lossy();
    let (text, summary) = vectors(scenario, &file_name, &bytes, &tshark::read(tshark, capture)?, setup).map_err(failed)?;
    std::fs::write(out, text).map_err(|e| format!("{}: {e}", out.display()))?;
    Ok(summary)
}
