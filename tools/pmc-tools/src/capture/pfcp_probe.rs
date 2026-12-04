//! Probes eUPF v0.7.2 behaviours the spec kernel depends on.
//!
//! Runs in the Open5GS SMF's network namespace (source IP 10.33.0.12, the associated PFCP peer).
//! Probes, in order (the last one may crash eUPF):
//!
//! 1. `retransmit`: resend the captured Session Establishment Request verbatim (same sequence
//!    number, same CP F-SEID) and count eUPF sessions.
//! 2. `no_ohr`: establish a hand-built session whose uplink PDR has no Outer Header Removal IE,
//!    then send uplink G-PDUs and let the caller check whether the decapsulated packets reached
//!    the data network.
//! 3. `issue_637`: Session Modification on that session adding Create PDR (Source Interface Core,
//!    UE IPv4, SDF filter) and Create FAR (Access, FORW, Outer Header Creation GTP-U/UDP/IPv4), as
//!    in edgecomllc/eupf#637.
//! 4. `ohc_zero_addr_establishment`: Session Establishment carrying an extra Create FAR whose
//!    Outer Header Creation IPv4 is 0.0.0.0 (#637's other trigger).

use super::wire::{ipv4, packets, pfcp, segments, Transport, GTPU_PORT, PFCP_PORT};
use crate::cursor::Cursor;
use serde_json::{json, Map, Value};
use std::io::{ErrorKind, Read, Write};
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, TcpStream, UdpSocket};
use std::path::Path;
use std::thread::sleep;
use std::time::Duration;

type Result<T> = std::result::Result<T, String>;

const SMF: Ipv4Addr = Ipv4Addr::new(10, 33, 0, 12);
const UPF: Ipv4Addr = Ipv4Addr::new(10, 33, 0, 20);
const GNB: Ipv4Addr = Ipv4Addr::new(10, 33, 0, 30);
const DATA_NETWORK: Ipv4Addr = Ipv4Addr::new(10, 33, 0, 40);
const ESTABLISHMENT_REQUEST: u8 = 50;
const MODIFICATION_REQUEST: u8 = 52;
const INTERNET: &[u8] = b"\x08internet";

/// Where the probes send, and how long eUPF gets to settle after one.
pub struct Bench {
    pub local: Ipv4Addr,
    pub pfcp: SocketAddrV4,
    pub gtpu: SocketAddrV4,
    pub api: SocketAddrV4,
    pub settle: Duration,
}

pub const BENCH: Bench = Bench {
    local: SMF,
    pfcp: SocketAddrV4::new(UPF, PFCP_PORT),
    gtpu: SocketAddrV4::new(UPF, GTPU_PORT),
    api: SocketAddrV4::new(UPF, 8080),
    settle: Duration::from_secs(1),
};

fn ie(kind: u16, parts: &[&[u8]]) -> Vec<u8> {
    let value = parts.concat();
    [&kind.to_be_bytes()[..], &(value.len() as u16).to_be_bytes(), &value].concat()
}

fn number(kind: u16, value: u32) -> Vec<u8> {
    ie(kind, &[&value.to_be_bytes()])
}

/// A PFCP message with a SEID: its length counts what follows the first 4 octets.
fn message(kind: u8, seid: u64, sequence: u32, ies: &[u8]) -> Vec<u8> {
    let length = (ies.len() + 12) as u16;
    [&[0x21, kind][..], &length.to_be_bytes(), &seid.to_be_bytes(), &sequence.to_be_bytes()[1..], &[0], ies].concat()
}

/// Create PDR `id` at `precedence`, for FAR `id` and QER 1.
fn create_pdr(id: u16, precedence: u32, detection: &[u8]) -> Vec<u8> {
    ie(1, &[&ie(56, &[&id.to_be_bytes()]), &number(29, precedence), detection, &number(108, id.into()), &number(109, 1)])
}

/// Create FAR `id` that forwards to `interface`.
fn create_far(id: u32, interface: u8, outer_header: &[u8]) -> Vec<u8> {
    ie(3, &[&number(108, id), &ie(44, &[&[2]]), &ie(4, &[&ie(42, &[&[interface]]), &ie(22, &[INTERNET]), outer_header])])
}

/// Outer Header Creation: GTP-U/UDP/IPv4.
fn outer_header(teid: u32, address: Ipv4Addr) -> Vec<u8> {
    ie(84, &[&[1, 0], &teid.to_be_bytes(), &address.octets()])
}

/// The PDI of packets from the core to `ue`.
fn downlink(ue: Ipv4Addr, filter: &[u8]) -> Vec<u8> {
    ie(2, &[&ie(20, &[&[1]]), &ie(22, &[INTERNET]), &ie(93, &[&[6], &ue.octets()]), filter])
}

/// A session for `ue`: uplink from `teid` to the core with no Outer Header Removal, downlink
/// buffered, one QER.
fn session(seid: u64, teid: u32, ue: Ipv4Addr) -> Vec<u8> {
    let uplink = ie(2, &[&ie(20, &[&[0]]), &ie(21, &[&[1], &teid.to_be_bytes(), &UPF.octets()]), &ie(22, &[INTERNET]), &ie(93, &[&[2], &ue.octets()])]);
    [
        ie(60, &[&[0], &SMF.octets()]),
        ie(57, &[&[2], &seid.to_be_bytes(), &SMF.octets()]),
        create_pdr(1, 255, &uplink),
        create_pdr(2, 255, &downlink(ue, &[])),
        create_far(1, 1, &[]),
        ie(3, &[&number(108, 2), &ie(44, &[&[4]])]),
        ie(7, &[&number(109, 1), &ie(25, &[&[0]]), &ie(26, &[&[0, 0, 0, 3, 0xe8, 0, 0, 0, 3, 0xe8]]), &ie(124, &[&[9]])]),
        ie(113, &[&[1]]),
    ]
    .concat()
}

fn checksum(data: &[u8]) -> [u8; 2] {
    let sum: u32 = data.chunks(2).map(|pair| u32::from(pair[0]) << 8 | pair.get(1).map_or(0, |b| u32::from(*b))).sum();
    let folded = (sum & 0xffff) + (sum >> 16);
    (!((folded & 0xffff) + (folded >> 16)) as u16).to_be_bytes()
}

/// An uplink G-PDU with an ICMP echo request from `ue` to the data network.
fn echo(teid: u32, ue: Ipv4Addr) -> Vec<u8> {
    let mut icmp = [&[8, 0, 0, 0, 0x5e, 0xed, 0, 1][..], b"no-ohr-probeno-ohr-probe"].concat();
    let sum = checksum(&icmp);
    icmp[2..4].copy_from_slice(&sum);
    let length = (20 + icmp.len()) as u16;
    let mut ip = [&[0x45, 0][..], &length.to_be_bytes(), &[0, 1, 0, 0, 64, 1, 0, 0], &ue.octets(), &DATA_NETWORK.octets()].concat();
    let sum = checksum(&ip);
    ip[10..12].copy_from_slice(&sum);
    [&[0x30, 0xff][..], &length.to_be_bytes(), &teid.to_be_bytes(), &ip, &icmp].concat()
}

/// A response's type, SEID and sequence number, its cause and offending IE, and the F-SEID eUPF gave.
fn summary(response: &[u8]) -> Result<Map<String, Value>> {
    let message = pfcp(response)?;
    let mut out = Map::from_iter([("type".into(), json!(message.kind)), ("seid".into(), json!(message.seid)), ("seq".into(), json!(message.sequence))]);
    let mut rest = Cursor(message.ies);
    while !rest.0.is_empty() {
        let kind = rest.u16()?;
        let mut value = Cursor(rest.sized(2)?);
        let (name, value) = match kind {
            19 => ("cause", json!(value.u8()?)),
            57 => {
                let (flags, seid) = (value.u8()?, value.number(8)?);
                let address = if flags & 2 == 2 { Some(ipv4(&mut value)?) } else { None };
                ("up_fseid", json!({"flags": flags, "seid": format!("{seid:#x}"), "ipv4": address}))
            }
            76 => ("offending_ie", json!(value.u16()?)),
            _ => continue,
        };
        out.insert(name.into(), value);
    }
    Ok(out)
}

struct Prober<'a> {
    bench: &'a Bench,
    socket: UdpSocket,
}

impl Prober<'_> {
    fn settle(&self, times: f32) {
        sleep(self.bench.settle.mul_f32(times));
    }

    /// The body of eUPF's session list.
    fn get_sessions(&self) -> Result<Value> {
        let timeout = Duration::from_secs(3);
        let mut response = Vec::new();
        let received = TcpStream::connect_timeout(&SocketAddr::V4(self.bench.api), timeout).and_then(|mut api| {
            api.set_read_timeout(Some(timeout))?;
            api.write_all(format!("GET /api/v1/pfcp_sessions HTTP/1.0\r\nHost: {}\r\n\r\n", self.bench.api).as_bytes())?;
            api.read_to_end(&mut response)
        });
        received.map_err(|e| e.to_string())?;
        let response = String::from_utf8_lossy(&response);
        let (head, body) = response.split_once("\r\n\r\n").ok_or("no HTTP response")?;
        let status = head.lines().next().unwrap_or_default();
        if status.split(' ').nth(1) != Some("200") {
            return Err(status.into());
        }
        serde_json::from_str(body).map_err(|e| e.to_string())
    }

    /// How many sessions eUPF has, or why it did not say.
    fn sessions(&self) -> Value {
        match self.get_sessions() {
            Ok(Value::Array(sessions)) => json!(sessions.len()),
            Ok(other) => other,
            Err(e) => json!(format!("error: {e}")),
        }
    }

    /// Sends a request and gives the response and its summary, both null when none comes in time.
    fn exchange(&self, request: &[u8], seconds: u64) -> Result<(Value, Value)> {
        let mut buffer = [0; 65535];
        let sent = self.socket.set_read_timeout(Some(Duration::from_secs(seconds))).and_then(|()| self.socket.send_to(request, self.bench.pfcp));
        match sent.and_then(|_| self.socket.recv(&mut buffer)) {
            Ok(n) => Ok((json!(hex::encode(&buffer[..n])), summary(&buffer[..n])?.into())),
            Err(e) if [ErrorKind::WouldBlock, ErrorKind::TimedOut].contains(&e.kind()) => Ok((Value::Null, Value::Null)),
            Err(e) => Err(format!("PFCP: {e}")),
        }
    }
}

/// The first Session Establishment Request the SMF sent in a capture.
fn establishment_request(capture: &[u8]) -> Result<Vec<u8>> {
    for (_, frame) in packets(capture)? {
        let is_request = |s: &super::wire::Segment| s.from == SMF && matches!(s.transport, Transport::Udp { ports: [_, PFCP_PORT] }) && s.payload.get(1) == Some(&ESTABLISHMENT_REQUEST);
        if let Some(segment) = segments(frame)?.iter().find(|s| is_request(s)) {
            return Ok(segment.payload.to_vec());
        }
    }
    Err("no Session Establishment Request in capture".into())
}

/// Runs the probes and gives their report as JSON.
pub fn probe(bench: &Bench, capture: &[u8]) -> Result<String> {
    let bind = || UdpSocket::bind((bench.local, 0)).map_err(|e| format!("{}: {e}", bench.local));
    let prober = Prober { bench, socket: bind()? };
    let mut report = Map::new();

    let request = establishment_request(capture)?;
    let before = prober.sessions();
    let (response_hex, response) = prober.exchange(&request, 3)?;
    prober.settle(1.0);
    report.insert(
        "retransmit".into(),
        json!({"request_hex": hex::encode(&request), "sessions_before": before, "sessions_after": prober.sessions(), "response": response, "response_hex": response_hex}),
    );

    let (seid, teid, ue) = (0x5eed_0000_0000_0001, 0xabcd, Ipv4Addr::new(10, 45, 0, 99));
    let request = message(ESTABLISHMENT_REQUEST, 0, 0x7f0001, &session(seid, teid, ue));
    let before = prober.sessions();
    let (response_hex, response) = prober.exchange(&request, 3)?;
    let up_seid = response["up_fseid"]["seid"].as_str().and_then(|s| u64::from_str_radix(s.trim_start_matches("0x"), 16).ok());
    report.insert(
        "no_ohr".into(),
        json!({"request_hex": hex::encode(&request), "response_hex": response_hex, "response": response, "sessions_before": before, "sessions_after": prober.sessions(),
            "gpdu": {"teid": format!("{teid:#x}"), "inner": format!("ICMP echo {ue} -> {DATA_NETWORK} id 0x5eed")}}),
    );
    let uplink = bind()?;
    for _ in 0..3 {
        uplink.send_to(&echo(teid, ue), bench.gtpu).map_err(|e| format!("GTP-U: {e}"))?;
        prober.settle(0.3);
    }
    prober.settle(1.0);

    if let Some(up_seid) = up_seid {
        let rule = b"permit out ip from any to assigned";
        let filter = ie(23, &[&[1, 0], &(rule.len() as u16).to_be_bytes(), rule]);
        let ies = [create_pdr(3, 100, &downlink(ue, &filter)), create_far(3, 0, &outer_header(0x777, GNB))].concat();
        let request = message(MODIFICATION_REQUEST, up_seid, 0x7f0002, &ies);
        let (response_hex, response) = prober.exchange(&request, 4)?;
        prober.settle(2.0);
        report.insert("issue_637".into(), json!({"request_hex": hex::encode(&request), "response_hex": response_hex, "response": response, "sessions_after": prober.sessions()}));
    }

    let ies = [session(seid + 1, teid + 1, Ipv4Addr::new(10, 45, 0, 98)), create_far(9, 0, &outer_header(0x778, Ipv4Addr::UNSPECIFIED))].concat();
    let request = message(ESTABLISHMENT_REQUEST, 0, 0x7f0003, &ies);
    let (response_hex, response) = prober.exchange(&request, 4)?;
    prober.settle(2.0);
    report.insert(
        "ohc_zero_addr_establishment".into(),
        json!({"request_hex": hex::encode(&request), "response_hex": response_hex, "response": response, "sessions_after": prober.sessions()}),
    );
    Ok(serde_json::to_string_pretty(&report).expect("JSON in memory"))
}

/// `pmc-tools capture pfcp-probe`.
pub fn run(capture: &Path) -> Result<String> {
    probe(&BENCH, &std::fs::read(capture).map_err(|e| format!("{}: {e}", capture.display()))?)
}
