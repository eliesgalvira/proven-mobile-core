//! The layers of a captured frame, down to the messages' top-level fields.

use crate::cursor::Cursor;
use crate::pcapng::{blocks, u16_at, u32_at, Packet, ETHERNET, INTERFACE, PACKET};
use serde_json::{json, Map, Value};
use std::collections::HashMap;
use std::net::Ipv4Addr;

type Result<T> = std::result::Result<T, String>;

pub const PFCP_PORT: u16 = 8805;
pub const GTPU_PORT: u16 = 2152;

/// The first bytes of a pcap file with microsecond times, as tcpdump writes it here.
const PCAP: &[u8] = &[0xd4, 0xc3, 0xb2, 0xa1];

/// Each packet of a capture on Ethernet, pcap or pcapng: its time in microseconds and its bytes.
pub fn packets(capture: &[u8]) -> Result<Vec<(u64, &[u8])>> {
    if capture.starts_with(PCAP) {
        return pcap(capture).ok_or_else(|| "not a whole pcap file on Ethernet".into());
    }
    let mut out = Vec::new();
    for block in blocks(capture) {
        let block = block.map_err(|offset| format!("malformed pcapng block at {offset}"))?;
        match block.kind {
            INTERFACE if u16_at(block.body, 0) != Some(ETHERNET) => return Err(format!("the interface at {} is not Ethernet", block.offset)),
            PACKET => {
                let packet = Packet::parse(block.body).ok_or_else(|| format!("malformed packet at {}", block.offset))?;
                out.push((packet.timestamp, packet.data));
            }
            _ => {}
        }
    }
    Ok(out)
}

fn pcap(capture: &[u8]) -> Option<Vec<(u64, &[u8])>> {
    let mut rest = capture.get(24..).filter(|_| u16_at(capture, 20) == Some(ETHERNET))?;
    let mut out = Vec::new();
    while !rest.is_empty() {
        let time = u64::from(u32_at(rest, 0)?) * 1_000_000 + u64::from(u32_at(rest, 4)?);
        let end = 16 + u32_at(rest, 8)? as usize;
        out.push((time, rest.get(16..end)?));
        rest = &rest[end..];
    }
    Some(out)
}

pub fn ipv4(cursor: &mut Cursor) -> Result<Ipv4Addr> {
    Ok(Ipv4Addr::from(cursor.number(4)? as u32))
}

pub enum Transport {
    Sctp { stream: u16, protocol: u32 },
    Udp { ports: [u16; 2] },
}

/// One SCTP DATA chunk or UDP datagram.
pub struct Segment<'a> {
    pub from: Ipv4Addr,
    pub to: Ipv4Addr,
    pub transport: Transport,
    pub payload: &'a [u8],
}

pub fn segments(frame: &[u8]) -> Result<Vec<Segment<'_>>> {
    let mut rest = Cursor(frame);
    rest.take(12)?;
    if rest.u16()? != 0x0800 {
        return Ok(Vec::new());
    }
    let packet = rest.0;
    let mut header = rest;
    let header_length = usize::from(header.u8()? & 0x0f) * 4;
    header.take(1)?;
    let total_length = usize::from(header.u16()?);
    header.take(5)?;
    let protocol = header.u8()?;
    header.take(2)?;
    let (from, to) = (ipv4(&mut header)?, ipv4(&mut header)?);
    let mut body = Cursor(packet.get(header_length..total_length).ok_or("an IPv4 packet longer than its frame")?);
    let mut out = Vec::new();
    match protocol {
        132 => {
            body.take(12)?;
            while body.0.len() >= 4 {
                let (kind, flags, length) = (body.u8()?, body.u8()?, usize::from(body.u16()?));
                let mut chunk = Cursor(body.take(length.saturating_sub(4))?);
                body.take((length.next_multiple_of(4) - length).min(body.0.len()))?;
                if kind != 0 {
                    continue;
                }
                if flags & 3 != 3 {
                    return Err("fragmented SCTP DATA chunk".into());
                }
                chunk.take(4)?;
                let stream = chunk.u16()?;
                chunk.take(2)?;
                let protocol = chunk.number(4)? as u32;
                out.push(Segment { from, to, transport: Transport::Sctp { stream, protocol }, payload: chunk.0 });
            }
        }
        17 => {
            let ports = [body.u16()?, body.u16()?];
            body.take(4)?;
            out.push(Segment { from, to, transport: Transport::Udp { ports }, payload: body.0 });
        }
        _ => {}
    }
    Ok(out)
}

/// The top level of an NGAP PDU in APER.
pub struct Ngap<'a> {
    pub pdu: &'static str,
    pub procedure: u8,
    pub criticality: &'static str,
    pub ies: Vec<NgapIe<'a>>,
}

pub struct NgapIe<'a> {
    pub id: u16,
    pub criticality: &'static str,
    pub value: &'a [u8],
}

fn criticality(byte: u8) -> Result<&'static str> {
    ["reject", "ignore", "notify"].get(usize::from(byte >> 6)).copied().ok_or_else(|| format!("no criticality {}", byte >> 6))
}

/// An open type: its APER length, then its bytes.
fn open_type<'a>(cursor: &mut Cursor<'a>) -> Result<&'a [u8]> {
    let length = match cursor.u8()? {
        short @ ..0x80 => u16::from(short),
        long @ ..0xc0 => u16::from(long & 0x3f) << 8 | u16::from(cursor.u8()?),
        _ => return Err("fragmented APER length".into()),
    };
    cursor.take(usize::from(length))
}

pub fn ngap(pdu: &[u8]) -> Result<Ngap<'_>> {
    let mut rest = Cursor(pdu);
    let choice = rest.u8()? >> 5 & 3;
    let pdu = ["initiatingMessage", "successfulOutcome", "unsuccessfulOutcome"].get(usize::from(choice)).copied().ok_or("no NGAP PDU choice 3")?;
    let (procedure, message_criticality) = (rest.u8()?, criticality(rest.u8()?)?);
    let mut value = Cursor(open_type(&mut rest)?);
    if !rest.0.is_empty() {
        return Err("trailing bytes after the NGAP message".into());
    }
    value.take(1)?;
    let mut ies = Vec::new();
    for _ in 0..value.u16()? {
        ies.push(NgapIe { id: value.u16()?, criticality: criticality(value.u8()?)?, value: open_type(&mut value)? });
    }
    if !value.0.is_empty() {
        return Err("trailing bytes after NGAP IEs".into());
    }
    Ok(Ngap { pdu, procedure, criticality: message_criticality, ies })
}

/// The optional IEs of a NAS message: TV with a 16-octet value for `tv16`, TLV-E for its IEIs,
/// TLV for any other. Enough for Authentication request and response and Security mode complete.
pub fn nas_optional(ies: &[u8], tv16: Option<u8>) -> Result<HashMap<u8, &[u8]>> {
    let mut rest = Cursor(ies);
    let mut out = HashMap::new();
    while !rest.0.is_empty() {
        let iei = rest.u8()?;
        let value = match iei {
            _ if Some(iei) == tv16 => rest.take(16)?,
            0x70 | 0x71 | 0x74 | 0x77 | 0x78 | 0x7a..=0x7d => rest.sized(2)?,
            _ => rest.sized(1)?,
        };
        out.insert(iei, value);
    }
    Ok(out)
}

/// A name for each PFCP IE type, and whether it is a grouped IE.
pub type PfcpNames = HashMap<u16, (String, bool)>;

pub fn pfcp_ies(ies: &[u8], names: &PfcpNames) -> Result<Vec<Value>> {
    let mut rest = Cursor(ies);
    let mut out = Vec::new();
    while !rest.0.is_empty() {
        let kind = rest.u16()?;
        let value = rest.sized(2)?;
        let (name, grouped) = names.get(&kind).map_or((format!("IE {kind}"), false), Clone::clone);
        let mut ie = json!({"type": kind, "name": name, "len": value.len()});
        if grouped {
            ie["children"] = pfcp_ies(value, names)?.into();
        }
        out.push(ie);
    }
    Ok(out)
}

pub struct Pfcp<'a> {
    pub flags: u8,
    pub kind: u8,
    pub seid: Option<u64>,
    pub sequence: u64,
    pub ies: &'a [u8],
}

pub fn pfcp(message: &[u8]) -> Result<Pfcp<'_>> {
    let mut rest = Cursor(message);
    let (flags, kind) = (rest.u8()?, rest.u8()?);
    if usize::from(rest.u16()?) != rest.0.len() {
        return Err("PFCP length mismatch".into());
    }
    let seid = if flags & 1 == 1 { Some(rest.number(8)?) } else { None };
    let sequence = rest.number(3)?;
    rest.take(1)?;
    Ok(Pfcp { flags, kind, seid, sequence, ies: rest.0 })
}

/// A G-PDU's header and the addresses of the IPv4 packet it carries.
pub fn gtpu(message: &[u8]) -> Result<Map<String, Value>> {
    let mut rest = Cursor(message);
    let (flags, kind, length, teid) = (rest.u8()?, rest.u8()?, rest.u16()?, rest.number(4)?);
    let name = if kind == 0xff { "G-PDU".into() } else { kind.to_string() };
    let mut out = Map::from_iter([("message".into(), json!(name)), ("flags".into(), json!(flags)), ("teid".into(), json!(format!("{teid:08x}"))), ("length".into(), json!(length))]);
    if flags & 7 != 0 {
        rest.take(3)?;
        let mut next = rest.u8()?;
        let extensions = rest.0;
        while next != 0 {
            let words = usize::from(rest.u8()?);
            next = rest.take((4 * words).checked_sub(1).ok_or("an empty GTP-U extension header")?)?[4 * words - 2];
        }
        out.insert("extension_headers_hex".into(), json!(hex::encode(&extensions[..extensions.len() - rest.0.len()])));
    }
    rest.take(9)?;
    let protocol = rest.u8()?;
    rest.take(2)?;
    let (from, to) = (ipv4(&mut rest)?, ipv4(&mut rest)?);
    out.insert("inner".into(), json!({"src": from, "dst": to, "ip_proto": protocol}));
    Ok(out)
}
