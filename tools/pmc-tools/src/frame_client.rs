//! Drives build/kernel over the frame protocol (docs/spec/milestone-1.md).
//!
//! Starts `build/kernel 7000`, connects, sends Config (the capture's network and subscriber),
//! NgapAssocUp and the captured NG Setup Request, and checks that the reply to the last holds
//! one NgapSend carrying the captured NG Setup Response. Prints PASS or FAIL and always kills
//! the kernel.

use crate::repo::read;
use serde_json::Value;
use std::io::{Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpStream};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

type Result<T> = std::result::Result<T, String>;

const PORT: u16 = 7000;
const CONFIG: u8 = 0x01;
const NGAP_ASSOC_UP: u8 = 0x02;
const NGAP_DATA: u8 = 0x04;
const ACTIONS: u8 = 0x80;
const NGAP_SEND: u8 = 0x81;
const PFCP_SEND: u8 = 0x83;
const LOG: u8 = 0x86;

/// Config's TLVs, the last one the subscriber: SUPI, K, OPc, AMF field and SQN.
const CONFIG_TLVS: [(u16, &str); 19] = [
    (0x0001, "00f110"),
    (0x0002, "02"),
    (0x0003, "0001"),
    (0x0004, "00"),
    (0x0005, "000001"),
    (0x0006, "737065636b2d616d6630"),
    (0x0007, "01"),
    (0x0008, "696e7465726e6574"),
    (0x0009, "0a2d0000"),
    (0x000a, "10"),
    (0x000b, "08080808"),
    (0x000c, "0a21000c"),
    (0x000d, "0a210014"),
    (0x000e, "0a210014"),
    (0x000f, "582f931fcf8f2b7f911debb6224f71e72b9d4a62eed38d129ffd778c3016d36a"),
    (0x0010, "01"),
    (0x0011, "00"),
    (0x0012, "02"),
    (0x0020, "0f303031303130303030303030303031465b5ce8b199b49faa5f0a2ee238a6bce8ed289deba952e4283b54e88e6183ca8000000000000040"),
];

fn sized(body: &[u8]) -> Vec<u8> {
    [&(body.len() as u32).to_be_bytes(), body].concat()
}

/// An event frame: its kind, 32 bytes of entropy and its payload.
fn event(kind: u8, payload: &[u8]) -> Vec<u8> {
    let entropy: Vec<u8> = (0..32).collect();
    sized(&[&[kind], &entropy[..], payload].concat())
}

fn config() -> Vec<u8> {
    let tlv = |(tag, value): (u16, &str)| {
        let value = hex::decode(value).expect("a constant in hex");
        [&tag.to_be_bytes()[..], &(value.len() as u16).to_be_bytes(), &value].concat()
    };
    event(CONFIG, &sized(&CONFIG_TLVS.map(tlv).concat()))
}

fn ngap_data(association: u32, stream: u16, pdu: &[u8]) -> Vec<u8> {
    event(NGAP_DATA, &[&association.to_be_bytes()[..], &stream.to_be_bytes(), &sized(pdu)].concat())
}

fn take<'a>(rest: &mut &'a [u8], n: usize) -> Result<&'a [u8]> {
    let (taken, left) = rest.split_at_checked(n).ok_or("the Actions frame ends inside an action")?;
    *rest = left;
    Ok(taken)
}

fn length(field: &[u8]) -> usize {
    field.iter().fold(0, |n, &b| n << 8 | usize::from(b))
}

/// An action: its kind, its fixed fields without the payload's length, and the payload.
type Action = (u8, Vec<u8>, Vec<u8>);

fn actions(body: &[u8]) -> Result<Vec<Action>> {
    let mut rest = body;
    if take(&mut rest, 1)? != [ACTIONS] {
        return Err(format!("not an Actions frame: {}", hex::encode(&body[..1])));
    }
    let count = length(take(&mut rest, 2)?);
    let mut out = Vec::new();
    for _ in 0..count {
        let kind = take(&mut rest, 1)?[0];
        let (fixed, has_payload) = match kind {
            NGAP_SEND => (6, true),
            0x82 | 0x85 => (4, false),
            PFCP_SEND => (0, true),
            0x84 => (8, false),
            LOG => (1, true),
            _ => return Err(format!("unknown action kind {kind:#x}")),
        };
        let fields = take(&mut rest, fixed)?;
        let size = if has_payload { length(take(&mut rest, 4)?) } else { 0 };
        let payload = take(&mut rest, size)?;
        if kind == LOG {
            std::str::from_utf8(payload).map_err(|e| format!("Log text: {e}"))?;
        }
        out.push((kind, fields.to_vec(), payload.to_vec()));
    }
    if rest.is_empty() {
        Ok(out)
    } else {
        Err("trailing bytes in the Actions frame".into())
    }
}

fn exchange(socket: &mut TcpStream, frame: &[u8]) -> Result<Vec<Action>> {
    let mut header = [0; 4];
    let mut body = Vec::new();
    let received = socket.write_all(frame).and_then(|()| socket.read_exact(&mut header)).and_then(|()| {
        body.resize(length(&header), 0);
        socket.read_exact(&mut body)
    });
    received.map_err(|e| format!("kernel connection: {e}"))?;
    actions(&body)
}

/// Connects as soon as the kernel listens, within 10 s.
fn connect(port: u16) -> Result<TcpStream> {
    let address = SocketAddr::from((Ipv4Addr::LOCALHOST, port));
    let timeout = Duration::from_secs(5);
    let deadline = Instant::now() + 2 * timeout;
    loop {
        match TcpStream::connect_timeout(&address, timeout) {
            Ok(socket) => {
                socket.set_read_timeout(Some(timeout)).and_then(|()| socket.set_write_timeout(Some(timeout))).map_err(|e| e.to_string())?;
                return Ok(socket);
            }
            Err(e) if Instant::now() > deadline => return Err(format!("{address}: {e}")),
            Err(_) => std::thread::sleep(Duration::from_millis(100)),
        }
    }
}

/// The kernel's standard error, once killed.
fn kill(mut kernel: Child) -> Result<String> {
    let out = kernel.kill().and_then(|()| kernel.wait_with_output()).map_err(|e| format!("kernel: {e}"))?;
    Ok(String::from_utf8_lossy(&out.stderr).into_owned())
}

/// Starts `kernel`, which listens on `port`, sends it Config, NgapAssocUp and `request`, and
/// gives the report and whether it answered with `response`.
pub fn drive(kernel: &mut Command, port: u16, request: &[u8], response: &[u8]) -> Result<(String, bool)> {
    let child = kernel.stderr(Stdio::piped()).spawn().map_err(|e| format!("{}: {e}", kernel.get_program().display()))?;
    let replies = connect(port).and_then(|mut socket| {
        let first = exchange(&mut socket, &config())?;
        exchange(&mut socket, &event(NGAP_ASSOC_UP, &1u32.to_be_bytes()))?;
        Ok((first, exchange(&mut socket, &ngap_data(1, 0, request))?))
    });
    let stderr = kill(child)?;
    let (first, reply) = replies?;
    let sends: Vec<&Action> = reply.iter().filter(|(kind, ..)| *kind == NGAP_SEND).collect();
    let pfcp = first.iter().any(|(kind, ..)| *kind == PFCP_SEND);
    let matches = sends.first().is_some_and(|(_, fields, pdu)| fields == &[0, 0, 0, 1, 0, 0] && pdu == response);
    let ok = pfcp && sends.len() == 1 && matches;
    let python = |b: bool| if b { "True" } else { "False" };
    let verdict = if ok {
        "PASS frame-client: Config answered with a PFCP send; NG Setup Request answered with the captured NG Setup Response".into()
    } else {
        format!("FAIL frame-client: config pfcp={} sends={} match={}", python(pfcp), sends.len(), python(matches))
    };
    let stderr = match stderr.trim() {
        "" => "(none)".into(),
        text => text.replace('\n', " | "),
    };
    Ok((format!("kernel stderr: {stderr}\n{verdict}"), ok))
}

/// `pmc-tools frame-client`, against the repository's build/kernel.
pub fn run(root: &Path) -> Result<bool> {
    let path = root.join("test-vectors/capture/vectors.json");
    let vectors: Value = serde_json::from_str(&read(&path)?).map_err(|e| format!("{}: {e}", path.display()))?;
    let message = |index: usize| {
        let hex = vectors["messages"][index]["hex"].as_str().ok_or_else(|| format!("{}: message {index} has no hex", path.display()))?;
        hex::decode(hex).map_err(|e| format!("{}: message {index}: {e}", path.display()))
    };
    let (report, ok) = drive(Command::new(root.join("build/kernel")).arg(PORT.to_string()), PORT, &message(8)?, &message(9)?)?;
    println!("{report}");
    Ok(ok)
}
