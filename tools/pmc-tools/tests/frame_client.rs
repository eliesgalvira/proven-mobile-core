//! `pmc-tools frame-client` against a listener that stands in for build/kernel.

mod common;

use common::scratch;
use pmc_tools::frame_client::drive;
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::Path;
use std::process::Command;
use std::thread::JoinHandle;
use std::time::Duration;

/// The Config frame as the Python client sent it: its length, kind, entropy and TLVs.
const CONFIG: [&str; 5] = [
    "000000fe01000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f000000d90001000300f11000020001020003000200010004000100",
    "000500030000010006000a737065636b2d616d6630000700010100080008696e7465726e6574000900040a2d0000000a000110000b000408080808000c00040a",
    "21000c000d00040a210014000e00040a210014000f0020582f931fcf8f2b7f911debb6224f71e72b9d4a62eed38d129ffd778c3016d36a001000010100110001",
    "000012000102002000380f303031303130303030303030303031465b5ce8b199b49faa5f0a2ee238a6bce8ed289deba952e4283b54e88e6183ca800000000000",
    "0040",
];
const REQUEST: &[u8] = b"request";
const RESPONSE: &[u8] = b"response";
const PFCP_SEND: &[u8] = &[0x83, 0, 0, 0, 2, 0x21, 5];
const LOG: &[u8] = &[0x86, 1, 0, 0, 0, 2, b'h', b'i'];

type Report = Result<(String, bool), String>;
type Actions<'a> = &'a [&'a [u8]];

fn framed(body: &[u8]) -> Vec<u8> {
    [&(body.len() as u32).to_be_bytes(), body].concat()
}

fn actions(actions: Actions) -> Vec<u8> {
    framed(&[&[0x80], &(actions.len() as u32).to_be_bytes()[..], &actions.concat()[..]].concat())
}

fn ngap_send(stream: u8, pdu: &[u8]) -> Vec<u8> {
    [&[0x81, 0, 0, 0, 1, 0, stream], &framed(pdu)[..]].concat()
}

/// Answers each frame with the next reply, once `ready` exists, and gives the frames back.
fn kernel(listener: TcpListener, ready: &Path, replies: Vec<Vec<u8>>) -> JoinHandle<Vec<Vec<u8>>> {
    let ready = ready.to_path_buf();
    std::thread::spawn(move || {
        let (mut socket, _) = listener.accept().unwrap();
        while !ready.exists() {
            std::thread::sleep(Duration::from_millis(5));
        }
        let answer = |reply: Vec<u8>| {
            let mut frame = vec![0; 4];
            socket.read_exact(&mut frame).unwrap();
            let length = u32::from_be_bytes(frame[..].try_into().unwrap()) as usize;
            frame.resize(4 + length, 0);
            socket.read_exact(&mut frame[4..]).unwrap();
            socket.write_all(&reply).unwrap();
            frame
        };
        replies.into_iter().map(answer).collect()
    })
}

/// The client's report and verdict, and the frames it sent. The process it starts and kills
/// prints `stderr`; the listener is this one's.
fn run(name: &str, stderr: &str, replies: Vec<Vec<u8>>) -> (Report, Vec<Vec<u8>>) {
    let ready = scratch(name).join("ready");
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let kernel = kernel(listener, &ready, replies);
    let mut process = Command::new("sh");
    process.args(["-c", r#"printf "$1" >&2; : > "$2"; exec sleep 60"#, "sh", stderr]).arg(&ready);
    (drive(&mut process, port, REQUEST, RESPONSE), kernel.join().unwrap())
}

#[test]
fn it_sends_what_the_python_sent_and_accepts_the_captured_response() {
    let replies = vec![actions(&[LOG, PFCP_SEND, &[0x84, 0, 0, 0, 1, 0, 0, 0, 9]]), actions(&[]), actions(&[&[0x85, 0, 0, 0, 1], &ngap_send(0, RESPONSE), &[0x82, 0, 0, 0, 1]])];
    let (result, sent) = run("frame-client-pass", "boot\nlistening\n", replies);
    let report = "kernel stderr: boot | listening\nPASS frame-client: Config answered with a PFCP send; NG Setup Request answered with the captured NG Setup Response";
    assert_eq!(result, Ok((report.into(), true)));
    let entropy: Vec<u8> = (0..32).collect();
    let event = |kind: u8, payload: &[u8]| framed(&[&[kind], &entropy[..], payload].concat());
    assert_eq!(hex::encode(&sent[0]), CONFIG.concat());
    assert_eq!(sent[1], event(2, &[0, 0, 0, 1]));
    assert_eq!(sent[2], event(4, &[&[0, 0, 0, 1, 0, 0], &framed(REQUEST)[..]].concat()));
}

#[test]
fn any_other_answer_fails() {
    let (right, wrong) = (ngap_send(0, RESPONSE), ngap_send(0, b"another"));
    let cases: [(Actions, Actions, &str); 5] = [
        (&[LOG], &[&right], "config pfcp=False sends=1 match=True"),
        (&[PFCP_SEND], &[&right, &right], "config pfcp=True sends=2 match=True"),
        (&[PFCP_SEND], &[&wrong], "config pfcp=True sends=1 match=False"),
        (&[PFCP_SEND], &[&ngap_send(1, RESPONSE)], "config pfcp=True sends=1 match=False"),
        (&[PFCP_SEND], &[], "config pfcp=True sends=0 match=False"),
    ];
    for (first, last, why) in cases {
        let (result, _) = run("frame-client-fail", "", vec![actions(first), actions(&[]), actions(last)]);
        assert_eq!(result, Ok((format!("kernel stderr: (none)\nFAIL frame-client: {why}"), false)));
    }
}

#[test]
fn a_malformed_frame_is_an_error() {
    for (reply, why) in [
        (framed(&[1, 0, 0, 0, 0]), "not an Actions frame: 01"),
        (framed(&[0x80, 0, 0, 0, 1, 0x99]), "unknown action kind 0x99"),
        (framed(&[0x80, 0, 0, 0, 0, 0]), "trailing bytes in the Actions frame"),
        (framed(&[0x80, 0, 0, 0, 1, 0x83, 0, 0, 0, 9, 1]), "9 bytes expected where 1 are left"),
        (actions(&[&[0x86, 1, 0, 0, 0, 1, 0xff]]), "Log text: invalid utf-8 sequence of 1 bytes from index 0"),
    ] {
        assert_eq!(run("frame-client-malformed", "", vec![reply]).0, Err(why.into()));
    }
}
