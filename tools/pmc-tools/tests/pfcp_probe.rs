//! `pmc-tools capture pfcp-probe` against a stand-in for eUPF that gives the replies of the real
//! one: the report must be eupf-probes.json and the uplink packets those of eupf-probes.pcapng.

use pmc_tools::capture::pfcp_probe::{probe, Bench};
use serde_json::Value;
use std::io::{Read, Write};
use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, TcpListener, UdpSocket};
use std::path::Path;
use std::time::Duration;

const PROBES: [&str; 4] = ["retransmit", "no_ohr", "issue_637", "ohc_zero_addr_establishment"];

fn capture(name: &str) -> Vec<u8> {
    std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../test-vectors/capture").join(name)).unwrap()
}

fn recorded() -> (String, Value) {
    let text = String::from_utf8(capture("eupf-probes.json")).unwrap();
    let value = serde_json::from_str(&text).unwrap();
    (text, value)
}

fn v4(address: SocketAddr) -> SocketAddrV4 {
    let SocketAddr::V4(address) = address else { panic!("{address} is not IPv4") };
    address
}

struct Outcome {
    report: Result<String, String>,
    requests: Vec<Vec<u8>>,
    uplink: Vec<Vec<u8>>,
}

/// Runs the probes against an eUPF that gives these PFCP replies and HTTP responses in turn.
fn run(capture: &[u8], replies: Vec<Vec<u8>>, sessions: Vec<String>) -> Outcome {
    let bind = || UdpSocket::bind("127.0.0.1:0").unwrap();
    let (pfcp, gtpu, api) = (bind(), bind(), TcpListener::bind("127.0.0.1:0").unwrap());
    let bench =
        Bench { local: Ipv4Addr::LOCALHOST, pfcp: v4(pfcp.local_addr().unwrap()), gtpu: v4(gtpu.local_addr().unwrap()), api: v4(api.local_addr().unwrap()), settle: Duration::ZERO };
    let receive = |socket: &UdpSocket| {
        let mut buffer = [0; 2048];
        let (n, from) = socket.recv_from(&mut buffer).unwrap();
        (buffer[..n].to_vec(), from)
    };
    std::thread::scope(|threads| {
        let requests = threads.spawn(|| {
            let answer = |reply: Vec<u8>| {
                let (request, from) = receive(&pfcp);
                pfcp.send_to(&reply, from).unwrap();
                request
            };
            replies.into_iter().map(answer).collect::<Vec<_>>()
        });
        threads.spawn(|| {
            for body in sessions {
                let (mut client, _) = api.accept().unwrap();
                let mut request = [0; 1024];
                let n = client.read(&mut request).unwrap();
                assert!(request[..n].starts_with(b"GET /api/v1/pfcp_sessions HTTP/1.0\r\n"));
                client.write_all(body.as_bytes()).unwrap();
            }
        });
        let report = probe(&bench, capture);
        gtpu.set_nonblocking(true).unwrap();
        let uplink = std::iter::from_fn(|| {
            let mut buffer = [0; 2048];
            gtpu.recv(&mut buffer).ok().map(|n| buffer[..n].to_vec())
        });
        Outcome { report, requests: requests.join().unwrap(), uplink: uplink.collect() }
    })
}

fn response(status: &str, body: &str) -> String {
    format!("HTTP/1.0 {status}\r\nContent-Type: application/json\r\n\r\n{body}")
}

fn replies(recorded: &Value) -> Vec<Vec<u8>> {
    PROBES.iter().map(|p| hex::decode(recorded[p]["response_hex"].as_str().unwrap()).unwrap()).collect()
}

#[test]
fn the_report_and_every_packet_are_the_recorded_ones() {
    let (text, recorded) = recorded();
    let sessions = [1, 2, 2, 3, 3, 4].map(|n| response("200 OK", &format!("[{}]", vec!["{}"; n].join(", "))));
    let Outcome { report, requests, uplink } = run(&capture("registration-pdu.pcapng"), replies(&recorded), sessions.to_vec());
    assert_eq!(report.unwrap() + "\n", text);
    for (request, probe) in requests.iter().zip(PROBES) {
        assert_eq!(hex::encode(request), recorded[probe]["request_hex"], "{probe}");
    }
    let wire = capture("eupf-probes.pcapng");
    assert_eq!(uplink.len(), 3);
    for packet in uplink {
        assert_eq!(wire.windows(packet.len()).filter(|w| *w == packet).count(), 3, "{}", hex::encode(packet));
    }
}

/// A pcap file with one UDP datagram from the SMF to port 8805.
fn pcap(payload: &[u8]) -> Vec<u8> {
    let ip = [&[0x45, 0][..], &(28 + payload.len() as u16).to_be_bytes(), &[0, 0, 0, 0, 64, 17, 0, 0, 10, 33, 0, 12, 10, 33, 0, 20]].concat();
    let frame = [&[0; 12][..], &[8, 0], &ip, &[0x22, 0x65, 0x22, 0x65, 0, 0, 0, 0], payload].concat();
    let size = (frame.len() as u32).to_le_bytes();
    [&[0xd4, 0xc3, 0xb2, 0xa1, 2, 0, 4, 0][..], &[0; 12], &[1, 0, 0, 0], &[0; 8], &size, &size, &frame].concat()
}

#[test]
fn it_reads_a_pcap_and_reports_an_api_that_does_not_answer_and_a_rejection() {
    let (_, recorded) = recorded();
    let request = hex::decode(recorded["retransmit"]["request_hex"].as_str().unwrap()).unwrap();
    let rejection = hex::decode("213300170000000000000000000004000013000149004c00020038").unwrap();
    let mut answers = replies(&recorded);
    answers.remove(2);
    answers[1] = rejection;
    let sessions = vec![response("500 Internal Server Error", ""), response("200 OK", "null"), response("200 OK", "{"), String::new(), response("200 OK", "[]")];
    let Outcome { report, requests, .. } = run(&pcap(&request), answers, sessions);
    let report: Value = serde_json::from_str(&report.unwrap()).unwrap();
    assert_eq!(requests[0], request);
    assert_eq!(report["retransmit"]["sessions_before"], "error: HTTP/1.0 500 Internal Server Error");
    assert_eq!(report["retransmit"]["sessions_after"], Value::Null);
    assert!(report["no_ohr"]["sessions_before"].as_str().unwrap().starts_with("error: EOF"));
    assert_eq!(report["no_ohr"]["sessions_after"], "error: no HTTP response");
    assert_eq!(report["no_ohr"]["response"], serde_json::json!({"type": 51, "seid": 0, "seq": 4, "cause": 73, "offending_ie": 56}));
    assert_eq!(report.get("issue_637"), None, "there is no session to modify");
}

#[test]
fn a_capture_without_the_request_is_an_error() {
    let mut empty = pcap(b"");
    empty.truncate(24);
    for (capture, error) in [(&empty[..], "no Session Establishment Request in capture"), (&pcap(b"x")[..60], "not a whole pcap file on Ethernet")] {
        assert_eq!(run(capture, vec![], vec![]).report.unwrap_err(), error);
    }
}
