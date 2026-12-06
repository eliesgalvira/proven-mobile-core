//! The edge against a fake kernel: a TCP listener that records every event
//! and answers with scripted actions.

use std::net::{Ipv4Addr, SocketAddr, SocketAddrV4, TcpListener, UdpSocket};
use std::sync::mpsc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use edge::edge::{Edge, Msg};
use edge::frame::{self, Action, Event, Tlv};
use edge::kernel::{self, Link};

/// An address that is not the UPF's.
const STRANGER: SocketAddr = SocketAddr::V4(SocketAddrV4::new(Ipv4Addr::new(10, 0, 0, 9), 8805));

/// A PFCP Session Deletion Request with no IEs (TS 29.244 §7.5.6).
const DELETION: [u8; 16] = [0x21, 0x36, 0x00, 0x0C, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0];

type Script = Box<dyn Fn(&Event) -> Option<Vec<Action>> + Send>;

/// Answers each event with what the script says; `None` sends a broken frame.
fn fake_kernel(script: Script) -> (u16, JoinHandle<Vec<Event>>) {
    let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let port = listener.local_addr().unwrap().port();
    let handle = thread::spawn(move || {
        let (mut stream, _) = listener.accept().unwrap();
        stream.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
        let mut seen = Vec::new();
        while let Ok(body) = frame::read_frame(&mut stream, frame::MAX_BODY) {
            let (_, event) = frame::parse_event(&body).unwrap();
            let answer = match script(&event) {
                Some(actions) => frame::actions_body(&actions).unwrap(),
                None => vec![0x80, 0, 0, 0, 1, 0x86, 9],
            };
            seen.push(event);
            frame::write_frame(&mut stream, &answer).unwrap();
        }
        seen
    });
    (port, handle)
}

fn connect(port: u16) -> Link {
    Link::connect(port, Duration::from_secs(5)).unwrap()
}

/// A UDP socket on a port of its own: the UPF's N4 port, or another port of the UPF's.
fn udp() -> (UdpSocket, SocketAddrV4) {
    let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    socket.set_read_timeout(Some(Duration::from_secs(5))).unwrap();
    match socket.local_addr().unwrap() {
        SocketAddr::V4(addr) => (socket, addr),
        SocketAddr::V6(_) => unreachable!(),
    }
}

/// An edge over the fake kernel at `port`, its UPF at `upf`.
fn edge_to(port: u16, upf: SocketAddrV4) -> Edge {
    Edge::new(connect(port), udp().0, upf)
}

#[test]
fn link_carries_events_and_actions_byte_for_byte() {
    let (port, kernel) = fake_kernel(Box::new(|e| match e {
        Event::Config(tlvs) => Some(vec![Action::PfcpSend(vec![0x20, 0x05]), Action::Log { level: 1, text: tlvs[0].value.clone() }]),
        Event::NgapData { assoc, stream, bytes } => Some(vec![Action::NgapSend { assoc: *assoc, stream: *stream, bytes: bytes.clone() }]),
        _ => Some(vec![]),
    }));
    let mut link = connect(port);
    let entropy = [7u8; 32];
    let config = Event::Config(vec![Tlv { tag: 1, value: vec![0x00, 0xF1, 0x10] }]);
    assert_eq!(
        link.step(&entropy, &config).unwrap(),
        vec![Action::PfcpSend(vec![0x20, 0x05]), Action::Log { level: 1, text: vec![0x00, 0xF1, 0x10] }]
    );
    let data = Event::NgapData { assoc: 4, stream: 1, bytes: vec![0, 21, 0, 61] };
    assert_eq!(link.step(&entropy, &data).unwrap(), vec![Action::NgapSend { assoc: 4, stream: 1, bytes: vec![0, 21, 0, 61] }]);
    assert_eq!(link.step(&entropy, &Event::TimerFired(3)).unwrap(), vec![]);
    drop(link);
    assert_eq!(kernel.join().unwrap(), vec![config, data, Event::TimerFired(3)]);
}

#[test]
fn an_invalid_frame_from_the_kernel_is_an_error() {
    let (port, kernel) = fake_kernel(Box::new(|_| None));
    let mut link = connect(port);
    match link.step(&[0u8; 32], &Event::TimerFired(1)) {
        Err(kernel::Error::Frame(frame::Error::Invalid(_))) => {}
        other => panic!("expected a frame error, got {other:?}"),
    }
    drop(link);
    kernel.join().unwrap();
}

#[test]
fn the_loop_runs_timers_and_sends_pfcp_responses_where_the_upf_asked_from() {
    let (upf, upf_addr) = udp();
    let (upf_asking, asking_addr) = udp();
    let (port, kernel) = fake_kernel(Box::new(|e| match e {
        Event::Config(_) => Some(vec![Action::TimerStart { timer: 1, ms: 500 }, Action::TimerStart { timer: 2, ms: 20 }, Action::TimerCancel(1)]),
        Event::TimerFired(2) => Some(vec![Action::PfcpSend(vec![0x20, 0x01]), Action::NgapClose(9)]),
        Event::PfcpData(_) => Some(vec![Action::PfcpSend(vec![0x20, 0x02]), Action::PfcpSend(vec![0x21, 0x36])]),
        _ => Some(vec![]),
    }));
    let mut edge = edge_to(port, upf_addr);
    edge.step(&Event::Config(vec![])).unwrap();
    let (tx, rx) = mpsc::channel();
    tx.send(Msg::Pfcp(vec![0x20, 0x02], STRANGER)).unwrap();
    tx.send(Msg::Pfcp(vec![0x20, 0x01], SocketAddr::V4(asking_addr))).unwrap();
    let started = Instant::now();
    let stop = thread::spawn(move || {
        thread::sleep(Duration::from_millis(200));
        drop(tx);
    });
    let why = edge.serve(&rx);
    assert!(matches!(why, edge::edge::Error::Fatal(_)), "{why}");
    assert!(started.elapsed() < Duration::from_millis(450), "timer 1 was cancelled, so nothing waits 500 ms");
    stop.join().unwrap();
    let mut buf = [0u8; 16];
    let (n, _) = upf_asking.recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], &[0x20, 0x02], "the response to the UPF's request goes to its source port");
    upf_asking.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
    assert!(upf_asking.recv_from(&mut buf).is_err(), "a request goes nowhere but the UPF's N4 port");
    let (n, _) = upf.recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], &[0x21, 0x36], "a request made while answering the UPF goes to its N4 port");
    let (n, _) = upf.recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], &[0x20, 0x01], "timer 2's request goes to the UPF's N4 port");
    drop(edge);
    assert_eq!(kernel.join().unwrap(), vec![Event::Config(vec![]), Event::PfcpData(vec![0x20, 0x01]), Event::TimerFired(2)]);
}

#[test]
fn expired_timers_fire_between_queued_events() {
    let (_upf, upf_addr) = udp();
    let (port, kernel) = fake_kernel(Box::new(|e| match e {
        Event::Config(_) => Some(vec![Action::TimerStart { timer: 1, ms: 0 }]),
        _ => Some(vec![]),
    }));
    let mut edge = edge_to(port, upf_addr);
    edge.step(&Event::Config(vec![])).unwrap();
    let (tx, rx) = mpsc::channel();
    for b in [1, 2, 3] {
        tx.send(Msg::Pfcp(vec![b], SocketAddr::V4(upf_addr))).unwrap();
    }
    drop(tx);
    edge.serve(&rx);
    drop(edge);
    let pfcp = |b| Event::PfcpData(vec![b]);
    assert_eq!(kernel.join().unwrap(), vec![Event::Config(vec![]), pfcp(1), Event::TimerFired(1), pfcp(2), pfcp(3)]);
}

#[test]
fn the_loop_stops_when_the_kernel_exits_while_idle() {
    let (port, kernel) = fake_kernel(Box::new(|_| Some(vec![])));
    let (tx, rx) = mpsc::channel();
    let (process, link) = edge::edge::spawn_kernel("true", port, tx.clone()).unwrap();
    let mut edge = Edge::new(link, udp().0, SocketAddrV4::new(Ipv4Addr::LOCALHOST, 8805));
    let (done, stopped) = mpsc::channel();
    thread::spawn(move || drop(done.send(edge.serve(&rx).to_string())));
    assert_eq!(stopped.recv_timeout(Duration::from_secs(5)).unwrap(), "the kernel exited");
    drop((tx, process));
    kernel.join().unwrap();
}

#[test]
fn only_a_request_of_the_upfs_comes_from_another_port_than_its_n4_port() {
    let (upf, upf_addr) = udp();
    let (upf_other, other_addr) = udp();
    let (port, kernel) = fake_kernel(Box::new(|e| match e {
        Event::PfcpData(bytes) if bytes == &[0x20, 0x01, 0x07] => Some(vec![Action::PfcpSend(vec![0x20, 0x02, 0x07])]),
        _ => Some(vec![]),
    }));
    let mut edge = edge_to(port, upf_addr);
    let (tx, rx) = mpsc::channel();
    let (n4, other) = (SocketAddr::V4(upf_addr), SocketAddr::V4(other_addr));
    let heartbeat_response = vec![0x20, 0x02, 0x01];
    let session_response = vec![0x21, 0x33, 0x02];
    let heartbeat_request = vec![0x20, 0x01, 0x07];
    let report_request = vec![0x21, 0x38, 0x08];
    for (bytes, from) in [
        (heartbeat_response.clone(), n4),
        (vec![0x20, 0x02, 0x03], other),
        (session_response.clone(), n4),
        (vec![0x21, 0x33, 0x04], other),
        (vec![0x20, 0x0B, 0x05], other),
        (heartbeat_request.clone(), other),
        (report_request.clone(), other),
        (vec![], other),
        (vec![0x20], other),
        (vec![0x20, 0x00], other),
        (vec![0x20, 0x63], other),
        (vec![0x20], n4),
    ] {
        tx.send(Msg::Pfcp(bytes, from)).unwrap();
    }
    drop(tx);
    edge.serve(&rx);
    drop(edge);
    let taken = [heartbeat_response, session_response, heartbeat_request, report_request, vec![0x20]].map(Event::PfcpData);
    assert_eq!(kernel.join().unwrap(), taken);
    let mut buf = [0u8; 16];
    let (n, _) = upf_other.recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], &[0x20, 0x02, 0x07], "the answer to a request goes to the port it came from");
    upf.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
    assert!(upf.recv_from(&mut buf).is_err(), "nothing was asked of the UPF's N4 port");
}

#[test]
fn an_actions_frame_longer_than_any_event_frame_is_run_whole() {
    const SESSIONS: u32 = 10_000;
    let (upf, upf_addr) = udp();
    let (port, kernel) = fake_kernel(Box::new(|e| match e {
        Event::NgapAssocDown(_) => {
            Some((1..=SESSIONS).flat_map(|timer| [Action::PfcpSend(DELETION.to_vec()), Action::TimerStart { timer, ms: 0 }]).collect())
        }
        _ => Some(vec![]),
    }));
    let mut edge = edge_to(port, upf_addr);
    edge.step(&Event::NgapAssocDown(3)).unwrap();
    let mut buf = [0u8; 32];
    let (n, _) = upf.recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..n], DELETION, "the frame's requests go to the UPF");
    let (tx, rx) = mpsc::channel();
    tx.send(Msg::Pfcp(vec![], STRANGER)).unwrap();
    drop(tx);
    edge.serve(&rx);
    drop(edge);
    let mut seen = kernel.join().unwrap();
    assert_eq!(seen.remove(0), Event::NgapAssocDown(3));
    seen.sort_by_key(|e| match e {
        Event::TimerFired(timer) => *timer,
        other => panic!("expected a timer, got {other:?}"),
    });
    assert_eq!(seen, (1..=SESSIONS).map(Event::TimerFired).collect::<Vec<_>>(), "every timer of the frame was started");
}
