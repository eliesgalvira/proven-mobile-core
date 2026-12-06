//! The frame codec against test-vectors/frames.json, the bytes the kernel's
//! tests read too.

use std::io::ErrorKind;

use edge::frame::{self, Action, Event, Tlv};
use serde_json::Value;

fn hex(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap();
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn u32_of(v: &Value) -> u32 {
    v.as_u64().unwrap() as u32
}

fn event_of(v: &Value) -> Event {
    match v["kind"].as_str().unwrap() {
        "Config" => Event::Config(
            v["tlvs"].as_array().unwrap().iter().map(|t| Tlv { tag: u32_of(&t["tag"]) as u16, value: hex(&t["hex"]) }).collect(),
        ),
        "NgapAssocUp" => Event::NgapAssocUp(u32_of(&v["assoc"])),
        "NgapAssocDown" => Event::NgapAssocDown(u32_of(&v["assoc"])),
        "NgapData" => Event::NgapData { assoc: u32_of(&v["assoc"]), stream: u32_of(&v["stream"]) as u16, bytes: hex(&v["hex"]) },
        "PfcpData" => Event::PfcpData(hex(&v["hex"])),
        "TimerFired" => Event::TimerFired(u32_of(&v["timer"])),
        k => panic!("unknown event kind {k}"),
    }
}

fn action_of(v: &Value) -> Action {
    match v["kind"].as_str().unwrap() {
        "NgapSend" => Action::NgapSend { assoc: u32_of(&v["assoc"]), stream: u32_of(&v["stream"]) as u16, bytes: hex(&v["hex"]) },
        "NgapClose" => Action::NgapClose(u32_of(&v["assoc"])),
        "PfcpSend" => Action::PfcpSend(hex(&v["hex"])),
        "TimerStart" => Action::TimerStart { timer: u32_of(&v["timer"]), ms: u32_of(&v["ms"]) },
        "TimerCancel" => Action::TimerCancel(u32_of(&v["timer"])),
        "Log" => Action::Log { level: u32_of(&v["level"]) as u8, text: v["text"].as_str().unwrap().as_bytes().to_vec() },
        k => panic!("unknown action kind {k}"),
    }
}

fn vectors() -> Value {
    serde_json::from_str(include_str!("../../test-vectors/frames.json")).unwrap()
}

#[test]
fn every_event_vector_encodes_and_parses() {
    let doc = vectors();
    let entropy: [u8; 32] = hex(&doc["entropy"]).try_into().unwrap();
    for case in doc["events"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let event = event_of(&case["event"]);
        let body = frame::event_body(&entropy, &event).unwrap();
        assert_eq!(frame::frame(&body).unwrap(), hex(&case["frame"]), "{name}: encoding");
        assert_eq!(frame::parse_event(&body), Ok((entropy, event)), "{name}: parsing");
        assert_eq!(frame::parse_event(&body[..body.len() - 1]), Err(frame::Error::Short), "{name}: one byte short");
    }
}

#[test]
fn every_actions_vector_encodes_and_parses() {
    let doc = vectors();
    for case in doc["actions"].as_array().unwrap() {
        let name = case["name"].as_str().unwrap();
        let actions: Vec<Action> = case["actions"].as_array().unwrap().iter().map(action_of).collect();
        let body = frame::actions_body(&actions).unwrap();
        assert_eq!(frame::frame(&body).unwrap(), hex(&case["frame"]), "{name}: encoding");
        assert_eq!(frame::parse_actions(&body), Ok(actions), "{name}: parsing");
    }
}

#[test]
fn malformed_frames_are_refused() {
    assert_eq!(frame::parse_actions(&[0x01, 0, 0, 0, 0]), Err(frame::Error::Invalid("not an Actions body")));
    assert_eq!(frame::parse_actions(&[0x80, 0, 0, 0]), Err(frame::Error::Short));
    assert_eq!(frame::parse_actions(&[0x80, 0, 0, 0, 1, 0x86, 4, 0, 0, 0, 0]), Err(frame::Error::Invalid("log level above 3")));
    assert_eq!(frame::parse_actions(&[0x80, 0, 0, 0, 2, 0x82, 0, 0, 0, 3]), Err(frame::Error::Short));
    assert_eq!(frame::parse_actions(&[0x80, 0, 0, 0, 0, 9]), Err(frame::Error::Trailing));
    assert_eq!(frame::parse_actions(&[0x80, 0, 0, 0, 1, 0x90]), Err(frame::Error::UnknownKind(0x90)));
    assert_eq!(frame::parse_actions(&[0x80, 0xFF, 0xFF, 0xFF, 0xFF]), Err(frame::Error::Short));
}

#[test]
fn actions_frame_holds_more_than_65535_actions_without_wraparound() {
    let actions: Vec<Action> = (0..65_536u32).map(Action::TimerCancel).collect();
    let body = frame::actions_body(&actions).unwrap();
    assert_eq!(&body[..5], &[0x80, 0x00, 0x01, 0x00, 0x00]);
    let framed = frame::frame(&body).unwrap();
    assert_eq!(framed.len(), 4 + 5 + 65_536 * 5);
    assert_eq!(read(&framed, frame::MAX_ACTIONS).map(|b| frame::parse_actions(&b)), Ok(Ok(actions)));
}

fn read(bytes: &[u8], max: usize) -> Result<Vec<u8>, ErrorKind> {
    frame::read_frame(&mut &*bytes, max).map_err(|e| e.kind())
}

#[test]
fn a_frame_is_read_whole_or_not_at_all() {
    assert_eq!(read(&[0, 0, 0, 3, 1, 2, 3, 4], frame::MAX_BODY), Ok(vec![1, 2, 3]));
    assert_eq!(read(&[0, 0, 0, 3, 1, 2], frame::MAX_BODY), Err(ErrorKind::UnexpectedEof));
    assert_eq!(read(&[0, 0, 0, 3, 1, 2, 3], 2), Err(ErrorKind::InvalidData));
    assert_eq!(read(&[0xFF, 0xFF, 0xFF, 0xFF, 0x80, 0, 0], usize::MAX), Err(ErrorKind::UnexpectedEof), "4 GiB declared, three octets sent");
}

#[test]
fn an_event_frame_ends_at_the_limit_and_an_actions_frame_does_not() {
    let event = frame::event_body(&[0u8; 32], &Event::NgapData { assoc: 1, stream: 0, bytes: vec![0; frame::MAX_NGAP] }).unwrap();
    assert_eq!(event.len(), frame::MAX_BODY);
    assert_eq!(read(&frame::frame(&event).unwrap(), frame::MAX_BODY), Ok(event));
    let over = Event::NgapData { assoc: 1, stream: 0, bytes: vec![0; frame::MAX_NGAP + 1] };
    assert_eq!(frame::event_body(&[0u8; 32], &over), Err(frame::Error::Invalid("an event body longer than MAX_BODY")));
    let tlv = Event::Config(vec![Tlv { tag: 1, value: vec![0; 65_536] }]);
    assert_eq!(frame::event_body(&[0u8; 32], &tlv), Err(frame::Error::Invalid("a TLV value longer than 65535 bytes")));
    let deletion = Action::PfcpSend(vec![0x21, 0x36, 0x00, 0x0C, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0]);
    let actions: Vec<Action> = (1..=10_000).flat_map(|timer| [deletion.clone(), Action::TimerStart { timer, ms: 3000 }]).collect();
    let framed = frame::frame(&frame::actions_body(&actions).unwrap()).unwrap();
    assert_eq!(framed.len(), 4 + 300_005);
    assert_eq!(read(&framed, frame::MAX_BODY), Err(ErrorKind::InvalidData));
    assert_eq!(read(&framed, frame::MAX_ACTIONS).map(|body| frame::parse_actions(&body)), Ok(Ok(actions)));
    assert_eq!(read(&framed[..framed.len() - 1], usize::MAX), Err(ErrorKind::UnexpectedEof));
}
