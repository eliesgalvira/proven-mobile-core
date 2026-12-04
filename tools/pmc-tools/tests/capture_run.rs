//! `pmc-tools capture run` with stand-ins for docker, nix and tshark that log each call and answer
//! as the bench does.

mod common;

use common::{scratch, write};
use pmc_tools::capture::run::{run, Host};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::time::Duration;

const CAPTURES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../test-vectors/capture");
const TSHARK_JSON: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/tshark");

/// One run at a time: a run that SIGINT interrupts would interrupt the others in this process.
static RUNS: Mutex<()> = Mutex::new(());

/// EXTRA is a test's own case; `$PPID` is this process.
const DOCKER: &str = r#"#!/bin/sh
echo "$*" >> DIR/trace
case "$*" in
EXTRA
*"--eval db.runCommand"*) [ -e DIR/mongo ] || { : > DIR/mongo; exit 1; } ;;
*" tcpdump -i "*) echo captured; rm -f DIR/stop; while [ ! -e DIR/stop ]; do sleep 0.01; done ;;
*"pkill -INT tcpdump"*) : > DIR/stop ;;
*"addr show uesimtun0"*) echo "uesimtun0 UNKNOWN 10.45.0.2/32" ;;
*"packetrusher control"*) echo '{"ues": [{"ue": 1, "gnb": "00000001"}]}' ;;
*"packetrusher --config"*) echo "PDU session 1 address: 10.45.0.2"; echo "Handover Cancel Acknowledge" >&2
  trap 'echo terminated; exit 0' TERM; : > DIR/socket; while :; do sleep 0.01; done ;;
*"test -S"*) [ -e DIR/socket ] ;;
*" ping "*) echo "2 packets transmitted, 2 received"; echo "a warning" >&2 ;;
*"logs --no-color"*) printf 'a \033[1;32mgreen\033[0m log\n' ;;
*"run --rm"*) echo "the report" ;;
*inspect*) echo "eupf state=running exit=0" ;;
load) cat >> DIR/loaded ;;
esac
"#;
const NIX: &str = r#"#!/bin/sh
for installable; do :; done
case "$installable" in
SETUP#*-image) echo "${installable##*#}" > "DIR/${installable##*#}"; echo "DIR/${installable##*#}" ;;
SETUP#wireshark-cli) echo DIR ;;
esac
"#;
const TSHARK: &str = r#"#!/bin/sh
for out; do :; done
case "$*" in
*" -Y "*) cat "CAPTURES/${out##*/}" > "$out" ;;
*registration-pdu.pcapng*) cat TSHARK_JSON/registration.json ;;
*) cat TSHARK_JSON/handover.json ;;
esac
"#;

struct Outcome {
    result: Result<(), String>,
    out: PathBuf,
    /// docker's calls, without what every compose call starts with, less the waiting ones.
    docker: Vec<String>,
    loaded: String,
}

impl Outcome {
    fn read(&self, file: &str) -> String {
        String::from_utf8_lossy(&std::fs::read(self.out.join(file)).unwrap_or_else(|e| panic!("{file}: {e}"))).into_owned()
    }

    fn torn_down(&self) -> bool {
        self.docker.last().unwrap() == "down -v --remove-orphans"
    }
}

fn capture(name: &str, scenario: &str, extra: &str, keep_up: bool) -> Outcome {
    let _one = RUNS.lock().unwrap_or_else(|e| e.into_inner());
    let (dir, setup) = (scratch(name), Path::new(CAPTURES).join("setup"));
    for (program, script) in [("bin/docker", DOCKER), ("bin/nix", NIX), ("bin/tshark", TSHARK)] {
        let script = script.replace("EXTRA", extra).replace("DIR", dir.to_str().unwrap()).replace("SETUP", setup.to_str().unwrap());
        write(&dir, program, script.replace("CAPTURES", CAPTURES).replace("TSHARK_JSON", TSHARK_JSON));
        std::fs::set_permissions(dir.join(program), std::fs::Permissions::from_mode(0o755)).unwrap();
    }
    let path = format!("{}:{}", dir.join("bin").display(), std::env::var("PATH").unwrap());
    let host = Host { path: path.into(), second: Duration::from_millis(50) };
    let out = dir.join("out");
    let result = run(&host, &setup, scenario, &out, keep_up);
    let compose = format!("compose -f {}/docker-compose.yml ", setup.display());
    let trace = std::fs::read_to_string(dir.join("trace")).unwrap();
    let calls = trace.lines().map(|l| l.strip_prefix(&compose).unwrap_or(l).replace("--profile handover ", "").replace("exec -T ", ""));
    let docker = calls.filter(|l| !["--eval db.runCommand", "test -S", "packetrusher --config"].iter().any(|w| l.contains(w))).collect();
    Outcome { result, out, docker, loaded: std::fs::read_to_string(dir.join("loaded")).unwrap() }
}

#[test]
fn the_handover_runs_in_order_and_gives_its_vectors() {
    let outcome = capture("capture-handover", "handover", "", false);
    assert_eq!(outcome.result, Ok(()));
    assert_eq!(outcome.loaded, "open5gs-image\npacketrusher-image\n");
    let ping = "ran ping -c 2 -i 0.5 -W 2 -I 10.45.0.2 10.33.0.40";
    let control = |action: &str| format!("ran packetrusher control --socket /tmp/pr.sock --ue 1 --action {action}");
    let expected = [
        "load",
        "load",
        "down -v --remove-orphans",
        "up -d --quiet-pull mongo",
        "mongo mongosh --quiet open5gs /subscriber.js",
        "up -d nrf",
        "up -d --quiet-pull ausf udm udr pcf nssf bsf eupf dn capture ran",
        "ran ip addr add 10.33.0.31/24 dev eth0",
        "capture tcpdump -i br-5gcap -U -s 0 -w - sctp or udp port 8805 or udp port 2152 or icmp",
        "up -d smf amf",
        &control("wait --timeout 45s"),
        ping,
        &control("xn-handover --timeout 45s --target 00000002"),
        ping,
        &control("ng-handover-cancel --timeout 45s --target 00000001"),
        ping,
        &control("ng-handover --timeout 45s --target 00000001"),
        ping,
        "capture pkill -INT tcpdump",
        "logs --no-color amf",
        "logs --no-color eupf",
        "down -v --remove-orphans",
    ];
    assert_eq!(outcome.docker, expected);
    assert_eq!(outcome.read("raw.pcap"), "captured\n");
    assert_eq!(outcome.read("logs/amf.log"), "a green log\n");
    assert_eq!(outcome.read("logs/ping.log"), "2 packets transmitted, 2 received\n".repeat(4));
    assert!(outcome.read("logs/packetrusher.log").ends_with("terminated\n"), "PacketRusher is asked to stop");
    assert!(outcome.read("handover.json") == std::fs::read_to_string(Path::new(CAPTURES).join("handover.json")).unwrap());
}

#[test]
fn the_registration_is_followed_by_the_probes() {
    let outcome = capture("capture-registration", "registration", "", false);
    assert_eq!(outcome.result, Ok(()));
    assert_eq!(outcome.loaded, "open5gs-image\nueransim-image\n");
    let probe = outcome.docker.iter().position(|c| c.starts_with("run --rm --network container:speck5g-smf-1 -v /nix/store:/nix/store:ro -v ")).unwrap();
    assert!(outcome.docker[probe].ends_with(" capture pfcp-probe /raw.pcap"));
    let around = [&outcome.docker[probe - 2], &outcome.docker[probe + 1]].map(|c| c.split(' ').take(3).collect::<Vec<_>>().join(" "));
    assert_eq!(around, ["capture pkill -INT", "capture pkill -INT"], "the probes have their own capture");
    assert_eq!(outcome.read("probe.json"), "the report\n");
    assert_eq!(outcome.read("logs/ping-after-probes.log"), "2 packets transmitted, 2 received\na warning\n");
    assert!(outcome.read("vectors.json") == std::fs::read_to_string(Path::new(CAPTURES).join("vectors.json")).unwrap());
    assert!(outcome.torn_down());
}

#[test]
fn the_stack_is_torn_down_after_a_failure_unless_it_is_kept() {
    let fails = r#"*"up -d smf amf"*) exit 3 ;;"#;
    let outcome = capture("capture-fails", "registration", fails, false);
    assert!(outcome.result.as_ref().unwrap_err().contains("exit status: 3"), "{:?}", outcome.result);
    assert_eq!(outcome.docker[outcome.docker.len() - 2], "capture pkill -INT tcpdump");
    assert!(outcome.torn_down());
    let kept = capture("capture-kept", "registration", fails, true);
    assert!(kept.result.is_err() && !kept.torn_down());
}

#[test]
fn ctrl_c_stops_the_scenario_and_tears_the_stack_down() {
    let outcome = capture("capture-interrupted", "handover", r#"*"up -d smf amf"*) kill -INT $PPID ;;"#, false);
    assert_eq!(outcome.result, Err("interrupted".into()));
    assert!(!outcome.docker.iter().any(|c| c.contains("packetrusher")));
    assert!(outcome.torn_down());
}

#[test]
fn a_ue_on_the_wrong_gnb_or_failing_probes_are_told_apart() {
    let wrong = capture("capture-wrong-gnb", "handover", r#"*"--action ng-handover "*) echo '{"ues": [{"gnb": "00000002"}]}' ;;"#, false);
    assert_eq!(wrong.result, Err("UE ended on gNB \"00000002\"".into()));
    let probes = capture("capture-probes-fail", "registration", r#"*"run --rm"*) exit 1 ;;"#, false);
    assert_eq!(probes.result, Ok(()), "what was captured before them is kept");
    let unstartable = capture("capture-probes-unstartable", "registration", r#"*"run --rm"*) exit 127 ;;"#, false);
    assert!(unstartable.result.as_ref().unwrap_err().contains("could not start"), "{:?}", unstartable.result);
}
