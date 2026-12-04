//! Captures NGAP, PFCP and GTP-U against Open5GS and eUPF in Docker, then extracts the vectors.
//!
//! `registration` (milestone 1): a UERANSIM gNB and UE register (SUCI Profile A), open an IPv4 PDU
//! session on DNN "internet" and ping the data network; then the eUPF probes (`pfcp_probe`) run
//! into a second capture. Gives registration-pdu.pcapng, vectors.json, eupf-probes.pcapng and
//! probe.json.
//!
//! `handover` (milestone 2): PacketRusher runs two gNBs and the UE: registration and PDU session
//! on gNB 1, Xn handover to gNB 2 (Path Switch), N2 handover to gNB 1 cancelled after the Handover
//! Command, N2 handover to gNB 1, a ping before the first handover and after each one. Gives
//! handover.pcapng and handover.json.
//!
//! Both build and docker-load the Nix images (setup/flake.nix), bring up MongoDB with the
//! subscriber, the Open5GS NFs and eUPF, start tcpdump on the bridge before the SMF and AMF so the
//! PFCP association is captured, run the scenario, save the logs, tear the stack down, also after
//! Ctrl-C (`--keep-up` leaves it running), filter the capture with tshark and extract its vectors.
//! Needs nix (flakes), docker with compose v2 and the host's sctp kernel module.

use super::extract;
use crate::repo::read;
use crate::rx;
use nix::sys::signal::{kill, Signal};
use nix::unistd::Pid;
use serde_json::Value;
use std::ffi::OsString;
use std::fs::File;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::Arc;
use std::thread::sleep;
use std::time::Duration;

type Result<T> = std::result::Result<T, String>;

const FILTER: &str = "sctp or udp port 8805 or udp port 2152 or icmp";
const NETSHOOT: &str = "nicolaka/netshoot:v0.14@sha256:7f08c4aff13ff61a35d30e30c5c1ea8396eac6ab4ce19fd02d5a4b3b5d0d09a2";
const DATA_NETWORK: &str = "10.33.0.40";
const SOCKET: &str = "/tmp/pr.sock";
const GNB1: &str = "00000001";
const GNB2: &str = "00000002";

/// The machine the capture runs on: where its docker and nix are, and how long a second is.
pub struct Host {
    pub path: OsString,
    pub second: Duration,
}

/// A scenario: its name, which also names its vectors' rules, and what differs around it.
struct Scenario {
    name: &'static str,
    run: fn(&Bench) -> Result<()>,
    image: &'static str,
    profiles: &'static [&'static str],
    /// The capture, what tshark keeps of it and the pcapng that gives.
    captures: &'static [[&'static str; 3]],
    vectors: &'static str,
}

const SCENARIOS: [Scenario; 2] = [
    Scenario {
        name: "registration",
        run: registration,
        image: "ueransim-image",
        profiles: &[],
        captures: &[["raw.pcap", "sctp || pfcp || gtp", "registration-pdu.pcapng"], ["probe.pcap", "pfcp || gtp || icmp", "eupf-probes.pcapng"]],
        vectors: "vectors.json",
    },
    Scenario {
        name: "handover",
        run: handover,
        image: "packetrusher-image",
        profiles: &["--profile", "handover"],
        captures: &[["raw.pcap", "sctp || pfcp || gtp", "handover.pcapng"]],
        vectors: "handover.json",
    },
];

struct Bench<'a> {
    host: &'a Host,
    setup: &'a Path,
    out: &'a Path,
    profiles: &'static [&'static str],
    interrupted: Arc<AtomicBool>,
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

fn create(path: &Path) -> Result<File> {
    File::create(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn write(path: &Path, content: &str) -> Result<()> {
    std::fs::write(path, content).map_err(|e| format!("{}: {e}", path.display()))
}

impl Bench<'_> {
    fn command(&self, program: impl Into<OsString>, args: &[&str]) -> Command {
        let mut command = Command::new(program.into());
        command.args(args).env("PATH", &self.host.path);
        command
    }

    fn compose(&self, args: &[&str]) -> Command {
        let mut command = self.command("docker", &["compose", "-f"]);
        command.arg(self.setup.join("docker-compose.yml")).args(self.profiles).args(args);
        command
    }

    /// `compose exec` in a service's container.
    fn exec(&self, service: &str, args: &[&str]) -> Command {
        self.compose(&[&["exec", "-T", service], args].concat())
    }

    fn sleep(&self, seconds: f32) {
        sleep(self.host.second.mul_f32(seconds));
    }

    fn log(&self, name: &str) -> PathBuf {
        self.out.join("logs").join(name)
    }

    fn not_interrupted(&self) -> Result<()> {
        if self.interrupted.load(Ordering::Relaxed) {
            Err("interrupted".into())
        } else {
            Ok(())
        }
    }

    fn start(&self, command: &mut Command) -> Result<Child> {
        self.not_interrupted()?;
        command.spawn().map_err(|e| format!("{command:?}: {e}"))
    }

    /// Runs a command that shows its own output and must succeed.
    fn run(&self, command: &mut Command) -> Result<()> {
        let status = self.start(command)?.wait().map_err(|e| format!("{command:?}: {e}"))?;
        self.not_interrupted()?;
        if status.success() {
            Ok(())
        } else {
            Err(format!("{command:?}: {status}"))
        }
    }

    /// Runs a command and gives its output, whether it succeeded or not.
    fn try_output(&self, command: &mut Command) -> Result<Output> {
        let child = self.start(command.stdout(Stdio::piped()).stderr(Stdio::piped()))?;
        let output = child.wait_with_output().map_err(|e| format!("{command:?}: {e}"))?;
        self.not_interrupted()?;
        Ok(output)
    }

    /// The standard output of a command that must succeed.
    fn output(&self, command: &mut Command) -> Result<String> {
        let output = self.try_output(command)?;
        if output.status.success() {
            Ok(text(&output.stdout))
        } else {
            Err(format!("{command:?}: {}\n{}", output.status, text(&output.stderr)))
        }
    }

    fn nix_build(&self, attribute: &str) -> Result<PathBuf> {
        let installable = format!("{}#{attribute}", self.setup.display());
        Ok(self.output(&mut self.command("nix", &["build", "--no-link", "--print-out-paths", &installable]))?.trim().into())
    }

    fn until(&self, what: &str, seconds: u32, mut holds: impl FnMut() -> Result<bool>) -> Result<()> {
        for _ in 0..2 * seconds {
            if holds()? {
                return Ok(());
            }
            self.sleep(0.5);
        }
        Err(format!("timed out waiting for {what}"))
    }

    /// Waits for a process, and kills it if it is still running 10 s later.
    fn reap(&self, mut process: Child) {
        let exited = (0..100).any(|_| {
            let exited = process.try_wait().is_ok_and(|status| status.is_some());
            if !exited {
                self.sleep(0.1);
            }
            exited
        });
        if !exited {
            let _ = process.kill();
            let _ = process.wait();
        }
    }

    fn down(&self) -> Command {
        self.compose(&["down", "-v", "--remove-orphans"])
    }

    /// MongoDB with the subscriber, the NRF, then the other NFs, eUPF, the data network, the
    /// capture helper and the scenario's services; the SMF and AMF wait for the capture.
    fn core_up(&self, services: &[&str]) -> Result<()> {
        self.try_output(&mut self.down())?;
        self.run(&mut self.compose(&["up", "-d", "--quiet-pull", "mongo"]))?;
        self.until("mongo", 30, || Ok(self.try_output(&mut self.exec("mongo", &["mongosh", "--quiet", "--eval", "db.runCommand({ping:1}).ok"]))?.status.success()))?;
        self.output(&mut self.exec("mongo", &["mongosh", "--quiet", "open5gs", "/subscriber.js"]))?;
        self.run(&mut self.compose(&["up", "-d", "nrf"]))?;
        self.sleep(2.0);
        self.run(&mut self.compose(&[&["up", "-d", "--quiet-pull", "ausf", "udm", "udr", "pcf", "nssf", "bsf", "eupf", "dn", "capture"], services].concat()))?;
        self.sleep(3.0);
        Ok(())
    }

    /// Runs `scenario` under tcpdump on the bridge, whose output is streamed to a file the
    /// invoking user owns rather than root.
    fn captured(&self, pcap: &str, scenario: impl FnOnce() -> Result<()>) -> Result<()> {
        let mut tcpdump = self.exec("capture", &["tcpdump", "-i", "br-5gcap", "-U", "-s", "0", "-w", "-", FILTER]);
        let tcpdump = self.start(tcpdump.stdout(create(&self.out.join(pcap))?).stderr(create(&self.log("tcpdump.log"))?))?;
        self.sleep(2.0);
        let result = scenario();
        self.sleep(2.0);
        let _ = self.exec("capture", &["pkill", "-INT", "tcpdump"]).status();
        self.reap(tcpdump);
        result
    }

    fn save_logs(&self, services: &[&str]) -> Result<()> {
        println!("== logs ==");
        let colour = rx(r"\x1b\[[0-9;]*m");
        for service in services {
            let log = self.output(&mut self.compose(&["logs", "--no-color", service]))?;
            write(&self.log(&format!("{service}.log")), &colour.replace_all(&log, ""))?;
        }
        Ok(())
    }

    /// Runs the probes in the SMF's network namespace with this program, whose libraries are in
    /// the Nix store. eUPF may not survive them, so their failing loses nothing already captured.
    fn probe(&self) -> Result<()> {
        let program = std::env::current_exe().map_err(|e| format!("this program's path: {e}"))?;
        let mounts = [format!("{}:/pmc-tools:ro", program.display()), format!("{}:/raw.pcap:ro", self.out.join("raw.pcap").display())];
        let args = ["run", "--rm", "--network", "container:speck5g-smf-1", "-v", "/nix/store:/nix/store:ro", "-v", &mounts[0], "-v", &mounts[1]];
        let mut docker = self.command("docker", &args);
        docker.args(["--entrypoint", "/pmc-tools", NETSHOOT, "capture", "pfcp-probe", "/raw.pcap"]).stdout(create(&self.out.join("probe.json"))?);
        let status = self.start(&mut docker)?.wait().map_err(|e| format!("{docker:?}: {e}"))?;
        self.not_interrupted()?;
        if matches!(status.code(), Some(125..=127)) {
            return Err(format!("the probe container could not start ({status})"));
        }
        if !status.success() {
            eprintln!("the probes failed: {docker:?}: {status}");
        }
        Ok(())
    }

    /// Has PacketRusher act on the UE, and gives the UE's status.
    fn control(&self, action: &str, target: Option<&str>) -> Result<Value> {
        let mut command = self.exec("ran", &["packetrusher", "control", "--socket", SOCKET, "--ue", "1", "--action", action, "--timeout", "45s"]);
        command.args(target.map(|t| ["--target", t]).into_iter().flatten());
        let answer: Value = serde_json::from_str(&self.output(&mut command)?).map_err(|e| format!("PacketRusher's answer to {action}: {e}"))?;
        let status = answer["ues"][0].clone();
        println!("   {action} {}: {status}", target.unwrap_or_default());
        Ok(status)
    }

    /// Pings the data network through the UE's tunnel, with its output in `log` too.
    fn ping_ue(&self, address: &str, log: &mut File) -> Result<()> {
        self.sleep(1.0);
        let ping = self.try_output(&mut self.exec("ran", &["ping", "-c", "2", "-i", "0.5", "-W", "2", "-I", address, DATA_NETWORK]))?;
        let said = text(&ping.stdout);
        log.write_all(said.as_bytes()).map_err(|e| format!("ping.log: {e}"))?;
        let summary = said.lines().find(|l| l.contains(" packets transmitted"));
        println!("   {}", summary.ok_or_else(|| format!("ping from {address} printed no summary:\n{said}{}", text(&ping.stderr)))?);
        Ok(())
    }

    /// The handovers, a ping before the first and after each, once PacketRusher runs.
    fn handovers(&self, log: &Path) -> Result<()> {
        self.until("the control socket", 30, || Ok(self.try_output(&mut self.exec("ran", &["test", "-S", SOCKET]))?.status.success()))?;
        self.control("wait", None)?;
        let address = rx(r"PDU session 1 address: (\S+)");
        let address = address.captures(&read(log)?).map(|c| c[1].to_string()).ok_or("PacketRusher logged no PDU session address")?;
        let mut pings = create(&self.log("ping.log"))?;
        self.ping_ue(&address, &mut pings)?;
        self.control("xn-handover", Some(GNB2))?;
        self.ping_ue(&address, &mut pings)?;
        self.control("ng-handover-cancel", Some(GNB1))?;
        self.until("Handover Cancel Acknowledge", 15, || Ok(read(log)?.matches("Handover Cancel Acknowledge").count() == 1))?;
        self.ping_ue(&address, &mut pings)?;
        let status = self.control("ng-handover", Some(GNB1))?;
        self.ping_ue(&address, &mut pings)?;
        if status["gnb"] == GNB1 {
            Ok(())
        } else {
            Err(format!("UE ended on gNB {}", status["gnb"]))
        }
    }
}

fn registration(bench: &Bench) -> Result<()> {
    bench.core_up(&[])?;
    println!("== capture: PFCP association, NG setup, registration, PDU session, ping ==");
    bench.captured("raw.pcap", || {
        bench.run(&mut bench.compose(&["up", "-d", "smf", "amf"]))?;
        bench.sleep(8.0);
        bench.run(&mut bench.compose(&["up", "-d", "gnb"]))?;
        bench.sleep(3.0);
        bench.run(&mut bench.compose(&["up", "-d", "ue"]))?;
        let address = || bench.try_output(&mut bench.exec("ue", &["ip", "-4", "-br", "addr", "show", "uesimtun0"]));
        bench.until("the UE's PDU session", 40, || Ok(text(&address()?.stdout).contains("10.45.")))?;
        let ping = text(&bench.try_output(&mut bench.exec("ue", &["ping", "-c", "4", "-i", "0.5", "-I", "uesimtun0", DATA_NETWORK]))?.stdout);
        println!("{ping}");
        write(&bench.log("ping.log"), &ping)
    })?;

    println!("== eUPF probes ==");
    bench.captured("probe.pcap", || bench.probe())?;
    let state = bench.output(&mut bench.command("docker", &["inspect", "-f", "eupf state={{.State.Status}} exit={{.State.ExitCode}}", "speck5g-eupf-1"]))?;
    write(&bench.log("eupf-state.txt"), &state)?;
    println!("{}", state.trim());
    let after = bench.try_output(&mut bench.exec("ue", &["ping", "-c", "3", "-W", "1", "-I", "uesimtun0", DATA_NETWORK]))?;
    write(&bench.log("ping-after-probes.log"), &(text(&after.stdout) + &text(&after.stderr)))?;
    let sessions = bench.try_output(&mut bench.exec("dn", &["curl", "-s", "http://10.33.0.20:8080/api/v1/pfcp_sessions"]))?;
    write(&bench.log("eupf-sessions.json"), &text(&sessions.stdout))?;

    bench.save_logs(&["amf", "smf", "ausf", "udm", "eupf", "gnb", "ue"])?;
    let subscriber = r#"printjson(db.subscribers.findOne({imsi:"001010000000001"},{security:1,_id:0}))"#;
    write(&bench.log("subscriber-after.txt"), &bench.output(&mut bench.exec("mongo", &["mongosh", "--quiet", "open5gs", "--eval", subscriber]))?)
}

/// gNB 2 gets 10.33.0.31 in the same container.
fn handover(bench: &Bench) -> Result<()> {
    bench.core_up(&["ran"])?;
    bench.run(&mut bench.exec("ran", &["ip", "addr", "add", "10.33.0.31/24", "dev", "eth0"]))?;

    println!("== capture: PFCP association, NG setup x2, registration, PDU session, handovers ==");
    bench.captured("raw.pcap", || {
        bench.run(&mut bench.compose(&["up", "-d", "smf", "amf"]))?;
        bench.sleep(8.0);
        let path = bench.log("packetrusher.log");
        let log = create(&path)?;
        let both = log.try_clone().map_err(|e| format!("{}: {e}", path.display()))?;
        let args = ["packetrusher", "--config", "/cfg/config.yml", "--tunnel-backend", "userspace", "multi-ue", "-n", "1", "--dedicatedGnb", "--number-of-gnbs", "2", "--tunnel", "--tunnel-vrf=false", "--control-socket", SOCKET];
        let packetrusher = bench.start(bench.exec("ran", &args).stdout(log).stderr(both))?;
        let result = bench.handovers(&path);
        let _ = kill(Pid::from_raw(packetrusher.id() as i32), Signal::SIGTERM);
        bench.reap(packetrusher);
        result
    })?;
    bench.save_logs(&["amf", "eupf"])
}

/// `pmc-tools capture run`, with the bench described in `setup`.
pub fn run(host: &Host, setup: &Path, scenario: &str, out: &Path, keep_up: bool) -> Result<()> {
    let scenario = SCENARIOS.iter().find(|s| s.name == scenario).ok_or_else(|| format!("{scenario} is neither registration nor handover"))?;
    let out = std::fs::create_dir_all(out.join("logs")).and_then(|()| out.canonicalize()).map_err(|e| format!("{}: {e}", out.display()))?;
    let interrupted = Arc::new(AtomicBool::new(false));
    signal_hook::flag::register(signal_hook::consts::SIGINT, interrupted.clone()).map_err(|e| format!("SIGINT: {e}"))?;
    let bench = Bench { host, setup, out: &out, profiles: scenario.profiles, interrupted };

    println!("== build + load Nix images ==");
    for image in ["open5gs-image", scenario.image] {
        let path = bench.nix_build(image)?;
        let image = File::open(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        bench.run(bench.command("docker", &["load"]).stdin(image))?;
    }
    println!("== core up ==");
    let captured = (scenario.run)(&bench);
    if !keep_up {
        let torn_down = bench.down().status().map_err(|e| format!("docker: {e}"));
        captured.and_then(|()| torn_down.map(drop))?;
    } else {
        captured?;
    }

    println!("== filter + extract vectors ==");
    let tshark = bench.nix_build("wireshark-cli")?.join("bin/tshark");
    for [pcap, filter, pcapng] in scenario.captures {
        bench.run(bench.command(&tshark, &["-r"]).arg(out.join(pcap)).args(["-Y", filter, "-F", "pcapng", "-w"]).arg(out.join(pcapng)))?;
    }
    let vectors = out.join(scenario.vectors);
    println!("{}", extract::run(&tshark, scenario.name, &out.join(scenario.captures[0][2]), setup, &vectors)?);
    let made = scenario.captures.iter().map(|[.., pcapng]| out.join(pcapng).display().to_string()).collect::<Vec<_>>();
    println!("== done: {}, {} ==", made.join(", "), vectors.display());
    Ok(())
}
