//! The kernel process and the TCP link to it: one event in, one Actions
//! frame out.

use std::fmt;
use std::io::{self, Read, Write};
use std::net::{Ipv4Addr, TcpStream};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use crate::frame::{self, Action, Entropy, Event};

#[derive(Debug)]
pub enum Error {
    Io(io::Error),
    Frame(frame::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Error::Io(e) => write!(f, "kernel link: {e}"),
            Error::Frame(e) => write!(f, "kernel frame: {e}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<io::Error> for Error {
    fn from(e: io::Error) -> Self {
        Error::Io(e)
    }
}

pub struct Link {
    stream: TcpStream,
}

impl Link {
    /// Connects to a kernel listening on 127.0.0.1, retrying while it starts.
    pub fn connect(port: u16, patience: Duration) -> io::Result<Link> {
        let deadline = Instant::now() + patience;
        loop {
            match TcpStream::connect((Ipv4Addr::LOCALHOST, port)) {
                Ok(stream) => {
                    stream.set_nodelay(true)?;
                    return Ok(Link { stream });
                }
                Err(_) if Instant::now() < deadline => std::thread::sleep(Duration::from_millis(50)),
                Err(e) => return Err(e),
            }
        }
    }

    /// `MAX_BODY` bounds what the edge sends, `MAX_ACTIONS` what it reads back.
    pub fn step(&mut self, entropy: &Entropy, event: &Event) -> Result<Vec<Action>, Error> {
        let body = frame::event_body(entropy, event).map_err(Error::Frame)?;
        frame::write_frame(&mut self.stream, &body)?;
        let body = frame::read_frame(&mut self.stream, frame::MAX_ACTIONS)?;
        frame::parse_actions(&body).map_err(Error::Frame)
    }
}

/// The kernel process, killed when dropped.
pub struct Process {
    child: Child,
}

impl Process {
    /// Starts the kernel and connects to it. `exited` runs on a thread once the
    /// kernel exits, told by the end of its stdout: a pipe only the kernel
    /// holds, whose bytes, if it writes any, are passed on to ours.
    pub fn spawn(path: &str, port: u16, exited: impl FnOnce() + Send + 'static) -> io::Result<(Process, Link)> {
        let mut child = Command::new(path).arg(port.to_string()).stdin(Stdio::null()).stdout(Stdio::piped()).spawn()?;
        let mut out = child.stdout.take().expect("the kernel's stdout is piped");
        std::thread::spawn(move || {
            let mut buf = [0u8; 4096];
            while let Ok(n @ 1..) = out.read(&mut buf) {
                let _ = io::stdout().write_all(&buf[..n]);
            }
            exited();
        });
        let process = Process { child };
        let link = Link::connect(port, Duration::from_secs(10))?;
        Ok((process, link))
    }
}

impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
