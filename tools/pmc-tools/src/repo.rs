//! The repository the tools work on, read through git where its history matters.

use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

type Result<T> = std::result::Result<T, String>;

/// The standard output of a git command run in `dir`, or what it said when it failed.
pub fn git(dir: &Path, args: &[&str]) -> Result<String> {
    let out = Command::new("git").current_dir(dir).args(args).output().map_err(|e| format!("git: {e}"))?;
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        Err(String::from_utf8_lossy(&out.stderr).trim().to_string())
    }
}

/// Git's objects, read through one `git cat-file --batch`.
pub struct Objects {
    process: Child,
    input: ChildStdin,
    output: BufReader<ChildStdout>,
}

impl Objects {
    pub fn of(dir: &Path) -> Result<Objects> {
        let mut process = Command::new("git")
            .current_dir(dir)
            .args(["cat-file", "--batch"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .map_err(|e| format!("git: {e}"))?;
        let (input, output) = (process.stdin.take().expect("piped"), process.stdout.take().expect("piped"));
        Ok(Objects { process, input, output: BufReader::new(output) })
    }

    /// The blob `name` names; none when there is no such object or it is not a blob.
    pub fn blob(&mut self, name: &str) -> Result<Option<Vec<u8>>> {
        let fail = |e: &dyn std::fmt::Display| format!("git cat-file {name}: {e}");
        writeln!(self.input, "{name}").and_then(|()| self.input.flush()).map_err(|e| fail(&e))?;
        let mut header = String::new();
        self.output.read_line(&mut header).map_err(|e| fail(&e))?;
        let header = header.trim_end();
        if header.ends_with(" missing") {
            return Ok(None);
        }
        let mut fields = header.rsplit(' ');
        let size: usize = fields.next().and_then(|n| n.parse().ok()).ok_or_else(|| fail(&header))?;
        let mut body = vec![0; size + 1];
        self.output.read_exact(&mut body).map_err(|e| fail(&e))?;
        body.pop();
        Ok((fields.next() == Some("blob")).then_some(body))
    }
}

impl Drop for Objects {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

/// The root of the working tree the current directory is in.
pub fn root() -> Result<PathBuf> {
    git(Path::new("."), &["rev-parse", "--show-toplevel"]).map(|top| PathBuf::from(top.trim_end_matches('\n')))
}

pub fn read(path: &Path) -> Result<String> {
    std::fs::read_to_string(path).map_err(|e| format!("{}: {e}", path.display()))
}
