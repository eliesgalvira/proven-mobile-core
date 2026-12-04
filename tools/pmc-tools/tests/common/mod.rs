//! Scratch directories and git repositories for the tests, each of which uses some of it.
#![allow(dead_code)]

use std::path::{Path, PathBuf};
use std::process::Command;

/// An empty directory of this name.
pub fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

pub fn write(root: &Path, path: &str, content: impl AsRef<[u8]>) {
    let path = root.join(path);
    std::fs::create_dir_all(path.parent().unwrap()).unwrap();
    std::fs::write(path, content).unwrap();
}

/// A git command in `dir`, as the identity the published history carries and with no user
/// configuration.
pub fn git_command(dir: &Path, args: &[&str]) -> Command {
    let who = ["Elies", "68759092+eliesgalvira@users.noreply.github.com"];
    let mut command = Command::new("git");
    command
        .current_dir(dir)
        .args(args)
        .envs([("GIT_AUTHOR_NAME", who[0]), ("GIT_AUTHOR_EMAIL", who[1]), ("GIT_COMMITTER_NAME", who[0]), ("GIT_COMMITTER_EMAIL", who[1])])
        .envs([("GIT_CONFIG_GLOBAL", "/dev/null"), ("GIT_CONFIG_SYSTEM", "/dev/null")]);
    command
}

/// What that git command prints, when it succeeds.
pub fn git(dir: &Path, args: &[&str]) -> String {
    let out = git_command(dir, args).output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
    String::from_utf8(out.stdout).unwrap().trim().to_string()
}

/// An empty repository of this name with branch main.
pub fn repository(name: &str) -> PathBuf {
    let dir = scratch(name);
    git(&dir, &["init", "-q", "-b", "main"]);
    dir
}
