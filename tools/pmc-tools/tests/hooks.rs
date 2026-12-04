//! The hooks in .githooks/, as git runs them.

mod common;

use common::{git, git_command, repository, scratch, write};
use std::path::{Path, PathBuf};
use std::process::Output;

const HOOKS: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../.githooks");

/// A repository with the hooks and an empty remote.
fn repo(name: &str) -> PathBuf {
    let (repo, remote) = (repository(name), scratch(&format!("{name}-remote")));
    git(&remote, &["init", "-q", "--bare"]);
    git(&repo, &["config", "core.hooksPath", HOOKS]);
    git(&repo, &["remote", "add", "origin", remote.to_str().unwrap()]);
    repo
}

/// `git push` with this build's pmc-tools on PATH and no pattern file.
fn push(repo: &Path, refspec: &str) -> Output {
    let tools = Path::new(env!("CARGO_BIN_EXE_pmc-tools")).parent().unwrap();
    let path = format!("{}:{}", tools.display(), std::env::var("PATH").unwrap());
    git_command(repo, &["push", "-q", "origin", refspec]).env("PATH", path).env("PMC_PRIVACY_PATTERNS", "/dev/null").output().unwrap()
}

fn commit(repo: &Path, content: &str, message: &str) {
    write(repo, "file", content);
    git(repo, &["add", "-A"]);
    git(repo, &["commit", "-qm", message]);
}

#[test]
fn a_push_goes_through_only_when_the_check_passes() {
    let repo = repo("hooks-push");
    commit(&repo, "clean", "clean");
    let out = push(&repo, "main");
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    commit(&repo, &["/home/", "someone/"].concat(), "leaks");
    let out = push(&repo, "main");
    assert!(!out.status.success());
    let said = String::from_utf8(out.stderr).unwrap();
    assert!(said.contains("rule 1 personal path") && said.contains("privacy-check: 1 findings; nothing was pushed."), "{said}");
    assert_ne!(git(&repo, &["ls-remote", "origin", "main"]).split('\t').next(), Some(git(&repo, &["rev-parse", "main"]).as_str()));
    assert!(push(&repo, ":main").status.success(), "a deletion adds nothing");
}

#[test]
fn a_commit_message_loses_its_session_trailer() {
    let repo = repo("hooks-message");
    let trailer = ["Claude-", "Session: https://example.org/x"].concat();
    commit(&repo, "a", &format!("title\n\nbody it's 100% \\n kept\n{trailer}\nCo-Authored-By: x\n{trailer}\n\n"));
    assert_eq!(git(&repo, &["cat-file", "commit", "HEAD"]).split_once("\n\n").unwrap().1, "title\n\nbody it's 100% \\n kept\nCo-Authored-By: x");
}
