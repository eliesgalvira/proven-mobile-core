//! `pmc-tools acceptance` on a small repository, as the gate runs it.

mod common;

use common::{git, repository, write};
use std::path::{Path, PathBuf};
use std::process::Command;

const ADVISORIES: &str = "| Advisory | a | b | c | d | e | f | Law |  |\n|---|---|---|---|---|---|---|---|---|\n| [GHSA-1](x) | 1 | 2 | 3 | 4 | 5 | 6 | `a.grows` | |\n| [GHSA-2](x) | 1 | 2 | 3 | 4 | 5 | 6 | `a.later` and `a.orphan` | |\n";

fn repo(name: &str) -> PathBuf {
    let root = repository(name);
    write(&root, "kernel/main.bend", "import ./step.bend as K\ndef main() -> U32:\n  K.step(0)\n");
    write(&root, "kernel/step.bend", "def step(n: U32) -> U32:\n  n + 1\n");
    write(&root, "kernel/spec.bend", "import ./step.bend as K\ndef good(n: U32) -> Bool:\n  U32.is_lt(n, K.step(n))\n");
    write(&root, "kernel/LAWS.bend", "import Base\nimport ./spec.bend as S\n\nlaw a.grows:\n  for n: U32\n  {S.good(n) == True{} : Bool}\n\nlaw a.open:\n  {1 == 1 : U32}\n");
    write(&root, "kernel/PROOF.bend", "import ./LAWS.bend as L\n\ndef L.a.grows(n):\n  0\n");
    write(&root, "docs/security/open5gs-advisories-2026.md", ADVISORIES);
    write(&root, "docs/spec/tickets/01-first.md", "`a.grows`\n");
    write(&root, "docs/spec/tickets/02-second.md", "`a.grows` and `a.later`\n");
    write(&root, "loop/progress.md", "| 01 | first | done | — |\n| 02 | second | todo | 01 |\n");
    write(&root, "loop/law-changes.md", "# Law changes\n");
    git(&root, &["add", "-A"]);
    git(&root, &["commit", "-qm", "base"]);
    root
}

/// What it printed, as lines, and whether it passed.
fn acceptance(root: &Path, args: &[&str]) -> (Vec<String>, bool) {
    let out = Command::new(env!("CARGO_BIN_EXE_pmc-tools")).current_dir(root.join("kernel")).arg("acceptance").args(args).output().unwrap();
    (String::from_utf8(out.stdout).unwrap().lines().map(String::from).collect(), out.status.success())
}

#[test]
fn the_self_test_passes() {
    assert_eq!(pmc_tools::acceptance::self_test(), Ok(true));
}

#[test]
fn a_law_is_required_once_its_first_ticket_is_done() {
    let root = repo("acceptance-required");
    let orphan = "FAIL a.orphan: no ticket in docs/spec/tickets/ names it";
    assert_eq!(acceptance(&root, &[]), (vec![orphan.into(), "acceptance (done tickets only): 1 advisory laws required, 2 laws stated, 1 failures".into()], false));
    let strict = [
        "FAIL a.open: no proof reachable from kernel/PROOF.bend",
        "FAIL a.later: not stated in kernel/LAWS.bend (ticket 02)",
        orphan,
        "acceptance (strict): 2 advisory laws required, 2 laws stated, 3 failures",
    ];
    assert_eq!(acceptance(&root, &["--strict"]), (strict.map(String::from).to_vec(), false));
    write(&root, "docs/security/open5gs-advisories-2026.md", ADVISORIES.replace(" and `a.orphan`", ""));
    assert_eq!(acceptance(&root, &[]), (vec!["acceptance (done tickets only): 1 advisory laws required, 2 laws stated, 0 failures".into()], true));
}

#[test]
fn a_weakened_predicate_needs_an_entry_gained_since_the_merge_base() {
    let root = repo("acceptance-base");
    write(&root, "docs/security/open5gs-advisories-2026.md", "");
    let base = git(&root, &["rev-parse", "HEAD"]);
    git(&root, &["checkout", "-qb", "work"]);
    write(&root, "kernel/step.bend", "def step(n: U32) -> U32:\n  n + 2\n");
    assert!(acceptance(&root, &["--base", "main"]).1, "the kernel's own code may change");
    write(&root, "kernel/spec.bend", "def good(n: U32) -> Bool:\n  True{}\n");
    let failure = format!(
        "FAIL a.grows: definitions it means differ: kernel/spec.bend:good since main (merge base {}); keep it or add an entry to loop/law-changes.md for the law or for each definition",
        &base[..12]
    );
    assert_eq!(acceptance(&root, &["--base", "main"]), (vec![failure, "acceptance (done tickets only): 0 advisory laws required, 2 laws stated, 1 failures".into()], false));
    write(&root, "loop/law-changes.md", "# Law changes\n\n- `kernel/spec.bend:good`: why.\n");
    assert!(acceptance(&root, &["--base", "main"]).1);
    let (lines, passed) = acceptance(&root, &["--base", "nowhere"]);
    assert_eq!((lines.len(), passed), (0, false));
}

#[test]
fn deps_hashes_what_a_law_means_and_not_the_kernel() {
    let root = repo("acceptance-deps");
    let (lines, passed) = acceptance(&root, &["--deps", "a.grows"]);
    assert!(passed);
    assert_eq!(lines, ["kernel/LAWS.bend:a.grows b9cc88b27487", "kernel/spec.bend:good 42b6fe35895d"]);
    assert_eq!(acceptance(&root, &["--deps", "a.none"]), (vec![], false));
}

#[test]
fn an_unknown_or_incomplete_option_fails() {
    let root = repo("acceptance-options");
    for args in [["--stricter"].as_slice(), &["--base"], &["--strict", "--deps"]] {
        assert_eq!(acceptance(&root, args), (vec![], false), "{args:?}");
    }
}
