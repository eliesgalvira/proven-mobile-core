//! Checks the acceptance list and the laws against the proofs and main.
//!
//! Every law named in the Law column of docs/security/open5gs-advisories-2026.md must be stated
//! in kernel/LAWS.bend and proven by a `def <alias>.<name>(` in a file kernel/PROOF.bend imports,
//! directly or not. Without `--strict`, only laws whose ticket is `done` in loop/progress.md are
//! required; with `--strict`, every law in `LAW_FILES` must be proven too. A law is tied to the
//! ticket in docs/spec/tickets/ that names it. A law stated twice fails.
//!
//! With `--base REF`, a law means its statement plus the text of every definition it reaches that
//! the kernel does not run (`kernel/main.bend` and what it calls): the predicates and projections
//! that say what the law asks, followed through imports, and the types its `for` lines range
//! over. The kernel's own code is what the laws check, so changing it needs no entry. Comments
//! and spacing do not count. Each law whose meaning differs from the merge base of HEAD and REF
//! must be named by an entry that loop/law-changes.md gained since that base, saying why it is
//! not weaker; an entry gained for a law whose meaning did not change fails too. Entries the base
//! already had are the last merge's and cover nothing new.
//!
//! `--deps LAW` prints what a law means.

use crate::repo::{git, read, Objects};
use crate::rx;
use indexmap::{IndexMap, IndexSet};
use regex::Regex;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::path::Path;
use std::sync::LazyLock;

type Result<T> = std::result::Result<T, String>;
/// A definition: its file and its name.
type Key = (String, String);
/// Reads a file of one version of the repository, if that version has it.
type Reader<'a> = &'a mut dyn FnMut(&str) -> Result<Option<String>>;

const LAW_FILES: [&str; 2] = ["kernel/LAWS.bend", "kernel/ngap/gen/laws.bend"];
const PROOF_ROOT: &str = "kernel/PROOF.bend";
const KERNEL_ROOT: &str = "kernel/main.bend";
const LEDGER: &str = "loop/law-changes.md";
const ADVISORIES: &str = "docs/security/open5gs-advisories-2026.md";

static LAW: LazyLock<Regex> = LazyLock::new(|| rx(r"`([a-z0-9_]+(?:\.[a-z0-9_]+)+)`"));
static TOKEN: LazyLock<Regex> = LazyLock::new(|| rx(r#""(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|#.*|[A-Za-z_][\w.]*|\d\w*|\S"#));
static IMPORT: LazyLock<Regex> = LazyLock::new(|| rx(r"^import\s+(\S+)\s+as\s+(\w+)"));
static ENTRY: LazyLock<Regex> = LazyLock::new(|| rx(r"^- `([^`]+)`"));
static DONE: LazyLock<Regex> = LazyLock::new(|| rx(r"^\|\s*(\d+)\s*\|[^|]*\|\s*done\s*\|"));

fn is_ident(token: &str) -> bool {
    token.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_')
}

/// `target`, as a file in directory `here` names it, from the root.
fn join(here: &str, target: &str) -> String {
    let mut parts: Vec<&str> = Vec::new();
    for part in here.split('/').chain(target.split('/')) {
        match part {
            "" | "." => {}
            ".." if parts.last().is_some_and(|p| *p != "..") => drop(parts.pop()),
            _ => parts.push(part),
        }
    }
    parts.join("/")
}

/// A top-level definition: `def`, `type` or `law`, and its lines as tokens.
struct Item {
    kind: String,
    lines: Vec<Vec<String>>,
}

/// One .bend file: its imports and top-level items. An item runs from its head (maybe after a
/// decorator) to the next head or import, whatever the indentation of the lines between: Bend
/// reads a column-0 line as part of the item.
#[derive(Default)]
struct File {
    imports: IndexMap<String, String>,
    items: IndexMap<String, Item>,
    /// The type each constructor belongs to.
    ctors: HashMap<String, String>,
    dups: Vec<String>,
    stray: Vec<String>,
}

impl File {
    fn parse(path: &str, text: &str) -> File {
        let here = path.rsplit_once('/').map_or("", |(dir, _)| dir);
        let mut file = File::default();
        let mut name: Option<String> = None;
        for line in text.lines() {
            let tokens: Vec<String> = TOKEN.find_iter(line).map(|t| t.as_str()).filter(|t| !t.starts_with('#')).map(String::from).collect();
            if tokens.is_empty() {
                continue;
            }
            if !line.starts_with([' ', '\t']) {
                if tokens[0] == "import" {
                    name = None;
                    if let Some(import) = IMPORT.captures(line) {
                        file.imports.insert(import[2].into(), join(here, &import[1]));
                    }
                    continue;
                }
                let head = if tokens[0] == "@" { tokens.get(2..).unwrap_or_default() } else { &tokens[..] };
                if let [kind, item, ..] = head {
                    if ["def", "type", "law"].contains(&kind.as_str()) {
                        name = Some(item.clone());
                        if file.items.insert(item.clone(), Item { kind: kind.clone(), lines: vec![head.to_vec()] }).is_some() {
                            file.dups.push(item.clone());
                        }
                        continue;
                    }
                }
            }
            let Some(name) = &name else {
                file.stray.push(line.into());
                continue;
            };
            let item = &mut file.items[name];
            if item.kind == "type" && tokens.get(1).is_some_and(|t| t == "{") && is_ident(&tokens[0]) {
                file.ctors.insert(tokens[0].clone(), name.clone());
            }
            item.lines.push(tokens);
        }
        file
    }
}

/// The .bend files reachable from the roots loaded so far, in the order they were reached; a
/// file an import names but that does not exist has no entry.
#[derive(Default)]
struct Tree {
    files: IndexMap<String, File>,
}

impl Tree {
    fn load(roots: &[&str], read: Reader) -> Result<Tree> {
        let mut tree = Tree::default();
        for root in roots {
            tree.add(root, read)?;
        }
        Ok(tree)
    }

    fn add(&mut self, path: &str, read: Reader) -> Result<()> {
        if self.files.contains_key(path) {
            return Ok(());
        }
        let Some(text) = read(path)? else {
            return Ok(());
        };
        if text.char_indices().any(|(i, c)| matches!(c, '\u{2028}' | '\u{2029}') || (c.is_control() && c != '\n' && c != '\t' && !(c == '\r' && text.as_bytes().get(i + 1) == Some(&b'\n')))) {
            return Err(format!("{path}: unexpected control character or line separator"));
        }
        let file = File::parse(path, &text);
        let imports: Vec<String> = file.imports.values().cloned().collect();
        self.files.insert(path.into(), file);
        imports.iter().try_for_each(|target| self.add(target, read))
    }

    fn item(&self, key: &Key) -> &Item {
        &self.files[&key.0].items[&key.1]
    }

    /// The definition a token in file `path` names: the longest dotted prefix that is one.
    fn resolve(&self, path: &str, token: &str) -> Option<Key> {
        let (path, name) = match token.split_once('.').and_then(|(alias, rest)| Some((self.files[path].imports.get(alias)?, rest))) {
            Some((target, rest)) => (target.as_str(), rest),
            None => (path, token),
        };
        let file = self.files.get(path)?;
        let prefixes = std::iter::successors(Some(name), |n| n.rsplit_once('.').map(|(prefix, _)| prefix));
        let found = prefixes.filter_map(|n| if file.items.contains_key(n) { Some(n) } else { file.ctors.get(n).map(String::as_str) }).next()?;
        Some((path.into(), found.into()))
    }

    fn refs<'a>(&self, path: &str, tokens: impl Iterator<Item = &'a String>) -> HashSet<Key> {
        tokens.filter(|t| is_ident(t)).filter_map(|t| self.resolve(path, t)).collect()
    }

    fn deps(&self, key: &Key) -> HashSet<Key> {
        let mut deps = self.refs(&key.0, self.item(key).lines.iter().flatten().skip(2));
        deps.remove(key);
        deps
    }

    fn is_type(&self, key: &Key) -> bool {
        let item = self.item(key);
        item.kind == "type" || (item.kind == "def" && matches!(item.lines[0].as_slice(), [.., sort, colon] if colon == ":" && (sort == "Data" || sort == "Set")))
    }

    /// The roots and what they lead to through `next`, short of `stop`.
    fn closure(&self, roots: impl IntoIterator<Item = Key>, stop: &HashSet<Key>, next: impl Fn(&Key) -> HashSet<Key>) -> HashSet<Key> {
        let mut seen = HashSet::new();
        let mut todo: Vec<Key> = roots.into_iter().collect();
        while let Some(key) = todo.pop() {
            if !stop.contains(&key) && seen.insert(key.clone()) {
                todo.extend(next(&key));
            }
        }
        seen
    }

    /// The definitions the kernel runs.
    fn runs(&self) -> HashSet<Key> {
        let roots = self.files.get(KERNEL_ROOT).into_iter().flat_map(|f| f.items.keys()).map(|n| (KERNEL_ROOT.to_string(), n.clone()));
        self.closure(roots, &HashSet::new(), |k| self.deps(k))
    }

    /// Where each law is stated, and the laws stated twice.
    fn laws(&self) -> (BTreeMap<String, Key>, BTreeSet<String>) {
        let (mut found, mut dups) = (BTreeMap::new(), BTreeSet::new());
        for (path, file) in LAW_FILES.iter().filter_map(|p| self.files.get_key_value(*p)) {
            dups.extend(file.dups.iter().cloned());
            for (name, _) in file.items.iter().filter(|(_, item)| item.kind == "law") {
                if found.insert(name.clone(), (path.clone(), name.clone())).is_some() {
                    dups.insert(name.clone());
                }
            }
        }
        dups.retain(|n| found.contains_key(n));
        (found, dups)
    }

    /// Laws proven by a def in a file `PROOF_ROOT` reaches through imports.
    fn proven(&self) -> HashSet<String> {
        let mut done = HashSet::new();
        let mut seen = HashSet::new();
        let mut todo = vec![PROOF_ROOT];
        while let Some(path) = todo.pop() {
            let Some(file) = self.files.get(path).filter(|_| seen.insert(path)) else {
                continue;
            };
            todo.extend(file.imports.values().map(String::as_str));
            for (alias, _) in file.imports.iter().filter(|(_, target)| LAW_FILES.contains(&target.as_str())) {
                let defs = file.items.iter().filter(|(_, item)| item.kind == "def");
                done.extend(defs.filter_map(|(n, _)| n.strip_prefix(alias.as_str())?.strip_prefix('.')).map(String::from));
            }
        }
        done
    }

    /// What a law means, as text by definition: itself, the definitions it reaches outside the
    /// kernel's code, and the types its `for` lines range over, with the types of their fields.
    fn meaning(&self, law: &Key, kernel: &HashSet<Key>) -> BTreeMap<String, String> {
        let mut keys = self.closure([law.clone()], kernel, |k| self.deps(k));
        keys.insert(law.clone());
        let ranges = self.item(law).lines.iter().filter(|l| l[0] == "for").flat_map(|l| &l[1..]);
        let types = |found: HashSet<Key>| found.into_iter().filter(|k| self.is_type(k)).collect::<HashSet<Key>>();
        let quantified = self.closure(types(self.refs(&law.0, ranges)), &keys, |k| types(self.deps(k)));
        keys.extend(quantified);
        let text = |key: &Key| self.item(key).lines.iter().flatten().map(String::as_str).collect::<Vec<_>>().join(" ");
        keys.iter().map(|key| (label(key), text(key))).collect()
    }
}

fn label((path, name): &Key) -> String {
    format!("{path}:{name}")
}

fn ledger(text: &str) -> HashSet<&str> {
    text.lines().filter(|line| ENTRY.is_match(line)).collect()
}

/// Why a law's meaning changed, and the definitions it changed through; none if the law itself did.
fn change(old: &BTreeMap<String, String>, new: &BTreeMap<String, String>, ran: &HashSet<String>) -> (String, BTreeSet<String>) {
    let (left, diff): (BTreeSet<String>, BTreeSet<String>) =
        old.keys().chain(new.keys()).filter(|k| old.get(*k) != new.get(*k)).cloned().partition(|k| !new.contains_key(k) && ran.contains(k));
    let list = |keys: &BTreeSet<String>| keys.iter().map(String::as_str).collect::<Vec<_>>().join(", ");
    let mut why = Vec::new();
    if !diff.is_empty() {
        why.push(format!("definitions it means differ: {}", list(&diff)));
    }
    if !left.is_empty() {
        why.push(format!("now run by the kernel, so they leave its meaning for good: {}", list(&left)));
    }
    (why.join("; "), &diff | &left)
}

/// A changed law is covered by an entry added since the base naming it, or, when its statement
/// stayed, by entries naming every definition (`path:Name`) whose change reached it, so one type
/// reviewed once covers every law over it.
fn changed_laws(old_tree: &Tree, new_tree: &Tree, old_ledger: &str, new_ledger: &str, base: &str) -> Vec<String> {
    let (old_laws, new_laws) = (old_tree.laws().0, new_tree.laws().0);
    let (old_kernel, new_kernel) = (old_tree.runs(), new_tree.runs());
    let ran: HashSet<String> = new_kernel.iter().map(label).collect();
    let before = ledger(old_ledger);
    let listed: BTreeSet<String> = ledger(new_ledger).difference(&before).map(|line| ENTRY.captures(line).expect("an entry")[1].into()).collect();
    let mut failures = Vec::new();
    let mut touched: HashSet<String> = HashSet::new();
    for (name, old_key) in &old_laws {
        let (why, defs) = match new_laws.get(name) {
            None => ("deleted".into(), BTreeSet::new()),
            Some(new_key) => {
                let (old, new) = (old_tree.meaning(old_key, &old_kernel), new_tree.meaning(new_key, &new_kernel));
                if old == new {
                    continue;
                }
                if old[&label(old_key)] == new[&label(new_key)] {
                    change(&old, &new, &ran)
                } else {
                    ("statement differs".into(), BTreeSet::new())
                }
            }
        };
        if !listed.contains(name) && (defs.is_empty() || !defs.is_subset(&listed)) {
            failures.push(format!("{name}: {why} since {base}; keep it or add an entry to {LEDGER} for the law or for each definition"));
        }
        touched.insert(name.clone());
        touched.extend(defs);
    }
    let stale = listed.iter().filter(|e| !touched.contains(*e));
    failures.extend(stale.map(|e| format!("{e}: {LEDGER} gained an entry but no law's meaning changed through it since {base}, or the law is new; delete the entry")));
    failures
}

/// With `strict`, also the laws without a proof: `bend --verdict` fails on those too, in minutes
/// and not in seconds.
fn law_failures(tree: &Tree, strict: bool) -> Vec<String> {
    let (stated, dups) = tree.laws();
    let mut failures: Vec<String> = dups.iter().map(|name| format!("{name}: stated more than once")).collect();
    failures.extend(tree.files.iter().flat_map(|(path, f)| f.stray.iter().map(move |line| format!("{path}: a line outside any definition: {line}"))));
    if strict {
        let done = tree.proven();
        failures.extend(stated.keys().filter(|n| !done.contains(*n)).map(|name| format!("{name}: no proof reachable from {PROOF_ROOT}")));
    }
    failures
}

fn names(text: &str) -> impl Iterator<Item = String> + '_ {
    LAW.captures_iter(text).map(|c| c[1].to_string())
}

fn advisory_laws(root: &Path) -> Result<Vec<String>> {
    let text = read(&root.join(ADVISORIES))?;
    let rows = text.lines().map(|line| line.split('|').map(str::trim).collect::<Vec<_>>());
    Ok(rows.filter(|cells| cells.len() >= 10 && cells[1].starts_with("[GHSA-")).flat_map(|cells| names(cells[8]).collect::<Vec<_>>()).collect())
}

/// The first ticket that names each law.
fn law_tickets(root: &Path) -> Result<HashMap<String, String>> {
    let dir = root.join("docs/spec/tickets");
    let entries = std::fs::read_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let files: BTreeSet<String> = entries.flatten().map(|e| e.file_name().to_string_lossy().into_owned()).filter(|n| n.ends_with(".md")).collect();
    let mut tickets = HashMap::new();
    for file in &files {
        let number = file.split('-').next().unwrap_or(file);
        for law in names(&read(&dir.join(file))?) {
            tickets.entry(law).or_insert_with(|| number.to_string());
        }
    }
    Ok(tickets)
}

fn done_tickets(root: &Path) -> Result<HashSet<String>> {
    Ok(read(&root.join("loop/progress.md"))?.lines().filter_map(|line| Some(DONE.captures(line)?[1].to_string())).collect())
}

#[derive(Default)]
struct Options<'a> {
    strict: bool,
    base: Option<&'a str>,
    deps: Option<&'a str>,
}

impl<'a> Options<'a> {
    fn parse(mut args: &[&'a str]) -> Result<Options<'a>> {
        let mut options = Options::default();
        loop {
            args = match args {
                [] => return Ok(options),
                ["--strict", rest @ ..] => {
                    options.strict = true;
                    rest
                }
                ["--base", reference, rest @ ..] => {
                    options.base = Some(reference);
                    rest
                }
                ["--deps", law, rest @ ..] => {
                    options.deps = Some(law);
                    rest
                }
                [other, ..] => return Err(format!("acceptance: {other} is not an option or lacks its value")),
            }
        }
    }
}

/// `pmc-tools acceptance`: true when nothing failed.
pub fn run(root: &Path, args: &[&str]) -> Result<bool> {
    let options = Options::parse(args)?;
    let mut work = |path: &str| {
        let path = root.join(path);
        path.is_file().then(|| read(&path)).transpose()
    };
    let mut tree = Tree::load(&[LAW_FILES[0], LAW_FILES[1], PROOF_ROOT], &mut work)?;
    let stated = tree.laws().0;
    if let Some(name) = options.deps {
        tree.add(KERNEL_ROOT, &mut work)?;
        let law = stated.get(name).ok_or_else(|| format!("no law {name}"))?;
        for (key, text) in tree.meaning(law, &tree.runs()) {
            println!("{key} {}", &hex::encode(Sha256::digest(text))[..12]);
        }
        return Ok(true);
    }
    let (done, tickets, done_tickets) = (tree.proven(), law_tickets(root)?, done_tickets(root)?);
    let mut failures: IndexSet<String> = law_failures(&tree, options.strict).into_iter().collect();
    let mut required = 0;
    for law in advisory_laws(root)? {
        let Some(ticket) = tickets.get(&law) else {
            failures.insert(format!("{law}: no ticket in docs/spec/tickets/ names it"));
            continue;
        };
        if !options.strict && !done_tickets.contains(ticket) {
            continue;
        }
        required += 1;
        if !stated.contains_key(&law) {
            failures.insert(format!("{law}: not stated in kernel/LAWS.bend (ticket {ticket})"));
        } else if !done.contains(&law) {
            failures.insert(format!("{law}: open, no proof reachable from {PROOF_ROOT} (ticket {ticket})"));
        }
    }
    if let Some(reference) = options.base {
        let base = git(root, &["merge-base", "HEAD", reference]).map_err(|e| format!("no merge base of HEAD and {reference}: {e}"))?;
        let base = base.trim();
        let mut objects = Objects::of(root)?;
        let mut at_base = |path: &str| {
            let text = objects.blob(&format!("{base}:{path}"))?.map(String::from_utf8);
            text.transpose().map_err(|e| format!("{base}:{path}: {e}"))
        };
        let old = Tree::load(&[LAW_FILES[0], LAW_FILES[1], KERNEL_ROOT], &mut at_base)?;
        tree.add(KERNEL_ROOT, &mut work)?;
        let (old_ledger, new_ledger) = (at_base(LEDGER)?.unwrap_or_default(), work(LEDGER)?.unwrap_or_default());
        failures.extend(changed_laws(&old, &tree, &old_ledger, &new_ledger, &format!("{reference} (merge base {})", &base[..12])));
    }
    for failure in &failures {
        println!("FAIL {failure}");
    }
    let mode = if options.strict { "strict" } else { "done tickets only" };
    println!("acceptance ({mode}): {required} advisory laws required, {} laws stated, {} failures", stated.len(), failures.len());
    Ok(failures.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    const BASE: [(&str, &str); 7] = [
        ("kernel/main.bend", "import ./step.bend as K\ndef main() -> U32:\n  K.step(K.Up{0})\n"),
        ("kernel/step.bend", "def Bytes() -> Data:\n  List<&2, U32>\n\ntype Ev is Data:\n  Up{n: Bytes()}\n  Down{}\n\ndef step(n: Bytes()) -> U32:\n  inc(n)\n\ndef inc(n: U32) -> U32:\n  n + 1\n"),
        ("kernel/spec.bend", "import ./step.bend as K\n# what a good step is\ndef good(n: U32) -> Bool:\n  Bool.and(Char.is_eq('#', '#'), U32.is_lt(n, K.step(n)))\n\ndef also(n: U32) -> Bool:\n  good(n)\n"),
        ("kernel/LAWS.bend", "import ./spec.bend as S\nimport ./step.bend as K\n\nlaw a.grows:\n  for n: U32\n  {S.also(n) == True{} : Bool}\n\n# typed\nlaw a.events:\n  for +e: List<&2, K.Ev>\n  {K.step(1) == 2 : U32}\n"),
        ("kernel/ngap/gen/laws.bend", ""),
        ("kernel/PROOF.bend", "import ./LAWS.bend as L\nimport ./proofs/p.bend as P\n"),
        ("kernel/proofs/p.bend", "import ../LAWS.bend as Laws\ndef Laws.a.grows(n):\n  0\n\ndef Laws.a.events(e):\n  0\n"),
    ];
    const OLD_LEDGER: &str = "# Law changes\n\n- `a.events`: the last merge's entry.\n- `a.grows`: the last merge's entry.\n";

    /// A case is its name, one edit (path, old text, new text), the entries the ledger gains, and
    /// the failures wanted.
    #[test]
    fn a_change_to_what_a_law_means_needs_an_entry_gained_since_the_base() {
        let (main, step, spec, laws) = ("kernel/main.bend", "kernel/step.bend", "kernel/spec.bend", "kernel/LAWS.bend");
        let none = ("", "", "");
        let restated = (laws, "S.also(n)", "S.good(n)");
        let weakened = (spec, "U32.is_lt(n, K.step(n))", "True{}");
        let narrowed = (step, "  Down{}\n", "");
        let grows = "- `a.grows`: why.\n";
        let ev = "- `kernel/step.bend:Ev`: why.\n";
        let cases = [
            ("unchanged tree, the last merge's entry kept", none, "", 0),
            ("kernel code changed", (step, "n + 1", "n + 2"), "", 0),
            ("helper changed in comments and spacing only", (spec, "  good(n)", "  good( n )  # same"), "", 0),
            ("law restated", restated, "", 1),
            ("law restated, entry gained", restated, grows, 0),
            ("predicate two calls away weakened", weakened, "", 1),
            ("predicate weakened, entry gained", weakened, grows, 0),
            ("predicate weakened, only the last merge's entry", weakened, "", 1),
            ("quantified type narrowed", narrowed, "", 1),
            ("predicate weakened on a column-0 line", (spec, "K.step(n)))\n", "K.step(n)))\n|| True{}\n"), "", 1),
            ("a type the quantified type's field names changed", (step, "List<&2, U32>", "List<&2, Bool>"), "", 1),
            ("quantified type narrowed, entry for the type", narrowed, ev, 0),
            ("entry for a definition no law's change goes through", none, ev, 1),
            (
                "predicate now run by the kernel",
                (main, "import ./step.bend as K\ndef main() -> U32:\n  K.step(K.Up{0})\n", "import ./step.bend as K\nimport ./spec.bend as S\ndef main() -> U32:\n  K.step(K.Up{0})\n\ndef dead() -> Bool:\n  S.good(0)\n"),
                "",
                1,
            ),
            ("entry gained for an unchanged law", none, grows, 1),
            ("law deleted", (laws, "# typed\nlaw a.events:\n  for +e: List<&2, K.Ev>\n  {K.step(1) == 2 : U32}\n", ""), "", 1),
            ("law stated twice", (laws, "{K.step(1) == 2 : U32}\n", "{K.step(1) == 2 : U32}\n\nlaw a.grows:\n  {1 == 1 : U32}\n"), "", 2),
            ("proof in a file PROOF.bend does not import", (PROOF_ROOT, "import ./proofs/p.bend as P\n", ""), "", 2),
        ];
        let roots = [LAW_FILES[0], LAW_FILES[1], PROOF_ROOT, KERNEL_ROOT];
        let base = HashMap::from(BASE);
        let load = |(path, from, to): (&str, &str, &str)| Tree::load(&roots, &mut |p| Ok(base.get(p).map(|t| if p == path { t.replace(from, to) } else { t.to_string() }))).unwrap();
        let old = load(none);
        let wrong: Vec<String> = cases
            .into_iter()
            .filter_map(|(name, edit, gained, want)| {
                let new = load(edit);
                let mut got = law_failures(&new, true);
                got.extend(changed_laws(&old, &new, OLD_LEDGER, &format!("{OLD_LEDGER}{gained}"), "base"));
                (got.len() != want).then(|| format!("{name}: {} failures, want {want}: {got:?}", got.len()))
            })
            .collect();
        assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    }
}
