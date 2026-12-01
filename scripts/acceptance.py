#!/usr/bin/env python3
"""Checks the acceptance list and the laws against the proofs and main.

Every law named in the Law column of docs/security/open5gs-advisories-2026.md
must be stated in kernel/LAWS.bend and proven by a `def <alias>.<name>(` in a
file kernel/PROOF.bend imports, directly or not. Without --strict, only laws
whose ticket is `done` in loop/progress.md are required; with --strict, every
law in LAW_FILES must be proven too. A law is tied to the ticket in
docs/spec/tickets/ that names it. A law stated twice fails.

With --base REF, a law means its statement plus the text of every definition
it reaches that the kernel does not run (`kernel/main.bend` and what it
calls): the predicates and projections that say what the law asks, followed
through imports, and the types its `for` lines range over. The kernel's own
code is what the laws check, so changing it needs no entry. Comments and
spacing do not count. Each law whose meaning differs from the merge base of
HEAD and REF must be named by an entry that loop/law-changes.md gained since
that base, saying why it is not weaker; an entry gained for a law whose
meaning did not change fails too. Entries the base already had are the last
merge's and cover nothing new.

--self-test runs the checker on synthetic trees; --deps LAW prints what a law
means.
"""
import glob
import hashlib
import posixpath
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LAW_FILES = ["kernel/LAWS.bend", "kernel/ngap/gen/laws.bend"]
PROOF_ROOT = "kernel/PROOF.bend"
KERNEL_ROOT = "kernel/main.bend"
LEDGER = "loop/law-changes.md"
LAW_RE = re.compile(r"`([a-z0-9_]+(?:\.[a-z0-9_]+)+)`")
TOKEN = re.compile(r'"(?:\\.|[^"\\])*"|\'(?:\\.|[^\'\\])*\'|#.*|[A-Za-z_][\w.]*|\d\w*|\S')
IDENT = re.compile(r"[A-Za-z_]")


class File:
    """One .bend file: its imports and top-level items, each a kind and its
    lines as tokens. An item runs from its head (`def`, `type`, `law`, maybe
    after a decorator) to the next head or import, whatever the indentation
    of the lines between: Bend reads a column-0 line as part of the item."""

    def __init__(self, path, text):
        self.imports = {}
        self.items = {}
        self.ctors = {}
        self.dups = []
        self.stray = []
        here = posixpath.dirname(path)
        name = None
        for line in text.splitlines():
            toks = [t for t in TOKEN.findall(line) if not t.startswith("#")]
            if not toks:
                continue
            if line[:1] not in (" ", "\t"):
                imp = re.match(r"import\s+(\S+)\s+as\s+(\w+)", line)
                if imp:
                    name = None
                    self.imports[imp.group(2)] = posixpath.normpath(posixpath.join(here, imp.group(1)))
                    continue
                head = toks[2:] if toks[:1] == ["@"] else toks
                if head[:1] in (["def"], ["type"], ["law"]) and len(head) > 1:
                    name = head[1]
                    if name in self.items:
                        self.dups.append(name)
                    self.items[name] = (head[0], [head])
                    continue
                if toks[:1] == ["import"]:
                    name = None
                    continue
            if name is None:
                self.stray.append(line)
                continue
            self.items[name][1].append(toks)
            if self.items[name][0] == "type" and len(toks) > 1 and toks[1] == "{" and IDENT.match(toks[0]):
                self.ctors[toks[0]] = name


class Tree:
    """The .bend files reachable from the roots, read through `read(path)`."""

    def __init__(self, read):
        self.read = read
        self.files = {}

    def file(self, path):
        if path not in self.files:
            text = self.read(path)
            self.files[path] = None if text is None else File(path, text)
            if self.files[path]:
                for target in self.files[path].imports.values():
                    self.file(target)
        return self.files[path]

    def resolve(self, path, tok):
        parts = tok.split(".")
        f = self.files[path]
        if len(parts) > 1 and parts[0] in f.imports:
            path, parts = f.imports[parts[0]], parts[1:]
        g = self.file(path)
        for n in range(len(parts), 0, -1):
            name = ".".join(parts[:n])
            if g and name in g.items:
                return (path, name)
            if g and name in g.ctors:
                return (path, g.ctors[name])
        return None

    def toks(self, key):
        return [t for line in self.files[key[0]].items[key[1]][1] for t in line]

    def refs(self, path, toks):
        found = (self.resolve(path, t) for t in toks if IDENT.match(t))
        return {d for d in found if d}

    def deps(self, key):
        return self.refs(key[0], self.toks(key)[2:]) - {key}

    def is_type(self, key):
        kind, lines = self.files[key[0]].items[key[1]]
        return kind == "type" or (kind == "def" and lines[0][-2:] in (["Data", ":"], ["Set", ":"]))

    def reach(self, roots, stop=frozenset()):
        seen, todo = set(), list(roots)
        while todo:
            key = todo.pop()
            if key in seen or key in stop:
                continue
            seen.add(key)
            todo.extend(self.deps(key))
        return seen

    def text(self, key):
        return " ".join(self.toks(key))


def laws(tree):
    """{name: (law file, name)} and the names stated twice."""
    found, dups = {}, []
    for path in LAW_FILES:
        f = tree.file(path)
        if not f:
            continue
        dups.extend(f.dups)
        for name, (kind, _) in f.items.items():
            if kind == "law":
                if name in found:
                    dups.append(name)
                found[name] = (path, name)
    return found, sorted(set(n for n in dups if n in found))


def proven(tree):
    """Laws proven by a def in a file PROOF_ROOT reaches through imports."""
    tree.file(PROOF_ROOT)
    done = set()
    for path, f in tree.files.items():
        if not f or not reaches(tree, PROOF_ROOT, path):
            continue
        for alias, target in f.imports.items():
            if target in LAW_FILES:
                done.update(n[len(alias) + 1:] for n, (k, _) in f.items.items() if k == "def" and n.startswith(alias + "."))
    return done


def reaches(tree, root, path):
    seen, todo = set(), [root]
    while todo:
        p = todo.pop()
        if p == path:
            return True
        if p not in seen and tree.files.get(p):
            seen.add(p)
            todo.extend(tree.files[p].imports.values())
    return False


def runs(tree):
    f = tree.file(KERNEL_ROOT)
    return tree.reach([(KERNEL_ROOT, n) for n in f.items]) if f else set()


def meaning(tree, key, kernel):
    """{definition: text} a law means: itself, the definitions it reaches
    outside the kernel's code, and the types its `for` lines range over,
    with the types of their fields."""
    keys = tree.reach([key], stop=kernel) | {key}
    fors = [t for line in tree.files[key[0]].items[key[1]][1] if line[:1] == ["for"] for t in line[1:]]
    todo = [r for r in tree.refs(key[0], fors) if tree.is_type(r)]
    while todo:
        r = todo.pop()
        if r not in keys:
            keys.add(r)
            todo.extend(d for d in tree.deps(r) if tree.is_type(d))
    return {f"{p}:{n}": tree.text((p, n)) for p, n in keys}


def ledger(text):
    return {line for line in (text or "").splitlines() if re.match(r"^- `[^`]+`", line)}


def changed_laws(old_tree, new_tree, old_ledger, new_ledger, base):
    """A changed law is covered by an entry added since the base naming it,
    or, when its statement stayed, by entries naming every definition
    (`path:Name`) whose change reached it, so one type reviewed once covers
    every law over it."""
    old_laws, _ = laws(old_tree)
    new_laws, _ = laws(new_tree)
    old_kernel, new_kernel = runs(old_tree), runs(new_tree)
    ran = {f"{p}:{n}" for p, n in new_kernel}
    listed = {re.match(r"^- `([^`]+)`", line).group(1) for line in ledger(new_ledger) - ledger(old_ledger)}
    failures, touched, changed = [], set(), set()
    for name, key in sorted(old_laws.items()):
        if name not in new_laws:
            why, defs = "deleted", None
        else:
            old, new = meaning(old_tree, key, old_kernel), meaning(new_tree, new_laws[name], new_kernel)
            if old == new:
                continue
            if old.get(f"{key[0]}:{name}") != new.get(f"{new_laws[name][0]}:{name}"):
                why, defs = "statement differs", None
            else:
                left = sorted(k for k in old.keys() - new.keys() if k in ran)
                diff = sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k) and k not in left)
                defs = set(diff) | set(left)
                touched |= defs
                why = "; ".join(([f"definitions it means differ: {', '.join(diff)}"] if diff else [])
                                + ([f"now run by the kernel, so they leave its meaning for good: {', '.join(left)}"] if left else []))
        changed.add(name)
        if name not in listed and not (defs and defs <= listed):
            failures.append(f"{name}: {why} since {base}; keep it or add an entry to {LEDGER} for the law or for each definition")
    stale = sorted(e for e in listed if e not in changed and e not in touched)
    return failures + [f"{e}: {LEDGER} gained an entry but no law's meaning changed through it since {base}, or the law is new; delete the entry" for e in stale]


def law_failures(tree, strict):
    stated, dups = laws(tree)
    failures = [f"{name}: stated more than once" for name in dups]
    failures += [f"{path}: a line outside any definition: {line}" for path, f in tree.files.items() if f for line in f.stray]
    # bend --verdict fails on an unproven law too; this fails in seconds, not minutes.
    if strict:
        done = proven(tree)
        failures += [f"{name}: no proof reachable from {PROOF_ROOT}" for name in sorted(stated) if name not in done]
    return failures


class Git:
    """Reads files at a revision through one `git cat-file --batch`."""

    def __init__(self, rev):
        self.rev = rev
        self.proc = subprocess.Popen(["git", "cat-file", "--batch"], cwd=ROOT, stdin=subprocess.PIPE, stdout=subprocess.PIPE)

    def __call__(self, path):
        self.proc.stdin.write(f"{self.rev}:{path}\n".encode())
        self.proc.stdin.flush()
        header = self.proc.stdout.readline().split()
        if header[-1:] == [b"missing"]:
            return None
        if len(header) != 3 or header[1] != b"blob":
            sys.exit(f"git cat-file {self.rev}:{path}: {b' '.join(header).decode()}")
        body = self.proc.stdout.read(int(header[2]) + 1)
        return body[:-1].decode()


def work(path):
    p = ROOT / path
    return p.read_text() if p.is_file() else None


def advisory_laws():
    found = []
    for line in (ROOT / "docs/security/open5gs-advisories-2026.md").read_text().splitlines():
        cells = [c.strip() for c in line.split("|")]
        if len(cells) < 10 or not cells[1].startswith("[GHSA-"):
            continue
        found.extend(LAW_RE.findall(cells[8]))
    return found


def law_tickets():
    tickets = {}
    for path in sorted(glob.glob(str(ROOT / "docs/spec/tickets/*.md"))):
        number = Path(path).name.split("-")[0]
        for law in LAW_RE.findall(Path(path).read_text()):
            tickets.setdefault(law, number)
    return tickets


def done_tickets():
    done = set()
    for line in (ROOT / "loop/progress.md").read_text().splitlines():
        m = re.match(r"\|\s*(\d+)\s*\|[^|]*\|\s*done\s*\|", line)
        if m:
            done.add(m.group(1))
    return done


def self_test():
    base = {
        "kernel/main.bend": "import ./step.bend as K\ndef main() -> U32:\n  K.step(K.Up{0})\n",
        "kernel/step.bend": "def Bytes() -> Data:\n  List<&2, U32>\n\ntype Ev is Data:\n  Up{n: Bytes()}\n  Down{}\n\ndef step(n: Bytes()) -> U32:\n  inc(n)\n\ndef inc(n: U32) -> U32:\n  n + 1\n",
        "kernel/spec.bend": "import ./step.bend as K\n# what a good step is\ndef good(n: U32) -> Bool:\n  Bool.and(Char.is_eq('#', '#'), U32.is_lt(n, K.step(n)))\n\ndef also(n: U32) -> Bool:\n  good(n)\n",
        "kernel/LAWS.bend": "import ./spec.bend as S\nimport ./step.bend as K\n\nlaw a.grows:\n  for n: U32\n  {S.also(n) == True{} : Bool}\n\n# typed\nlaw a.events:\n  for +e: List<&2, K.Ev>\n  {K.step(1) == 2 : U32}\n",
        "kernel/ngap/gen/laws.bend": "",
        "kernel/PROOF.bend": "import ./LAWS.bend as L\nimport ./proofs/p.bend as P\n",
        "kernel/proofs/p.bend": "import ../LAWS.bend as Laws\ndef Laws.a.grows(n):\n  0\n\ndef Laws.a.events(e):\n  0\n",
    }
    old_ledger = "# Law changes\n\n- `a.events`: the last merge's entry.\n- `a.grows`: the last merge's entry.\n"

    def run(edits, new_ledger=old_ledger, strict=True):
        tree = {**base, **edits}
        old, new = Tree(base.get), Tree(lambda p: tree.get(p))
        return law_failures(new, strict) + changed_laws(old, new, old_ledger, new_ledger, "base")

    entry = old_ledger + "- `a.grows`: why.\n"
    spec = base["kernel/spec.bend"]
    cases = [
        ("unchanged tree, the last merge's entry kept", {}, old_ledger, 0),
        ("kernel code changed", {"kernel/step.bend": base["kernel/step.bend"].replace("n + 1", "n + 2")}, old_ledger, 0),
        ("helper changed in comments and spacing only", {"kernel/spec.bend": spec.replace("  good(n)", "  good( n )  # same")}, old_ledger, 0),
        ("law restated", {"kernel/LAWS.bend": base["kernel/LAWS.bend"].replace("S.also(n)", "S.good(n)")}, old_ledger, 1),
        ("law restated, entry gained", {"kernel/LAWS.bend": base["kernel/LAWS.bend"].replace("S.also(n)", "S.good(n)")}, entry, 0),
        ("predicate two calls away weakened", {"kernel/spec.bend": spec.replace("U32.is_lt(n, K.step(n))", "True{}")}, old_ledger, 1),
        ("predicate weakened, entry gained", {"kernel/spec.bend": spec.replace("U32.is_lt(n, K.step(n))", "True{}")}, entry, 0),
        ("predicate weakened, only the last merge's entry", {"kernel/spec.bend": spec.replace("U32.is_lt(n, K.step(n))", "True{}")}, old_ledger, 1),
        ("quantified type narrowed", {"kernel/step.bend": base["kernel/step.bend"].replace("  Down{}\n", "")}, old_ledger, 1),
        ("predicate weakened on a column-0 line", {"kernel/spec.bend": spec.replace("K.step(n)))\n", "K.step(n)))\n|| True{}\n")}, old_ledger, 1),
        ("a type the quantified type's field names changed", {"kernel/step.bend": base["kernel/step.bend"].replace("List<&2, U32>", "List<&2, Bool>")}, old_ledger, 1),
        ("quantified type narrowed, entry for the type", {"kernel/step.bend": base["kernel/step.bend"].replace("  Down{}\n", "")}, old_ledger + "- `kernel/step.bend:Ev`: why.\n", 0),
        ("entry for a definition no law's change goes through", {}, old_ledger + "- `kernel/step.bend:Ev`: why.\n", 1),
        ("predicate now run by the kernel", {"kernel/main.bend": "import ./step.bend as K\nimport ./spec.bend as S\ndef main() -> U32:\n  K.step(K.Up{0})\n\ndef dead() -> Bool:\n  S.good(0)\n"}, old_ledger, 1),
        ("entry gained for an unchanged law", {}, entry, 1),
        ("law deleted", {"kernel/LAWS.bend": base["kernel/LAWS.bend"].split("# typed")[0]}, old_ledger, 1),
        ("law stated twice", {"kernel/LAWS.bend": base["kernel/LAWS.bend"] + "\nlaw a.grows:\n  {1 == 1 : U32}\n"}, old_ledger, 2),
        ("proof in a file PROOF.bend does not import", {"kernel/PROOF.bend": "import ./LAWS.bend as L\n"}, old_ledger, 2),
    ]
    bad = 0
    for name, edits, new_ledger, want in cases:
        got = run(edits, new_ledger)
        ok = len(got) == want
        bad += not ok
        print("PASS" if ok else "FAIL", f"{name}: {len(got)} failures, want {want}", *got, sep="\n  " if not ok else " ")
    sys.exit(1 if bad else 0)


def main():
    args = sys.argv[1:]
    if "--self-test" in args:
        self_test()
    tree = Tree(work)
    if "--deps" in args:
        name = args[args.index("--deps") + 1]
        stated = laws(tree)[0]
        if name not in stated:
            sys.exit(f"no law {name}")
        for key, text in sorted(meaning(tree, stated[name], runs(tree)).items()):
            print(key, hashlib.sha256(text.encode()).hexdigest()[:12])
        return
    strict = "--strict" in args
    stated, _ = laws(tree)
    done = proven(tree)
    tickets = law_tickets()
    done_ts = done_tickets()
    failures = law_failures(tree, strict)
    required = 0
    for law in advisory_laws():
        ticket = tickets.get(law)
        if ticket is None:
            failures.append(f"{law}: no ticket in docs/spec/tickets/ names it")
            continue
        if not strict and ticket not in done_ts:
            continue
        required += 1
        if law not in stated:
            failures.append(f"{law}: not stated in kernel/LAWS.bend (ticket {ticket})")
        elif law not in done:
            failures.append(f"{law}: open, no proof reachable from {PROOF_ROOT} (ticket {ticket})")
    if "--base" in args:
        ref = args[args.index("--base") + 1]
        mb = subprocess.run(["git", "merge-base", "HEAD", ref], cwd=ROOT, capture_output=True, text=True)
        if mb.returncode != 0:
            sys.exit(f"no merge base of HEAD and {ref}: {mb.stderr.strip()}")
        base = mb.stdout.strip()
        old = Git(base)
        failures.extend(changed_laws(Tree(old), tree, old(LEDGER), work(LEDGER), f"{ref} (merge base {base[:12]})"))
    failures = list(dict.fromkeys(failures))
    for failure in failures:
        print("FAIL", failure)
    mode = "strict" if strict else "done tickets only"
    print(f"acceptance ({mode}): {required} advisory laws required, {len(stated)} laws stated, {len(failures)} failures")
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
