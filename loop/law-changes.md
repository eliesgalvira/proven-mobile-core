# Law changes

Each law whose meaning differs from `main`, or each definition through which several laws' meanings changed, with why the new meaning is not weaker than the old. A law's meaning is its statement and the definitions outside the kernel's code it reaches; `scripts/acceptance.py --base origin/main` fails for a law whose meaning changed with no entry added since the merge base, and for an added entry whose law's meaning did not change. The review before merging into `main` reads every entry; the merge deletes them.

One line per law or definition: `` - `law.name`: why `` or `` - `kernel/state.bend:Phase`: why ``.

