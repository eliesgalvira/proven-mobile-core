# `--verdict` builds a checker NixOS cannot start

Status: draft, not filed. Found while checking the proofs on a NixOS host (2026-12-06).

## What was attempted and what happened

`nix develop -c bend kernel/PROOF.bend --verdict` on NixOS, with the dev shell's Lean 4.34.0 and
clang. Bend compiles its checker to `~/.bend/bendtt/<hash>/bendtt` and fails to run it:

```
Error: BendTT infrastructure: Could not start dynamically linked executable: ~/.bend/bendtt/e951a3ff12c837f2/bendtt
NixOS cannot run dynamically linked executables intended for generic
linux environments out of the box.
```

The binary asks for `/lib64/ld-linux-x86-64.so.2`, which NixOS does not have: Lean's toolchain
links it for a generic Linux whatever `NIX_CC` says. It needs only glibc (`libc`, `libm`,
`libpthread`, `libdl`, `librt`).

## Smallest reproduction

Any file run with `--verdict` on NixOS with an empty `~/.bend/bendtt/`:

```bend
def main() -> U32:
  0
```

## Environment

- `bend` 2.0.39 (`flake.nix`; the binary has no `--version`)
- `Linux x86_64`
- `clang version 21.1.8`

## Workaround

Patch the built checker once, then rerun (the cache keeps the patched binary):

```
patchelf --set-interpreter $(cat $NIX_CC/nix-support/dynamic-linker) --set-rpath <glibc>/lib ~/.bend/bendtt/<hash>/bendtt
```

A fix in Bend would link the checker with the C compiler on `PATH`, or let the caller name the
interpreter.
