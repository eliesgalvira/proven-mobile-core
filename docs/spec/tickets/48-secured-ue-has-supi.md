# 48 Every secured UE context has its SUPI

Depends on: 44. Estimate: ½–1 day.

## Goal

From the review of ticket 44 (2026-12-01). A message from one association may change another association's UE only when that UE's SUPI is verified (`amf.takeover.authenticated`), so `Ho.aimed` and `Ho.waits` test `Tb.Table.present(B.Digits(), S.Ue.supi(ue))`, and `amf.handover.reset_released_side` carries the premise that the UE has a SUPI. In every reachable state that premise holds: a context enters `SecurityMode` only through `Gmm.secure`, which writes the SUPI, and no later write takes it away. No law says so, so the premise stays in the laws and the SUPI test stays in the code.

State it as an invariant over every event, from the initial state: a UE context whose phase holds a NAS security context (`SecurityMode`, `ContextSetup`, `Registered`, `Switching`, `Handover`) has its SUPI. Prove it through the invariant walk (each Put and each Rephase that writes a secured phase), then drop the SUPI premise from `amf.handover.reset_released_side` (stronger) and say in `loop/decisions.md` whether the SUPI tests in `Ho.aimed` and `Ho.waits` can go.

## Verify

`scripts/check.nu --strict`, `nix build .#checks.x86_64-linux.e2e`, and a review that finds no law weaker than on `main`.
