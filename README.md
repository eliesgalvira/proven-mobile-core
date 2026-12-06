# Proven Mobile Core

> [!WARNING]
> SLOP WARNING: There has been no adult supervision of the code.

The rules of a 5G core (AMF and SMF: registration, PDU sessions, Xn and N2 handover) written as pure functions in [Bend 2](https://github.com/bendlang/bend), aimed at the bug classes behind Open5GS's 2026 security advisories (`docs/security/open5gs-advisories-2026.md`). A thin Rust edge (`edge/`) does the networking, timers and entropy; the user plane is eUPF. Laws are stated in `kernel/LAWS.bend` and count as proven only when `bend kernel/PROOF.bend --verdict` accepts them.

What follows separates what the checker proves from what the proofs take on trust and from what nobody has proven. Law counts are not a measure of any of it and are not given.

## Proven

By `bend kernel/PROOF.bend --verdict`, of the pure kernel (everything under `kernel/` but `kernel/main.bend`):

- **Totality, with no escape.** Every kernel function terminates and covers every case of its input. There is no `@unsafe` and no foreign import outside `kernel/main.bend` (`scripts/check.nu` fails on either), and no array to index past: no message can crash the pure kernel or make it read outside the message.
- **Exact codecs.** The readers of NAS (5GMM, 5GSM, security header), PFCP, the NGAP frame and the edge⇄kernel frame accept exactly what their writer produces (`*.roundtrip`, `*.decode_valid`, `*.suffix`): a read consumes exactly the declared length, and what decodes is valid by type.

- **Every reachable state is well formed** (`kernel.trace.well_formed`). For every list of inputs, the state the kernel reaches from its initial state satisfies all thirteen state invariants at once (`Trace.WellFormed` in `kernel/LAWS.bend`): a valid configuration, unique context and session identities, each context holding the identities its phase calls for, every session owned, no context stored Created, every context on an association with NG Setup done, context and session keys apart, sessions known to the UPF past Creating, a bounded Accept, one owner per handover, a renewed context last sent its Security Mode Command, and each context listing each session release it owes once. Every premise the laws below take of the whole state before a step is one of these, so each holds at every step of every run.

And these properties of the kernel's step, each over every event:

1. **Identities are never shared** (`amf.indexes.unique`, `smf.ip_pool.unique`): no two UE contexts share a key, SUPI, 5G-TMSI or RAN-UE-NGAP-ID on an association; no two sessions share a SEID, UE IPv4 address or uplink TEID.
2. **A gone UE is never acted for** (`amf.release.forgets_ue`, `amf.sessions.owned`): no action a step starts is tagged with the key of a UE context that no longer exists, and every session belongs to a context but while the UPF deletes it. See Trusted for what the tag does not cover.
3. **Only the owner moves a UE, outside Xn** (`amf.ue_context_release.owner_only`, `amf.handover.owner_only`, `amf.handover.single_owner`): release, setup responses, Uplink NAS Transport and the N2 handover messages from an association that does not own the UE change nothing; a UE in N2 handover stays with its source until the target's Handover Notify.
4. **NAS downlink is protected and fresh** (`nas_sec.downlink_protected`, `nas_sec.downlink_fresh`): once a UE holds a NAS security context, no plain NAS message goes to it, and a step seals its NAS messages in turn from the COUNT the last step left, so no COUNT is used twice under one context's keys.
5. **Failures release what they made** (`smf.establish.failure_releases`, `smf.deletion.armed`, `smf.deletion.held`, `amf.guard.expires`): every failure path of a PDU session leaves it owned by no UE and deleted at the UPF under a bounded retransmission, and a context whose guard fires at its retry limit is released.

The table in `docs/security/open5gs-advisories-2026.md` says, advisory by advisory, which law closes it and how: on the receive path, by a constant output, or because the kernel never parses the field.

## Trusted (the trusted computing base)

The proofs say nothing of these, and the system is only as sound as they are:

- **The Rust edge** (`edge/`): SCTP (with `unsafe` FFI), UDP, PFCP routing to and from the UPF, timers and entropy. It is tested, not proven.
- **The I/O loop** of `kernel/main.bend`, the only place `@unsafe` is allowed.
- **The compiler.** `bend` compiles the kernel to C; nothing proves that the binary means what Lean, behind `--verdict`, checked.
- **Tags against wire bytes.** Laws about what a step sends speak of the UE key each action is tagged with (`Ng.Act.ue`), not of the SEID or AMF-UE-NGAP-ID in its rendered bytes.

  Of the last two, `edge/tests/kernel_bin.rs` (run by the gate) tests one run: the compiled kernel behind the edge's link replays a capture with two UEs, a release, an Xn handover and both gNBs going down, and every NGAP and PFCP message it sends is decoded independently and checked for its association, stream, UE NGAP IDs and SEID. That is a test of one trace, not a proof.
- **The RAN in Xn handover.** As TS 38.413 §8.4.4 has it, a Path Switch Request from any gNB that has completed NG Setup moves a registered UE to that gNB, named only by its AMF-UE-NGAP-ID, and those IDs are handed out in sequence, so they can be guessed. `amf.takeover.secured_only` proves only that a UE changing hands had passed 5G-AKA, not who sent the request.

## Not proven

- **NGAP conformance to TS 38.413.** The generated NGAP codec is proven consistent with itself (its reader inverts its writer), which a fault shared by both would pass. Agreement with the standard rests on the captured and hand-written vectors `tools/ngap-gen/oracle.py` checks against pycrate.
- **Cryptographic correctness.** The laws on SHA-256, HMAC, AES, CMAC, MILENAGE, the KDF and X25519 fix their output lengths only; their values rest on the test vectors in `test-vectors/spec/`.
- **Liveness.** That a guard timer fires is the edge's promise; no law says that, under fair timers, every UE or session reaches an end.
- **NAS keys across renewals.** `nas_sec.downlink_fresh` compares a step's keys with the ones the row held just before; that keys used once never come back in a later renewal rests on 5G-AKA drawing fresh randomness, which no law states.

Deliberately out of scope: 4G, voice, roaming, policy and charging, and handover beyond milestone 2 (see `AGENTS.md`).

## Checking it

`nix develop -c nu scripts/check.nu` runs the gate (the proofs, the kernel tests, the edge's tests and the acceptance list), and `nix flake check` runs the end-to-end test (UERANSIM and PacketRusher against the kernel and eUPF in NixOS VMs) and the edge's SCTP test.

0BSD, see LICENSE.
