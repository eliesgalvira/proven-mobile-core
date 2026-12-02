# Blockers

One entry per blocker: ticket, what was tried, smallest reproduction, what would unblock it.

## 3GPP deviations from the 2026-11-29 audit: APER fragmented lengths (ticket 12)

X.691 §11.9.3.8 and TS 38.413 §9.5: a length of 16384 or more (and any length of a type whose upper bound is 64K or more) is encoded in fragments of 16K, 32K, 48K or 64K items, each after a one-octet header, then the remainder with its own length. `kernel/aper.bend`'s `Len.read` refuses them (`B.Unsupported{192}`, `Len.valid` below 16384), so the UL PDCP SN18 receive-status bitmap of Uplink RAN Status Transfer (`BIT STRING (SIZE(1..131072))`) cannot be read above 16383 bits.

- **Not started; much larger than it looks.** Fragmentation interleaves headers with content, so a length is no longer read once before the content: every reader and writer of an unconstrained or large-bounded length (octet strings, bit strings, SEQUENCE OF, open types) needs a fragment loop, and the laws `aper.len.roundtrip`, `aper.size.*`, `aper.octets.*`, `aper.pack.roundtrip` and the generated codecs' `*.roundtrip`/`*.decode_valid`/`*.suffix` (`kernel/ngap/gen/proofs.bend`, produced under `tools/`) must be re-proven over the fragment loop. The generator change belongs to the `tools/` lane; the pycrate oracle's boundary cases (16383 and 16384 bits, 131072 bits) too (`loop/decisions.md`).
- **What would unblock it:** a session for `kernel/aper.bend` and `kernel/proofs/aper.bend` coordinated with a generator change in `tools/` so the generated codecs call the fragment loop.
