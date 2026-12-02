# A Rust APER oracle for NGAP: hampi 0.7.2

Ticket 43 replaces pycrate in `tools/ngap-gen/oracle.py` with an independent APER codec, never the generator's own. Done 2026-12-01 against the six unedited modules of TS 38.413 V17.15.0 in `tools/ngap-gen/asn/`.

## Verdict

**hampi cannot be the oracle yet; pycrate stays.** hampi round-trips all 56 NGAP vectors, but on other valid NGAP it decodes some values wrongly without an error. It also rejects inputs pycrate decodes, and it cannot read JER. An oracle that is silently wrong on extension values cannot check a codec whose show form prints them. `oracle.py` now takes the type model from `pmc-tools ngap schema`, so pycrate is its only Python dependency.

The other Rust candidates were ruled out in `docs/research/ngap-asn1-tooling.md`: rasn-compiler's stock backend types every IE value as `Any`, and asn1rs has no information object classes.

## What was run

- `asn1-compiler`, `asn1-codecs` and `asn1_codecs_derive` 0.7.2, the latest release (2025-08-26), all Apache-2.0 OR MIT.
- The compiler runs either from `build.rs` or as the separate `rs-asn1c` binary; both produce the same code.
- It took the six modules unedited, with nine "Not found … Dummy References" warnings for the container parameters, and the generated Rust compiles without warnings.

| Check | Result |
|---|---|
| The 56 NGAP messages in `test-vectors/` decode, every IE value in its concrete type | 56/56 |
| Re-encoded to the same bytes | 56/56 |
| Transfers inside `OCTET STRING (CONTAINING …)` decode and re-encode | all |
| Bounds of the 380 named INTEGER, ENUMERATED, string and SEQUENCE OF types, compared with pycrate | 2 disagree (gap 2) |

## Gaps

Each was reproduced with pycrate's answer to the same input alongside.

1. **IEs whose TYPE is a built-in OCTET STRING have no variant.** This covers 19 rows in 18 object sets: every object-level `OCTET STRING (CONTAINING X)` row (the MBS and multicast transfers, and extension 145 in PDUSessionResourceItemCxtRelCpl-ExtIEs), plus `TYPE OCTET STRING` rows 42 (RerouteNASRequest) and 239, 246 and 247 (UplinkNASTransport). An UplinkNASTransport carrying IE 239 fails with `Key 239 Not Found`.
2. **The extensible union bound keeps only its first range.** `ExpectedActivityPeriod` and `ExpectedIdlePeriod ::= INTEGER (1..30|40|50|60|80|100|120|150|180|181, ...)` get the root 1..30; pycrate uses 1..181, the smallest range holding the whole union.
   - Encoding 40 fails with `Cannot encode integer 40 - greater than upper bound 30`.
   - pycrate's encoding of 40, `1380`, decodes as 5 with no error.
   - The Python generator took the same first range. `pmc-tools ngap gen` stops with an error on a union instead; no type in tiers M and R has one.
3. **ENUMERATED extension values decode as root values.** `RRCEstablishmentCause` from `80` (`notAvailable`, the first addition) decodes as root value 0 and re-encodes as `00`. The decoder drops the extension bit, and the encoder always writes it clear.
4. **An unknown IE id in an extensible object set is an error.** pycrate keeps it as raw bytes, as TS 38.413 §10.3 needs for criticality `ignore`. The InitialContextSetupResponse `200e0014000003000a40020001005540020001270f400100`, carrying IE 9999, fails with `Key 9999 Not Found`.
5. **No JER.** hampi's serde form is its own, not X.697. Reading the `jer` of the hand-made vectors fails with ``unknown variant `initiatingMessage` ``.
6. **Field-level CONTAINING is kept as bytes**, without the contained type. An oracle would have to supply the 27 field-to-type pairs itself.

Gaps 3 and 4 make the `x…` and raw-hex cases of show.bend's normal form unreachable from hampi values. Gaps 1 to 4 have no open issue upstream, as far as a search of hampi's tracker shows.

## What would unblock it

- Fixes upstream for gaps 1 to 4. Gap 5 is not a blocker: `oracle.py`'s JER step checks the hand-made vectors' provenance, and a separate tool could keep doing that.
- A printer for show.bend's normal form generated beside hampi's bindings, from the same ASN.1. serde and Debug don't carry the bounds, root counts and CONTAINING targets that form needs. This is about one to two days of work. Its main risk is mapping hampi's names for inline types, such as `{Parent}ProtocolIEs_EntryValue`.
