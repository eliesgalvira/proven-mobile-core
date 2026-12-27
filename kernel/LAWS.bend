import Base
import ./bytes.bend as B
import ./crypto/sha256.bend as S
import ./crypto/hmac.bend as H
import ./crypto/aes.bend as A
import ./crypto/ctr.bend as Ctr
import ./crypto/cmac.bend as M
import ./crypto/milenage.bend as Mil
import ./crypto/kdf.bend as K
import ./plmn.bend as P
import ./crypto/x25519.bend as X
import ./suci.bend as Su
import ./nas/security.bend as N
import ./nas/ie.bend as I
import ./nas/mm.bend as Mm
import ./nas/mobile_id.bend as Mi
import ./nas/sm.bend as Sm
import ./nas/sm_ies.bend as Q
import ./aper.bend as Ap
import ./ngap/frame.bend as Fr
import ./ngap/gen/types.bend as G
import ./ngap/gen/views.bend as GV
import ./pfcp.bend as Pf
import ./tlv.bend as T
import ./frame.bend as F
import ./table.bend as Tb
import ./state.bend as St
import ./step.bend as Ke
import ./amf/ngap.bend as Ng
import ./amf/gmm.bend as Gm
import ./smf/gsm.bend as Gs
import ./ausf.bend as Au
import ./smf/n4.bend as Up
import ./smf/switch.bend as Sw
import ./amf/path_switch.bend as Ps
import ./amf/handover.bend as Ho

# Range conditions are stated as mask equations: `U32.and(255, v) == v` is "v fits in 8 bits".

# bytes (ticket 02)
# -----------------

law bytes.u8.roundtrip:
  for v: U32
  for rest: B.Bytes()
  for e: {U32.and(255, v) == v : U32}
  {B.u8(B.write_u8(v, rest)) == Done{(v, rest)} : B.Read(U32)}

law bytes.u16.roundtrip:
  for v: U32
  for rest: B.Bytes()
  for e: {U32.and(65535, v) == v : U32}
  {B.u16(B.write_u16(v, rest)) == Done{(v, rest)} : B.Read(U32)}

law bytes.u24.roundtrip:
  for v: U32
  for rest: B.Bytes()
  for e: {U32.and(16777215, v) == v : U32}
  {B.u24(B.write_u24(v, rest)) == Done{(v, rest)} : B.Read(U32)}

law bytes.u32.roundtrip:
  for v: U32
  for rest: B.Bytes()
  {B.u32(B.write_u32(v, rest)) == Done{(v, rest)} : B.Read(U32)}

law bytes.nibbles.roundtrip:
  for hi: U32
  for lo: U32
  for rest: B.Bytes()
  for eh: {U32.and(15, hi) == hi : U32}
  for el: {U32.and(15, lo) == lo : U32}
  {B.nibbles(B.write_nibbles(hi, lo, rest)) == Done{((hi, lo), rest)} : B.Read(B.Nibbles())}

law bytes.take.length:
  for +n: Nat
  for +bs: B.Bytes()
  for taken: B.Bytes()
  for rest: B.Bytes()
  for +e: {B.take(n, bs) == Done{(taken, rest)} : B.Read(B.Bytes())}
  {List.length(&2, U32, taken) == n : Nat} & {List.append(&2, U32, taken, rest) == bs : B.Bytes()}

# Every reader on an input shorter than its width answers Fail{B.Short{}}.
law bytes.short_input_fails:
  for +bs: B.Bytes()
  ({Nat.is_lt(List.length(&2, U32, bs), 1n) == True{} : Bool} -> {B.u8(bs) == Fail{B.Short{}} : B.Read(U32)})
  & ({Nat.is_lt(List.length(&2, U32, bs), 2n) == True{} : Bool} -> {B.u16(bs) == Fail{B.Short{}} : B.Read(U32)})
  & ({Nat.is_lt(List.length(&2, U32, bs), 3n) == True{} : Bool} -> {B.u24(bs) == Fail{B.Short{}} : B.Read(U32)})
  & ({Nat.is_lt(List.length(&2, U32, bs), 4n) == True{} : Bool} -> {B.u32(bs) == Fail{B.Short{}} : B.Read(U32)})
  & ({Nat.is_lt(List.length(&2, U32, bs), 1n) == True{} : Bool} -> {B.nibbles(bs) == Fail{B.Short{}} : B.Read(B.Nibbles())})
  & (@n: Nat -> {Nat.is_lt(List.length(&2, U32, bs), n) == True{} : Bool} -> {B.take(n, bs) == Fail{B.Short{}} : B.Read(B.Bytes())})

# Advisory GHSA-vp44-3q85-5cm4: the TBCD decoder of MSIN, IMEI and IMEISV
# yields at most 2k digits from k bytes, each 0..9; encoding d digits yields
# ceil(d/2) bytes.
law bytes.tbcd.length:
  for +bs: B.Bytes()
  for +digits: B.Digits()
  for e: {B.Tbcd.decode(bs) == Done{digits} : Result<&2, &2, B.Err, B.Digits()>}
  {Nat.is_le(List.length(&2, U32, digits), Nat.double(List.length(&2, U32, bs))) == True{} : Bool}
  & {B.Tbcd.all_digits(digits) == True{} : Bool}
  & (@ds: B.Digits() -> @out: B.Bytes() -> {List.length(&2, U32, B.write_tbcd(ds, out))
      == Nat.add(B.Tbcd.byte_count(List.length(&2, U32, ds)), List.length(&2, U32, out)) : Nat})

# crypto: SHA-256 and HMAC (ticket 04)
# ------------------------------------
# Correctness against FIPS 180-4 and RFC 4231 is established by the test vectors.

law sha256.length:
  for msg: B.Bytes()
  {List.length(&2, U32, S.sha256(msg)) == 32n : Nat}

law hmac.length:
  for key: B.Bytes()
  for msg: B.Bytes()
  {List.length(&2, U32, H.hmac(key, msg)) == 32n : Nat}

# crypto: AES-128, CTR and CMAC (ticket 05)
# -----------------------------------------
# Correctness against FIPS 197, SP 800-38A and RFC 4493 is established by the test vectors.

law aes.block_length:
  for key: B.Bytes()
  for block: B.Bytes()
  {List.length(&2, U32, A.aes128(key, block)) == 16n : Nat}

law ctr.length:
  for +key: B.Bytes()
  for +iv: B.Bytes()
  for +m: B.Bytes()
  {List.length(&2, U32, Ctr.ctr(key, iv, m)) == List.length(&2, U32, m) : Nat}

law ctr.involution:
  for +key: B.Bytes()
  for +iv: B.Bytes()
  for +m: B.Bytes()
  {Ctr.ctr(key, iv, Ctr.ctr(key, iv, m)) == m : B.Bytes()}

law cmac.length:
  for +key: B.Bytes()
  for msg: B.Bytes()
  {List.length(&2, U32, M.cmac(key, msg)) == 16n : Nat}

# crypto: MILENAGE (ticket 06)
# ---------------------------
# Correctness against TS 35.208 is established by the test vectors.

law milenage.lengths:
  for +key: B.Bytes()
  for +opc: B.Bytes()
  for +rand: B.Bytes()
  for +sqn: B.Bytes()
  for +amf: B.Bytes()
  {List.length(&2, U32, Mil.milenage.f1(key, opc, rand, sqn, amf)) == 8n : Nat}
  & ({List.length(&2, U32, Mil.milenage.f1_star(key, opc, rand, sqn, amf)) == 8n : Nat}
  & ({List.length(&2, U32, Mil.milenage.f2(key, opc, rand)) == 8n : Nat}
  & ({List.length(&2, U32, Mil.milenage.f3(key, opc, rand)) == 16n : Nat}
  & ({List.length(&2, U32, Mil.milenage.f4(key, opc, rand)) == 16n : Nat}
  & ({List.length(&2, U32, Mil.milenage.f5(key, opc, rand)) == 6n : Nat}
  & {List.length(&2, U32, Mil.milenage.f5_star(key, opc, rand)) == 6n : Nat})))))

# crypto: 5G key derivation (ticket 07)
# -------------------------------------

law kdf.length:
  for +key: B.Bytes()
  for +fc: U32
  for +ps: List<&2, B.Bytes()>
  for +ck: B.Bytes()
  for +ik: B.Bytes()
  for +snn: B.Bytes()
  for +sqn_xor_ak: B.Bytes()
  for +rand: B.Bytes()
  for +res: B.Bytes()
  for +res_star: B.Bytes()
  for +k_ausf: B.Bytes()
  for +k_seaf: B.Bytes()
  for +supi: B.Bytes()
  for +abba: B.Bytes()
  for +k_amf: B.Bytes()
  for +alg: U32
  for +count: U32
  {List.length(&2, U32, K.kdf(key, fc, ps)) == 32n : Nat}
  & ({List.length(&2, U32, K.kdf.k_ausf(ck, ik, snn, sqn_xor_ak)) == 32n : Nat}
  & ({List.length(&2, U32, K.kdf.res_star(ck, ik, snn, rand, res)) == 16n : Nat}
  & ({List.length(&2, U32, K.kdf.hres_star(rand, res_star)) == 16n : Nat}
  & ({List.length(&2, U32, K.kdf.k_seaf(k_ausf, snn)) == 32n : Nat}
  & ({List.length(&2, U32, K.kdf.k_amf(k_seaf, supi, abba)) == 32n : Nat}
  & ({List.length(&2, U32, K.kdf.k_nas_enc(k_amf, alg)) == 16n : Nat}
  & ({List.length(&2, U32, K.kdf.k_nas_int(k_amf, alg)) == 16n : Nat}
  & {List.length(&2, U32, K.kdf.k_gnb(k_amf, count)) == 32n : Nat})))))))

# NH and NCC (ticket 26)
# ----------------------

law kdf.nh.length:
  for +k_amf: B.Bytes()
  for +sync: B.Bytes()
  {List.length(&2, U32, K.kdf.nh(k_amf, sync)) == 32n : Nat}

# TS 33.501 §6.9.2.1.1: a new {NH, NCC} pair chains NH from the stored NH
# under the same KAMF, and NCC is the stored NCC plus 1 modulo 8. The stored
# pair at initial setup is the first step from KgNB, a virtual NH with NCC 0.
# A UE keeps only its latest pair and `St.Nh.next` takes no NH of its own, so
# a derivation from an older NH can't be represented.
law amf.ncc.chain:
  for +k_amf: B.Bytes()
  for +nh: B.Bytes()
  for +ncc: U32
  for +k_gnb: B.Bytes()
  {St.Nh.next(St.Nh{k_amf, nh, ncc}) == St.Nh{k_amf, K.kdf.nh(k_amf, nh), U32.mod(U32.add(ncc, 1), 8)} : St.Nh}
  & {St.Nh.initial(k_amf, k_gnb) == St.Nh{k_amf, K.kdf.nh(k_amf, k_gnb), 1} : St.Nh}

# TS 33.501 §6.9.2.1.1: a UE's {NH, NCC} pair moves only along its chain.
# After any step, a context that held a pair holds it or the next one
# (Handover Required, Path Switch), and one that held none was in Security
# Mode and holds Nh.initial of the K_AMF it derived there and of a KgNB the
# same step sends it in Initial Context Setup (Security Mode Complete;
# amf.ncc.chain gives its NCC, 1). So the stored pair never goes back, skips
# one or starts again. It holds where the contexts are unique
# (amf.indexes.unique).
law amf.ncc.step:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +m: St.Nh
  for +k_amf: B.Bytes()
  for +nh: B.Bytes()
  for +ncc: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +en: {St.Ue.nh(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == Some{St.Nh{k_amf, nh, ncc}} : Maybe<&2, St.Nh>}
  ({St.Ue.nh(Tb.Table.get(St.Ue, k, St.State.ues(st))) == Some{m} : Maybe<&2, St.Nh>} -> {St.Nh{k_amf, nh, ncc} == m : St.Nh} | {St.Nh{k_amf, nh, ncc} == St.Nh.next(m) : St.Nh})
  & ({St.Ue.nh(Tb.Table.get(St.Ue, k, St.State.ues(st))) == None{} : Maybe<&2, St.Nh>} -> {St.Ue.mode_k_amf(Tb.Table.get(St.Ue, k, St.State.ues(st))) == Some{k_amf} : Maybe<&2, B.Bytes()>} & {Ng.Acts.seeds(k_amf, k, St.Nh{k_amf, nh, ncc}, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool})

# Advisory GHSA-f9c2-535p-3mwc: the serving network name the AUSF derives keys
# with, built from the configured PLMN, is never empty: every configuration the
# kernel holds is valid (kernel.config.valid).
law kdf.snn.nonempty:
  for +cfg: St.Cfg
  for +e: {St.Cfg.valid(cfg) == True{} : Bool}
  {List.is_empty(&2, U32, Au.Ausf.snn(St.Cfg.plmn(cfg))) == False{} : Bool}

# PLMN identity (ticket 08)
# -------------------------

law plmn.roundtrip:
  for +p: P.Plmn
  for rest: B.Bytes()
  for +v: {P.Plmn.valid(p) == True{} : Bool}
  {P.Plmn.read(P.Plmn.write(p, rest)) == Done{(p, rest)} : B.Read(P.Plmn)}

law plmn.decode_valid:
  for +bs: B.Bytes()
  for +p: P.Plmn
  for +rest: B.Bytes()
  for e: {P.Plmn.read(bs) == Done{(p, rest)} : B.Read(P.Plmn)}
  {P.Plmn.valid(p) == True{} : Bool}

law plmn.suffix:
  for +bs: B.Bytes()
  for +p: P.Plmn
  for +rest: B.Bytes()
  for e: {P.Plmn.read(bs) == Done{(p, rest)} : B.Read(P.Plmn)}
  {List.drop(&2, U32, bs, 3n) == rest : B.Bytes()}

# X25519 and SUCI (ticket 08)
# ---------------------------

law x25519.length:
  for k: B.Bytes()
  for +u: B.Bytes()
  {List.length(&2, U32, X.x25519(k, u)) == 32n : Nat}

# Advisory GHSA-vp5f-rg8g-8p7j: a Profile A scheme output is accepted only when
# it holds the ephemeral key, at least one ciphertext byte and the 8-byte MAC;
# the received MAC is compared with the expected one over all 8 bytes; and a
# mismatch answers Fail, never a SUPI.
law suci.deconceal.length_checked:
  for +key: B.Bytes()
  for +output: B.Bytes()
  for msin: B.Digits()
  (({Nat.is_lt(List.length(&2, U32, output), 41n) == True{} : Bool} -> {Su.Suci.deconceal_a(key, output) == Fail{B.Short{}} : Result<&2, &2, B.Err, B.Digits()>})
  & (({Su.Suci.deconceal_a(key, output) == Done{msin} : Result<&2, &2, B.Err, B.Digits()>} ->
      {Su.Suci.tag(key, output) == Su.Suci.mac(output) : B.Bytes()} & {List.length(&2, U32, Su.Suci.tag(key, output)) == 8n : Nat})
  & ({B.bytes_eq(Su.Suci.tag(key, output), Su.Suci.mac(output)) == False{} : Bool} -> {Result.is_fail(&2, &2, B.Err, B.Digits(), Su.Suci.deconceal_a(key, output)) == True{} : Bool})))

law suci.null_scheme.roundtrip:
  for +plmn: P.Plmn
  for +routing: B.Digits()
  for +msin: B.Digits()
  for +v: {P.Plmn.valid(plmn) == True{} : Bool}
  for +r: {Su.Routing.valid(routing) == True{} : Bool}
  for +m: {B.Tbcd.all_digits(msin) == True{} : Bool}
  {Su.Suci.read(Su.Suci.write(Su.Suci.null(plmn, routing, msin))) == Done{Su.Suci.null(plmn, routing, msin)} : Result<&2, &2, B.Err, Su.Suci>}
  & {Su.Suci.null_msin(B.write_tbcd(msin, [])) == Done{msin} : Result<&2, &2, B.Err, B.Digits()>}

# NAS security (ticket 09)
# ------------------------

# Integrity verification compares all 4 MAC bytes, and a message shorter than
# its header plus MAC answers Fail.
law nas_sec.mac_full_length:
  for +keys: N.Nas.Keys
  for +dir: U32
  for +count: N.Nas.Count
  for +msg: B.Bytes()
  for +o: N.Nas.Opened
  ({Nat.is_lt(List.length(&2, U32, msg), 7n) == True{} : Bool} -> {N.Nas.open(keys, dir, count, msg) == Fail{B.Short{}} : Result<&2, &2, B.Err, N.Nas.Opened>})
  & ({N.Nas.open(keys, dir, count, msg) == Done{o} : Result<&2, &2, B.Err, N.Nas.Opened>} ->
     {N.Nas.received_mac(msg) == N.Nas.mac(N.Nas.Keys.ia(keys), N.Nas.Keys.k_int(keys), N.Nas.Count.value(count), N.Nas.Keys.bearer(keys), dir, List.drop(&2, U32, msg, 6n)) : B.Bytes()}
     & {List.length(&2, U32, N.Nas.received_mac(msg)) == 4n : Nat})

# unprotect(protect(m)) = m, for NEA0 and NEA2 with NIA2 and every header type.
law nas_sec.roundtrip:
  for +keys: N.Nas.Keys
  for +prot: N.Nas.Protection
  for +dir: U32
  for +count: N.Nas.Count
  for +plain: B.Bytes()
  {N.Nas.open(keys, dir, count, N.Nas.seal(keys, prot, dir, count, plain)) == Done{N.Opened{prot, plain}} : Result<&2, &2, B.Err, N.Nas.Opened>}

# Accepting an uplink message moves the stored uplink COUNT forward, and a
# message repeating the last accepted sequence number is never accepted.
law nas_sec.count_monotonic:
  for +ctx: N.Nas.Ctx
  for +msg: B.Bytes()
  for +u: N.Nas.Unprotected
  for +last: N.Nas.Count
  for +e: {N.Nas.unprotect(ctx, msg) == Done{u} : Result<&2, &2, B.Err, N.Nas.Unprotected>}
  for +s: {N.Nas.Ctx.ul(ctx) == Some{last} : Maybe<&2, N.Nas.Count>}
  {N.Nas.Count.advanced(last, N.Nas.Unprotected.count(u)) == True{} : Bool}
  & {U32.is_eq(N.Nas.Count.sqn(last), N.Nas.Count.sqn(N.Nas.Unprotected.count(u))) == False{} : Bool}

# TS 24.501 §4.4.3.1, TS 33.501 §6.4.3.1: a NAS COUNT is 24 bits, a 16-bit
# overflow counter and an 8-bit sequence number, and its 32-bit input to
# 128-NIA2 and 128-NEA2 is its zero extension (Nas.Count.value: 0x00 ||
# overflow || sqn). This law states that arithmetic, unfolding the kernel
# definitions it names: a COUNT has room (Nas.Count.room) inside the 24 bits
# and short of the last, 2^24 - 1, which has none; the COUNT after one with
# room is advanced over it, the same overflow with a larger sequence number
# or the next overflow, so it never wraps; the old successor took the last
# COUNT to 0x01000000, outside the 24 bits; and the uplink estimate never
# gives a COUNT outside them. That no downlink COUNT is used twice, across
# steps as well as within one, is nas_sec.downlink_fresh's claim: it asks
# every message to sit at a COUNT with room and the next message at the
# COUNT after it, from where the context left off.
law nas_sec.count_24_bits:
  for +o: U32
  for +s: U32
  for +ctx: N.Nas.Ctx
  for +msg: B.Bytes()
  for +u: N.Nas.Unprotected
  {N.Nas.Count.room(N.Count{o, s}) == Bool.and(U32.is_lt(s, 256), Bool.or(U32.is_lt(o, 65535), Bool.and(U32.is_eq(o, 65535), U32.is_lt(s, 255)))) : Bool}
  & {N.Nas.Count.valid(N.Count{o, s}) == Bool.and(U32.is_lt(o, 65536), U32.is_lt(s, 256)) : Bool}
  & {N.Nas.Count.value(N.Count{o, s}) == U32.or(U32.shln(o, 8n), s) : U32}
  & ({N.Nas.Count.room(N.Count{o, s}) == True{} : Bool} -> {N.Nas.Count.advanced(N.Count{o, s}, N.Nas.Count.next(N.Count{o, s})) == True{} : Bool})
  & ({U32.is_eq(s, 255) == True{} : Bool} -> {N.Nas.Count.next(N.Count{o, s}) == N.Count{U32.inc(o), 0} : N.Nas.Count})
  & ({U32.is_eq(s, 255) == False{} : Bool} -> {N.Nas.Count.next(N.Count{o, s}) == N.Count{o, U32.inc(s)} : N.Nas.Count})
  & {N.Nas.Count.room(N.Count{65535, 255}) == False{} : Bool}
  & {N.Nas.Count.value(N.Nas.Count.next(N.Count{65535, 255})) == 16777216 : U32}
  & ({N.Nas.unprotect(ctx, msg) == Done{u} : Result<&2, &2, B.Err, N.Nas.Unprotected>} -> {N.Nas.Count.valid(N.Nas.Unprotected.count(u)) == True{} : Bool})

# TS 33.501 §6.4.3.1, §6.9.4: a NAS COUNT never wraps under one key. Either
# COUNT of a registered UE's context at or past 0xFFFF00 (N.Nas.Ctx.due)
# leaves 255 COUNTs to renew the keys before it runs out: the UE's next
# verified UL NAS Transport, its 5GSM message left unread, starts a primary
# authentication under the context in force (a COUNT that crosses on the
# downlink waits for it, as no other step has fresh entropy for a RAND). The
# step is stated by all it does (Ng.Step.turns): only the UE's own row
# changes, in place, to renewing, under a guard at no retry, its downlink
# COUNT one past the Authentication Request sealed at the COUNT it held,
# ciphered under its keys, with the vector from the subscriber's next SQN and
# the RAND the step's entropy gives, and the next ngKSI; that request in DL
# NAS Transport and T3560 are the actions, and the subscriber's SQN moves on.
# Where the COUNT held has no room nothing is sealed and the UE is released;
# where the request leaves none, it goes and then the UE is released (UE
# Context Release Command under its guard), as it is, at once, when its
# subscriber is gone; the vector is drawn otherwise. The kernel definitions
# named are pinned by their unfoldings; nas_sec.renewal_rekeys and
# nas_sec.renewal_completes state the renewal's next steps,
# nas_sec.downlink_fresh the COUNTs each context uses.
law nas_sec.count_exhaustion:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +nas: B.Bytes()
  for +uli: G.UserLocationInformation
  for +a: U32
  for +r: B.Bytes()
  for +sm: U32
  for +s: B.Digits()
  for +tm: Maybe<&2, U32>
  for +rg: B.Bytes()
  for +n: U32
  for +ld: B.Bytes()
  for +nh: St.Nh
  for +prot: N.Nas.Protection
  for +plain: B.Bytes()
  for +count: N.Nas.Count
  for +keys: N.Nas.Keys
  for +d: N.Nas.Count
  for +ul: Maybe<&2, N.Nas.Count>
  for +fields: List<&2, I.Field>
  for +opts: List<&2, I.Ie>
  for +old: N.Nas.Ctx
  for +released: Maybe<&2, St.Side>
  for +cf: St.Cfg
  for +sub: Au.Subscriber
  for +sub2: Au.Subscriber
  for +av: Au.Av
  for +i: U32
  for +o: U32
  for +q: U32
  for +key: U32
  for +u: St.Ue
  for +msg: B.Bytes()
  for +x: U32
  for +w: Au.Av
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, uli}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  for +eo: {Gm.Gmm.owner(st, assoc, k, ran) == Some{St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Registered{old, nh, released}, ld}} : Maybe<&2, St.Ue>}
  for +eu: {N.Nas.unprotect(old, nas) == Done{N.Unprotected{prot, plain, count, N.Ctx{keys, d, ul}}} : Result<&2, &2, B.Err, N.Nas.Unprotected>}
  for +em: {Mm.Mm.read(plain) == Done{Mm.Mm{Mm.UlNasTransport{}, fields, opts}} : Result<&2, &2, B.Err, Mm.Mm>}
  for +dd: {N.Nas.Ctx.due(N.Ctx{keys, d, ul}) == True{} : Bool}
  for +ecf: {St.State.config(st) == Some{cf} : Maybe<&2, St.Cfg>}
  ({Au.Subscribers.find(s, St.State.subs(st)) == Some{sub} : Maybe<&2, Au.Subscriber>} -> {Au.Subscriber.with_sqn(sub, Au.Sqn.next(Au.Subscriber.sqn(sub))) == sub2 : Au.Subscriber} -> {Au.Av.make(sub2, Au.Ausf.snn(St.Cfg.plmn(cf)), List.take(&2, U32, entropy, 16n)) == av : Au.Av} ->
    ({N.Nas.Count.room(d) == True{} : Bool} -> {N.Nas.Count.room(N.Nas.Count.next(d)) == True{} : Bool} -> Ng.Step.turns(st, Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), k, St.Ue{a, r, sm, Some{s}, tm, rg, U32.xor(n, 1), St.Renewing{St.Guard{0}, N.Ctx{keys, N.Nas.Count.next(d), ul}, nh, St.Challenge{av, False{}}}, Gm.Gmm.auth_request(U32.xor(n, 1), av)}, Au.Subscribers.update(sub2, St.State.subs(st)), [Ng.DlNas{a, sm, k, r, N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), d, Gm.Gmm.auth_request(U32.xor(n, 1), av))}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}], i))
    & ({N.Nas.Count.room(d) == True{} : Bool} -> {N.Nas.Count.room(N.Nas.Count.next(d)) == False{} : Bool} -> Ng.Step.turns(st, Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), k, St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Releasing{St.Guard{0}}, ld}, Au.Subscribers.update(sub2, St.State.subs(st)), [Ng.DlNas{a, sm, k, r, N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), d, Gm.Gmm.auth_request(U32.xor(n, 1), av))}, Ng.Release{a, sm, k, r, Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}], i))
    & ({N.Nas.Count.room(d) == False{} : Bool} -> Ng.Step.turns(st, Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), k, St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Releasing{St.Guard{0}}, ld}, Au.Subscribers.update(sub2, St.State.subs(st)), [Ng.Release{a, sm, k, r, Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}], i)))
  & ({Au.Subscribers.find(s, St.State.subs(st)) == None{} : Maybe<&2, Au.Subscriber>} -> Ng.Step.turns(st, Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), k, St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Releasing{St.Guard{0}}, ld}, St.State.subs(st), [Ng.Release{a, sm, k, r, Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}], i))
  & {N.Nas.Count.due(N.Count{o, q}) == Bool.not(U32.is_lt(o, 65535)) : Bool}
  & {N.Nas.Ctx.due(N.Ctx{keys, d, ul}) == Bool.or(N.Nas.Count.due(d), N.Nas.Count.due_ul(ul)) : Bool}
  & {N.Nas.Count.due_ul(Some{d}) == N.Nas.Count.due(d) : Bool}
  & {N.Nas.Count.due_ul(None{}) == False{} : Bool}
  & ({N.Nas.Count.room(d) == False{} : Bool} -> {Ng.Out.seal(N.Ctx{keys, d, ul}, prot, msg, m => Gm.Gmm.dl(key, u, m)) == (N.Ctx{keys, d, ul}, []) : Ng.Told()})
  & {Gm.Gmm.auth_request(x, w) == Mm.Mm.write(Mm.Mm{Mm.AuthenticationRequest{}, [I.FByte{x}, I.FLv{I.LenBody{2, [0, 0]}}], [I.Ie{33, I.Tv{16n}, 0, Au.Av.rand(w)}, I.Ie{32, I.Tlv{}, 16, Au.Av.autn(w)}]}) : B.Bytes()}

# TS 33.501 §6.9.4, §6.7.2: the renewal's challenge answered with the RES* its
# vector expects, under the context in force, takes keys from the new K_AMF
# (km) into use under the algorithms in force, unless either is in force
# already (Nas.Keys.apart, compared as AES-128 takes them): the UE's own row
# changes in place and nothing else (Ng.Step.turns), holding, under a guard at
# no retry, the new keys at downlink COUNT 1 with no uplink COUNT, the context
# that verified the answer retired, nothing owed; the actions are the Security
# Mode Command sealed under the new keys at COUNT 0, integrity protected only,
# asking for neither the IMEISV nor RINMR (the UE is registered), and T3560. A
# key in force already, which would seal at COUNTs used under it, releases the
# UE instead. The kernel definitions named are pinned by their unfoldings.
law nas_sec.renewal_rekeys:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +nas: B.Bytes()
  for +uli: G.UserLocationInformation
  for +a: U32
  for +r: B.Bytes()
  for +sm: U32
  for +s: B.Digits()
  for +tm: Maybe<&2, U32>
  for +rg: B.Bytes()
  for +n: U32
  for +ld: B.Bytes()
  for +nh: St.Nh
  for +prot: N.Nas.Protection
  for +plain: B.Bytes()
  for +count: N.Nas.Count
  for +keys: N.Nas.Keys
  for +d: N.Nas.Count
  for +ul: Maybe<&2, N.Nas.Count>
  for +fields: List<&2, I.Field>
  for +opts: List<&2, I.Ie>
  for +g: St.Guard
  for +cin: N.Nas.Ctx
  for +av: Au.Av
  for +rs: Bool
  for +cf: St.Cfg
  for +res: B.Bytes()
  for +ki: B.Bytes()
  for +ke: B.Bytes()
  for +ea: N.Nas.Ea
  for +ia: N.Nas.Ia
  for +kx: U32
  for +km: B.Bytes()
  for +i: U32
  for +y: U32
  for +z: U32
  for +caps: B.Bytes()
  for +ki2: B.Bytes()
  for +ke2: B.Bytes()
  for +ea2: N.Nas.Ea
  for +ia2: N.Nas.Ia
  for +kx2: U32
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, uli}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  for +eo: {Gm.Gmm.owner(st, assoc, k, ran) == Some{St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Renewing{g, cin, nh, St.Challenge{av, rs}}, ld}} : Maybe<&2, St.Ue>}
  for +eu: {N.Nas.unprotect(cin, nas) == Done{N.Unprotected{prot, plain, count, N.Ctx{N.Keys{ki, ke, ea, ia, kx}, d, ul}}} : Result<&2, &2, B.Err, N.Nas.Unprotected>}
  for +em: {Mm.Mm.read(plain) == Done{Mm.Mm{Mm.AuthenticationResponse{}, fields, opts}} : Result<&2, &2, B.Err, Mm.Mm>}
  for +er: {I.Opts.find(I.Iei.authentication_response_parameter(), opts) == Some{res} : Maybe<&2, B.Bytes()>}
  for +eok: {Au.Ausf.verify(av, res) == True{} : Bool}
  for +ecf: {St.State.config(st) == Some{cf} : Maybe<&2, St.Cfg>}
  for +ekm: {Au.Ausf.k_amf(av, Au.Ausf.snn(St.Cfg.plmn(cf)), s) == km : B.Bytes()}
  ({N.Nas.Keys.apart(N.Keys{ki, ke, ea, ia, kx}, N.Keys{K.kdf.k_nas_int(km, N.Nas.Ia.id(ia)), K.kdf.k_nas_enc(km, N.Nas.Ea.id(ea)), ea, ia, 1}) == True{} : Bool} -> Ng.Step.turns(st, Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), k, St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Renewing{St.Guard{0}, N.Ctx{N.Keys{K.kdf.k_nas_int(km, N.Nas.Ia.id(ia)), K.kdf.k_nas_enc(km, N.Nas.Ea.id(ea)), ea, ia, 1}, N.Nas.Count.next(N.Nas.Count.zero()), None{}}, nh, St.Rekey{N.Ctx{N.Keys{ki, ke, ea, ia, kx}, d, ul}, []}}, Gm.Gmm.security_mode_command(Gm.Gmm.alg(ea, ia), n, Ng.Ue.caps_of(Mm.Mm.read(rg)), [])}, St.State.subs(st), [Ng.DlNas{a, sm, k, r, N.Nas.seal(N.Keys{K.kdf.k_nas_int(km, N.Nas.Ia.id(ia)), K.kdf.k_nas_enc(km, N.Nas.Ea.id(ea)), ea, ia, 1}, N.IntegrityNew{}, N.Nas.downlink(), N.Nas.Count.zero(), Gm.Gmm.security_mode_command(Gm.Gmm.alg(ea, ia), n, Ng.Ue.caps_of(Mm.Mm.read(rg)), []))}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}], i))
  & ({N.Nas.Keys.apart(N.Keys{ki, ke, ea, ia, kx}, N.Keys{K.kdf.k_nas_int(km, N.Nas.Ia.id(ia)), K.kdf.k_nas_enc(km, N.Nas.Ea.id(ea)), ea, ia, 1}) == False{} : Bool} -> Ng.Step.turns(st, Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), k, St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Releasing{St.Guard{0}}, ld}, St.State.subs(st), [Ng.Release{a, sm, k, r, Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}], i))
  & {Gm.Gmm.security_mode_command(y, z, caps, []) == Mm.Mm.write(Mm.Mm{Mm.SecurityModeCommand{}, [I.FByte{y}, I.FByte{z}, I.FLv{I.LenBody{U32.from_nat(List.length(&2, U32, caps)), caps}}], []}) : B.Bytes()}
  & {Gm.Gmm.alg(ea, ia) == U32.or(U32.shln(N.Nas.Ea.id(ea), 4n), N.Nas.Ia.id(ia)) : U32}
  & {N.Nas.Keys.apart(N.Keys{ki, ke, ea, ia, kx}, N.Keys{ki2, ke2, ea2, ia2, kx2}) == Bool.not(Bool.or(B.bytes_eq(A.Aes.to_bytes(A.Aes.block_of(ki)), A.Aes.to_bytes(A.Aes.block_of(ki2))), B.bytes_eq(A.Aes.to_bytes(A.Aes.block_of(ke)), A.Aes.to_bytes(A.Aes.block_of(ke2))))) : Bool}

# TS 33.501 §6.7.2: the AMF ciphers downlink under the new keys only once
# Security Mode Complete verifies under them, and until then nothing goes to
# the UE: a session's release owed meanwhile waits in the phase
# (smf.establish.failure_releases). Security Mode Complete under the new
# context registers the UE again under the context that verified it, the
# retired one dropped, T3560 stopped, and sends the releases owed to the
# UE's gNB, each sealed in turn under that context; where they leave it no
# room, the UE is released (Ho.Ho.back, pinned by
# smf.handover.release_obligation's unfoldings).
law nas_sec.renewal_completes:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +nas: B.Bytes()
  for +uli: G.UserLocationInformation
  for +a: U32
  for +r: B.Bytes()
  for +sm: U32
  for +s: B.Digits()
  for +tm: Maybe<&2, U32>
  for +rg: B.Bytes()
  for +n: U32
  for +ld: B.Bytes()
  for +nh: St.Nh
  for +prot: N.Nas.Protection
  for +plain: B.Bytes()
  for +count: N.Nas.Count
  for +keys: N.Nas.Keys
  for +d: N.Nas.Count
  for +ul: Maybe<&2, N.Nas.Count>
  for +fields: List<&2, I.Field>
  for +opts: List<&2, I.Ie>
  for +g: St.Guard
  for +cn: N.Nas.Ctx
  for +old: N.Nas.Ctx
  for +owed: List<&2, U32>
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, uli}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  for +eo: {Gm.Gmm.owner(st, assoc, k, ran) == Some{St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Renewing{g, cn, nh, St.Rekey{old, owed}}, ld}} : Maybe<&2, St.Ue>}
  for +eu: {N.Nas.unprotect(cn, nas) == Done{N.Unprotected{prot, plain, count, N.Ctx{keys, d, ul}}} : Result<&2, &2, B.Err, N.Nas.Unprotected>}
  for +em: {Mm.Mm.read(plain) == Done{Mm.Mm{Mm.SecurityModeComplete{}, fields, opts}} : Result<&2, &2, B.Err, Mm.Mm>}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == Ng.Step.of(st, Ho.Ho.back(True{}, k, St.Ue{a, r, sm, Some{s}, tm, rg, n, St.Renewing{g, cn, nh, St.Rekey{old, owed}}, ld}, N.Ctx{keys, d, ul}, nh, owed, None{}, [], [Ng.Note{F.Info{}, "5GMM: NAS keys renewed"}])) : Ng.Step()}

# TS 24.501 §4.4.3.1, TS 33.501 §6.4.3: a 5G NAS security context keeps one
# downlink NAS COUNT, which the AMF increases by one after each new or
# retransmitted security protected message, so no two downlink messages under
# the same keys share a COUNT. NEA1, NEA2 and NEA3 draw the keystream from the
# keys and the COUNT: two messages under one COUNT give away the XOR of their
# plaintexts, and the UE drops the second as a replay. Over any step, the
# security protected NAS messages the actions carry to the UE keyed k (in DL
# NAS Transport, Initial Context Setup, PDU Session Resource Setup or Release)
# are each sealed under the COUNT after the one before (Ng.Fresh.run). Where
# k's phase held a NAS context before the step (St.Phase.nas, in force or kept
# through an N2 handover), they go under its keys, the first at its downlink
# COUNT, and a context k holds after has those very keys; only where k held
# none do they start at 0, under a context taken into use by Security Mode (TS
# 24.501 §5.4.2). The one exception is a renewal's (Ng.Fresh.renews, TS 33.501
# §6.9.4): before a COUNT runs out, Security Mode takes new keys into use while
# the context held before, with none retired beside it, stays, untouched, as
# the retired one k holds after (St.Ue.retired); neither the new integrity key
# nor the new cipher key is the one it held (Nas.Keys.apart), and the new keys'
# COUNT starts at 0 with no uplink COUNT yet, so no COUNT is used twice under
# any of them. If k holds a context after the step, its downlink COUNT is the
# one after the last of them: unchanged when there is none, so the next step
# starts where this one ends, and no COUNT is used twice under k's keys. If it
# holds none, they are still sealed in turn from where k's context left off,
# under its keys; where k held none either, under one context's keys from 0,
# which no context keeps. That last case rests on no two NAS contexts sharing
# keys, since 5G-AKA derives each context's keys from a fresh RAND, an
# advancing SQN and the SUPI; no law states it, as it cannot be stated without
# an assumption about entropy. It holds where no two contexts are stored under
# the same AMF UE NGAP ID (amf.indexes.unique).
law nas_sec.downlink_fresh:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  Ng.Fresh.Law(St.Ue.nas(Tb.Table.get(St.Ue, k, St.State.ues(st))), St.Ue.retired(Tb.Table.get(St.Ue, k, St.State.ues(st))), St.Ue.nas(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))), St.Ue.retired(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))), Ng.Acts.nas(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))))

# TS 24.501 §4.4.4.1: once a UE holds a NAS security context, every NAS message
# to it is security protected: a step sends no plain one to a key whose
# context held one before it (St.Phase.nas, in force, kept through an N2
# handover or a renewal's). What the protected ones are sealed under is
# nas_sec.downlink_fresh. Keys name one row each (amf.indexes.unique).
law nas_sec.downlink_protected:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +ec: {Tb.Table.present(N.Nas.Ctx, St.Ue.nas(Tb.Table.get(St.Ue, k, St.State.ues(st)))) == True{} : Bool}
  {Ng.Acts.plain(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == False{} : Bool}

# TS 24.501 §5.4.2.4-5: while a renewal's Security Mode is pending, with the
# context it retires kept beside the new one, the UE takes no NAS message under
# the new context but the Security Mode Command that brings it, and none under
# the old one any more. So the last message a context in that state was sent is
# that command, every step keeps it so, and a step that leaves one already
# there leaves it the same (Ng.Fresh.same_command). All a step leaving it there
# sends its key is that command, integrity protected and not ciphered
# (Ng.Fresh.agains), and no plain NAS message; its releases wait in the phase
# (smf.releases.kept). Keys name one row each (amf.indexes.unique).
law nas_sec.renewal_quiet:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +ec: {Ng.Fresh.commanded(Tb.Table.get(St.Ue, k, St.State.ues(st))) == True{} : Bool}
  {Ng.Fresh.commanded(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool}
  & {Ng.Fresh.command_only(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))), Ng.Acts.nas(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}
  & {Ng.Fresh.same_command(Tb.Table.get(St.Ue, k, St.State.ues(st)), Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool}
  & ({Tb.Table.present(N.Nas.Ctx, St.Ue.retired(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))))) == True{} : Bool} -> {Ng.Acts.plain(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == False{} : Bool})

# A context whose downlink COUNT has no room seals nothing more, so the UE is
# released by the step that leaves it so; where that step came from another
# association (Handover Notify, Handover Failure), the UE stays registered with
# its guard running (Ho.Ho.settle), which nothing stops (nas_sec.spent_guarded),
# and is released when the guard fires, which is all that step does
# (Ng.Step.turns). A registered UE whose context has room waits for nothing: its
# key's guard firing does nothing.
law nas_sec.spent_released:
  for +st: St.State
  for +entropy: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +side: Maybe<&2, St.Side>
  for +i: U32
  for +eg: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{u} : Maybe<&2, St.Ue>}
  for +eph: {St.Ue.phase(u) == St.Registered{ctx, nh, side} : St.Phase}
  ({N.Nas.Count.room(N.Nas.Ctx.dl(ctx)) == False{} : Bool} -> Ng.Step.turns(st, Ke.Kernel.step(st, F.TimerFired{k}, entropy), k, St.Ue.with_phase(u, St.Releasing{St.Guard{0}}), St.State.subs(st), [Ng.Release{St.Ue.assoc(u), St.Ue.stream(u), k, St.Ue.ran_id(u), Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}], i))
  & ({N.Nas.Count.room(N.Nas.Ctx.dl(ctx)) == True{} : Bool} -> {Ke.Kernel.step(st, F.TimerFired{k}, entropy) == (st, []) : Ng.Step()})

# No step stops the guard of a registered UE whose NAS context has no room left
# (St.Phase.spent): without it nothing releases the UE (nas_sec.spent_released).
# Keys name one row each (amf.indexes.unique), and no session holds the key of a
# context (state.ids.free).
law nas_sec.spent_guarded:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +es: {Tb.Table.get(St.Session, k, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>}
  for +ew: {St.Ue.spent(Tb.Table.get(St.Ue, k, St.State.ues(st))) == True{} : Bool}
  {Ng.Acts.stops(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == False{} : Bool}

# And a step that leaves a UE registered with no room left, where its context had
# some or the UE was not registered, leaves the UE's guard running, for 6 s: so in
# every state a step reaches, such a UE is released, whichever way it came to be
# so (nas_sec.spent_released).
law nas_sec.spent_started:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +es: {Tb.Table.get(St.Session, k, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>}
  for +ew: {St.Ue.spent(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool}
  {Bool.or(St.Ue.spent(Tb.Table.get(St.Ue, k, St.State.ues(st))), Ng.Acts.runs(k, 6000, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# NAS 5GMM codec (ticket 10)
# --------------------------

law nas.mm.roundtrip:
  for +m: Mm.Mm
  for +v: {Mm.Mm.valid(m) == True{} : Bool}
  {Mm.Mm.read(Mm.Mm.write(m)) == Done{m} : Result<&2, &2, B.Err, Mm.Mm>}

law nas.mm.decode_valid:
  for +bs: B.Bytes()
  for +m: Mm.Mm
  for +e: {Mm.Mm.read(bs) == Done{m} : Result<&2, &2, B.Err, Mm.Mm>}
  {Mm.Mm.valid(m) == True{} : Bool}

# The bytes a decoded message came from are exactly its encoding.
law nas.mm.suffix:
  for +bs: B.Bytes()
  for +m: Mm.Mm
  for +e: {Mm.Mm.read(bs) == Done{m} : Result<&2, &2, B.Err, Mm.Mm>}
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Mm.Mm.write(m) == bs : B.Bytes()}

# GHSA-f4mx-3x6p-cfwp: a 5GS mobile identity is read only inside its content,
# a decoded identity is exactly the content's encoding, and it has the digits,
# PLMN and field widths its type requires.
law nas.mobile_identity.suffix:
  for +bs: B.Bytes()
  for +id: Mi.MobileId
  for +e: {Mi.MobileId.read(bs) == Done{id} : Result<&2, &2, B.Err, Mi.MobileId>}
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Mi.MobileId.write(id) == bs : B.Bytes()}

law nas.mobile_identity.decode_valid:
  for +bs: B.Bytes()
  for +id: Mi.MobileId
  for +e: {Mi.MobileId.read(bs) == Done{id} : Result<&2, &2, B.Err, Mi.MobileId>}
  {Mi.MobileId.valid(id) == True{} : Bool}

# A 5G-GUTI is eleven bytes of content.
law nas.mobile_identity.guti_length:
  for +bs: B.Bytes()
  for +plmn: P.Plmn
  for +region: U32
  for +amf: U32
  for +tmsi: U32
  for +e: {Mi.MobileId.read(bs) == Done{Mi.Guti{plmn, region, amf, tmsi}} : Result<&2, &2, B.Err, Mi.MobileId>}
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {List.length(&2, U32, bs) == 11n : Nat}

# GHSA-hcjf-j847-3gx8: an IMEISV has exactly sixteen decimal digits (the
# decoder ties the odd/even flag to the count, so the count is fixed).
law nas.imeisv.decode_valid:
  for +bs: B.Bytes()
  for +ds: B.Digits()
  for +e: {Mi.MobileId.read(bs) == Done{Mi.Imeisv{ds}} : Result<&2, &2, B.Err, Mi.MobileId>}
  {List.length(&2, U32, ds) == 16n : Nat} & {B.Tbcd.all_digits(ds) == True{} : Bool}

# GHSA-9643-6pmq-j7g2: the payload container is the LV-E field of the
# transport messages. Fewer bytes than its two-byte length declares is Short,
# and a decoded container is exactly the declared slice.
law nas.payload_container.short:
  for +b1: U32
  for +b0: U32
  for +tail: B.Bytes()
  for +e1: {U32.is_lt(b1, 256) == True{} : Bool}
  for +e0: {U32.is_lt(b0, 256) == True{} : Bool}
  for +short: {Nat.is_lt(List.length(&2, U32, tail), U32.to_nat(B.cat8(b0, b1))) == True{} : Bool}
  {I.lve(b1 <> b0 <> tail) == Fail{B.Short{}} : B.Read(I.LenBody)}

law nas.payload_container.suffix:
  for +bs: B.Bytes()
  for +len: U32
  for +body: B.Bytes()
  for +rest: B.Bytes()
  for +e: {I.lve(bs) == Done{(I.LenBody{len, body}, rest)} : B.Read(I.LenBody)}
  {List.length(&2, U32, body) == U32.to_nat(len) : Nat} & {List.drop(&2, U32, bs, 2n) == List.append(&2, U32, body, rest) : B.Bytes()}

law nas.sm.roundtrip:
  for +m: Sm.Sm
  for +v: {Sm.Sm.valid(m) == True{} : Bool}
  {Sm.Sm.read(Sm.Sm.write(m)) == Done{m} : Result<&2, &2, B.Err, Sm.Sm>}

law nas.sm.decode_valid:
  for +bs: B.Bytes()
  for +m: Sm.Sm
  for +e: {Sm.Sm.read(bs) == Done{m} : Result<&2, &2, B.Err, Sm.Sm>}
  {Sm.Sm.valid(m) == True{} : Bool}

law nas.sm.suffix:
  for +bs: B.Bytes()
  for +m: Sm.Sm
  for +e: {Sm.Sm.read(bs) == Done{m} : Result<&2, &2, B.Err, Sm.Sm>}
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Sm.Sm.write(m) == bs : B.Bytes()}

# GHSA-6w6j-vjx3-pwqr: QoS rules and their packet filters are read only inside
# their declared lengths, which their contents must fill exactly; the bytes a
# decoded list came from are its encoding.
law nas.qos_rules.suffix:
  for +bs: B.Bytes()
  for +rs: List<&2, Q.Rule>
  for +e: {Q.Rules.read(bs) == Done{rs} : Result<&2, &2, B.Err, List<&2, Q.Rule>>}
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Q.Rules.write(rs) == bs : B.Bytes()}

# GHSA-g4xp-3ccr-264w: an IPv4 address component decodes only with a mask
# that is a contiguous run of ones from the top bit.
law nas.packet_filter.mask_contiguous:
  for +bs: B.Bytes()
  for +kind: U32
  for +addr: U32
  for +mask: U32
  for +rest: B.Bytes()
  for +e: {Q.Comp.read(bs) == Done{(Q.Comp{kind, Q.PIpv4{addr, mask}}, rest)} : B.Read(Q.Comp)}
  {Q.Mask.contiguous(mask) == True{} : Bool}

# GHSA-m795-gjf7-c8ch: Session-AMBR content is exactly six bytes and both
# units are defined values.
law nas.session_ambr.decode_valid:
  for +bs: B.Bytes()
  for +a: Q.Ambr
  for +e: {Q.Ambr.read(bs) == Done{a} : Result<&2, &2, B.Err, Q.Ambr>}
  {List.length(&2, U32, bs) == 6n : Nat} & {Q.Ambr.valid(a) == True{} : Bool}

# GHSA-fvg8-6r68-v3x7: a decoded ePCO holds at most 255 containers, each with
# the length its byte declares, and its size is what the bytes held.
law nas.epco.decode_bounded:
  for +bs: B.Bytes()
  for +e: Q.Epco
  for +d: {Q.Epco.read(bs) == Done{e} : Result<&2, &2, B.Err, Q.Epco>}
  {Nat.is_le(List.length(&2, Q.Container, Q.Epco.containers(e)), 255n) == True{} : Bool} & ({Q.Epco.valid(e) == True{} : Bool} & {Q.Epco.size(e) == List.length(&2, U32, bs) : Nat})

# GHSA-796x-8w26-2xfp: a valid ePCO encodes to at most 65535 bytes and reads
# back as itself, so no container is ever cut.
law nas.epco.encode_bounded:
  for +e: Q.Epco
  for +v: {Q.Epco.valid(e) == True{} : Bool}
  {Nat.is_le(List.length(&2, U32, Q.Epco.write(e)), 65535n) == True{} : Bool} & {Q.Epco.read(Q.Epco.write(e)) == Done{e} : Result<&2, &2, B.Err, Q.Epco>}

# aper (ticket 12)
# ----------------
# A value written at `rem` reads back with the `rem` its `after` gives, and
# what a reader accepts satisfies the value's validity predicate.

law aper.bit.roundtrip:
  for b: Bool
  for +rem: Nat
  for +rest: Ap.Bits()
  {Ap.Bit.read(Ap.Cur{rem, Ap.Bit.write(b, rem, rest)}) == Done{(b, Ap.Cur{Ap.Bit.after(rem), rest})} : Ap.Rd(Bool)}

law aper.bits.roundtrip:
  for +bs: Ap.Bits()
  for +rem: Nat
  for +rest: Ap.Bits()
  {Ap.Bits.read(List.length(&2, Bool, bs), Ap.Cur{rem, Ap.Bits.write(bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.Bits.after(List.length(&2, Bool, bs), rem), rest})} : Ap.Rd(Ap.Bits())}

law aper.align.roundtrip:
  for +rem: Nat
  for +rest: Ap.Bits()
  {Ap.Align.read(Ap.Cur{rem, Ap.Align.write(rem, rest)}) == Done{(Unit{}, Ap.Cur{0n, rest})} : Ap.Rd(Unit)}

# §11.1.4: alignment accepts nothing but the zero padding the writer makes.
law aper.padding_zero:
  for +rem: Nat
  for +bits: Ap.Bits()
  for +r2: Nat
  for +rest: Ap.Bits()
  for +e: {Ap.Align.read(Ap.Cur{rem, bits}) == Done{(Unit{}, Ap.Cur{r2, rest})} : Ap.Rd(Unit)}
  {bits == Ap.Align.write(rem, rest) : Ap.Bits()}

law aper.int.roundtrip:
  for +n: Nat
  for +diff: U32
  for +x: U32
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Int.valid(n, diff, x) == True{} : Bool}
  {Ap.Int.read(n, diff, Ap.Cur{rem, Ap.Int.write(n, x, rem, rest)}) == Done{(x, Ap.Cur{Ap.Int.after(n, rem), rest})} : Ap.Rd(U32)}

law aper.int.decode_valid:
  for +n: Nat
  for +diff: U32
  for +c: Ap.Cur
  for +x: U32
  for +c2: Ap.Cur
  for +e: {Ap.Int.read(n, diff, c) == Done{(x, c2)} : Ap.Rd(U32)}
  {Ap.Int.valid(n, diff, x) == True{} : Bool}

law aper.aint.roundtrip:
  for +n: Nat
  for +diff: U32
  for +x: U32
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Int.valid(n, diff, x) == True{} : Bool}
  {Ap.AInt.read(n, diff, Ap.Cur{rem, Ap.AInt.write(n, x, rem, rest)}) == Done{(x, Ap.Cur{Ap.AInt.after(n, rem), rest})} : Ap.Rd(U32)}

law aper.aint.decode_valid:
  for +n: Nat
  for +diff: U32
  for +c: Ap.Cur
  for +x: U32
  for +c2: Ap.Cur
  for +e: {Ap.AInt.read(n, diff, c) == Done{(x, c2)} : Ap.Rd(U32)}
  {Ap.Int.valid(n, diff, x) == True{} : Bool}

# The octet count is an n-bit constrained length whose range (diff) fits n bits.
law aper.big.roundtrip:
  for +n: Nat
  for +diff: Nat
  for +bs: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Big.valid(diff, bs) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.Big.read(n, diff, Ap.Cur{rem, Ap.Big.write(n, bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.Big.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.big.decode_valid:
  for +n: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +bs: B.Bytes()
  for +c2: Ap.Cur
  for +e: {Ap.Big.read(n, diff, c) == Done{(bs, c2)} : Ap.Rd(B.Bytes())}
  {Ap.Big.valid(diff, bs) == True{} : Bool}

law aper.small.roundtrip:
  for +v: U32
  for +rem: Nat
  for +rest: Ap.Bits()
  for +ok: {Ap.Small.valid(v) == True{} : Bool}
  {Ap.Small.read(Ap.Cur{rem, Ap.Small.write(v, rem, rest)}) == Done{(v, Ap.Cur{Ap.Small.after(rem), rest})} : Ap.Rd(U32)}

law aper.small.decode_valid:
  for +c: Ap.Cur
  for +v: U32
  for +c2: Ap.Cur
  for +e: {Ap.Small.read(c) == Done{(v, c2)} : Ap.Rd(U32)}
  {Ap.Small.valid(v) == True{} : Bool}

law aper.len.roundtrip:
  for +n: Nat
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Len.valid(n) == True{} : Bool}
  {Ap.Len.read(Ap.Cur{rem, Ap.Len.write(n, rem, rest)}) == Done{(n, Ap.Cur{Ap.Len.after(rem), rest})} : Ap.Rd(Nat)}

# No decoder builds a large Nat: the length determinant, the one count whose
# bound is not a parameter, stays below 16384, the items of a fragment go 16384
# at a time (aper.fragments.sent), and every constrained count stays within its
# bound (aper.size.decode_valid).
law aper.no_big_nat:
  for +c: Ap.Cur
  for +n: Nat
  for +c2: Ap.Cur
  for +e: {Ap.Len.read(c) == Done{(n, c2)} : Ap.Rd(Nat)}
  {Nat.is_lt(n, 16384n) == True{} : Bool}

law aper.size.roundtrip:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +k: Nat
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Size.valid(lo, diff, k) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.Size.read(al, n, lo, diff, Ap.Cur{rem, Ap.Size.write(al, n, lo, k, rem, rest)}) == Done{(k, Ap.Cur{Ap.Size.after(al, n, rem), rest})} : Ap.Rd(Nat)}

law aper.size.decode_valid:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +k: Nat
  for +c2: Ap.Cur
  for +e: {Ap.Size.read(al, n, lo, diff, c) == Done{(k, c2)} : Ap.Rd(Nat)}
  {Ap.Size.valid(lo, diff, k) == True{} : Bool}

law aper.octets.roundtrip:
  for +bs: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Ap.Octets.read(List.length(&2, U32, bs), Ap.Cur{rem, Ap.Octets.write(bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.Octets.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.octets.decode_valid:
  for +n: Nat
  for +c: Ap.Cur
  for +bs: B.Bytes()
  for +c2: Ap.Cur
  for +e: {Ap.Octets.read(n, c) == Done{(bs, c2)} : Ap.Rd(B.Bytes())}
  {B.all_bytes(bs) == True{} : Bool}

law aper.pack.roundtrip:
  for +bs: B.Bytes()
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Ap.pack(Ap.unpack(bs)) == bs : B.Bytes()}

law aper.aoctets.roundtrip:
  for +bs: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Ap.AOctets.read(List.length(&2, U32, bs), Ap.Cur{rem, Ap.AOctets.write(bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.AOctets.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.abits.roundtrip:
  for +bs: Ap.Bits()
  for +rem: Nat
  for +rest: Ap.Bits()
  {Ap.ABits.read(List.length(&2, Bool, bs), Ap.Cur{rem, Ap.ABits.write(bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.ABits.after(List.length(&2, Bool, bs), rem), rest})} : Ap.Rd(Ap.Bits())}

law aper.octstr.roundtrip:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +bs: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.OctStr.valid(lo, diff, bs) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.OctStr.read(al, n, lo, diff, Ap.Cur{rem, Ap.OctStr.write(al, n, lo, bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.OctStr.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.octstr.decode_valid:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +bs: B.Bytes()
  for +c2: Ap.Cur
  for +e: {Ap.OctStr.read(al, n, lo, diff, c) == Done{(bs, c2)} : Ap.Rd(B.Bytes())}
  {Ap.OctStr.valid(lo, diff, bs) == True{} : Bool}

law aper.bitstr.roundtrip:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +bs: Ap.Bits()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.BitStr.valid(lo, diff, bs) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.BitStr.read(al, n, lo, diff, Ap.Cur{rem, Ap.BitStr.write(al, n, lo, bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.BitStr.after(bs, rem), rest})} : Ap.Rd(Ap.Bits())}

law aper.bitstr.decode_valid:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +bs: Ap.Bits()
  for +c2: Ap.Cur
  for +e: {Ap.BitStr.read(al, n, lo, diff, c) == Done{(bs, c2)} : Ap.Rd(Ap.Bits())}
  {Ap.BitStr.valid(lo, diff, bs) == True{} : Bool}

law aper.ubitstr.roundtrip:
  for +bs: Ap.Bits()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.UBitStr.valid(bs) == True{} : Bool}
  {Ap.UBitStr.read(Ap.Cur{rem, Ap.UBitStr.write(bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.UBitStr.after(bs, rem), rest})} : Ap.Rd(Ap.Bits())}

law aper.ubitstr.decode_valid:
  for +c: Ap.Cur
  for +bs: Ap.Bits()
  for +c2: Ap.Cur
  for +e: {Ap.UBitStr.read(c) == Done{(bs, c2)} : Ap.Rd(Ap.Bits())}
  {Ap.UBitStr.valid(bs) == True{} : Bool}

law aper.wbitstr.roundtrip:
  for +lo: Nat
  for +diff: Nat
  for +bs: Ap.Bits()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.WBitStr.valid(lo, diff, bs) == True{} : Bool}
  {Ap.WBitStr.read(lo, diff, Ap.Cur{rem, Ap.UBitStr.write(bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.UBitStr.after(bs, rem), rest})} : Ap.Rd(Ap.Bits())}

law aper.wbitstr.decode_valid:
  for +lo: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +bs: Ap.Bits()
  for +c2: Ap.Cur
  for +e: {Ap.WBitStr.read(lo, diff, c) == Done{(bs, c2)} : Ap.Rd(Ap.Bits())}
  {Ap.WBitStr.valid(lo, diff, bs) == True{} : Bool}

law aper.open.roundtrip:
  for +bs: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Open.valid(bs) == True{} : Bool}
  {Ap.Open.read(Ap.Cur{rem, Ap.Open.write(bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.Open.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.open.decode_valid:
  for +c: Ap.Cur
  for +bs: B.Bytes()
  for +c2: Ap.Cur
  for +e: {Ap.Open.read(c) == Done{(bs, c2)} : Ap.Rd(B.Bytes())}
  {Ap.Open.valid(bs) == True{} : Bool}

# §11.2: the octets an open type yields are exactly the ones its length
# determinants declare, and the stream continues right after them: the stream
# is what writes those octets, then the rest, so below 16K one length and then
# the octets.
law aper.open_type.exact:
  for +rem: Nat
  for +bits: Ap.Bits()
  for +body: B.Bytes()
  for +r2: Nat
  for +rest: Ap.Bits()
  for +e: {Ap.Open.read(Ap.Cur{rem, bits}) == Done{(body, Ap.Cur{r2, rest})} : Ap.Rd(B.Bytes())}
  {bits == Ap.Open.write(body, rem, rest) : Ap.Bits()}
  & {r2 == 0n : Nat}
  & ({Nat.is_lt(List.length(&2, U32, body), 16384n) == True{} : Bool} -> {Ap.Len.read(Ap.Cur{rem, bits}) == Done{(List.length(&2, U32, body), Ap.Cur{0n, Ap.Octets.write(body, 0n, rest)})} : Ap.Rd(Nat)})

# §11.9.3.8: how a value whose length is not bounded below 64K goes, xs being
# its bits or its octets and Ap.Frag.after what it has past the first 16K of
# them. Below 16K items, its length and the items. From 16K on, octet-aligned,
# 11 and six bits with m, the largest of 1 to 4 for which m x 16K items are left,
# those items, and the rest the same way: after fewer than 64K, its length and
# items, a length of 0 when there are none.
law aper.fragments.sent:
  for +e: Ap.Elem
  for +xs: Ap.Elem.list(e)
  for +bits: Ap.Bits()
  for +body: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +p: Nat
  {Ap.UBitStr.write(bits, rem, rest) == Ap.Align.write(rem, Ap.Frag.all(Ap.EBit{}, 16n, bits, rest)) : Ap.Bits()}
  & {Ap.Open.write(body, rem, rest) == Ap.Align.write(rem, Ap.Frag.all(Ap.EOct{}, 16n, body, rest)) : Ap.Bits()}
  & {Ap.Elem.write(Ap.EBit{}, bits, rest) == List.append(&2, Bool, bits, rest) : Ap.Bits()}
  & {Ap.Elem.write(Ap.EOct{}, body, rest) == Ap.Octets.write(body, 0n, rest) : Ap.Bits()}
  & {Ap.Frag.after(e, xs) == List.drop(&2, Ap.Elem.of(e), xs, 16384n) : Ap.Elem.list(e)}
  & ({Nat.is_lt(List.length(&2, Ap.Elem.of(e), xs), 16384n) == True{} : Bool} -> {Ap.Frag.all(e, 4n+p, xs, rest) == Ap.Len.write(List.length(&2, Ap.Elem.of(e), xs), 0n, Ap.Elem.write(e, xs, rest)) : Ap.Bits()})
  & ({Nat.is_lt(List.length(&2, Ap.Elem.of(e), xs), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs)), 16384n) == True{} : Bool} -> {Ap.Frag.all(e, 4n+p, xs, rest) == True{} <> True{} <> False{} <> False{} <> False{} <> False{} <> False{} <> True{} <> Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), xs, 16384n), Ap.Len.write(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs)), 0n, Ap.Elem.write(e, Ap.Frag.after(e, xs), rest))) : Ap.Bits()})
  & ({Nat.is_lt(List.length(&2, Ap.Elem.of(e), xs), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs)), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, xs))), 16384n) == True{} : Bool} -> {Ap.Frag.all(e, 4n+p, xs, rest) == True{} <> True{} <> False{} <> False{} <> False{} <> False{} <> True{} <> False{} <> Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), xs, 16384n), Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs), 16384n), Ap.Len.write(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, xs))), 0n, Ap.Elem.write(e, Ap.Frag.after(e, Ap.Frag.after(e, xs)), rest)))) : Ap.Bits()})
  & ({Nat.is_lt(List.length(&2, Ap.Elem.of(e), xs), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs)), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, xs))), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, Ap.Frag.after(e, xs)))), 16384n) == True{} : Bool} -> {Ap.Frag.all(e, 4n+p, xs, rest) == True{} <> True{} <> False{} <> False{} <> False{} <> False{} <> True{} <> True{} <> Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), xs, 16384n), Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs), 16384n), Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, xs)), 16384n), Ap.Len.write(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, Ap.Frag.after(e, xs)))), 0n, Ap.Elem.write(e, Ap.Frag.after(e, Ap.Frag.after(e, Ap.Frag.after(e, xs))), rest))))) : Ap.Bits()})
  & ({Nat.is_lt(List.length(&2, Ap.Elem.of(e), xs), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs)), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, xs))), 16384n) == False{} : Bool} -> {Nat.is_lt(List.length(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, Ap.Frag.after(e, xs)))), 16384n) == False{} : Bool} -> {Ap.Frag.all(e, 4n+p, xs, rest) == True{} <> True{} <> False{} <> False{} <> False{} <> True{} <> False{} <> False{} <> Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), xs, 16384n), Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), Ap.Frag.after(e, xs), 16384n), Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, xs)), 16384n), Ap.Elem.write(e, List.take(&2, Ap.Elem.of(e), Ap.Frag.after(e, Ap.Frag.after(e, Ap.Frag.after(e, xs))), 16384n), Ap.Frag.all(e, p, Ap.Frag.after(e, Ap.Frag.after(e, Ap.Frag.after(e, Ap.Frag.after(e, xs)))), rest))))) : Ap.Bits()})

law aper.str.roundtrip:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +s: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Str.valid(lo, diff, s) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.Str.read(al, n, lo, diff, Ap.Cur{rem, Ap.Str.write(al, n, lo, s, rem, rest)}) == Done{(s, Ap.Cur{Ap.Str.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.str.decode_valid:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +s: B.Bytes()
  for +c2: Ap.Cur
  for +e: {Ap.Str.read(al, n, lo, diff, c) == Done{(s, c2)} : Ap.Rd(B.Bytes())}
  {Ap.Str.valid(lo, diff, s) == True{} : Bool}

law aper.ustr.roundtrip:
  for +s: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.UStr.valid(s) == True{} : Bool}
  {Ap.UStr.read(Ap.Cur{rem, Ap.UStr.write(s, rem, rest)}) == Done{(s, Ap.Cur{Ap.UStr.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.ustr.decode_valid:
  for +c: Ap.Cur
  for +s: B.Bytes()
  for +c2: Ap.Cur
  for +e: {Ap.UStr.read(c) == Done{(s, c2)} : Ap.Rd(B.Bytes())}
  {Ap.UStr.valid(s) == True{} : Bool}

law aper.enum.roundtrip:
  for +n: Nat
  for +diff: U32
  for +ext: Bool
  for +e: Ap.Enum
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.Enum.valid(n, diff, ext, e) == True{} : Bool}
  {Ap.Enum.read(n, diff, ext, Ap.Cur{rem, Ap.Enum.write(n, ext, e, rem, rest)}) == Done{(e, Ap.Cur{Ap.Enum.after(n, ext, e, rem), rest})} : Ap.Rd(Ap.Enum)}

law aper.enum.decode_valid:
  for +n: Nat
  for +diff: U32
  for +ext: Bool
  for +c: Ap.Cur
  for +e: Ap.Enum
  for +c2: Ap.Cur
  for +d: {Ap.Enum.read(n, diff, ext, c) == Done{(e, c2)} : Ap.Rd(Ap.Enum)}
  {Ap.Enum.valid(n, diff, ext, e) == True{} : Bool}

# Extensible values: the extension bit picks the root or the unconstrained
# form, and a value that fits the root is only accepted in the root form.

law aper.xint.roundtrip:
  for +al: Bool
  for +n: Nat
  for +diff: U32
  for +x: Ap.XInt
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.XInt.valid(n, diff, x) == True{} : Bool}
  {Ap.XInt.read(al, n, diff, Ap.Cur{rem, Ap.XInt.write(al, n, x, rem, rest)}) == Done{(x, Ap.Cur{Ap.XInt.after(al, n, x, rem), rest})} : Ap.Rd(Ap.XInt)}

law aper.xint.decode_valid:
  for +al: Bool
  for +n: Nat
  for +diff: U32
  for +c: Ap.Cur
  for +x: Ap.XInt
  for +c2: Ap.Cur
  for +e: {Ap.XInt.read(al, n, diff, c) == Done{(x, c2)} : Ap.Rd(Ap.XInt)}
  {Ap.XInt.valid(n, diff, x) == True{} : Bool}

law aper.xbig.roundtrip:
  for +n: Nat
  for +diff: Nat
  for +x: Ap.XBig
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.XBig.valid(diff, x) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.XBig.read(n, diff, Ap.Cur{rem, Ap.XBig.write(n, x, rem, rest)}) == Done{(x, Ap.Cur{Ap.XBig.after(x, rem), rest})} : Ap.Rd(Ap.XBig)}

law aper.xbig.decode_valid:
  for +n: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +x: Ap.XBig
  for +c2: Ap.Cur
  for +e: {Ap.XBig.read(n, diff, c) == Done{(x, c2)} : Ap.Rd(Ap.XBig)}
  {Ap.XBig.valid(diff, x) == True{} : Bool}

law aper.xbits.roundtrip:
  for +n: Nat
  for +bs: Ap.Bits()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.XBits.valid(n, bs) == True{} : Bool}
  {Ap.XBits.read(n, Ap.Cur{rem, Ap.XBits.write(n, bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.XBits.after(n, bs, rem), rest})} : Ap.Rd(Ap.Bits())}

law aper.xbits.decode_valid:
  for +n: Nat
  for +c: Ap.Cur
  for +bs: Ap.Bits()
  for +c2: Ap.Cur
  for +e: {Ap.XBits.read(n, c) == Done{(bs, c2)} : Ap.Rd(Ap.Bits())}
  {Ap.XBits.valid(n, bs) == True{} : Bool}

law aper.xbitstr.roundtrip:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +bs: Ap.Bits()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.XBitStr.valid(lo, diff, bs) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.XBitStr.read(al, n, lo, diff, Ap.Cur{rem, Ap.XBitStr.write(al, n, lo, diff, bs, rem, rest)}) == Done{(bs, Ap.Cur{Ap.XBitStr.after(bs, rem), rest})} : Ap.Rd(Ap.Bits())}

law aper.xbitstr.decode_valid:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +bs: Ap.Bits()
  for +c2: Ap.Cur
  for +e: {Ap.XBitStr.read(al, n, lo, diff, c) == Done{(bs, c2)} : Ap.Rd(Ap.Bits())}
  {Ap.XBitStr.valid(lo, diff, bs) == True{} : Bool}

law aper.xstr.roundtrip:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +s: B.Bytes()
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Ap.XStr.valid(lo, diff, s) == True{} : Bool}
  for +w: {Nat.is_lt(diff, Ap.Nat.pow2(n)) == True{} : Bool}
  {Ap.XStr.read(al, n, lo, diff, Ap.Cur{rem, Ap.XStr.write(al, n, lo, diff, s, rem, rest)}) == Done{(s, Ap.Cur{Ap.XStr.after(rem), rest})} : Ap.Rd(B.Bytes())}

law aper.xstr.decode_valid:
  for +al: Bool
  for +n: Nat
  for +lo: Nat
  for +diff: Nat
  for +c: Ap.Cur
  for +s: B.Bytes()
  for +c2: Ap.Cur
  for +e: {Ap.XStr.read(al, n, lo, diff, c) == Done{(s, c2)} : Ap.Rd(B.Bytes())}
  {Ap.XStr.valid(lo, diff, s) == True{} : Bool}

# A complete encoding is padded to an octet with zero bits (§11.1.3), and
# only such a tail may follow one.
law aper.pack.padding:
  for +bits: Ap.Bits()
  {Ap.unpack(Ap.pack(bits)) == List.append(&2, Bool, bits, Ap.padding(bits)) : Ap.Bits()}

law aper.pack.padding_zero:
  for +bits: Ap.Bits()
  {Ap.Tail.zero(Ap.padding(bits)) == True{} : Bool}

# ngap framing (ticket 13)
# ------------------------
# The roundtrip, decode_valid and suffix laws of every generated type, and the
# mandatory law of every view, are stated with the code they are about, in
# kernel/ngap/gen/laws.bend, and proven in kernel/ngap/gen/proofs.bend;
# PROOF.bend imports them. The mandatory laws below restate four of them
# under the names the tickets give.

law ngap.ie.roundtrip:
  for +ie: Fr.Ie
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Fr.Ie.valid(ie) == True{} : Bool}
  {Fr.Ie.read(Ap.Cur{rem, Fr.Ie.write(ie, rem, rest)}) == Done{(ie, Ap.Cur{Fr.Ie.after(rem), rest})} : Ap.Rd(Fr.Ie)}

law ngap.ie.decode_valid:
  for +c: Ap.Cur
  for +ie: Fr.Ie
  for +c2: Ap.Cur
  for +e: {Fr.Ie.read(c) == Done{(ie, c2)} : Ap.Rd(Fr.Ie)}
  {Fr.Ie.valid(ie) == True{} : Bool}

law ngap.ies.roundtrip:
  for +ies: List<&2, Fr.Ie>
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Fr.Ies.valid(ies) == True{} : Bool}
  {Fr.Ies.read(Ap.Cur{rem, Fr.Ies.write(ies, rem, rest)}) == Done{(ies, Ap.Cur{Fr.Ies.after(rem), rest})} : Ap.Rd(List<&2, Fr.Ie>)}

law ngap.ies.decode_valid:
  for +c: Ap.Cur
  for +ies: List<&2, Fr.Ie>
  for +c2: Ap.Cur
  for +e: {Fr.Ies.read(c) == Done{(ies, c2)} : Ap.Rd(List<&2, Fr.Ie>)}
  {Fr.Ies.valid(ies) == True{} : Bool}

law ngap.exts.roundtrip:
  for +ies: List<&2, Fr.Ie>
  for +rem: Nat
  for +rest: Ap.Bits()
  for +v: {Fr.Exts.valid(ies) == True{} : Bool}
  {Fr.Exts.read(Ap.Cur{rem, Fr.Exts.write(ies, rem, rest)}) == Done{(ies, Ap.Cur{Fr.Exts.after(rem), rest})} : Ap.Rd(List<&2, Fr.Ie>)}

law ngap.exts.decode_valid:
  for +c: Ap.Cur
  for +ies: List<&2, Fr.Ie>
  for +c2: Ap.Cur
  for +e: {Fr.Exts.read(c) == Done{(ies, c2)} : Ap.Rd(List<&2, Fr.Ie>)}
  {Fr.Exts.valid(ies) == True{} : Bool}

# The PDU codec works on bytes: a valid PDU reads back from its own bytes,
# and whatever reads is valid.
law ngap.pdu.roundtrip:
  for +p: Fr.Pdu
  for +v: {Fr.Pdu.valid(p) == True{} : Bool}
  {Fr.Pdu.read(Fr.Pdu.write(p)) == Done{p} : Result<&2, &2, B.Err, Fr.Pdu>}

law ngap.pdu.decode_valid:
  for +bs: B.Bytes()
  for +p: Fr.Pdu
  for +e: {Fr.Pdu.read(bs) == Done{p} : Result<&2, &2, B.Err, Fr.Pdu>}
  {Fr.Pdu.valid(p) == True{} : Bool}

# AMF-UE-NGAP-ID (40 bits) and BitRate (up to 4·10¹², extensible) decode to
# byte lists, never to a Nat: at most five canonical octets for the id, and
# octets for the bit rate in either form.
law ngap.no_big_nat:
  for +c: Ap.Cur
  for +c2: Ap.Cur
  (@v: B.Bytes() -> {G.AMF_UE_NGAP_ID.read(c) == Done{(v, c2)} : Ap.Rd(G.AMF_UE_NGAP_ID())} -> {Nat.is_le(List.length(&2, U32, v), 5n) == True{} : Bool} & {B.all_bytes(v) == True{} : Bool})
  & (@v: Ap.XBig -> {G.BitRate.read(c) == Done{(v, c2)} : Ap.Rd(G.BitRate())} -> {B.all_bytes(Ap.XBig.octets(v)) == True{} : Bool})

# Message views (TS 38.413 §10.3). Every generated view passes Fr.View.prelude
# first, so an IE id that appears twice fails the view (§10.3.6).
law ngap.view.duplicate_rejected:
  for +known: List<&2, U32>
  for +ies: List<&2, Fr.Ie>
  for +ies2: List<&2, Fr.Ie>
  for +e: {Fr.View.prelude(known, ies) == Done{ies2} : Result<&2, &2, B.Err, List<&2, Fr.Ie>>}
  {Fr.Ies.no_dups(ies) == True{} : Bool}

# Telling that no id repeats costs the square of the IEs' number, and a peer
# without NG Setup may send 52000 in a message. No message of §9.2 has 64 IEs: one
# of more than 256 fails its view, whatever they are, and what a failed view's
# answer reads of it (Ng.Ngap.single) is nothing.
law ngap.view.many_rejected:
  for +known: List<&2, U32>
  for +ies: List<&2, Fr.Ie>
  ({Nat.is_lt(256n, List.length(&2, Fr.Ie, ies)) == True{} : Bool} -> {Fr.View.prelude(known, ies) == Fail{B.Invalid{0}} : Result<&2, &2, B.Err, List<&2, Fr.Ie>>} & {Ng.Ngap.single(ies, Fr.Ies.once(ies)) == [] : List<&2, Fr.Ie>})
  & ({Nat.is_lt(256n, List.length(&2, Fr.Ie, ies)) == False{} : Bool} -> {Fr.Ies.once(ies) == Fr.Ies.no_dups(ies) : Bool})

# GHSA-cfp8-93x2-6h9x: the InitialUEMessage view succeeds only when
# RAN-UE-NGAP-ID (85), NAS-PDU (38), UserLocationInformation (121) and
# RRCEstablishmentCause (90) are each present exactly once.
law ngap.initial_ue_message.mandatory:
  for +ies: List<&2, Fr.Ie>
  for +v: GV.InitialUEMessage.View
  for +e: {GV.InitialUEMessage.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.InitialUEMessage.View>}
  {Fr.Ies.occurrences(85, ies) == 1n : Nat} & ({Fr.Ies.occurrences(38, ies) == 1n : Nat} & ({Fr.Ies.occurrences(121, ies) == 1n : Nat} & {Fr.Ies.occurrences(90, ies) == 1n : Nat}))

# The Path Switch Request view succeeds only when RAN-UE-NGAP-ID (85),
# Source AMF-UE-NGAP-ID (100), UserLocationInformation (121),
# UESecurityCapabilities (119) and the PDU session list (76) are each present
# exactly once.
law ngap.path_switch_request.mandatory:
  for +ies: List<&2, Fr.Ie>
  for +v: GV.PathSwitchRequest.View
  for +e: {GV.PathSwitchRequest.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  {Fr.Ies.occurrences(85, ies) == 1n : Nat} & ({Fr.Ies.occurrences(100, ies) == 1n : Nat} & ({Fr.Ies.occurrences(121, ies) == 1n : Nat} & ({Fr.Ies.occurrences(119, ies) == 1n : Nat} & {Fr.Ies.occurrences(76, ies) == 1n : Nat})))

# The Handover Request Acknowledge view: AMF-UE-NGAP-ID (10), RAN-UE-NGAP-ID
# (85), the admitted PDU sessions (53) and the Target to Source container (106).
law ngap.handover_request_acknowledge.mandatory:
  for +ies: List<&2, Fr.Ie>
  for +v: GV.HandoverRequestAcknowledge.View
  for +e: {GV.HandoverRequestAcknowledge.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.HandoverRequestAcknowledge.View>}
  {Fr.Ies.occurrences(10, ies) == 1n : Nat} & ({Fr.Ies.occurrences(85, ies) == 1n : Nat} & ({Fr.Ies.occurrences(53, ies) == 1n : Nat} & {Fr.Ies.occurrences(106, ies) == 1n : Nat}))

# The Handover Required view: AMF-UE-NGAP-ID (10), RAN-UE-NGAP-ID (85),
# HandoverType (29), Cause (15), TargetID (105), the PDU sessions (61) and the
# Source to Target container (101).
law ngap.handover_required.mandatory:
  for +ies: List<&2, Fr.Ie>
  for +v: GV.HandoverRequired.View
  for +e: {GV.HandoverRequired.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.HandoverRequired.View>}
  {Fr.Ies.occurrences(10, ies) == 1n : Nat} & ({Fr.Ies.occurrences(85, ies) == 1n : Nat} & ({Fr.Ies.occurrences(29, ies) == 1n : Nat} & ({Fr.Ies.occurrences(15, ies) == 1n : Nat} & ({Fr.Ies.occurrences(105, ies) == 1n : Nat} & ({Fr.Ies.occurrences(61, ies) == 1n : Nat} & {Fr.Ies.occurrences(101, ies) == 1n : Nat})))))

# pfcp (ticket 14)
# ----------------
# TS 29.244 over bytes: a valid message reads back from its encoding, what
# reads is valid, and the bytes a message was read from are its encoding.
law pfcp.roundtrip:
  for +m: Pf.Msg
  for +rest: B.Bytes()
  for +v: {Pf.Msg.valid(m) == True{} : Bool}
  {Pf.Msg.read(Pf.Msg.write(m, rest)) == Done{(m, rest)} : B.Read(Pf.Msg)}

law pfcp.decode_valid:
  for +bs: B.Bytes()
  for +m: Pf.Msg
  for +rest: B.Bytes()
  for +e: {Pf.Msg.read(bs) == Done{(m, rest)} : B.Read(Pf.Msg)}
  {Pf.Msg.valid(m) == True{} : Bool}

law pfcp.suffix:
  for +bs: B.Bytes()
  for +m: Pf.Msg
  for +rest: B.Bytes()
  for +e: {Pf.Msg.read(bs) == Done{(m, rest)} : B.Read(Pf.Msg)}
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {Pf.Msg.write(m, rest) == bs : B.Bytes()}

# GHSA-4x7x-2p8x-jwrq: an IE header is four octets; fewer fail as Short.
law pfcp.ie_header.short_input_fails:
  for +bs: B.Bytes()
  for +e: {Nat.is_lt(List.length(&2, U32, bs), 4n) == True{} : Bool}
  {T.Tlv.read(bs) == Fail{B.Short{}} : B.Read(T.Tlv)}

# GHSA-37c3-hv4f-688p: every IE, known or not, consumes exactly its four
# header octets plus the length it declares, and fails as Short when fewer
# octets remain.
law pfcp.ie.suffix:
  for +bs: B.Bytes()
  (@ie: T.Tlv -> @rest: B.Bytes() -> {T.Tlv.read(bs) == Done{(ie, rest)} : B.Read(T.Tlv)} -> {List.drop(&2, U32, bs, Nat.add(4n, U32.to_nat(T.Tlv.len(ie)))) == rest : B.Bytes()} & {List.length(&2, U32, T.Tlv.body(ie)) == U32.to_nat(T.Tlv.len(ie)) : Nat})
  & (@kind: U32 -> @len: U32 -> @tail: B.Bytes() -> {T.Tlv.header(bs) == Done{(T.Hdr{kind, len}, tail)} : B.Read(T.Hdr)} -> {B.all_bytes(bs) == True{} : Bool} -> {Nat.is_lt(List.length(&2, U32, tail), U32.to_nat(len)) == True{} : Bool} -> {T.Tlv.read(bs) == Fail{B.Short{}} : B.Read(T.Tlv)})

# GHSA-3mxx-vq7h-x8ff: an F-TEID or an F-SEID (the one the kernel reads from
# the UPF) decodes only when its body is exactly what its flags call for: what
# decodes is valid (each address of its length, an F-TEID naming at least one,
# its CH form with no TEID and no address by construction, an F-SEID's SEID of
# eight octets) and re-encodes to the body it was read from.
law pfcp.fteid.decode_valid:
  for +body: B.Bytes()
  for +f: Pf.Fteid
  for +e: {Pf.Fteid.read(body) == Done{f} : Result<&2, &2, B.Err, Pf.Fteid>}
  {Pf.Fteid.valid(f) == True{} : Bool} & ({B.all_bytes(body) == True{} : Bool} -> {Pf.Fteid.write(f) == body : B.Bytes()})

law pfcp.fseid.decode_valid:
  for +body: B.Bytes()
  for +f: Pf.Fseid
  for +e: {Pf.Fseid.read(body) == Done{f} : Result<&2, &2, B.Err, Pf.Fseid>}
  {Pf.Fseid.valid(f) == True{} : Bool} & {Pf.Fseid.write(f) == body : B.Bytes()}

# The length field counts exactly the octets that follow it.
law pfcp.header.length_consistent:
  for +bs: B.Bytes()
  for +m: Pf.Msg
  for +rest: B.Bytes()
  for +e: {Pf.Msg.read(bs) == Done{(m, rest)} : B.Read(Pf.Msg)}
  {List.length(&2, U32, bs) == Nat.add(4n, Nat.add(U32.to_nat(Pf.Msg.len(m)), List.length(&2, U32, rest))) : Nat}

# frame (ticket 15)
# -----------------
# The edge ⇄ kernel frame protocol (milestone-1.md § The frame protocol): a
# length-prefixed body holding one event or one list of actions.

# A body longer than 262144 octets is refused on its length word alone.
law frame.max_length:
  for +b3: U32
  for +b2: U32
  for +b1: U32
  for +b0: U32
  for +rest: B.Bytes()
  for +e: {Nat.is_lt(262144n, U32.to_nat(B.cat8(b0, B.cat8(b1, B.cat8(b2, b3))))) == True{} : Bool}
  {F.Frame.read(b3 <> b2 <> b1 <> b0 <> rest) == Fail{B.Invalid{B.cat8(b0, B.cat8(b1, B.cat8(b2, b3)))}} : B.Read(B.Bytes())}

law frame.event.roundtrip:
  for +i: F.Input
  for +rest: B.Bytes()
  for +v: {F.Input.valid(i) == True{} : Bool}
  {F.Input.read(F.Input.write(i, rest)) == Done{(i, rest)} : B.Read(F.Input)}

law frame.event.decode_valid:
  for +bs: B.Bytes()
  for +i: F.Input
  for +rest: B.Bytes()
  for +e: {F.Input.read(bs) == Done{(i, rest)} : B.Read(F.Input)}
  {F.Input.valid(i) == True{} : Bool}

law frame.event.suffix:
  for +bs: B.Bytes()
  for +i: F.Input
  for +rest: B.Bytes()
  for +e: {F.Input.read(bs) == Done{(i, rest)} : B.Read(F.Input)}
  for +ab: {B.all_bytes(bs) == True{} : Bool}
  {F.Input.write(i, rest) == bs : B.Bytes()}

law frame.actions.roundtrip:
  for +as: F.Actions
  for +rest: B.Bytes()
  for +v: {F.Actions.valid(as) == True{} : Bool}
  {F.Actions.read(F.Actions.write(as, rest)) == Done{(as, rest)} : B.Read(F.Actions)}

# A repeated Config tag yields the later value.
law frame.config.repeat_replaces:
  for +tl: List<&2, T.Tlv>
  for +tag: U32
  for +len: U32
  for +v: B.Bytes()
  {F.Config.get(tag, List.append(&2, T.Tlv, tl, [T.Tlv{tag, len, v}])) == Some{v} : Maybe<&2, B.Bytes()>}

# kernel (ticket 16)
# ------------------
# The step function over the AMF's first procedures.

# NG Setup Response goes out only for a request whose supported TA list names
# the configured PLMN and TAC.
law amf.ng_setup.requires_supported_plmn:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +e: {Ng.Ngap.any_ng_setup_response(Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == True{} : Bool}
  {Ng.NgSetup.supported_request(St.State.config(st), bytes) == True{} : Bool}

# The kernel holds no configuration but a valid one (St.Cfg.valid), in the
# initial state and after every step: Config takes effect only when complete,
# and nothing else changes the configuration.
law kernel.config.valid:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +cfg: St.Cfg
  for e: @c: St.Cfg -> {St.State.config(st) == Some{c} : Maybe<&2, St.Cfg>} -> {St.Cfg.valid(c) == True{} : Bool}
  for +ec: {St.State.config(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))) == Some{cfg} : Maybe<&2, St.Cfg>}
  {St.State.config(St.State.initial()) == None{} : Maybe<&2, St.Cfg>} & {St.Cfg.valid(cfg) == True{} : Bool}

# After an association goes down, no UE context is owned by it.
law amf.assoc_down.releases_all:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  {St.Ues.none_assoc(assoc, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy)))) == True{} : Bool}

# An undecodable NGAP PDU changes no state and yields Error Indication and a
# log line, nothing else.
law kernel.bad_pdu.only_error_indication:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +err: B.Err
  for +e: {Fr.Pdu.read(bytes) == Fail{err} : Result<&2, &2, B.Err, Fr.Pdu>}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.bad_pdu(assoc)) : Ng.Step()}

# TS 38.413 §8.7.1.1: NG Setup is the first NGAP procedure on an
# association. Every other message from an association that has not
# completed it, InitialUEMessage and every UE-associated message included,
# changes no state; the only actions are one refusal, which names no UE
# context, and a log line, or the log line alone for an Error Indication. What
# each refusal is, the laws of error handling below say, one for every message.
# The laws that say what a UE-associated message does take its
# association as set up; this law says what happens otherwise.
law amf.ng_setup.first:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +kind: U32
  for +code: U32
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{kind, code, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +en: {Ng.Ngap.is_ng_setup(U32.to_nat(kind), U32.to_nat(code)) == False{} : Bool}
  for +ea: {St.Assocs.has(assoc, St.State.assocs(st)) == False{} : Bool}
  {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State}
  & ({Ng.Ngap.is_error_indication(U32.to_nat(kind), U32.to_nat(code)) == False{} : Bool} -> {Ng.Acts.refusal(assoc, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == True{} : Bool})

# Error handling (TS 38.413 §10)
# ------------------------------
# The errors of a message are looked for in order: whether the PDU decodes
# (§10.2, kernel.bad_pdu.only_error_indication), whether its IEs are its
# procedure's (§10.3), and only then whether the message fits the state
# (§10.4). Each is answered with the procedure's own unsuccessful outcome where
# it has one and the request gives what that must hold (§10.3.5, §10.4), with
# Error Indication otherwise.

# §10.3.5: a message whose IEs do not read is an abstract syntax error in
# every state, NG Setup completed or not, and changes none.
law amf.errors.syntax_first:
  for +m: Ng.Plain
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{Ng.Plain.kind(m), Ng.Plain.code(m), crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +er: {Ng.Plain.reads(m, ies) == False{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()}

# §10.4: one whose IEs do read, before NG Setup, is a logical error.
law amf.errors.before_setup:
  for +m: Ng.Plain
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{Ng.Plain.kind(m), Ng.Plain.code(m), crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +er: {Ng.Plain.reads(m, ies) == True{} : Bool}
  for +ea: {St.Assocs.has(assoc, St.State.assocs(st)) == False{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unhandled(assoc)) : Ng.Step()}

# §10.5: an Error Indication is never answered, whatever is wrong with it and
# with NG Setup or without, so that no two nodes send each other one for ever: a
# log line, and nothing else.
law amf.errors.indication:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 9, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "NGAP: Error Indication received"}]) : Ng.Step()}

# A message of no implemented procedure, Error Indication apart, is refused in
# every state.
law amf.errors.not_implemented:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +kind: U32
  for +code: U32
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{kind, code, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +en: {Ng.Ngap.implemented(U32.to_nat(kind), U32.to_nat(code)) == False{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unhandled(assoc)) : Ng.Step()}

# §9.2.6.7: Error Indication on the wire, its cause alone; and NG Setup Failure
# (§9.2.6.3), the answer to an NG Setup Request whose IEs do not read (§10.3.5),
# which re-initialises nothing.
law amf.errors.sent:
  for +assoc: U32
  for +cause: G.Cause
  {Ng.Act.render(Ng.ErrInd{assoc, cause}) == F.Action.send_make(assoc, 0, Fr.Pdu.write(Fr.Pdu{0, 9, 1, Ap.pack(Ap.Bit.write(False{}, 0n, Fr.Ies.write([Fr.Ie{15, 1, Ap.pack(G.Cause.write(cause, 0n, []))}], 7n, [])))})) : F.Action}

law amf.ng_setup.syntax:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +err: B.Err
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 21, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.NGSetupRequest.view(ies) == Fail{err} : Result<&2, &2, B.Err, GV.NGSetupRequest.View>}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.Setup{assoc, Fr.Pdu.write(Fr.Pdu{2, 21, 0, Ap.pack(Ap.Bit.write(False{}, 0n, Fr.Ies.write([Fr.Ie{15, 1, Ap.pack(G.Cause.write(Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject()), 0n, []))}], 7n, [])))})}, Ng.Note{F.Warn{}, "NGAP: NG Setup Request rejected, abstract syntax error"}]) : Ng.Step()}

# §10.3.5: Path Switch Request whose IEs do not read is refused with Path
# Switch Request Failure in every state when the IDs and the sessions to switch,
# which the failure must give (§9.2.3.10), do.
law amf.path_switch.syntax:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +err: B.Err
  for +va: B.Bytes()
  for +vr: B.Bytes()
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +vl: B.Bytes()
  for +items: G.PDUSessionResourceToBeSwitchedDLList()
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 25, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.PathSwitchRequest.view(ies) == Fail{err} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  for +ed: {Fr.Ies.no_dups(ies) == True{} : Bool}
  for +en: {Nat.is_lt(256n, List.length(&2, Fr.Ie, ies)) == False{} : Bool}
  for +ela: {Fr.Ies.lookup(100, ies) == Some{va} : Maybe<&2, B.Bytes()>}
  for +era: {Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(va)})) == Done{amf} : Result<&2, &2, B.Err, B.Bytes()>}
  for +elr: {Fr.Ies.lookup(85, ies) == Some{vr} : Maybe<&2, B.Bytes()>}
  for +erv: {Fr.View.exact(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(vr)})) == Done{ran} : Result<&2, &2, B.Err, B.Bytes()>}
  for +ell: {Fr.Ies.lookup(76, ies) == Some{vl} : Maybe<&2, B.Bytes()>}
  for +erl: {Fr.View.exact(G.PDUSessionResourceToBeSwitchedDLList(), G.PDUSessionResourceToBeSwitchedDLList.read(Ap.Cur{0n, Ap.unpack(vl)})) == Done{items} : Result<&2, &2, B.Err, G.PDUSessionResourceToBeSwitchedDLList()>}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.SwitchFail{assoc, stream, None{}, amf, ran, St.Owed.add_all(Ps.Ps.psis(items), []), Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: Path Switch Request refused"}]) : Ng.Step()}

# §10.3.5, §10.3.6: otherwise with Error Indication: an IE of those three absent
# or unreadable, one IE twice, or more IEs than any message has.
law amf.path_switch.unread:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +err: B.Err
  for +e2: B.Err
  for +va: B.Bytes()
  for +vr: B.Bytes()
  for +vl: B.Bytes()
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 25, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.PathSwitchRequest.view(ies) == Fail{err} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  ({Fr.Ies.no_dups(ies) == False{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Nat.is_lt(256n, List.length(&2, Fr.Ie, ies)) == True{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(100, ies) == None{} : Maybe<&2, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(100, ies) == Some{va} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(va)})) == Fail{e2} : Result<&2, &2, B.Err, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(85, ies) == None{} : Maybe<&2, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(85, ies) == Some{vr} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(vr)})) == Fail{e2} : Result<&2, &2, B.Err, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(76, ies) == None{} : Maybe<&2, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(76, ies) == Some{vl} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.PDUSessionResourceToBeSwitchedDLList(), G.PDUSessionResourceToBeSwitchedDLList.read(Ap.Cur{0n, Ap.unpack(vl)})) == Fail{e2} : Result<&2, &2, B.Err, G.PDUSessionResourceToBeSwitchedDLList()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})

# §10.4: one whose IEs do read is refused with it before NG Setup.
law amf.path_switch.before_setup:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ran: B.Bytes()
  for +amf: B.Bytes()
  for +uli: G.UserLocationInformation
  for +caps: G.UESecurityCapabilities
  for +items: G.PDUSessionResourceToBeSwitchedDLList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListPSReq()>
  for +rrc: Maybe<&2, G.RRCEstablishmentCause()>
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 25, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.PathSwitchRequest.view(ies) == Done{GV.PathSwitchRequest.View{ran, amf, uli, caps, items, failed, rrc}} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  for +ea: {St.Assocs.has(assoc, St.State.assocs(st)) == False{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.SwitchFail{assoc, stream, None{}, amf, ran, St.Owed.add_all(Ps.Ps.psis(items), []), Ng.Ngap.protocol(G.CauseProtocol.message_not_compatible_with_receiver_state())}, Ng.Note{F.Warn{}, "NGAP: Path Switch Request refused"}]) : Ng.Step()}

# §10.3.5, §10.6: Handover Required whose IEs do not read is refused with
# Handover Preparation Failure when its IDs do and name a UE of the association.
law amf.handover.required_syntax:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +err: B.Err
  for +va: B.Bytes()
  for +vr: B.Bytes()
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.HandoverRequired.view(ies) == Fail{err} : Result<&2, &2, B.Err, GV.HandoverRequired.View>}
  for +ed: {Fr.Ies.no_dups(ies) == True{} : Bool}
  for +en: {Nat.is_lt(256n, List.length(&2, Fr.Ie, ies)) == False{} : Bool}
  for +ela: {Fr.Ies.lookup(10, ies) == Some{va} : Maybe<&2, B.Bytes()>}
  for +era: {Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(va)})) == Done{amf} : Result<&2, &2, B.Err, B.Bytes()>}
  for +elr: {Fr.Ies.lookup(85, ies) == Some{vr} : Maybe<&2, B.Bytes()>}
  for +erv: {Fr.View.exact(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(vr)})) == Done{ran} : Result<&2, &2, B.Err, B.Bytes()>}
  for +ek: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eo: {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, St.Ue>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ho.Ho.preparation_failure(k, u, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())), Ng.Note{F.Warn{}, "NGAP: Handover Required refused"}]) : Ng.Step()}

# §10.3.5, §10.3.6, §10.6: otherwise with Error Indication: an ID absent or
# unreadable, one IE twice, more IEs than any message has, or IDs that name no UE
# of the association.
law amf.handover.required_unread:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +err: B.Err
  for +e2: B.Err
  for +va: B.Bytes()
  for +vr: B.Bytes()
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +k: U32
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.HandoverRequired.view(ies) == Fail{err} : Result<&2, &2, B.Err, GV.HandoverRequired.View>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  ({Fr.Ies.no_dups(ies) == False{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Nat.is_lt(256n, List.length(&2, Fr.Ie, ies)) == True{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(10, ies) == None{} : Maybe<&2, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(10, ies) == Some{va} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(va)})) == Fail{e2} : Result<&2, &2, B.Err, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(85, ies) == None{} : Maybe<&2, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(85, ies) == Some{vr} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(vr)})) == Fail{e2} : Result<&2, &2, B.Err, B.Bytes()>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(10, ies) == Some{va} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(va)})) == Done{amf} : Result<&2, &2, B.Err, B.Bytes()>} -> {Ng.Ngap.ue_key(amf) == None{} : Maybe<&2, U32>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})
  & ({Fr.Ies.lookup(10, ies) == Some{va} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(va)})) == Done{amf} : Result<&2, &2, B.Err, B.Bytes()>} -> {Fr.Ies.lookup(85, ies) == Some{vr} : Maybe<&2, B.Bytes()>} -> {Fr.View.exact(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(vr)})) == Done{ran} : Result<&2, &2, B.Err, B.Bytes()>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>} -> {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == None{} : Maybe<&2, St.Ue>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})

# §10.3.5, §10.4, §10.6: before NG Setup no UE is the association's, so that
# Handover Required gets Error Indication, its syntax judged first.
law amf.handover.required_before_setup:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ea: {St.Assocs.has(assoc, St.State.assocs(st)) == False{} : Bool}
  ({Ng.Ngap.reads(GV.HandoverRequired.View, GV.HandoverRequired.view(ies)) == True{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.message_not_compatible_with_receiver_state())}, Ng.Note{F.Warn{}, "NGAP: message not handled"}]) : Ng.Step()})
  & ({Ng.Ngap.reads(GV.HandoverRequired.View, GV.HandoverRequired.view(ies)) == False{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.ErrInd{assoc, Ng.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())}, Ng.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}]) : Ng.Step()})

# amf (ticket 17)
# ---------------
# Identification and 5G-AKA.

# GHSA-cfp8-93x2-6h9x: an InitialUEMessage whose view fails leaves the state as
# it was; the only actions are Error Indication and a log line.
law amf.initial_ue.reject_leaves_state:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +err: B.Err
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 15, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.InitialUEMessage.view(ies) == Fail{err} : Result<&2, &2, B.Err, GV.InitialUEMessage.View>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.bad_view(assoc)) : Ng.Step()}

# GHSA-r9rw-hx33-745g (5G analogue): authentication succeeds only when RES* is
# sixteen octets, HRES* equals HXRES* over all of them and RES* equals XRES*
# over all of them.
law ausf.res_star.full_length:
  for +av: Au.Av
  for +res: B.Bytes()
  for +e: {Au.Ausf.verify(av, res) == True{} : Bool}
  {Nat.is_eq(List.length(&2, U32, res), 16n) == True{} : Bool} & ({B.bytes_eq(K.kdf.hres_star(Au.Av.rand(av), res), Au.Av.hxres_star(av)) == True{} : Bool} & {B.bytes_eq(res, Au.Av.xres_star(av)) == True{} : Bool})

# amf (ticket 18)
# ---------------
# Security mode, acceptance and release.

# GHSA-mg8r-2cvv-xq9j: a UE Context Release Request or Complete, an Initial
# Context Setup Response, a PDU Session Resource Setup Response or an Uplink NAS
# Transport naming a UE that another association owns changes no state.
law amf.ue_context_release.owner_only:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +pdus: Maybe<&2, G.PDUSessionResourceListCxtRelReq()>
  for +cause: G.Cause
  for +uli: Maybe<&2, G.UserLocationInformation>
  for +rel: Maybe<&2, G.PDUSessionResourceListCxtRelCpl()>
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +oks: Maybe<&2, G.PDUSessionResourceSetupListSURes()>
  for +fails: Maybe<&2, G.PDUSessionResourceFailedToSetupListSURes()>
  for +nas: B.Bytes()
  for +loc: G.UserLocationInformation
  for +ue: St.Ue
  for +eu: {Tb.Table.get(St.Ue, Ng.Ngap.of_big(amf), St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>}
  for +ea: {U32.is_eq(St.Ue.assoc(ue), assoc) == False{} : Bool}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 42, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.UEContextReleaseRequest.view(ies) == Done{GV.UEContextReleaseRequest.View{amf, ran, pdus, cause}} : Result<&2, &2, B.Err, GV.UEContextReleaseRequest.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 41, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.UEContextReleaseComplete.view(ies) == Done{GV.UEContextReleaseComplete.View{amf, ran, uli, rel, diag}} : Result<&2, &2, B.Err, GV.UEContextReleaseComplete.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 14, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.InitialContextSetupResponse.view(ies) == Done{GV.InitialContextSetupResponse.View{amf, ran, diag}} : Result<&2, &2, B.Err, GV.InitialContextSetupResponse.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 29, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.PDUSessionResourceSetupResponse.view(ies) == Done{GV.PDUSessionResourceSetupResponse.View{amf, ran, oks, fails, diag, uli}} : Result<&2, &2, B.Err, GV.PDUSessionResourceSetupResponse.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, loc}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})

# After the owner's UE Context Release Complete, no UE context carries the
# UE's AMF-UE-NGAP-ID and no session belongs to it: those the UPF knows are
# being deleted there, which belong to no UE (St.Session.tag).
law amf.release.complete_forgets:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +uli: Maybe<&2, G.UserLocationInformation>
  for +rel: Maybe<&2, G.PDUSessionResourceListCxtRelCpl()>
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +ue: St.Ue
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 41, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UEContextReleaseComplete.view(ies) == Done{GV.UEContextReleaseComplete.View{amf, ran, uli, rel, diag}} : Result<&2, &2, B.Err, GV.UEContextReleaseComplete.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eo: {Gm.Gmm.owner(st, assoc, k, ran) == Some{ue} : Maybe<&2, St.Ue>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == None{} : Maybe<&2, St.Ue>}
  & {St.Sessions.of_ue(k, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == [] : Tb.Table(St.Session)}

# GHSA-7g3v-g4gp-p624: the indexes are the contexts themselves, so every entry
# is a context and every context is indexed; what remains is that no two
# contexts share a key, a SUPI, a 5G-TMSI or a RAN-UE-NGAP-ID on an association,
# in the initial state and after every step.
law amf.indexes.unique:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +e: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  {St.Ues.unique(St.State.ues(St.State.initial())) == True{} : Bool}
  & {St.Ues.unique(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# A NAS security context exists only once 5G-AKA has verified the SUPI (TS
# 33.501 §6.1.3.2), so every UE context holding one, in force, kept through
# an N2 handover or a renewal's, has its SUPI: in the initial state and after
# every step.
law amf.contexts.identified:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +ei: {St.Ues.identified(St.State.ues(st)) == True{} : Bool}
  {St.Ues.identified(St.State.ues(St.State.initial())) == True{} : Bool}
  & {St.Ues.identified(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# With a NAS security context in force, an uplink message that fails to verify
# under it changes no state.
law amf.nas.plaintext_after_security:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +nas: B.Bytes()
  for +uli: G.UserLocationInformation
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +err: B.Err
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, uli}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>}
  for +eo: {Gm.Gmm.owner(st, assoc, Ng.Ngap.of_big(amf), ran) == Some{ue} : Maybe<&2, St.Ue>}
  for +ec: {St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>}
  for +ef: {N.Nas.unprotect(ctx, nas) == Fail{err} : Result<&2, &2, B.Err, N.Nas.Unprotected>}
  {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State}

# amf (ticket 32)
# ---------------
# Identity takeover after authentication.

# An NGAP message from one association removes no UE context that another
# association owns, neither forgetting it nor writing another over its key,
# unless, in the resulting state, a context with its SUPI holds a NAS security
# context, which exists only once 5G-AKA has verified that SUPI. So only a
# secured UE changes hands; the law says nothing of who may take it: a Path
# Switch Request from any association with NG Setup done takes a secured UE by
# its AMF-UE-NGAP-ID (ticket 27 below), keeping the SUPI and context it had.
# It holds in every state whose indexes are unique, which is every state step
# reaches (amf.indexes.unique).
law amf.takeover.secured_only:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +e: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +eu: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{u} : Maybe<&2, St.Ue>}
  for +ea: {U32.is_eq(St.Ue.assoc(u), assoc) == False{} : Bool}
  for eg: {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == Some{u} : Maybe<&2, St.Ue>} -> Empty
  {St.Ues.secured(St.Ue.supi(u), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == True{} : Bool}

# amf (ticket 33)
# ---------------
# Liveness: a guard that fires ends the wait it bounds, and a UE that is gone
# is never acted for again.

# GHSA-cfp8-93x2-6h9x: a context whose guard fires at the retry limit moves to
# Releasing with a new guard; a Releasing context whose guard fires is gone, and
# no session belongs to it: each the UPF knows is being deleted there, under
# its guard started again, and the others are gone, their guards stopped. A
# context's guard timer is its key.
law amf.guard.expires:
  for +st: St.State
  for +entropy: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +g: St.Guard
  for +et: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{u} : Maybe<&2, St.Ue>}
  for +eg: {St.Ue.guard(u) == Some{g} : Maybe<&2, St.Guard>}
  (({St.Ue.phase(u) == St.Releasing{g} : St.Phase} -> Empty) -> {U32.is_lt(St.Guard.retries(g), Gm.Gmm.max_retries()) == False{} : Bool} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{k}, entropy)))) == Some{St.Ue.with_phase(u, St.Releasing{St.Guard{0}})} : Maybe<&2, St.Ue>})
  & ({St.Ue.phase(u) == St.Releasing{g} : St.Phase} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{k}, entropy)))) == None{} : Maybe<&2, St.Ue>} & ({St.Sessions.of_ue(k, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{k}, entropy)))) == [] : Tb.Table(St.Session)} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{k}, entropy)) == List.append(&2, Ng.Act, List.append(&2, Ng.Act, Ng.Out.acts(Up.N4.deletions(St.Sessions.of_ue(k, St.State.sessions(st)), St.State.pfcp_seq(st))), [Ng.Note{F.Warn{}, "NGAP: no UE Context Release Complete; UE context released"}]), Ng.Gone.cancels(St.State.sessions(st), St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{k}, entropy))))) : List<&2, Ng.Act>}))

# Every session belongs to a UE context, in the initial state and after every
# step, but a session being deleted at the UPF, whose context may be gone:
# whatever forgets a context first deletes its sessions, and a session being
# deleted belongs to no UE and stays so until its row goes
# (smf.deletion.retransmitted, smf.deletion.answered).
law amf.sessions.owned:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +e: {St.Sessions.owned(St.State.sessions(st), St.State.ues(st)) == True{} : Bool}
  {St.Sessions.owned(St.State.sessions(St.State.initial()), St.State.ues(St.State.initial())) == True{} : Bool}
  & {St.Sessions.owned(St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# GHSA-88pq-hpwv-2vjw: a UE context that is gone, by whatever path, is never
# acted for again. No UE-associated NGAP message, PFCP message or timer a step
# starts is tagged with a key that names no context, unless it is the key the
# step gives a new context; Error Indication names no UE. The tag is the key
# each action carries beside its bytes (Ng.Act.ue); that the bytes name the
# same UE (its SEID, its AMF-UE-NGAP-ID) is not stated. It holds in every
# state whose sessions belong to contexts (amf.sessions.owned).
law amf.release.forgets_ue:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eo: {St.Sessions.owned(St.State.sessions(st), St.State.ues(st)) == True{} : Bool}
  for +eg: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +en: {St.Maybe.same_u32(St.State.fresh(st), Some{k}) == False{} : Bool}
  {Ng.Acts.spare(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool}

# amf (ticket 38)
# ---------------

# GHSA-cfp8-93x2-6h9x: no context is ever stored Created, in the initial state
# and after every step, so every stored context is registered or in a phase
# holding a guard. That a timer runs for the guard is not stated here;
# amf.guard.expires shows what the guard does when it fires.
law amf.contexts.never_created:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +e: {St.Ues.guarded(St.State.ues(st)) == True{} : Bool}
  {St.Ues.guarded(St.State.ues(St.State.initial())) == True{} : Bool}
  & {St.Ues.guarded(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# TS 38.413 §8.7.1.1: every context is owned by an association that has
# completed NG Setup, in the initial state and after every step: contexts are
# made and moved only by messages from such an association, and NG Setup and
# the association going down release its contexts first. A UE-associated
# message from an association without NG Setup therefore names no context
# (amf.ng_setup.first says what it gets).
law amf.contexts.set_up:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +e: {St.Ues.set_up(St.State.ues(st), St.State.assocs(st)) == True{} : Bool}
  {St.Ues.set_up(St.State.ues(St.State.initial()), St.State.assocs(St.State.initial())) == True{} : Bool}
  & {St.Ues.set_up(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))), St.State.assocs(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# state (ticket 35)
# -----------------

# The key an InitialUEMessage gives its new context (St.State.fresh) holds no
# context, and no context appears under any other key. In the initial state
# and after every step every context's key is odd and every session's key
# even and not zero (St.Ids.free); a row's guard timer is its key and timer 0
# the N4 association's, so no two rows share a guard timer: no key holds both
# a context and a session, and neither table holds timer 0. It holds in every
# state that keeps the keys so, which is every state step reaches, and whose
# sessions belong to contexts (amf.sessions.owned).
law state.ids.free:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +e: {St.Ids.free(St.State.ues(st), St.State.sessions(st)) == True{} : Bool}
  for +eo: {St.Sessions.owned(St.State.sessions(st), St.State.ues(st)) == True{} : Bool}
  ({St.State.fresh(st) == Some{k} : Maybe<&2, U32>} -> {Tb.Table.get(St.Ue, k, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>})
  & (({Tb.Table.get(St.Ue, k, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>} -> {Tb.Table.has(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool} -> {St.State.fresh(st) == Some{k} : Maybe<&2, U32>})
  & ({St.Ids.free(St.State.ues(St.State.initial()), St.State.sessions(St.State.initial())) == True{} : Bool}
  & ({St.Ids.free(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))), St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}
  & (({Tb.Table.has(St.Ue, k, St.State.ues(st)) == True{} : Bool} -> {Tb.Table.has(St.Session, k, St.State.sessions(st)) == False{} : Bool})
  & ({Tb.Table.has(St.Ue, St.N4.timer(), St.State.ues(st)) == False{} : Bool} & {Tb.Table.has(St.Session, St.N4.timer(), St.State.sessions(st)) == False{} : Bool})))))

# A step that removes a session row stops that row's guard timer, its key, so
# no stale timer can end a later session drawn under the same SEID, whatever
# path forgets the session.
law smf.guard.stopped:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +s: St.Session
  for +g: St.Guard
  for +es: {Tb.Table.get(St.Session, k, St.State.sessions(st)) == Some{s} : Maybe<&2, St.Session>}
  for +eg: {St.SPhase.guard(St.Session.phase(s)) == Some{g} : Maybe<&2, St.Guard>}
  for +eh: {Tb.Table.get(St.Session, k, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == None{} : Maybe<&2, St.Session>}
  {Ng.Acts.stops(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool}

# An AMF-UE-NGAP-ID of 2^32 or more, which Ng.Ngap.ue_key gives no key for,
# names no UE context, never the one its low 32 bits would fold onto: a UE
# Context Release Request or Complete, an Initial Context Setup Response, a
# PDU Session Resource Setup Response, an Uplink NAS Transport or a PDU
# Session Resource Release Response carrying one changes no state, and the
# only actions are Error Indication and a log line.
law amf.ue_key.unknown:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +pdus: Maybe<&2, G.PDUSessionResourceListCxtRelReq()>
  for +cause: G.Cause
  for +uli: Maybe<&2, G.UserLocationInformation>
  for +rel: Maybe<&2, G.PDUSessionResourceListCxtRelCpl()>
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +oks: Maybe<&2, G.PDUSessionResourceSetupListSURes()>
  for +fails: Maybe<&2, G.PDUSessionResourceFailedToSetupListSURes()>
  for +nas: B.Bytes()
  for +loc: G.UserLocationInformation
  for +items: G.PDUSessionResourceReleasedListRelRes()
  for +eid: {Ng.Ngap.ue_key(amf) == None{} : Maybe<&2, U32>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 42, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.UEContextReleaseRequest.view(ies) == Done{GV.UEContextReleaseRequest.View{amf, ran, pdus, cause}} : Result<&2, &2, B.Err, GV.UEContextReleaseRequest.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 41, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.UEContextReleaseComplete.view(ies) == Done{GV.UEContextReleaseComplete.View{amf, ran, uli, rel, diag}} : Result<&2, &2, B.Err, GV.UEContextReleaseComplete.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 14, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.InitialContextSetupResponse.view(ies) == Done{GV.InitialContextSetupResponse.View{amf, ran, diag}} : Result<&2, &2, B.Err, GV.InitialContextSetupResponse.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 29, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.PDUSessionResourceSetupResponse.view(ies) == Done{GV.PDUSessionResourceSetupResponse.View{amf, ran, oks, fails, diag, uli}} : Result<&2, &2, B.Err, GV.PDUSessionResourceSetupResponse.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, loc}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 28, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.PDUSessionResourceReleaseResponse.view(ies) == Done{GV.PDUSessionResourceReleaseResponse.View{amf, ran, items, uli, diag}} : Result<&2, &2, B.Err, GV.PDUSessionResourceReleaseResponse.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})

# smf (ticket 19)
# ---------------
# PDU session establishment.

# GHSA-ch5j-wv55-jmr6: a PDU Session Establishment Request that fails
# validation (the session identity, request type, DNN, slice, no association,
# type, or no free address in the pool, TEID or SEID, #26) leaves the sessions and the PFCP
# sequence as they were; the UE is told why and nothing else happens. Under a
# context with a COUNT due (N.Nas.Ctx.due) the request is not read and the
# actions are the renewal's (nas_sec.count_exhaustion).
law smf.establish.reject_leaves_state:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +nas: B.Bytes()
  for +uli: G.UserLocationInformation
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +prot: N.Nas.Protection
  for +plain: B.Bytes()
  for +count: N.Nas.Count
  for +ctx2: N.Nas.Ctx
  for +old: N.Nas.Ctx
  for +nh: St.Nh
  for +released: Maybe<&2, St.Side>
  for +fields: List<&2, I.Field>
  for +opts: List<&2, I.Ie>
  for +psi: U32
  for +pti: U32
  for +sfields: List<&2, I.Field>
  for +sopts: List<&2, I.Ie>
  for +cfg: St.Cfg
  for +cause: U32
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, uli}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eo: {Gm.Gmm.owner(st, assoc, k, ran) == Some{ue} : Maybe<&2, St.Ue>}
  for +ec: {St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>}
  for +eu: {N.Nas.unprotect(ctx, nas) == Done{N.Unprotected{prot, plain, count, ctx2}} : Result<&2, &2, B.Err, N.Nas.Unprotected>}
  for +em: {Mm.Mm.read(plain) == Done{Mm.Mm{Mm.UlNasTransport{}, fields, opts}} : Result<&2, &2, B.Err, Mm.Mm>}
  for +er: {St.Ue.phase(ue) == St.Registered{old, nh, released} : St.Phase}
  for +en: {U32.is_eq(I.Fields.byte1(fields), 1) == True{} : Bool}
  for +es: {Sm.Sm.read(I.Fields.lve2(fields)) == Done{Sm.Sm{psi, pti, Sm.EstablishmentRequest{}, sfields, sopts}} : Result<&2, &2, B.Err, Sm.Sm>}
  for +ef: {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>}
  for +ex: {Gs.Gsm.validate(cfg, psi, opts, sopts, Up.N4.up(st), St.State.sessions(st), entropy) == Gs.Refuse{cause} : Gs.Check}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == St.State.sessions(st) : Tb.Table(St.Session)}
  & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == St.State.pfcp_seq(st) : U32}
  & ({N.Nas.Ctx.due(ctx2) == False{} : Bool} -> {N.Nas.Count.room(N.Nas.Ctx.dl(ctx2)) == True{} : Bool} -> {N.Nas.Count.room(N.Nas.Count.next(N.Nas.Ctx.dl(ctx2))) == True{} : Bool} -> {Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == [Ng.DlNas{St.Ue.assoc(ue), St.Ue.stream(ue), k, St.Ue.ran_id(ue), N.Nas.Protected.msg(N.Nas.protect(ctx2, N.Ciphered{}, Gs.Gsm.dl_transport(psi, Gs.Gsm.reject(psi, pti, cause))))}] : List<&2, Ng.Act>})

# GHSA-855g-699w-9w28: whichever later step fails, the session belongs to no
# UE any more. While it is being created the UPF does not know it
# (smf.sessions.known) and no entry remains, so no address, TEID or SEID is
# held for it; past Creating a PFCP Session Deletion Request for it goes out,
# its guard started right after it, and its entry, if any, is being deleted
# under that guard, which has not fired yet: it holds its address, TEID and
# SEID only until the UPF answers or the retries run out
# (smf.deletion.retransmitted, smf.deletion.answered). The failures: the UPF refuses the Session
# Establishment; the guard, timer the session's key, expires while it is being
# set up, or while it is being created or modified once its PFCP request has
# gone N1 times again (smf.request.retransmitted); the UPF refuses the Session
# Modification; or the gNB lists the session among those that failed to set
# up, whatever else its response names. When the guard fires while the
# session is being set up, or its Session Modification is refused or goes
# unanswered, all after the Accept went out in the PDU Session Resource Setup
# Request, the first action also tells the UE's gNB to release the session,
# the PDU Session Release Command inside, when the UE holds a NAS context
# (TS 23.502 §4.3.4.2). A setup response that lists the session set up, in
# the last item naming it, with a tunnel that does not read (Gs.Gsm.modify)
# sends its Session Deletion Request too, its guard right after it, and,
# when the UE holds a NAS context, the PDU Session Resource Release Command
# to its gNB with the PDU Session Release Command inside, sealed under the
# context's keys (at which COUNT, nas_sec.downlink_fresh says), or, where the
# step's messages run the context's COUNT out, the UE released instead
# (Gs.Gsm.told_gnb), whatever the items around it do. What its entry is then,
# items after it that modify another session under the same key would decide,
# which no reachable state has (smf.ip_pool.unique) but this law does not
# assume. While the session's UE holds its NAS context but none in force (in
# N2 handover, with no route the handover will keep, or while its renewal's
# Security Mode is pending, TS 33.501 §6.7.2), the last three conjuncts leave
# the release owed in its phase instead of sent (St.Ue.owes; how it is sent,
# smf.handover.release_obligation): when the session's guard fires while
# it is set up, or after N1 retries of its Session Modification; when the UPF
# refuses its Session Modification; and when the last item naming it in the
# gNB's Setup Response has a tunnel that does not read.
law smf.establish.failure_releases:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +pti: U32
  for +accept: Sm.Sm
  for +request: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +oks: Maybe<&2, G.PDUSessionResourceSetupListSURes()>
  for +pre: G.PDUSessionResourceFailedToSetupListSURes()
  for +psi: U32
  for +transfer: B.Bytes()
  for +x: Maybe<&2, List<&2, Fr.Ie>>
  for +post: G.PDUSessionResourceFailedToSetupListSURes()
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +uli: Maybe<&2, G.UserLocationInformation>
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +opre: G.PDUSessionResourceSetupListSURes()
  for +opost: G.PDUSessionResourceSetupListSURes()
  for +fl: Maybe<&2, G.PDUSessionResourceFailedToSetupListSURes()>
  for +ek: {St.Sessions.known(St.State.sessions(st)) == True{} : Bool}
  ({Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)} -> {Pf.Msg.kind(msg) == 51 : U32} -> {St.Sessions.by_seq(Pf.Msg.seq(msg), St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.Session.phase(s) == St.Creating{guard, pti, accept, request} : St.SPhase} -> {Up.N4.accepted(Up.N4.cause(msg)) == False{} : Bool}
    -> {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == None{} : Maybe<&2, St.Session>})
  & (({Tb.Table.get(St.Ue, skey, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>} -> {Tb.Table.get(St.Session, skey, St.State.sessions(st)) == Some{s} : Maybe<&2, St.Session>}
    -> ({St.Session.phase(s) == St.Setting{guard, pti} : St.SPhase} -> {St.Sessions.each(skey, St.SFresh{}, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))) == True{} : Bool} & Up.N4.deleted(skey, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy))) & ({Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>} -> {St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>} -> Gs.Gsm.tells_gnb(ue, ctx, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))))
    & (({St.Session.phase(s) == St.Creating{guard, pti, accept, request} : St.SPhase} -> {U32.is_lt(St.Guard.retries(guard), Up.N4.n1()) == False{} : Bool} -> {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))) == None{} : Maybe<&2, St.Session>})
    & ({St.Session.phase(s) == St.Modifying{guard, request} : St.SPhase} -> {U32.is_lt(St.Guard.retries(guard), Up.N4.n1()) == False{} : Bool} -> {St.Sessions.each(skey, St.SFresh{}, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))) == True{} : Bool} & Up.N4.deleted(skey, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy))) & ({Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>} -> {St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>} -> Gs.Gsm.tells_gnb(ue, ctx, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))))))
  & (({Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)} -> {Pf.Msg.kind(msg) == 53 : U32} -> {St.Sessions.by_seq(Pf.Msg.seq(msg), St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.Session.phase(s) == St.Modifying{guard, request} : St.SPhase} -> {Up.N4.accepted(Up.N4.cause(msg)) == False{} : Bool}
    -> {St.Sessions.each(skey, St.SFresh{}, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == True{} : Bool} & Up.N4.deleted(skey, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) & ({Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>} -> {St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>} -> Gs.Gsm.tells_gnb(ue, ctx, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))))
  & ({St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool} -> {Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 29, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.PDUSessionResourceSetupResponse.view(ies) == Done{GV.PDUSessionResourceSetupResponse.View{amf, ran, oks, Some{List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, pre, G.PDUSessionResourceFailedToSetupItemSURes{psi, transfer, x} <> post)}, diag, uli}} : Result<&2, &2, B.Err, GV.PDUSessionResourceSetupResponse.View>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>} -> {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{ue} : Maybe<&2, St.Ue>} -> {St.Sessions.by_psi(k, psi, St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.Session.phase(s) == St.Setting{guard, pti} : St.SPhase}
    -> {St.Sessions.each(skey, St.SFresh{}, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == True{} : Bool} & Up.N4.deleted(skey, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))
  & ({St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool} -> {Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 29, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.PDUSessionResourceSetupResponse.view(ies) == Done{GV.PDUSessionResourceSetupResponse.View{amf, ran, Some{List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost)}, fl, diag, uli}} : Result<&2, &2, B.Err, GV.PDUSessionResourceSetupResponse.View>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>} -> {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{ue} : Maybe<&2, St.Ue>} -> {Gs.Gsm.named(psi, opost) == False{} : Bool} -> {Gs.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>} -> {St.Sessions.by_psi(k, psi, St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.Session.phase(s) == St.Setting{guard, pti} : St.SPhase}
    -> Up.N4.deleted(skey, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) & ({St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>} -> Gs.Gsm.told_gnb(ue, k, ctx, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))))))
  & ({Tb.Table.get(St.Ue, skey, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>} -> {Tb.Table.get(St.Session, skey, St.State.sessions(st)) == Some{s} : Maybe<&2, St.Session>} -> {Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>} -> {St.Phase.ctx(St.Ue.phase(ue)) == None{} : Maybe<&2, N.Nas.Ctx>} -> {St.Phase.nas(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>}
    -> ({St.Session.phase(s) == St.Setting{guard, pti} : St.SPhase} -> {St.Ue.owes(Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))), St.Session.psi(s)) == True{} : Bool})
    & ({St.Session.phase(s) == St.Modifying{guard, request} : St.SPhase} -> {U32.is_lt(St.Guard.retries(guard), Up.N4.n1()) == False{} : Bool} -> {St.Ue.owes(Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))), St.Session.psi(s)) == True{} : Bool}))
  & ({Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)} -> {Pf.Msg.kind(msg) == 53 : U32} -> {St.Sessions.by_seq(Pf.Msg.seq(msg), St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.Session.phase(s) == St.Modifying{guard, request} : St.SPhase} -> {Up.N4.accepted(Up.N4.cause(msg)) == False{} : Bool} -> {Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>} -> {St.Phase.ctx(St.Ue.phase(ue)) == None{} : Maybe<&2, N.Nas.Ctx>} -> {St.Phase.nas(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>}
    -> {St.Ue.owes(Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))), St.Session.psi(s)) == True{} : Bool})
  & ({St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool} -> {Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 29, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.PDUSessionResourceSetupResponse.view(ies) == Done{GV.PDUSessionResourceSetupResponse.View{amf, ran, Some{List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost)}, fl, diag, uli}} : Result<&2, &2, B.Err, GV.PDUSessionResourceSetupResponse.View>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>} -> {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{ue} : Maybe<&2, St.Ue>} -> {Gs.Gsm.named(psi, opost) == False{} : Bool} -> {Gs.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>} -> {St.Sessions.by_psi(k, psi, St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.Session.phase(s) == St.Setting{guard, pti} : St.SPhase} -> {St.Phase.ctx(St.Ue.phase(ue)) == None{} : Maybe<&2, N.Nas.Ctx>} -> {St.Phase.nas(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>}
    -> {St.Ue.owes(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))), St.Session.psi(s)) == True{} : Bool})

# TS 38.413 §10.4: a PDU Session Resource Setup Response whose setup list names
# a session that it names again, in the same list or in the failed one
# (Gs.Gsm.renamed), is a logical error, the session's outcome unknown, so the
# session is never confirmed, whatever tunnels it gives and whatever else the
# response names: the UPF gets its Session Deletion Request and no Session
# Modification Request for it (N4.modified, where the UPF knows each of the
# UE's other sessions by another identifier), and its gNB the PDU Session
# Resource Release Command with the PDU Session Release Command inside
# (Gs.Gsm.told_gnb), as when its tunnel does not read
# (smf.establish.failure_releases). The failed list's own naming, once or more,
# is smf.establish.failure_releases.
law smf.establish.named_twice:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +oks: G.PDUSessionResourceSetupListSURes()
  for +fails: G.PDUSessionResourceFailedToSetupListSURes()
  for +fl: Maybe<&2, G.PDUSessionResourceFailedToSetupListSURes()>
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +uli: Maybe<&2, G.UserLocationInformation>
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +psi: U32
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +pti: U32
  for +p: U32
  for +t: B.Bytes()
  for +x: Maybe<&2, List<&2, Fr.Ie>>
  for +ek: {St.Sessions.known(St.State.sessions(st)) == True{} : Bool}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 29, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.PDUSessionResourceSetupResponse.view(ies) == Done{GV.PDUSessionResourceSetupResponse.View{amf, ran, Some{oks}, fl, diag, uli}} : Result<&2, &2, B.Err, GV.PDUSessionResourceSetupResponse.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eo: {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{ue} : Maybe<&2, St.Ue>}
  for +er: {Gs.Gsm.renamed(psi, oks, Gs.Gsm.list_or(G.PDUSessionResourceFailedToSetupItemSURes, fl)) == True{} : Bool}
  for +es: {St.Sessions.by_psi(k, psi, St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>}
  for +eh: {St.Session.phase(s) == St.Setting{guard, pti} : St.SPhase}
  Up.N4.deleted(skey, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))
  & ({St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>} -> Gs.Gsm.told_gnb(ue, k, ctx, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))
  & ({Gs.Gsm.seids_apart(k, psi, St.Session.up_seid(s), St.State.sessions(st)) == True{} : Bool} -> {Up.N4.modified(St.Session.up_seid(s), Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == False{} : Bool})
  & {Gs.Gsm.named(psi, []) == False{} : Bool}
  & {Gs.Gsm.named(psi, G.PDUSessionResourceSetupItemSURes{p, t, x} <> oks) == Bool.or(U32.is_eq(p, psi), Gs.Gsm.named(psi, oks)) : Bool}
  & {Gs.Gsm.named_failed(psi, []) == False{} : Bool}
  & {Gs.Gsm.named_failed(psi, G.PDUSessionResourceFailedToSetupItemSURes{p, t, x} <> fails) == Bool.or(U32.is_eq(p, psi), Gs.Gsm.named_failed(psi, fails)) : Bool}
  & {Gs.Gsm.list_or(G.PDUSessionResourceFailedToSetupItemSURes, None{}) == [] : G.PDUSessionResourceFailedToSetupListSURes()}
  & {Gs.Gsm.list_or(G.PDUSessionResourceFailedToSetupItemSURes, Some{fails}) == fails : G.PDUSessionResourceFailedToSetupListSURes()}

# What the release messages are, so that the laws naming them
# (smf.establish.failure_releases, amf.path_switch.stored_capabilities,
# amf.handover.notify_releases) keep their meaning: the PDU Session Resource
# Release Command to a UE's gNB (Gs.Gsm.n2_release), and the PDU Session
# Release Commands in DL NAS Transport for the sessions a handover releases
# (Gs.Gsm.releases). Each holds PDU Session Release Command #26 sealed under
# the downlink COUNT of the context given, and leaves the context with the
# next COUNT: none for no session, the first session's under the context's
# COUNT and the rest's from the next, the context they leave last. A COUNT
# with no room (N.Nas.Count.room: the last, 2^24 - 1, or one outside the 24
# bits) seals nothing: the releases skip it, and the Release Command to the
# gNB becomes the UE's release (Ng.Out.spent), in front of what the step
# sealed when the context it leaves has no room left.
law smf.releases.sent:
  for +key: U32
  for +assoc: U32
  for +stream: U32
  for +ran: B.Bytes()
  for +p: U32
  for +more: List<&2, U32>
  for +ctx: N.Nas.Ctx
  for +keys: N.Nas.Keys
  for +dl: N.Nas.Count
  for +ul: Maybe<&2, N.Nas.Count>
  for +ue: St.Ue
  {Gs.Gsm.releases(key, assoc, stream, ran, [], ctx) == (ctx, []) : Sigma<&2, &2, N.Nas.Ctx, _ => List<&2, Ng.Act>>}
  & ({N.Nas.Count.room(dl) == True{} : Bool} -> {Gs.Gsm.releases(key, assoc, stream, ran, p <> more, N.Ctx{keys, dl, ul}) == (Gs.Gsm.Told.ctx(Gs.Gsm.releases(key, assoc, stream, ran, more, N.Ctx{keys, N.Nas.Count.next(dl), ul})), Ng.DlNas{assoc, stream, key, ran, N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), dl, Gs.Gsm.dl_transport(p, Gs.Gsm.release_command(p)))} <> Gs.Gsm.Told.acts(Gs.Gsm.releases(key, assoc, stream, ran, more, N.Ctx{keys, N.Nas.Count.next(dl), ul}))) : Sigma<&2, &2, N.Nas.Ctx, _ => List<&2, Ng.Act>>})
  & ({N.Nas.Count.room(dl) == False{} : Bool} -> {Gs.Gsm.releases(key, assoc, stream, ran, p <> more, N.Ctx{keys, dl, ul}) == Gs.Gsm.releases(key, assoc, stream, ran, more, N.Ctx{keys, dl, ul}) : Sigma<&2, &2, N.Nas.Ctx, _ => List<&2, Ng.Act>>})
  & ({N.Nas.Count.room(dl) == True{} : Bool} -> {N.Nas.Count.room(N.Nas.Count.next(dl)) == True{} : Bool} -> {Gs.Gsm.n2_release(key, ue, N.Ctx{keys, dl, ul}, p) == (St.Rephase{key, St.Phase.with_ctx(St.Ue.phase(ue), N.Ctx{keys, N.Nas.Count.next(dl), ul}), None{}}, [Ng.PduRelease{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), p, N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), dl, Gs.Gsm.dl_transport(p, Gs.Gsm.release_command(p)))}]) : Ng.GOut()})
  & ({N.Nas.Count.room(dl) == True{} : Bool} -> {N.Nas.Count.room(N.Nas.Count.next(dl)) == False{} : Bool} -> {Gs.Gsm.n2_release(key, ue, N.Ctx{keys, dl, ul}, p) == (St.Rephase{key, St.Releasing{St.Guard{0}}, None{}}, [Ng.Release{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{key}, key, Ng.Ue.guard_ms()}, Ng.PduRelease{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), p, N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), dl, Gs.Gsm.dl_transport(p, Gs.Gsm.release_command(p)))}]) : Ng.GOut()})
  & ({N.Nas.Count.room(dl) == False{} : Bool} -> {Gs.Gsm.n2_release(key, ue, N.Ctx{keys, dl, ul}, p) == (St.Rephase{key, St.Releasing{St.Guard{0}}, None{}}, [Ng.Release{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{key}, key, Ng.Ue.guard_ms()}]) : Ng.GOut()})
  & {Ng.Act.render(Ng.PduRelease{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), p, N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), dl, Gs.Gsm.dl_transport(p, Gs.Gsm.release_command(p)))}) == Ng.Act.render(Ng.UeSend{St.Ue.assoc(ue), St.Ue.stream(ue), key, Ng.Ngap.pdu_release(key, St.Ue.ran_id(ue), p, N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), dl, Gs.Gsm.dl_transport(p, Gs.Gsm.release_command(p))), Ng.Ngap.misc(G.CauseMisc.unspecified()))}) : F.Action}

# TS 38.413 §8.2.2.2: the gNB's PDU Session Resource Release Response answers
# a Command whose sessions the step that sent it already deleted at the UPF.
# Whatever it names and whoever sends it, it changes no state.
law smf.release_response.keeps_state:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 28, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State}

# TS 29.244 §6.4: a Session Establishment or Modification Request still
# unanswered when the session's guard fires, before it has gone N1 times
# again, goes again unchanged, its sequence number included, under the guard
# started again; the session stays, its guard counting one more
# retransmission (smf.establish.failure_releases says what the next expiry does).
law smf.request.retransmitted:
  for +st: St.State
  for +entropy: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +pti: U32
  for +accept: Sm.Sm
  for +request: B.Bytes()
  for +et: {Tb.Table.get(St.Ue, skey, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +es: {Tb.Table.get(St.Session, skey, St.State.sessions(st)) == Some{s} : Maybe<&2, St.Session>}
  for +er: {U32.is_lt(St.Guard.retries(guard), Up.N4.n1()) == True{} : Bool}
  ({St.Session.phase(s) == St.Creating{guard, pti, accept, request} : St.SPhase} -> {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))) == Some{St.Session.with_var(s, St.SVar{St.Session.up_seid(s), St.Session.seq(s), St.Creating{St.Guard{U32.add(St.Guard.retries(guard), 1)}, pti, accept, request}})} : Maybe<&2, St.Session>} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)) == [Ng.Pfcp{Some{St.Session.ue(s)}, request}, Ng.TimerStart{Some{St.Session.ue(s)}, skey, Up.N4.t1_ms()}] : List<&2, Ng.Act>})
  & ({St.Session.phase(s) == St.Modifying{guard, request} : St.SPhase} -> {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))) == Some{St.Session.with_var(s, St.SVar{St.Session.up_seid(s), St.Session.seq(s), St.Modifying{St.Guard{U32.add(St.Guard.retries(guard), 1)}, request}})} : Maybe<&2, St.Session>} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)) == [Ng.Pfcp{Some{St.Session.ue(s)}, request}, Ng.TimerStart{Some{St.Session.ue(s)}, skey, Up.N4.t1_ms()}] : List<&2, Ng.Act>})

# TS 29.244 §6.4: a session being deleted whose guard fires before its
# Session Deletion Request has gone N1 times again sends the request again
# unchanged, its sequence number included, under its guard started again,
# tagged with no UE, as its UE may be gone; the row stays, its guard counting
# one more retransmission. At the next expiry the deletion is given up: the
# row goes, freeing its address, TEID and SEID, and its guard is stopped.
# Every Session Deletion Request leaves its session being deleted under it
# (Up.N4.deletions) until the UPF answers (smf.deletion.answered).
law smf.deletion.retransmitted:
  for +st: St.State
  for +entropy: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +request: B.Bytes()
  for +et: {Tb.Table.get(St.Ue, skey, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +es: {Tb.Table.get(St.Session, skey, St.State.sessions(st)) == Some{s} : Maybe<&2, St.Session>}
  for +ep: {St.Session.phase(s) == St.Deleting{guard, request} : St.SPhase}
  ({U32.is_lt(St.Guard.retries(guard), Up.N4.n1()) == True{} : Bool} -> {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))) == Some{St.Session.with_var(s, St.SVar{St.Session.up_seid(s), St.Session.seq(s), St.Deleting{St.Guard{U32.add(St.Guard.retries(guard), 1)}, request}})} : Maybe<&2, St.Session>} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)) == [Ng.Pfcp{None{}, request}, Ng.TimerStart{None{}, skey, Up.N4.t1_ms()}] : List<&2, Ng.Act>})
  & ({U32.is_lt(St.Guard.retries(guard), Up.N4.n1()) == False{} : Bool} -> {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{skey}, entropy)))) == None{} : Maybe<&2, St.Session>} & {Ng.Acts.stops(skey, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{skey}, entropy))) == True{} : Bool})

# A Session Deletion Response with the sequence number of a session being
# deleted ends the deletion: the row goes, freeing its address, TEID and SEID,
# and its guard is stopped.
law smf.deletion.answered:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +request: B.Bytes()
  for +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}
  for +ek: {Pf.Msg.kind(msg) == 55 : U32}
  for +es: {St.Sessions.by_seq(Pf.Msg.seq(msg), St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>}
  for +ep: {St.Session.phase(s) == St.Deleting{guard, request} : St.SPhase}
  {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == None{} : Maybe<&2, St.Session>} & {Ng.Acts.stops(skey, Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool}

# A session being deleted stays as it is until its guard fires or the UPF
# answers its Session Deletion Request (smf.deletion.retransmitted,
# smf.deletion.answered): no other step changes or forgets its row, so no
# other session is given its address, TEID or SEID while the UPF may still
# hold them, nor starts or stops its guard, so one of the two comes within
# T1. It holds in every state where no two sessions share a key or an
# identity (smf.ip_pool.unique) and the session's key is neither a context's,
# nor the one a new context takes, nor the PFCP association's timer: those
# are odd (state.ids.free; a new context's by St.Ues.free_key) or 0, a
# session's even and not 0 (state.ids.free).
law smf.deletion.held:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +request: B.Bytes()
  for +eu: {St.Sessions.unique(St.State.sessions(st)) == True{} : Bool}
  for +en: {Tb.Table.get(St.Ue, skey, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +ef: {St.Maybe.same_u32(St.State.fresh(st), Some{skey}) == False{} : Bool}
  for +ez: {U32.is_eq(skey, St.N4.timer()) == False{} : Bool}
  for +es: {Tb.Table.get(St.Session, skey, St.State.sessions(st)) == Some{s} : Maybe<&2, St.Session>}
  for +ep: {St.Session.phase(s) == St.Deleting{guard, request} : St.SPhase}
  for et: {ev == F.TimerFired{skey} : F.Evt} -> Empty
  for ea: @len:U32 -> @bytes:B.Bytes() -> @msg:Pf.Msg -> @rest:B.Bytes() -> {ev == F.PfcpData{len, bytes} : F.Evt} -> {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)} -> {Pf.Msg.kind(msg) == 55 : U32} -> {St.Sessions.by_seq(Pf.Msg.seq(msg), St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> Empty
  {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == Some{s} : Maybe<&2, St.Session>} & {Ng.Acts.touches(skey, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == False{} : Bool}

# Whatever starts deleting a session (its release, its UE's, an eviction, an
# association going down or its NG Setup, a failure: Up.N4.deletions) leaves it being deleted
# under a guard that has not fired, sends its Session Deletion Request and
# leaves its guard running for T1: with smf.deletion.held,
# smf.deletion.retransmitted and smf.deletion.answered, the row goes within
# (N1 + 1) x T1. It holds in every state where the session's key is neither a
# context's, nor the one a new context takes, nor the PFCP association's
# timer, as smf.deletion.held.
law smf.deletion.armed:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +request: B.Bytes()
  for +en: {Tb.Table.get(St.Ue, skey, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +ef: {St.Maybe.same_u32(St.State.fresh(st), Some{skey}) == False{} : Bool}
  for +ez: {U32.is_eq(skey, St.N4.timer()) == False{} : Bool}
  for +eh: {St.Sessions.each(skey, St.SLive{}, St.State.sessions(st)) == True{} : Bool}
  for +es: {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == Some{s} : Maybe<&2, St.Session>}
  for +ep: {St.Session.phase(s) == St.Deleting{guard, request} : St.SPhase}
  {guard == St.Guard{0} : St.Guard} & ({Ng.Acts.sends(request, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool} & {Ng.Acts.runs(skey, Up.N4.t1_ms(), Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool})

# The UPF knows every session past Creating, by the UP SEID it answered with,
# and none being created, in the initial state and after every step.
law smf.sessions.known:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +e: {St.Sessions.known(St.State.sessions(st)) == True{} : Bool}
  {St.Sessions.known(St.State.sessions(St.State.initial())) == True{} : Bool}
  & {St.Sessions.known(St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# The N4 association (TS 23.007 §19A, TS 23.527 §4.2-4.3, TS 29.244 §6.2.2, §6.2.6)
# ---------------------------------------------------------------------------------
# A UPF that restarted, dropped its association without restarting, or takes an
# association set up anew holds none of the sessions of the one before. The
# association is asked for again in the first two cases; once the UPF takes one,
# every session of the last is given up, one at each expiry of timer 0, and the
# association is up after the last.

# No Heartbeat Request or Response and no Association Setup or Update Response,
# whoever sent it and whatever it holds, changes a session or a context: what
# ends sessions is their turn (smf.upf.sessions_lost).
law smf.upf.node_keeps:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}
  for +ek: {Bool.or(U32.is_eq(Pf.Msg.kind(msg), 1), Bool.or(U32.is_eq(Pf.Msg.kind(msg), 2), Bool.or(U32.is_eq(Pf.Msg.kind(msg), 6), U32.is_eq(Pf.Msg.kind(msg), 8)))) == True{} : Bool}
  {St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == St.State.sessions(st) : Tb.Table(St.Session)} & {St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == St.State.ues(st) : Tb.Table(St.Ue)}

# A datagram at the UPF's address may be anyone's, and what tells the UPF's own is
# the sequence number of a request of ours, which the answer carries (TS 29.244
# §6.4) and which starts at random (smf.upf.first_number). One that reads as no PFCP
# message, or that is not the answer, by its type and its number, to the request
# the association or a session waits on (Up.N4.awaits), leaves the whole state as
# it was: no session, context or association changes, no timer is started or
# stopped, and no sequence number is spent, so nobody else has ours advance. The
# step sends at most the Heartbeat Response (Up.N4.mute).
law smf.upf.unasked:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +bad: B.Err
  ({Pf.Msg.read(bytes) == Fail{bad} : B.Read(Pf.Msg)} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)) == st : St.State} & {Up.N4.mute(Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool})
  & ({Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)} -> {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)) == st : St.State} & {Up.N4.mute(Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool})

# The answer to a session's request finds the session that waits on it: the first
# of those waiting whose request's number has the same low 24 bits, which are all
# a message carries (TS 29.244 §7.2.2). A session that waits on nothing is passed
# over, whatever number it was last asked under, so the count may go round.
law smf.upf.answer_found:
  for +n: U32
  for +k: U32
  for +s: St.Session
  for +more: Tb.Table(St.Session)
  for +guard: St.Guard
  for +pti: U32
  for +accept: Sm.Sm
  for +request: B.Bytes()
  {St.Sessions.by_seq(n, []) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>}
  & (Either<&2, &2, {St.Session.phase(s) == St.Creating{guard, pti, accept, request} : St.SPhase}, Either<&2, &2, {St.Session.phase(s) == St.Modifying{guard, request} : St.SPhase}, Either<&2, &2, {St.Session.phase(s) == St.Repointing{guard, request} : St.SPhase}, {St.Session.phase(s) == St.Deleting{guard, request} : St.SPhase}>>> -> {U32.and(16777215, St.Session.seq(s)) == n : U32} -> {St.Sessions.by_seq(n, (k, s) <> more) == Some{(k, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>})
  & (Either<&2, &2, {U32.is_eq(U32.and(16777215, St.Session.seq(s)), n) == False{} : Bool}, Either<&2, &2, {St.Session.phase(s) == St.Setting{guard, pti} : St.SPhase}, {St.Session.phase(s) == St.Active{} : St.SPhase}>> -> {St.Sessions.by_seq(n, (k, s) <> more) == St.Sessions.by_seq(n, more) : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>})

# The first PFCP sequence number is 24 bits of Config's entropy, its fifth to
# seventh octets: they are those of the Association Setup Request, which is waited
# on under that number, and the next request takes the number after it.
law smf.upf.first_number:
  for +st: St.State
  for +len: U32
  for +tlvs: List<&2, T.Tlv>
  for +a: U32
  for +b: U32
  for +c: U32
  for +d: U32
  for +x: U32
  for +y: U32
  for +z: U32
  for +more: B.Bytes()
  for +ec: {St.Cfg.complete(tlvs) == True{} : Bool}
  for +eb: {B.all_bytes([x, y, z]) == True{} : Bool}
  Sigma<&2, &2, B.Bytes(), ies => Sigma<&2, &2, U32, l1 => Sigma<&2, &2, U32, l0 => {Ke.Kernel.actions(Ke.Kernel.step(st, F.Config{len, tlvs}, a <> b <> c <> d <> x <> y <> z <> more)) == [Ng.Pfcp{None{}, 32 <> 5 <> l1 <> l0 <> x <> y <> z <> 0 <> ies}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}, Ng.Note{F.Info{}, "Config: loaded; PFCP association requested"}] : List<&2, Ng.Act>}>>>
  & {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.Config{len, tlvs}, a <> b <> c <> d <> x <> y <> z <> more)))) == St.Waiting{St.Setup{}, Up.N4.assoc_setup(St.Cfg.of(tlvs), [a, b, c, d], B.cat8(z, B.cat8(y, B.cat8(x, 0)))), B.cat8(z, B.cat8(y, B.cat8(x, 0))), 0} : St.Link}
  & {B.write_u24(B.cat8(z, B.cat8(y, B.cat8(x, 0))), []) == [x, y, z] : B.Bytes()}
  & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.Config{len, tlvs}, a <> b <> c <> d <> x <> y <> z <> more))) == U32.add(B.cat8(z, B.cat8(y, B.cat8(x, 0))), 1) : U32}

# TS 23.007 §19A: a Heartbeat Request is answered at any time, whatever the
# association is at, but one with no Recovery Time Stamp that reads, or with one
# smaller than the one known, which is discarded. It changes nothing in either
# case, a larger stamp included: no request of ours is tied to it, so it proves
# nothing of who sent it, and the UPF's answer to our next one says the same.
law smf.upf.heartbeat_heard:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +t: T.Tlv
  for +bad: B.Err
  for +v: U32
  for +h: U32
  for +request: B.Bytes()
  for +q: U32
  for +resent: U32
  for +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}
  for +ek: {Pf.Msg.kind(msg) == 1 : U32}
  ({T.Tlvs.find(96, Pf.Msg.ies(msg)) == None{} : Maybe<&2, T.Tlv>} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : Ng.Step()})
  & ({T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>} -> {Pf.Word.read(T.Tlv.body(t)) == Fail{bad} : Result<&2, &2, B.Err, U32>} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : Ng.Step()})
  & ({T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>} -> {Pf.Word.read(T.Tlv.body(t)) == Done{v} : Result<&2, &2, B.Err, U32>} ->
    (Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Up{h} : St.Link}, Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{Some{h}}, request, q, resent} : St.Link}, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Probe{h}, request, q, resent} : St.Link}>> -> {U32.cmp(v, h) == LT{} : Cmp} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : Ng.Step()})
    & (Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Up{h} : St.Link}, Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{Some{h}}, request, q, resent} : St.Link}, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Probe{h}, request, q, resent} : St.Link}>> -> {U32.cmp(v, h) == EQ{} : Cmp} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Pfcp{None{}, Up.N4.heartbeat(2, St.N4.recovery(St.State.n4(st)), Pf.Msg.seq(msg))}]) : Ng.Step()})
    & (Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Up{h} : St.Link}, Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{Some{h}}, request, q, resent} : St.Link}, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Probe{h}, request, q, resent} : St.Link}>> -> {U32.cmp(v, h) == GT{} : Cmp} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Pfcp{None{}, Up.N4.heartbeat(2, St.N4.recovery(St.State.n4(st)), Pf.Msg.seq(msg))}]) : Ng.Step()})
    & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{None{}}, request, q, resent} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Pfcp{None{}, Up.N4.heartbeat(2, St.N4.recovery(St.State.n4(st)), Pf.Msg.seq(msg))}]) : Ng.Step()})
    & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Setup{}, request, q, resent} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Pfcp{None{}, Up.N4.heartbeat(2, St.N4.recovery(St.State.n4(st)), Pf.Msg.seq(msg))}]) : Ng.Step()})
    & ({St.N4.link(St.State.n4(st)) == St.Clearing{} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Pfcp{None{}, Up.N4.heartbeat(2, St.N4.recovery(St.State.n4(st)), Pf.Msg.seq(msg))}]) : Ng.Step()})
    & ({St.N4.link(St.State.n4(st)) == St.Idle{} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Pfcp{None{}, Up.N4.heartbeat(2, St.N4.recovery(St.State.n4(st)), Pf.Msg.seq(msg))}]) : Ng.Step()})
    & ({St.N4.link(St.State.n4(st)) == St.Paused{} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Pfcp{None{}, Up.N4.heartbeat(2, St.N4.recovery(St.State.n4(st)), Pf.Msg.seq(msg))}]) : Ng.Step()}))

# §19A: only the answer to the Heartbeat Request outstanding, by its sequence
# number (the low 24 bits of ours), says what the UPF's stamp is: the first
# brings the association up with it; an unchanged stamp verifies the association
# with an Association Update Request (TS 29.244 §7.4.4.3), spending the next
# sequence number, because a peer that dropped the association without
# restarting still answers Heartbeat Requests with the same stamp; a larger one
# means the UPF restarted and asks for the association again, spending a number;
# a smaller one, or none that reads, is discarded, the request still
# outstanding. Any other Heartbeat Response does nothing at all.
law smf.upf.heartbeat_answered:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +known: Maybe<&2, U32>
  for +t: T.Tlv
  for +bad: B.Err
  for +v: U32
  for +h: U32
  for +request: B.Bytes()
  for +q: U32
  for +resent: U32
  for +cfg: St.Cfg
  for +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}
  for +ek: {Pf.Msg.kind(msg) == 2 : U32}
  ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{known}, request, q, resent} : St.Link} -> {U32.is_eq(U32.and(16777215, q), Pf.Msg.seq(msg)) == False{} : Bool} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, []) : Ng.Step()})
  & ({St.N4.link(St.State.n4(st)) == St.Up{h} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, []) : Ng.Step()})
  & ({St.N4.link(St.State.n4(st)) == St.Clearing{} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, []) : Ng.Step()})
  & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Setup{}, request, q, resent} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, []) : Ng.Step()})
  & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Probe{h}, request, q, resent} : St.Link} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, []) : Ng.Step()})
  & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{known}, request, q, resent} : St.Link} -> {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32} -> {T.Tlvs.find(96, Pf.Msg.ies(msg)) == None{} : Maybe<&2, T.Tlv>} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : Ng.Step()})
  & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{known}, request, q, resent} : St.Link} -> {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32} -> {T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>} -> {Pf.Word.read(T.Tlv.body(t)) == Fail{bad} : Result<&2, &2, B.Err, U32>} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : Ng.Step()})
  & ({U32.and(16777215, q) == Pf.Msg.seq(msg) : U32} -> {T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>} -> {Pf.Word.read(T.Tlv.body(t)) == Done{v} : Result<&2, &2, B.Err, U32>} ->
    ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{None{}}, request, q, resent} : St.Link} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Up{v} : St.Link} & {Ng.Acts.runs(0, Up.N4.heartbeat_ms(), Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool})
    & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{Some{h}}, request, q, resent} : St.Link} -> {U32.cmp(v, h) == EQ{} : Cmp} -> {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Waiting{St.Probe{v}, Up.N4.assoc_update(cfg, St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)) == [Ng.Pfcp{None{}, Up.N4.assoc_update(cfg, St.State.pfcp_seq(st))}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})
    & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{Some{h}}, request, q, resent} : St.Link} -> {U32.cmp(v, h) == LT{} : Cmp} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : Ng.Step()})
    & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{Some{h}}, request, q, resent} : St.Link} -> {U32.cmp(v, h) == GT{} : Cmp} -> {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Waiting{St.Setup{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ng.Acts.sends(Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32}))

# The other new requests of the association, sent when timer 0 fires: the next
# Heartbeat Request, 5 s after the last confirmation; the Association Setup
# Request asked for again after a pause, and the one for an association lost,
# its Heartbeat Request unanswered N1 times (TS 29.244 §6.4). Each takes the
# next sequence number and spends it, as those of smf.upf.first_number,
# smf.upf.heartbeat_answered, smf.upf.probe_answered, smf.upf.association_taken
# and smf.upf.sessions_lost do, so the answer to one is none to the next.
law smf.upf.timer_requests:
  for +st: St.State
  for +entropy: B.Bytes()
  for +h: U32
  for +known: Maybe<&2, U32>
  for +request: B.Bytes()
  for +q: U32
  for +resent: U32
  for +cfg: St.Cfg
  for +et: {Tb.Table.get(St.Ue, 0, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +ez: {Tb.Table.get(St.Session, 0, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>}
  ({St.N4.link(St.State.n4(st)) == St.Up{h} : St.Link} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == St.Waiting{St.Heartbeat{Some{h}}, Up.N4.heartbeat(1, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == [Ng.Pfcp{None{}, Up.N4.heartbeat(1, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st))}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})
  & ({St.N4.link(St.State.n4(st)) == St.Paused{} : St.Link} -> {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == St.Waiting{St.Setup{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == [Ng.Pfcp{None{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st))}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})
  & ({St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{known}, request, q, resent} : St.Link} -> {U32.is_lt(resent, Up.N4.n1()) == False{} : Bool} -> {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == St.Waiting{St.Setup{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == [Ng.Pfcp{None{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st))}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}, Ng.Note{F.Warn{}, "PFCP: no Heartbeat Response; association with the UPF lost"}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})

# TS 29.244 §7.4.4.4: only the answer to the Association Update Request
# outstanding, by its sequence number, settles it: Cause 1 confirms the
# association; Cause 72 says the UPF holds no association and asks for one
# again, spending the next sequence number and leaving sessions and contexts
# for Clearing; a missing Cause is discarded; any other Cause logs a warning
# and keeps the association. While unanswered it is retransmitted unchanged
# T1 apart up to N1 times, then asks for the association again.
law smf.upf.probe_answered:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +h: U32
  for +c: U32
  for +request: B.Bytes()
  for +q: U32
  for +resent: U32
  for +cfg: St.Cfg
  for +et: {Tb.Table.get(St.Ue, 0, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +ez: {Tb.Table.get(St.Session, 0, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>}
  for +el: {St.N4.link(St.State.n4(st)) == St.Waiting{St.Probe{h}, request, q, resent} : St.Link}
  ({Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)} -> {Pf.Msg.kind(msg) == 8 : U32} ->
    ({U32.is_eq(U32.and(16777215, q), Pf.Msg.seq(msg)) == False{} : Bool} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, []) : Ng.Step()})
    & ({U32.and(16777215, q) == Pf.Msg.seq(msg) : U32} ->
      ({Up.N4.cause(msg) == Some{1} : Maybe<&2, U32>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Up{h} : St.Link} & {Ng.Acts.runs(0, Up.N4.heartbeat_ms(), Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool})
      & ({Up.N4.cause(msg) == Some{72} : Maybe<&2, U32>} -> {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Waiting{St.Setup{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ng.Acts.sends(Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})
      & ({Up.N4.cause(msg) == None{} : Maybe<&2, U32>} -> {Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [Ng.Note{F.Warn{}, "PFCP: Association Update Response without Cause; discarded"}]) : Ng.Step()})
      & ({Up.N4.cause(msg) == Some{c} : Maybe<&2, U32>} -> {Up.N4.accepted(Some{c}) == False{} : Bool} -> {Up.N4.none_there(Some{c}) == False{} : Bool} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Up{h} : St.Link} & {Ng.Acts.runs(0, Up.N4.heartbeat_ms(), Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool})))
  & ({U32.is_lt(resent, Up.N4.n1()) == True{} : Bool} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == St.Waiting{St.Probe{h}, request, q, U32.add(resent, 1)} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == [Ng.Pfcp{None{}, request}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy))) == St.State.pfcp_seq(st) : U32})
  & ({U32.is_lt(resent, Up.N4.n1()) == False{} : Bool} -> {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == St.Waiting{St.Setup{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == [Ng.Pfcp{None{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st))}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}, Ng.Note{F.Warn{}, "PFCP: no Association Update Response; association with the UPF lost"}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})

# TS 29.244 §8.2.1, Table 8.2.1-1: cause 72, No established PFCP Association, in
# the answer to a session request outstanding says that the UPF restarted
# unnoticed: on every link with an association set up, whether a Heartbeat Request
# is out, the sessions of the last one are given up or it is up and idle, the
# association is asked for again, whatever else the refusal does.
# No session holds key 0, the timer's (state.ids.free).
law smf.upf.unassociated:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +guard: St.Guard
  for +pti: U32
  for +accept: Sm.Sm
  for +request: B.Bytes()
  for +h: U32
  for +known: Maybe<&2, U32>
  for +beat: B.Bytes()
  for +q: U32
  for +resent: U32
  for +cfg: St.Cfg
  for +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}
  for +ec: {Up.N4.cause(msg) == Some{72} : Maybe<&2, U32>}
  for +eu: Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Up{h} : St.Link}, Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Heartbeat{known}, beat, q, resent} : St.Link}, Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Probe{h}, beat, q, resent} : St.Link}, {St.N4.link(St.State.n4(st)) == St.Clearing{} : St.Link}>>>
  for +eg: {St.State.config(st) == Some{cfg} : Maybe<&2, St.Cfg>}
  for +ez: {Tb.Table.get(St.Session, 0, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>}
  for +es: {St.Sessions.by_seq(Pf.Msg.seq(msg), St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>}
  for +ep: Either<&2, &2, Sigma<&2, &2, {Pf.Msg.kind(msg) == 51 : U32}, _ => {St.Session.phase(s) == St.Creating{guard, pti, accept, request} : St.SPhase}>, Either<&2, &2, Sigma<&2, &2, {Pf.Msg.kind(msg) == 55 : U32}, _ => {St.Session.phase(s) == St.Deleting{guard, request} : St.SPhase}>, Sigma<&2, &2, {Pf.Msg.kind(msg) == 53 : U32}, _ => Either<&2, &2, {St.Session.phase(s) == St.Modifying{guard, request} : St.SPhase}, {St.Session.phase(s) == St.Repointing{guard, request} : St.SPhase}>>>>
  {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Waiting{St.Setup{}, Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), U32.add(St.State.pfcp_seq(st), 1)), U32.add(St.State.pfcp_seq(st), 1), 0} : St.Link}
  & {Ng.Acts.sends(Up.N4.assoc_setup(cfg, St.N4.recovery(St.State.n4(st)), U32.add(St.State.pfcp_seq(st), 1)), Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool}
  & {Ng.Acts.runs(0, Up.N4.t1_ms(), Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool}

# TS 29.244 §6.2.6.2.2: an association the UPF takes while no session belongs to
# a UE is up, and its first Heartbeat Request goes, spending its sequence number.
# With one, nothing is sent to anyone and the first has its turn in 2 ms.
law smf.upf.association_taken:
  for +st: St.State
  for +entropy: B.Bytes()
  for +len: U32
  for +bytes: B.Bytes()
  for +msg: Pf.Msg
  for +rest: B.Bytes()
  for +request: B.Bytes()
  for +q: U32
  for +resent: U32
  for +found: Sigma<&2, &2, U32, _ => St.Session>
  for +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}
  for +ek: {Pf.Msg.kind(msg) == 6 : U32}
  for +ec: {Up.N4.accepted(Up.N4.cause(msg)) == True{} : Bool}
  for +el: {St.N4.link(St.State.n4(st)) == St.Waiting{St.Setup{}, request, q, resent} : St.Link}
  for +eq: {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32}
  ({St.Sessions.living(St.State.sessions(st)) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Waiting{St.Heartbeat{None{}}, Up.N4.heartbeat(1, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)) == [Ng.Pfcp{None{}, Up.N4.heartbeat(1, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st))}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}, Ng.Note{F.Info{}, "PFCP: association with the UPF up"}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})
  & ({St.Sessions.living(St.State.sessions(st)) == Some{found} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == St.Clearing{} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.PfcpData{len, bytes}, entropy)) == [Ng.TimerStart{None{}, 0, 2}] : List<&2, Ng.Act>})

# TS 29.244 §6.2.6.2.2, TS 23.527 §4.3: timer 0 firing while the sessions of the
# last association are given up gives up the first session that belongs to a UE,
# and no other: the session is being deleted, its Session Deletion Request sent,
# or gone if the UPF never knew it, and every other session is as it was.
# - Its UE, registered or wherever it was, is told: PDU Session Release Command
#   through its gNB if the Accept went out, Establishment Reject #38 if not; it is
#   owed the release where no NAS message can go to it yet; and in a Path Switch
#   the session is refused, which with none left to wait for and none switched is
#   Path Switch Request Failure and the UE's release (TS 38.413 §8.4.4.3).
# - The step's actions are at most ten, and one more for each session that Path
#   Switch had refused already, however many sessions there are.
# - The next turn comes in 2 ms; after the last, the association is up and its
#   first Heartbeat Request goes, spending its sequence number.
# No context and no session holds key 0, the timer's (state.ids.free), and no two
# sessions share a key (smf.ip_pool.unique).
law smf.upf.sessions_lost:
  for +st: St.State
  for +entropy: B.Bytes()
  for +skey: U32
  for +s: St.Session
  for +j: U32
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +keys: N.Nas.Keys
  for +dl: N.Nas.Count
  for +ul: Maybe<&2, N.Nas.Count>
  for +nh: St.Nh
  for +released: List<&2, U32>
  for +guard: St.Guard
  for +pti: U32
  for +accept: Sm.Sm
  for +request: B.Bytes()
  for +et: {Tb.Table.get(St.Ue, 0, St.State.ues(st)) == None{} : Maybe<&2, St.Ue>}
  for +ez: {Tb.Table.get(St.Session, 0, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>}
  for +el: {St.N4.link(St.State.n4(st)) == St.Clearing{} : St.Link}
  ({St.Sessions.living(St.State.sessions(st)) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} -> {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == St.Waiting{St.Heartbeat{None{}}, Up.N4.heartbeat(1, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st)), St.State.pfcp_seq(st), 0} : St.Link} & {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == [Ng.Pfcp{None{}, Up.N4.heartbeat(1, St.N4.recovery(St.State.n4(st)), St.State.pfcp_seq(st))}, Ng.TimerStart{None{}, 0, Up.N4.t1_ms()}, Ng.Note{F.Info{}, "PFCP: association with the UPF up"}] : List<&2, Ng.Act>} & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy))) == U32.add(St.State.pfcp_seq(st), 1) : U32})
  & ({St.Sessions.living(St.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => St.Session>>} ->
    {St.N4.link(St.State.n4(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == St.Clearing{} : St.Link}
    & {Ng.Acts.runs(0, 2, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy))) == True{} : Bool}
    & {St.Sessions.each(skey, St.SFresh{}, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == True{} : Bool}
    & ({U32.is_eq(skey, j) == False{} : Bool} -> {Tb.Table.get(St.Session, j, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == Tb.Table.get(St.Session, j, St.State.sessions(st)) : Maybe<&2, St.Session>})
    & ({St.Session.known(s) == False{} : Bool} -> {Tb.Table.get(St.Session, skey, St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == None{} : Maybe<&2, St.Session>})
    & ({St.Session.known(s) == True{} : Bool} -> Up.N4.deleted(skey, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy))))
    & ({St.Sessions.unique(St.State.sessions(st)) == True{} : Bool} -> {Nat.is_le(List.length(&2, Ng.Act, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy))), Nat.add(10n, List.length(&2, U32, St.Ue.refused(Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(st)))))) == True{} : Bool})
    & ({Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>} ->
      ({St.SPhase.created(St.Session.phase(s)) == True{} : Bool} -> {St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>} -> {Gs.Gsm.settles(St.Ue.phase(ue)) == True{} : Bool} -> Gs.Gsm.tells_gnb(ue, ctx, s, Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy))))
      & ({St.SPhase.created(St.Session.phase(s)) == True{} : Bool} -> {St.Phase.ctx(St.Ue.phase(ue)) == None{} : Maybe<&2, N.Nas.Ctx>} -> {St.Phase.nas(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>} -> {St.Ue.owes(Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))), St.Session.psi(s)) == True{} : Bool})
      & ({St.Session.phase(s) == St.Creating{guard, pti, accept, request} : St.SPhase} -> {St.Phase.ctx(St.Ue.phase(ue)) == Some{N.Ctx{keys, dl, ul}} : Maybe<&2, N.Nas.Ctx>} -> {N.Nas.Count.room(dl) == True{} : Bool} -> Sigma<&2, &2, List<&2, Ng.Act>, pre => Sigma<&2, &2, List<&2, Ng.Act>, post => {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == List.append(&2, Ng.Act, pre, Ng.DlNas{St.Ue.assoc(ue), St.Ue.stream(ue), St.Session.ue(s), St.Ue.ran_id(ue), N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), dl, Gs.Gsm.dl_transport(St.Session.psi(s), Gs.Gsm.reject(St.Session.psi(s), pti, 38)))} <> post) : List<&2, Ng.Act>}>>)
      & ({St.SPhase.created(St.Session.phase(s)) == True{} : Bool} -> {St.Ue.phase(ue) == St.Switching{ctx, nh, released} : St.Phase} ->
        ({Gs.Gsm.waits(St.Session.ue(s), skey, St.State.sessions(st)) == True{} : Bool} -> {Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == Some{St.Ue.with_phase(ue, St.Switching{ctx, nh, St.Session.psi(s) <> released})} : Maybe<&2, St.Ue>})
        & ({Gs.Gsm.waits(St.Session.ue(s), skey, St.State.sessions(st)) == False{} : Bool} -> {Gs.Gsm.active_psis(St.Session.ue(s), St.State.sessions(st)) == [] : List<&2, U32>} -> {Tb.Table.get(St.Ue, St.Session.ue(s), St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{0}, entropy)))) == Some{St.Ue.with_phase(ue, St.Releasing{St.Guard{0}})} : Maybe<&2, St.Ue>} & Sigma<&2, &2, List<&2, Ng.Act>, pre => Sigma<&2, &2, List<&2, Ng.Act>, post => {Ke.Kernel.actions(Ke.Kernel.step(st, F.TimerFired{0}, entropy)) == List.append(&2, Ng.Act, pre, List.append(&2, Ng.Act, [Ng.SwitchFail{St.Ue.assoc(ue), St.Ue.stream(ue), Some{St.Session.ue(s)}, Ng.Ngap.big(St.Session.ue(s)), St.Ue.ran_id(ue), List.append(&2, U32, St.Session.psi(s) <> released, []), Ng.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, Ng.Release{St.Ue.assoc(ue), St.Ue.stream(ue), St.Session.ue(s), St.Ue.ran_id(ue), Ng.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}], post)) : List<&2, Ng.Act>}>>))))

# A lost session stays lost until its turn: while no association is up, as none
# is from its loss on, no step makes a session belong to a UE that did not
# before, and no step takes an association into use that leaves one belonging to
# a UE. So none is skipped and none is given up twice, whatever the UPF does in
# between, and none is switched (Gs.Gsm.usable) or handed over
# (smf.upf.none_handed_over).
law smf.upf.lost_until_turn:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {Up.N4.up(st) == False{} : Bool}
  {St.Sessions.within(St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))), St.State.sessions(st)) == True{} : Bool}
  & {Bool.or(Bool.not(Up.N4.up(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))), St.Sessions.dying(St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool}
  & {Gs.Gsm.usable(st, k) == [] : Tb.Table(St.Session)}

# TS 38.413 §8.4.1.3: while no association is up, a Handover Required for any UE of
# the gNB, with whatever target and sessions, gets Handover Preparation Failure and
# changes no state: no target is asked for a session that may be lost.
law smf.upf.none_handed_over:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +kind: G.HandoverType()
  for +hcause: G.Cause
  for +id: G.TargetID
  for +direct: Maybe<&2, G.DirectForwardingPathAvailability()>
  for +items: G.PDUSessionResourceListHORqd()
  for +container: B.Bytes()
  for +request: B.Bytes()
  for +q: U32
  for +resent: U32
  for +el: Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Clearing{} : St.Link}, Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Waiting{St.Setup{}, request, q, resent} : St.Link}, Either<&2, &2, {St.N4.link(St.State.n4(st)) == St.Paused{} : St.Link}, {St.N4.link(St.State.n4(st)) == St.Idle{} : St.Link}>>>
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.HandoverRequired.view(ies) == Done{GV.HandoverRequired.View{amf, ran, kind, hcause, id, direct, items, container}} : Result<&2, &2, B.Err, GV.HandoverRequired.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eo: {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, St.Ue>}
  Sigma<&2, &2, G.Cause, cause => {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ho.Ho.preparation_failure(k, u, cause), Ng.Note{F.Warn{}, "NGAP: Handover Required refused"}]) : Ng.Step()}>

# GHSA-x8ww-5xvf-qxg6: a PDU Session Modification Request gets Modification
# Reject #31; the sessions and the PFCP sequence are as they were. Under a
# context with a COUNT due the request is not read and the actions are the
# renewal's (nas_sec.count_exhaustion). A later milestone that
# offers modification must replace this law with one stating that
# contradictory directives are rejected.
law smf.modification.rejected:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +nas: B.Bytes()
  for +uli: G.UserLocationInformation
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +prot: N.Nas.Protection
  for +plain: B.Bytes()
  for +count: N.Nas.Count
  for +ctx2: N.Nas.Ctx
  for +old: N.Nas.Ctx
  for +nh: St.Nh
  for +released: Maybe<&2, St.Side>
  for +fields: List<&2, I.Field>
  for +opts: List<&2, I.Ie>
  for +psi: U32
  for +pti: U32
  for +sfields: List<&2, I.Field>
  for +sopts: List<&2, I.Ie>
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 46, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UplinkNASTransport.view(ies) == Done{GV.UplinkNASTransport.View{amf, ran, nas, uli}} : Result<&2, &2, B.Err, GV.UplinkNASTransport.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eo: {Gm.Gmm.owner(st, assoc, k, ran) == Some{ue} : Maybe<&2, St.Ue>}
  for +ec: {St.Phase.ctx(St.Ue.phase(ue)) == Some{ctx} : Maybe<&2, N.Nas.Ctx>}
  for +eu: {N.Nas.unprotect(ctx, nas) == Done{N.Unprotected{prot, plain, count, ctx2}} : Result<&2, &2, B.Err, N.Nas.Unprotected>}
  for +em: {Mm.Mm.read(plain) == Done{Mm.Mm{Mm.UlNasTransport{}, fields, opts}} : Result<&2, &2, B.Err, Mm.Mm>}
  for +er: {St.Ue.phase(ue) == St.Registered{old, nh, released} : St.Phase}
  for +en: {U32.is_eq(I.Fields.byte1(fields), 1) == True{} : Bool}
  for +es: {Sm.Sm.read(I.Fields.lve2(fields)) == Done{Sm.Sm{psi, pti, Sm.ModificationRequest{}, sfields, sopts}} : Result<&2, &2, B.Err, Sm.Sm>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == St.State.sessions(st) : Tb.Table(St.Session)}
  & {St.State.pfcp_seq(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == St.State.pfcp_seq(st) : U32}
  & ({N.Nas.Ctx.due(ctx2) == False{} : Bool} -> {N.Nas.Count.room(N.Nas.Ctx.dl(ctx2)) == True{} : Bool} -> {N.Nas.Count.room(N.Nas.Count.next(N.Nas.Ctx.dl(ctx2))) == True{} : Bool} -> {Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == [Ng.DlNas{St.Ue.assoc(ue), St.Ue.stream(ue), k, St.Ue.ran_id(ue), N.Nas.Protected.msg(N.Nas.protect(ctx2, N.Ciphered{}, Gs.Gsm.dl_transport(psi, Gs.Gsm.modification_reject(psi, pti))))}] : List<&2, Ng.Act>})

# The Accept every session holds while the UPF creates it, its QoS rules read
# as the UE reads them, carries at most sixteen packet filters, in the initial
# state and after every step. The kernel builds that Accept with one default
# rule and has no packet-filter pool; modification, the only way a UE could
# add filters, is rejected (smf.modification.rejected).
law smf.accept.bounded:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +e: {Gs.Gsm.bounded(St.State.sessions(st)) == True{} : Bool}
  {Gs.Gsm.bounded(St.State.sessions(St.State.initial())) == True{} : Bool}
  & {Gs.Gsm.bounded(St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# GHSA-f77j-h86j-2vcf: the ePCO of an Accept holds each container identifier at
# most once, however many times the request repeats it.
law smf.epco.response_bounded:
  for +cfg: St.Cfg
  for +wanted: Bool
  {Gs.Gsm.ids_unique(Gs.Gsm.epco_containers(cfg, wanted)) == True{} : Bool}

# GHSA-796x-8w26-2xfp: the ePCO of an Accept is valid (each container's length
# byte is its content's length; at most 255 containers in at most 65534 octets)
# for every configuration the kernel holds (kernel.config.valid), so
# nas.epco.encode_bounded covers it.
law smf.epco.accept_valid:
  for +cfg: St.Cfg
  for +wanted: Bool
  for +e: {St.Cfg.valid(cfg) == True{} : Bool}
  {Q.Epco.valid(Q.Epco{Gs.Gsm.epco_containers(cfg, wanted)}) == True{} : Bool}

# No two sessions share a UE IPv4 address or an uplink TEID, a session being
# deleted included, nor a key, nor two sessions of one UE a PDU session
# identity (a session being deleted belongs to no UE), in the initial state
# and after every step.
law smf.ip_pool.unique:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +e: {St.Sessions.unique(St.State.sessions(st)) == True{} : Bool}
  {St.Sessions.unique(St.State.sessions(St.State.initial())) == True{} : Bool}
  & {St.Sessions.unique(St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}

# No two sessions of a table where Sessions.unique holds (every table a step
# reaches, smf.ip_pool.unique) share an uplink TEID.
law smf.teid.unique:
  for +ss: Tb.Table(St.Session)
  for +k1: U32
  for +s1: St.Session
  for +k2: U32
  for +s2: St.Session
  for +e: {St.Sessions.unique(ss) == True{} : Bool}
  for +e1: {Tb.Table.get(St.Session, k1, ss) == Some{s1} : Maybe<&2, St.Session>}
  for +e2: {Tb.Table.get(St.Session, k2, ss) == Some{s2} : Maybe<&2, St.Session>}
  for +ne: {U32.is_eq(k1, k2) == False{} : Bool}
  {U32.is_eq(St.Session.teid(s1), St.Session.teid(s2)) == False{} : Bool}

# amf (ticket 27)
# ---------------
# Xn handover: Path Switch (TS 23.502 §4.9.1.2.2, TS 38.413 §8.4.4). By
# design there is no owner check: any gNB with NG Setup done may claim a
# registered UE by its AMF-UE-NGAP-ID (loop/decisions.md).

# A Path Switch Request answered with Path Switch Request Failure changes no
# state: every failure comes before any PFCP request (the UE unknown or not
# registered, the RAN-UE-NGAP-ID taken on the gNB, no session the request
# names that can be switched). A gNB without NG Setup is refused before
# (amf.ng_setup.first).
law amf.path_switch.failure_leaves_state:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 25, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ef: {Ng.Ngap.any_switch_failure(Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == True{} : Bool}
  {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State}

# TS 38.413 §8.4.4.4: a Path Switch Request whose to-be-switched list names a
# PDU session twice gets Path Switch Request Failure, radio network cause
# multiple-PDU-session-ID-instances, before the UE is looked up: no state
# change, and nothing to the UPF or the UE.
law amf.path_switch.listed_twice:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ran: B.Bytes()
  for +amf: B.Bytes()
  for +uli: G.UserLocationInformation
  for +caps: G.UESecurityCapabilities
  for +items: G.PDUSessionResourceToBeSwitchedDLList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListPSReq()>
  for +rrc: Maybe<&2, G.RRCEstablishmentCause()>
  for +pre: G.PDUSessionResourceToBeSwitchedDLList()
  for +psi: U32
  for +t1: B.Bytes()
  for +x1: Maybe<&2, List<&2, Fr.Ie>>
  for +mid: G.PDUSessionResourceToBeSwitchedDLList()
  for +t2: B.Bytes()
  for +x2: Maybe<&2, List<&2, Fr.Ie>>
  for +post: G.PDUSessionResourceToBeSwitchedDLList()
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 25, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.PathSwitchRequest.view(ies) == Done{GV.PathSwitchRequest.View{ran, amf, uli, caps, items, failed, rrc}} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  for +el: {items == List.append(&2, G.PDUSessionResourceToBeSwitchedDLItem, pre, G.PDUSessionResourceToBeSwitchedDLItem{psi, t1, x1} <> List.append(&2, G.PDUSessionResourceToBeSwitchedDLItem, mid, G.PDUSessionResourceToBeSwitchedDLItem{psi, t2, x2} <> post)) : G.PDUSessionResourceToBeSwitchedDLList()}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.SwitchFail{assoc, stream, None{}, amf, ran, St.Owed.add_all(Ps.Ps.psis(items), []), Ng.Ngap.radio_cause(G.CauseRadioNetwork.multiple_PDU_session_ID_instances())}, Ng.Note{F.Warn{}, "NGAP: Path Switch Request refused"}]) : Ng.Step()}

# TS 38.413 §10.4: a Path Switch Request naming a PDU session both to switch
# and failed, each list in itself sound, contradicts itself, a logical error in
# a request: no session is taken as switched, and it gets Path Switch Request
# Failure, protocol cause semantic-error, before the UE is looked up: no state
# change, and nothing to the UPF or the UE.
law amf.path_switch.contradicted:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ran: B.Bytes()
  for +amf: B.Bytes()
  for +uli: G.UserLocationInformation
  for +caps: G.UESecurityCapabilities
  for +items: G.PDUSessionResourceToBeSwitchedDLList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListPSReq()>
  for +rrc: Maybe<&2, G.RRCEstablishmentCause()>
  for +pre: G.PDUSessionResourceToBeSwitchedDLList()
  for +psi: U32
  for +t1: B.Bytes()
  for +x1: Maybe<&2, List<&2, Fr.Ie>>
  for +post: G.PDUSessionResourceToBeSwitchedDLList()
  for +fpre: G.PDUSessionResourceFailedToSetupListPSReq()
  for +t2: B.Bytes()
  for +x2: Maybe<&2, List<&2, Fr.Ie>>
  for +fpost: G.PDUSessionResourceFailedToSetupListPSReq()
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 25, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.PathSwitchRequest.view(ies) == Done{GV.PathSwitchRequest.View{ran, amf, uli, caps, items, failed, rrc}} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  for +ed: {St.Owed.distinct(Ps.Ps.psis(items)) == True{} : Bool}
  for +el: {items == List.append(&2, G.PDUSessionResourceToBeSwitchedDLItem, pre, G.PDUSessionResourceToBeSwitchedDLItem{psi, t1, x1} <> post) : G.PDUSessionResourceToBeSwitchedDLList()}
  for +ef: {failed == Some{List.append(&2, G.PDUSessionResourceFailedToSetupItemPSReq, fpre, G.PDUSessionResourceFailedToSetupItemPSReq{psi, t2, x2} <> fpost)} : Maybe<&2, G.PDUSessionResourceFailedToSetupListPSReq()>}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.SwitchFail{assoc, stream, None{}, amf, ran, St.Owed.add_all(Ps.Ps.psis(items), []), Ng.Ngap.protocol(G.CauseProtocol.semantic_error())}, Ng.Note{F.Warn{}, "NGAP: Path Switch Request refused"}]) : Ng.Step()}

# TS 38.413 §9.2.3.10: what a Path Switch Request Failure, named by the laws
# around it, says on the wire: the IDs it gives, each echoed, and every PDU
# session listed, released with the cause; and what the causes and the sessions
# a request names are.
law amf.path_switch.failure_sent:
  for +assoc: U32
  for +stream: U32
  for +ue: Maybe<&2, U32>
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +p: U32
  for +more: List<&2, U32>
  for +cause: G.Cause
  for +i: U32
  for +t: B.Bytes()
  for +x: Maybe<&2, List<&2, Fr.Ie>>
  for +items: G.PDUSessionResourceToBeSwitchedDLList()
  {Ng.Act.render(Ng.SwitchFail{assoc, stream, ue, amf, ran, p <> more, cause}) == F.Action.send_make(assoc, stream, Fr.Pdu.write(Fr.Pdu{2, 25, 0, Ap.pack(Ap.Bit.write(False{}, 0n, Fr.Ies.write([Fr.Ie{10, 1, Ap.pack(G.AMF_UE_NGAP_ID.write(amf, 0n, []))}, Fr.Ie{85, 1, Ap.pack(G.RAN_UE_NGAP_ID.write(ran, 0n, []))}, Fr.Ie{69, 1, Ap.pack(G.PDUSessionResourceReleasedListPSFail.write(Ng.Ngap.released_fail(p <> more, cause), 0n, []))}], 7n, [])))})) : F.Action}
  & {Ng.Ngap.released_fail(p <> more, cause) == G.PDUSessionResourceReleasedItemPSFail{p, Ap.pack(G.PathSwitchRequestUnsuccessfulTransfer.write(G.PathSwitchRequestUnsuccessfulTransfer{cause, None{}}, 0n, [])), None{}} <> Ng.Ngap.released_fail(more, cause) : G.PDUSessionResourceReleasedListPSFail()}
  & {Ng.Ngap.released_fail([], cause) == [] : G.PDUSessionResourceReleasedListPSFail()}
  & {Ng.Ngap.radio_cause(i) == G.Cause_radioNetwork{Ap.Root{i}} : G.Cause}
  & {Ng.Ngap.protocol(i) == G.Cause_protocol{Ap.Root{i}} : G.Cause}
  & {Ps.Ps.psis([]) == [] : List<&2, U32>}
  & {Ps.Ps.psis(G.PDUSessionResourceToBeSwitchedDLItem{p, t, x} <> items) == p <> Ps.Ps.psis(items) : List<&2, U32>}

# After a Path Switch Request, the context it names is as it was, or owned by
# the requesting association under the RAN-UE-NGAP-ID the request gives. It
# is one row, so no other association owns the UE, and the switch completes
# for that row: the acknowledgement goes to its owner (Gs.Gsm.switch_end).
law amf.path_switch.moves_owner:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +ran: B.Bytes()
  for +amf: B.Bytes()
  for +uli: G.UserLocationInformation
  for +caps: G.UESecurityCapabilities
  for +items: G.PDUSessionResourceToBeSwitchedDLList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListPSReq()>
  for +rrc: Maybe<&2, G.RRCEstablishmentCause()>
  for +k: U32
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 25, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.PathSwitchRequest.view(ies) == Done{GV.PathSwitchRequest.View{ran, amf, uli, caps, items, failed, rrc}} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == Tb.Table.get(St.Ue, k, St.State.ues(st)) : Maybe<&2, St.Ue>}
  | ({Tb.Table.has(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == True{} : Bool}
  & {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))), assoc, ran) == Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) : Maybe<&2, St.Ue>})

# TS 33.501 §6.7.3.1: the UE security capabilities a Path Switch Request
# carries are only compared with the stored ones. Two requests that differ in
# nothing else leave the same state, and the acknowledgement, built from the
# context the state holds, carries the capabilities of the Registration
# Request stored for it. After it, the UE is sent PDU Session Release Command
# for each session released (Gs.Gsm.releases), its NAS context moving on, or
# the UE released when that context has no room left (Ng.Out.spent).
law amf.path_switch.stored_capabilities:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len1: U32
  for +bytes1: B.Bytes()
  for +crit1: U32
  for +value1: B.Bytes()
  for +ies1: List<&2, Fr.Ie>
  for +c1: Ap.Cur
  for +len2: U32
  for +bytes2: B.Bytes()
  for +crit2: U32
  for +value2: B.Bytes()
  for +ies2: List<&2, Fr.Ie>
  for +c2: Ap.Cur
  for +ran: B.Bytes()
  for +amf: B.Bytes()
  for +uli: G.UserLocationInformation
  for +caps1: G.UESecurityCapabilities
  for +caps2: G.UESecurityCapabilities
  for +items: G.PDUSessionResourceToBeSwitchedDLList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListPSReq()>
  for +rrc: Maybe<&2, G.RRCEstablishmentCause()>
  for +key: U32
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +released: List<&2, U32>
  for +p: U32
  for +more: List<&2, U32>
  for +cfg: St.Cfg
  for +ep1: {Fr.Pdu.read(bytes1) == Done{Fr.Pdu{0, 25, crit1, value1}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei1: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value1), 1n)}) == Done{(ies1, c1)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev1: {GV.PathSwitchRequest.view(ies1) == Done{GV.PathSwitchRequest.View{ran, amf, uli, caps1, items, failed, rrc}} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  for +ep2: {Fr.Pdu.read(bytes2) == Done{Fr.Pdu{0, 25, crit2, value2}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei2: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value2), 1n)}) == Done{(ies2, c2)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev2: {GV.PathSwitchRequest.view(ies2) == Done{GV.PathSwitchRequest.View{ran, amf, uli, caps2, items, failed, rrc}} : Result<&2, &2, B.Err, GV.PathSwitchRequest.View>}
  {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len1, bytes1}, entropy)) == Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len2, bytes2}, entropy)) : St.State}
  & ({N.Nas.Count.room(N.Nas.Ctx.dl(Gs.Gsm.Told.ctx(Gs.Gsm.releases(key, St.Ue.assoc(ue), St.Ue.stream(ue), St.Ue.ran_id(ue), released, ctx)))) == True{} : Bool} -> {Gs.Gsm.switch_end(key, ue, ctx, nh, released, p <> more, Some{cfg}) == (St.Rephase{key, St.Registered{Gs.Gsm.Told.ctx(Gs.Gsm.releases(key, St.Ue.assoc(ue), St.Ue.stream(ue), St.Ue.ran_id(ue), released, ctx)), nh, None{}}, None{}}, Ng.SwitchAck{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), Ng.Ue.caps(ue), nh, p <> more, released, St.Cfg.sst(cfg)} <> List.append(&2, Ng.Act, Gs.Gsm.Told.acts(Gs.Gsm.releases(key, St.Ue.assoc(ue), St.Ue.stream(ue), St.Ue.ran_id(ue), released, ctx)), [Ng.TimerCancel{key}, Ng.Note{F.Info{}, "NGAP: Path Switch done"}])) : Ng.GOut()})
  & ({N.Nas.Count.room(N.Nas.Ctx.dl(Gs.Gsm.Told.ctx(Gs.Gsm.releases(key, St.Ue.assoc(ue), St.Ue.stream(ue), St.Ue.ran_id(ue), released, ctx)))) == False{} : Bool} -> {Gs.Gsm.switch_end(key, ue, ctx, nh, released, p <> more, Some{cfg}) == (St.Rephase{key, St.Releasing{St.Guard{0}}, None{}}, Ng.SwitchAck{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), Ng.Ue.caps(ue), nh, p <> more, released, St.Cfg.sst(cfg)} <> List.append(&2, Ng.Act, Gs.Gsm.Told.acts(Gs.Gsm.releases(key, St.Ue.assoc(ue), St.Ue.stream(ue), St.Ue.ran_id(ue), released, ctx)), [Ng.TimerCancel{key}, Ng.Release{St.Ue.assoc(ue), St.Ue.stream(ue), key, St.Ue.ran_id(ue), Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{key}, key, Ng.Ue.guard_ms()}, Ng.Note{F.Info{}, "NGAP: Path Switch done"}])) : Ng.GOut()})

# TS 38.413 §8.4.4.2-3, TS 23.502 §4.9.1.2.2 step 7: the switch's guard firing
# before the UPF settled every session ends the switch with what it has. The
# sessions still waiting for the UPF (Repointing) count as refused: each gets
# its Session Deletion Request, and the target is told it was released. With a
# session of the UE switched already (Active), the target gets Path Switch
# Request Acknowledge and the UE stays registered
# (amf.path_switch.stored_capabilities unfolds Gs.Gsm.switch_end there); with
# none, Path Switch Request Failure (amf.path_switch.failure_sent), then UE
# Context Release Command, the context Releasing under a new guard. The kernel
# definitions named are pinned by their unfoldings.
law amf.path_switch.guard_settles:
  for +st: St.State
  for +entropy: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +g: St.Guard
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +released: List<&2, U32>
  for +cfg: Maybe<&2, St.Cfg>
  for +j: U32
  for +t: St.Session
  for +more: Tb.Table(St.Session)
  for +seq: U32
  for +psi: U32
  for +ps: List<&2, U32>
  for +g2: St.Guard
  for +pti: U32
  for +accept: Sm.Sm
  for +request: B.Bytes()
  for +et: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{u} : Maybe<&2, St.Ue>}
  for +ep: {St.Ue.phase(u) == St.Switching{ctx, nh, released} : St.Phase}
  {Ke.Kernel.step(st, F.TimerFired{k}, entropy) == Ng.Step.of(st, Ng.Out.join(Up.N4.deletions(St.Sessions.sift(St.SRepointing{k}, St.State.sessions(st)), St.State.pfcp_seq(st)), Gs.Gsm.switch_end(k, u, ctx, nh, List.append(&2, U32, released, Gs.Gsm.psis(St.Sessions.sift(St.SRepointing{k}, St.State.sessions(st)))), Gs.Gsm.active_psis(k, St.State.sessions(st)), St.State.config(st)))) : Ng.Step()}
  & {Gs.Gsm.switch_end(k, u, ctx, nh, released, [], cfg) == (St.Rephase{k, St.Releasing{St.Guard{0}}, None{}}, [Ng.SwitchFail{St.Ue.assoc(u), St.Ue.stream(u), Some{k}, Ng.Ngap.big(k), St.Ue.ran_id(u), List.append(&2, U32, released, []), Ng.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, Ng.Release{St.Ue.assoc(u), St.Ue.stream(u), k, St.Ue.ran_id(u), Ng.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}, Ng.Note{F.Warn{}, "NGAP: Path Switch failed; UE released"}]) : Ng.GOut()}
  & {Up.N4.deletions([], seq) == (St.Keep{}, []) : Ng.GOut()}
  & ({St.Session.known(t) == True{} : Bool} -> {Up.N4.deletions((j, t) <> more, seq) == Ng.Out.join((St.Both{St.Aside{St.Revar{j, St.SVar{St.Session.up_seid(t), seq, St.Deleting{St.Guard{0}, Up.N4.delete(St.Session.up_seid(t), seq)}}}}, St.Aside{St.BumpSeq{1}}}, [Ng.Pfcp{St.Session.tag(t), Up.N4.delete(St.Session.up_seid(t), seq)}, Ng.TimerStart{None{}, j, Up.N4.t1_ms()}]), Up.N4.deletions(more, U32.add(seq, 1))) : Ng.GOut()})
  & ({St.Session.known(t) == False{} : Bool} -> {Up.N4.deletions((j, t) <> more, seq) == Ng.Out.join((St.Aside{St.DelSession{j}}, []), Up.N4.deletions(more, seq)) : Ng.GOut()})
  & {St.Sessions.sift(St.SRepointing{k}, []) == [] : Tb.Table(St.Session)}
  & {St.Sessions.sift(St.SRepointing{k}, (j, t) <> more) == Tb.Table.keep(St.Session, j, t, St.Sessions.sift(St.SRepointing{k}, more), Bool.and(St.Maybe.same_u32(St.Session.tag(t), Some{k}), St.SPhase.repointing(St.Session.phase(t)))) : Tb.Table(St.Session)}
  & {Gs.Gsm.psis([]) == [] : List<&2, U32>}
  & {Gs.Gsm.psis((j, t) <> more) == St.Session.psi(t) <> Gs.Gsm.psis(more) : List<&2, U32>}
  & {Gs.Gsm.active_psis(k, []) == [] : List<&2, U32>}
  & {Gs.Gsm.active_psis(k, (j, t) <> more) == Gs.Gsm.psi_if(St.Session.psi(t), Gs.Gsm.active_psis(k, more), Bool.and(St.Maybe.same_u32(St.Session.tag(t), Some{k}), Gs.Gsm.active(St.Session.phase(t)))) : List<&2, U32>}
  & {Gs.Gsm.psi_if(psi, ps, True{}) == psi <> ps : List<&2, U32>}
  & {Gs.Gsm.psi_if(psi, ps, False{}) == ps : List<&2, U32>}
  & {St.SPhase.repointing(St.Active{}) == False{} : Bool}
  & {St.SPhase.repointing(St.Repointing{g2, request}) == True{} : Bool}
  & {St.SPhase.repointing(St.Creating{g2, pti, accept, request}) == False{} : Bool}
  & {St.SPhase.repointing(St.Setting{g2, pti}) == False{} : Bool}
  & {St.SPhase.repointing(St.Modifying{g2, request}) == False{} : Bool}
  & {St.SPhase.repointing(St.Deleting{g2, request}) == False{} : Bool}
  & {Gs.Gsm.active(St.Active{}) == True{} : Bool}
  & {Gs.Gsm.active(St.Repointing{g2, request}) == False{} : Bool}
  & {Gs.Gsm.active(St.Creating{g2, pti, accept, request}) == False{} : Bool}
  & {Gs.Gsm.active(St.Setting{g2, pti}) == False{} : Bool}
  & {Gs.Gsm.active(St.Modifying{g2, request}) == False{} : Bool}
  & {Gs.Gsm.active(St.Deleting{g2, request}) == False{} : Bool}

# amf (ticket 28)
# ---------------
# N2 handover (TS 23.502 §4.9.1.3, TS 38.413 §8.4.1 to §8.4.3, §8.4.5 to
# §8.4.7). The target knows the UE by its AMF-UE-NGAP-ID too; the UE stays
# with its owner, the source, until the target's Handover Notify.

# GHSA-wpwr-xj64-h6cp: Handover Required, Handover Cancel and Uplink RAN
# Status Transfer change state only when they come from the UE's owner, under
# its RAN-UE-NGAP-ID there; Handover Request Acknowledge, Handover Failure and
# Handover Notify only when they come from the target of the UE's pending
# handover.
law amf.handover.owner_only:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +k: U32
  for +kind: G.HandoverType()
  for +cause: G.Cause
  for +id: G.TargetID
  for +direct: Maybe<&2, G.DirectForwardingPathAvailability()>
  for +items: G.PDUSessionResourceListHORqd()
  for +container: B.Bytes()
  for +status: G.RANStatusTransfer_TransparentContainer
  for +admitted: G.PDUSessionResourceAdmittedList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListHOAck()>
  for +back: B.Bytes()
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +npn: Maybe<&2, G.NPN_AccessInformation>
  for +uli: G.UserLocationInformation
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  ({Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == None{} : Maybe<&2, St.Ue>} ->
    ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverRequired.view(ies) == Done{GV.HandoverRequired.View{amf, ran, kind, cause, id, direct, items, container}} : Result<&2, &2, B.Err, GV.HandoverRequired.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 10, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverCancel.view(ies) == Done{GV.HandoverCancel.View{amf, ran, cause}} : Result<&2, &2, B.Err, GV.HandoverCancel.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 49, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.UplinkRANStatusTransfer.view(ies) == Done{GV.UplinkRANStatusTransfer.View{amf, ran, status}} : Result<&2, &2, B.Err, GV.UplinkRANStatusTransfer.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State}))
  & ({St.Maybe.same_u32(St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(st))), Some{assoc}) == False{} : Bool} ->
    ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverRequestAcknowledge.view(ies) == Done{GV.HandoverRequestAcknowledge.View{amf, ran, admitted, failed, back, diag, npn}} : Result<&2, &2, B.Err, GV.HandoverRequestAcknowledge.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{2, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverFailure.view(ies) == Done{GV.HandoverFailure.View{amf, cause, diag}} : Result<&2, &2, B.Err, GV.HandoverFailure.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State})
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 11, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverNotify.view(ies) == Done{GV.HandoverNotify.View{amf, ran, uli}} : Result<&2, &2, B.Err, GV.HandoverNotify.View>} -> {Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == st : St.State}))

# Nothing a gNB sends goes on to another gNB in an Actions frame of more than
# 262144 octets, the most the frame it came in holds (frame.max_length):
# - a Handover Required, a Handover Request Acknowledge or an Uplink RAN Status
#   Transfer, the messages whose container the AMF relays, has an NGAP message
#   sent to another gNB only by a step whose actions fit in a frame. An answer to
#   the gNB that sent it alone (F.Items.only_to) is not measured here: it is Error
#   Indication or Handover Preparation Failure, which carry no container;
# - a cause goes on in Handover Preparation Failure, Handover Request or UE
#   Context Release Command; one that is a choice extension, the only causes with
#   no bound, goes as unspecified, whatever it holds.
law amf.relay.fits:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +k: U32
  for +ue: St.Ue
  for +ids: G.UE_NGAP_IDs
  for +ie: Fr.Ie
  for +cfg: St.Cfg
  for +caps: B.Bytes()
  for +nh: St.Nh
  for +items: G.PDUSessionResourceSetupListHOReq()
  for +container: B.Bytes()
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Bool.or(F.Items.only_to(assoc, Ke.Kernel.frames(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))), Nat.is_le(List.length(&2, U32, F.Actions.write(F.Actions.make(Ke.Kernel.frames(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))), [])), 262144n)) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Bool.or(F.Items.only_to(assoc, Ke.Kernel.frames(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))), Nat.is_le(List.length(&2, U32, F.Actions.write(F.Actions.make(Ke.Kernel.frames(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))), [])), 262144n)) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 49, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Bool.or(F.Items.only_to(assoc, Ke.Kernel.frames(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))), Nat.is_le(List.length(&2, U32, F.Actions.write(F.Actions.make(Ke.Kernel.frames(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))), [])), 262144n)) == True{} : Bool})
  & {Ho.Ho.preparation_failure(k, ue, G.Cause_choice_Extensions{ie}) == Ho.Ho.preparation_failure(k, ue, G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.unspecified()}}) : Ng.Act}
  & {Ho.Ho.request(k, cfg, G.Cause_choice_Extensions{ie}, caps, nh, items, container) == Ho.Ho.request(k, cfg, G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.unspecified()}}, caps, nh, items, container) : B.Bytes()}
  & {Ng.Ngap.release_command(ids, G.Cause_choice_Extensions{ie}) == Ng.Ngap.release_command(ids, G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.unspecified()}}) : B.Bytes()}

# GHSA-v6fv-hmw8-6ffv: a Handover Request Acknowledge, Handover Failure or
# Handover Notify for a UE with no handover pending, as after a cancel or the
# guard firing (amf.handover.guarded), changes no state: the only actions are
# Error Indication and a log line, so no PFCP message goes out. After a
# Handover Cancel from the UE's owner no handover is pending. A Handover
# Required from the owner to a target its last handover released before the
# target answered is refused with Handover Preparation Failure and changes no
# state, so an answer to that attempt crossing the cancel is never taken for
# a new one's.
law amf.handover.responses_correlated:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +cause: G.Cause
  for +admitted: G.PDUSessionResourceAdmittedList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListHOAck()>
  for +back: B.Bytes()
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +npn: Maybe<&2, G.NPN_AccessInformation>
  for +uli: G.UserLocationInformation
  for +kind: G.HandoverType()
  for +hcause: G.Cause
  for +id: G.TargetID
  for +direct: Maybe<&2, G.DirectForwardingPathAvailability()>
  for +items: G.PDUSessionResourceListHORqd()
  for +container: B.Bytes()
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +t: U32
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  ({St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(st))) == None{} : Maybe<&2, U32>} ->
    ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverRequestAcknowledge.view(ies) == Done{GV.HandoverRequestAcknowledge.View{amf, ran, admitted, failed, back, diag, npn}} : Result<&2, &2, B.Err, GV.HandoverRequestAcknowledge.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{2, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverFailure.view(ies) == Done{GV.HandoverFailure.View{amf, cause, diag}} : Result<&2, &2, B.Err, GV.HandoverFailure.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()})
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 11, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverNotify.view(ies) == Done{GV.HandoverNotify.View{amf, ran, uli}} : Result<&2, &2, B.Err, GV.HandoverNotify.View>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, Ng.Ngap.unknown_ue(assoc)) : Ng.Step()}))
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 10, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverCancel.view(ies) == Done{GV.HandoverCancel.View{amf, ran, cause}} : Result<&2, &2, B.Err, GV.HandoverCancel.View>} -> {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, St.Ue>} -> {St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))) == None{} : Maybe<&2, U32>})
  & ({St.Ue.phase(u) == St.Registered{ctx, nh, Some{St.Side{t, None{}}}} : St.Phase} -> {Ho.Ho.target(st, Ho.Ho.intra_type(kind), Ho.Ho.node(id)) == Some{t} : Maybe<&2, U32>} -> {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {GV.HandoverRequired.view(ies) == Done{GV.HandoverRequired.View{amf, ran, kind, hcause, id, direct, items, container}} : Result<&2, &2, B.Err, GV.HandoverRequired.View>} -> {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, St.Ue>} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ho.Ho.preparation_failure(k, u, Ho.Ho.radio(G.CauseRadioNetwork.ho_target_not_allowed())), Ng.Note{F.Warn{}, "NGAP: Handover Required refused"}]) : Ng.Step()})

# At every reachable state each UE is one context, owned by one association:
# no two contexts share a key or an identity. A pending handover names its
# target but never transfers ownership before Handover Notify: in every
# reachable state a context with a pending handover is owned by the source it
# started from, which is not its target, whatever event the step takes.
# Besides, Handover Required, Handover Request Acknowledge, Handover Failure,
# Handover Cancel and Uplink RAN Status Transfer, and the guard of a pending
# handover firing, leave every context owned by the association, and under
# the RAN-UE-NGAP-ID, it had; a Handover Notify moves the UE it names only to
# the target of its pending handover.
law amf.handover.single_owner:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +uli: G.UserLocationInformation
  for +j: U32
  for +k: U32
  for +t: U32
  {Bool.and(St.Ues.unique(St.State.ues(St.State.initial())), St.Ues.single(St.State.ues(St.State.initial()))) == True{} : Bool}
  & ({Bool.and(St.Ues.unique(St.State.ues(st)), St.Ues.single(St.State.ues(st))) == True{} : Bool} -> {Bool.and(St.Ues.unique(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))), St.Ues.single(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {St.Ue.same_owner(Tb.Table.get(St.Ue, j, St.State.ues(st)), Tb.Table.get(St.Ue, j, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {St.Ue.same_owner(Tb.Table.get(St.Ue, j, St.State.ues(st)), Tb.Table.get(St.Ue, j, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{2, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {St.Ue.same_owner(Tb.Table.get(St.Ue, j, St.State.ues(st)), Tb.Table.get(St.Ue, j, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 10, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {St.Ue.same_owner(Tb.Table.get(St.Ue, j, St.State.ues(st)), Tb.Table.get(St.Ue, j, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 49, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {St.Ue.same_owner(Tb.Table.get(St.Ue, j, St.State.ues(st)), Tb.Table.get(St.Ue, j, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))) == True{} : Bool})
  & ({St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(st))) == Some{t} : Maybe<&2, U32>} -> {St.Ue.same_owner(Tb.Table.get(St.Ue, j, St.State.ues(st)), Tb.Table.get(St.Ue, j, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{k}, entropy))))) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 11, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.HandoverNotify.view(ies) == Done{GV.HandoverNotify.View{amf, ran, uli}} : Result<&2, &2, B.Err, GV.HandoverNotify.View>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>} -> {St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(st))) == Some{t} : Maybe<&2, U32>} -> {Bool.or(St.Ue.same_owner(Tb.Table.get(St.Ue, k, St.State.ues(st)), Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))))), St.Ue.on(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))), t)) == True{} : Bool})

# Every pending handover has exactly one running guard timer: in every
# reachable state a context with a pending handover waits under its guard,
# whose timer is the context's key, and no two rows share a guard timer
# (state.ids.free). Handover Required and Handover Request Acknowledge, which
# begin a handover or advance it, start that timer, the preparation guard or
# the completion guard; when it fires, no handover is pending any more. Every
# other way out ends the handover first: the target or source association
# going down or sending NG Setup, the UE released or taken over. So no step
# stops the guard and leaves the handover pending: a step that stops timer
# k, which no session holds (state.ids.free), leaves no handover pending
# under k.
law amf.handover.guarded:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +k: U32
  for +t: U32
  for +p: St.Phase
  {St.Ues.timed(St.State.ues(St.State.initial())) == True{} : Bool}
  & ({Bool.and(St.Ids.free(St.State.ues(st), St.State.sessions(st)), St.Sessions.owned(St.State.sessions(st), St.State.ues(st))) == True{} : Bool} -> {Bool.and(St.Ues.timed(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))), St.Ids.free(St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))), St.State.sessions(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool})
  & ({St.Phase.pending(p) == Some{t} : Maybe<&2, U32>} -> {Tb.Table.present(St.Guard, St.Phase.guard(p)) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> ({Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == Tb.Table.get(St.Ue, k, St.State.ues(st)) : Maybe<&2, St.Ue>} -> Empty) -> {Ng.Acts.starts(k, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == True{} : Bool})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> ({Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == Tb.Table.get(St.Ue, k, St.State.ues(st)) : Maybe<&2, St.Ue>} -> Empty) -> {Ng.Acts.starts(k, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == True{} : Bool})
  & ({St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(st))) == Some{t} : Maybe<&2, U32>} -> {St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.TimerFired{k}, entropy))))) == None{} : Maybe<&2, U32>})
  & ({Tb.Table.get(St.Session, k, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>} -> {Ng.Acts.stops(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool} -> {St.Ue.pending(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == None{} : Maybe<&2, U32>})

# TS 23.502 §4.9.1.3.3: Handover Notify from the target of the handover
# pending, under the RAN-UE-NGAP-ID it acknowledged with and still free on it,
# moves the UE to the target, and the step is exactly this: the UE's PDU
# sessions handed to Sw.Sw.sessions, which repoints those the target admitted
# with an IPv4 tunnel and deletes the others at the UPF; the context put on
# the target; the source told to release the UE; PDU Session Release Command
# to the UE through the target for each session it was owed the release of
# (St.Phase.owe), then for each session not repointed that it was not owed
# already, each once (St.Owed.add_all), sealed in turn
# (Gs.Gsm.releases_held): in a PDU Session Resource Release Command where the
# target admitted the session, and so holds resources for it, in DL NAS
# Transport where it did not (§4.3.4.2); the context holding the NAS context
# they leave; the guard stopped, or, where that context has no room, running,
# to release the UE there (nas_sec.spent_released); a log line; and the guards
# of the session rows gone stopped (N.Step.of).
law amf.handover.notify_releases:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +uli: G.UserLocationInformation
  for +k: U32
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +source: U32
  for +s: U32
  for +ts: List<&2, St.Tunnel>
  for +owed: List<&2, U32>
  for +sp: B.Digits()
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 11, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.HandoverNotify.view(ies) == Done{GV.HandoverNotify.View{amf, ran, uli}} : Result<&2, &2, B.Err, GV.HandoverNotify.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eg: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>}
  for +eph: {St.Ue.phase(ue) == St.Handover{ctx, nh, source, St.Acked{assoc, ran, s, ts}, owed} : St.Phase}
  for +es: {St.Ue.supi(ue) == Some{sp} : Maybe<&2, B.Digits()>}
  for +eo: {U32.is_eq(St.Ue.assoc(ue), assoc) == False{} : Bool}
  for +ef: {St.Ues.ran_free(k, assoc, ran, St.State.ues(st)) == True{} : Bool}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == Some{St.Ue.moved(ue, assoc, ran, s, St.Registered{Gs.Gsm.Told.ctx(Gs.Gsm.releases_held(k, assoc, s, ran, Some{Sw.Sw.psis(ts)}, St.Owed.add_all(Sw.Sw.released(ts, St.Sessions.of_ue(k, St.State.sessions(st))), owed), ctx)), nh, Some{St.Side{St.Ue.assoc(ue), Some{St.Ue.ran_id(ue)}}}})} : Maybe<&2, St.Ue>}
  & ({N.Nas.Count.room(N.Nas.Ctx.dl(Gs.Gsm.Told.ctx(Gs.Gsm.releases_held(k, assoc, s, ran, Some{Sw.Sw.psis(ts)}, St.Owed.add_all(Sw.Sw.released(ts, St.Sessions.of_ue(k, St.State.sessions(st))), owed), ctx)))) == True{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == Ng.Step.of(st, Ng.Out.also(Ng.Out.join(Sw.Sw.sessions(ts, St.Sessions.of_ue(k, St.State.sessions(st)), St.State.pfcp_seq(st)), (St.Put{k, St.Ue.moved(ue, assoc, ran, s, St.Registered{Gs.Gsm.Told.ctx(Gs.Gsm.releases_held(k, assoc, s, ran, Some{Sw.Sw.psis(ts)}, St.Owed.add_all(Sw.Sw.released(ts, St.Sessions.of_ue(k, St.State.sessions(st))), owed), ctx)), nh, Some{St.Side{St.Ue.assoc(ue), Some{St.Ue.ran_id(ue)}}}})}, [])), Ng.Release{St.Ue.assoc(ue), St.Ue.stream(ue), k, St.Ue.ran_id(ue), Ho.Ho.radio(G.CauseRadioNetwork.successful_handover())} <> List.append(&2, Ng.Act, Gs.Gsm.Told.acts(Gs.Gsm.releases_held(k, assoc, s, ran, Some{Sw.Sw.psis(ts)}, St.Owed.add_all(Sw.Sw.released(ts, St.Sessions.of_ue(k, St.State.sessions(st))), owed), ctx)), [Ng.TimerCancel{k}, Ng.Note{F.Info{}, "NGAP: Handover Notify; the UE moved to the target"}]))) : Ng.Step()})
  & ({N.Nas.Count.room(N.Nas.Ctx.dl(Gs.Gsm.Told.ctx(Gs.Gsm.releases_held(k, assoc, s, ran, Some{Sw.Sw.psis(ts)}, St.Owed.add_all(Sw.Sw.released(ts, St.Sessions.of_ue(k, St.State.sessions(st))), owed), ctx)))) == False{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == Ng.Step.of(st, Ng.Out.also(Ng.Out.join(Sw.Sw.sessions(ts, St.Sessions.of_ue(k, St.State.sessions(st)), St.State.pfcp_seq(st)), (St.Put{k, St.Ue.moved(ue, assoc, ran, s, St.Registered{Gs.Gsm.Told.ctx(Gs.Gsm.releases_held(k, assoc, s, ran, Some{Sw.Sw.psis(ts)}, St.Owed.add_all(Sw.Sw.released(ts, St.Sessions.of_ue(k, St.State.sessions(st))), owed), ctx)), nh, Some{St.Side{St.Ue.assoc(ue), Some{St.Ue.ran_id(ue)}}}})}, [])), Ng.Release{St.Ue.assoc(ue), St.Ue.stream(ue), k, St.Ue.ran_id(ue), Ho.Ho.radio(G.CauseRadioNetwork.successful_handover())} <> List.append(&2, Ng.Act, Gs.Gsm.Told.acts(Gs.Gsm.releases_held(k, assoc, s, ran, Some{Sw.Sw.psis(ts)}, St.Owed.add_all(Sw.Sw.released(ts, St.Sessions.of_ue(k, St.State.sessions(st))), owed), ctx)), [Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}, Ng.Note{F.Info{}, "NGAP: Handover Notify; the UE moved to the target"}]))) : Ng.Step()})

# TS 38.413 §8.4.1.2, §9.2.3.2: a Handover Request Acknowledge from the target
# of the handover pending, whose Handover Command fits in a frame
# (amf.relay.fits), gets exactly Ho.Ho.commands: the context acknowledged,
# holding the tunnels of the sessions handed over, and the Handover Command to
# the source under the completion guard. The Command names each PDU session
# row of the UE once, in the rows' order, by what the target says of that
# session alone, and names nothing else:
# - handed over (Ho.Ho.handed_over, IE 59) where the target does not list it
#   as failed and gives it a tunnel: the session active, admitted with an IPv4
#   tunnel that reads (Sw.Sw.tunnel_for, by which Handover Notify repoints,
#   amf.handover.notify_releases);
# - to release (Ho.Ho.to_release, IE 78) with the target's cause where the
#   target lists it as failed (Ho.Ho.failure: the first time it does, admitted
#   as well or not), unspecified where that transfer does not read or its
#   cause is a choice extension, the only causes with no bound
#   (amf.relay.fits);
# - to release, cause unspecified, where the target lists it nowhere, or
#   admits it with no such tunnel.
# So a session the UE does not have is named to the source neither way,
# however often the target lists it, and none of the UE's is left out or named
# both ways.
law amf.handover.command_partitions:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +admitted: G.PDUSessionResourceAdmittedList()
  for +failed: Maybe<&2, G.PDUSessionResourceFailedToSetupListHOAck()>
  for +back: B.Bytes()
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +npn: Maybe<&2, G.NPN_AccessInformation>
  for +k: U32
  for +ue: St.Ue
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +source: U32
  for +owed: List<&2, U32>
  for +sp: B.Digits()
  for +ts: List<&2, St.Tunnel>
  for +rel: G.PDUSessionResourceToReleaseListHOCmd()
  for +fs: G.PDUSessionResourceFailedToSetupListHOAck()
  for +skey: U32
  for +s: St.Session
  for +more: Tb.Table(St.Session)
  for +teid: U32
  for +addr: B.Bytes()
  for +cause: G.Cause
  for +psi: U32
  for +p: U32
  for +transfer: B.Bytes()
  for +x: Maybe<&2, List<&2, Fr.Ie>>
  for +e: B.Err
  for +cd: Maybe<&2, G.CriticalityDiagnostics>
  for +cx: Maybe<&2, List<&2, Fr.Ie>>
  for +cur: Ap.Cur
  for +ie: Fr.Ie
  ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.HandoverRequestAcknowledge.view(ies) == Done{GV.HandoverRequestAcknowledge.View{amf, ran, admitted, failed, back, diag, npn}} : Result<&2, &2, B.Err, GV.HandoverRequestAcknowledge.View>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>} -> {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>} -> {St.Ue.phase(ue) == St.Handover{ctx, nh, source, St.Asked{assoc}, owed} : St.Phase} -> {St.Ue.supi(ue) == Some{sp} : Maybe<&2, B.Digits()>} -> {U32.is_eq(St.Ue.assoc(ue), assoc) == False{} : Bool} -> {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool} -> {Ng.Acts.fit(Ng.Out.acts(Ho.Ho.commands(assoc, stream, k, ue, ran, Ho.Ho.handed_over(Sw.Sw.admitted(admitted), Ho.Ho.failed_items(failed), St.Sessions.of_ue(k, St.State.sessions(st))), Ho.Ho.to_release(Sw.Sw.admitted(admitted), Ho.Ho.failed_items(failed), St.Sessions.of_ue(k, St.State.sessions(st))), back, ctx, nh, owed))) == True{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == Ng.Step.of(st, Ho.Ho.commands(assoc, stream, k, ue, ran, Ho.Ho.handed_over(Sw.Sw.admitted(admitted), Ho.Ho.failed_items(failed), St.Sessions.of_ue(k, St.State.sessions(st))), Ho.Ho.to_release(Sw.Sw.admitted(admitted), Ho.Ho.failed_items(failed), St.Sessions.of_ue(k, St.State.sessions(st))), back, ctx, nh, owed)) : Ng.Step()})
  & {Ho.Ho.commands(assoc, stream, k, ue, ran, ts, rel, back, ctx, nh, owed) == (St.Rephase{k, St.Handover{ctx, nh, St.Ue.assoc(ue), St.Acked{assoc, ran, stream, ts}, owed}, None{}}, [Ng.UeSend{St.Ue.assoc(ue), St.Ue.stream(ue), k, Ho.Ho.command(k, St.Ue.ran_id(ue), ts, rel, back)}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}, Ng.Note{F.Info{}, "NGAP: Handover Request Acknowledge; Handover Command sent to the source"}]) : Ng.GOut()}
  & {Ho.Ho.handed_over(ts, fs, []) == [] : List<&2, St.Tunnel>}
  & {Ho.Ho.to_release(ts, fs, []) == [] : G.PDUSessionResourceToReleaseListHOCmd()}
  & ({Ho.Ho.failure(St.Session.psi(s), fs) == None{} : Maybe<&2, G.Cause>} -> {Sw.Sw.tunnel_for(ts, s) == Some{(teid, addr)} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>} -> {Ho.Ho.handed_over(ts, fs, (skey, s) <> more) == St.Tunnel{St.Session.psi(s), teid, addr} <> Ho.Ho.handed_over(ts, fs, more) : List<&2, St.Tunnel>} & {Ho.Ho.to_release(ts, fs, (skey, s) <> more) == Ho.Ho.to_release(ts, fs, more) : G.PDUSessionResourceToReleaseListHOCmd()})
  & ({Ho.Ho.failure(St.Session.psi(s), fs) == Some{cause} : Maybe<&2, G.Cause>} -> {Ho.Ho.handed_over(ts, fs, (skey, s) <> more) == Ho.Ho.handed_over(ts, fs, more) : List<&2, St.Tunnel>} & {Ho.Ho.to_release(ts, fs, (skey, s) <> more) == G.PDUSessionResourceToReleaseItemHOCmd{St.Session.psi(s), Ap.pack(G.HandoverPreparationUnsuccessfulTransfer.write(G.HandoverPreparationUnsuccessfulTransfer{cause, None{}}, 0n, [])), None{}} <> Ho.Ho.to_release(ts, fs, more) : G.PDUSessionResourceToReleaseListHOCmd()})
  & ({Ho.Ho.failure(St.Session.psi(s), fs) == None{} : Maybe<&2, G.Cause>} -> {Sw.Sw.tunnel_for(ts, s) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>} -> {Ho.Ho.handed_over(ts, fs, (skey, s) <> more) == Ho.Ho.handed_over(ts, fs, more) : List<&2, St.Tunnel>} & {Ho.Ho.to_release(ts, fs, (skey, s) <> more) == G.PDUSessionResourceToReleaseItemHOCmd{St.Session.psi(s), Ap.pack(G.HandoverPreparationUnsuccessfulTransfer.write(G.HandoverPreparationUnsuccessfulTransfer{G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.unspecified()}}, None{}}, 0n, [])), None{}} <> Ho.Ho.to_release(ts, fs, more) : G.PDUSessionResourceToReleaseListHOCmd()})
  & {Ho.Ho.failed_items(None{}) == [] : G.PDUSessionResourceFailedToSetupListHOAck()}
  & {Ho.Ho.failed_items(Some{fs}) == fs : G.PDUSessionResourceFailedToSetupListHOAck()}
  & {Ho.Ho.failure(psi, []) == None{} : Maybe<&2, G.Cause>}
  & ({U32.is_eq(p, psi) == True{} : Bool} -> {Ho.Ho.failure(psi, G.PDUSessionResourceFailedToSetupItemHOAck{p, transfer, x} <> fs) == Some{Ho.Ho.refusal(G.HandoverResourceAllocationUnsuccessfulTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)}))} : Maybe<&2, G.Cause>})
  & ({U32.is_eq(p, psi) == False{} : Bool} -> {Ho.Ho.failure(psi, G.PDUSessionResourceFailedToSetupItemHOAck{p, transfer, x} <> fs) == Ho.Ho.failure(psi, fs) : Maybe<&2, G.Cause>})
  & {Ho.Ho.refusal(Fail{e}) == G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.unspecified()}} : G.Cause}
  & {Ho.Ho.refusal(Done{(G.HandoverResourceAllocationUnsuccessfulTransfer{cause, cd, cx}, cur)}) == Ng.Ngap.known_cause(cause) : G.Cause}
  & {Ho.Ho.refusal(Done{(G.HandoverResourceAllocationUnsuccessfulTransfer{G.Cause_choice_Extensions{ie}, cd, cx}, cur)}) == G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.unspecified()}} : G.Cause}

# TS 24.501 §6.3.3.2: the network tells the UE of a PDU session it releases.
# A release that cannot go at once, as the UE is in N2 handover or its
# renewal's Security Mode is pending, is owed (St.Phase.owed). Where keys name
# one row each (amf.indexes.unique), whatever the step, a release owed under k
# before it is still owed after it, or psi's PDU Session Release Command, sealed
# in turn under the NAS context k held before, is among the messages the step
# sends k, or no NAS message can go to the UE any more: its context is gone or
# holds no NAS security context, or one at a COUNT with no room (St.Ue.deaf).
# While the UE is in N2 handover after the step, pending or ended by its
# target's reset (St.Ue.steady), it is owed still.
law smf.releases.kept:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +psi: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +ho: {St.Ue.owes(Tb.Table.get(St.Ue, k, St.State.ues(st)), psi) == True{} : Bool}
  {Bool.or(St.Ue.owes(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))), psi), Bool.or(St.Ue.deaf(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))), Gs.Gsm.released_under(St.Ue.nas(Tb.Table.get(St.Ue, k, St.State.ues(st))), psi, Ng.Acts.nas(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy)))))) == True{} : Bool}
  & ({St.Ue.steady(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == False{} : Bool} -> {St.Ue.owes(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy)))), psi) == True{} : Bool})

# TS 23.502 §4.9.1.3.1 lets the AMF hold back N2 procedures unrelated to
# an N2 handover while it runs, and TS 24.501 §6.3.3.2 has the network tell
# the UE of a PDU session it releases. A session dropped after its Accept
# while its UE's handover is pending is deleted at the UPF at once and owed
# to the UE (smf.establish.failure_releases), and the UE is told once the
# handover's route is fixed, not before, under the NAS context it holds
# then: no step before loses one (smf.releases.kept). Where keys name one row
# each (amf.indexes.unique), for the context under k in N2 handover owing the
# releases owed, the steps of the target asking that the context have its
# SUPI, as every one holding a NAS security context has
# (amf.contexts.identified):
# - Handover Cancel from its owner, Handover Failure from the target asked,
#   and the guard firing are exactly Ho.Ho.back: Registered at the source,
#   each release owed sent to it in turn between the procedure's own actions,
#   its guard stopped;
# - where the releases leave the context no room, so that nothing more can be
#   told to the UE, a handover its owner or its guard ended releases the UE
#   there, and one another association ended leaves it registered with its
#   guard running, which then releases it (nas_sec.spent_released), as a
#   message from one association leaves no other's UE without its NAS context
#   (amf.takeover.secured_only);
# - the target's association going down, or its NG Setup, ends every handover to
#   that association in one step, which sends no UE a NAS message
#   (amf.reset.bounded): owed nothing, the UE is Registered at the source, its
#   guard stopped; owed something, it keeps all it is owed, its handover no
#   longer pending (St.Gone), so nothing of it is the target's any more, and its
#   guard is started for 2 ms and runs until it fires
#   (amf.handover.gone_guarded): that is the guard firing above, the UE's own
#   step, which sends the releases to the source and nothing to the target;
# - Handover Notify sends them through the target first
#   (amf.handover.notify_releases);
# - each release is PDU Session Release Command #26 for its session, sealed
#   under the downlink COUNT after the one before, from the context's: in a
#   PDU Session Resource Release Command where the gNB holds the session's
#   resources, in DL NAS Transport where it holds none; at a COUNT with no
#   room (N.Nas.Count.room) none is sealed;
# - a session is owed once, however often it is added, and released once:
#   the step that ends the handover seals one release per identity listed,
#   the list owed or, at Handover Notify, St.Owed.add_all over it, which
#   lists none twice where the list owed did (amf.handover.owed_once), and
#   leaves the context owing nothing; a law speaks of one step,
#   so "never later" is stated by what that step leaves;
# - the kernel definitions these conjuncts name do what they say, unfolded,
#   so that changing one changes the law: St.Owed.has, St.Owed.add,
#   St.Owed.add_all, Gs.Gsm.holds, Ho.Ho.paid, Ho.Ho.back, Ho.Ho.settle,
#   Ng.Out.left, Ho.Ho.lost, the pending target and the released side of each
#   leg, and the parts of what was told.
law smf.handover.release_obligation:
  for +st: St.State
  for +entropy: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +source: U32
  for +leg: St.Leg
  for +owed: List<&2, U32>
  for +psi: U32
  for +q: U32
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +cause: G.Cause
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +v: GV.NGSetupRequest.View
  for +rkey: U32
  for +rassoc: U32
  for +rstream: U32
  for +rran: B.Bytes()
  for +held: Maybe<&2, List<&2, U32>>
  for +more: List<&2, U32>
  for +keys: N.Nas.Keys
  for +dl: N.Nas.Count
  for +ul: Maybe<&2, N.Nas.Count>
  for +side: Maybe<&2, St.Side>
  for +own: Bool
  for +p: St.Phase
  for +before: List<&2, Ng.Act>
  for +after: List<&2, Ng.Act>
  for +xs: List<&2, U32>
  for +ts: List<&2, St.Tunnel>
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +eg: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{u} : Maybe<&2, St.Ue>}
  for +eph: {St.Ue.phase(u) == St.Handover{ctx, nh, source, leg, owed} : St.Phase}
  ({St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool} -> {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 10, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.HandoverCancel.view(ies) == Done{GV.HandoverCancel.View{amf, ran, cause}} : Result<&2, &2, B.Err, GV.HandoverCancel.View>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>} -> {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, St.Ue>}
    -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == Ng.Step.of(st, Ho.Ho.back(True{}, k, u, ctx, nh, owed, St.Leg.side(leg), [Ng.UeSend{St.Ue.assoc(u), St.Ue.stream(u), k, Ho.Ho.cancel_ack(k, St.Ue.ran_id(u))}], List.append(&2, Ng.Act, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.handover_cancelled())), [Ng.Note{F.Info{}, "NGAP: Handover Cancel; the target released"}]))) : Ng.Step()})
  & ({leg == St.Asked{assoc} : St.Leg} -> {St.Ue.identified(Some{u}) == True{} : Bool} -> {U32.is_eq(St.Ue.assoc(u), assoc) == False{} : Bool} -> {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool} -> {Fr.Pdu.read(bytes) == Done{Fr.Pdu{2, 13, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.HandoverFailure.view(ies) == Done{GV.HandoverFailure.View{amf, cause, diag}} : Result<&2, &2, B.Err, GV.HandoverFailure.View>} -> {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
    -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == Ng.Step.of(st, Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, [Ho.Ho.preparation_failure(k, u, cause)], [Ng.Note{F.Warn{}, "NGAP: Handover Failure; Handover Preparation Failure sent to the source"}])) : Ng.Step()})
  & {Ke.Kernel.step(st, F.TimerFired{k}, entropy) == Ng.Step.of(st, Ho.Ho.back(True{}, k, u, ctx, nh, owed, St.Leg.side(leg), Ho.Ho.expiry(k, u, leg), [Ng.Note{F.Warn{}, Ho.Ho.expiry_note(leg)}])) : Ng.Step()}
  & ({St.Leg.pending(leg) == Some{assoc} : Maybe<&2, U32>} -> {St.Ue.identified(Some{u}) == True{} : Bool} -> {U32.is_eq(St.Ue.assoc(u), assoc) == False{} : Bool} ->
    (({owed == [] : List<&2, U32>} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy)))) == Some{St.Ue.with_phase(u, St.Registered{ctx, nh, None{}})} : Maybe<&2, St.Ue>} & Sigma<&2, &2, List<&2, Ng.Act>, pre => Sigma<&2, &2, List<&2, Ng.Act>, post => {Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy)) == List.append(&2, Ng.Act, pre, List.append(&2, Ng.Act, Ng.Out.acts(Ho.Ho.back(False{}, k, u, ctx, nh, [], None{}, Ho.Ho.lost(k, u, leg), [])), post)) : List<&2, Ng.Act>}>>)
    & ({owed == q <> more : List<&2, U32>} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy)))) == Some{St.Ue.with_phase(u, St.Handover{ctx, nh, St.Ue.assoc(u), St.Gone{}, q <> more})} : Maybe<&2, St.Ue>} & Sigma<&2, &2, List<&2, Ng.Act>, pre => Sigma<&2, &2, List<&2, Ng.Act>, post => {Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy)) == List.append(&2, Ng.Act, pre, List.append(&2, Ng.Act, List.append(&2, Ng.Act, Ho.Ho.lost(k, u, leg), [Ng.TimerStart{Some{k}, k, 2}]), post)) : List<&2, Ng.Act>}>>))
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 21, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.NGSetupRequest.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.NGSetupRequest.View>} ->
      ({owed == [] : List<&2, U32>} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == Some{St.Ue.with_phase(u, St.Registered{ctx, nh, None{}})} : Maybe<&2, St.Ue>} & Sigma<&2, &2, List<&2, Ng.Act>, pre => Sigma<&2, &2, List<&2, Ng.Act>, post => {Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == List.append(&2, Ng.Act, pre, List.append(&2, Ng.Act, Ng.Out.acts(Ho.Ho.back(False{}, k, u, ctx, nh, [], None{}, Ho.Ho.lost(k, u, leg), [])), post)) : List<&2, Ng.Act>}>>)
      & ({owed == q <> more : List<&2, U32>} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)))) == Some{St.Ue.with_phase(u, St.Handover{ctx, nh, St.Ue.assoc(u), St.Gone{}, q <> more})} : Maybe<&2, St.Ue>} & Sigma<&2, &2, List<&2, Ng.Act>, pre => Sigma<&2, &2, List<&2, Ng.Act>, post => {Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == List.append(&2, Ng.Act, pre, List.append(&2, Ng.Act, List.append(&2, Ng.Act, Ho.Ho.lost(k, u, leg), [Ng.TimerStart{Some{k}, k, 2}]), post)) : List<&2, Ng.Act>}>>)))
  & {St.Phase.pending(St.Handover{ctx, nh, source, St.Asked{assoc}, owed}) == Some{assoc} : Maybe<&2, U32>}
  & {St.Phase.pending(St.Handover{ctx, nh, source, St.Acked{assoc, ran, stream, ts}, owed}) == Some{assoc} : Maybe<&2, U32>}
  & {St.Phase.pending(St.Handover{ctx, nh, source, St.Gone{}, owed}) == None{} : Maybe<&2, U32>}
  & {St.Leg.side(St.Asked{assoc}) == Some{St.Side{assoc, None{}}} : Maybe<&2, St.Side>}
  & {St.Leg.side(St.Acked{assoc, ran, stream, ts}) == Some{St.Side{assoc, Some{ran}}} : Maybe<&2, St.Side>}
  & {St.Leg.side(St.Gone{}) == None{} : Maybe<&2, St.Side>}
  & {Ho.Ho.expiry(k, u, St.Gone{}) == [] : List<&2, Ng.Act>}
  & {Ho.Ho.drop(k, St.Gone{}, cause) == [] : List<&2, Ng.Act>}
  & {Gs.Gsm.releases_held(rkey, rassoc, rstream, rran, held, [], ctx) == (ctx, []) : Sigma<&2, &2, N.Nas.Ctx, _ => List<&2, Ng.Act>>}
  & ({N.Nas.Count.room(dl) == True{} : Bool} -> {Gs.Gsm.releases_held(rkey, rassoc, rstream, rran, held, q <> more, N.Ctx{keys, dl, ul}) == (Gs.Gsm.Told.ctx(Gs.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, N.Ctx{keys, N.Nas.Count.next(dl), ul})), Gs.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gs.Gsm.holds(q, held), N.Nas.seal(keys, N.Ciphered{}, N.Nas.downlink(), dl, Gs.Gsm.dl_transport(q, Gs.Gsm.release_command(q)))) <> Gs.Gsm.Told.acts(Gs.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, N.Ctx{keys, N.Nas.Count.next(dl), ul}))) : Sigma<&2, &2, N.Nas.Ctx, _ => List<&2, Ng.Act>>})
  & ({N.Nas.Count.room(dl) == False{} : Bool} -> {Gs.Gsm.releases_held(rkey, rassoc, rstream, rran, held, q <> more, N.Ctx{keys, dl, ul}) == Gs.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, N.Ctx{keys, dl, ul}) : Sigma<&2, &2, N.Nas.Ctx, _ => List<&2, Ng.Act>>})
  & {Gs.Gsm.release_in(rassoc, rstream, rkey, rran, q, True{}, bytes) == Ng.PduRelease{rassoc, rstream, rkey, rran, q, bytes} : Ng.Act}
  & {Gs.Gsm.release_in(rassoc, rstream, rkey, rran, q, False{}, bytes) == Ng.DlNas{rassoc, rstream, rkey, rran, bytes} : Ng.Act}
  & {St.Owed.has(q, St.Owed.add(q, more)) == True{} : Bool}
  & ({St.Owed.has(psi, more) == True{} : Bool} -> {St.Owed.has(psi, St.Owed.add(q, more)) == True{} : Bool})
  & ({St.Owed.has(q, more) == True{} : Bool} -> {St.Owed.add(q, more) == more : List<&2, U32>})
  & ({St.Owed.has(q, more) == False{} : Bool} -> {St.Owed.add(q, more) == List.append(&2, U32, more, [q]) : List<&2, U32>})
  & {St.Owed.has(q, []) == False{} : Bool}
  & {St.Owed.has(q, psi <> more) == Bool.or(U32.is_eq(psi, q), St.Owed.has(q, more)) : Bool}
  & {St.Owed.add_all([], more) == more : List<&2, U32>}
  & {St.Owed.add_all(q <> xs, more) == St.Owed.add_all(xs, St.Owed.add(q, more)) : List<&2, U32>}
  & ({St.Owed.distinct(more) == True{} : Bool} -> {St.Owed.distinct(St.Owed.add_all(xs, more)) == True{} : Bool})
  & {Gs.Gsm.holds(q, None{}) == True{} : Bool}
  & {Gs.Gsm.holds(q, Some{more}) == St.Owed.has(q, more) : Bool}
  & {Gs.Gsm.Told.ctx((ctx, before)) == ctx : N.Nas.Ctx}
  & {Gs.Gsm.Told.acts((ctx, before)) == before : List<&2, Ng.Act>}
  & {Ho.Ho.paid(k, u, owed, ctx) == Gs.Gsm.releases_held(k, St.Ue.assoc(u), St.Ue.stream(u), St.Ue.ran_id(u), None{}, owed, ctx) : Sigma<&2, &2, N.Nas.Ctx, _ => List<&2, Ng.Act>>}
  & {Ho.Ho.back(own, k, u, ctx, nh, owed, side, before, after) == (St.Rephase{k, Ng.Out.left(St.Registered{Gs.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, side}, Bool.or(Bool.not(own), N.Nas.Count.room(N.Nas.Ctx.dl(Gs.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)))))), None{}}, List.append(&2, Ng.Act, before, List.append(&2, Ng.Act, Gs.Gsm.Told.acts(Ho.Ho.paid(k, u, owed, ctx)), List.append(&2, Ng.Act, Ho.Ho.settle(k, u, N.Nas.Count.room(N.Nas.Ctx.dl(Gs.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)))), own), after)))) : Ng.GOut()}
  & {Ng.Out.left(p, True{}) == p : St.Phase}
  & {Ng.Out.left(p, False{}) == St.Releasing{St.Guard{0}} : St.Phase}
  & {Ho.Ho.settle(k, u, True{}, own) == [Ng.TimerCancel{k}] : List<&2, Ng.Act>}
  & {Ho.Ho.settle(k, u, False{}, True{}) == [Ng.Release{St.Ue.assoc(u), St.Ue.stream(u), k, St.Ue.ran_id(u), Ng.Ngap.nas_cause(G.CauseNas.unspecified())}, Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}] : List<&2, Ng.Act>}
  & {Ho.Ho.settle(k, u, False{}, False{}) == [Ng.TimerStart{Some{k}, k, Ng.Ue.guard_ms()}] : List<&2, Ng.Act>}
  & {Ho.Ho.lost(k, u, St.Asked{assoc}) == [Ho.Ho.preparation_failure(k, u, Ho.Ho.radio(G.CauseRadioNetwork.ho_failure_in_target_5GC_ngran_node_or_target_system()))] : List<&2, Ng.Act>}
  & {Ho.Ho.lost(k, u, St.Acked{assoc, ran, stream, ts}) == [] : List<&2, Ng.Act>}

# TS 38.413 §8.4.1.3, §10.4: a registered UE whose NAS context has no room left
# waits for the guard that releases it (nas_sec.spent_released), so a Handover
# Required for it, which would start that guard again, gets Handover
# Preparation Failure and changes no state, whatever target it names; a
# target that is another gNB, with no answer of it still to come, with cause
# message-not-compatible-with-receiver-state.
law amf.handover.spent_refused:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +ran: B.Bytes()
  for +k: U32
  for +u: St.Ue
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +side: Maybe<&2, St.Side>
  for +kind: G.HandoverType()
  for +hcause: G.Cause
  for +id: G.TargetID
  for +direct: Maybe<&2, G.DirectForwardingPathAvailability()>
  for +items: G.PDUSessionResourceListHORqd()
  for +container: B.Bytes()
  for +t: U32
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 12, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.HandoverRequired.view(ies) == Done{GV.HandoverRequired.View{amf, ran, kind, hcause, id, direct, items, container}} : Result<&2, &2, B.Err, GV.HandoverRequired.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eo: {Ng.Owner.of(Tb.Table.get(St.Ue, k, St.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, St.Ue>}
  for +eph: {St.Ue.phase(u) == St.Registered{ctx, nh, side} : St.Phase}
  for +er: {N.Nas.Count.room(N.Nas.Ctx.dl(ctx)) == False{} : Bool}
  Sigma<&2, &2, G.Cause, cause => {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ho.Ho.preparation_failure(k, u, cause), Ng.Note{F.Warn{}, "NGAP: Handover Required refused"}]) : Ng.Step()}>
  & ({Ho.Ho.target(st, Ho.Ho.intra_type(kind), Ho.Ho.node(id)) == Some{t} : Maybe<&2, U32>} -> {St.Side.unanswered(side, t) == False{} : Bool} -> {U32.is_eq(t, St.Ue.assoc(u)) == False{} : Bool} -> {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ho.Ho.preparation_failure(k, u, Ng.Ngap.protocol(G.CauseProtocol.message_not_compatible_with_receiver_state())), Ng.Note{F.Warn{}, "NGAP: Handover Required refused"}]) : Ng.Step()})

# TS 38.413 §8.4.1.3, §9.3.1.2: the AMF's own guard over an N2 handover (its
# step, smf.handover.release_obligation) reports the handover failed on the
# target side: Handover Preparation Failure to the source and the target's
# release before the acknowledgement, the target's release after it, each
# stated as the octets that go out, all with cause
# ho-failure-in-target-5GC-ngran-node-or-target-system; TNGRELOCprep and
# TNGRELOCoverall are the source's timers, and Handover Cancel keeps the cause
# the source gave.
law amf.handover.guard_cause:
  for +k: U32
  for +u: St.Ue
  for +t: U32
  for +r: B.Bytes()
  for +s: U32
  for +ts: List<&2, St.Tunnel>
  {Ng.Acts.render(Ho.Ho.expiry(k, u, St.Asked{t})) == [F.Action.send_make(St.Ue.assoc(u), St.Ue.stream(u), Fr.Pdu.write(Fr.Pdu{2, 12, 0, Ap.pack(Ap.Bit.write(False{}, 0n, Fr.Ies.write([Fr.Ie{10, 1, Ap.pack(G.AMF_UE_NGAP_ID.write(Ng.Ngap.big(k), 0n, []))}, Fr.Ie{85, 1, Ap.pack(G.RAN_UE_NGAP_ID.write(St.Ue.ran_id(u), 0n, []))}, Fr.Ie{15, 1, Ap.pack(G.Cause.write(G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.ho_failure_in_target_5GC_ngran_node_or_target_system()}}, 0n, []))}], 7n, [])))})), F.Action.send_make(t, 1, Fr.Pdu.write(Fr.Pdu{0, 41, 0, Ap.pack(Ap.Bit.write(False{}, 0n, Fr.Ies.write([Fr.Ie{114, 0, Ap.pack(G.UE_NGAP_IDs.write(G.UE_NGAP_IDs_aMF_UE_NGAP_ID{Ng.Ngap.big(k)}, 0n, []))}, Fr.Ie{15, 1, Ap.pack(G.Cause.write(G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.ho_failure_in_target_5GC_ngran_node_or_target_system()}}, 0n, []))}], 7n, [])))}))] : List<&2, F.Action>}
  & {Ng.Acts.render(Ho.Ho.expiry(k, u, St.Acked{t, r, s, ts})) == [F.Action.send_make(t, s, Fr.Pdu.write(Fr.Pdu{0, 41, 0, Ap.pack(Ap.Bit.write(False{}, 0n, Fr.Ies.write([Fr.Ie{114, 0, Ap.pack(G.UE_NGAP_IDs.write(G.UE_NGAP_IDs_uE_NGAP_ID_pair{G.UE_NGAP_ID_pair{Ng.Ngap.big(k), r, None{}}}, 0n, []))}, Fr.Ie{15, 1, Ap.pack(G.Cause.write(G.Cause_radioNetwork{Ap.Root{G.CauseRadioNetwork.ho_failure_in_target_5GC_ngran_node_or_target_system()}}, 0n, []))}], 7n, [])))}))] : List<&2, F.Action>}

# TS 23.502 §4.9.1.3.1 lets the AMF hold back procedures unrelated to an N2
# handover while it runs, and a UE in N2 handover keeps its NAS security
# context, though no NAS message goes to it (St.Phase.secured): the releases
# it is owed wait in the phase (smf.handover.release_obligation). Where keys
# name one row each (amf.indexes.unique), a step that leaves the UE under k in
# one, pending or ended by its target's reset with releases still owed, sends k
# no security protected NAS message.
law amf.handover.quiet:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +ep: {St.Ue.steady(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == False{} : Bool}
  {Ng.Acts.nas(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == [] : List<&2, B.Bytes()>}

# An association going down, or its NG Setup again, ends the wait of every UE in
# N2 handover to or from it in one step, whose actions go in one frame that
# the edge reads whole. So what a UE is owed does not go there:
# - no step of the two sends a UE a security protected NAS message;
# - its actions are at most one, two for each context and three for each session
#   held, however much the contexts are owed;
# - they are the same, octet by octet, whatever the contexts owed something are
#   owed (St.Ues.owing).
# The releases wait for a step of each UE's own (smf.handover.release_obligation).
law amf.reset.bounded:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +v: GV.NGSetupRequest.View
  for +k: U32
  for +psi: U32
  for +more: List<&2, U32>
  ({Ng.Acts.nas(k, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy))) == [] : List<&2, B.Bytes()>}
  & {Nat.is_le(List.length(&2, Ng.Act, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy))), 1n+Nat.add(St.Rows.times(St.Ue, 2n, St.State.ues(st)), St.Rows.times(St.Session, 3n, St.State.sessions(st)))) == True{} : Bool}
  & {Ke.Kernel.actions(Ke.Kernel.step(St.State.owing(psi <> more, st), F.NgapAssocDown{assoc}, entropy)) == Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapAssocDown{assoc}, entropy)) : List<&2, Ng.Act>})
  & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 21, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.NGSetupRequest.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.NGSetupRequest.View>} ->
    {Ng.Acts.nas(k, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))) == [] : List<&2, B.Bytes()>}
    & {Nat.is_le(List.length(&2, Ng.Act, Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy))), 1n+Nat.add(St.Rows.times(St.Ue, 2n, St.State.ues(st)), St.Rows.times(St.Session, 3n, St.State.sessions(st)))) == True{} : Bool}
    & {Ke.Kernel.actions(Ke.Kernel.step(St.State.owing(psi <> more, st), F.NgapData{assoc, stream, len, bytes}, entropy)) == Ke.Kernel.actions(Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) : List<&2, Ng.Act>})

# A UE whose handover ended by its target's reset with releases still owed
# (St.Phase.gone) waits for its guard, which then sends them
# (smf.handover.release_obligation), so in every state a step reaches that guard
# runs: a step that leaves a UE so, where it was not, leaves its guard running for
# 2 ms, and one that leaves it so and stops its guard starts it again after. Keys
# name one row each (amf.indexes.unique), and no session holds the key of a context
# (state.ids.free).
law amf.handover.gone_guarded:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +es: {Tb.Table.get(St.Session, k, St.State.sessions(st)) == None{} : Maybe<&2, St.Session>}
  for +ew: {St.Ue.gone(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool}
  {Bool.or(St.Ue.gone(Tb.Table.get(St.Ue, k, St.State.ues(st))), Ng.Acts.runs(k, 2, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy)))) == True{} : Bool}
  & ({Ng.Acts.stops(k, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool} -> {Ng.Acts.runs(k, 2, Ke.Kernel.actions(Ke.Kernel.step(st, ev, entropy))) == True{} : Bool})

# The step that ends an N2 handover, or completes a renewal, sends one release
# per identity its context lists (smf.handover.release_obligation,
# nas_sec.renewal_completes), so each is listed once, where keys name one row
# each (amf.indexes.unique): every step keeps the context under k so.
law amf.handover.owed_once:
  for +st: St.State
  for +ev: F.Evt
  for +entropy: B.Bytes()
  for +k: U32
  for +eu: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +eo: {St.Ue.owed_once(Tb.Table.get(St.Ue, k, St.State.ues(st))) == True{} : Bool}
  {St.Ue.owed_once(Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, ev, entropy))))) == True{} : Bool}

# TS 38.413 §8.3.3: the side an N2 handover released, the source after
# Handover Notify or the target after a cancel or the guard firing, answers
# its UE Context Release Command with UE Context Release Complete. That
# Complete, from an association that no longer owns the UE, changes no state,
# so no UE changes owner, and its only action is a log line: no Error
# Indication.
law amf.handover.released_side_completes:
  for +st: St.State
  for +entropy: B.Bytes()
  for +assoc: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +amf: B.Bytes()
  for +k: U32
  for +ran: B.Bytes()
  for +uli: Maybe<&2, G.UserLocationInformation>
  for +rel: Maybe<&2, G.PDUSessionResourceListCxtRelCpl()>
  for +diag: Maybe<&2, G.CriticalityDiagnostics>
  for +ue: St.Ue
  for +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{1, 41, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}
  for +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}
  for +ev: {GV.UEContextReleaseComplete.view(ies) == Done{GV.UEContextReleaseComplete.View{amf, ran, uli, rel, diag}} : Result<&2, &2, B.Err, GV.UEContextReleaseComplete.View>}
  for +eid: {Ng.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}
  for +eu: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{ue} : Maybe<&2, St.Ue>}
  for +ea: {U32.is_eq(St.Ue.assoc(ue), assoc) == False{} : Bool}
  for +er: {St.Phase.released(St.Ue.phase(ue), assoc, ran) == True{} : Bool}
  for +eup: {St.Assocs.has(assoc, St.State.assocs(st)) == True{} : Bool}
  {Ke.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [Ng.Note{F.Info{}, "NGAP: UE Context Release Complete from the side a handover released"}]) : Ng.Step()}

# TS 38.413 §8.7.1.1: an association going down, or its NG Setup, which
# re-initialises its UE-related contexts as NG Reset does (this profile
# negotiates no retention), is taken to leave no answer from it on its way: so
# it is once the association has gone down, but for NG Setup only within one
# SCTP stream. NG Setup comes on the non-UE-associated stream and a Handover
# Request Acknowledge on a UE-associated one, and SCTP orders no message across
# streams, so a gNB that sends NG Setup again without restarting SCTP while an
# acknowledgement is in flight can have that acknowledgement taken for a later
# attempt's (loop/decisions.md). A context another association owns, registered
# with the side its last N2 handover released on that association, answered or
# not, keeps its row, its NAS security context and its {NH, NCC}, and keeps no
# side: a Handover Required may name that association again, which
# amf.handover.responses_correlated refuses until then. A context registered
# with a side on another association is left as it was. Keys name one row each
# (amf.indexes.unique); the side is forgotten where the context has its SUPI,
# as every context holding a NAS security context has
# (amf.contexts.identified).
law amf.handover.reset_released_side:
  for +st: St.State
  for +entropy: B.Bytes()
  for +t: U32
  for +stream: U32
  for +len: U32
  for +bytes: B.Bytes()
  for +crit: U32
  for +value: B.Bytes()
  for +ies: List<&2, Fr.Ie>
  for +c: Ap.Cur
  for +v: GV.NGSetupRequest.View
  for +k: U32
  for +u: St.Ue
  for +ctx: N.Nas.Ctx
  for +nh: St.Nh
  for +a: U32
  for +r: Maybe<&2, B.Bytes()>
  for +e: {St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  for +eu: {Tb.Table.get(St.Ue, k, St.State.ues(st)) == Some{u} : Maybe<&2, St.Ue>}
  for +eo: {U32.is_eq(St.Ue.assoc(u), t) == False{} : Bool}
  ({St.Ue.phase(u) == St.Registered{ctx, nh, Some{St.Side{t, r}}} : St.Phase} -> {St.Ue.identified(Some{u}) == True{} : Bool} ->
    {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapAssocDown{t}, entropy)))) == Some{St.Ue.with_phase(u, St.Registered{ctx, nh, None{}})} : Maybe<&2, St.Ue>}
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 21, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.NGSetupRequest.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.NGSetupRequest.View>} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{t, stream, len, bytes}, entropy)))) == Some{St.Ue.with_phase(u, St.Registered{ctx, nh, None{}})} : Maybe<&2, St.Ue>}))
  & ({St.Ue.phase(u) == St.Registered{ctx, nh, Some{St.Side{a, r}}} : St.Phase} -> {U32.is_eq(a, t) == False{} : Bool} ->
    {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapAssocDown{t}, entropy)))) == Some{u} : Maybe<&2, St.Ue>}
    & ({Fr.Pdu.read(bytes) == Done{Fr.Pdu{0, 21, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>} -> {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)} -> {GV.NGSetupRequest.view(ies) == Done{v} : Result<&2, &2, B.Err, GV.NGSetupRequest.View>} -> {Tb.Table.get(St.Ue, k, St.State.ues(Ke.Kernel.state(Ke.Kernel.step(st, F.NgapData{t, stream, len, bytes}, entropy)))) == Some{u} : Maybe<&2, St.Ue>}))

# kernel: whole traces
# --------------------

# The state the kernel is in after a list of inputs, each with the entropy the
# edge attached to it, as kernel/main.bend steps through them.
def Trace.next(+st: St.State, i: F.Input) -> St.State:
  match i:
    case F.Input{entropy, event}:
      Ke.Kernel.state(Ke.Kernel.step(st, event, entropy))

def Trace.run(trace: List<&2, F.Input>, +st: St.State) -> St.State:
  match trace:
    case Nil{}:
      st
    case i <> more:
      Trace.run(more, Trace.next(st, i))

# The invariants of the state that the laws above prove step by step, together:
# the configuration is valid (kernel.config.valid); no two contexts share an
# identity (amf.indexes.unique) and each holds the identities its phase calls
# for (amf.contexts.identified); every session belongs to a context but while
# the UPF deletes it (amf.sessions.owned); no context is stored Created
# (amf.contexts.never_created) and each is owned by an association with NG
# Setup done (amf.contexts.set_up); context and session keys and guard timers
# stay apart (state.ids.free); the UPF knows a session exactly when it is past
# Creating (smf.sessions.known); the Accept a session holds is bounded
# (smf.accept.bounded); no two sessions share an identity (smf.ip_pool.unique);
# a context in handover is owned by one source (amf.handover.single_owner); a
# context retired by a renewal was last sent the Security Mode Command
# (nas_sec.renewal_quiet); and each context lists each session release it owes
# once (amf.handover.owed_once). Every premise a law above takes of the whole
# state before a step is one of these; the others are conditions on the event
# or on one row.
def Trace.WellFormed(+st: St.State) -> Type:
  (@c: St.Cfg -> {St.State.config(st) == Some{c} : Maybe<&2, St.Cfg>} -> {St.Cfg.valid(c) == True{} : Bool})
  & ({St.Ues.unique(St.State.ues(st)) == True{} : Bool}
  & ({St.Ues.identified(St.State.ues(st)) == True{} : Bool}
  & ({St.Sessions.owned(St.State.sessions(st), St.State.ues(st)) == True{} : Bool}
  & ({St.Ues.guarded(St.State.ues(st)) == True{} : Bool}
  & ({St.Ues.set_up(St.State.ues(st), St.State.assocs(st)) == True{} : Bool}
  & ({St.Ids.free(St.State.ues(st), St.State.sessions(st)) == True{} : Bool}
  & ({St.Sessions.known(St.State.sessions(st)) == True{} : Bool}
  & ({Gs.Gsm.bounded(St.State.sessions(st)) == True{} : Bool}
  & ({St.Sessions.unique(St.State.sessions(st)) == True{} : Bool}
  & ({St.Ues.single(St.State.ues(st)) == True{} : Bool}
  & ((@k: U32 -> {Ng.Fresh.commanded(Tb.Table.get(St.Ue, k, St.State.ues(st))) == True{} : Bool})
  & (@k: U32 -> {St.Ue.owed_once(Tb.Table.get(St.Ue, k, St.State.ues(st))) == True{} : Bool}))))))))))))

# Every state the kernel reaches from its initial state, by any inputs, is well
# formed, so every law above that assumes one of these invariants of the state
# before a step holds at every step of every run.
law kernel.trace.well_formed:
  for +trace: List<&2, F.Input>
  Trace.WellFormed(Trace.run(trace, St.State.initial()))
