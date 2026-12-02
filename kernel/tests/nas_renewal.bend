import Base
import ../bytes.bend as B
import ../ngap/frame.bend as Fr
import ../ngap/gen/types.bend as G
import ../ngap/gen/views.bend as W
import ../nas/security.bend as Sec
import ../nas/mm.bend as Mm
import ../nas/ie.bend as I
import ../crypto/milenage.bend as Mil
import ../ausf.bend as Au
import ../table.bend as Tb
import ../frame.bend as F
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./vectors/capture-vectors.bend as Capture
import ./lib/amf.bend as A
import ./lib/pfcp.bend as Pc

# Ticket 46: a NAS COUNT never wraps under one key. On the captured
# registration and PDU Session Establishment Request, UE 1's context is set
# near the end of its COUNTs: a downlink or uplink COUNT at 0xFFFF00 renews
# the keys (Authentication Request under the keys in force, then Security
# Mode under new ones), the UE keeping its session; a renewal that fails, or
# a COUNT that runs out, releases the UE, and nothing is sealed at 0xFFFFFF.

# Entropy with the captured RAND, TEID and CP SEID.
def entropy() -> B.Bytes():
  [45, 202, 228, 29, 52, 210, 168, 148, 210, 151, 160, 24, 229, 85, 66, 153, 0, 0, 0, 0, 0, 0, 199, 196, 0, 0, 1, 210, 0, 0, 0, 0]

def step(st: S.State, ev: F.Evt) -> N.Step():
  K.Kernel.step(st, ev, entropy())

# The keys the capture's registration took into use.
def keys() -> Sec.Nas.Keys:
  Sec.Keys{A.k_nas_int(), A.k_nas_enc(), Sec.Nea0{}, Sec.Nia2{}, 1}

def ue_at(+k: Sec.Nas.Keys, +c: Sec.Nas.Count, plain: B.Bytes()) -> B.Bytes():
  Sec.Nas.seal(k, Sec.Ciphered{}, Sec.Nas.uplink(), c, plain)

# UE 1 put in phase mk makes of its context with the COUNTs given.
def with_ctx(+st: S.State, mk: Sec.Nas.Ctx -> S.Nh -> S.Phase, dl: Sec.Nas.Count, ul: Maybe<&2, Sec.Nas.Count>, c: Maybe<&2, Sec.Nas.Ctx>, n: Maybe<&2, S.Nh>) -> S.State:
  match c n:
    case Some{Sec.Ctx{k, d, u}} Some{nh}:
      S.Tx.apply(S.Rephase{1, mk(Sec.Ctx{k, dl, ul}, nh), None{}}, st)
    case _ _:
      st

def with_counts(+st: S.State, mk: Sec.Nas.Ctx -> S.Nh -> S.Phase, dl: Sec.Nas.Count, ul: Maybe<&2, Sec.Nas.Count>) -> S.State:
  with_ctx(st, mk, dl, ul, S.Ue.nas(A.ue1(st)), S.Ue.nh(A.ue1(st)))

def registered_at(+st: S.State, dl: Sec.Nas.Count, ul: Maybe<&2, Sec.Nas.Count>) -> S.State:
  with_counts(st, c => nh => S.Registered{c, nh, None{}}, dl, ul)

def switching_at(+st: S.State, dl: Sec.Nas.Count, ul: Maybe<&2, Sec.Nas.Count>) -> S.State:
  with_counts(st, c => nh => S.Switching{c, nh, []}, dl, ul)

def keys_in(c: Maybe<&2, Sec.Nas.Ctx>) -> Sec.Nas.Keys:
  match c:
    case Some{Sec.Ctx{k, d, u}}:
      k
    case None{}:
      keys()

def keys_of(st: S.State) -> Sec.Nas.Keys:
  keys_in(S.Ue.nas(A.ue1(st)))

# UE 1's context: keys k, downlink COUNT dl, uplink COUNT ul.
def ctx_in(c: Maybe<&2, Sec.Nas.Ctx>, +k: Sec.Nas.Keys, +dl: Sec.Nas.Count, +ul: Sec.Nas.Count) -> Bool:
  match c:
    case Some{Sec.Ctx{k2, d2, Some{u2}}}:
      Bool.and(Sec.Nas.Keys.same(k, k2), Bool.and(Sec.Nas.Count.same(dl, d2), Sec.Nas.Count.same(ul, u2)))
    case _:
      False{}

def ctx_is(st: S.State, +k: Sec.Nas.Keys, +dl: Sec.Nas.Count, +ul: Sec.Nas.Count) -> Bool:
  ctx_in(S.Ue.nas(A.ue1(st)), k, dl, ul)

def ngksi_in(m: Maybe<&2, S.Ue>) -> U32:
  match m:
    case Some{u}:
      S.Ue.ngksi(u)
    case None{}:
      9

def ngksi(st: S.State) -> U32:
  ngksi_in(A.ue1(st))

# The first NAS message a step sends in DL NAS Transport, and its plaintext
# (NEA0 or integrity protection only).
def dl(+o: N.Step()) -> B.Bytes():
  A.nas_of(A.first_bytes(A.sends(K.Kernel.frames(o))))

def plain(+m: B.Bytes()) -> B.Bytes():
  List.drop(&2, U32, m, 7n)

def has_pdu(ss: List<&2, F.Action>, +code: U32) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case F.NgapSend{assoc, stream, len, bytes} <> more:
      Bool.or(A.pdu_is(Fr.Pdu.read(bytes), Fr.Pdu.initiating(), code), has_pdu(more, code))
    case a <> more:
      has_pdu(more, code)

# A UE Context Release Command, with nothing sealed for UE 1.
def released_bare(+o: N.Step()) -> Bool:
  Bool.and(A.phase_is(K.Kernel.state(o), "releasing"), Bool.and(has_pdu(K.Kernel.frames(o), 41), Nat.is_eq(List.length(&2, B.Bytes(), N.Acts.nas(1, K.Kernel.actions(o))), 0n)))

# The same, and no DL NAS Transport either: no Authentication Reject, which
# goes unprotected.
def released_quiet(+o: N.Step()) -> Bool:
  Bool.and(released_bare(o), Bool.not(has_pdu(K.Kernel.frames(o), 4)))

# A 5GMM message with no optional IE.
def bare(r: Result<&2, &2, B.Err, Mm.Mm>) -> Bool:
  match r:
    case Done{Mm.Mm{mt, fields, Nil{}}}:
      True{}
    case _:
      False{}

def quiet(+o: N.Step()) -> Bool:
  Nat.is_eq(List.length(&2, B.Bytes(), Pc.pfcp_sends(K.Kernel.frames(o))), 0n)

def flip_last(bs: B.Bytes()) -> B.Bytes():
  match bs:
    case Nil{}:
      []
    case b <> Nil{}:
      [U32.xor(b, 1)]
    case b <> rest:
      b <> flip_last(rest)

def xor(xs: B.Bytes(), ys: B.Bytes()) -> B.Bytes():
  match xs ys:
    case x <> xt y <> yt:
      U32.xor(x, y) <> xor(xt, yt)
    case _ _:
      []

# Authentication Failure with the cause given; #21 with the AUTS a UE
# holding sqn_ms computes for rand (TS 33.102 §6.3.3).
def auth_failure(cause: U32) -> B.Bytes():
  Mm.Mm.write(Mm.Mm{Mm.AuthenticationFailure{}, [I.FByte{cause}], []})

def synch_failure(+rand: B.Bytes(), +sqn_ms: B.Bytes()) -> B.Bytes():
  Mm.Mm.write(Mm.Mm{Mm.AuthenticationFailure{}, [I.FByte{21}], [I.Ie{48, I.Tlv{}, 14, List.append(&2, U32, xor(sqn_ms, Mil.milenage.f5_star(A.k(), A.opc(), rand)), Mil.milenage.f1_star(A.k(), A.opc(), rand, sqn_ms, [0, 0]))}]})

def rand_of(+plain: B.Bytes()) -> B.Bytes():
  List.take(&2, U32, List.drop(&2, U32, plain, 8n), 16n)

# The RES* a UE holding the subscription's key answers the vector the AMF
# draws for UE 1 next: its SQN the one the subscriber holds, the RAND the
# entropy's first sixteen octets.
def supi_of(m: Maybe<&2, B.Digits()>) -> B.Digits():
  match m:
    case Some{d}:
      d
    case None{}:
      []

def seq_of(m: Maybe<&2, S.Session>) -> U32:
  match m:
    case Some{t}:
      S.Session.seq(t)
    case None{}:
      0

def res_sub(m: Maybe<&2, Au.Subscriber>, +snn: B.Bytes()) -> B.Bytes():
  match m:
    case Some{sub}:
      Au.Av.xres_star(Au.Av.make(sub, snn, List.take(&2, U32, entropy(), 16n)))
    case None{}:
      []

def res_in(+st: S.State, m: Maybe<&2, S.Ue>, c: Maybe<&2, S.Cfg>) -> B.Bytes():
  match m c:
    case Some{u} Some{cf}:
      res_sub(Au.Subscribers.find(supi_of(S.Ue.supi(u)), S.State.subs(st)), Au.Ausf.snn(S.Cfg.plmn(cf)))
    case _ _:
      []

def auth_response(+st: S.State) -> B.Bytes():
  List.append(&2, U32, [126, 0, 87, 45, 16], res_in(st, A.ue1(st), S.State.config(st)))

# Deregistration Request (TS 24.501 §8.2.12): type in the low nibble, our 5G-GUTI.
def deregistration(kind: U32) -> B.Bytes():
  [126, 0, 69, kind, 0, 11, 242, 0, 241, 16, 2, 0, 64, 0, 0, 0, 0]

def nas_count(+o: N.Step()) -> Nat:
  List.length(&2, B.Bytes(), N.Acts.nas(1, K.Kernel.actions(o)))

def owes1(+st: S.State) -> Bool:
  S.Ue.owes(A.ue1(st), 1)

# UE 1's guard at its last retry.
def last_try_in(+st: S.State, m: Maybe<&2, S.Ue>) -> S.State:
  match m:
    case Some{u}:
      S.Tx.apply(S.Rephase{1, S.Phase.with_guard(S.Ue.phase(u), S.Guard{4}), None{}}, st)
    case None{}:
      st

def last_try(+st: S.State) -> S.State:
  last_try_in(st, A.ue1(st))

# Authentication Failure in the renewal's challenge (TS 24.501 §5.4.1.3.7):
# a Synch failure re-synchronises once, under the keys in force and the same
# ngKSI; any other cause releases the UE, with no Authentication Reject,
# which would make the UE count its USIM invalid for 5GS.
def failures(+ran: B.Bytes(), +uli: Maybe<&2, G.UserLocationInformation>, +st_r: S.State, +req: B.Bytes()) -> IO(Unit):
  do IO<Unit>:
    +o_s : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, synch_failure(rand_of(plain(req)), [0, 0, 0, 0, 9, 0])))))
    +req2 : B.Bytes() = dl(o_s)
    +st_s : S.State = K.Kernel.state(o_s)
    C.Check.report("Authentication Failure #21 with a valid AUTS in the renewal: a new Authentication Request from the UE's SQN, ciphered under the keys in force at the next COUNT, the same ngKSI, T3560 started", Bool.and(A.phase_is(st_s, "renewing"), Bool.and(U32.is_eq(A.nas_type(plain(req2)), 86), Bool.and(Sec.Nas.sealed(keys(), Sec.Count{65535, 1}, req2), Bool.and(Bool.not(B.bytes_eq(plain(req2), plain(req))), Bool.and(U32.is_eq(ngksi(st_s), 1), Nat.is_eq(A.timer_starts(K.Kernel.frames(o_s)), 1n)))))))
    C.Check.report("the re-synchronised challenge keeps nas_sec.downlink_fresh", A.fresh(st_r, 1, o_s))
    +o_a : N.Step() = step(st_s, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 12}, auth_response(st_s)))))
    C.Check.report("its Authentication Response: the renewal goes on, Security Mode Command under new keys at COUNT 0", Bool.and(A.phase_is(K.Kernel.state(o_a), "renewing"), Bool.and(U32.is_eq(A.nas_type(plain(dl(o_a))), 93), Sec.Nas.sealed(keys_of(K.Kernel.state(o_a)), Sec.Nas.Count.zero(), dl(o_a)))))
    +o_s2 : N.Step() = step(st_s, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 12}, synch_failure(rand_of(plain(req2)), [0, 0, 0, 0, 10, 0])))))
    C.Check.report("a second Synch failure: the UE released, no Authentication Reject", released_quiet(o_s2))
    +o_20 : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, auth_failure(20)))))
    C.Check.report("Authentication Failure #20 (MAC failure) in the renewal: the UE released, no Authentication Reject", released_quiet(o_20))
    +o_26 : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, auth_failure(26)))))
    C.Check.report("Authentication Failure #26 (non-5G authentication unacceptable) in the renewal: the UE released, no Authentication Reject", released_quiet(o_26))
    +o_21 : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, auth_failure(21)))))
    C.Check.report("Authentication Failure #21 without an AUTS: the UE released, no Authentication Reject", released_quiet(o_21))

# Security Mode Reject and Deregistration Request while the new Security
# Mode is pending: the UE protects Security Mode Reject with the context in
# force before (TS 24.501 §5.4.2.5); Deregistration aborts the renewal and
# proceeds (TS 24.501 §5.5.2.2.6).
def collisions(+ran: B.Bytes(), +uli: Maybe<&2, G.UserLocationInformation>, +st_r: S.State, +st_k: S.State) -> IO(Unit):
  do IO<Unit>:
    +fresh : Sec.Nas.Keys = keys_of(st_k)
    +o_rej : N.Step() = step(st_k, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 12}, [126, 0, 95, 23]))))
    C.Check.report("Security Mode Reject under the keys in force before the renewal: verified, the UE released", released_bare(o_rej))
    +o_dc : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, deregistration(1)))))
    C.Check.report("Deregistration Request during the renewal's challenge: Deregistration Accept ciphered under the keys in force, then UE Context Release Command, fresh", Bool.and(A.phase_is(K.Kernel.state(o_dc), "releasing"), Bool.and(B.bytes_eq(plain(dl(o_dc)), [126, 0, 70]), Bool.and(Sec.Nas.sealed(keys(), Sec.Count{65535, 1}, dl(o_dc)), Bool.and(has_pdu(K.Kernel.frames(o_dc), 41), A.fresh(st_r, 1, o_dc))))))
    +o_dn : N.Step() = step(st_k, A.data(1, A.uplink(ran, uli, ue_at(fresh, Sec.Nas.Count.zero(), deregistration(1)))))
    C.Check.report("Deregistration Request under the new keys while Security Mode is pending: Deregistration Accept under them at COUNT 1, then UE Context Release Command, fresh", Bool.and(A.phase_is(K.Kernel.state(o_dn), "releasing"), Bool.and(B.bytes_eq(plain(dl(o_dn)), [126, 0, 70]), Bool.and(Sec.Nas.sealed(fresh, Sec.Count{0, 1}, dl(o_dn)), Bool.and(has_pdu(K.Kernel.frames(o_dn), 41), A.fresh(st_k, 1, o_dn))))))
    +o_do : N.Step() = step(st_k, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 12}, deregistration(1)))))
    C.Check.report("Deregistration Request under the keys in force before, while Security Mode is pending: the UE released, nothing sealed", released_bare(o_do))
    +o_off : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, deregistration(9)))))
    C.Check.report("Deregistration Request, switch off, during the renewal: the UE released, nothing sealed", released_bare(o_off))

# UE 1 renewing with the keys in force replaced by k.
def holding(+st: S.State, +k: Sec.Nas.Keys, m: Maybe<&2, S.Ue>) -> S.State:
  match m:
    case Some{S.Ue{a, r, s, sp, t, rg, n, S.Renewing{g, Sec.Ctx{k0, d, u}, nh, step}, ld}}:
      S.Tx.apply(S.Rephase{1, S.Renewing{g, Sec.Ctx{k, d, u}, nh, step}, None{}}, st)
    case _:
      st

# The Authentication Response taken under keys in force k that seal, whole or
# in part, as the new ones would: the UE is released, nothing sealed, and
# nas_sec.downlink_fresh refuses the Security Mode Command under them.
def alike(+ran: B.Bytes(), +uli: Maybe<&2, G.UserLocationInformation>, +st_r: S.State, +st_k: S.State, +smc: B.Bytes(), +what: String, +k: Sec.Nas.Keys) -> IO(Unit):
  do IO<Unit>:
    +st : S.State = holding(st_r, k, A.ue1(st_r))
    C.Check.report("the keys in force the renewal's new ones but for " ++ what ++ ": the UE released, nothing sealed", released_quiet(step(st, A.data(1, A.uplink(ran, uli, ue_at(k, Sec.Count{0, 11}, auth_response(st_r)))))))
    C.Check.report("nas_sec.downlink_fresh refuses them as a renewal's: " ++ what, Bool.not(N.Fresh.okay(S.Ue.nas(A.ue1(st)), None{}, S.Ue.nas(A.ue1(st_k)), S.Ue.nas(A.ue1(st)), [smc])))

def alikes_of(+ran: B.Bytes(), +uli: Maybe<&2, G.UserLocationInformation>, +st_r: S.State, +st_k: S.State, +smc: B.Bytes(), new: Sec.Nas.Keys) -> IO(Unit):
  match new:
    case Sec.Keys{+ki, +ke, +ea, +ia, x}:
      do IO<Unit>:
        alike(ran, uli, st_r, st_k, smc, "the bearer, 33 for 1, of which the algorithms take five bits", Sec.Keys{ki, ke, ea, ia, 33})
        alike(ran, uli, st_r, st_k, smc, "the cipher key", Sec.Keys{ki, List.reverse(&2, U32, ke), ea, ia, 1})
        alike(ran, uli, st_r, st_k, smc, "the integrity key", Sec.Keys{List.reverse(&2, U32, ki), ke, ea, ia, 1})
        alike(ran, uli, st_r, st_k, smc, "an octet after each key's sixteen", Sec.Keys{List.append(&2, U32, ki, [0]), List.append(&2, U32, ke, [0]), ea, ia, 1})

# T3560 runs out in either step of the renewal (TS 24.501 §5.4.1.3.7 c,
# §5.4.2.7 b): the UE released, nothing sealed.
def expiries(+st_r: S.State, +st_k: S.State) -> IO(Unit):
  do IO<Unit>:
    C.Check.report("T3560 out of retries in the renewal's challenge: the UE released, nothing sealed", released_bare(step(last_try(st_r), F.TimerFired{1})))
    C.Check.report("T3560 out of retries while the renewal's Security Mode is pending: the UE released, nothing sealed", released_bare(step(last_try(st_k), F.TimerFired{1})))

# A 5GSM downlink message while the renewal's Security Mode is pending is
# held: the AMF starts ciphering under the new keys only on Security Mode
# Complete, and the UE deciphers with them from the Security Mode Command
# on (TS 33.501 §6.7.2). A session given up then is owed and released on
# Complete; an Accept the UPF allows then is not sent, the session deleted.
def held(+msgs: List<&2, V.Vec>, +ran: B.Bytes(), +uli: Maybe<&2, G.UserLocationInformation>, +st_set: S.State, +st_create: S.State) -> IO(Unit):
  do IO<Unit>:
    +st_r : S.State = K.Kernel.state(step(registered_at(st_set, Sec.Count{65535, 0}, Some{Sec.Count{0, 9}}), A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, [126, 0, 103, 1, 0, 6, 46, 2, 4, 193, 255, 255, 18, 2, 129])))))
    +st_k : S.State = K.Kernel.state(step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, A.hex_of(A.entry(19n, msgs), "plaintext_hex"))))))
    +fresh : Sec.Nas.Keys = keys_of(st_k)
    +o_g : N.Step() = step(st_k, F.TimerFired{Pc.session_timer(st_k)})
    +st_g : S.State = K.Kernel.state(o_g)
    C.Check.report("the session's guard fires while Security Mode is pending: its Session Deletion Request, nothing to the UE, the release owed", Bool.and(Nat.is_eq(List.length(&2, B.Bytes(), Pc.pfcp_sends(K.Kernel.frames(o_g))), 1n), Bool.and(Nat.is_eq(nas_count(o_g), 0n), Bool.and(owes1(st_g), A.phase_is(st_g, "renewing")))))
    +o_c : N.Step() = step(st_g, A.data(1, A.uplink(ran, uli, ue_at(fresh, Sec.Nas.Count.zero(), [126, 0, 94]))))
    C.Check.report("Security Mode Complete: registered under the new keys, the release owed in a PDU Session Resource Release Command sealed under them at COUNT 1, once, fresh", Bool.and(A.phase_is(K.Kernel.state(o_c), "registered"), Bool.and(Nat.is_eq(nas_count(o_c), 1n), Bool.and(has_pdu(K.Kernel.frames(o_c), 28), Bool.and(ctx_is(K.Kernel.state(o_c), fresh, Sec.Count{0, 2}, Sec.Count{0, 0}), A.fresh(st_g, 1, o_c))))))
    +st_rc : S.State = K.Kernel.state(step(registered_at(st_create, Sec.Count{65535, 0}, Some{Sec.Count{0, 9}}), A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, [126, 0, 103, 1, 0, 6, 46, 2, 4, 193, 255, 255, 18, 2, 129])))))
    +st_kc : S.State = K.Kernel.state(step(st_rc, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, A.hex_of(A.entry(19n, msgs), "plaintext_hex"))))))
    +o_e : N.Step() = step(st_kc, Pc.pfcp_event(Pc.with_seq(A.hex_of(A.entry(36n, msgs), "hex"), seq_of(Pc.session1(S.State.sessions(st_kc))))))
    C.Check.report("the UPF accepts the session's establishment while Security Mode is pending: no Accept sealed, the session deleted at the UPF", Bool.and(Nat.is_eq(nas_count(o_e), 0n), Bool.and(Nat.is_eq(List.length(&2, B.Bytes(), Pc.pfcp_sends(K.Kernel.frames(o_e))), 1n), A.phase_is(K.Kernel.state(o_e), "renewing"))))

# The same context under a second key: no reachable state holds one, and no
# law over a renewal may need that.
def twice(st: S.State) -> S.State:
  match st:
    case S.State{config, subs, assocs, (+k, +u) <> more, sessions, pfcp_seq, next_ue, n4}:
      S.State{config, subs, assocs, (k, u) <> (9, u) <> more, sessions, pfcp_seq, next_ue, n4}
    case other:
      other

def untouched(+o: N.Step()) -> Bool:
  Bool.and(Nat.is_eq(A.ue_count(K.Kernel.state(o)), 2n), Bool.and(Nat.is_eq(Pc.session_count(K.Kernel.state(o)), 1n), quiet(o)))

def in_place(+ran: B.Bytes(), +uli: Maybe<&2, G.UserLocationInformation>, +st0: S.State, +sm: B.Bytes(), +auth_resp: B.Bytes()) -> IO(Unit):
  do IO<Unit>:
    +o_d : N.Step() = step(twice(registered_at(st0, Sec.Count{65535, 0}, Some{Sec.Count{0, 9}})), A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, sm))))
    C.Check.report("the renewal's challenge changes its own row in place: no other row, session or PFCP message, even where another row holds the same SUPI", Bool.and(A.phase_is(K.Kernel.state(o_d), "renewing"), untouched(o_d)))
    +o_k : N.Step() = step(K.Kernel.state(o_d), A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, auth_resp))))
    C.Check.report("so does its Security Mode Command", Bool.and(U32.is_eq(A.nas_type(plain(dl(o_k))), 93), untouched(o_k)))
    +o_f : N.Step() = step(twice(registered_at(st0, Sec.Count{65535, 255}, Some{Sec.Count{0, 9}})), A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, sm))))
    C.Check.report("so does the release at a downlink COUNT with no room", Bool.and(released_bare(o_f), untouched(o_f)))

def owing(m: Maybe<&2, S.Ue>, owed: List<&2, U32>) -> S.Phase:
  match m:
    case Some{S.Ue{a, r, s, sp, t, rg, n, S.Renewing{g, c, nh, S.Rekey{old, o}}, d}}:
      S.Renewing{g, c, nh, S.Rekey{old, owed}}
    case _:
      S.Created{}

def swapped(m: Maybe<&2, S.Ue>) -> Maybe<&2, S.Ue>:
  match m:
    case Some{S.Ue{a, r, s, sp, t, rg, n, p, ld}}:
      Some{S.Ue{a, r, s, sp, t, rg, n, p, [126, 0, 93]}}
    case None{}:
      None{}

# What the laws over a pending Security Mode ask of a step.
def judged(+st_k: S.State, +o_k2: N.Step()) -> IO(Unit):
  do IO<Unit>:
    +u : Maybe<&2, S.Ue> = A.ue1(K.Kernel.state(o_k2))
    +other : B.Bytes() = Sec.Nas.seal(keys_of(st_k), Sec.IntegrityNew{}, Sec.Nas.downlink(), Sec.Count{0, 2}, [126, 0, 104])
    C.Check.report("nas_sec.renewal_quiet takes the Security Mode Command again and refuses any other message", Bool.and(N.Fresh.commanded(u), Bool.and(N.Fresh.command_only(u, N.Acts.nas(1, K.Kernel.actions(o_k2))), Bool.not(N.Fresh.command_only(u, [other])))))
    C.Check.report("it refuses a swapped command, and a plain message to the UE counts as one", Bool.and(N.Fresh.same_command(A.ue1(st_k), u), Bool.and(Bool.not(N.Fresh.same_command(swapped(A.ue1(st_k)), u)), Bool.and(Bool.not(N.Acts.plain(1, K.Kernel.actions(o_k2))), N.Acts.plain(1, [N.DlNas{1, 1, 1, [], [126, 0, 88]}])))))
    C.Check.report("amf.handover.owed_once refuses a pending Security Mode owing a release twice", Bool.and(S.Phase.owed_once(owing(u, [1])), Bool.not(S.Phase.owed_once(owing(u, [1, 1])))))

def rekeyed_last_in(+st: S.State, m: Maybe<&2, S.Ue>) -> S.State:
  match m:
    case Some{S.Ue{a, r, s, sp, t, rg, n, S.Renewing{g, Sec.Ctx{k, d, u}, nh, step}, ld}}:
      S.Tx.apply(S.Rephase{1, S.Renewing{g, Sec.Ctx{k, Sec.Count{65535, 255}, u}, nh, step}, None{}}, st)
    case _:
      st

# UE 1's new context at its last COUNT while its Security Mode is pending.
def rekeyed_last(+st: S.State) -> S.State:
  rekeyed_last_in(st, A.ue1(st))

# Security Mode Complete under a context that has no room left for the UE's
# release: the UE, registered again, could be told nothing.
def complete_last(+ran: B.Bytes(), +uli: Maybe<&2, G.UserLocationInformation>, +st_k: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = step(rekeyed_last(st_k), A.data(1, A.uplink(ran, uli, ue_at(keys_of(st_k), Sec.Nas.Count.zero(), [126, 0, 94]))))
    C.Check.report("Security Mode Complete with the new downlink COUNT at 0xFFFFFF: the UE released", released_bare(o))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +auth_resp : B.Bytes() = A.hex_of(A.entry(19n, msgs), "plaintext_hex")
    +view : Result<&2, &2, B.Err, W.InitialUEMessage.View> = W.InitialUEMessage.view(A.ies_of(Fr.Pdu.read(A.hex_of(A.entry(14n, msgs), "hex"))))
    +ran : B.Bytes() = A.ran_of(view)
    +uli : Maybe<&2, G.UserLocationInformation> = A.uli_of(view)
    +sm : B.Bytes() = [126, 0, 103, 1, 0, 6, 46, 2, 4, 193, 255, 255, 18, 2, 129]
    +st0 : S.State = K.Kernel.state(step(A.registered(msgs), A.data(1, A.hex_of(A.entry(30n, msgs), "hex"))))
    C.Check.report("the captured registration and PDU Session Establishment Request: UE 1 registered, one session", Bool.and(A.phase_is(st0, "registered"), Nat.is_eq(Pc.session_count(st0), 1n)))
    +last : Sec.Nas.Count = Sec.Count{65535, 255}
    +m_last : B.Bytes() = Sec.Nas.seal(keys(), Sec.Ciphered{}, Sec.Nas.downlink(), last, [126, 0, 104])
    C.Check.report("nas_sec.downlink_fresh refuses a message sealed at the last COUNT, 0xFFFFFF, whose successor 0x01000000 leaves the 24 bits", Bool.not(N.Fresh.holds(Some{Sec.Ctx{keys(), last, None{}}}, Some{Sec.Ctx{keys(), Sec.Nas.Count.next(last), None{}}}, [m_last])))
    C.Check.report("the COUNT after 0xFFFFFE is 0xFFFFFF, still inside the 24 bits", U32.is_eq(Sec.Nas.Count.value(Sec.Nas.Count.next(Sec.Count{65535, 254})), 16777215))
    +st_d : S.State = registered_at(st0, Sec.Count{65535, 0}, Some{Sec.Count{0, 9}})
    +o_d : N.Step() = step(st_d, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, sm))))
    +req : B.Bytes() = dl(o_d)
    +st_r : S.State = K.Kernel.state(o_d)
    C.Check.report("downlink COUNT at 0xFFFF00: the UE's next UL NAS Transport starts a renewal, an Authentication Request ciphered under the keys in force at that COUNT, T3560 started", Bool.and(A.phase_is(st_r, "renewing"), Bool.and(U32.is_eq(A.nas_type(plain(req)), 86), Bool.and(Sec.Nas.sealed(keys(), Sec.Count{65535, 0}, req), Nat.is_eq(A.timer_starts(K.Kernel.frames(o_d)), 1n)))))
    C.Check.report("the renewal's Authentication Request names the next ngKSI, 1", Bool.and(U32.is_eq(ngksi(st_r), 1), U32.is_eq(A.head_or(List.drop(&2, U32, plain(req), 3n)), 1)))
    C.Check.report("the 5GSM message the UL NAS Transport carried is left to the UE to send again; the session and the UE's AMF-UE-NGAP-ID kept, nas_sec.downlink_fresh kept", Bool.and(quiet(o_d), Bool.and(Nat.is_eq(Pc.session_count(st_r), 1n), Bool.and(Nat.is_eq(A.ue_count(st_r), 1n), A.fresh(st_d, 1, o_d)))))
    +o_t : N.Step() = step(st_r, F.TimerFired{1})
    C.Check.report("T3560 in the renewal: the Authentication Request again, ciphered at the next COUNT", Bool.and(A.phase_is(K.Kernel.state(o_t), "renewing"), Bool.and(B.bytes_eq(plain(dl(o_t)), plain(req)), Bool.and(Sec.Nas.sealed(keys(), Sec.Count{65535, 1}, dl(o_t)), A.fresh(st_r, 1, o_t)))))
    +o_k : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, auth_resp))))
    +smc : B.Bytes() = dl(o_k)
    +st_k : S.State = K.Kernel.state(o_k)
    +fresh : Sec.Nas.Keys = keys_of(st_k)
    C.Check.report("the Authentication Response: Security Mode Command integrity protected under new keys at COUNT 0, ngKSI 1, the algorithms kept", Bool.and(A.phase_is(st_k, "renewing"), Bool.and(B.bytes_eq(List.take(&2, U32, smc, 2n), [126, 3]), Bool.and(Sec.Nas.sealed(fresh, Sec.Nas.Count.zero(), smc), Bool.and(Bool.not(Sec.Nas.Keys.same(fresh, keys())), Bool.and(U32.is_eq(A.nas_type(plain(smc)), 93), B.bytes_eq(List.take(&2, U32, List.drop(&2, U32, plain(smc), 3n), 2n), [2, 1])))))))
    C.Check.report("the renewal's Security Mode Command asks for neither the IMEISV nor RINMR: the UE is registered", bare(Mm.Mm.read(plain(smc))))
    C.Check.report("nas_sec.downlink_fresh: the Security Mode Command under new keys from 0 is the renewal's case, the old context retired as it was; without it the step would break the law", Bool.and(A.okay(st_r, 1, o_k), Bool.not(A.fresh(st_r, 1, o_k))))
    +back : B.Bytes() = Sec.Nas.seal(keys(), Sec.IntegrityNew{}, Sec.Nas.downlink(), Sec.Nas.Count.zero(), plain(smc))
    +n1 : Sec.Nas.Count = Sec.Nas.Count.next(Sec.Nas.Count.zero())
    C.Check.report("nas_sec.downlink_fresh refuses the retired keys coming back as a renewal's new ones from COUNT 0, the new context retired in turn; it would take that step were nothing retired before", Bool.and(Bool.not(N.Fresh.okay(S.Ue.nas(A.ue1(st_k)), S.Ue.retired(A.ue1(st_k)), Some{Sec.Ctx{keys(), n1, None{}}}, S.Ue.nas(A.ue1(st_k)), [back])), N.Fresh.okay(S.Ue.nas(A.ue1(st_k)), None{}, Some{Sec.Ctx{keys(), n1, None{}}}, S.Ue.nas(A.ue1(st_k)), [back])))
    +o_k2 : N.Step() = step(st_k, F.TimerFired{1})
    C.Check.report("T3560 in Security Mode of the renewal: the Security Mode Command again under the new keys at COUNT 1", Bool.and(B.bytes_eq(plain(dl(o_k2)), plain(smc)), Sec.Nas.sealed(fresh, Sec.Count{0, 1}, dl(o_k2))))
    +o_c : N.Step() = step(st_k, A.data(1, A.uplink(ran, uli, ue_at(fresh, Sec.Nas.Count.zero(), [126, 0, 94]))))
    +st_c : S.State = K.Kernel.state(o_c)
    C.Check.report("Security Mode Complete under the new keys: registered under them, downlink COUNT 1, uplink COUNT 0, T3560 stopped, the session kept", Bool.and(A.phase_is(st_c, "registered"), Bool.and(ctx_is(st_c, fresh, Sec.Count{0, 1}, Sec.Count{0, 0}), Bool.and(Nat.is_eq(A.timer_cancels(K.Kernel.frames(o_c)), 1n), Nat.is_eq(Pc.session_count(st_c), 1n)))))
    +o_n : N.Step() = step(st_c, A.data(1, A.uplink(ran, uli, ue_at(fresh, Sec.Count{0, 1}, sm))))
    C.Check.report("the UE's 5GSM message again, under the new keys: read, its PFCP Session Establishment Request goes", Bool.and(Nat.is_eq(List.length(&2, B.Bytes(), Pc.pfcp_sends(K.Kernel.frames(o_n))), 1n), Nat.is_eq(Pc.session_count(K.Kernel.state(o_n)), 2n)))
    +o_old : N.Step() = step(st_c, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 12}, sm))))
    C.Check.report("a message under the retired keys after the renewal fails integrity and is dropped", Bool.and(quiet(o_old), A.phase_is(K.Kernel.state(o_old), "registered")))
    +o_f : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, flip_last(auth_resp)))))
    C.Check.report("a wrong RES* in the renewal: the UE released, no Authentication Reject", released_quiet(o_f))
    +o_nores : N.Step() = step(st_r, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, [126, 0, 87]))))
    C.Check.report("an Authentication Response without RES* in the renewal: the UE released, no Authentication Reject", released_quiet(o_nores))
    in_place(ran, uli, st0, sm, auth_resp)
    judged(st_k, o_k2)
    complete_last(ran, uli, st_k)
    failures(ran, uli, st_r, req)
    collisions(ran, uli, st_r, st_k)
    alikes_of(ran, uli, st_r, st_k, smc, fresh)
    expiries(st_r, st_k)
    +st_u : S.State = registered_at(st0, Sec.Count{0, 20}, Some{Sec.Count{65535, 0}})
    +o_u : N.Step() = step(st_u, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{65535, 1}, sm))))
    C.Check.report("uplink COUNT at 0xFFFF01: the renewal starts too, its Authentication Request at the downlink COUNT in force", Bool.and(A.phase_is(K.Kernel.state(o_u), "renewing"), Bool.and(Sec.Nas.sealed(keys(), Sec.Count{0, 20}, dl(o_u)), quiet(o_u))))
    +st_low : S.State = registered_at(st0, Sec.Count{65534, 255}, Some{Sec.Count{65534, 253}})
    +o_low : N.Step() = step(st_low, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{65534, 254}, sm))))
    C.Check.report("below the threshold the UL NAS Transport is read as before: its PFCP Session Establishment Request goes", Bool.and(A.phase_is(K.Kernel.state(o_low), "registered"), Nat.is_eq(List.length(&2, B.Bytes(), Pc.pfcp_sends(K.Kernel.frames(o_low))), 1n)))
    +st_y : S.State = registered_at(st0, Sec.Count{65535, 254}, Some{Sec.Count{0, 9}})
    +o_y : N.Step() = step(st_y, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, sm))))
    C.Check.report("downlink COUNT 0xFFFFFE: the Authentication Request goes at it, the last COUNT with room, and the context, left at 0xFFFFFF, releases the UE", Bool.and(Sec.Nas.sealed(keys(), Sec.Count{65535, 254}, dl(o_y)), Bool.and(A.phase_is(K.Kernel.state(o_y), "releasing"), has_pdu(K.Kernel.frames(o_y), 41))))
    +st_x : S.State = registered_at(st0, Sec.Count{65535, 255}, Some{Sec.Count{0, 9}})
    +o_x : N.Step() = step(st_x, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, sm))))
    C.Check.report("downlink COUNT 0xFFFFFF, whose successor 0x01000000 leaves the 24 bits: nothing is sealed, the UE is released", released_bare(o_x))
    +st_s : S.State = switching_at(st0, Sec.Count{65535, 0}, Some{Sec.Count{0, 9}})
    +o_s : N.Step() = step(st_s, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 10}, sm))))
    C.Check.report("a COUNT due while a Path Switch is pending: no renewal starts, nothing is sent", Bool.and(A.phase_is(K.Kernel.state(o_s), "switching"), Bool.and(quiet(o_s), Nat.is_eq(List.length(&2, F.Action, A.sends(K.Kernel.frames(o_s))), 0n))))
    +st_b : S.State = registered_at(K.Kernel.state(o_s), Sec.Count{65535, 0}, Some{Sec.Count{0, 10}})
    +o_b : N.Step() = step(st_b, A.data(1, A.uplink(ran, uli, ue_at(keys(), Sec.Count{0, 11}, sm))))
    C.Check.report("registered again with the COUNT still due: the UE's next UL NAS Transport starts the renewal", Bool.and(A.phase_is(K.Kernel.state(o_b), "renewing"), Sec.Nas.sealed(keys(), Sec.Count{65535, 0}, dl(o_b))))
    +o0 : N.Step() = step(A.registered(msgs), A.data(1, A.hex_of(A.entry(30n, msgs), "hex")))
    +st_set : S.State = K.Kernel.state(step(K.Kernel.state(o0), Pc.pfcp_event(Pc.with_seq(A.hex_of(A.entry(36n, msgs), "hex"), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o0)))))))
    held(msgs, ran, uli, st_set, K.Kernel.state(o0))
