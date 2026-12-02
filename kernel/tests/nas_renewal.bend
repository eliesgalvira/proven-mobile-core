import Base
import ../bytes.bend as B
import ../ngap/frame.bend as Fr
import ../ngap/gen/types.bend as G
import ../ngap/gen/views.bend as W
import ../nas/security.bend as Sec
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
      S.Tx.apply(S.Rephase{1, mk(Sec.Ctx{k, dl, ul}, nh)}, st)
    case _ _:
      st

def with_counts(+st: S.State, mk: Sec.Nas.Ctx -> S.Nh -> S.Phase, dl: Sec.Nas.Count, ul: Maybe<&2, Sec.Nas.Count>) -> S.State:
  with_ctx(st, mk, dl, ul, S.Ue.nas(A.ue1(st)), S.Ue.nh(A.ue1(st)))

def registered_at(+st: S.State, dl: Sec.Nas.Count, ul: Maybe<&2, Sec.Nas.Count>) -> S.State:
  with_counts(st, c => nh => S.Registered{c, nh, None{}}, dl, ul)

def switching_at(+st: S.State, dl: Sec.Nas.Count, ul: Maybe<&2, Sec.Nas.Count>) -> S.State:
  with_counts(st, c => nh => S.Switching{S.Guard{0}, c, nh, []}, dl, ul)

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
    C.Check.report("nas_sec.downlink_fresh: the Security Mode Command under new keys from 0 is the renewal's case, the old context retired as it was; without it the step would break the law", Bool.and(A.okay(st_r, 1, o_k), Bool.not(A.fresh(st_r, 1, o_k))))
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
    C.Check.report("a wrong RES* in the renewal: Authentication Reject, then UE Context Release Command", Bool.and(A.phase_is(K.Kernel.state(o_f), "releasing"), Bool.and(U32.is_eq(A.nas_type(dl(o_f)), 88), has_pdu(K.Kernel.frames(o_f), 41))))
    +o_rej : N.Step() = step(st_k, A.data(1, A.uplink(ran, uli, ue_at(fresh, Sec.Nas.Count.zero(), [126, 0, 95, 23]))))
    C.Check.report("Security Mode Reject in the renewal: UE Context Release Command", Bool.and(A.phase_is(K.Kernel.state(o_rej), "releasing"), has_pdu(K.Kernel.frames(o_rej), 41)))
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
