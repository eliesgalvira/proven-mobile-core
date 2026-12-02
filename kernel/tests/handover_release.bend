import Base
import ../bytes.bend as B
import ../aper.bend as Ap
import ../ngap/gen/types.bend as G
import ../pfcp.bend as Pf
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../smf/n4.bend as Up
import ../amf/ngap.bend as N
import ../nas/security.bend as Sec
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./lib/amf.bend as A
import ./lib/pfcp.bend as Pc
import ./lib/handover.bend as H
import ./vectors/capture-handover.bend as Capture
import ./vectors/hand-ngap-handover.bend as Hand

# A PDU session dropped after its Accept while the UE is in N2 handover
# (ticket 47). After the capture's Xn handover the UE is on gNB 2 with its
# active session A (PDU session identity 1, which makes the handover
# eligible), and session B (2) whose Accept went out in a PDU Session
# Resource Setup Request still waits for gNB 2's answer. A Handover Required
# from gNB 2 asks gNB 1; then B's guard fires. The UPF deletes B at once; the
# UE is told once the handover's route is fixed, exactly once, under the next
# downlink COUNT (TS 23.502 §4.9.1.3.1, §4.3.4.2; TS 24.501 §6.3.3.2).

def ours(+pdu: B.Bytes()) -> B.Bytes():
  H.with_ie(10, G.AMF_UE_NGAP_ID.write([1], 0n, []), pdu)

# The first session copied as session psi in phase q, its key, address,
# TEID and sequence number moved on by psi.
def copied(+psi: U32, q: S.SPhase, ss: Tb.Table(S.Session)) -> Tb.Table(S.Session):
  match ss:
    case (+k, S.Session{S.SId{+ue, +p, +ip, +teid}, S.SVar{+up, +seq, ph}}) <> more:
      (k, S.Session{S.SId{ue, p, ip, teid}, S.SVar{up, seq, ph}}) <> (U32.add(k, U32.add(psi, psi)), S.Session{S.SId{ue, psi, U32.add(ip, psi), U32.add(teid, psi)}, S.SVar{up, U32.add(seq, U32.mul(psi, 100)), q}}) <> more
    case _:
      ss

def with_copy(+st: S.State, +psi: U32, q: S.SPhase) -> S.State:
  match st:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      S.State{config, subs, assocs, ues, copied(psi, q, sessions), pfcp_seq, next_ue, n4}

# Session psi being set up at the gNB.
def with_setting(+st: S.State, +psi: U32) -> S.State:
  with_copy(st, psi, S.Setting{S.Guard{0}, 1})

# The guard of session psi, its key.
def guard_of(+psi: U32) -> U32:
  U32.add(2, U32.add(psi, psi))

# The sequence number of session psi's PFCP request, as copied from the first.
def seq_at(+psi: U32, m: Maybe<&2, S.Session>) -> U32:
  match m:
    case Some{S.Session{id, S.SVar{up, seq, ph}}}:
      seq
    case None{}:
      0

# The UPF refuses session psi's Session Modification.
def refused(+st: S.State, +psi: U32) -> F.Evt:
  Pc.pfcp_event(Up.N4.msg(Pf.Type.session_modification_response(), Some{[0, 0, 0, 0, 0, 0, 0, 0]}, seq_at(psi, Tb.Table.get(S.Session, guard_of(psi), S.State.sessions(st))), [Up.N4.byte(Pf.Ie.cause(), 64)]))

# The target's acknowledgement admitting session psi too.
def admit_leg(+psi: U32, l: S.Leg) -> S.Leg:
  match l:
    case S.Acked{t, r, s, ts}:
      S.Acked{t, r, s, List.append(&2, S.Tunnel, ts, [S.Tunnel{psi, 7, [10, 33, 0, 30]}])}
    case other:
      other

def admit_phase(+psi: U32, p: S.Phase) -> S.Phase:
  match p:
    case S.Handover{ctx, nh, source, leg, owed}:
      S.Handover{ctx, nh, source, admit_leg(psi, leg), owed}
    case other:
      other

def admit_ue(+psi: U32, m: Maybe<&2, S.Ue>, ues: Tb.Table(S.Ue)) -> Tb.Table(S.Ue):
  match m:
    case Some{u}:
      S.Ues.rephase(1, admit_phase(psi, S.Ue.phase(u)), None{}, ues)
    case None{}:
      ues

def admit(+psi: U32, st: S.State) -> S.State:
  match st:
    case S.State{config, subs, assocs, +ues, sessions, pfcp_seq, next_ue, n4}:
      S.State{config, subs, assocs, admit_ue(psi, A.Tb_get(ues), ues), sessions, pfcp_seq, next_ue, n4}


def keep_if(+m: B.Bytes(), more: List<&2, B.Bytes()>, hit: Bool) -> List<&2, B.Bytes()>:
  match hit:
    case True{}:
      m <> more
    case False{}:
      more

# The NAS messages a step sends on an association in PDU Session Resource
# Release Commands for session psi, and in DL NAS Transport.
def n2_releases(+assoc: U32, +psi: U32, acts: List<&2, N.Act>) -> List<&2, B.Bytes()>:
  match acts:
    case Nil{}:
      []
    case N.PduRelease{+a, s, k, r, +p, +nas} <> more:
      keep_if(nas, n2_releases(assoc, psi, more), Bool.and(U32.is_eq(a, assoc), U32.is_eq(p, psi)))
    case x <> more:
      n2_releases(assoc, psi, more)

def dl_nas(+assoc: U32, acts: List<&2, N.Act>) -> List<&2, B.Bytes()>:
  match acts:
    case Nil{}:
      []
    case N.DlNas{+a, s, k, r, +nas} <> more:
      keep_if(nas, dl_nas(assoc, more), U32.is_eq(a, assoc))
    case x <> more:
      dl_nas(assoc, more)

# A protected message under NEA0 is PDU Session Release Command #26 for psi.
def releases(+psi: U32, +nas: B.Bytes()) -> Bool:
  B.bytes_eq(List.drop(&2, U32, nas, 7n), H.release_plain(psi))

# The step's only NAS message to UE 1 is one release of psi, in the actions
# picked.
def one_release(+psi: U32, picked: List<&2, B.Bytes()>, +o: N.Step()) -> Bool:
  match picked:
    case +m <> []:
      Bool.and(releases(psi, m), Nat.is_eq(List.length(&2, B.Bytes(), N.Acts.nas(1, K.Kernel.actions(o))), 1n))
    case _:
      False{}

def silent(+o: N.Step()) -> Bool:
  Nat.is_eq(List.length(&2, B.Bytes(), N.Acts.nas(1, K.Kernel.actions(o))), 0n)

def pfcps(o: N.Step()) -> Nat:
  List.length(&2, B.Bytes(), Pc.pfcp_sends(K.Kernel.frames(o)))

# The UPF's answer to the Session Deletion Request a step sent.
def deleted(+o: N.Step()) -> F.Evt:
  Pc.pfcp_event(Up.N4.msg(Pf.Type.session_deletion_response(), Some{[0, 0, 0, 0, 0, 0, 0, 0]}, Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o))), [Up.N4.byte(Pf.Ie.cause(), 1)]))

# B's guard fires while gNB 1 is asked.
def dropped(+msgs: List<&2, V.Vec>, +st_b: S.State, +o_b: N.Step()) -> IO(Unit):
  do IO<Unit>:
    C.Check.report("B's guard fires during the handover: the Session Deletion Request, B no longer the UE's, nothing to the UE yet", Bool.and(Nat.is_eq(pfcps(o_b), 1n), Bool.and(silent(o_b), Bool.and(Pc.sphase_at(st_b, guard_of(2), "deleting"), A.phase_is(st_b, "handover")))))
    +o_ack : N.Step() = H.step(st_b, H.on(1, ours(H.hex(msgs, 61n))))
    C.Check.report("the target's acknowledgement then: the Handover Command, still nothing to the UE", Bool.and(silent(o_ack), A.phase_is(K.Kernel.state(o_ack), "handover")))

# The handover cancelled: the release through the source.
def cancelled(+msgs: List<&2, V.Vec>, +st_b: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = H.step(st_b, H.on(2, H.hex(msgs, 63n)))
    C.Check.report("Handover Cancel: Handover Cancel Acknowledge, then PDU Session Resource Release Command for B to gNB 2 with PDU Session Release Command #26 inside, once", Bool.and(B.bytes_eq(H.sent_on(2, K.Kernel.frames(o)), H.hex(msgs, 66n)), one_release(2, n2_releases(2, 2, K.Kernel.actions(o)), o)))
    C.Check.report("Handover Cancel: sealed under the downlink COUNT the UE kept through the handover, the context left on the next (nas_sec.downlink_fresh)", A.fresh(st_b, 1, o))
    C.Check.report("Handover Cancel: the UE registered on gNB 2, and nothing more to tell it on the next event", Bool.and(A.phase_is(K.Kernel.state(o), "registered"), silent(H.step(K.Kernel.state(o), F.TimerFired{1}))))

# Handover Failure from the target asked: the release through the source.
def failed(+hands: List<&2, V.Vec>, +st_b: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = H.step(st_b, H.on(1, ours(H.hand("HandoverFailure", hands))))
    C.Check.report("Handover Failure from gNB 1: Handover Preparation Failure to gNB 2, then B's release to gNB 2, once, fresh, the UE registered there", Bool.and(H.is_pdu(H.sent_on(2, K.Kernel.frames(o)), 2, 12), Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o)), o), Bool.and(A.fresh(st_b, 1, o), A.phase_is(K.Kernel.state(o), "registered")))))

def owes(+st: S.State, +psi: U32) -> Bool:
  S.Ue.owes(A.ue1(st), psi)

# The target gone: the step sends the UE nothing and leaves B's release owed, the
# UE's guard running for 2 ms; when it fires, B's release goes to gNB 2, once, and
# the UE is registered there.
def turned(+what: String, +st: S.State, +o: N.Step()) -> IO(Unit):
  do IO<Unit>:
    +st1 : S.State = K.Kernel.state(o)
    C.Check.report(what ++ ": nothing to the UE yet, B's release owed still, the UE's turn in 2 ms", Bool.and(silent(o), Bool.and(owes(st1, 2), Bool.and(N.Acts.runs(1, 2, K.Kernel.actions(o)), A.fresh(st, 1, o)))))
    +o1 : N.Step() = H.step(st1, F.TimerFired{1})
    C.Check.report(what ++ ", then the UE's turn: B's release to gNB 2, once, fresh, the UE registered there, owed nothing, nothing to the target", Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o1)), o1), Bool.and(A.fresh(st1, 1, o1), Bool.and(A.phase_is(K.Kernel.state(o1), "registered"), Bool.and(Bool.not(owes(K.Kernel.state(o1), 2)), Bool.and(B.bytes_eq(H.sent_on(1, K.Kernel.frames(o1)), []), silent(H.step(K.Kernel.state(o1), F.TimerFired{1}))))))))

# The guard of the handover fires, and the target's association goes down.
def ended(+st_b: S.State) -> IO(Unit):
  do IO<Unit>:
    +o_t : N.Step() = H.step(st_b, F.TimerFired{1})
    C.Check.report("the preparation guard fires: Handover Preparation Failure to gNB 2, then B's release to gNB 2, fresh", Bool.and(H.is_pdu(H.sent_on(2, K.Kernel.frames(o_t)), 2, 12), Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o_t)), o_t), A.fresh(st_b, 1, o_t))))
    turned("the target's association goes down", st_b, H.step(st_b, F.NgapAssocDown{1}))
    +o_s : N.Step() = H.step(st_b, F.NgapAssocDown{2})
    C.Check.report("the source's association goes down instead: the UE gone, nothing left to tell it", Bool.and(silent(o_s), Nat.is_eq(A.ue_count(K.Kernel.state(o_s)), 0n)))

# The handover completes: the release through the target, whether the
# UPF's answer to B's deletion comes before Notify or after.
def notified(+msgs: List<&2, V.Vec>, +st_b: S.State, +del: F.Evt) -> IO(Unit):
  do IO<Unit>:
    +st_ack : S.State = H.after(st_b, H.on(1, ours(H.hex(msgs, 75n))))
    +o : N.Step() = H.step(st_ack, H.on(1, ours(H.hex(msgs, 77n))))
    C.Check.report("Handover Notify: B's release to the UE through gNB 1 in DL NAS Transport, as gNB 1 holds nothing of it, once, fresh", Bool.and(one_release(2, dl_nas(1, K.Kernel.actions(o)), o), Bool.and(Nat.is_eq(List.length(&2, B.Bytes(), n2_releases(1, 2, K.Kernel.actions(o))), 0n), A.fresh(st_ack, 1, o))))
    +o_late : N.Step() = H.step(K.Kernel.state(o), del)
    C.Check.report("the UPF's Session Deletion Response for B after Notify: B's row gone, nothing more to the UE", Bool.and(silent(o_late), Pc.sphase_at(K.Kernel.state(o_late), guard_of(2), "none")))
    +st_early : S.State = H.after(H.after(st_b, del), H.on(1, ours(H.hex(msgs, 75n))))
    +o2 : N.Step() = H.step(st_early, H.on(1, ours(H.hex(msgs, 77n))))
    C.Check.report("the UPF's answer before Notify instead: B's row gone, and Notify still sends its release once, fresh", Bool.and(Pc.sphase_at(st_early, guard_of(2), "none"), Bool.and(one_release(2, dl_nas(1, K.Kernel.actions(o2)), o2), A.fresh(st_early, 1, o2))))

def only(+bs: List<&2, B.Bytes()>) -> B.Bytes():
  match bs:
    case +m <> []:
      m
    case _:
      []

def consecutive(+b: List<&2, B.Bytes()>, +c: List<&2, B.Bytes()>) -> Bool:
  Bool.and(Bool.and(releases(2, only(b)), releases(3, only(c))), U32.is_eq(U32.add(A.sqn(only(b)), 1), A.sqn(only(c))))

# Two sessions dropped in one handover: each released once, in the order
# dropped, under consecutive downlink COUNTs.
def two(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +st1 : S.State = H.after(with_setting(with_setting(st, 2), 3), H.on(2, H.hex(msgs, 59n)))
    +st2 : S.State = H.after(H.after(st1, F.TimerFired{guard_of(2)}), F.TimerFired{guard_of(3)})
    +o : N.Step() = H.step(st2, H.on(2, H.hex(msgs, 63n)))
    +b : List<&2, B.Bytes()> = n2_releases(2, 2, K.Kernel.actions(o))
    +c : List<&2, B.Bytes()> = n2_releases(2, 3, K.Kernel.actions(o))
    C.Check.report("two sessions dropped in one handover, then Handover Cancel: one release each to gNB 2, B's then C's, under consecutive downlink COUNTs, fresh", Bool.and(Nat.is_eq(List.length(&2, B.Bytes(), N.Acts.nas(1, K.Kernel.actions(o))), 2n), Bool.and(consecutive(b, c), A.fresh(st2, 1, o))))

# The drains after the target's acknowledgement: B's release through the
# source, the target released.
def acked(+msgs: List<&2, V.Vec>, +st_ack: S.State) -> IO(Unit):
  do IO<Unit>:
    +o_c : N.Step() = H.step(st_ack, H.on(2, H.hex(msgs, 63n)))
    C.Check.report("acknowledged, then Handover Cancel: B's release to gNB 2, once, fresh, gNB 1 told to release the UE", Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o_c)), o_c), Bool.and(A.fresh(st_ack, 1, o_c), Bool.and(H.is_pdu(H.sent_on(1, K.Kernel.frames(o_c)), 0, 41), A.phase_is(K.Kernel.state(o_c), "registered")))))
    +o_t : N.Step() = H.step(st_ack, F.TimerFired{1})
    C.Check.report("acknowledged, then the completion guard fires: B's release to gNB 2, once, fresh, gNB 1 told to release the UE", Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o_t)), o_t), Bool.and(A.fresh(st_ack, 1, o_t), H.is_pdu(H.sent_on(1, K.Kernel.frames(o_t)), 0, 41))))
    turned("acknowledged, then the target's association goes down", st_ack, H.step(st_ack, F.NgapAssocDown{1}))
    turned("acknowledged, then NG Setup from the target", st_ack, H.step(st_ack, H.on(1, H.hex(msgs, 8n))))

# NG Setup from the target asked re-initialises its contexts; what may come
# before the UE's turn.
def target_setup(+msgs: List<&2, V.Vec>, +st_b: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = H.step(st_b, H.on(1, H.hex(msgs, 8n)))
    turned("NG Setup from the target asked", st_b, o)
    +st_w : S.State = K.Kernel.state(o)
    +o_a : N.Step() = H.step(st_w, H.on(1, ours(H.hex(msgs, 61n))))
    C.Check.report("the acknowledgement of that handover, come late: Error Indication, the UE's turn still to come", Bool.and(H.is_pdu(H.sent_on(1, K.Kernel.frames(o_a)), 0, 9), Bool.and(silent(o_a), Bool.and(owes(K.Kernel.state(o_a), 2), Bool.not(N.Acts.touches(1, K.Kernel.actions(o_a)))))))
    +o_s : N.Step() = H.step(st_w, H.on(1, H.hex(msgs, 8n)))
    C.Check.report("NG Setup from that gNB again: nothing to the source, the UE's turn still to come", Bool.and(B.bytes_eq(H.sent_on(2, K.Kernel.frames(o_s)), []), Bool.and(owes(K.Kernel.state(o_s), 2), Bool.not(N.Acts.touches(1, K.Kernel.actions(o_s))))))
    +o_c : N.Step() = H.step(st_w, H.on(2, H.hex(msgs, 63n)))
    C.Check.report("Handover Cancel from the source: acknowledged, B's release at once, once, fresh, nothing to the target, the UE registered", Bool.and(B.bytes_eq(H.sent_on(2, K.Kernel.frames(o_c)), H.hex(msgs, 66n)), Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o_c)), o_c), Bool.and(A.fresh(st_w, 1, o_c), Bool.and(B.bytes_eq(H.sent_on(1, K.Kernel.frames(o_c)), []), A.phase_is(K.Kernel.state(o_c), "registered"))))))
    +o_d : N.Step() = H.step(st_w, F.NgapAssocDown{2})
    C.Check.report("the source's association goes down: the UE gone, nothing to the target or the UE", Bool.and(silent(o_d), Bool.and(B.bytes_eq(H.sent_on(1, K.Kernel.frames(o_d)), []), Nat.is_eq(A.ue_count(K.Kernel.state(o_d)), 0n))))

# The target admitted B: at Handover Notify it holds B's resources, so B's
# release goes through it in a PDU Session Resource Release Command.
def admitted(+msgs: List<&2, V.Vec>, +st_b: S.State) -> IO(Unit):
  do IO<Unit>:
    +st_ack : S.State = admit(2, H.after(st_b, H.on(1, ours(H.hex(msgs, 75n)))))
    +o : N.Step() = H.step(st_ack, H.on(1, ours(H.hex(msgs, 77n))))
    C.Check.report("Handover Notify with B admitted by gNB 1: B's release to gNB 1 in a PDU Session Resource Release Command, once, none in DL NAS Transport, fresh", Bool.and(one_release(2, n2_releases(1, 2, K.Kernel.actions(o)), o), Bool.and(Nat.is_eq(List.length(&2, B.Bytes(), dl_nas(1, K.Kernel.actions(o))), 0n), A.fresh(st_ack, 1, o))))

# A session dropped some other way during the handover, then Handover Cancel.
def other_drop(+msgs: List<&2, V.Vec>, +dropped: String, +cancelled: String, +st_d: S.State, +o_d: N.Step()) -> IO(Unit):
  do IO<Unit>:
    C.Check.report(dropped, Bool.and(Nat.is_eq(pfcps(o_d), 1n), Bool.and(silent(o_d), Bool.and(Pc.sphase_at(st_d, guard_of(2), "deleting"), A.phase_is(st_d, "handover")))))
    +o : N.Step() = H.step(st_d, H.on(2, H.hex(msgs, 63n)))
    C.Check.report(cancelled, Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o)), o), A.fresh(st_d, 1, o)))

def refusal(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +st1 : S.State = H.after(with_copy(st, 2, S.Modifying{S.Guard{0}, []}), H.on(2, H.hex(msgs, 59n)))
    +o : N.Step() = H.step(st1, refused(st1, 2))
    other_drop(msgs, "the UPF refuses B's Session Modification during the handover: B's Session Deletion Request, B no longer the UE's, nothing to the UE yet", "then Handover Cancel: B's release to gNB 2, once, fresh", K.Kernel.state(o), o)

def unreadable(+msgs: List<&2, V.Vec>, +st1: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = H.step(st1, H.on(2, A.setup_unreadable(H.ran_of(A.ue1(st1)), [2])))
    other_drop(msgs, "gNB 2 names B set up with a tunnel that does not read, during the handover: B's Session Deletion Request, B no longer the UE's, nothing to the UE yet", "then Handover Cancel: B's release to gNB 2, once, fresh", K.Kernel.state(o), o)

# UE 1's handover context moved to downlink COUNT dl.
def at_count_in(+st: S.State, +dl: Sec.Nas.Count, m: Maybe<&2, S.Ue>) -> S.State:
  match m:
    case Some{S.Ue{a, r, sm, sp, tm, rg, n, S.Handover{Sec.Ctx{k, d, u}, nh, so, lg, ow}, ld}}:
      S.Tx.apply(S.Rephase{1, S.Handover{Sec.Ctx{k, dl, u}, nh, so, lg, ow}, None{}}, st)
    case _:
      st

def at_count(+st: S.State, +dl: Sec.Nas.Count) -> S.State:
  at_count_in(st, dl, A.ue1(st))

def dl_count_in(m: Maybe<&2, Sec.Nas.Ctx>) -> U32:
  match m:
    case Some{Sec.Ctx{k, d, u}}:
      Sec.Nas.Count.value(d)
    case None{}:
      0

def dl_count(+st: S.State) -> U32:
  dl_count_in(S.Ue.nas(A.ue1(st)))

# A UE Context Release Command to association a for UE 1, and the UE's guard
# started last.
def release_to(+a: U32, acts: List<&2, N.Act>) -> Bool:
  match acts:
    case Nil{}:
      False{}
    case N.Release{assoc, stream, key, ran, cause} <> more:
      Bool.or(Bool.and(U32.is_eq(assoc, a), U32.is_eq(key, 1)), release_to(a, more))
    case x <> more:
      release_to(a, more)

def guard_on(acts: List<&2, N.Act>, +b: Bool) -> Bool:
  match acts:
    case Nil{}:
      b
    case N.TimerStart{tag, key, ms} <> more:
      guard_on(more, Bool.or(b, U32.is_eq(key, 1)))
    case N.TimerCancel{key} <> more:
      guard_on(more, Bool.and(b, Bool.not(U32.is_eq(key, 1))))
    case x <> more:
      guard_on(more, b)

# UE 1 released at gNB a in the step, its guard running.
def let_go(+a: U32, +o: N.Step()) -> Bool:
  Bool.and(A.phase_is(K.Kernel.state(o), "releasing"), Bool.and(release_to(a, K.Kernel.actions(o)), guard_on(K.Kernel.actions(o), False{})))

# A COUNT without room found at the UE's turn: released there.
def turn_spent(+st: S.State, +o: N.Step()) -> Bool:
  Bool.and(silent(o), Bool.and(A.fresh(st, 1, o), let_go(2, H.step(K.Kernel.state(o), F.TimerFired{1}))))

# UE 1 left registered at gNB a with a COUNT without room, as the step came
# from an association that did not own it; its guard runs, and releases it.
def put_off(+a: U32, +st: S.State, +o: N.Step()) -> Bool:
  Bool.and(silent(o), Bool.and(A.fresh(st, 1, o), Bool.and(A.phase_is(K.Kernel.state(o), "registered"), Bool.and(guard_on(K.Kernel.actions(o), False{}), let_go(a, H.step(K.Kernel.state(o), F.TimerFired{1}))))))

# A handover that ends at the end of the COUNT space (ticket 46): the releases
# owed seal nothing at a COUNT without room, and the UE, which can be told
# nothing more, is released: at once where its owner or its guard ended the
# handover, once its guard fires where another association did
# (amf.takeover.authenticated).
def last_counts(+msgs: List<&2, V.Vec>, +hands: List<&2, V.Vec>, +st_b: S.State) -> IO(Unit):
  do IO<Unit>:
    +st_e : S.State = at_count(st_b, Sec.Count{65535, 254})
    +o_e : N.Step() = H.step(st_e, H.on(2, H.hex(msgs, 63n)))
    C.Check.report("Handover Cancel at downlink COUNT 0xFFFFFE: B's release sealed there, the last COUNT with room, then the UE released at gNB 2, fresh", Bool.and(one_release(2, n2_releases(2, 2, K.Kernel.actions(o_e)), o_e), Bool.and(U32.is_eq(A.sqn(only(n2_releases(2, 2, K.Kernel.actions(o_e)))), 254), Bool.and(let_go(2, o_e), A.fresh(st_e, 1, o_e)))))
    +st_x : S.State = at_count(st_b, Sec.Count{65535, 255})
    +o_x : N.Step() = H.step(st_x, H.on(2, H.hex(msgs, 63n)))
    C.Check.report("Handover Cancel at downlink COUNT 0xFFFFFF: acknowledged, nothing sealed, the UE released at gNB 2, fresh", Bool.and(B.bytes_eq(H.sent_on(2, K.Kernel.frames(o_x)), H.hex(msgs, 66n)), Bool.and(silent(o_x), Bool.and(let_go(2, o_x), A.fresh(st_x, 1, o_x)))))
    +o_t : N.Step() = H.step(st_x, F.TimerFired{1})
    C.Check.report("the preparation guard fires at downlink COUNT 0xFFFFFF: nothing sealed, the UE released at gNB 2, fresh", Bool.and(silent(o_t), Bool.and(let_go(2, o_t), A.fresh(st_x, 1, o_t))))
    +st_n : S.State = at_count(H.after(st_b, H.on(1, ours(H.hex(msgs, 75n)))), Sec.Count{65535, 255})
    C.Check.report("Handover Notify at downlink COUNT 0xFFFFFF: nothing sealed, the UE registered on gNB 1, released there by its guard", put_off(1, st_n, H.step(st_n, H.on(1, ours(H.hex(msgs, 77n))))))
    C.Check.report("Handover Failure at downlink COUNT 0xFFFFFF: nothing sealed, the UE registered on gNB 2, released there by its guard", put_off(2, st_x, H.step(st_x, H.on(1, ours(H.hand("HandoverFailure", hands))))))
    C.Check.report("the target's association goes down at downlink COUNT 0xFFFFFF: nothing sealed, the UE released on gNB 2 at its turn", turn_spent(st_x, H.step(st_x, F.NgapAssocDown{1})))

# In the window before that guard fires, Handover Required would start the
# guard again for a UE that can be told nothing, so it is refused.
def no_handover(+msgs: List<&2, V.Vec>, +hands: List<&2, V.Vec>, +st_b: S.State) -> IO(Unit):
  do IO<Unit>:
    +st_f : S.State = H.after(at_count(st_b, Sec.Count{65535, 255}), H.on(1, ours(H.hand("HandoverFailure", hands))))
    +o_r : N.Step() = H.step(st_f, H.on(2, H.hex(msgs, 59n)))
    +fail : B.Bytes() = H.sent_on(2, K.Kernel.frames(o_r))
    C.Check.report("Handover Required for a registered UE at a COUNT without room: Handover Preparation Failure, message not compatible with receiver state, nothing to the target, its guard left as it runs", Bool.and(A.phase_is(st_f, "registered"), Bool.and(H.is_pdu(fail, 2, 12), Bool.and(B.bytes_eq(H.ie(15, fail), Ap.pack(G.Cause.write(N.Ngap.protocol(G.CauseProtocol.message_not_compatible_with_receiver_state()), 0n, []))), Bool.and(Nat.is_eq(List.length(&2, F.Action, A.sends(K.Kernel.frames(o_r))), 1n), Bool.and(Nat.is_eq(A.timer_starts(K.Kernel.frames(o_r)), 0n), H.unchanged(st_f, o_r)))))))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +o_ps : N.Step() = H.step(H.active(msgs), H.on(2, H.hex(msgs, 51n)))
    +st : S.State = H.after(K.Kernel.state(o_ps), Pc.pfcp_event(Pc.with_seq(H.hex(msgs, 53n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o_ps))))))
    +st1 : S.State = H.after(with_setting(st, 2), H.on(2, H.hex(msgs, 59n)))
    C.Check.report("Handover Required with B being set up: gNB 1 asked for A alone", A.phase_is(st1, "handover"))
    +o_b : N.Step() = H.step(st1, F.TimerFired{guard_of(2)})
    +st_b : S.State = K.Kernel.state(o_b)
    dropped(msgs, st_b, o_b)
    cancelled(msgs, st_b)
    failed(V.Vec.items(V.Vec.field(Hand.data(), "messages")), st_b)
    ended(st_b)
    notified(msgs, st_b, deleted(o_b))
    two(msgs, st)
    acked(msgs, H.after(st_b, H.on(1, ours(H.hex(msgs, 61n)))))
    target_setup(msgs, st_b)
    admitted(msgs, st_b)
    refusal(msgs, st)
    unreadable(msgs, st1)
    last_counts(msgs, V.Vec.items(V.Vec.field(Hand.data(), "messages")), st_b)
    no_handover(msgs, V.Vec.items(V.Vec.field(Hand.data(), "messages")), st_b)
