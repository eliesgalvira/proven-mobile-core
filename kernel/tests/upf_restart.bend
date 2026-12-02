import Base
import ../bytes.bend as B
import ../frame.bend as F
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ../smf/n4.bend as Up
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./lib/amf.bend as A
import ./lib/pfcp.bend as Pc
import ./lib/handover.bend as H
import ./vectors/capture-handover.bend as Capture

# A UPF that restarted has lost its PFCP sessions (TS 23.007 §19A, TS 23.527
# §4.2): a Heartbeat with a larger Recovery Time Stamp than the one of the
# association says so. The sessions are given up towards their UEs, which stay
# registered, and the association is asked for again. A PFCP association set up
# anew ends the sessions of the last one as well (TS 29.244 §6.2.6.2.2).

def stamp(v: U32) -> B.Bytes():
  B.write_u32(v, [])

# The UPF's Heartbeat Request, and its response to the one outstanding.
def asks(v: U32) -> F.Evt:
  Pc.pfcp_event(Up.N4.heartbeat(1, stamp(v), 77))

def beats(+st: S.State) -> U32:
  Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(H.step(st, F.TimerFired{0}))))

def answers(+st: S.State, v: U32) -> F.Evt:
  Pc.pfcp_event(Up.N4.heartbeat(2, stamp(v), beats(st)))

# The association's stamp taken from the first Heartbeat Response.
def known(+st: S.State, v: U32) -> S.State:
  H.after(H.after(st, F.TimerFired{0}), answers(st, v))

def kinds(msgs: List<&2, B.Bytes()>) -> List<&2, U32>:
  match msgs:
    case Nil{}:
      []
    case m <> more:
      Pc.pfcp_kind(m) <> kinds(more)

def sends(+o: N.Step(), ks: List<&2, U32>) -> Bool:
  B.bytes_eq(kinds(Pc.pfcp_sends(K.Kernel.frames(o))), ks)

def distinct(msgs: List<&2, B.Bytes()>) -> Bool:
  match msgs:
    case a <> b <> Nil{}:
      Bool.not(U32.is_eq(Pc.pfcp_seq(a), Pc.pfcp_seq(b)))
    case _:
      False{}

def registered(+o: N.Step()) -> Bool:
  A.phase_is(K.Kernel.state(o), "registered")

# No session left, and the association not up until it is set up again.
def empty(+o: N.Step()) -> Bool:
  Bool.and(Nat.is_eq(Pc.session_count(K.Kernel.state(o)), 0n), Bool.not(Up.N4.up(K.Kernel.state(o))))

# The one NGAP message, to association a, is PDU Session Resource Release Command.
def released(+a: U32, +o: N.Step()) -> Bool:
  Bool.and(Nat.is_eq(List.length(&2, F.Action, A.sends(K.Kernel.frames(o))), 1n), H.is_pdu(H.sent_on(a, K.Kernel.frames(o)), 0, 28))

def stamps(+st: S.State) -> IO(Unit):
  do IO<Unit>:
    +kn : S.State = known(st, 100)
    +o_same : N.Step() = H.step(kn, asks(100))
    C.Check.report("the UPF's Heartbeat Request with the stamp known: the Heartbeat Response, nothing else", Bool.and(sends(o_same, [2]), Bool.and(registered(o_same), Bool.and(Up.N4.up(K.Kernel.state(o_same)), Nat.is_eq(Pc.session_count(K.Kernel.state(o_same)), 1n)))))
    +o_old : N.Step() = H.step(kn, asks(99))
    C.Check.report("with a smaller one: discarded, nothing sent", Bool.and(sends(o_old, []), H.unchanged(kn, o_old)))
    +o_new : N.Step() = H.step(kn, asks(101))
    C.Check.report("with a larger one: the Heartbeat Response, the session given up without a word to the UPF of it, Association Setup Request", Bool.and(sends(o_new, [2, 5]), empty(o_new)))
    C.Check.report("the UE's gNB told to release the session, the UE registered still", Bool.and(released(1, o_new), registered(o_new)))
    +kb : S.State = H.after(kn, F.TimerFired{0})
    +o_back : N.Step() = H.step(kb, answers(kb, 99))
    C.Check.report("a Heartbeat Response with a smaller stamp: discarded, the request still outstanding", Bool.and(sends(o_back, []), H.unchanged(kb, o_back)))
    +o_rest : N.Step() = H.step(kb, answers(kb, 101))
    C.Check.report("a Heartbeat Response with a larger stamp: the session given up, Association Setup Request", Bool.and(sends(o_rest, [5]), Bool.and(empty(o_rest), Bool.and(released(1, o_rest), registered(o_rest)))))

# The association set up again after o asked for it.
def anew(+msgs: List<&2, V.Vec>, +o: N.Step()) -> N.Step():
  H.step(K.Kernel.state(o), Pc.pfcp_event(Pc.node_seq(H.hex(msgs, 1n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o))))))

# Four Heartbeat Requests without an answer: the association lost.
def lost(+st: S.State) -> N.Step():
  +s1 = H.after(st, F.TimerFired{0})
  H.step(H.after(H.after(H.after(s1, F.TimerFired{0}), F.TimerFired{0}), F.TimerFired{0}), F.TimerFired{0})

def renewed(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = lost(known(st, 100))
    C.Check.report("no answer to the Heartbeat Requests: the association asked for again, the session kept", Bool.and(sends(o, [5]), Nat.is_eq(Pc.session_count(K.Kernel.state(o)), 1n)))
    +o2 : N.Step() = anew(msgs, o)
    C.Check.report("the association set up anew, which ends the UPF's sessions: the session given up, the UE registered still", Bool.and(Pc.sphase_is(K.Kernel.state(o2), "deleting"), Bool.and(released(1, o2), registered(o2))))
    C.Check.report("its Session Deletion Request, for a UPF that kept it, and the association's first Heartbeat Request go at once, two sequence numbers", Bool.and(sends(o2, [54, 1]), Bool.and(Up.N4.up(K.Kernel.state(o2)), distinct(Pc.pfcp_sends(K.Kernel.frames(o2))))))
    +st3 : S.State = known(K.Kernel.state(o2), 101)
    C.Check.report("that stamp larger than the last association's: no restart, the link up", Bool.and(Up.N4.up(st3), sends(H.step(st3, asks(101)), [2])))

def failing(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +cr : S.State = known(H.establishing(msgs), 100)
    +o : N.Step() = H.step(cr, asks(101))
    C.Check.report("a session being created: Establishment Reject #38, its guard stopped", Bool.and(empty(o), Bool.and(Pc.cancels(K.Kernel.frames(o), Pc.session_timer(cr)), B.bytes_eq(H.dl_plain(H.sent_on(1, K.Kernel.frames(o))), [126, 0, 104, 1, 0, 5, 46, 1, 1, 195, 38, 18, 1]))))
    +sw : S.State = known(H.after(st, H.on(2, H.hex(msgs, 51n))), 100)
    +o2 : N.Step() = H.step(sw, asks(101))
    C.Check.report("a Path Switch waiting for the UPF: Path Switch Request Failure and the UE released, as when the UPF refuses every session", Bool.and(empty(o2), Bool.and(A.phase_is(K.Kernel.state(o2), "releasing"), H.is_pdu(H.sent_on(2, K.Kernel.frames(o2)), 2, 25))))
    +two : N.Step() = H.step(known(H.with_session(st, 2), 100), asks(101))
    C.Check.report("two sessions: both released, in two messages protected in turn", Bool.and(empty(two), Bool.and(Nat.is_eq(List.length(&2, F.Action, A.sends(K.Kernel.frames(two))), 2n), A.fresh(known(H.with_session(st, 2), 100), 1, two))))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +st : S.State = H.active(msgs)
    stamps(st)
    renewed(msgs, st)
    failing(msgs, st)
