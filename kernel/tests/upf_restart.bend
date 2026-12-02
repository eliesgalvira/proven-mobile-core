import Base
import ../bytes.bend as B
import ../frame.bend as F
import ../table.bend as Tb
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

# The sessions of an association end with it: with a UPF that restarted, told by
# a later Recovery Time Stamp in its answer to a Heartbeat Request of ours (TS
# 23.007 §19A, TS 23.527 §4.2) or by cause 72, and with an association set up
# anew (TS 29.244 §6.2.6.2.2). The association is asked for again, and once the
# UPF takes it the sessions are given up one by one, the UEs staying registered;
# only then is it up.

def stamp(v: U32) -> B.Bytes():
  B.write_u32(v, [])

# The UPF's Heartbeat Request, and its response to the one outstanding.
def asks(v: U32) -> F.Evt:
  Pc.pfcp_event(Up.N4.heartbeat(1, stamp(v), 77))

def last_seq(msgs: List<&2, B.Bytes()>, seq: U32) -> U32:
  match msgs:
    case Nil{}:
      seq
    case m <> more:
      last_seq(more, Pc.pfcp_seq(m))

def answer(+o: N.Step(), v: U32) -> F.Evt:
  Pc.pfcp_event(Up.N4.heartbeat(2, stamp(v), last_seq(Pc.pfcp_sends(K.Kernel.frames(o)), 0)))

def fire(+st: S.State) -> N.Step():
  H.step(st, F.TimerFired{0})

def to(+o: N.Step(), ev: F.Evt) -> N.Step():
  H.step(K.Kernel.state(o), ev)

# The association's stamp taken from the first Heartbeat Response.
def known(+st: S.State, v: U32) -> S.State:
  +o : N.Step() = fire(st)
  K.Kernel.state(to(o, answer(o, v)))

def kinds(msgs: List<&2, B.Bytes()>) -> List<&2, U32>:
  match msgs:
    case Nil{}:
      []
    case m <> more:
      Pc.pfcp_kind(m) <> kinds(more)

def sends(+o: N.Step(), ks: List<&2, U32>) -> Bool:
  B.bytes_eq(kinds(Pc.pfcp_sends(K.Kernel.frames(o))), ks)

def registered(+o: N.Step()) -> Bool:
  A.phase_is(K.Kernel.state(o), "registered")

def sessions(+o: N.Step(), n: Nat) -> Bool:
  Nat.is_eq(Pc.session_count(K.Kernel.state(o)), n)

def ngaps(+o: N.Step(), n: Nat) -> Bool:
  Nat.is_eq(List.length(&2, F.Action, A.sends(K.Kernel.frames(o))), n)

def up(+o: N.Step()) -> Bool:
  Up.N4.up(K.Kernel.state(o))

def runs(+o: N.Step(), +ms: U32) -> Bool:
  N.Acts.runs(0, ms, K.Kernel.actions(o))

# The session as it was, nothing said of it.
def untouched(+o: N.Step()) -> Bool:
  Bool.and(registered(o), Bool.and(ngaps(o, 0n), Bool.and(sessions(o, 1n), Pc.sphase_is(K.Kernel.state(o), "active"))))

# The one NGAP message, to association a, is PDU Session Resource Release
# Command, and the session gets its Session Deletion Request.
def given_up(+a: U32, +o: N.Step()) -> Bool:
  Bool.and(sends(o, [54]), Bool.and(ngaps(o, 1n), Bool.and(H.is_pdu(H.sent_on(a, K.Kernel.frames(o)), 0, 28), Pc.sphase_is(K.Kernel.state(o), "deleting"))))

# The UPF takes the association asked for in o.
def taken(+msgs: List<&2, V.Vec>, +o: N.Step()) -> N.Step():
  to(o, Pc.pfcp_event(Pc.node_seq(H.hex(msgs, 1n), last_seq(Pc.pfcp_sends(K.Kernel.frames(o)), 0))))

# Four Heartbeat Requests without an answer: the association lost.
def lost(+st: S.State) -> N.Step():
  fire(K.Kernel.state(fire(K.Kernel.state(fire(K.Kernel.state(fire(K.Kernel.state(fire(st)))))))))

def forged(+st: S.State) -> IO(Unit):
  do IO<Unit>:
    +kn : S.State = known(st, 100)
    +o_same : N.Step() = H.step(kn, asks(100))
    C.Check.report("the UPF's Heartbeat Request with the stamp known: the Heartbeat Response, nothing else", Bool.and(sends(o_same, [2]), Bool.and(untouched(o_same), up(o_same))))
    +o_old : N.Step() = H.step(kn, asks(99))
    C.Check.report("with a smaller one: discarded, nothing sent", Bool.and(sends(o_old, []), untouched(o_old)))
    +o_new : N.Step() = H.step(kn, asks(101))
    C.Check.report("with a larger one, which anyone could send: the Heartbeat Response and a Heartbeat Request of ours, the session kept, the association up", Bool.and(sends(o_new, [2, 1]), Bool.and(untouched(o_new), up(o_new))))
    +o_still : N.Step() = to(o_new, answer(o_new, 100))
    C.Check.report("the UPF answers ours with the stamp known: nothing more, the association up with its heartbeats", Bool.and(sends(o_still, []), Bool.and(untouched(o_still), Bool.and(up(o_still), runs(o_still, 30000)))))
    +o_wrong : N.Step() = to(o_new, Pc.pfcp_event(Up.N4.heartbeat(2, stamp(101), 78)))
    C.Check.report("a Heartbeat Response with a larger stamp and another sequence number: nothing at all", Bool.and(untouched(o_wrong), Nat.is_eq(List.length(&2, N.Act, K.Kernel.actions(o_wrong)), 0n)))
    +o_less : N.Step() = to(o_new, answer(o_new, 99))
    C.Check.report("the answer to ours with a smaller stamp: discarded, the request still outstanding", Bool.and(sends(o_less, []), Bool.and(untouched(o_less), up(o_less))))

# The first stamp heard, before any answer to a Heartbeat Request of ours.
def first(+st: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = fire(st)
    +ans : F.Evt = answer(o, 101)
    +o_h : N.Step() = to(o, asks(100))
    C.Check.report("a Heartbeat Request before our first one is answered: the Heartbeat Response, its stamp kept", Bool.and(sends(o_h, [2]), untouched(o_h)))
    C.Check.report("then our answer with a larger stamp: the UPF restarted since the association was set up, which is asked for again", Bool.and(sends(to(o_h, ans), [5]), Bool.not(up(to(o_h, ans)))))
    +o_f : N.Step() = to(to(o, asks(4000000000)), ans)
    C.Check.report("the first stamp heard forged, far ahead: the one our answer gives takes its place, the association up", Bool.and(sends(o_f, []), Bool.and(untouched(o_f), Bool.and(up(o_f), sends(to(o_f, asks(101)), [2])))))

def restarted(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +o_new : N.Step() = H.step(known(st, 100), asks(101))
    +o : N.Step() = to(o_new, answer(o_new, 101))
    C.Check.report("the UPF answers ours with a larger stamp: it restarted; Association Setup Request, the session kept", Bool.and(sends(o, [5]), Bool.and(untouched(o), Bool.not(up(o)))))
    +o_ps : N.Step() = to(o, H.on(2, H.hex(msgs, 51n)))
    C.Check.report("until the association is set up again, a Path Switch Request: Path Switch Request Failure, nothing to the UPF", Bool.and(H.is_pdu(H.sent_on(2, K.Kernel.frames(o_ps)), 2, 25), H.unchanged(K.Kernel.state(o), o_ps)))
    +t : N.Step() = taken(msgs, o)
    C.Check.report("the UPF takes it: nothing sent, the session's turn in 2 ms, the association not up yet", Bool.and(sends(t, []), Bool.and(untouched(t), Bool.and(Bool.not(up(t)), runs(t, 2)))))
    C.Check.report("a Path Switch Request still fails", H.is_pdu(H.sent_on(2, K.Kernel.frames(to(t, H.on(2, H.hex(msgs, 51n))))), 2, 25))
    +t_again : N.Step() = to(t, asks(102))
    +g : N.Step() = fire(K.Kernel.state(t_again))
    C.Check.report("its turn, whatever the UPF asked meanwhile: the Session Deletion Request, its gNB told to release it, the UE registered, the next turn in 2 ms", Bool.and(given_up(1, g), Bool.and(registered(g), Bool.and(Bool.not(up(g)), runs(g, 2)))))
    +u : N.Step() = fire(K.Kernel.state(g))
    C.Check.report("none left: the association up, its first Heartbeat Request sent", Bool.and(sends(u, [1]), Bool.and(up(u), ngaps(u, 0n))))

def renewed(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = lost(known(st, 100))
    C.Check.report("no answer to the Heartbeat Requests: the association asked for again, the session kept", Bool.and(sends(o, [5]), untouched(o)))
    +g : N.Step() = fire(K.Kernel.state(taken(msgs, o)))
    C.Check.report("the association set up anew, then the session given up", given_up(1, g))
    +two : N.Step() = taken(msgs, lost(known(H.with_session(st, 2), 100)))
    +g1 : N.Step() = fire(K.Kernel.state(two))
    +g2 : N.Step() = fire(K.Kernel.state(g1))
    C.Check.report("two sessions: one at each turn, each message protected in turn", Bool.and(given_up(1, g1), Bool.and(ngaps(g2, 1n), Bool.and(sends(g2, [54]), Bool.and(A.fresh(K.Kernel.state(two), 1, g1), A.fresh(K.Kernel.state(g1), 1, g2))))))
    C.Check.report("and the association up after both", up(fire(K.Kernel.state(g2))))
    +r : N.Step() = taken(msgs, lost(K.Kernel.state(fire(K.Kernel.state(fire(K.Kernel.state(g1)))))))
    C.Check.report("the UPF gone again after both: no session given up twice, the association up at once", Bool.and(sends(r, [1]), Bool.and(up(r), ngaps(r, 0n))))

# Cause 72: the UPF holds no association, so it restarted unnoticed.
def unassociated(+msgs: List<&2, V.Vec>) -> IO(Unit):
  do IO<Unit>:
    +c : N.Step() = H.asked(msgs)
    +o : N.Step() = to(c, Pc.pfcp_event(Pc.with_cause(Pc.with_seq(H.hex(msgs, 36n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(c)))), 72)))
    C.Check.report("a Session Establishment refused with cause 72: the UE refused its session, the association asked for again", Bool.and(sends(o, [5]), Bool.and(ngaps(o, 1n), Bool.and(sessions(o, 0n), Bool.not(up(o))))))
    +d : N.Step() = fire(K.Kernel.state(taken(msgs, lost(known(H.with_session(H.active(msgs), 2), 100)))))
    +o2 : N.Step() = to(d, Pc.pfcp_event(Up.N4.msg(55, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(d))), [Up.N4.byte(19, 72)])))
    C.Check.report("a Session Deletion so refused while the sessions are given up: that one gone, the association asked for again, the other's turn after it", Bool.and(sends(o2, [5]), Bool.and(sessions(o2, 1n), sends(fire(K.Kernel.state(taken(msgs, o2))), [54]))))
    +o3 : N.Step() = to(o2, Pc.pfcp_event(Up.N4.msg(55, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, 99, [Up.N4.byte(19, 72)])))
    C.Check.report("cause 72 in an answer to no request of ours: nothing sent", sends(o3, []))

def failing(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +cr : S.State = known(H.establishing(msgs), 100)
    +o : N.Step() = fire(K.Kernel.state(taken(msgs, lost(cr))))
    C.Check.report("a session being created: at its turn Establishment Reject #38, its guard stopped, no word of it to the UPF", Bool.and(sends(o, []), Bool.and(sessions(o, 0n), Bool.and(Pc.cancels(K.Kernel.frames(o), Pc.session_timer(cr)), B.bytes_eq(H.dl_plain(H.sent_on(1, K.Kernel.frames(o))), [126, 0, 104, 1, 0, 5, 46, 1, 1, 195, 38, 18, 1])))))
    +sw : S.State = known(H.after(st, H.on(2, H.hex(msgs, 51n))), 100)
    +o2 : N.Step() = fire(K.Kernel.state(taken(msgs, lost(sw))))
    C.Check.report("a Path Switch waiting for the UPF: at its session's turn Path Switch Request Failure and the UE released, as when the UPF refuses every session", Bool.and(sends(o2, [54]), Bool.and(A.phase_is(K.Kernel.state(o2), "releasing"), H.is_pdu(H.sent_on(2, K.Kernel.frames(o2)), 2, 25))))

# A state with n UEs like the first, each with a session like the first.
def ues(+u: S.Ue, n: Nat) -> Tb.Table(S.Ue):
  match n:
    case 0n:
      []
    case 1n++p:
      (U32.add(1, U32.shln(U32.from_nat(p), 1n)), u) <> ues(u, p)

def sess(n: Nat, +s: S.Session) -> Tb.Table(S.Session):
  match n s:
    case 0n _:
      []
    case 1n++p S.Session{S.SId{ue, +psi, +ip, +teid}, +var}:
      +i : U32 = U32.from_nat(p)
      (U32.add(1000000, U32.shln(i, 1n)), S.Session{S.SId{U32.add(1, U32.shln(i, 1n)), psi, U32.add(ip, i), U32.add(teid, i)}, var}) <> sess(p, S.Session{S.SId{0, psi, ip, teid}, var})

def many(+n: Nat, st: S.State) -> S.State:
  match st:
    case S.State{config, subs, assocs, (k, +u) <> x, (j, +s) <> y, pfcp_seq, next_ue, n4}:
      S.State{config, subs, assocs, ues(u, n), sess(n, s), pfcp_seq, next_ue, n4}
    case other:
      other

# Turn after turn: the largest Actions frame, and the state after them.
def turns(n: Nat, +o: N.Step(), +most: Nat) -> Sigma<&2, &2, Nat, _ => N.Step()>:
  match n:
    case 0n:
      (most, o)
    case 1n+p:
      +o2 : N.Step() = fire(K.Kernel.state(o))
      turns(p, o2, Nat.max(most, List.length(&2, U32, F.Actions.write(F.Actions.make(K.Kernel.frames(o2)), []))))

def deleting(ss: Tb.Table(S.Session)) -> Nat:
  match ss:
    case Nil{}:
      0n
    case (k, s) <> more:
      Nat.add(Pc.Bool.to_nat(Bool.not(S.SPhase.live(S.Session.phase(s)))), deleting(more))

def seqs(ss: Tb.Table(S.Session)) -> List<&2, U32>:
  match ss:
    case Nil{}:
      []
    case (k, s) <> more:
      S.Session.seq(s) <> seqs(more)

# The UPF answers the Session Deletion Requests with these sequence numbers.
def deleted(qs: List<&2, U32>, st: S.State) -> S.State:
  match qs:
    case Nil{}:
      st
    case q <> more:
      deleted(more, H.after(st, Pc.pfcp_event(Up.N4.msg(55, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, q, [Up.N4.byte(19, 1)]))))

def crowd(r: Sigma<&2, &2, Nat, _ => N.Step()>) -> IO(Unit):
  match r:
    case (+most, +o):
      do IO<Unit>:
        +st : S.State = K.Kernel.state(o)
        C.Check.report("3000 UEs with a session each, the association set up anew: at most 300 octets in an Actions frame (" ++ Nat.show(most) ++ "), every session given up in 3000 turns and the association up at the next", Bool.and(Nat.is_le(most, 300n), Bool.and(Nat.is_eq(deleting(S.State.sessions(st)), 3000n), Bool.and(Bool.not(Up.N4.up(st)), up(fire(st))))))
        C.Check.report("the UPF's 3000 answers: no session left", Nat.is_eq(Pc.session_count(deleted(seqs(S.State.sessions(st)), st)), 0n))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +st : S.State = H.active(msgs)
    forged(st)
    first(st)
    restarted(msgs, st)
    renewed(msgs, st)
    unassociated(msgs)
    failing(msgs, st)
    +t : N.Step() = taken(msgs, lost(many(3000n, st)))
    crowd(turns(3000n, t, List.length(&2, U32, F.Actions.write(F.Actions.make(K.Kernel.frames(t)), []))))
