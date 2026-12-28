import Base
import ../bytes.bend as B
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ../ngap/gen/types.bend as G
import ../smf/n4.bend as Up
import ../nas/security.bend as Sec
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

def answer(+o: N.Step(), v: U32) -> F.Evt:
  Pc.pfcp_event(Up.N4.heartbeat(2, stamp(v), Pc.last_seq(Pc.pfcp_sends(K.Kernel.frames(o)), 0)))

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
  to(o, Pc.node_answer(H.hex(msgs, 1n), K.Kernel.frames(o)))

# Four Heartbeat Requests without an answer: the association lost.
def lost(+st: S.State) -> N.Step():
  fire(K.Kernel.state(fire(K.Kernel.state(fire(K.Kernel.state(fire(K.Kernel.state(fire(st)))))))))

# Heartbeat Requests, which anyone could send, with every stamp against the one known.
def forged(+st: S.State) -> IO(Unit):
  do IO<Unit>:
    +kn : S.State = known(st, 100)
    +o_same : N.Step() = H.step(kn, asks(100))
    C.Check.report("the UPF's Heartbeat Request with the stamp known: the Heartbeat Response, nothing else", Bool.and(sends(o_same, [2]), Bool.and(untouched(o_same), up(o_same))))
    +o_old : N.Step() = H.step(kn, asks(99))
    C.Check.report("with a smaller one: discarded, nothing sent", Bool.and(sends(o_old, []), untouched(o_old)))
    +o_new : N.Step() = H.step(kn, asks(101))
    C.Check.report("with a larger one: the Heartbeat Response, nothing else", Bool.and(sends(o_new, [2]), Bool.and(untouched(o_new), up(o_new))))
    +o : N.Step() = fire(kn)
    +o_wrong : N.Step() = to(o, Pc.pfcp_event(Up.N4.heartbeat(2, stamp(101), 78)))
    C.Check.report("a Heartbeat Response with a larger stamp and another sequence number than ours: nothing at all", Bool.and(untouched(o_wrong), Nat.is_eq(List.length(&2, N.Act, K.Kernel.actions(o_wrong)), 0n)))
    +o_less : N.Step() = to(o, answer(o, 99))
    C.Check.report("the answer to ours with a smaller stamp: discarded, the request still outstanding", Bool.and(sends(o_less, []), Bool.and(untouched(o_less), up(o_less))))
    +o_bare : N.Step() = to(o, Pc.pfcp_event(Up.N4.msg(2, None{}, Pc.last_seq(Pc.pfcp_sends(K.Kernel.frames(o)), 0), [])))
    C.Check.report("the answer to ours with no stamp: the same", Bool.and(sends(o_bare, []), Bool.and(untouched(o_bare), up(o_bare))))

# The UPF, its stamp 100, answers the last request a step sent, and those its
# answers bring, three at most.
def last(ks: List<&2, U32>, k: U32) -> U32:
  match ks:
    case Nil{}:
      k
    case x <> more:
      last(more, x)

def reply(+msgs: List<&2, V.Vec>, +o: N.Step(), setup: Bool, beat: Bool) -> N.Step():
  match setup beat:
    case True{} _:
      taken(msgs, o)
    case False{} True{}:
      to(o, answer(o, 100))
    case False{} False{}:
      o

def replies(n: Nat, +msgs: List<&2, V.Vec>, +o: N.Step()) -> S.State:
  match n:
    case 0n:
      K.Kernel.state(o)
    case 1n+p:
      +k : U32 = last(kinds(Pc.pfcp_sends(K.Kernel.frames(o))), 0)
      replies(p, msgs, reply(msgs, o, U32.is_eq(k, 5), U32.is_eq(k, 1)))

# Someone who can write the UPF's address but not read our requests sends n
# pairs, each ahead of the UPF's answers: a Heartbeat Request with the largest
# stamp there is, and a Heartbeat Response with it and always the sequence number q.
def spoofed(n: Nat, +msgs: List<&2, V.Vec>, +q: U32, +st: S.State) -> S.State:
  match n:
    case 0n:
      st
    case 1n+p:
      +o : N.Step() = H.step(st, asks(4294967295))
      +o2 : N.Step() = to(o, Pc.pfcp_event(Up.N4.heartbeat(2, stamp(4294967295), q)))
      spoofed(p, msgs, q, replies(3n, msgs, (K.Kernel.state(o2), List.append(&2, N.Act, K.Kernel.actions(o), K.Kernel.actions(o2)))))

def blind(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +kn : S.State = known(st, 100)
    +q : U32 = S.State.pfcp_seq(kn)
    +after : S.State = spoofed(200n, msgs, U32.add(q, 100), kn)
    C.Check.report("200 pairs of a forged Heartbeat Request and a forged Response to a number 100 ahead of ours: the association up, the session active, no number of ours spent", Bool.and(Up.N4.up(after), Bool.and(Pc.sphase_is(after, "active"), U32.is_eq(S.State.pfcp_seq(after), q))))

# The first Heartbeat Request of an association is out, its stamp not known yet.
def first(+st: S.State) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = fire(st)
    +ans : F.Evt = answer(o, 101)
    +o_f : N.Step() = to(to(o, asks(1)), ans)
    C.Check.report("a Heartbeat Request with a small stamp before our first one is answered, then the answer: the association up, with its heartbeats", Bool.and(sends(o_f, []), Bool.and(untouched(o_f), Bool.and(up(o_f), runs(o_f, 5000)))))
    +o_g : N.Step() = to(to(o, asks(4000000000)), ans)
    C.Check.report("with one far ahead: the same, and the stamp known is the answer's", Bool.and(sends(o_g, []), Bool.and(untouched(o_g), Bool.and(up(o_g), sends(to(o_g, asks(101)), [2])))))

# The first sequence number is the fifth to seventh octets of Config's entropy,
# and the numbers go on from the last of the 24 bits at zero.
def configured(+e: B.Bytes()) -> N.Step():
  K.Kernel.step(S.State.initial(), F.Evt.config_make(A.config([])), List.append(&2, U32, [1, 2, 3, 4], List.append(&2, U32, e, B.write_u32(0, []))))

# Two sessions, the first active since its last request, the second being deleted
# under a number 2^24 after that one's.
def rounded(ss: Tb.Table(S.Session)) -> Tb.Table(S.Session):
  match ss:
    case row <> (k, S.Session{id, S.SVar{seid, +seq, phase}}) <> more:
      row <> (k, S.Session{id, S.SVar{seid, U32.add(seq, 16777216), S.Deleting{S.Guard{0}, []}}}) <> more
    case other:
      other

def seq1(ss: Tb.Table(S.Session)) -> U32:
  match ss:
    case (k, s) <> more:
      S.Session.seq(s)
    case _:
      0

def round(st: S.State) -> S.State:
  match st:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      S.State{config, subs, assocs, ues, rounded(sessions), pfcp_seq, next_ue, n4}

def numbers(+msgs: List<&2, V.Vec>) -> IO(Unit):
  do IO<Unit>:
    +o : N.Step() = configured([171, 205, 239])
    C.Check.report("Config: the Association Setup Request numbered by its entropy", Bool.and(sends(o, [5]), B.bytes_eq(List.take(&2, U32, List.drop(&2, U32, Pc.first_pfcp(K.Kernel.frames(o)), 4n), 4n), [171, 205, 239, 0])))
    +o2 : N.Step() = taken(msgs, configured([255, 255, 255]))
    C.Check.report("the last of the 24 bits taken: the Heartbeat Request after it has number 0", Bool.and(sends(o2, [1]), U32.is_eq(Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o2))), 0)))
    +o3 : N.Step() = to(o2, answer(o2, 100))
    +o4 : N.Step() = fire(K.Kernel.state(o3))
    +o4p : N.Step() = to(o4, answer(o4, 100))
    +o4u : N.Step() = to(o4p, Pc.pfcp_event(Up.N4.msg(8, None{}, Pc.last_seq(Pc.pfcp_sends(K.Kernel.frames(o4p)), 0), [Up.N4.byte(19, 1)])))
    C.Check.report("its answer is taken, and the next one's", Bool.and(runs(o3, 5000), Bool.and(sends(o4, [1]), Bool.and(sends(o4p, [7]), runs(o4u, 5000)))))
    +st : S.State = round(H.with_session(H.active(msgs), 2))
    +o5 : N.Step() = H.step(st, Pc.pfcp_event(Up.N4.msg(55, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, seq1(S.State.sessions(st)), [Up.N4.byte(19, 1)])))
    C.Check.report("a Session Deletion Response whose number an active session was once asked under: the one being deleted goes", Bool.and(sessions(o5, 1n), Pc.sphase_is(K.Kernel.state(o5), "active")))

# Messages numbered one after another from q on.
def numbered(msgs: List<&2, B.Bytes()>, +q: U32) -> Bool:
  match msgs:
    case Nil{}:
      True{}
    case m <> more:
      Bool.and(U32.is_eq(Pc.pfcp_seq(m), q), numbered(more, U32.add(q, 1)))

# A step from st sends requests of the types ks, the first numbered skip after the
# number st has next, and spends n numbers.
def spends(+st: S.State, skip: U32, ks: List<&2, U32>, n: U32, +o: N.Step()) -> Bool:
  +q : U32 = S.State.pfcp_seq(st)
  Bool.and(sends(o, ks), Bool.and(numbered(Pc.pfcp_sends(K.Kernel.frames(o)), U32.add(q, skip)), U32.is_eq(S.State.pfcp_seq(K.Kernel.state(o)), U32.add(q, n))))

# The UPF refuses with cause 72 the Session Modification Request a step sent.
def unheld(+o: N.Step()) -> N.Step():
  to(o, Pc.pfcp_event(Up.N4.msg(53, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o))), [Up.N4.byte(19, 72)])))

# Every request of ours spends its sequence number, so no two have the same until
# the 24 bits go round.
def spent(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +kn : S.State = known(st, 100)
    +b1 : N.Step() = fire(kn)
    +p1 : N.Step() = to(b1, answer(b1, 100))
    +u1 : N.Step() = to(p1, Pc.pfcp_event(Up.N4.msg(8, None{}, Pc.last_seq(Pc.pfcp_sends(K.Kernel.frames(p1)), 0), [Up.N4.byte(19, 1)])))
    +b2 : N.Step() = fire(K.Kernel.state(u1))
    C.Check.report("two Heartbeat Requests in a row: one number, its probe, then the next", Bool.and(spends(kn, 0, [1], 1, b1), Bool.and(spends(K.Kernel.state(b1), 0, [7], 1, p1), spends(K.Kernel.state(u1), 0, [1], 1, b2))))
    C.Check.report("a Session Establishment Request spends its number", spends(H.registered(msgs), 0, [50], 1, H.asked(msgs)))
    +set : S.State = H.setting(msgs)
    +m : N.Step() = H.step(set, H.on(1, H.hex(msgs, 40n)))
    C.Check.report("a Session Modification Request: one number spent for the session the gNB named, one for the request", spends(set, 0, [52], 2, m))
    +two : S.State = H.with_session(st, 2)
    C.Check.report("a Path Switch of one session of two: the Session Modification Request, then the Session Deletion Request under the next number, one number spent per session and one more for the deletion", spends(two, 0, [52, 54], 3, H.step(two, H.on(2, H.hex(msgs, 51n)))))
    C.Check.report("the gNB's association down with two sessions: two Session Deletion Requests, a number each", spends(two, 0, [54, 54], 2, H.step(two, F.NgapAssocDown{1})))
    C.Check.report("cause 72 to a Session Modification Request: the Session Deletion Request and the Association Setup Request under the next two numbers, and neither is next", spends(K.Kernel.state(m), 0, [54, 5], 3, unheld(m)))
    +c : N.Step() = H.asked(msgs)
    C.Check.report("cause 72 to a Session Establishment Request: the Association Setup Request's number, the one after the next, is spent", spends(K.Kernel.state(c), 1, [5], 2, to(c, Pc.pfcp_event(Pc.with_cause(Pc.with_seq(H.hex(msgs, 36n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(c)))), 72)))))

def restarted(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +o_b : N.Step() = fire(known(st, 100))
    +o : N.Step() = to(o_b, answer(o_b, 101))
    C.Check.report("our next Heartbeat Request answered with a larger stamp: the UPF restarted; Association Setup Request, the session kept", Bool.and(sends(o, [5]), Bool.and(untouched(o), Bool.not(up(o)))))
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

# The UE on gNB 2, which asks for its handover to gNB 1 before its session's turn.
def handed(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +o_ps : N.Step() = H.step(st, H.on(2, H.hex(msgs, 51n)))
    +st2 : S.State = H.after(K.Kernel.state(o_ps), Pc.pfcp_event(Pc.with_seq(H.hex(msgs, 53n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o_ps))))))
    +t : N.Step() = taken(msgs, lost(known(st2, 100)))
    +o : N.Step() = to(t, H.on(2, H.hex(msgs, 59n)))
    C.Check.report("a Handover Required before the session's turn: Handover Preparation Failure, the target not asked, the UE as it was", Bool.and(H.is_pdu(H.sent_on(2, K.Kernel.frames(o)), 2, 12), Bool.and(ngaps(o, 1n), H.unchanged(K.Kernel.state(t), o))))
    C.Check.report("the same one with the association up: Handover Request to the target", H.is_pdu(H.sent_on(1, K.Kernel.frames(H.step(st2, H.on(2, H.hex(msgs, 59n))))), 0, 13))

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
    +b : N.Step() = fire(K.Kernel.state(c))
    +o_b : N.Step() = to(b, Pc.pfcp_event(Pc.with_cause(Pc.with_seq(H.hex(msgs, 36n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(c)))), 72)))
    C.Check.report("the same while a Heartbeat Request of ours is out", Bool.and(sends(o_b, [5]), Bool.and(ngaps(o_b, 1n), Bool.and(sessions(o_b, 0n), Bool.not(up(o_b))))))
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

# Faithful model of eUPF v0.7.2 (node_association.go:53-81, pfcp_handlers.go:63-189)
# with 1 ms one-way propagation delay (2 ms RTT) and constant stamp 100.
type Peer is Data:
  Peer{assoc: Bool, fwd: Bool, failed: U32, pending: Bool, next_at: U32}

type Sim is Data:
  Sim{now: U32, st: S.State, t0: U32, peer: Peer}

def link_open(+now: U32, +cut_start: U32, +cut_end: U32) -> Bool:
  Bool.or(U32.is_lt(now, cut_start), Bool.not(U32.is_lt(now, cut_end)))

def t0_pick(+ms: U32, rest: Maybe<&2, U32>, hit: Bool) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{ms}
    case False{}:
      rest

def t0_ms(actions: List<&2, F.Action>) -> Maybe<&2, U32>:
  match actions:
    case Nil{}:
      None{}
    case F.TimerStart{timer, +ms} <> more:
      t0_pick(ms, t0_ms(more), U32.is_eq(timer, 0))
    case a <> more:
      t0_ms(more)

def next_t0(+now: U32, +cur: U32, m: Maybe<&2, U32>) -> U32:
  match m:
    case None{}:
      cur
    case Some{ms}:
      U32.add(now, ms)

def peer_del(p: Peer, +seq: U32) -> Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>:
  match p:
    case Peer{True{}, fwd, failed, pending, next_at}:
      (Peer{True{}, False{}, failed, pending, next_at}, Some{Up.N4.msg(55, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, seq, [Up.N4.byte(19, 1)])})
    case Peer{False{}, fwd, failed, pending, next_at}:
      (Peer{False{}, fwd, failed, pending, next_at}, Some{Up.N4.msg(55, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, seq, [Up.N4.byte(19, 72)])})

def peer_rx_setup(+now: U32, +assoc_resp: B.Bytes(), p: Peer, +seq: U32) -> Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>:
  match p:
    case Peer{True{}, fwd, failed, pending, next_at}:
      (Peer{True{}, fwd, failed, pending, next_at}, Some{Pc.node_seq(assoc_resp, seq)})
    case Peer{False{}, fwd, failed, pending, next_at}:
      (Peer{True{}, False{}, 0, False{}, U32.add(now, 1)}, Some{Pc.node_seq(assoc_resp, seq)})

def peer_rx_update(p: Peer, +seq: U32) -> Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>:
  match p:
    case Peer{True{}, fwd, failed, pending, next_at}:
      (Peer{True{}, fwd, failed, pending, next_at}, Some{Up.N4.msg(8, None{}, seq, [Up.N4.byte(19, 1)])})
    case Peer{False{}, fwd, failed, pending, next_at}:
      (Peer{False{}, fwd, failed, pending, next_at}, Some{Up.N4.msg(8, None{}, seq, [Up.N4.byte(19, 72)])})

def peer_rx_del_if(+p: Peer, +seq: U32, ok: Bool) -> Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>:
  match ok:
    case True{}:
      peer_del(p, seq)
    case False{}:
      (p, None{})

def peer_rx_upd_if(+p: Peer, +seq: U32, +kind: U32, ok: Bool) -> Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>:
  match ok:
    case True{}:
      peer_rx_update(p, seq)
    case False{}:
      peer_rx_del_if(p, seq, U32.is_eq(kind, 54))

def peer_rx_setup_if(+now: U32, +assoc_resp: B.Bytes(), +p: Peer, +seq: U32, +kind: U32, ok: Bool) -> Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>:
  match ok:
    case True{}:
      peer_rx_setup(now, assoc_resp, p, seq)
    case False{}:
      peer_rx_upd_if(p, seq, kind, U32.is_eq(kind, 7))

def peer_rx_hb_if(+now: U32, +assoc_resp: B.Bytes(), +p: Peer, +seq: U32, +kind: U32, ok: Bool) -> Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>:
  match ok:
    case True{}:
      (p, Some{Up.N4.heartbeat(2, stamp(100), seq)})
    case False{}:
      peer_rx_setup_if(now, assoc_resp, p, seq, kind, U32.is_eq(kind, 5))

def sim_reply_if(+rx_at: U32, +st: S.State, +t0: U32, +p2: Peer, +resp: B.Bytes(), more: List<&2, B.Bytes()>, back_open: Bool) -> Sigma<&2, &2, Sim, _ => List<&2, B.Bytes()>>:
  match back_open:
    case False{}:
      (Sim{rx_at, st, t0, p2}, more)
    case True{}:
      +o : N.Step() = H.step(st, Pc.pfcp_event(resp))
      +t0_2 : U32 = next_t0(rx_at, t0, t0_ms(K.Kernel.frames(o)))
      (Sim{rx_at, K.Kernel.state(o), t0_2, p2}, List.append(&2, B.Bytes(), Pc.pfcp_sends(K.Kernel.frames(o)), more))

def sim_rx(+now: U32, +cut_start: U32, +cut_end: U32, +st: S.State, +t0: U32, more: List<&2, B.Bytes()>, r: Sigma<&2, &2, Peer, _ => Maybe<&2, B.Bytes()>>) -> Sigma<&2, &2, Sim, _ => List<&2, B.Bytes()>>:
  match r:
    case (+p2, None{}):
      (Sim{now, st, t0, p2}, more)
    case (+p2, Some{+resp}):
      +rx_at : U32 = U32.add(now, 2)
      sim_reply_if(rx_at, st, t0, p2, resp, more, link_open(rx_at, cut_start, cut_end))

def sim_deliver_one(+now: U32, +assoc_resp: B.Bytes(), +cut_start: U32, +cut_end: U32, +st: S.State, +t0: U32, +p: Peer, +m: B.Bytes(), more: List<&2, B.Bytes()>, fwd_open: Bool) -> Sigma<&2, &2, Sim, _ => List<&2, B.Bytes()>>:
  match fwd_open:
    case False{}:
      (Sim{now, st, t0, p}, more)
    case True{}:
      +kind : U32 = Pc.pfcp_kind(m)
      +arr : U32 = U32.add(now, 1)
      sim_rx(now, cut_start, cut_end, st, t0, more, peer_rx_hb_if(arr, assoc_resp, p, Pc.pfcp_seq(m), kind, U32.is_eq(kind, 1)))

def sim_deliver_cont(k: Sim -> List<&2, B.Bytes()> -> Sim, r: Sigma<&2, &2, Sim, _ => List<&2, B.Bytes()>>) -> Sim:
  match r:
    case (s2, q2):
      k(s2, q2)

def sim_deliver(fuel: Nat, +assoc_resp: B.Bytes(), +cut_start: U32, +cut_end: U32, s: Sim, msgs: List<&2, B.Bytes()>) -> Sim:
  match fuel s msgs:
    case 0n _ _:
      s
    case _ _ Nil{}:
      s
    case 1n+f Sim{+now, +st, +t0, +p} +m <> more:
      sim_deliver_cont(s2 => q2 => sim_deliver(f, assoc_resp, cut_start, cut_end, s2, q2), sim_deliver_one(now, assoc_resp, cut_start, cut_end, st, t0, p, m, more, link_open(U32.add(now, 1), cut_start, cut_end)))

def peer_hb_ans(+now: U32, +fwd: Bool, +failed: U32, +st2: S.State, +t0_2: U32, ok: Bool) -> Sim:
  match ok:
    case True{}:
      Sim{now, st2, t0_2, Peer{True{}, fwd, 0, False{}, U32.add(now, 5002)}}
    case False{}:
      Sim{now, st2, t0_2, Peer{True{}, fwd, failed, True{}, U32.add(now, 5000)}}

def peer_send_hb(+now: U32, +cut_start: U32, +cut_end: U32, +fwd: Bool, +failed: U32, +st: S.State, +t0: U32, req_open: Bool) -> Sim:
  match req_open:
    case False{}:
      Sim{now, st, t0, Peer{True{}, fwd, failed, True{}, U32.add(now, 5000)}}
    case True{}:
      +o : N.Step() = H.step(st, asks(100))
      +t0_2 : U32 = next_t0(U32.add(now, 1), t0, t0_ms(K.Kernel.frames(o)))
      peer_hb_ans(now, fwd, failed, K.Kernel.state(o), t0_2, Bool.and(sends(o, [2]), link_open(U32.add(now, 2), cut_start, cut_end)))

def peer_timeout_if(+now: U32, +cut_start: U32, +cut_end: U32, +fwd: Bool, +f2: U32, +st: S.State, +t0: U32, below: Bool) -> Sim:
  match below:
    case False{}:
      Sim{now, st, t0, Peer{False{}, False{}, 0, False{}, 1000000}}
    case True{}:
      peer_send_hb(now, cut_start, cut_end, fwd, f2, st, t0, link_open(U32.add(now, 1), cut_start, cut_end))

def sim_peer_tick(+now: U32, +cut_start: U32, +cut_end: U32, +st: S.State, +t0: U32, p: Peer) -> Sim:
  match p:
    case Peer{False{}, fwd, failed, pending, next_at}:
      Sim{now, st, t0, Peer{False{}, fwd, 0, False{}, 1000000}}
    case Peer{True{}, +fwd, +failed, False{}, next_at}:
      peer_send_hb(now, cut_start, cut_end, fwd, failed, st, t0, link_open(U32.add(now, 1), cut_start, cut_end))
    case Peer{True{}, +fwd, +failed, True{}, next_at}:
      +f2 : U32 = U32.add(failed, 1)
      peer_timeout_if(now, cut_start, cut_end, fwd, f2, st, t0, U32.is_lt(f2, 3))

def sim_step_at(+assoc_resp: B.Bytes(), +cut_start: U32, +cut_end: U32, +st: S.State, +t0: U32, +p: Peer, +next_at: U32, peer_first: Bool) -> Sim:
  match peer_first:
    case True{}:
      sim_peer_tick(next_at, cut_start, cut_end, st, t0, p)
    case False{}:
      +o : N.Step() = H.step(st, F.TimerFired{0})
      +t0_2 : U32 = next_t0(t0, 1000000, t0_ms(K.Kernel.frames(o)))
      sim_deliver(16n, assoc_resp, cut_start, cut_end, Sim{t0, K.Kernel.state(o), t0_2, p}, Pc.pfcp_sends(K.Kernel.frames(o)))

def sim_step(+assoc_resp: B.Bytes(), +cut_start: U32, +cut_end: U32, s: Sim) -> Sim:
  match s:
    case Sim{now, +st, +t0, Peer{assoc, fwd, failed, pending, +next_at}}:
      sim_step_at(assoc_resp, cut_start, cut_end, st, t0, Peer{assoc, fwd, failed, pending, next_at}, next_at, U32.is_lt(next_at, t0))

def min_u32(+a: U32, +b: U32, a_lt: Bool) -> U32:
  match a_lt:
    case True{}:
      a
    case False{}:
      b

def sim_next_at(s: Sim) -> U32:
  match s:
    case Sim{now, st, +t0, Peer{assoc, fwd, failed, pending, +next_at}}:
      min_u32(next_at, t0, U32.is_lt(next_at, t0))

def sim_run_if(+s: Sim, cont: Sim -> Sim, done: Bool) -> Sim:
  match done:
    case True{}:
      s
    case False{}:
      cont(s)

def sim_run(fuel: Nat, +horizon: U32, +assoc_resp: B.Bytes(), +cut_start: U32, +cut_end: U32, +s: Sim) -> Sim:
  match fuel:
    case 0n:
      s
    case 1n+f:
      sim_run_if(s, x => sim_run(f, horizon, assoc_resp, cut_start, cut_end, sim_step(assoc_resp, cut_start, cut_end, x)), U32.is_lt(horizon, sim_next_at(s)))

def sim_active(+horizon: U32, s: Sim) -> Bool:
  match s:
    case Sim{now, +st, +t0, Peer{assoc, fwd, failed, pending, +next_at}}:
      Bool.and(U32.is_lt(horizon, min_u32(next_at, t0, U32.is_lt(next_at, t0))), Bool.and(Up.N4.up(st), Bool.and(assoc, Bool.and(fwd, Pc.sphase_is(st, "active")))))

def sim_cleared(+horizon: U32, s: Sim) -> Bool:
  match s:
    case Sim{now, +st, +t0, Peer{assoc, fwd, failed, pending, +next_at}}:
      Bool.and(U32.is_lt(horizon, min_u32(next_at, t0, U32.is_lt(next_at, t0))), Bool.and(Up.N4.up(st), Bool.and(assoc, Bool.and(Bool.not(fwd), Nat.is_eq(Pc.session_count(st), 0n)))))

def sim_blackholed(+horizon: U32, s: Sim) -> Bool:
  match s:
    case Sim{now, +st, +t0, Peer{assoc, fwd, failed, pending, +next_at}}:
      Bool.and(U32.is_lt(horizon, min_u32(next_at, t0, U32.is_lt(next_at, t0))), Bool.and(Up.N4.up(st), Bool.and(Bool.not(assoc), Bool.and(Bool.not(fwd), Pc.sphase_is(st, "active")))))

def peer_est(+msgs: List<&2, V.Vec>, +seq: U32, p: Peer) -> B.Bytes():
  match p:
    case Peer{True{}, fwd, failed, pending, next_at}:
      Pc.with_seq(H.hex(msgs, 36n), seq)
    case Peer{False{}, fwd, failed, pending, next_at}:
      Pc.with_cause(Pc.with_seq(H.hex(msgs, 36n), seq), 72)

def peer_mod(+msgs: List<&2, V.Vec>, +seq: U32, p: Peer) -> Sigma<&2, &2, Peer, _ => B.Bytes()>:
  match p:
    case Peer{True{}, fwd, failed, pending, next_at}:
      (Peer{True{}, True{}, failed, pending, next_at}, Pc.with_seq(H.hex(msgs, 42n), seq))
    case Peer{False{}, fwd, failed, pending, next_at}:
      (Peer{False{}, fwd, failed, pending, next_at}, Up.N4.msg(53, Some{[0, 0, 0, 0, 0, 0, 0, 2]}, seq, [Up.N4.byte(19, 72)]))

def ul_next(m: Maybe<&2, Sec.Nas.Count>) -> Sec.Nas.Count:
  match m:
    case None{}:
      Sec.Nas.Count.zero()
    case Some{c}:
      Sec.Nas.Count.next(c)

def ue_est_ctx(+ul_tpl: B.Bytes(), m: Maybe<&2, Sec.Nas.Ctx>) -> B.Bytes():
  match m:
    case None{}:
      []
    case Some{Sec.Ctx{keys, dl, ul}}:
      H.with_ie(38, G.NAS_PDU.write(Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.uplink(), ul_next(ul), [126, 0, 103, 1, 0, 17, 46, 1, 1, 193, 255, 255, 145, 123, 0, 7, 128, 0, 3, 0, 0, 13, 0, 18, 1, 129, 34, 1, 1, 37, 9, 8, 105, 110, 116, 101, 114, 110, 101, 116]), 0n, []), ul_tpl)

def ue_est_row(+ul_tpl: B.Bytes(), m: Maybe<&2, S.Ue>) -> B.Bytes():
  match m:
    case None{}:
      []
    case Some{+u}:
      ue_est_ctx(ul_tpl, S.Phase.ctx(S.Ue.phase(u)))

def ue_est_pdu(+ul_tpl: B.Bytes(), +st: S.State) -> B.Bytes():
  ue_est_row(ul_tpl, Tb.Table.get(S.Ue, 1, S.State.ues(st)))

def sim_reest_mod(+now: U32, +t0: U32, +st3: S.State, r: Sigma<&2, &2, Peer, _ => B.Bytes()>) -> Sim:
  match r:
    case (p2, resp):
      Sim{now, H.after(st3, Pc.pfcp_event(resp)), t0, p2}

def sim_reestablish(+msgs: List<&2, V.Vec>, s: Sim) -> Sim:
  match s:
    case Sim{+now, +st0, +t0, +p0}:
      +o1 : N.Step() = H.step(st0, H.on(1, ue_est_pdu(H.hex(msgs, 28n), st0)))
      +est : B.Bytes() = Pc.first_pfcp(K.Kernel.frames(o1))
      +st2 : S.State = H.after(K.Kernel.state(o1), Pc.pfcp_event(peer_est(msgs, Pc.pfcp_seq(est), p0)))
      +o3 : N.Step() = H.step(st2, H.on(1, H.hex(msgs, 40n)))
      +mod : B.Bytes() = Pc.first_pfcp(K.Kernel.frames(o3))
      sim_reest_mod(now, t0, K.Kernel.state(o3), peer_mod(msgs, Pc.pfcp_seq(mod), p0))

def peer_outage(+msgs: List<&2, V.Vec>, +st: S.State) -> IO(Unit):
  do IO<Unit>:
    +assoc_resp : B.Bytes() = H.hex(msgs, 1n)
    +kn : S.State = known(st, 100)
    +hb0 : U32 = Up.N4.heartbeat_ms()
    +brief : Sim = sim_run(120n, 22000, assoc_resp, hb0, U32.add(hb0, 8000), Sim{0, kn, hb0, Peer{True{}, True{}, 0, False{}, 5000}})
    C.Check.report("faithful eUPF (2 ms RTT): an 8 s outage at our heartbeat keeps association, session and forwarding intact", sim_active(22000, brief))
    +race_mid : Sim = sim_run(120n, 19000, assoc_resp, 100, 15600, Sim{0, kn, hb0, Peer{True{}, True{}, 0, False{}, 5100}})
    +race_new : Sim = sim_reestablish(msgs, race_mid)
    +race_dropped : Sim = sim_run(120n, 21000, assoc_resp, 100, 15600, race_new)
    +race_after : Sim = sim_run(120n, 32000, assoc_resp, 100, 15600, race_dropped)
    +race_stable : Sim = sim_run(120n, 48000, assoc_resp, 100, 15600, sim_reestablish(msgs, race_after))
    C.Check.report("faithful eUPF (2 ms RTT): re-association race (session re-established at ~17 s, old eUPF loop deletes association and session at 20.1 s) is caught via Cause 72, cleared, and recovered permanently", Bool.and(sim_active(19000, race_new), Bool.and(sim_blackholed(21000, race_dropped), Bool.and(sim_cleared(32000, race_after), sim_active(48000, race_stable)))))
    +ten_dropped : Sim = sim_run(120n, 15500, assoc_resp, 2, 10002, Sim{0, kn, hb0, Peer{True{}, True{}, 0, False{}, 0}})
    +ten_cut : Sim = sim_run(120n, 30000, assoc_resp, 2, 10002, ten_dropped)
    +ten_stable : Sim = sim_run(120n, 46000, assoc_resp, 2, 10002, sim_reestablish(msgs, ten_cut))
    C.Check.report("faithful eUPF (2 ms RTT): 10 s outage killing all 3 eUPF attempts (drop at 15 s, same stamp) recovers association, clears stale session and restores forwarding", Bool.and(sim_blackholed(15500, ten_dropped), Bool.and(sim_cleared(30000, ten_cut), sim_active(46000, ten_stable))))
    +long_cut : Sim = sim_run(160n, 40000, assoc_resp, 100, 20100, Sim{0, kn, hb0, Peer{True{}, True{}, 0, False{}, 5100}})
    +long_stable : Sim = sim_run(120n, 56000, assoc_resp, 100, 20100, sim_reestablish(msgs, long_cut))
    C.Check.report("faithful eUPF (2 ms RTT): 20 s outage without UPF restart recovers association, clears stale session and restores forwarding", Bool.and(sim_cleared(40000, long_cut), sim_active(56000, long_stable)))
    +silent : Sim = sim_run(120n, 16000, assoc_resp, 0, 0, Sim{0, kn, hb0, Peer{False{}, False{}, 0, False{}, 1000000}})
    +silent_stable : Sim = sim_run(120n, 30000, assoc_resp, 0, 0, sim_reestablish(msgs, silent))
    C.Check.report("faithful eUPF (2 ms RTT): peer drops association silently without network outage (same stamp); probe catches Cause 72, clears stale session and restores forwarding", Bool.and(sim_cleared(16000, silent), sim_active(30000, silent_stable)))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +st : S.State = H.active(msgs)
    forged(st)
    blind(msgs, st)
    first(st)
    numbers(msgs)
    spent(msgs, st)
    restarted(msgs, st)
    handed(msgs, st)
    renewed(msgs, st)
    unassociated(msgs)
    failing(msgs, st)
    peer_outage(msgs, st)
    +t : N.Step() = taken(msgs, lost(many(3000n, st)))
    crowd(turns(3000n, t, List.length(&2, U32, F.Actions.write(F.Actions.make(K.Kernel.frames(t)), []))))
