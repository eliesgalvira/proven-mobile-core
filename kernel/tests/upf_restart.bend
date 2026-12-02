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
    C.Check.report("a Heartbeat Request with a small stamp before our first one is answered, then the answer: the association up, with its heartbeats", Bool.and(sends(o_f, []), Bool.and(untouched(o_f), Bool.and(up(o_f), runs(o_f, 30000)))))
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
    C.Check.report("its answer is taken, and the next one's", Bool.and(runs(o3, 30000), Bool.and(sends(o4, [1]), runs(to(o4, answer(o4, 100)), 30000))))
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
    +b2 : N.Step() = fire(K.Kernel.state(to(b1, answer(b1, 100))))
    C.Check.report("two Heartbeat Requests in a row: one number, then the next", Bool.and(spends(kn, 0, [1], 1, b1), spends(K.Kernel.state(b1), 0, [1], 1, b2)))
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
    +t : N.Step() = taken(msgs, lost(many(3000n, st)))
    crowd(turns(3000n, t, List.length(&2, U32, F.Actions.write(F.Actions.make(K.Kernel.frames(t)), []))))
