import Base
import ../bytes.bend as B
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./lib/amf.bend as A
import ./lib/pfcp.bend as Pc
import ./lib/handover.bend as H
import ./vectors/capture-handover.bend as Capture

# An association going down, or its NG Setup again, answers for every UE it
# takes part in an N2 handover of in one Actions frame (count: u32, unbounded
# body): what a UE is owed, up to 14 releases of sessions dropped during the
# handover, does not go there, and 2241 such UEs still fit in 262144 octets.
# Each UE drains its own in a step of its own.

def octets(+o: N.Step()) -> Nat:
  List.length(&2, U32, F.Actions.write(F.Actions.make(K.Kernel.frames(o)), []))

def down_to(n: Nat, +psi: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      psi <> down_to(p, U32.add(psi, 1))

# What a UE in handover is made to be instead.
type Being is Data:
  Moving{}
  Idle{}
  Renewing{}
  Switching{}

def phase_as(k: Being, +owed: List<&2, U32>, p: S.Phase) -> S.Phase:
  match k p:
    case Moving{} S.Handover{ctx, nh, so, leg, o}:
      S.Handover{ctx, nh, so, leg, owed}
    case Idle{} S.Handover{ctx, nh, so, leg, o}:
      S.Registered{ctx, nh, None{}}
    case Renewing{} S.Handover{+ctx, nh, so, leg, o}:
      S.Renewing{S.Guard{0}, ctx, nh, S.Rekey{ctx, owed}}
    case Switching{} S.Handover{ctx, nh, so, leg, o}:
      S.Switching{ctx, nh, owed}
    case _ other:
      other

# The i-th copy of the context, with identities of its own.
def copy(+i: U32, k: Being, +owed: List<&2, U32>, u: S.Ue) -> S.Ue:
  match u:
    case S.Ue{a, r, s, sp, tm, rg, n, p, ld}:
      S.Ue{a, N.Ngap.big(U32.add(i, 1)), s, Some{[U32.shrn(i, 8n), U32.and(255, i)]}, Some{i}, rg, n, phase_as(k, owed, p), ld}

def copies(n: Nat, +k: Being, +owed: List<&2, U32>, +u: S.Ue) -> Tb.Table(S.Ue):
  match n:
    case 0n:
      []
    case 1n++p:
      +i : U32 = U32.from_nat(p)
      (U32.add(1, U32.shln(i, 1n)), copy(i, k, owed, u)) <> copies(p, k, owed, u)

# The session given to each of them.
def sessions(n: Nat, s: S.Session) -> Tb.Table(S.Session):
  match n s:
    case 0n _:
      []
    case 1n++p S.Session{S.SId{ue, +psi, +ip, +teid}, +var}:
      +i : U32 = U32.from_nat(p)
      (U32.add(2, U32.shln(i, 1n)), S.Session{S.SId{U32.add(1, U32.shln(i, 1n)), psi, U32.add(ip, i), U32.add(teid, i)}, var}) <> sessions(p, S.Session{S.SId{ue, psi, ip, teid}, var})

def sessions_of(+n: Nat, ss: Tb.Table(S.Session)) -> Tb.Table(S.Session):
  match ss:
    case Nil{}:
      []
    case (k, s) <> more:
      sessions(n, s)

def many_of(+n: Nat, +k: Being, +owed: List<&2, U32>, +one: Nat, m: Maybe<&2, S.Ue>, st: S.State) -> S.State:
  match m st:
    case Some{+u} S.State{config, subs, assocs, ues, ss, pfcp_seq, next_ue, n4}:
      S.State{config, subs, assocs, copies(n, k, owed, u), sessions_of(one, ss), pfcp_seq, next_ue, n4}
    case None{} other:
      other

# n UEs in the state's UE's handover, each owed the releases.
def many(+n: Nat, +owed: List<&2, U32>, +st: S.State) -> S.State:
  many_of(n, Moving{}, owed, 0n, A.ue1(st), st)

# n UEs of a kind with a session each, their gNB going down.
def gone(+n: Nat, +k: Being, +owed: List<&2, U32>, +st: S.State) -> Nat:
  octets(H.step(many_of(n, k, owed, n, A.ue1(st), st), F.NgapAssocDown{2}))

def fits(+name: String, +n: Nat, +o: N.Step()) -> IO(Unit):
  +size : Nat = octets(o)
  C.Check.report(Nat.show(n) ++ " UEs, " ++ name ++ ": an Actions frame of " ++ Nat.show(size) ++ " octets, " ++ Nat.show(List.length(&2, N.Act, K.Kernel.actions(o))) ++ " actions", Nat.is_le(size, 262144n))

def resets(+what: String, +n: Nat, +st: S.State, +setup: F.Evt) -> IO(Unit):
  do IO<Unit>:
    fits(what ++ ", the target's NG Setup again", n, H.step(st, setup))
    fits(what ++ ", the target's association down", n, H.step(st, F.NgapAssocDown{1}))
    fits(what ++ ", the source's association down", n, H.step(st, F.NgapAssocDown{2}))

# Every UE's turn in order: one release for each session it was owed, under its
# own downlink COUNTs, and nothing owed after.
def turns(+keys: Tb.Table(S.Ue), +owed: List<&2, U32>, +st: S.State, +ok: Bool) -> Bool:
  match keys:
    case Nil{}:
      ok
    case (+k, u) <> +more:
      +o : N.Step() = H.step(st, F.TimerFired{k})
      +st1 : S.State = K.Kernel.state(o)
      turns(more, owed, st1, Bool.and(ok, Bool.and(Nat.is_eq(List.length(&2, B.Bytes(), N.Acts.nas(k, K.Kernel.actions(o))), List.length(&2, U32, owed)), Bool.and(A.fresh(st, k, o), Bool.and(Nat.is_le(octets(o), 262144n), Nat.is_eq(List.length(&2, U32, S.Ue.owed(Tb.Table.get(S.Ue, k, S.State.ues(st1)))), 0n))))))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +o_ps : N.Step() = H.step(H.active(msgs), H.on(2, H.hex(msgs, 51n)))
    +st : S.State = H.after(H.after(K.Kernel.state(o_ps), Pc.pfcp_event(Pc.with_seq(H.hex(msgs, 53n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o_ps)))))), H.on(2, H.hex(msgs, 59n)))
    +setup : F.Evt = H.on(1, H.hex(msgs, 8n))
    +owed : List<&2, U32> = down_to(14n, 2)
    resets("owed 14 releases each", 1n, many(1n, owed, st), setup)
    resets("owed nothing", 1n, many(1n, [], st), setup)
    resets("owed 14 releases each", 300n, many(300n, owed, st), setup)
    resets("owed 14 releases each", 2241n, many(2241n, owed, st), setup)
    +st_r : S.State = H.after(many(300n, owed, st), setup)
    C.Check.report("300 UEs, each then at its turn: the 14 releases it is owed, each once, under its own downlink COUNTs", turns(S.State.ues(st_r), owed, st_r, True{}))
    resets("owed nothing", 2241n, many(2241n, [], st), setup)
    +idle : Nat = gone(300n, Idle{}, [], st)
    C.Check.report("300 UEs with a session each, their gNB's association down: " ++ Nat.show(idle) ++ " octets, the same when each is in a renewal owing 14 releases or in a Path Switch that refused 14 sessions", Bool.and(Nat.is_le(9000n, idle), Bool.and(Nat.is_eq(gone(300n, Renewing{}, owed, st), idle), Nat.is_eq(gone(300n, Switching{}, owed, st), idle))))
