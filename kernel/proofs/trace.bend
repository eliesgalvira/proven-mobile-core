import Base
import ../bytes.bend as B
import ../table.bend as Tb
import ../state.bend as S
import ../frame.bend as F
import ../step.bend as K
import ../smf/gsm.bend as Gs
import ../nas/security.bend as N
import ../amf/ngap.bend as Ng
import ../LAWS.bend as L
import ./lib.bend as P
import ./handover.bend as PHo

# Proof of kernel.trace.well_formed: the initial state is well formed by
# computation, each step keeps it so by the laws that prove each invariant,
# and a trace is a fold of steps.

def Tr.none_valid(+c: S.Cfg, e: {S.State.config(S.State.initial()) == Some{c} : Maybe<&2, S.Cfg>}) -> {S.Cfg.valid(c) == True{} : Bool}:
  Empty.absurd({S.Cfg.valid(c) == True{} : Bool}, P.Refute.none_some(S.Cfg, c, e))

def Tr.initial() -> L.Trace.WellFormed(S.State.initial()):
  (c => e => Tr.none_valid(c, e), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, (k => {==}, k => {==}))))))))))))

def Tr.config(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +c: S.Cfg, e: @d: S.Cfg -> {S.State.config(st) == Some{d} : Maybe<&2, S.Cfg>} -> {S.Cfg.valid(d) == True{} : Bool}, +ec: {S.State.config(K.Kernel.state(K.Kernel.step(st, ev, entropy))) == Some{c} : Maybe<&2, S.Cfg>}) -> {S.Cfg.valid(c) == True{} : Bool}:
  Pair.snd({S.State.config(S.State.initial()) == None{} : Maybe<&2, S.Cfg>}, {S.Cfg.valid(c) == True{} : Bool}, L.kernel.config.valid(st, ev, entropy, c, e, ec))

def Tr.unique(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +e: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}) -> {S.Ues.unique(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({S.Ues.unique(S.State.ues(S.State.initial())) == True{} : Bool}, {S.Ues.unique(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.amf.indexes.unique(st, ev, entropy, e))

def Tr.identified(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +ei: {S.Ues.identified(S.State.ues(st)) == True{} : Bool}) -> {S.Ues.identified(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({S.Ues.identified(S.State.ues(S.State.initial())) == True{} : Bool}, {S.Ues.identified(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.amf.contexts.identified(st, ev, entropy, eu, ei))

def Tr.owned(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +e: {S.Sessions.owned(S.State.sessions(st), S.State.ues(st)) == True{} : Bool}) -> {S.Sessions.owned(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy))), S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({S.Sessions.owned(S.State.sessions(S.State.initial()), S.State.ues(S.State.initial())) == True{} : Bool}, {S.Sessions.owned(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy))), S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.amf.sessions.owned(st, ev, entropy, e))

def Tr.never_created(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +e: {S.Ues.guarded(S.State.ues(st)) == True{} : Bool}) -> {S.Ues.guarded(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({S.Ues.guarded(S.State.ues(S.State.initial())) == True{} : Bool}, {S.Ues.guarded(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.amf.contexts.never_created(st, ev, entropy, e))

def Tr.set_up(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +e: {S.Ues.set_up(S.State.ues(st), S.State.assocs(st)) == True{} : Bool}) -> {S.Ues.set_up(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))), S.State.assocs(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({S.Ues.set_up(S.State.ues(S.State.initial()), S.State.assocs(S.State.initial())) == True{} : Bool}, {S.Ues.set_up(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))), S.State.assocs(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.amf.contexts.set_up(st, ev, entropy, e))

def Tr.known(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +e: {S.Sessions.known(S.State.sessions(st)) == True{} : Bool}) -> {S.Sessions.known(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({S.Sessions.known(S.State.sessions(S.State.initial())) == True{} : Bool}, {S.Sessions.known(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.smf.sessions.known(st, ev, entropy, e))

def Tr.bounded(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +e: {Gs.Gsm.bounded(S.State.sessions(st)) == True{} : Bool}) -> {Gs.Gsm.bounded(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({Gs.Gsm.bounded(S.State.sessions(S.State.initial())) == True{} : Bool}, {Gs.Gsm.bounded(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.smf.accept.bounded(st, ev, entropy, e))

def Tr.pool(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +e: {S.Sessions.unique(S.State.sessions(st)) == True{} : Bool}) -> {S.Sessions.unique(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Pair.snd({S.Sessions.unique(S.State.sessions(S.State.initial())) == True{} : Bool}, {S.Sessions.unique(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, L.smf.ip_pool.unique(st, ev, entropy, e))

def Tr.fourth(-A: Type, -B: Type, -C: Type, -D: Type, -E: Type, p: A & (B & (C & (D & E)))) -> D:
  match p:
    case (a, (b, (c, (d, e)))):
      d

# The fourth conjunct of state.ids.free: the keys stay apart after the step.
def Tr.free(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +f: {S.Ids.free(S.State.ues(st), S.State.sessions(st)) == True{} : Bool}, +o: {S.Sessions.owned(S.State.sessions(st), S.State.ues(st)) == True{} : Bool}) -> {S.Ids.free(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))), S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  Tr.fourth({S.State.fresh(st) == Some{0} : Maybe<&2, U32>} -> {Tb.Table.get(S.Ue, 0, S.State.ues(st)) == None{} : Maybe<&2, S.Ue>}, {Tb.Table.get(S.Ue, 0, S.State.ues(st)) == None{} : Maybe<&2, S.Ue>} -> {Tb.Table.has(S.Ue, 0, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool} -> {S.State.fresh(st) == Some{0} : Maybe<&2, U32>}, {S.Ids.free(S.State.ues(S.State.initial()), S.State.sessions(S.State.initial())) == True{} : Bool}, {S.Ids.free(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))), S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}, ({Tb.Table.has(S.Ue, 0, S.State.ues(st)) == True{} : Bool} -> {Tb.Table.has(S.Session, 0, S.State.sessions(st)) == False{} : Bool}) & ({Tb.Table.has(S.Ue, S.N4.timer(), S.State.ues(st)) == False{} : Bool} & {Tb.Table.has(S.Session, S.N4.timer(), S.State.sessions(st)) == False{} : Bool}), L.state.ids.free(st, ev, entropy, 0, f, o))

def Tr.single(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +u: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +s: {S.Ues.single(S.State.ues(st)) == True{} : Bool}) -> {S.Ues.single(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))) == True{} : Bool}:
  +ues = S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))
  P.Bool.and_true_r(S.Ues.unique(ues), S.Ues.single(ues), PHo.So.step(st, ev, entropy, P.Bool.and_intro(S.Ues.unique(S.State.ues(st)), S.Ues.single(S.State.ues(st)), u, s)))

def Tr.commanded(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +u: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, c: @j: U32 -> {Ng.Fresh.commanded(Tb.Table.get(S.Ue, j, S.State.ues(st))) == True{} : Bool}, +k: U32) -> {Ng.Fresh.commanded(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))))) == True{} : Bool}:
  Pair.fst({Ng.Fresh.commanded(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))))) == True{} : Bool}, {Ng.Fresh.command_only(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))), Ng.Acts.nas(k, K.Kernel.actions(K.Kernel.step(st, ev, entropy)))) == True{} : Bool} & ({Ng.Fresh.same_command(Tb.Table.get(S.Ue, k, S.State.ues(st)), Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))))) == True{} : Bool} & ({Tb.Table.present(N.Nas.Ctx, S.Ue.retired(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))))) == True{} : Bool} -> {Ng.Acts.plain(k, K.Kernel.actions(K.Kernel.step(st, ev, entropy))) == False{} : Bool})), L.nas_sec.renewal_quiet(st, ev, entropy, k, u, c(k)))

def Tr.owed_once(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +u: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, ow: @j: U32 -> {S.Ue.owed_once(Tb.Table.get(S.Ue, j, S.State.ues(st))) == True{} : Bool}, +k: U32) -> {S.Ue.owed_once(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))))) == True{} : Bool}:
  L.amf.handover.owed_once(st, ev, entropy, k, u, ow(k))

def Tr.kept(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), cfg: @d: S.Cfg -> {S.State.config(st) == Some{d} : Maybe<&2, S.Cfg>} -> {S.Cfg.valid(d) == True{} : Bool}, +u: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +i: {S.Ues.identified(S.State.ues(st)) == True{} : Bool}, +o: {S.Sessions.owned(S.State.sessions(st), S.State.ues(st)) == True{} : Bool}, +g: {S.Ues.guarded(S.State.ues(st)) == True{} : Bool}, +s: {S.Ues.set_up(S.State.ues(st), S.State.assocs(st)) == True{} : Bool}, +f: {S.Ids.free(S.State.ues(st), S.State.sessions(st)) == True{} : Bool}, +k: {S.Sessions.known(S.State.sessions(st)) == True{} : Bool}, +a: {Gs.Gsm.bounded(S.State.sessions(st)) == True{} : Bool}, +p: {S.Sessions.unique(S.State.sessions(st)) == True{} : Bool}, +sg: {S.Ues.single(S.State.ues(st)) == True{} : Bool}, cm: @j: U32 -> {Ng.Fresh.commanded(Tb.Table.get(S.Ue, j, S.State.ues(st))) == True{} : Bool}, ow: @j: U32 -> {S.Ue.owed_once(Tb.Table.get(S.Ue, j, S.State.ues(st))) == True{} : Bool}) -> L.Trace.WellFormed(K.Kernel.state(K.Kernel.step(st, ev, entropy))):
  (c => ec => Tr.config(st, ev, entropy, c, cfg, ec), (Tr.unique(st, ev, entropy, u), (Tr.identified(st, ev, entropy, u, i), (Tr.owned(st, ev, entropy, o), (Tr.never_created(st, ev, entropy, g), (Tr.set_up(st, ev, entropy, s), (Tr.free(st, ev, entropy, f, o), (Tr.known(st, ev, entropy, k), (Tr.bounded(st, ev, entropy, a), (Tr.pool(st, ev, entropy, p), (Tr.single(st, ev, entropy, u, sg), (k => Tr.commanded(st, ev, entropy, u, cm, k), k => Tr.owed_once(st, ev, entropy, u, ow, k)))))))))))))

def Tr.step(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), wf: L.Trace.WellFormed(st)) -> L.Trace.WellFormed(K.Kernel.state(K.Kernel.step(st, ev, entropy))):
  match wf:
    case (cfg, (u, (i, (o, (g, (s, (f, (k, (a, (p, (sg, (cm, ow)))))))))))):
      Tr.kept(st, ev, entropy, cfg, u, i, o, g, s, f, k, a, p, sg, cm, ow)


def Tr.next(+st: S.State, i: F.Input, wf: L.Trace.WellFormed(st)) -> L.Trace.WellFormed(L.Trace.next(st, i)):
  match i:
    case F.Input{entropy, event}:
      Tr.step(st, event, entropy, wf)

def Tr.from(trace: List<&2, F.Input>, +st: S.State, wf: L.Trace.WellFormed(st)) -> L.Trace.WellFormed(L.Trace.run(trace, st)):
  match trace:
    case Nil{}:
      wf
    case +i <> more:
      Tr.from(more, L.Trace.next(st, i), Tr.next(st, i, wf))

def L.kernel.trace.well_formed(trace):
  Tr.from(trace, S.State.initial(), Tr.initial())
