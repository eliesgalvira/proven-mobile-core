import Base
import ../bytes.bend as B
import ../aper.bend as Ap
import ../ngap/frame.bend as Fr
import ../ngap/gen/types.bend as G
import ../ngap/gen/views.bend as V
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ../amf/route.bend as R
import ../amf/handover.bend as Ho
import ../smf/switch.bend as Sw
import ../LAWS.bend as L
import ./lib.bend as P
import ./walk.bend as PW
import ./takeover.bend as PT

# amf.relay.fits
# --------------
# An outcome of a message from association assoc: answered to it alone, or
# within a frame.

def Rl.fine(+assoc: U32, +o: N.Step()) -> Bool:
  Bool.or(F.Items.only_to(assoc, K.Kernel.frames(o)), N.Acts.fit(K.Kernel.actions(o)))

def Rl.ok(+assoc: U32, +st: S.State, o: N.GOut()) -> Type:
  {Rl.fine(assoc, N.Step.of(st, o)) == True{} : Bool}

# One NGAP message among them, to association to.
def Rl.one(+x: Bool, +f: Bool, +e: {x == True{} : Bool}) -> {Bool.or(Bool.and(x, True{}), f) == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({Bool.or(Bool.and(False{}, True{}), f) == True{} : Bool}, P.Refute.bool(e))

def Rl.back(+assoc: U32, +cause: G.Cause, +text: String, +st: S.State) -> Rl.ok(assoc, st, (S.Keep{}, [N.ErrInd{assoc, cause}, N.Note{F.Warn{}, text}])):
  Rl.one(U32.is_eq(assoc, assoc), N.Acts.fit([N.ErrInd{assoc, cause}, N.Note{F.Warn{}, text}]), P.U32.is_eq_refl(assoc))

def Rl.bad(+assoc: U32, +st: S.State) -> Rl.ok(assoc, st, (S.Keep{}, N.Ngap.bad_view(assoc))):
  Rl.back(assoc, N.Ngap.abstract(), "NGAP: message rejected, abstract syntax error", st)

def Rl.unknown(+assoc: U32, +st: S.State) -> Rl.ok(assoc, st, (S.Keep{}, N.Ngap.unknown_ue(assoc))):
  Rl.back(assoc, N.Ngap.radio_cause(G.CauseRadioNetwork.unknown_local_UE_NGAP_ID()), "NGAP: UE-associated message for a UE this association does not own", st)

def Rl.failed(+assoc: U32, +st: S.State, +ran: B.Bytes(), +key: U32, +ue: S.Ue, +c: G.Cause, +eo: {N.Owner.of(Tb.Table.get(S.Ue, key, S.State.ues(st)), assoc, ran) == Some{ue} : Maybe<&2, S.Ue>}) -> Rl.ok(assoc, st, Ho.Ho.fail(key, ue, c)):
  Rl.one(U32.is_eq(S.Ue.assoc(ue), assoc), N.Acts.fit(N.Out.acts(Ho.Ho.fail(key, ue, c))), PW.Walk.second({Tb.Table.get(S.Ue, key, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, {U32.is_eq(S.Ue.assoc(ue), assoc) == True{} : Bool}, PT.Own.get(Tb.Table.get(S.Ue, key, S.State.ues(st)), assoc, ran, ue, eo)))

def Rl.within(+assoc: U32, +o: N.Step(), +ef: {N.Acts.fit(K.Kernel.actions(o)) == True{} : Bool}) -> {Rl.fine(assoc, o) == True{} : Bool}:
  P.Bool.or_r(F.Items.only_to(assoc, K.Kernel.frames(o)), N.Acts.fit(K.Kernel.actions(o)), ef)

def Rl.required(+st: S.State, +assoc: U32, +ies: List<&2, Fr.Ie>, +r: Result<&2, &2, B.Err, V.HandoverRequired.View>) -> Rl.ok(assoc, st, Ho.Ho.required_of_view(st, assoc, ies, r)):
  PW.Hw.required(o => Rl.ok(assoc, st, o), st, assoc, ies, r, Rl.bad(assoc, st), Rl.unknown(assoc, st), amf => +ran => +key => +ue => +c => ek => +eo => Rl.failed(assoc, st, ran, key, ue, c, eo), amf => ran => +key => +ue => +ctx => +nh => +t => +cfg => +cause => +container => +i => +more => ek => eo => ne => released => eph => +ef => Rl.within(assoc, N.Step.of(st, Ho.Ho.asks(key, ue, ctx, nh, t, cfg, cause, container, i <> more)), ef))

def Rl.acknowledged(+st: S.State, +assoc: U32, +stream: U32, +r: Result<&2, &2, B.Err, V.HandoverRequestAcknowledge.View>) -> Rl.ok(assoc, st, Ho.Ho.ack_of_view(st, assoc, stream, r)):
  PW.Hw.ack(o => Rl.ok(assoc, st, o), st, assoc, stream, r, Rl.bad(assoc, st), Rl.unknown(assoc, st), amf => key => ue => ek => ep => {==}, amf => +ran => +admitted => +container => +key => +ue => +ctx => +nh => source => +owed => t => ek => ep => eph => +ef => Rl.within(assoc, N.Step.of(st, Ho.Ho.commands(assoc, stream, key, ue, ran, Sw.Sw.admitted(admitted), container, ctx, nh, owed)), ef))

def Rl.status(+st: S.State, +assoc: U32, +r: Result<&2, &2, B.Err, V.UplinkRANStatusTransfer.View>) -> Rl.ok(assoc, st, Ho.Ho.status_of_view(st, assoc, r)):
  PW.Hw.status(o => Rl.ok(assoc, st, o), st, assoc, r, Rl.bad(assoc, st), Rl.unknown(assoc, st), why => {==}, amf => ran => +container => +key => ue => +t => +r2 => +s => ek => eo => +ef => Rl.within(assoc, N.Step.of(st, (S.Keep{}, [N.UeSend{t, s, key, Ho.Ho.dl_status(key, r2, container)}])), ef))

# What every routed outcome of a message has, its step has.
def Rl.step(+st: S.State, +entropy: B.Bytes(), +assoc: U32, +stream: U32, +len: U32, +bytes: B.Bytes(), +kind: U32, +code: U32, +crit: U32, +value: B.Bytes(), +ies: List<&2, Fr.Ie>, +c: Ap.Cur, +ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{kind, code, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}, +ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}, +eup: {S.Assocs.has(assoc, S.State.assocs(st)) == True{} : Bool}, +en: {N.Ngap.is_ng_setup(U32.to_nat(kind), U32.to_nat(code)) == False{} : Bool}, h: Rl.ok(assoc, st, R.Route.d2(True{}, st, assoc, stream, U32.to_nat(kind), U32.to_nat(code), ies, entropy, N.Ngap.is_initial_ue_message(U32.to_nat(kind), U32.to_nat(code))))) -> {Rl.fine(assoc, K.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy)) == True{} : Bool}:
  +o = N.Step.of(st, R.Route.d2(True{}, st, assoc, stream, U32.to_nat(kind), U32.to_nat(code), ies, entropy, N.Ngap.is_initial_ue_message(U32.to_nat(kind), U32.to_nat(code))))
  e = Equal.sym(N.Step(), K.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), o, PW.Rt.routed(st, entropy, assoc, stream, len, bytes, kind, code, crit, value, ies, c, ep, ei, en, eup))
  %e : {Rl.fine(assoc, _) == True{} : Bool}
  h

def L.amf.relay.fits(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, k, ue, ids, ie, cfg, caps, nh, items, container, ei, eup):
  (+ep => Rl.step(st, entropy, assoc, stream, len, bytes, 0, 12, crit, value, ies, c, ep, ei, eup, {==}, Rl.required(st, assoc, ies, V.HandoverRequired.view(ies))), (+ep => Rl.step(st, entropy, assoc, stream, len, bytes, 1, 13, crit, value, ies, c, ep, ei, eup, {==}, Rl.acknowledged(st, assoc, stream, V.HandoverRequestAcknowledge.view(ies))), (+ep => Rl.step(st, entropy, assoc, stream, len, bytes, 0, 49, crit, value, ies, c, ep, ei, eup, {==}, Rl.status(st, assoc, V.UplinkRANStatusTransfer.view(ies))), ({==}, ({==}, {==})))))
