import Base
import ../bytes.bend as B
import ../table.bend as Tb
import ../state.bend as S
import ../ngap/gen/types.bend as G
import ../frame.bend as F
import ../step.bend as K
import ../amf/ngap.bend as N
import ../amf/gmm.bend as Gmm
import ../nas/security.bend as Sec
import ../aper.bend as Ap
import ../ngap/frame.bend as Fr
import ../ngap/gen/views.bend as V
import ../amf/route.bend as R
import ../smf/switch.bend as Sw
import ../amf/handover.bend as Ho
import ../smf/gsm.bend as Gsm
import ../smf/n4.bend as Up
import ../pfcp.bend as Pf
import ../tlv.bend as T
import ../ausf.bend as Au
import ../crypto/kdf.bend as Kd
import ../LAWS.bend as L
import ./lib.bend as P
import ./walk.bend as PW
import ./takeover.bend as PT
import ./path_switch.bend as PPs
import ./liveness.bend as PL
import ./kernel.bend as PK
import ./smf.bend as PSm
import ./fresh.bend as PF
import ./handover.bend as PH
import ./owed.bend as POw
import ./write.bend as PWr
import ./row.bend as PRo
import ./nas.bend as PN

# smf.handover.release_obligation
# -------------------------------
# A context in N2 handover owing releases: each of the ways its handover ends
# with the context kept sends them through the route then fixed; every step
# that leaves the handover pending keeps them owed.

# The handover's target asked or acknowledged is the association a message
# comes from: the context waits on it.
def Rb.aimed(+u: S.Ue, +assoc: U32, +ep: {S.Phase.pending(S.Ue.phase(u)) == Some{assoc} : Maybe<&2, U32>}, +es: {Tb.Table.present(B.Digits(), S.Ue.supi(u)) == True{} : Bool}, +eo: {U32.is_eq(S.Ue.assoc(u), assoc) == False{} : Bool}) -> {Ho.Ho.aimed(u, assoc) == True{} : Bool}:
  (%Equal.sym(Maybe<&2, U32>, S.Phase.pending(S.Ue.phase(u)), Some{assoc}, ep) : {Ho.Ho.waits(u, assoc, _) == True{} : Bool}; PH.Rs.waits(u, assoc, es, eo))

def Rb.pend(+u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +assoc: U32, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +et: {S.Leg.target(leg) == assoc : U32}) -> {S.Phase.pending(S.Ue.phase(u)) == Some{assoc} : Maybe<&2, U32>}:
  (%Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {S.Phase.pending(_) == Some{assoc} : Maybe<&2, U32>}; (%Equal.sym(U32, S.Leg.target(leg), assoc, et) : {Some{_} == Some{assoc} : Maybe<&2, U32>}; {==}))

# The guard of the pending handover fires.
def Rb.expired(+st: S.State, +entropy: B.Bytes(), +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}) -> {K.Kernel.step(st, F.TimerFired{k}, entropy) == N.Step.of(st, Ho.Ho.back(True{}, k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, Ho.Ho.expiry(k, u, leg), [N.Note{F.Warn{}, "NGAP: N2 handover guard expired; the UE stays with its owner"}])) : N.Step()}:
  +T = N.Step.of(st, Ho.Ho.back(True{}, k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, Ho.Ho.expiry(k, u, leg), [N.Note{F.Warn{}, "NGAP: N2 handover guard expired; the UE stays with its owner"}]))
  %Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.State.ues(st)), Some{u}, eg) : {N.Step.of(st, K.Kernel.fired_ue(st, k, _)) == T : N.Step()}
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {N.Step.of(st, Gmm.Gmm.expired(st, k, u, _)) == T : N.Step()}
  {==}

# Handover Cancel from the context's owner.
def Rb.cancel_found(+st: S.State, +assoc: U32, +amf: B.Bytes(), +ran: B.Bytes(), +cause: G.Cause, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +eid: {N.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}, +eo: {N.Owner.of(Tb.Table.get(S.Ue, k, S.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}) -> {N.Step.of(st, Ho.Ho.cancel_of_view(st, assoc, Done{V.HandoverCancel.View{amf, ran, cause}})) == N.Step.of(st, Ho.Ho.back(True{}, k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, [N.UeSend{S.Ue.assoc(u), S.Ue.stream(u), k, Ho.Ho.cancel_ack(k, S.Ue.ran_id(u))}], List.append(&2, N.Act, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.handover_cancelled())), [N.Note{F.Info{}, "NGAP: Handover Cancel; the target released"}]))) : N.Step()}:
  +T : N.Step() = N.Step.of(st, Ho.Ho.back(True{}, k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, [N.UeSend{S.Ue.assoc(u), S.Ue.stream(u), k, Ho.Ho.cancel_ack(k, S.Ue.ran_id(u))}], List.append(&2, N.Act, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.handover_cancelled())), [N.Note{F.Info{}, "NGAP: Handover Cancel; the target released"}])))
  +none : N.GOut() = (S.Keep{}, N.Ngap.unknown_ue(assoc))
  %Equal.sym(Maybe<&2, U32>, N.Ngap.ue_key(amf), Some{k}, eid) : {N.Step.of(st, N.Ue.found(N.Ue.keyed(_, k2 => N.Owner.of(Tb.Table.get(S.Ue, k2, S.State.ues(st)), assoc, ran)), none, +key => +ue => Ho.Ho.cancel_phase(key, ue, S.Ue.phase(ue)))) == T : N.Step()}
  %Equal.sym(Maybe<&2, S.Ue>, N.Owner.of(Tb.Table.get(S.Ue, k, S.State.ues(st)), assoc, ran), Some{u}, eo) : {N.Step.of(st, N.Ue.found(N.Ue.with_key(k, _), none, +key => +ue => Ho.Ho.cancel_phase(key, ue, S.Ue.phase(ue)))) == T : N.Step()}
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {N.Step.of(st, Ho.Ho.cancel_phase(k, u, _)) == T : N.Step()}
  {==}

# Handover Failure from the target asked.
def Rb.failure_found(+st: S.State, +assoc: U32, +amf: B.Bytes(), +cause: G.Cause, +diag: Maybe<&2, G.CriticalityDiagnostics>, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +owed: List<&2, U32>, +eid: {N.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, S.Asked{assoc}, owed} : S.Phase}, +es: {Tb.Table.present(B.Digits(), S.Ue.supi(u)) == True{} : Bool}, +eo: {U32.is_eq(S.Ue.assoc(u), assoc) == False{} : Bool}) -> {N.Step.of(st, Ho.Ho.failure_of_view(st, assoc, Done{V.HandoverFailure.View{amf, cause, diag}})) == N.Step.of(st, Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, [Ho.Ho.preparation_failure(k, u, cause)], [N.Note{F.Warn{}, "NGAP: Handover Failure; Handover Preparation Failure sent to the source"}])) : N.Step()}:
  +T : N.Step() = N.Step.of(st, Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, [Ho.Ho.preparation_failure(k, u, cause)], [N.Note{F.Warn{}, "NGAP: Handover Failure; Handover Preparation Failure sent to the source"}]))
  +none : N.GOut() = (S.Keep{}, N.Ngap.unknown_ue(assoc))
  +ea = Rb.aimed(u, assoc, Rb.pend(u, ctx, nh, source, S.Asked{assoc}, owed, assoc, eph, {==}), es, eo)
  %Equal.sym(Maybe<&2, U32>, N.Ngap.ue_key(amf), Some{k}, eid) : {N.Step.of(st, N.Ue.found(N.Ue.keyed(_, k2 => Ho.Ho.pending(Tb.Table.get(S.Ue, k2, S.State.ues(st)), assoc)), none, +key => +ue => Ho.Ho.failure_phase(assoc, key, ue, cause, S.Ue.phase(ue)))) == T : N.Step()}
  %Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.State.ues(st)), Some{u}, eg) : {N.Step.of(st, N.Ue.found(N.Ue.with_key(k, Ho.Ho.pending(_, assoc)), none, +key => +ue => Ho.Ho.failure_phase(assoc, key, ue, cause, S.Ue.phase(ue)))) == T : N.Step()}
  %Equal.sym(Bool, Ho.Ho.aimed(u, assoc), True{}, ea) : {N.Step.of(st, N.Ue.found(N.Ue.with_key(k, N.Owner.check(u, _)), none, +key => +ue => Ho.Ho.failure_phase(assoc, key, ue, cause, S.Ue.phase(ue)))) == T : N.Step()}
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, S.Asked{assoc}, owed}, eph) : {N.Step.of(st, Ho.Ho.failure_phase(assoc, k, u, cause, _)) == T : N.Step()}
  {==}

# The target's association reset: the row under k comes out at its source,
# Registered with the context the releases it was owed leave, and the reset
# carries Ho.back's actions for it whole.
def Rb.self(+t: U32, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +ea: {Ho.Ho.aimed(u, t) == True{} : Bool}, +y: Tb.Table(S.Ue), +ey: {Tb.Table.get(S.Ue, k, y) == Some{u} : Maybe<&2, S.Ue>}) -> {Tb.Table.get(S.Ue, k, PT.Tk.ues(N.Out.tx(Ho.Ho.down_row(t, k, u, S.Ue.phase(u))), y)) == Some{S.Ue.with_phase(u, S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}})} : Maybe<&2, S.Ue>}:
  +q : S.Phase = S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}}
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {Tb.Table.get(S.Ue, k, PT.Tk.ues(N.Out.tx(Ho.Ho.down_row(t, k, u, _)), y)) == Some{S.Ue.with_phase(u, q)} : Maybe<&2, S.Ue>}
  %Equal.sym(Bool, Ho.Ho.aimed(u, t), True{}, ea) : {Tb.Table.get(S.Ue, k, PT.Tk.ues(N.Out.tx(Ho.Ho.down_leg(k, u, ctx, nh, leg, owed, _, U32.is_eq(S.Ue.assoc(u), t))), y)) == Some{S.Ue.with_phase(u, q)} : Maybe<&2, S.Ue>}
  PT.Rephase.self(k, q, None{}, u, y, ey)

def Rb.row(+st: S.State, +t: U32, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +e: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +et: {S.Leg.target(leg) == t : U32}, +es: {Tb.Table.present(B.Digits(), S.Ue.supi(u)) == True{} : Bool}, +eo: {U32.is_eq(S.Ue.assoc(u), t) == False{} : Bool}) -> {Tb.Table.get(S.Ue, k, S.State.ues(N.Step.state(R.Route.reset(st, t)))) == Some{S.Ue.with_phase(u, S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}})} : Maybe<&2, S.Ue>}:
  +q : S.Phase = S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}}
  +ea = Rb.aimed(u, t, Rb.pend(u, ctx, nh, source, leg, owed, t, eph, et), es, eo)
  PH.Rs.reset(st, t, k, u, S.Ue.with_phase(u, q), e, eg, PH.Rs.assoc_phase(u, q, t, eo), y => ey => Rb.self(t, k, u, ctx, nh, source, leg, owed, eph, ea, y, ey))

def Rb.step_acts(+st: S.State, +o: N.GOut()) -> {N.Step.acts(N.Step.of(st, o)) == List.append(&2, N.Act, N.Out.acts(o), N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))) : List<&2, N.Act>}:
  match o:
    case (tx, acts):
      {==}

# Rows of a reset under other keys send k nothing.
def Rb.downs_none(+t: U32, rows: Tb.Table(S.Ue), +k: U32, +u: S.Ue, +hc: {S.Ues.clear(k, u, rows) == True{} : Bool}) -> {N.Acts.nas(k, N.Out.acts(Ho.Ho.downs(t, rows))) == [] : List<&2, B.Bytes()>}:
  match rows:
    case Nil{}:
      {==}
    case (+k1, +u1) <> +more:
      +a = Ho.Ho.down_row(t, k1, u1, S.Ue.phase(u1))
      +b = Ho.Ho.downs(t, more)
      +c = S.Row.conflicts(k, u, k1, u1)
      +n1 = P.Bool.or_false_l(U32.is_eq(k1, k), S.Ue.conflicts(u, u1), P.Bool.not_true(c, P.Bool.and_true_l(Bool.not(c), S.Ues.clear(k, u, more), hc)))
      +nk = Equal.trans(Bool, U32.is_eq(k, k1), U32.is_eq(k1, k), False{}, P.U32.sym(k, k1), n1)
      +ht = P.Bool.and_true_r(PF.Fs.only(k1, N.Out.tx(a)), PF.Fs.to_key(k1, N.Out.acts(a)), PF.Fs.row_only(t, k1, u1, S.Ue.phase(u1)))
      +ea = PF.Fs.nas_off(k1, k, N.Out.acts(a), ht, nk)
      +eb = Rb.downs_none(t, more, k, u, P.Bool.and_true_r(Bool.not(c), S.Ues.clear(k, u, more), hc))
      %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)), PF.Fs.acts_join(a, b)) : {N.Acts.nas(k, _) == [] : List<&2, B.Bytes()>}
      %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b))), List.append(&2, B.Bytes(), N.Acts.nas(k, N.Out.acts(a)), N.Acts.nas(k, N.Out.acts(b))), PF.Fs.nas_app(k, N.Out.acts(a), N.Out.acts(b))) : {_ == [] : List<&2, B.Bytes()>}
      %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, N.Out.acts(a)), [], ea) : {List.append(&2, B.Bytes(), _, N.Acts.nas(k, N.Out.acts(b))) == [] : List<&2, B.Bytes()>}
      eb

# The actions xs carry x whole, with no protected NAS message to k around it.
def Rb.Block(+k: U32, xs: List<&2, N.Act>, x: List<&2, N.Act>) -> Data:
  Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => Sigma<&2, &2, {xs == List.append(&2, N.Act, pre, List.append(&2, N.Act, x, post)) : List<&2, N.Act>}, _ => Sigma<&2, &2, {N.Acts.nas(k, pre) == [] : List<&2, B.Bytes()>}, _ => {N.Acts.nas(k, post) == [] : List<&2, B.Bytes()>}>>>>

def Rb.nas_nil(+k: U32, +xs: List<&2, N.Act>, +ys: List<&2, N.Act>, +ex: {N.Acts.nas(k, xs) == [] : List<&2, B.Bytes()>}, +ey: {N.Acts.nas(k, ys) == [] : List<&2, B.Bytes()>}) -> {N.Acts.nas(k, List.append(&2, N.Act, xs, ys)) == [] : List<&2, B.Bytes()>}:
  %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, xs, ys)), List.append(&2, B.Bytes(), N.Acts.nas(k, xs), N.Acts.nas(k, ys)), PF.Fs.nas_app(k, xs, ys)) : {_ == [] : List<&2, B.Bytes()>}
  %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, xs), [], ex) : {List.append(&2, B.Bytes(), _, N.Acts.nas(k, ys)) == [] : List<&2, B.Bytes()>}
  ey

def Rb.block_l(+k: U32, +ys: List<&2, N.Act>, +ey: {N.Acts.nas(k, ys) == [] : List<&2, B.Bytes()>}, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, b: Rb.Block(k, xs, x)) -> Rb.Block(k, List.append(&2, N.Act, ys, xs), x):
  match b:
    case (+pre, (+post, (+e, (+ep, +eq)))):
      +r = List.append(&2, N.Act, x, post)
      (List.append(&2, N.Act, ys, pre), (post, ((%Equal.sym(List<&2, N.Act>, xs, List.append(&2, N.Act, pre, r), e) : {List.append(&2, N.Act, ys, _) == List.append(&2, N.Act, List.append(&2, N.Act, ys, pre), r) : List<&2, N.Act>}; PL.Lv.app_assoc(ys, pre, r)), (Rb.nas_nil(k, ys, pre, ey, ep), eq))))

def Rb.block_r(+k: U32, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, b: Rb.Block(k, xs, x), +ys: List<&2, N.Act>, +ey: {N.Acts.nas(k, ys) == [] : List<&2, B.Bytes()>}) -> Rb.Block(k, List.append(&2, N.Act, xs, ys), x):
  match b:
    case (+pre, (+post, (+e, (+ep, +eq)))):
      +m = List.append(&2, N.Act, x, post)
      +z = List.append(&2, N.Act, x, List.append(&2, N.Act, post, ys))
      +ez = Equal.trans(List<&2, N.Act>, List.append(&2, N.Act, List.append(&2, N.Act, pre, m), ys), List.append(&2, N.Act, pre, List.append(&2, N.Act, m, ys)), List.append(&2, N.Act, pre, z), Equal.sym(List<&2, N.Act>, List.append(&2, N.Act, pre, List.append(&2, N.Act, m, ys)), List.append(&2, N.Act, List.append(&2, N.Act, pre, m), ys), PL.Lv.app_assoc(pre, m, ys)), Equal.cong(List<&2, N.Act>, List<&2, N.Act>, l => List.append(&2, N.Act, pre, l), List.append(&2, N.Act, m, ys), z, Equal.sym(List<&2, N.Act>, z, List.append(&2, N.Act, m, ys), PL.Lv.app_assoc(x, post, ys))))
      (pre, (List.append(&2, N.Act, post, ys), ((%Equal.sym(List<&2, N.Act>, xs, List.append(&2, N.Act, pre, m), e) : {List.append(&2, N.Act, _, ys) == List.append(&2, N.Act, pre, z) : List<&2, N.Act>}; ez), (ep, Rb.nas_nil(k, post, ys, eq, ey)))))

# Of a reset, the row under k gives its actions whole; no other row sends k anything.
def Rb.block_row(+t: U32, +k: U32, +u: S.Ue, +k0: U32, +u0: S.Ue, +more: Tb.Table(S.Ue), +b: Bool, +eb: {U32.is_eq(k0, k) == b : Bool}, +er: {Tb.Table.hit(S.Ue, u0, Tb.Table.get(S.Ue, k, more), b) == Some{u} : Maybe<&2, S.Ue>}, +hc: {S.Ues.clear(k0, u0, more) == True{} : Bool}, ih: {Tb.Table.get(S.Ue, k, more) == Some{u} : Maybe<&2, S.Ue>} -> Rb.Block(k, N.Out.acts(Ho.Ho.downs(t, more)), N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u))))) -> Rb.Block(k, List.append(&2, N.Act, N.Out.acts(Ho.Ho.down_row(t, k0, u0, S.Ue.phase(u0))), N.Out.acts(Ho.Ho.downs(t, more))), N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u)))):
  match b:
    case True{}:
      +ek = P.U32.eq_of_is_eq(k0, k, eb)
      +eu = P.Some.inj(S.Ue, u0, u, er)
      +a = N.Out.acts(Ho.Ho.down_row(t, k0, u0, S.Ue.phase(u0)))
      +bs = N.Out.acts(Ho.Ho.downs(t, more))
      %eu : Rb.Block(k, List.append(&2, N.Act, a, bs), N.Out.acts(Ho.Ho.down_row(t, k, _, S.Ue.phase(_))))
      %ek : Rb.Block(_, List.append(&2, N.Act, a, bs), N.Out.acts(Ho.Ho.down_row(t, _, u0, S.Ue.phase(u0))))
      ([], (bs, ({==}, ({==}, Rb.downs_none(t, more, k0, u0, hc)))))
    case False{}:
      +a = N.Out.acts(Ho.Ho.down_row(t, k0, u0, S.Ue.phase(u0)))
      +ht = P.Bool.and_true_r(PF.Fs.only(k0, N.Out.tx(Ho.Ho.down_row(t, k0, u0, S.Ue.phase(u0)))), PF.Fs.to_key(k0, a), PF.Fs.row_only(t, k0, u0, S.Ue.phase(u0)))
      +nk = Equal.trans(Bool, U32.is_eq(k, k0), U32.is_eq(k0, k), False{}, P.U32.sym(k, k0), eb)
      Rb.block_l(k, a, PF.Fs.nas_off(k0, k, a, ht, nk), N.Out.acts(Ho.Ho.downs(t, more)), N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u))), ih(er))

def Rb.downs_block(+t: U32, rows: Tb.Table(S.Ue), +k: U32, +u: S.Ue, +er: {Tb.Table.get(S.Ue, k, rows) == Some{u} : Maybe<&2, S.Ue>}, +un: {S.Ues.unique(rows) == True{} : Bool}) -> Rb.Block(k, N.Out.acts(Ho.Ho.downs(t, rows)), N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u)))):
  match rows:
    case Nil{}:
      Empty.absurd(Rb.Block(k, N.Out.acts(Ho.Ho.downs(t, [])), N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u)))), P.Refute.none_some(S.Ue, u, er))
    case (+k0, +u0) <> +more:
      +a = Ho.Ho.down_row(t, k0, u0, S.Ue.phase(u0))
      +b = Ho.Ho.downs(t, more)
      %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)), PF.Fs.acts_join(a, b)) : Rb.Block(k, _, N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u))))
      Rb.block_row(t, k, u, k0, u0, more, U32.is_eq(k0, k), {==}, er, P.Bool.and_true_l(S.Ues.clear(k0, u0, more), S.Ues.unique(more), un), e2 => Rb.downs_block(t, more, k, u, e2, P.Bool.and_true_r(S.Ues.clear(k0, u0, more), S.Ues.unique(more), un)))

# The row under k, of a reset of its target, is Ho.back to the source.
def Rb.row_back(+t: U32, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +ea: {Ho.Ho.aimed(u, t) == True{} : Bool}) -> {N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u))) == N.Out.acts(Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}])) : List<&2, N.Act>}:
  +x = N.Out.acts(Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {N.Out.acts(Ho.Ho.down_row(t, k, u, _)) == x : List<&2, N.Act>}
  %Equal.sym(Bool, Ho.Ho.aimed(u, t), True{}, ea) : {N.Out.acts(Ho.Ho.down_leg(k, u, ctx, nh, leg, owed, _, U32.is_eq(S.Ue.assoc(u), t))) == x : List<&2, N.Act>}
  {==}

def Rb.reset_block(+st: S.State, +t: U32, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +e: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +et: {S.Leg.target(leg) == t : U32}, +es: {Tb.Table.present(B.Digits(), S.Ue.supi(u)) == True{} : Bool}, +eo: {U32.is_eq(S.Ue.assoc(u), t) == False{} : Bool}) -> Rb.Block(k, N.Step.acts(R.Route.reset(st, t)), N.Out.acts(Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))):
  +x = N.Out.acts(Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))
  +o = Ho.Ho.down(st, t)
  +s1 = N.Step.of(st, o)
  +d = N.Out.acts(o)
  +g = N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))
  +dr = N.Step.acts(R.Route.drop(N.Step.state(s1), t))
  +ea = Rb.aimed(u, t, Rb.pend(u, ctx, nh, source, leg, owed, t, eph, et), es, eo)
  bd : Rb.Block(k, d, x) = (%Rb.row_back(t, k, u, ctx, nh, source, leg, owed, eph, ea) : Rb.Block(k, d, _); Rb.downs_block(t, S.State.ues(st), k, u, eg, e))
  bs : Rb.Block(k, N.Step.acts(s1), x) = (%Equal.sym(List<&2, N.Act>, N.Step.acts(s1), List.append(&2, N.Act, d, g), Rb.step_acts(st, o)) : Rb.Block(k, _, x); Rb.block_r(k, d, x, bd, g, PF.Fs.amute_nas(k, g, PF.Fs.gone_mute(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st))))))
  Rb.block_r(k, N.Step.acts(s1), x, bs, dr, PF.Fs.amute_nas(k, dr, PRo.Ro.drop_mute(N.Step.state(s1), t)))

# Every step keeps a row property under k
# ---------------------------------------
# Every row under k holds r (PH.Hs.rows): where keys name one row each, the
# row under k holds it before the step, and every phase a step writes under k
# holds it by what PL.Lv.ob says of it (Rb.at_of). So the releases owed
# (PH.Owes), the NAS context held (PH.Holds) and each release listed once
# (PH.Once) are kept while a handover is pending under k.

def L.smf.handover.release_obligation(st, entropy, k, u, ctx, nh, source, leg, owed, psi, q, assoc, stream, len, bytes, crit, value, ies, c, amf, ran, cause, diag, v, rkey, rassoc, rstream, rran, held, more, keys, dl, ul, side, own, p, before, after, xs, ts, eu, eg, eph):
  +tc = N.Step.of(st, Ho.Ho.back(True{}, k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, [N.UeSend{S.Ue.assoc(u), S.Ue.stream(u), k, Ho.Ho.cancel_ack(k, S.Ue.ran_id(u))}], List.append(&2, N.Act, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.handover_cancelled())), [N.Note{F.Info{}, "NGAP: Handover Cancel; the target released"}])))
  +tf = N.Step.of(st, Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, [Ho.Ho.preparation_failure(k, u, cause)], [N.Note{F.Warn{}, "NGAP: Handover Failure; Handover Preparation Failure sent to the source"}]))
  +w = S.Ue.with_phase(u, S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}})
  +x = N.Out.acts(Ho.Ho.back(False{}, k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))
  +rest = Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, Sec.Ctx{keys, Sec.Nas.Count.next(dl), ul})
  +sealed = Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(q, Gsm.Gsm.release_command(q)))
  +hp : {S.Phase.secured(S.Ue.phase(u)) == True{} : Bool} = (%Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {S.Phase.secured(_) == True{} : Bool}; {==})
  (ea => ep => ei => ew => eid => eo => PW.Rt.view(V.HandoverCancel.View, x => {x == tc : N.Step()}, st, entropy, assoc, stream, len, bytes, 0, 10, crit, value, ies, c, i => V.HandoverCancel.view(i), r => Ho.Ho.cancel_of_view(st, assoc, r), Done{V.HandoverCancel.View{amf, ran, cause}}, ep, ei, {==}, ea, {==}, ew, Rb.cancel_found(st, assoc, amf, ran, cause, k, u, ctx, nh, source, leg, owed, eid, eo, eph)),
   el => hi => eo => ea => ep => ei => ew => eid => PW.Rt.view(V.HandoverFailure.View, x => {x == tf : N.Step()}, st, entropy, assoc, stream, len, bytes, 2, 13, crit, value, ies, c, i => V.HandoverFailure.view(i), r => Ho.Ho.failure_of_view(st, assoc, r), Done{V.HandoverFailure.View{amf, cause, diag}}, ep, ei, {==}, ea, {==}, ew, Rb.failure_found(st, assoc, amf, cause, diag, k, u, ctx, nh, source, owed, eid, eg, (%el : {S.Ue.phase(u) == S.Handover{ctx, nh, source, _, owed} : S.Phase}; eph), PWr.Wr.supi_held(S.State.ues(st), k, u, hi, eg, hp), eo)),
   Rb.expired(st, entropy, k, u, ctx, nh, source, leg, owed, eg, eph),
   +et => +hi => +eo => (Rb.row(st, assoc, k, u, ctx, nh, source, leg, owed, eu, eg, eph, et, PWr.Wr.supi_held(S.State.ues(st), k, u, hi, eg, hp), eo), Rb.block_l(k, [N.Note{F.Info{}, "NGAP: association down; its UE contexts and sessions released"}], {==}, N.Step.acts(R.Route.reset(st, assoc)), x, Rb.reset_block(st, assoc, k, u, ctx, nh, source, leg, owed, eu, eg, eph, et, PWr.Wr.supi_held(S.State.ues(st), k, u, hi, eg, hp), eo)), +ep => +ei => +ew => (PH.Rs.at_setup(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, v, k, w, Rb.row(st, assoc, k, u, ctx, nh, source, leg, owed, eu, eg, eph, et, PWr.Wr.supi_held(S.State.ues(st), k, u, hi, eg, hp), eo), ep, ei, ew), (%Equal.sym(N.Step(), K.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), R.Route.setup(st, assoc, Done{v}), PH.Rs.setup_step(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, v, ep, ei, ew)) : Rb.Block(k, K.Kernel.actions(_), x); Rb.block_r(k, N.Step.acts(R.Route.reset(st, assoc)), x, Rb.reset_block(st, assoc, k, u, ctx, nh, source, leg, owed, eu, eg, eph, et, PWr.Wr.supi_held(S.State.ues(st), k, u, hi, eg, hp), eo), [N.Setup{assoc, N.NgSetup.reply(S.State.config(st), v)}], {==})))),
   {==},
   hr => (%Equal.sym(Bool, Sec.Nas.Count.room(dl), True{}, hr) : {N.Out.then(N.Out.seal_if(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.release_plain(q), m => Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), m), _), c => Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, c)) == (Gsm.Gsm.Told.ctx(rest), Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), sealed) <> Gsm.Gsm.Told.acts(rest)) : Sigma<&2, &2, Sec.Nas.Ctx, _ => List<&2, N.Act>>}; PSm.Rl.then(Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), sealed), rest)),
   hr => (%Equal.sym(Bool, Sec.Nas.Count.room(dl), False{}, hr) : {N.Out.then(N.Out.seal_if(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.release_plain(q), m => Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), m), _), c => Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, c)) == Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, Sec.Ctx{keys, dl, ul}) : Sigma<&2, &2, Sec.Nas.Ctx, _ => List<&2, N.Act>>}; PSm.Rl.skip(Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, Sec.Ctx{keys, dl, ul}))),
   {==},
   {==},
   PWr.Ow.add_self(q, more),
   e => PWr.Ow.add_keep(psi, q, more, e),
   e => PWr.Ow.add_held(q, more, e),
   e => PWr.Ow.add_fresh(q, more, e),
   {==}, {==}, {==}, {==},
   e => PWr.Ow.distinct_add_all(xs, more, e),
   {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})
