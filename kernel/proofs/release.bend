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
import ./downlink.bend as PDl
import ./nas.bend as PN

# smf.handover.release_obligation
# -------------------------------
# A context in N2 handover owing releases: each of the ways its handover ends
# with the context kept sends them through the route then fixed; every step
# that leaves the handover pending keeps them owed.

# The handover's target asked or acknowledged is the association a message
# comes from: the context waits on it.
def Rb.aimed(+u: S.Ue, +assoc: U32, +sp: B.Digits(), +ep: {S.Phase.pending(S.Ue.phase(u)) == Some{assoc} : Maybe<&2, U32>}, +es: {S.Ue.supi(u) == Some{sp} : Maybe<&2, B.Digits()>}, +eo: {U32.is_eq(S.Ue.assoc(u), assoc) == False{} : Bool}) -> {Ho.Ho.aimed(u, assoc) == True{} : Bool}:
  (%Equal.sym(Maybe<&2, U32>, S.Phase.pending(S.Ue.phase(u)), Some{assoc}, ep) : {Ho.Ho.waits(u, assoc, _) == True{} : Bool}; PH.Rs.waits(u, assoc, sp, es, eo))

def Rb.pend(+u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +assoc: U32, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +et: {S.Leg.target(leg) == assoc : U32}) -> {S.Phase.pending(S.Ue.phase(u)) == Some{assoc} : Maybe<&2, U32>}:
  (%Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {S.Phase.pending(_) == Some{assoc} : Maybe<&2, U32>}; (%Equal.sym(U32, S.Leg.target(leg), assoc, et) : {Some{_} == Some{assoc} : Maybe<&2, U32>}; {==}))

# The guard of the pending handover fires.
def Rb.expired(+st: S.State, +entropy: B.Bytes(), +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}) -> {K.Kernel.step(st, F.TimerFired{k}, entropy) == N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, Ho.Ho.expiry(k, u, leg), [N.Note{F.Warn{}, "NGAP: N2 handover guard expired; the UE stays with its owner"}])) : N.Step()}:
  +T = N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, Ho.Ho.expiry(k, u, leg), [N.Note{F.Warn{}, "NGAP: N2 handover guard expired; the UE stays with its owner"}]))
  %Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.State.ues(st)), Some{u}, eg) : {N.Step.of(st, K.Kernel.fired_ue(st, k, _)) == T : N.Step()}
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {N.Step.of(st, Gmm.Gmm.expired(st, k, u, _)) == T : N.Step()}
  {==}

# Handover Cancel from the context's owner.
def Rb.cancel_found(+st: S.State, +assoc: U32, +amf: B.Bytes(), +ran: B.Bytes(), +cause: G.Cause, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +eid: {N.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}, +eo: {N.Owner.of(Tb.Table.get(S.Ue, k, S.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}) -> {N.Step.of(st, Ho.Ho.cancel_of_view(st, assoc, Done{V.HandoverCancel.View{amf, ran, cause}})) == N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, [N.UeSend{S.Ue.assoc(u), S.Ue.stream(u), k, Ho.Ho.cancel_ack(k, S.Ue.ran_id(u))}], List.append(&2, N.Act, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.handover_cancelled())), [N.TimerCancel{k}, N.Note{F.Info{}, "NGAP: Handover Cancel; the target released"}]))) : N.Step()}:
  +T : N.Step() = N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, [N.UeSend{S.Ue.assoc(u), S.Ue.stream(u), k, Ho.Ho.cancel_ack(k, S.Ue.ran_id(u))}], List.append(&2, N.Act, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.handover_cancelled())), [N.TimerCancel{k}, N.Note{F.Info{}, "NGAP: Handover Cancel; the target released"}])))
  +none : N.GOut() = (S.Keep{}, N.Ngap.unknown_ue(assoc))
  %Equal.sym(Maybe<&2, U32>, N.Ngap.ue_key(amf), Some{k}, eid) : {N.Step.of(st, N.Ue.found(N.Ue.keyed(_, k2 => N.Owner.of(Tb.Table.get(S.Ue, k2, S.State.ues(st)), assoc, ran)), none, +key => +ue => Ho.Ho.cancel_phase(key, ue, S.Ue.phase(ue)))) == T : N.Step()}
  %Equal.sym(Maybe<&2, S.Ue>, N.Owner.of(Tb.Table.get(S.Ue, k, S.State.ues(st)), assoc, ran), Some{u}, eo) : {N.Step.of(st, N.Ue.found(N.Ue.with_key(k, _), none, +key => +ue => Ho.Ho.cancel_phase(key, ue, S.Ue.phase(ue)))) == T : N.Step()}
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {N.Step.of(st, Ho.Ho.cancel_phase(k, u, _)) == T : N.Step()}
  {==}

# Handover Failure from the target asked.
def Rb.failure_found(+st: S.State, +assoc: U32, +amf: B.Bytes(), +cause: G.Cause, +diag: Maybe<&2, G.CriticalityDiagnostics>, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +owed: List<&2, U32>, +sp: B.Digits(), +eid: {N.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, S.Asked{assoc}, owed} : S.Phase}, +es: {S.Ue.supi(u) == Some{sp} : Maybe<&2, B.Digits()>}, +eo: {U32.is_eq(S.Ue.assoc(u), assoc) == False{} : Bool}) -> {N.Step.of(st, Ho.Ho.failure_of_view(st, assoc, Done{V.HandoverFailure.View{amf, cause, diag}})) == N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, None{}, [Ho.Ho.preparation_failure(k, u, cause)], [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: Handover Failure; Handover Preparation Failure sent to the source"}])) : N.Step()}:
  +T : N.Step() = N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, None{}, [Ho.Ho.preparation_failure(k, u, cause)], [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: Handover Failure; Handover Preparation Failure sent to the source"}]))
  +none : N.GOut() = (S.Keep{}, N.Ngap.unknown_ue(assoc))
  +ea = Rb.aimed(u, assoc, sp, Rb.pend(u, ctx, nh, source, S.Asked{assoc}, owed, assoc, eph, {==}), es, eo)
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
  PT.Rephase.self(k, q, u, y, ey)

def Rb.row(+st: S.State, +t: U32, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +sp: B.Digits(), +e: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +et: {S.Leg.target(leg) == t : U32}, +es: {S.Ue.supi(u) == Some{sp} : Maybe<&2, B.Digits()>}, +eo: {U32.is_eq(S.Ue.assoc(u), t) == False{} : Bool}) -> {Tb.Table.get(S.Ue, k, S.State.ues(N.Step.state(R.Route.reset(st, t)))) == Some{S.Ue.with_phase(u, S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}})} : Maybe<&2, S.Ue>}:
  +q : S.Phase = S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}}
  +ea = Rb.aimed(u, t, sp, Rb.pend(u, ctx, nh, source, leg, owed, t, eph, et), es, eo)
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
def Rb.row_back(+t: U32, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +ea: {Ho.Ho.aimed(u, t) == True{} : Bool}) -> {N.Out.acts(Ho.Ho.down_row(t, k, u, S.Ue.phase(u))) == N.Out.acts(Ho.Ho.back(k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}])) : List<&2, N.Act>}:
  +x = N.Out.acts(Ho.Ho.back(k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {N.Out.acts(Ho.Ho.down_row(t, k, u, _)) == x : List<&2, N.Act>}
  %Equal.sym(Bool, Ho.Ho.aimed(u, t), True{}, ea) : {N.Out.acts(Ho.Ho.down_leg(k, u, ctx, nh, leg, owed, _, U32.is_eq(S.Ue.assoc(u), t))) == x : List<&2, N.Act>}
  {==}

def Rb.reset_block(+st: S.State, +t: U32, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +sp: B.Digits(), +e: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +et: {S.Leg.target(leg) == t : U32}, +es: {S.Ue.supi(u) == Some{sp} : Maybe<&2, B.Digits()>}, +eo: {U32.is_eq(S.Ue.assoc(u), t) == False{} : Bool}) -> Rb.Block(k, N.Step.acts(R.Route.reset(st, t)), N.Out.acts(Ho.Ho.back(k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))):
  +x = N.Out.acts(Ho.Ho.back(k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))
  +o = Ho.Ho.down(st, t)
  +s1 = N.Step.of(st, o)
  +d = N.Out.acts(o)
  +g = N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))
  +dr = N.Step.acts(R.Route.drop(N.Step.state(s1), t))
  +ea = Rb.aimed(u, t, sp, Rb.pend(u, ctx, nh, source, leg, owed, t, eph, et), es, eo)
  bd : Rb.Block(k, d, x) = (%Rb.row_back(t, k, u, ctx, nh, source, leg, owed, eph, ea) : Rb.Block(k, d, _); Rb.downs_block(t, S.State.ues(st), k, u, eg, e))
  bs : Rb.Block(k, N.Step.acts(s1), x) = (%Equal.sym(List<&2, N.Act>, N.Step.acts(s1), List.append(&2, N.Act, d, g), Rb.step_acts(st, o)) : Rb.Block(k, _, x); Rb.block_r(k, d, x, bd, g, PF.Fs.amute_nas(k, g, PF.Fs.gone_mute(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st))))))
  Rb.block_r(k, N.Step.acts(s1), x, bs, dr, PF.Fs.amute_nas(k, dr, PDl.Fq.drop_mute(N.Step.state(s1), t)))

# Every step keeps a row property under k
# ---------------------------------------
# Every row under k holds r (PH.Hs.rows): where keys name one row each, the
# row under k holds it before the step, and every phase a step writes under k
# holds it by what PL.Lv.ob says of it (Rb.at_of). So the releases owed
# (PH.Owes), the NAS context held (PH.Holds) and each release listed once
# (PH.Once) are kept while a handover is pending under k.

def Rb.phase_has(p: S.Phase, +psi: U32) -> {S.Phase.owes(p, psi) == S.Owed.has(psi, PL.Lv.owed_p(p)) : Bool}:
  match p:
    case S.Handover{ctx, nh, source, leg, owed}:
      {==}
    case S.Created{}:
      {==}
    case S.Identifying{guard}:
      {==}
    case S.Authenticating{guard, av, resynced, supi}:
      {==}
    case S.SecurityMode{guard, ctx, k_amf}:
      {==}
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      {==}
    case S.Registered{ctx, nh, released}:
      {==}
    case S.Switching{guard, ctx, nh, released}:
      {==}
    case S.Renewing{guard, ctx, nh, S.Rekey{o, owed}}:
      {==}
    case S.Renewing{guard, ctx, nh, S.Challenge{av, rs}}:
      {==}
    case S.Releasing{guard}:
      {==}

def Rb.owes_has(m: Maybe<&2, S.Ue>, +psi: U32) -> {S.Ue.owes(m, psi) == S.Owed.has(psi, PL.Lv.owed_m(m)) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      Rb.phase_has(S.Ue.phase(u), psi)

def Rb.all_cons(+p: S.Phase, +psi: U32, +x: U32, +more: List<&2, U32>, +b: Bool, +eb: {U32.is_eq(x, psi) == b : Bool}, +hh: {Bool.or(b, S.Owed.has(psi, more)) == True{} : Bool}, +ha: {Bool.and(S.Phase.owes(p, x), PL.Lv.owes_all(p, more)) == True{} : Bool}, ih: {S.Owed.has(psi, more) == True{} : Bool} -> {PL.Lv.owes_all(p, more) == True{} : Bool} -> {S.Phase.owes(p, psi) == True{} : Bool}) -> {S.Phase.owes(p, psi) == True{} : Bool}:
  match b:
    case True{}:
      +ex = P.U32.eq_of_is_eq(x, psi, eb)
      (%ex : {S.Phase.owes(p, _) == True{} : Bool}; P.Bool.and_true_l(S.Phase.owes(p, x), PL.Lv.owes_all(p, more), ha))
    case False{}:
      ih(hh, P.Bool.and_true_r(S.Phase.owes(p, x), PL.Lv.owes_all(p, more), ha))

def Rb.all_has(+p: S.Phase, +psi: U32, xs: List<&2, U32>, +hh: {S.Owed.has(psi, xs) == True{} : Bool}, +ha: {PL.Lv.owes_all(p, xs) == True{} : Bool}) -> {S.Phase.owes(p, psi) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({S.Phase.owes(p, psi) == True{} : Bool}, P.Refute.bool(hh))
    case +x <> +more:
      Rb.all_cons(p, psi, x, more, U32.is_eq(x, psi), {==}, hh, ha, e1 => e2 => Rb.all_has(p, psi, more, e1, e2))

def Rb.owes(+st0: S.State, +k: U32, +psi: U32, +ep: {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(st0)), psi) == True{} : Bool}, +p: S.Phase, +h: {PL.Lv.ob(st0, k, p) == True{} : Bool}) -> {PH.Hs.holds(PH.Owes{psi}, p) == True{} : Bool}:
  +m = Tb.Table.get(S.Ue, k, S.State.ues(st0))
  +kept = Bool.and(N.Fresh.holds(PF.Fs.ctx(st0, k), S.Phase.nas(p), []), PL.Lv.once(st0, k, p))
  hh : {S.Owed.has(psi, PL.Lv.owed_m(m)) == True{} : Bool} = Equal.trans(Bool, S.Owed.has(psi, PL.Lv.owed_m(m)), S.Ue.owes(m, psi), True{}, Equal.sym(Bool, S.Ue.owes(m, psi), S.Owed.has(psi, PL.Lv.owed_m(m)), Rb.owes_has(m, psi)), ep)
  P.Bool.or_swap(S.Phase.idle(p), S.Phase.owes(p, psi), P.Bool.or_mono(S.Phase.idle(p), Bool.and(PL.Lv.owes_all(p, PL.Lv.owed_m(m)), kept), S.Phase.owes(p, psi), h, e => Rb.all_has(p, psi, PL.Lv.owed_m(m), hh, P.Bool.and_true_l(PL.Lv.owes_all(p, PL.Lv.owed_m(m)), kept, e))))

# A phase written in N2 handover lists each release once where the row
# under k did before the step.
def Rb.once(+st0: S.State, +k: U32, +wo: {S.Ue.owed_once(Tb.Table.get(S.Ue, k, S.State.ues(st0))) == True{} : Bool}, +p: S.Phase, +h: {PL.Lv.ob(st0, k, p) == True{} : Bool}) -> {S.Phase.owed_once(p) == True{} : Bool}:
  match p:
    case S.Handover{+c, +n, +so, +l, +o}:
      +m = Tb.Table.get(S.Ue, k, S.State.ues(st0))
      +q : S.Phase = S.Handover{c, n, so, l, o}
      +kept = N.Fresh.holds(PF.Fs.ctx(st0, k), Some{c}, [])
      +ho = P.Bool.and_true_r(kept, PL.Lv.once(st0, k, q), P.Bool.and_true_r(PL.Lv.owes_all(q, PL.Lv.owed_m(m)), Bool.and(kept, PL.Lv.once(st0, k, q)), h))
      P.Bool.or_true_l(S.Owed.distinct(o), Bool.not(S.Ue.owed_once(m)), (%Equal.sym(Bool, S.Ue.owed_once(m), True{}, wo) : {Bool.not(_) == False{} : Bool}; {==}), ho)
    case S.Created{}:
      {==}
    case S.Identifying{guard}:
      {==}
    case S.Authenticating{guard, av, resynced, supi}:
      {==}
    case S.SecurityMode{guard, ctx, k_amf}:
      {==}
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      {==}
    case S.Registered{ctx, nh, released}:
      {==}
    case S.Switching{guard, ctx, nh, released}:
      {==}
    case S.Renewing{guard, ctx, nh, step}:
      {==}
    case S.Releasing{guard}:
      {==}

# What the row property needs of st0 under k: the releases psi owed there,
# the NAS context b held there, or each release owed there listed once.
def Rb.Ok(+st0: S.State, +k: U32, r: PH.Rw) -> Data:
  match r:
    case PH.Owes{psi}:
      {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(st0)), psi) == True{} : Bool}
    case PH.Holds{b}:
      {b == PF.Fs.ctx(st0, k) : Maybe<&2, Sec.Nas.Ctx>}
    case PH.Once{}:
      {S.Ue.owed_once(Tb.Table.get(S.Ue, k, S.State.ues(st0))) == True{} : Bool}
    case _:
      Empty

def Rb.at_of(+st0: S.State, +k: U32, r: PH.Rw, +wo: Rb.Ok(st0, k, r), +p: S.Phase, +h: {PL.Lv.ob(st0, k, p) == True{} : Bool}) -> {PH.Hs.holds(r, p) == True{} : Bool}:
  match r:
    case PH.Owes{+psi}:
      Rb.owes(st0, k, psi, wo, p, h)
    case PH.Holds{+b}:
      +kept = N.Fresh.holds(PF.Fs.ctx(st0, k), S.Phase.nas(p), [])
      +both = Bool.and(kept, PL.Lv.once(st0, k, p))
      (%Equal.sym(Maybe<&2, Sec.Nas.Ctx>, b, PF.Fs.ctx(st0, k), wo) : {Bool.or(S.Phase.idle(p), N.Fresh.holds(_, S.Phase.nas(p), [])) == True{} : Bool}; P.Bool.or_mono(S.Phase.idle(p), Bool.and(PL.Lv.owes_all(p, PL.Lv.owed_m(Tb.Table.get(S.Ue, k, S.State.ues(st0)))), both), kept, h, e => P.Bool.and_true_l(kept, PL.Lv.once(st0, k, p), P.Bool.and_true_r(PL.Lv.owes_all(p, PL.Lv.owed_m(Tb.Table.get(S.Ue, k, S.State.ues(st0)))), both, e))))
    case PH.Once{}:
      Rb.once(st0, k, wo, p, h)
    case PH.Idle{}:
      Empty.absurd({PH.Hs.holds(PH.Idle{}, p) == True{} : Bool}, wo)
    case PH.From{m, key, acts}:
      Empty.absurd({PH.Hs.holds(PH.From{m, key, acts}, p) == True{} : Bool}, wo)
    case PH.Fresh{b, rb, msgs}:
      Empty.absurd({PH.Hs.holds(PH.Fresh{b, rb, msgs}, p) == True{} : Bool}, wo)

def Rb.under(+st0: S.State, +k: U32, +r: PH.Rw, +wo: Rb.Ok(st0, k, r), +key: U32, +p: S.Phase, +ek: {key == k : U32}, +h: {PL.Lv.ob(st0, key, p) == True{} : Bool}) -> {PH.Hs.holds(r, p) == True{} : Bool}:
  Rb.at_of(st0, k, r, wo, p, (%ek : {PL.Lv.ob(st0, _, p) == True{} : Bool}; h))

def Rb.at(+st0: S.State, +k: U32, +r: PH.Rw, +wo: Rb.Ok(st0, k, r), +key: U32, +p: S.Phase, +x: Bool, +ex: {U32.is_eq(key, k) == x : Bool}, +h: {PL.Lv.ob(st0, key, p) == True{} : Bool}) -> {Bool.or(Bool.not(x), PH.Hs.holds(r, p)) == True{} : Bool}:
  match x:
    case True{}:
      Rb.under(st0, k, r, wo, key, p, P.U32.eq_of_is_eq(key, k, ex), h)
    case False{}:
      {==}

def Rb.inv(+k: U32, +r: PH.Rw, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session)) -> Bool:
  PH.Hs.rows(k, r, ues)

def Rb.tx_put(+k: U32, +r: PH.Rw, +st0: S.State, +wo: Rb.Ok(st0, k, r), +key: U32, +ue: S.Ue, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Rb.inv(k, r, ues, ss) == True{} : Bool}, +h: {PL.Lv.homedw(st0, S.Put{key, ue}, ues) == True{} : Bool}) -> {Rb.inv(k, r, S.Ues.put(key, ue, ues), S.Sessions.sift(S.SOwned{S.Ues.put(key, ue, ues)}, ss)) == True{} : Bool}:
  +hs = P.Bool.and_true_l(PL.Lv.singlex(st0, key, ue), PL.Lv.home(st0, ue), P.Bool.and_true_r(S.Phase.guarded(S.Ue.phase(ue)), Bool.and(PL.Lv.singlex(st0, key, ue), PL.Lv.home(st0, ue)), P.Bool.and_true_r(PL.Lv.keyed(st0, key), Bool.and(S.Phase.guarded(S.Ue.phase(ue)), Bool.and(PL.Lv.singlex(st0, key, ue), PL.Lv.home(st0, ue))), h)))
  +hob = P.Bool.and_true_r(S.Ue.single(ue), PL.Lv.ob(st0, key, S.Ue.phase(ue)), hs)
  P.Bool.and_intro(Bool.or(Bool.not(U32.is_eq(key, k)), PH.Hs.holds(r, S.Ue.phase(ue))), PH.Hs.rows(k, r, S.Ues.sift(S.Clear{key, ue}, ues)), Rb.at(st0, k, r, wo, key, S.Ue.phase(ue), U32.is_eq(key, k), {==}, hob), PH.Hs.sift(k, r, S.Clear{key, ue}, ues, e))

def Rb.rephase(+st0: S.State, +k: U32, +r: PH.Rw, +wo: Rb.Ok(st0, k, r), +key: U32, +p: S.Phase, +ues: Tb.Table(S.Ue), +x: Bool, +ex: {U32.is_eq(key, k) == x : Bool}, +h: {PL.Lv.ob(st0, key, p) == True{} : Bool}, +e: {PH.Hs.rows(k, r, ues) == True{} : Bool}) -> {PH.Hs.rows(k, r, S.Ues.rephase(key, p, ues)) == True{} : Bool}:
  match x:
    case True{}:
      PH.Hs.rephase_holds(k, r, key, p, ues, Rb.under(st0, k, r, wo, key, p, P.U32.eq_of_is_eq(key, k, ex), h), e)
    case False{}:
      PH.Hs.rephase_other(k, r, key, p, ues, ex, e)

def Rb.tx_rephase(+k: U32, +r: PH.Rw, +st0: S.State, +wo: Rb.Ok(st0, k, r), +key: U32, +p: S.Phase, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Rb.inv(k, r, ues, ss) == True{} : Bool}, +h: {PL.Lv.homedw(st0, S.Rephase{key, p}, ues) == True{} : Bool}) -> {Rb.inv(k, r, S.Ues.rephase(key, p, ues), ss) == True{} : Bool}:
  +hob = P.Bool.and_true_r(S.Ue.fits(p, Tb.Table.get(S.Ue, key, ues)), PL.Lv.ob(st0, key, p), P.Bool.and_true_r(S.Phase.guarded(p), PL.Lv.fitsx(st0, key, p, Tb.Table.get(S.Ue, key, ues)), h))
  Rb.rephase(st0, k, r, wo, key, p, ues, U32.is_eq(key, k), {==}, hob, e)

# The row under k, if any, holds r.
def Rb.Row(+r: PH.Rw, m: Maybe<&2, S.Ue>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{u}:
      PH.Hs.holds(r, S.Ue.phase(u))

def Rb.base_row(+k: U32, +r: PH.Rw, +k0: U32, +u0: S.Ue, +more: Tb.Table(S.Ue), +b: Bool, +eb: {U32.is_eq(k0, k) == b : Bool}, +ep: {Rb.Row(r, Tb.Table.hit(S.Ue, u0, Tb.Table.get(S.Ue, k, more), b)) == True{} : Bool}, +hc: {S.Ues.clear(k0, u0, more) == True{} : Bool}, ih: {Rb.Row(r, Tb.Table.get(S.Ue, k, more)) == True{} : Bool} -> {PH.Hs.rows(k, r, more) == True{} : Bool}) -> {PH.Hs.rows(k, r, (k0, u0) <> more) == True{} : Bool}:
  match b:
    case True{}:
      +p = S.Ue.phase(u0)
      P.Bool.and_intro(Bool.or(Bool.not(U32.is_eq(k0, k)), PH.Hs.holds(r, p)), PH.Hs.rows(k, r, more), P.Bool.or_r(Bool.not(U32.is_eq(k0, k)), PH.Hs.holds(r, p), ep), PH.Nc.vacant(k, k0, u0, r, more, hc, P.U32.eq_of_is_eq(k0, k, eb)))
    case False{}:
      PH.Hs.other(k, r, k0, u0, more, eb, ih(ep))

def Rb.base(+k: U32, +r: PH.Rw, t: Tb.Table(S.Ue), +eu: {S.Ues.unique(t) == True{} : Bool}, +ep: {Rb.Row(r, Tb.Table.get(S.Ue, k, t)) == True{} : Bool}) -> {PH.Hs.rows(k, r, t) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k0, +u0) <> +more:
      Rb.base_row(k, r, k0, u0, more, U32.is_eq(k0, k), {==}, ep, P.Bool.and_true_l(S.Ues.clear(k0, u0, more), S.Ues.unique(more), eu), e => Rb.base(k, r, more, P.Bool.and_true_r(S.Ues.clear(k0, u0, more), S.Ues.unique(more), eu), e))

def Rb.read_row(+r: PH.Rw, +u0: S.Ue, +m: Maybe<&2, S.Ue>, +b: Bool, +e: {Bool.or(Bool.not(b), PH.Hs.holds(r, S.Ue.phase(u0))) == True{} : Bool}, +ih: {Rb.Row(r, m) == True{} : Bool}) -> {Rb.Row(r, Tb.Table.hit(S.Ue, u0, m, b)) == True{} : Bool}:
  match b:
    case True{}:
      e
    case False{}:
      ih

def Rb.read(+k: U32, +r: PH.Rw, t: Tb.Table(S.Ue), +e: {PH.Hs.rows(k, r, t) == True{} : Bool}) -> {Rb.Row(r, Tb.Table.get(S.Ue, k, t)) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k0, +u0) <> +more:
      +x = Bool.or(Bool.not(U32.is_eq(k0, k)), PH.Hs.holds(r, S.Ue.phase(u0)))
      Rb.read_row(r, u0, Tb.Table.get(S.Ue, k, more), U32.is_eq(k0, k), P.Bool.and_true_l(x, PH.Hs.rows(k, r, more), e), Rb.read(k, r, more, P.Bool.and_true_r(x, PH.Hs.rows(k, r, more), e)))

# The transactions of a step, one by one.
def Rb.tx(+k: U32, +r: PH.Rw, +st0: S.State, +wo: Rb.Ok(st0, k, r), +tx: S.Tx, +st: S.State, +e: {Rb.inv(k, r, S.State.ues(st), S.State.sessions(st)) == True{} : Bool}, +h: {PL.Lv.homedw(st0, tx, S.State.ues(st)) == True{} : Bool}) -> {Rb.inv(k, r, S.State.ues(S.Tx.apply(tx, st)), S.State.sessions(S.Tx.apply(tx, st))) == True{} : Bool}:
  match tx:
    case S.Put{+key, +ue}:
      match st:
        case S.State{config, subs, assocs, +ues, +sessions, pfcp_seq, next_ue, n4}:
          Rb.tx_put(k, r, st0, wo, key, ue, ues, sessions, e, h)
    case S.Rephase{+key, +phase}:
      match st:
        case S.State{config, subs, assocs, +ues, +sessions, pfcp_seq, next_ue, n4}:
          Rb.tx_rephase(k, r, st0, wo, key, phase, ues, sessions, e, h)
    case S.Owe{+key, +q}:
      match st:
        case S.State{config, subs, assocs, +ues, +sessions, pfcp_seq, next_ue, n4}:
          PH.Hs.owe(k, r, key, q, ues, e)
    case S.Del{+key}:
      match st:
        case S.State{config, subs, assocs, +ues, +sessions, pfcp_seq, next_ue, n4}:
          PH.Hs.sift(k, r, S.Except{key}, ues, e)
    case S.PutSession{key, s}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          e
    case S.Revar{key, v}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          e
    case S.DelSession{key}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          e
    case S.Both{+a, +b}:
      Rb.tx(k, r, st0, wo, b, S.Tx.apply(a, st), Rb.tx(k, r, st0, wo, a, st, e, P.Bool.and_true_l(PL.Lv.homedw(st0, a, S.State.ues(st)), PL.Lv.homedw(st0, b, PT.Tk.ues(a, S.State.ues(st))), h)), PL.Inv.second(st0, a, b, st, h))
    case S.Keep{}:
      e
    case S.Subs{new}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          e
    case S.SetLink{link}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          e
    case S.BumpUe{bk}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          e
    case S.BumpSeq{n}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          e

def Rb.at_st(+k: U32, +r: PH.Rw, +st: S.State, +wo: Rb.Ok(st, k, r)) -> PL.Inv.Tx(ues => ss => Rb.inv(k, r, ues, ss), st):
  tx => st2 => e2 => h => Rb.tx(k, r, st, wo, tx, st2, e2, h)

def Rb.down(+k: U32, +r: PH.Rw, +st: S.State) -> @a:U32 -> @s:S.State -> {Rb.inv(k, r, S.State.ues(s), S.State.sessions(s)) == True{} : Bool} -> PW.Walk.Tables(ues => ss => Rb.inv(k, r, ues, ss), R.Route.drop(s, a)):
  a => s => e1 => PH.Hs.drop_rows(s, a, k, r, e1)

def Rb.walk(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +k: U32, +r: PH.Rw, +wo: Rb.Ok(st, k, r), +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +ep: {Rb.Row(r, Tb.Table.get(S.Ue, k, S.State.ues(st))) == True{} : Bool}) -> {Rb.Row(r, Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))))) == True{} : Bool}:
  +e = Rb.base(k, r, S.State.ues(st), eu, ep)
  Rb.read(k, r, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))), PL.Lv.walk(o => PW.Walk.Tables(ues => ss => Rb.inv(k, r, ues, ss), o), st, ev, entropy, acts => h => cx => nr => e, +a => ns => +id => +ok => +acts => h => cx => er => PW.Walk.assocs(ues => ss => Rb.inv(k, r, ues, ss), K.Kernel.state(R.Route.reset(st, a)), S.Assocs.set(a, id, S.State.assocs(K.Kernel.state(R.Route.reset(st, a))), ok), List.append(&2, N.Act, K.Kernel.actions(R.Route.reset(st, a)), acts), PL.Inv.reset(ues => ss => Rb.inv(k, r, ues, ss), st, e, Rb.at_st(k, r, st, wo), Rb.down(k, r, st), a)), +tlvs => PW.Walk.config(ues => ss => Rb.inv(k, r, ues, ss), S.Cfg.complete(tlvs), st, tlvs, entropy, e), +a => PL.Inv.reset(ues => ss => Rb.inv(k, r, ues, ss), st, e, Rb.at_st(k, r, st, wo), Rb.down(k, r, st), a), +o => h => PL.Inv.out(ues => ss => Rb.inv(k, r, ues, ss), st, o, e, Rb.at_st(k, r, st, wo), h)))

def Rb.owes_row(m: Maybe<&2, S.Ue>, +psi: U32, +e: {S.Ue.owes(m, psi) == True{} : Bool}) -> {Rb.Row(PH.Owes{psi}, m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      P.Bool.or_l(S.Phase.owes(S.Ue.phase(u), psi), S.Phase.idle(S.Ue.phase(u)), e)

def Rb.owes_read(m: Maybe<&2, S.Ue>, +psi: U32, +e: {Rb.Row(PH.Owes{psi}, m) == True{} : Bool}) -> {Bool.or(S.Ue.owes(m, psi), Bool.not(Tb.Table.present(U32, S.Ue.pending(m)))) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{u}:
      e

# The row under k owes, before the step, each release its phase owes.
def Rb.owes_at(+st: S.State, +k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +source: U32, +leg: S.Leg, +owed: List<&2, U32>, +psi: U32, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, +eph: {S.Ue.phase(u) == S.Handover{ctx, nh, source, leg, owed} : S.Phase}, +hh: {S.Owed.has(psi, owed) == True{} : Bool}) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(st)), psi) == True{} : Bool}:
  %Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.State.ues(st)), Some{u}, eg) : {S.Ue.owes(_, psi) == True{} : Bool}
  %Equal.sym(S.Phase, S.Ue.phase(u), S.Handover{ctx, nh, source, leg, owed}, eph) : {S.Phase.owes(_, psi) == True{} : Bool}
  hh

def Rb.persists(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +k: U32, +psi: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +ep: {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(st)), psi) == True{} : Bool}) -> {Bool.or(S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))), psi), Bool.not(Tb.Table.present(U32, S.Ue.pending(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))))))) == True{} : Bool}:
  Rb.owes_read(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))), psi, Rb.walk(st, ev, entropy, k, PH.Owes{psi}, ep, eu, Rb.owes_row(Tb.Table.get(S.Ue, k, S.State.ues(st)), psi, ep)))

def L.smf.handover.release_obligation(st, ev, entropy, k, u, ctx, nh, source, leg, owed, psi, q, assoc, stream, len, bytes, crit, value, ies, c, amf, ran, cause, diag, sp, v, rkey, rassoc, rstream, rran, held, more, keys, dl, ul, side, before, after, xs, ts, eu, eg, eph):
  +tc = N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, Some{S.Leg.side(leg)}, [N.UeSend{S.Ue.assoc(u), S.Ue.stream(u), k, Ho.Ho.cancel_ack(k, S.Ue.ran_id(u))}], List.append(&2, N.Act, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.handover_cancelled())), [N.TimerCancel{k}, N.Note{F.Info{}, "NGAP: Handover Cancel; the target released"}])))
  +tf = N.Step.of(st, Ho.Ho.back(k, u, ctx, nh, owed, None{}, [Ho.Ho.preparation_failure(k, u, cause)], [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: Handover Failure; Handover Preparation Failure sent to the source"}]))
  +w = S.Ue.with_phase(u, S.Registered{Gsm.Gsm.Told.ctx(Ho.Ho.paid(k, u, owed, ctx)), nh, None{}})
  +x = N.Out.acts(Ho.Ho.back(k, u, ctx, nh, owed, None{}, Ho.Ho.lost(k, u, leg), [N.TimerCancel{k}, N.Note{F.Warn{}, "NGAP: the target's UE contexts were re-initialised; N2 handover ended"}]))
  +rest = Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, Sec.Ctx{keys, Sec.Nas.Count.next(dl), ul})
  +sealed = Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(q, Gsm.Gsm.release_command(q)))
  (hh => Rb.persists(st, ev, entropy, k, psi, eu, Rb.owes_at(st, k, u, ctx, nh, source, leg, owed, psi, eg, eph, hh)),
   ea => ep => ei => ew => eid => eo => PW.Rt.view(V.HandoverCancel.View, x => {x == tc : N.Step()}, st, entropy, assoc, stream, len, bytes, 0, 10, crit, value, ies, c, i => V.HandoverCancel.view(i), r => Ho.Ho.cancel_of_view(st, assoc, r), Done{V.HandoverCancel.View{amf, ran, cause}}, ep, ei, {==}, ea, {==}, ew, Rb.cancel_found(st, assoc, amf, ran, cause, k, u, ctx, nh, source, leg, owed, eid, eo, eph)),
   el => es => eo => ea => ep => ei => ew => eid => PW.Rt.view(V.HandoverFailure.View, x => {x == tf : N.Step()}, st, entropy, assoc, stream, len, bytes, 2, 13, crit, value, ies, c, i => V.HandoverFailure.view(i), r => Ho.Ho.failure_of_view(st, assoc, r), Done{V.HandoverFailure.View{amf, cause, diag}}, ep, ei, {==}, ea, {==}, ew, Rb.failure_found(st, assoc, amf, cause, diag, k, u, ctx, nh, source, owed, sp, eid, eg, (%el : {S.Ue.phase(u) == S.Handover{ctx, nh, source, _, owed} : S.Phase}; eph), es, eo)),
   Rb.expired(st, entropy, k, u, ctx, nh, source, leg, owed, eg, eph),
   +et => +es => +eo => (Rb.row(st, assoc, k, u, ctx, nh, source, leg, owed, sp, eu, eg, eph, et, es, eo), Rb.block_l(k, [N.Note{F.Info{}, "NGAP: association down; its UE contexts and sessions released"}], {==}, N.Step.acts(R.Route.reset(st, assoc)), x, Rb.reset_block(st, assoc, k, u, ctx, nh, source, leg, owed, sp, eu, eg, eph, et, es, eo)), +ep => +ei => +ew => (PH.Rs.at_setup(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, v, k, w, Rb.row(st, assoc, k, u, ctx, nh, source, leg, owed, sp, eu, eg, eph, et, es, eo), ep, ei, ew), (%Equal.sym(N.Step(), K.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), R.Route.setup(st, assoc, Done{v}), PH.Rs.setup_step(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, v, ep, ei, ew)) : Rb.Block(k, K.Kernel.actions(_), x); Rb.block_r(k, N.Step.acts(R.Route.reset(st, assoc)), x, Rb.reset_block(st, assoc, k, u, ctx, nh, source, leg, owed, sp, eu, eg, eph, et, es, eo), [N.Setup{assoc, N.NgSetup.reply(S.State.config(st), v)}], {==})))),
   {==},
   hr => (%Equal.sym(Bool, Sec.Nas.Count.room(dl), True{}, hr) : {N.Out.then(N.Out.seal_if(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.release_plain(q), m => Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), m), _), c => Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, c)) == (Gsm.Gsm.Told.ctx(rest), Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), sealed) <> Gsm.Gsm.Told.acts(rest)) : Sigma<&2, &2, Sec.Nas.Ctx, _ => List<&2, N.Act>>}; PSm.Rl.then(Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), sealed), rest)),
   hr => (%Equal.sym(Bool, Sec.Nas.Count.room(dl), False{}, hr) : {N.Out.then(N.Out.seal_if(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.release_plain(q), m => Gsm.Gsm.release_in(rassoc, rstream, rkey, rran, q, Gsm.Gsm.holds(q, held), m), _), c => Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, c)) == Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, Sec.Ctx{keys, dl, ul}) : Sigma<&2, &2, Sec.Nas.Ctx, _ => List<&2, N.Act>>}; PSm.Rl.skip(Gsm.Gsm.releases_held(rkey, rassoc, rstream, rran, held, more, Sec.Ctx{keys, dl, ul}))),
   {==},
   {==},
   POw.Ow.add_self(q, more),
   e => POw.Ow.add_keep(psi, q, more, e),
   e => POw.Ow.add_held(q, more, e),
   e => POw.Ow.add_fresh(q, more, e),
   {==}, {==}, {==}, {==},
   e => POw.Ow.distinct_add_all(xs, more, e),
   {==}, {==}, {==}, {==}, {==}, {==}, {==}, {==})

# amf.handover.quiet
# ------------------
# Every phase in N2 handover is written with the NAS context its key held
# before the step (PH.Holds), and what the step sends the key is sealed in
# turn from that context's downlink COUNT (nas_sec.downlink_fresh): a
# message would have moved the COUNT on, so none is sent.

# Downlink COUNTs in order: a before c.
def Rb.below(a: Sec.Nas.Count, c: Sec.Nas.Count) -> Bool:
  match a c:
    case Sec.Count{+oa, sa} Sec.Count{+oc, sc}:
      Bool.or(U32.is_lt(oa, oc), Bool.and(U32.is_eq(oa, oc), U32.is_lt(sa, sc)))

def Rb.below_step(+o: U32, +s: U32, +b: Bool, +eb: {U32.is_eq(s, 255) == b : Bool}, +hr: {Sec.Nas.Count.room(Sec.Count{o, s}) == True{} : Bool}) -> {Rb.below(Sec.Count{o, s}, Sec.Nas.Count.step(o, s, b)) == True{} : Bool}:
  match b:
    case True{}:
      +es = P.U32.eq_of_is_eq(s, 255, eb)
      +h255 : {Sec.Nas.Count.room(Sec.Count{o, 255}) == True{} : Bool} = (%es : {Sec.Nas.Count.room(Sec.Count{o, _}) == True{} : Bool}; hr)
      +ho = P.Bool.or_true_l(U32.is_lt(o, 65535), Bool.and(U32.is_eq(o, 65535), False{}), PN.Nas.and_false(U32.is_eq(o, 65535)), h255)
      P.Bool.or_l(U32.is_lt(o, U32.inc(o)), Bool.and(U32.is_eq(o, U32.inc(o)), U32.is_lt(s, 0)), PN.Nas.lt_inc(o, 65535, ho))
    case False{}:
      +hs = P.Bool.and_true_l(U32.is_lt(s, 256), Bool.or(U32.is_lt(o, 65535), Bool.and(U32.is_eq(o, 65535), U32.is_lt(s, 255))), hr)
      P.Bool.or_r(U32.is_lt(o, o), Bool.and(U32.is_eq(o, o), U32.is_lt(s, U32.inc(s))), P.Bool.and_intro(U32.is_eq(o, o), U32.is_lt(s, U32.inc(s)), P.U32.is_eq_refl(o), PN.Nas.lt_inc(s, 256, hs)))

def Rb.below_next(+c: Sec.Nas.Count, +hr: {Sec.Nas.Count.room(c) == True{} : Bool}) -> {Rb.below(c, Sec.Nas.Count.next(c)) == True{} : Bool}:
  match c:
    case Sec.Count{+o, +s}:
      Rb.below_step(o, s, U32.is_eq(s, 255), {==}, hr)

def Rb.below_or(+oa: U32, +sa: U32, +ob: U32, +sb: U32, +oc: U32, +sc: U32, +l1: Bool, +el1: {U32.is_lt(oa, ob) == l1 : Bool}, +l2: Bool, +el2: {U32.is_lt(ob, oc) == l2 : Bool}, +h1: {Bool.or(l1, Bool.and(U32.is_eq(oa, ob), U32.is_lt(sa, sb))) == True{} : Bool}, +h2: {Bool.or(l2, Bool.and(U32.is_eq(ob, oc), U32.is_lt(sb, sc))) == True{} : Bool}) -> {Rb.below(Sec.Count{oa, sa}, Sec.Count{oc, sc}) == True{} : Bool}:
  match l1:
    case True{}:
      match l2:
        case True{}:
          P.Bool.or_l(U32.is_lt(oa, oc), Bool.and(U32.is_eq(oa, oc), U32.is_lt(sa, sc)), P.U32.lt_trans(oa, ob, oc, el1, el2))
        case False{}:
          +ebc = P.U32.eq_of_is_eq(ob, oc, P.Bool.and_true_l(U32.is_eq(ob, oc), U32.is_lt(sb, sc), h2))
          P.Bool.or_l(U32.is_lt(oa, oc), Bool.and(U32.is_eq(oa, oc), U32.is_lt(sa, sc)), (%ebc : {U32.is_lt(oa, _) == True{} : Bool}; el1))
    case False{}:
      match l2:
        case True{}:
          +eab = P.U32.eq_of_is_eq(oa, ob, P.Bool.and_true_l(U32.is_eq(oa, ob), U32.is_lt(sa, sb), h1))
          P.Bool.or_l(U32.is_lt(oa, oc), Bool.and(U32.is_eq(oa, oc), U32.is_lt(sa, sc)), (%Equal.sym(U32, oa, ob, eab) : {U32.is_lt(_, oc) == True{} : Bool}; el2))
        case False{}:
          +eab = P.U32.eq_of_is_eq(oa, ob, P.Bool.and_true_l(U32.is_eq(oa, ob), U32.is_lt(sa, sb), h1))
          +ebc = P.U32.eq_of_is_eq(ob, oc, P.Bool.and_true_l(U32.is_eq(ob, oc), U32.is_lt(sb, sc), h2))
          +ls = P.U32.lt_trans(sa, sb, sc, P.Bool.and_true_r(U32.is_eq(oa, ob), U32.is_lt(sa, sb), h1), P.Bool.and_true_r(U32.is_eq(ob, oc), U32.is_lt(sb, sc), h2))
          P.Bool.or_r(U32.is_lt(oa, oc), Bool.and(U32.is_eq(oa, oc), U32.is_lt(sa, sc)), P.Bool.and_intro(U32.is_eq(oa, oc), U32.is_lt(sa, sc), P.U32.eq_true(oa, oc, Equal.trans(U32, oa, ob, oc, eab, ebc)), ls))

def Rb.below_trans(+a: Sec.Nas.Count, +b: Sec.Nas.Count, +c: Sec.Nas.Count, +h1: {Rb.below(a, b) == True{} : Bool}, +h2: {Rb.below(b, c) == True{} : Bool}) -> {Rb.below(a, c) == True{} : Bool}:
  match a b c:
    case Sec.Count{+oa, +sa} Sec.Count{+ob, +sb} Sec.Count{+oc, +sc}:
      Rb.below_or(oa, sa, ob, sb, oc, sc, U32.is_lt(oa, ob), {==}, U32.is_lt(ob, oc), {==}, h1, h2)

def Rb.same_eq(+a: Sec.Nas.Count, +c: Sec.Nas.Count, +e: {Sec.Nas.Count.same(a, c) == True{} : Bool}) -> {a == c : Sec.Nas.Count}:
  match a c:
    case Sec.Count{+oa, +sa} Sec.Count{+oc, +sc}:
      +eo = P.U32.eq_of_is_eq(oa, oc, P.Bool.and_true_l(U32.is_eq(oa, oc), U32.is_eq(sa, sc), e))
      +es = P.U32.eq_of_is_eq(sa, sc, P.Bool.and_true_r(U32.is_eq(oa, oc), U32.is_eq(sa, sc), e))
      (%eo : {Sec.Count{oa, sa} == Sec.Count{_, sc} : Sec.Nas.Count}; (%es : {Sec.Count{oa, sa} == Sec.Count{oa, _} : Sec.Nas.Count}; {==}))

def Rb.below_same(+a: Sec.Nas.Count, +c: Sec.Nas.Count, +h: {Rb.below(a, c) == True{} : Bool}, +e: {Sec.Nas.Count.same(a, c) == True{} : Bool}) -> Empty:
  match a c:
    case Sec.Count{+oa, +sa} Sec.Count{+oc, +sc}:
      +eo = P.U32.eq_of_is_eq(oa, oc, P.Bool.and_true_l(U32.is_eq(oa, oc), U32.is_eq(sa, sc), e))
      +es = P.U32.eq_of_is_eq(sa, sc, P.Bool.and_true_r(U32.is_eq(oa, oc), U32.is_eq(sa, sc), e))
      +h1 : {Bool.or(U32.is_lt(oa, oa), Bool.and(U32.is_eq(oa, oa), U32.is_lt(sa, sa))) == True{} : Bool} = (%Equal.sym(U32, oa, oc, eo) : {Bool.or(U32.is_lt(oa, _), Bool.and(U32.is_eq(oa, _), U32.is_lt(sa, sa))) == True{} : Bool}; (%Equal.sym(U32, sa, sc, es) : {Bool.or(U32.is_lt(oa, oc), Bool.and(U32.is_eq(oa, oc), U32.is_lt(sa, _))) == True{} : Bool}; h))
      +h2 : {Bool.or(False{}, Bool.and(U32.is_eq(oa, oa), False{})) == True{} : Bool} = (%P.U32.lt_self(oa) : {Bool.or(_, Bool.and(U32.is_eq(oa, oa), False{})) == True{} : Bool}; (%P.U32.lt_self(sa) : {Bool.or(U32.is_lt(oa, oa), Bool.and(U32.is_eq(oa, oa), _)) == True{} : Bool}; h1))
      P.Refute.bool(P.Bool.and_true_r(U32.is_eq(oa, oa), False{}, h2))

def Rb.run_then(-G: Type, +m: B.Bytes(), +more: List<&2, B.Bytes()>, +kb: Sec.Nas.Keys, +c: Sec.Nas.Count, +da: Sec.Nas.Count, +b: Bool, +eb: {Bool.and(Sec.Nas.Count.room(c), Sec.Nas.sealed(kb, c, m)) == b : Bool}, +ea: {N.Fresh.at(N.Fresh.then(b, u => N.Fresh.run(more, kb, Sec.Nas.Count.next(c))), da) == True{} : Bool}, f: {Sec.Nas.Count.room(c) == True{} : Bool} -> {N.Fresh.at(N.Fresh.run(more, kb, Sec.Nas.Count.next(c)), da) == True{} : Bool} -> G) -> G:
  match b:
    case True{}:
      f(P.Bool.and_true_l(Sec.Nas.Count.room(c), Sec.Nas.sealed(kb, c, m), eb), ea)
    case False{}:
      Empty.absurd(G, P.Refute.bool(ea))

# Messages sealed in turn from a COUNT after d0 end after d0.
def Rb.run_below(ms: List<&2, B.Bytes()>, +kb: Sec.Nas.Keys, +d0: Sec.Nas.Count, +c: Sec.Nas.Count, +da: Sec.Nas.Count, +h: {Rb.below(d0, c) == True{} : Bool}, +ea: {N.Fresh.at(N.Fresh.run(ms, kb, c), da) == True{} : Bool}) -> {Rb.below(d0, da) == True{} : Bool}:
  match ms:
    case Nil{}:
      (%Rb.same_eq(c, da, ea) : {Rb.below(d0, _) == True{} : Bool}; h)
    case +m <> +more:
      Rb.run_then({Rb.below(d0, da) == True{} : Bool}, m, more, kb, c, da, Bool.and(Sec.Nas.Count.room(c), Sec.Nas.sealed(kb, c, m)), {==}, ea, hr => ea2 => Rb.run_below(more, kb, d0, Sec.Nas.Count.next(c), da, Rb.below_trans(d0, c, Sec.Nas.Count.next(c), h, Rb.below_next(c, hr)), ea2))

# Messages sealed in turn from db that end at a COUNT the same as db: none.
def Rb.none_sealed(ms: List<&2, B.Bytes()>, +kb: Sec.Nas.Keys, +db: Sec.Nas.Count, +da: Sec.Nas.Count, +es: {Sec.Nas.Count.same(db, da) == True{} : Bool}, +ea: {N.Fresh.at(N.Fresh.run(ms, kb, db), da) == True{} : Bool}) -> {ms == [] : List<&2, B.Bytes()>}:
  match ms:
    case Nil{}:
      {==}
    case +m <> +more:
      Empty.absurd({m <> more == [] : List<&2, B.Bytes()>}, Rb.run_then(Empty, m, more, kb, db, da, Bool.and(Sec.Nas.Count.room(db), Sec.Nas.sealed(kb, db, m)), {==}, ea, hr => ea2 => Rb.below_same(db, da, Rb.run_below(more, kb, db, Sec.Nas.Count.next(db), da, Rb.below_next(db, hr), ea2), es)))

# A context c holding b's keys and downlink COUNT, and what nas_sec.downlink_fresh
# asks of the messages ms against it: none.
# With none retired after, a context written holds Ng.Fresh.holds.
def Rb.held(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +c: Sec.Nas.Ctx, +ms: List<&2, B.Bytes()>, +hf: {N.Fresh.okay(b, rb, Some{c}, None{}, ms) == True{} : Bool}) -> {N.Fresh.holds(b, Some{c}, ms) == True{} : Bool}:
  match b rb c:
    case Some{Sec.Ctx{+kb, +db, +ub}} None{} Sec.Ctx{+ka, +da, +ua}:
      PF.Fs.or_got(N.Fresh.holds(Some{Sec.Ctx{kb, db, ub}}, Some{Sec.Ctx{ka, da, ua}}, ms), hf)
    case Some{Sec.Ctx{+kb, +db, +ub}} Some{+x} Sec.Ctx{+ka, +da, +ua}:
      PF.Fs.or_got(N.Fresh.holds(Some{Sec.Ctx{kb, db, ub}}, Some{Sec.Ctx{ka, da, ua}}, ms), hf)
    case None{} +y Sec.Ctx{+ka, +da, +ua}:
      PF.Fs.or_got(N.Fresh.holds(None{}, Some{Sec.Ctx{ka, da, ua}}, ms), hf)

def Rb.quiet_ctx(+b: Maybe<&2, Sec.Nas.Ctx>, +c: Sec.Nas.Ctx, +ms: List<&2, B.Bytes()>, +hk: {N.Fresh.holds(b, Some{c}, []) == True{} : Bool}, +hf: {N.Fresh.holds(b, Some{c}, ms) == True{} : Bool}) -> {ms == [] : List<&2, B.Bytes()>}:
  match b:
    case None{}:
      match c:
        case Sec.Ctx{+ka, +da, ua}:
          Rb.none_sealed(ms, ka, Sec.Nas.Count.zero(), da, hk, hf)
    case Some{Sec.Ctx{+kb, +db, ub}}:
      match c:
        case Sec.Ctx{+ka, +da, ua}:
          Rb.none_sealed(ms, kb, db, da, P.Bool.and_true_r(Sec.Nas.Keys.same(kb, ka), Sec.Nas.Count.same(db, da), hk), P.Bool.and_true_r(Sec.Nas.Keys.same(kb, ka), N.Fresh.at(N.Fresh.run(ms, kb, db), da), hf))

def Rb.quiet_phase(p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +ms: List<&2, B.Bytes()>, +hp: {Tb.Table.present(U32, S.Phase.pending(p)) == True{} : Bool}, +hk: {PH.Hs.holds(PH.Holds{b}, p) == True{} : Bool}, hf: N.Fresh.Law(b, rb, S.Phase.nas(p), S.Phase.retired(p), ms)) -> {ms == [] : List<&2, B.Bytes()>}:
  match p:
    case S.Handover{+c, nh, source, leg, owed}:
      Rb.quiet_ctx(b, c, ms, hk, Rb.held(b, rb, c, ms, hf))
    case S.Created{}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.Identifying{guard}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.Authenticating{guard, av, resynced, supi}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.SecurityMode{guard, ctx, k_amf}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.Registered{ctx, nh, released}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.Switching{guard, ctx, nh, released}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.Renewing{guard, ctx, nh, step}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case S.Releasing{guard}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))

def Rb.quiet_ue(m: Maybe<&2, S.Ue>, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +ms: List<&2, B.Bytes()>, +hp: {Tb.Table.present(U32, S.Ue.pending(m)) == True{} : Bool}, +hk: {Rb.Row(PH.Holds{b}, m) == True{} : Bool}, hf: N.Fresh.Law(b, rb, S.Ue.nas(m), S.Ue.retired(m), ms)) -> {ms == [] : List<&2, B.Bytes()>}:
  match m:
    case None{}:
      Empty.absurd({ms == [] : List<&2, B.Bytes()>}, P.Refute.bool(hp))
    case Some{+u}:
      Rb.quiet_phase(S.Ue.phase(u), b, rb, ms, hp, hk, hf)

# Under every key, a row holds the NAS context it holds.
def Rb.holds_self(m: Maybe<&2, S.Ue>) -> {Rb.Row(PH.Holds{S.Ue.nas(m)}, m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      P.Bool.or_r(S.Phase.idle(S.Ue.phase(u)), N.Fresh.holds(S.Phase.nas(S.Ue.phase(u)), S.Phase.nas(S.Ue.phase(u)), []), PF.Fs.holds_self(S.Phase.nas(S.Ue.phase(u))))

def L.amf.handover.quiet(st, ev, entropy, k, eu, ep):
  +o = K.Kernel.step(st, ev, entropy)
  +m = Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(o)))
  +b = PF.Fs.ctx(st, k)
  Rb.quiet_ue(m, b, PF.Fs.old(st, k), N.Acts.nas(k, K.Kernel.actions(o)), ep, Rb.walk(st, ev, entropy, k, PH.Holds{b}, {==}, eu, Rb.holds_self(Tb.Table.get(S.Ue, k, S.State.ues(st)))), PDl.Fq.step(st, ev, entropy, k, eu))

# amf.handover.owed_once
# ----------------------
# Every phase in N2 handover is written listing each release once where the
# row under k did before the step (PL.Lv.once), and a release owed adds none
# twice (POw.Ow.phase_once).

def Rb.once_row(m: Maybe<&2, S.Ue>, +e: {S.Ue.owed_once(m) == True{} : Bool}) -> {Rb.Row(PH.Once{}, m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{u}:
      e

def Rb.once_read(m: Maybe<&2, S.Ue>, +e: {Rb.Row(PH.Once{}, m) == True{} : Bool}) -> {S.Ue.owed_once(m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{u}:
      e

def L.amf.handover.owed_once(st, ev, entropy, k, eu, eo):
  Rb.once_read(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))), Rb.walk(st, ev, entropy, k, PH.Once{}, eo, eu, Rb.once_row(Tb.Table.get(S.Ue, k, S.State.ues(st)), eo)))
