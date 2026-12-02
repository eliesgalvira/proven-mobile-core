import Base
import ../bytes.bend as B
import ../aper.bend as Ap
import ../ngap/frame.bend as Fr
import ../ngap/gen/types.bend as G
import ../nas/security.bend as Sec
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ../smf/n4.bend as Up
import ../smf/gsm.bend as Gsm
import ./lib.bend as P
import ./walk.bend as PW
import ./takeover.bend as PT
import ./fresh.bend as PF

# The releases a UE is owed (smf.handover.release_obligation)
# ------------------------------------------------------------

# A phase holding a NAS context with none in force, in N2 handover or while a
# renewal's Security Mode is pending: a release given up then is owed.
def Ob.held(+p: S.Phase) -> Bool:
  Bool.and(Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.ctx(p))), Tb.Table.present(Sec.Nas.Ctx, S.Phase.nas(p)))

def Ob.due(m: Maybe<&2, S.Ue>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{+u}:
      Ob.held(S.Ue.phase(u))

# The list of identities owed: one added is held, one held stays held, and
# one held already is not added again.
def Ow.has_app(+q: U32, xs: List<&2, U32>, +ys: List<&2, U32>, +h: {S.Owed.has(q, xs) == True{} : Bool}) -> {S.Owed.has(q, List.append(&2, U32, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({S.Owed.has(q, ys) == True{} : Bool}, P.Refute.bool(h))
    case +x <> +more:
      P.Bool.or_mono(U32.is_eq(x, q), S.Owed.has(q, more), S.Owed.has(q, List.append(&2, U32, more, ys)), h, e => Ow.has_app(q, more, ys, e))

def Ow.has_end(+q: U32, xs: List<&2, U32>) -> {S.Owed.has(q, List.append(&2, U32, xs, [q])) == True{} : Bool}:
  match xs:
    case Nil{}:
      P.Bool.or_l(U32.is_eq(q, q), False{}, P.U32.is_eq_refl(q))
    case +x <> +more:
      P.Bool.or_r(U32.is_eq(x, q), S.Owed.has(q, List.append(&2, U32, more, [q])), Ow.has_end(q, more))

def Ow.add_if_self(+q: U32, +more: List<&2, U32>, +b: Bool, +eb: {S.Owed.has(q, more) == b : Bool}) -> {S.Owed.has(q, S.Owed.add_if(q, more, b)) == True{} : Bool}:
  match b:
    case True{}:
      eb
    case False{}:
      Ow.has_end(q, more)

def Ow.add_self(+q: U32, +more: List<&2, U32>) -> {S.Owed.has(q, S.Owed.add(q, more)) == True{} : Bool}:
  Ow.add_if_self(q, more, S.Owed.has(q, more), {==})

def Ow.add_if_keep(+psi: U32, +q: U32, +more: List<&2, U32>, +b: Bool, +h: {S.Owed.has(psi, more) == True{} : Bool}) -> {S.Owed.has(psi, S.Owed.add_if(q, more, b)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Ow.has_app(psi, more, [q], h)

def Ow.add_keep(+psi: U32, +q: U32, +more: List<&2, U32>, +h: {S.Owed.has(psi, more) == True{} : Bool}) -> {S.Owed.has(psi, S.Owed.add(q, more)) == True{} : Bool}:
  Ow.add_if_keep(psi, q, more, S.Owed.has(q, more), h)

def Ow.add_held(+q: U32, +more: List<&2, U32>, +h: {S.Owed.has(q, more) == True{} : Bool}) -> {S.Owed.add(q, more) == more : List<&2, U32>}:
  (%Equal.sym(Bool, S.Owed.has(q, more), True{}, h) : {S.Owed.add_if(q, more, _) == more : List<&2, U32>}; {==})

def Ow.add_fresh(+q: U32, +more: List<&2, U32>, +h: {S.Owed.has(q, more) == False{} : Bool}) -> {S.Owed.add(q, more) == List.append(&2, U32, more, [q]) : List<&2, U32>}:
  (%Equal.sym(Bool, S.Owed.has(q, more), False{}, h) : {S.Owed.add_if(q, more, _) == List.append(&2, U32, more, [q]) : List<&2, U32>}; {==})

# A list with no identity twice keeps none twice as identities are added.
def Ow.has_end_not(+x: U32, xs: List<&2, U32>, +q: U32, +h: {S.Owed.has(x, xs) == False{} : Bool}, +e: {U32.is_eq(q, x) == False{} : Bool}) -> {S.Owed.has(x, List.append(&2, U32, xs, [q])) == False{} : Bool}:
  match xs:
    case Nil{}:
      P.Bool.or_false(U32.is_eq(q, x), False{}, e, {==})
    case +y <> +more:
      P.Bool.or_false(U32.is_eq(y, x), S.Owed.has(x, List.append(&2, U32, more, [q])), P.Bool.or_false_l(U32.is_eq(y, x), S.Owed.has(x, more), h), Ow.has_end_not(x, more, q, P.Bool.or_false_r(U32.is_eq(y, x), S.Owed.has(x, more), h), e))

def Ow.distinct_end(xs: List<&2, U32>, +q: U32, +h: {S.Owed.distinct(xs) == True{} : Bool}, +hq: {S.Owed.has(q, xs) == False{} : Bool}) -> {S.Owed.distinct(List.append(&2, U32, xs, [q])) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +y <> +more:
      +ny = P.Bool.not_true(S.Owed.has(y, more), P.Bool.and_true_l(Bool.not(S.Owed.has(y, more)), S.Owed.distinct(more), h))
      +eq = Equal.trans(Bool, U32.is_eq(q, y), U32.is_eq(y, q), False{}, P.U32.sym(q, y), P.Bool.or_false_l(U32.is_eq(y, q), S.Owed.has(q, more), hq))
      P.Bool.and_intro(Bool.not(S.Owed.has(y, List.append(&2, U32, more, [q]))), S.Owed.distinct(List.append(&2, U32, more, [q])), P.Bool.not_false(S.Owed.has(y, List.append(&2, U32, more, [q])), Ow.has_end_not(y, more, q, ny, eq)), Ow.distinct_end(more, q, P.Bool.and_true_r(Bool.not(S.Owed.has(y, more)), S.Owed.distinct(more), h), P.Bool.or_false_r(U32.is_eq(y, q), S.Owed.has(q, more), hq)))

def Ow.distinct_add_if(+q: U32, +more: List<&2, U32>, +b: Bool, +eb: {S.Owed.has(q, more) == b : Bool}, +h: {S.Owed.distinct(more) == True{} : Bool}) -> {S.Owed.distinct(S.Owed.add_if(q, more, b)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      Ow.distinct_end(more, q, h, eb)

def Ow.distinct_add(+q: U32, +more: List<&2, U32>, +h: {S.Owed.distinct(more) == True{} : Bool}) -> {S.Owed.distinct(S.Owed.add(q, more)) == True{} : Bool}:
  Ow.distinct_add_if(q, more, S.Owed.has(q, more), {==}, h)

def Ow.distinct_add_all(xs: List<&2, U32>, +more: List<&2, U32>, +h: {S.Owed.distinct(more) == True{} : Bool}) -> {S.Owed.distinct(S.Owed.add_all(xs, more)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case +x <> +rest:
      Ow.distinct_add_all(rest, S.Owed.add(x, more), Ow.distinct_add(x, more, h))

def Ow.phase_once(+p: S.Phase, +q: U32, +h: {S.Phase.owed_once(p) == True{} : Bool}) -> {S.Phase.owed_once(S.Phase.owe(p, q)) == True{} : Bool}:
  match p:
    case S.Handover{ctx, nh, source, leg, +owed}:
      Ow.distinct_add(q, owed, h)
    case S.Created{}:
      h
    case S.Identifying{guard}:
      h
    case S.Authenticating{guard, av, resynced, supi}:
      h
    case S.SecurityMode{guard, ctx, k_amf}:
      h
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      h
    case S.Registered{ctx, nh, released}:
      h
    case S.Switching{guard, ctx, nh, released}:
      h
    case S.Renewing{guard, ctx, nh, S.Rekey{o, owed}}:
      {==}
    case S.Renewing{guard, ctx, nh, S.Challenge{av, rs}}:
      h
    case S.Releasing{guard}:
      h

# A phase owing q, or in N2 handover, after another release owed.
def Ow.phase_keep(+p: S.Phase, +psi: U32, +q: U32, +h: {S.Phase.owes(p, psi) == True{} : Bool}) -> {S.Phase.owes(S.Phase.owe(p, q), psi) == True{} : Bool}:
  match p:
    case S.Handover{ctx, nh, source, leg, +owed}:
      Ow.add_keep(psi, q, owed, h)
    case S.Created{}:
      h
    case S.Identifying{guard}:
      h
    case S.Authenticating{guard, av, resynced, supi}:
      h
    case S.SecurityMode{guard, ctx, k_amf}:
      h
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      h
    case S.Registered{ctx, nh, released}:
      h
    case S.Switching{guard, ctx, nh, released}:
      h
    case S.Renewing{guard, ctx, nh, S.Rekey{o, +owed}}:
      Ow.add_keep(psi, q, owed, h)
    case S.Renewing{guard, ctx, nh, S.Challenge{av, rs}}:
      h
    case S.Releasing{guard}:
      h

def Ow.phase_add(+p: S.Phase, +q: U32, +h: {Ob.held(p) == True{} : Bool}) -> {S.Phase.owes(S.Phase.owe(p, q), q) == True{} : Bool}:
  match p:
    case S.Handover{ctx, nh, source, leg, +owed}:
      Ow.add_self(q, owed)
    case S.Created{}:
      h
    case S.Identifying{guard}:
      h
    case S.Authenticating{guard, av, resynced, supi}:
      h
    case S.SecurityMode{guard, ctx, k_amf}:
      h
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      h
    case S.Registered{ctx, nh, released}:
      h
    case S.Switching{guard, ctx, nh, released}:
      h
    case S.Renewing{guard, ctx, nh, S.Rekey{o, +owed}}:
      Ow.add_self(q, owed)
    case S.Renewing{guard, ctx, nh, S.Challenge{av, rs}}:
      Empty.absurd({S.Phase.owes(S.Renewing{guard, ctx, nh, S.Challenge{av, rs}}, q) == True{} : Bool}, P.Refute.bool(h))
    case S.Releasing{guard}:
      h

def Ow.phase_pend(+p: S.Phase, +q: U32) -> {Tb.Table.present(U32, S.Phase.pending(S.Phase.owe(p, q))) == Tb.Table.present(U32, S.Phase.pending(p)) : Bool}:
  PT.Owe.blind(+x => Tb.Table.present(U32, S.Phase.pending(x)), q, c => n => so => l => o => {==}, g => c => n => r => o => {==}, p)

def Ow.phase_held(+p: S.Phase, +q: U32) -> {Ob.held(S.Phase.owe(p, q)) == Ob.held(p) : Bool}:
  PT.Owe.blind(+x => Ob.held(x), q, c => n => so => l => o => {==}, g => c => n => r => o => {==}, p)

# The row under k after a release owed under key: changed when key is k.
def Ow.at(m: Maybe<&2, S.Ue>, +q: U32, +b: Bool) -> Maybe<&2, S.Ue>:
  match m:
    case None{}:
      None{}
    case Some{+u}:
      Some{S.Ue.owe_if(u, q, b)}

def Ow.get_row(+k: U32, +key: U32, +q: U32, +k0: U32, +u0: S.Ue, +more: Tb.Table(S.Ue), +c: Bool, +ec: {U32.is_eq(k0, k) == c : Bool}, ih: {Tb.Table.get(S.Ue, k, S.Ues.owe(key, q, more)) == Ow.at(Tb.Table.get(S.Ue, k, more), q, U32.is_eq(k, key)) : Maybe<&2, S.Ue>}) -> {Tb.Table.hit(S.Ue, S.Ue.owe_if(u0, q, U32.is_eq(k0, key)), Tb.Table.get(S.Ue, k, S.Ues.owe(key, q, more)), c) == Ow.at(Tb.Table.hit(S.Ue, u0, Tb.Table.get(S.Ue, k, more), c), q, U32.is_eq(k, key)) : Maybe<&2, S.Ue>}:
  match c:
    case True{}:
      (%Equal.sym(U32, k0, k, P.U32.eq_of_is_eq(k0, k, ec)) : {Some{S.Ue.owe_if(u0, q, U32.is_eq(_, key))} == Some{S.Ue.owe_if(u0, q, U32.is_eq(k, key))} : Maybe<&2, S.Ue>}; {==})
    case False{}:
      ih

def Ow.get(+k: U32, +key: U32, +q: U32, ues: Tb.Table(S.Ue)) -> {Tb.Table.get(S.Ue, k, S.Ues.owe(key, q, ues)) == Ow.at(Tb.Table.get(S.Ue, k, ues), q, U32.is_eq(k, key)) : Maybe<&2, S.Ue>}:
  match ues:
    case Nil{}:
      {==}
    case (+k0, +u0) <> +more:
      Ow.get_row(k, key, q, k0, u0, more, U32.is_eq(k0, k), {==}, Ow.get(k, key, q, more))

def Ow.owes_with(+u: S.Ue, +p: S.Phase, +psi: U32) -> {S.Ue.owes(Some{S.Ue.with_phase(u, p)}, psi) == S.Phase.owes(p, psi) : Bool}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

def Ow.held_with(+u: S.Ue, +p: S.Phase) -> {Ob.due(Some{S.Ue.with_phase(u, p)}) == Ob.held(p) : Bool}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

def Ow.at_keep(m: Maybe<&2, S.Ue>, +psi: U32, +q: U32, +b: Bool, +h: {S.Ue.owes(m, psi) == True{} : Bool}) -> {S.Ue.owes(Ow.at(m, q, b), psi) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({S.Ue.owes(None{}, psi) == True{} : Bool}, P.Refute.bool(h))
    case Some{+u}:
      match b:
        case True{}:
          (%Equal.sym(Bool, S.Ue.owes(Some{S.Ue.with_phase(u, S.Phase.owe(S.Ue.phase(u), q))}, psi), S.Phase.owes(S.Phase.owe(S.Ue.phase(u), q), psi), Ow.owes_with(u, S.Phase.owe(S.Ue.phase(u), q), psi)) : {_ == True{} : Bool}; Ow.phase_keep(S.Ue.phase(u), psi, q, h))
        case False{}:
          h

def Ow.at_held(m: Maybe<&2, S.Ue>, +q: U32, +b: Bool, +h: {Ob.due(m) == True{} : Bool}) -> {Ob.due(Ow.at(m, q, b)) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({Ob.due(None{}) == True{} : Bool}, P.Refute.bool(h))
    case Some{+u}:
      match b:
        case True{}:
          +p = S.Phase.owe(S.Ue.phase(u), q)
          +e1 = Equal.trans(Bool, Ob.held(p), Ob.held(S.Ue.phase(u)), True{}, Ow.phase_held(S.Ue.phase(u), q), h)
          (%Equal.sym(Bool, Ob.due(Some{S.Ue.with_phase(u, p)}), Ob.held(p), Ow.held_with(u, p)) : {_ == True{} : Bool}; e1)
        case False{}:
          h

def Ow.at_add(m: Maybe<&2, S.Ue>, +q: U32, +h: {Ob.due(m) == True{} : Bool}) -> {S.Ue.owes(Ow.at(m, q, True{}), q) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({S.Ue.owes(None{}, q) == True{} : Bool}, P.Refute.bool(h))
    case Some{+u}:
      (%Equal.sym(Bool, S.Ue.owes(Some{S.Ue.with_phase(u, S.Phase.owe(S.Ue.phase(u), q))}, q), S.Phase.owes(S.Phase.owe(S.Ue.phase(u), q), q), Ow.owes_with(u, S.Phase.owe(S.Ue.phase(u), q), q)) : {_ == True{} : Bool}; Ow.phase_add(S.Ue.phase(u), q, h))

# Transactions that change the context table only by releases owed, and
# whether one of them is the release of psi owed under k.
def Ob.mono(tx: S.Tx) -> Bool:
  match tx:
    case S.Put{key, ue}:
      False{}
    case S.Rephase{key, p}:
      False{}
    case S.Del{key}:
      False{}
    case S.Both{a, b}:
      Bool.and(Ob.mono(a), Ob.mono(b))
    case _:
      True{}

def Ob.has(+k: U32, +psi: U32, tx: S.Tx) -> Bool:
  match tx:
    case S.Owe{key, q}:
      Bool.and(U32.is_eq(key, k), U32.is_eq(q, psi))
    case S.Both{a, b}:
      Bool.or(Ob.has(k, psi, a), Ob.has(k, psi, b))
    case _:
      False{}

# A setup response's lists
# ------------------------
# A session acts at its last naming (Gsm.Gsm.set_up_last): the failed list,
# where it names the session, holds a last naming of it.

def Fo.Split(+psi: U32, +fails: G.PDUSessionResourceFailedToSetupListSURes()) -> Data:
  Sigma<&2, &2, G.PDUSessionResourceFailedToSetupListSURes(), pre => Sigma<&2, &2, B.Bytes(), t => Sigma<&2, &2, Maybe<&2, List<&2, Fr.Ie>>, x => Sigma<&2, &2, G.PDUSessionResourceFailedToSetupListSURes(), post => Sigma<&2, &2, {fails == List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, pre, G.PDUSessionResourceFailedToSetupItemSURes{psi, t, x} <> post) : G.PDUSessionResourceFailedToSetupListSURes()}, _ => {Gsm.Gsm.named_failed(psi, post) == False{} : Bool}>>>>>

def Fo.split_cons(+psi: U32, +p: U32, +t: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +more: G.PDUSessionResourceFailedToSetupListSURes(), +r: Fo.Split(psi, more)) -> Fo.Split(psi, G.PDUSessionResourceFailedToSetupItemSURes{p, t, x} <> more):
  match r:
    case (+pre, (+t2, (+x2, (+post, (+e, +en))))):
      +it : G.PDUSessionResourceFailedToSetupItemSURes = G.PDUSessionResourceFailedToSetupItemSURes{p, t, x}
      (it <> pre, (t2, (x2, (post, ((%Equal.sym(G.PDUSessionResourceFailedToSetupListSURes(), more, List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, pre, G.PDUSessionResourceFailedToSetupItemSURes{psi, t2, x2} <> post), e) : {it <> _ == List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, it <> pre, G.PDUSessionResourceFailedToSetupItemSURes{psi, t2, x2} <> post) : G.PDUSessionResourceFailedToSetupListSURes()}; {==}), en)))))

def Fo.split_here(+psi: U32, +p: U32, +t: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +more: G.PDUSessionResourceFailedToSetupListSURes(), +ep: {U32.is_eq(p, psi) == True{} : Bool}, +en: {Gsm.Gsm.named_failed(psi, more) == False{} : Bool}) -> Fo.Split(psi, G.PDUSessionResourceFailedToSetupItemSURes{p, t, x} <> more):
  +e = P.U32.eq_of_is_eq(p, psi, ep)
  (%Equal.sym(U32, p, psi, e) : Fo.Split(psi, G.PDUSessionResourceFailedToSetupItemSURes{_, t, x} <> more); ([], (t, (x, (more, ({==}, en))))))

# The failed list's last naming of the session, or none.
def Fo.Found(+psi: U32, +fails: G.PDUSessionResourceFailedToSetupListSURes()) -> Data:
  Either<&2, &2, Fo.Split(psi, fails), {Gsm.Gsm.named_failed(psi, fails) == False{} : Bool}>

def Fo.found_here(+psi: U32, +p: U32, +t: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +more: G.PDUSessionResourceFailedToSetupListSURes(), +b: Bool, +eb: {U32.is_eq(p, psi) == b : Bool}, +en: {Gsm.Gsm.named_failed(psi, more) == False{} : Bool}) -> Fo.Found(psi, G.PDUSessionResourceFailedToSetupItemSURes{p, t, x} <> more):
  match b:
    case True{}:
      Inl{Fo.split_here(psi, p, t, x, more, eb, en)}
    case False{}:
      Inr{(%Equal.sym(Bool, U32.is_eq(p, psi), False{}, eb) : {Bool.or(_, Gsm.Gsm.named_failed(psi, more)) == False{} : Bool}; en)}

def Fo.find_cons(+psi: U32, +p: U32, +t: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +more: G.PDUSessionResourceFailedToSetupListSURes(), +r: Fo.Found(psi, more)) -> Fo.Found(psi, G.PDUSessionResourceFailedToSetupItemSURes{p, t, x} <> more):
  match r:
    case Inl{+sp}:
      Inl{Fo.split_cons(psi, p, t, x, more, sp)}
    case Inr{+en}:
      Fo.found_here(psi, p, t, x, more, U32.is_eq(p, psi), {==}, en)

def Fo.find(+psi: U32, +fails: G.PDUSessionResourceFailedToSetupListSURes()) -> Fo.Found(psi, fails):
  match fails:
    case Nil{}:
      Inr{{==}}
    case G.PDUSessionResourceFailedToSetupItemSURes{+p, +t, +x} <> +more:
      Fo.find_cons(psi, p, t, x, more, Fo.find(psi, more))

def Fo.last_of(+psi: U32, +fails: G.PDUSessionResourceFailedToSetupListSURes(), +e: {Gsm.Gsm.named_failed(psi, fails) == True{} : Bool}, +r: Fo.Found(psi, fails)) -> Fo.Split(psi, fails):
  match r:
    case Inl{+sp}:
      sp
    case Inr{+en}:
      P.Bool.contra(Fo.Split(psi, fails), Gsm.Gsm.named_failed(psi, fails), e, en)

# The last item of the failed list naming the session.
def Fo.last(+psi: U32, +fails: G.PDUSessionResourceFailedToSetupListSURes(), +e: {Gsm.Gsm.named_failed(psi, fails) == True{} : Bool}) -> Fo.Split(psi, fails):
  Fo.last_of(psi, fails, e, Fo.find(psi, fails))

def Fo.named_f_mid(+psi: U32, +pre: G.PDUSessionResourceFailedToSetupListSURes(), +t: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +post: G.PDUSessionResourceFailedToSetupListSURes()) -> {Gsm.Gsm.named_failed(psi, List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, pre, G.PDUSessionResourceFailedToSetupItemSURes{psi, t, x} <> post)) == True{} : Bool}:
  match pre:
    case Nil{}:
      +e = Equal.sym(Bool, U32.is_eq(psi, psi), True{}, P.U32.is_eq_refl(psi))
      (%e : {Bool.or(_, Gsm.Gsm.named_failed(psi, post)) == True{} : Bool}; {==})
    case G.PDUSessionResourceFailedToSetupItemSURes{+p, t2, x2} <> +more:
      P.Bool.or_r(U32.is_eq(p, psi), Gsm.Gsm.named_failed(psi, List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, more, G.PDUSessionResourceFailedToSetupItemSURes{psi, t, x} <> post)), Fo.named_f_mid(psi, more, t, x, post))

def Fo.ok_has(+psi: U32, +pre: G.PDUSessionResourceSetupListSURes(), +t: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +post: G.PDUSessionResourceSetupListSURes()) -> {S.Owed.has(psi, Gsm.Gsm.ok_psis(List.append(&2, G.PDUSessionResourceSetupItemSURes, pre, G.PDUSessionResourceSetupItemSURes{psi, t, x} <> post))) == True{} : Bool}:
  match pre:
    case Nil{}:
      +e = Equal.sym(Bool, U32.is_eq(psi, psi), True{}, P.U32.is_eq_refl(psi))
      (%e : {Bool.or(_, S.Owed.has(psi, Gsm.Gsm.ok_psis(post))) == True{} : Bool}; {==})
    case G.PDUSessionResourceSetupItemSURes{+p, t2, x2} <> +more:
      P.Bool.or_r(U32.is_eq(p, psi), S.Owed.has(psi, Gsm.Gsm.ok_psis(List.append(&2, G.PDUSessionResourceSetupItemSURes, more, G.PDUSessionResourceSetupItemSURes{psi, t, x} <> post))), Fo.ok_has(psi, more, t, x, post))

def Fo.self(+psi: U32, +seen: List<&2, U32>) -> {S.Owed.has(psi, psi <> seen) == True{} : Bool}:
  +e = Equal.sym(Bool, U32.is_eq(psi, psi), True{}, P.U32.is_eq_refl(psi))
  (%e : {Bool.or(_, S.Owed.has(psi, seen)) == True{} : Bool}; {==})

# Seen once, seen after another identity is seen.
def Fo.seen(+p: U32, +psi: U32, +seen: List<&2, U32>, +h: {S.Owed.has(psi, seen) == True{} : Bool}) -> {S.Owed.has(psi, p <> seen) == True{} : Bool}:
  P.Bool.or_r(U32.is_eq(p, psi), S.Owed.has(psi, seen), h)

# Recording
# ---------
# A session dropped while its UE holds no NAS context in force: the release
# is owed (Gsm.Gsm.owed) beside the session's deletion.
def Ob.drop_eq(+st: S.State, +skey: U32, +s: S.Session, +seq: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +en: {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}) -> {Gsm.Gsm.drop(st, skey, s, seq) == N.Out.join((S.Owe{S.Session.ue(s), S.Session.psi(s)}, []), Up.N4.deletions([(skey, s)], seq)) : N.GOut()}:
  +r = N.Out.join((S.Owe{S.Session.ue(s), S.Session.psi(s)}, []), Up.N4.deletions([(skey, s)], seq))
  %Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), Some{ue}, eg) : {Gsm.Gsm.give_up_ue(skey, s, Gsm.Release{}, seq, _) == r : N.GOut()}
  %Equal.sym(Maybe<&2, Sec.Nas.Ctx>, S.Phase.ctx(S.Ue.phase(ue)), None{}, ec) : {Gsm.Gsm.under_ctx(S.Session.ue(s), ue, c => Gsm.Gsm.give_up_in(S.Session.ue(s), ue, skey, s, Gsm.Release{}, seq, c), _) == r : N.GOut()}
  {==}

# The context table after an outcome that owes the release of psi under k and
# changes contexts only by releases owed.
def Ob.keep(+k: U32, +psi: U32, +tx: S.Tx, +ues: Tb.Table(S.Ue), +hm: {Ob.mono(tx) == True{} : Bool}, +h: {S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(tx, ues)), psi) == True{} : Bool}:
  match tx:
    case S.Owe{+key, +q}:
      (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.Ues.owe(key, q, ues)), Ow.at(Tb.Table.get(S.Ue, k, ues), q, U32.is_eq(k, key)), Ow.get(k, key, q, ues)) : {S.Ue.owes(_, psi) == True{} : Bool}; Ow.at_keep(Tb.Table.get(S.Ue, k, ues), psi, q, U32.is_eq(k, key), h))
    case S.Both{+a, +b}:
      Ob.keep(k, psi, b, PT.Tk.ues(a, ues), P.Bool.and_true_r(Ob.mono(a), Ob.mono(b), hm), Ob.keep(k, psi, a, ues, P.Bool.and_true_l(Ob.mono(a), Ob.mono(b), hm), h))
    case S.Put{key, ue}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Put{key, ue}, ues)), psi) == True{} : Bool}, P.Refute.bool(hm))
    case S.Rephase{key, p}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Rephase{key, p}, ues)), psi) == True{} : Bool}, P.Refute.bool(hm))
    case S.Del{key}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Del{key}, ues)), psi) == True{} : Bool}, P.Refute.bool(hm))
    case S.Keep{}:
      h
    case S.PutSession{key, s}:
      h
    case S.Revar{key, v}:
      h
    case S.DelSession{key}:
      h
    case S.Subs{subs}:
      h
    case S.SetLink{link}:
      h
    case S.BumpUe{bk}:
      h
    case S.BumpSeq{n}:
      h

def Ob.pend(+k: U32, +tx: S.Tx, +ues: Tb.Table(S.Ue), +hm: {Ob.mono(tx) == True{} : Bool}, +h: {Ob.due((Tb.Table.get(S.Ue, k, ues))) == True{} : Bool}) -> {Ob.due((Tb.Table.get(S.Ue, k, PT.Tk.ues(tx, ues)))) == True{} : Bool}:
  match tx:
    case S.Owe{+key, +q}:
      (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.Ues.owe(key, q, ues)), Ow.at(Tb.Table.get(S.Ue, k, ues), q, U32.is_eq(k, key)), Ow.get(k, key, q, ues)) : {Ob.due((_)) == True{} : Bool}; Ow.at_held(Tb.Table.get(S.Ue, k, ues), q, U32.is_eq(k, key), h))
    case S.Both{+a, +b}:
      Ob.pend(k, b, PT.Tk.ues(a, ues), P.Bool.and_true_r(Ob.mono(a), Ob.mono(b), hm), Ob.pend(k, a, ues, P.Bool.and_true_l(Ob.mono(a), Ob.mono(b), hm), h))
    case S.Put{key, ue}:
      Empty.absurd({Ob.due((Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Put{key, ue}, ues)))) == True{} : Bool}, P.Refute.bool(hm))
    case S.Rephase{key, p}:
      Empty.absurd({Ob.due((Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Rephase{key, p}, ues)))) == True{} : Bool}, P.Refute.bool(hm))
    case S.Del{key}:
      Empty.absurd({Ob.due((Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Del{key}, ues)))) == True{} : Bool}, P.Refute.bool(hm))
    case S.Keep{}:
      h
    case S.PutSession{key, s}:
      h
    case S.Revar{key, v}:
      h
    case S.DelSession{key}:
      h
    case S.Subs{subs}:
      h
    case S.SetLink{link}:
      h
    case S.BumpUe{bk}:
      h
    case S.BumpSeq{n}:
      h

def Ob.at_owe(+k: U32, +psi: U32, +key: U32, +q: U32, +ues: Tb.Table(S.Ue), +eh: {Bool.and(U32.is_eq(key, k), U32.is_eq(q, psi)) == True{} : Bool}, +h: {Ob.due(Tb.Table.get(S.Ue, k, ues)) == True{} : Bool}) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, S.Ues.owe(key, q, ues)), psi) == True{} : Bool}:
  +ek = P.U32.eq_of_is_eq(key, k, P.Bool.and_true_l(U32.is_eq(key, k), U32.is_eq(q, psi), eh))
  +eq = P.U32.eq_of_is_eq(q, psi, P.Bool.and_true_r(U32.is_eq(key, k), U32.is_eq(q, psi), eh))
  %Equal.sym(U32, key, k, ek) : {S.Ue.owes(Tb.Table.get(S.Ue, k, S.Ues.owe(_, q, ues)), psi) == True{} : Bool}
  %Equal.sym(U32, q, psi, eq) : {S.Ue.owes(Tb.Table.get(S.Ue, k, S.Ues.owe(k, _, ues)), psi) == True{} : Bool}
  +e1 = Equal.sym(Bool, U32.is_eq(k, k), True{}, P.U32.is_eq_refl(k))
  (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.Ues.owe(k, psi, ues)), Ow.at(Tb.Table.get(S.Ue, k, ues), psi, U32.is_eq(k, k)), Ow.get(k, k, psi, ues)) : {S.Ue.owes(_, psi) == True{} : Bool}; (%e1 : {S.Ue.owes(Ow.at(Tb.Table.get(S.Ue, k, ues), psi, _), psi) == True{} : Bool}; Ow.at_add(Tb.Table.get(S.Ue, k, ues), psi, h)))

def Ob.read_or(-R: Type, +a: Bool, +b: Bool, +h: {Bool.or(a, b) == True{} : Bool}, l: {a == True{} : Bool} -> R, r: {b == True{} : Bool} -> R) -> R:
  match a:
    case True{}:
      l({==})
    case False{}:
      r(h)

def Ob.read(+k: U32, +psi: U32, +tx: S.Tx, +ues: Tb.Table(S.Ue), +hm: {Ob.mono(tx) == True{} : Bool}, +hh: {Ob.has(k, psi, tx) == True{} : Bool}, +h: {Ob.due(Tb.Table.get(S.Ue, k, ues)) == True{} : Bool}) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(tx, ues)), psi) == True{} : Bool}:
  match tx:
    case S.Owe{+key, +q}:
      Ob.at_owe(k, psi, key, q, ues, hh, h)
    case S.Both{+a, +b}:
      +ma = P.Bool.and_true_l(Ob.mono(a), Ob.mono(b), hm)
      +mb = P.Bool.and_true_r(Ob.mono(a), Ob.mono(b), hm)
      Ob.read_or({S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(b, PT.Tk.ues(a, ues))), psi) == True{} : Bool}, Ob.has(k, psi, a), Ob.has(k, psi, b), hh, +ea => Ob.keep(k, psi, b, PT.Tk.ues(a, ues), mb, Ob.read(k, psi, a, ues, ma, ea, h)), +eb => Ob.read(k, psi, b, PT.Tk.ues(a, ues), mb, eb, Ob.pend(k, a, ues, ma, h)))
    case S.Put{key, ue}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Put{key, ue}, ues)), psi) == True{} : Bool}, P.Refute.bool(hm))
    case S.Rephase{key, p}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Rephase{key, p}, ues)), psi) == True{} : Bool}, P.Refute.bool(hm))
    case S.Del{key}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Del{key}, ues)), psi) == True{} : Bool}, P.Refute.bool(hm))
    case S.Keep{}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))
    case S.PutSession{key, s}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))
    case S.Revar{key, v}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))
    case S.DelSession{key}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))
    case S.Subs{subs}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))
    case S.SetLink{link}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))
    case S.BumpUe{bk}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))
    case S.BumpSeq{n}:
      Empty.absurd({S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}, P.Refute.bool(hh))

# A context holding a NAS context with none in force is due its releases.
def Ob.due_of(+st: S.State, +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +en: {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}) -> {Ob.due(Tb.Table.get(S.Ue, k, S.State.ues(st))) == True{} : Bool}:
  (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.State.ues(st)), Some{ue}, eg) : {Ob.due(_) == True{} : Bool}; (%Equal.sym(Maybe<&2, Sec.Nas.Ctx>, S.Phase.ctx(S.Ue.phase(ue)), None{}, ec) : {Bool.and(Bool.not(Tb.Table.present(Sec.Nas.Ctx, _)), Tb.Table.present(Sec.Nas.Ctx, S.Phase.nas(S.Ue.phase(ue)))) == True{} : Bool}; (%Equal.sym(Maybe<&2, Sec.Nas.Ctx>, S.Phase.nas(S.Ue.phase(ue)), Some{ctx}, en) : {Bool.and(True{}, Tb.Table.present(Sec.Nas.Ctx, _)) == True{} : Bool}; {==})))

# The step an outcome makes owes psi under k when the outcome does.
def Ob.step(+st: S.State, +o: N.GOut(), +k: U32, +psi: U32, +hm: {Ob.mono(N.Out.tx(o)) == True{} : Bool}, +hh: {Ob.has(k, psi, N.Out.tx(o)) == True{} : Bool}, +h: {Ob.due(Tb.Table.get(S.Ue, k, S.State.ues(st))) == True{} : Bool}) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, o)))), psi) == True{} : Bool}:
  (%Equal.sym(Tb.Table(S.Ue), S.State.ues(K.Kernel.state(N.Step.of(st, o))), PT.Tk.ues(N.Out.tx(o), S.State.ues(st)), PT.Tk.render(st, o)) : {S.Ue.owes(Tb.Table.get(S.Ue, k, _), psi) == True{} : Bool}; Ob.read(k, psi, N.Out.tx(o), S.State.ues(st), hm, hh, h))

def Ob.sx(+tx: S.Tx, +e: {PW.Sx.only(tx) == True{} : Bool}) -> {Ob.mono(tx) == True{} : Bool}:
  match tx:
    case S.Both{+a, +b}:
      P.Bool.and_intro(Ob.mono(a), Ob.mono(b), Ob.sx(a, P.Bool.and_true_l(PW.Sx.only(a), PW.Sx.only(b), e)), Ob.sx(b, P.Bool.and_true_r(PW.Sx.only(a), PW.Sx.only(b), e)))
    case S.Put{key, ue}:
      e
    case S.Rephase{key, p}:
      e
    case S.Del{key}:
      e
    case S.Keep{}:
      {==}
    case S.Owe{key, q}:
      {==}
    case S.PutSession{key, s}:
      {==}
    case S.Revar{key, v}:
      {==}
    case S.DelSession{key}:
      {==}
    case S.Subs{subs}:
      {==}
    case S.SetLink{link}:
      {==}
    case S.BumpUe{bk}:
      {==}
    case S.BumpSeq{n}:
      {==}

def Ob.deletions(+vs: Tb.Table(S.Session), +seq: U32) -> {Ob.mono(N.Out.tx(Up.N4.deletions(vs, seq))) == True{} : Bool}:
  Ob.sx(N.Out.tx(Up.N4.deletions(vs, seq)), PW.Sx.deletions(vs, seq))

# The drop of a session whose UE holds no NAS context in force owes its release.
def Ob.drop(+st: S.State, +skey: U32, +s: S.Session, +seq: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +en: {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}) -> {S.Ue.owes(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, Gsm.Gsm.drop(st, skey, s, seq))))), S.Session.psi(s)) == True{} : Bool}:
  +key = S.Session.ue(s)
  +psi = S.Session.psi(s)
  +a : N.GOut() = (S.Owe{key, psi}, [])
  +d = Up.N4.deletions([(skey, s)], seq)
  +o = N.Out.join(a, d)
  +ej = Equal.sym(S.Tx, N.Out.tx(o), S.Both{S.Owe{key, psi}, N.Out.tx(d)}, PW.Out.tx_join(a, d))
  +hm : {Ob.mono(N.Out.tx(o)) == True{} : Bool} = (%ej : {Ob.mono(_) == True{} : Bool}; P.Bool.and_intro(True{}, Ob.mono(N.Out.tx(d)), {==}, Ob.deletions([(skey, s)], seq)))
  +hh : {Ob.has(key, psi, N.Out.tx(o)) == True{} : Bool} = (%ej : {Ob.has(key, psi, _) == True{} : Bool}; P.Bool.or_l(Bool.and(U32.is_eq(key, key), U32.is_eq(psi, psi)), Ob.has(key, psi, N.Out.tx(d)), P.Bool.and_intro(U32.is_eq(key, key), U32.is_eq(psi, psi), P.U32.is_eq_refl(key), P.U32.is_eq_refl(psi))))
  (%Equal.sym(N.GOut(), Gsm.Gsm.drop(st, skey, s, seq), o, Ob.drop_eq(st, skey, s, seq, ue, ctx, eg, ec, en)) : {S.Ue.owes(Tb.Table.get(S.Ue, key, S.State.ues(K.Kernel.state(N.Step.of(st, _)))), psi) == True{} : Bool}; Ob.step(st, o, key, psi, hm, hh, Ob.due_of(st, key, ue, ctx, eg, ec, en)))

# Every item of a setup response, under whatever NAS context, changes
# contexts only by releases owed.
def Om.join2(+a: N.GOut(), +b: N.GOut(), +ha: {Ob.mono(N.Out.tx(a)) == True{} : Bool}, +hb: {Ob.mono(N.Out.tx(b)) == True{} : Bool}) -> {Ob.mono(N.Out.tx(N.Out.join(a, b))) == True{} : Bool}:
  (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : {Ob.mono(_) == True{} : Bool}; P.Bool.and_intro(Ob.mono(N.Out.tx(a)), Ob.mono(N.Out.tx(b)), ha, hb))

def Om.join() -> PW.It.Join(o => {Ob.mono(N.Out.tx(o)) == True{} : Bool}):
  +a => +b => ha => hb => Om.join2(a, b, ha, hb)

def Om.owed(+key: U32, +psi: U32, +t: Gsm.Tell) -> {Ob.mono(N.Out.tx(Gsm.Gsm.owed(key, psi, t))) == True{} : Bool}:
  match t:
    case Gsm.Reply{sm}:
      {==}
    case Gsm.Release{}:
      {==}

def Om.give_up_in(+key: U32, +ue: S.Ue, +skey: U32, +s: S.Session, +t: Gsm.Tell, +seq: U32, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.give_up_in(key, ue, skey, s, t, seq, c)))) == True{} : Bool}:
  PW.It.give_up_in(o => {Ob.mono(N.Out.tx(o)) == True{} : Bool}, Om.join(), key, ue, skey, s, t, seq, c, x => {==}, Om.owed(key, S.Session.psi(s), t), Ob.deletions([(skey, s)], seq))

def Om.modify(+key: U32, +ue: S.Ue, +skey: U32, +s: S.Session, +seq: U32, +tunnel: Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.modify(key, ue, skey, s, seq, tunnel, c)))) == True{} : Bool}:
  match tunnel:
    case None{}:
      Om.give_up_in(key, ue, skey, s, Gsm.Release{}, seq, c)
    case Some{(t, a)}:
      {==}

def Om.set_up_phase(+key: U32, +ue: S.Ue, +skey: U32, +s: S.Session, +transfer: B.Bytes(), +seq: U32, +p: S.SPhase, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up_phase(key, ue, skey, s, transfer, seq, p, c)))) == True{} : Bool}:
  match p:
    case S.Creating{guard, pti, accept, request}:
      {==}
    case S.Setting{guard, pti}:
      Om.modify(key, ue, skey, s, seq, Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})), c)
    case S.Modifying{guard, request}:
      {==}
    case S.Repointing{guard, request}:
      {==}
    case S.Deleting{guard, request}:
      {==}
    case S.Active{}:
      {==}

def Om.failed_phase(+key: U32, +ue: S.Ue, +skey: U32, +s: S.Session, +seq: U32, +p: S.SPhase, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.failed_phase(key, ue, skey, s, seq, p, c)))) == True{} : Bool}:
  match p:
    case S.Creating{guard, pti, accept, request}:
      {==}
    case S.Setting{guard, +pti}:
      Om.give_up_in(key, ue, skey, s, Gsm.Reply{Gsm.Gsm.reject(S.Session.psi(s), pti, 26)}, seq, c)
    case S.Modifying{guard, request}:
      {==}
    case S.Repointing{guard, request}:
      {==}
    case S.Deleting{guard, request}:
      {==}
    case S.Active{}:
      {==}

def Om.set_up(+key: U32, +ue: S.Ue, +transfer: B.Bytes(), +seq: U32, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up(key, ue, transfer, seq, m, c)))) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{(+skey, +s)}:
      Om.set_up_phase(key, ue, skey, s, transfer, seq, S.Session.phase(s), c)

def Om.failed(+key: U32, +ue: S.Ue, +seq: U32, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.failed(key, ue, seq, m, c)))) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{(+skey, +s)}:
      Om.failed_phase(key, ue, skey, s, seq, S.Session.phase(s), c)

def Om.failed_last(+key: U32, +ue: S.Ue, +seq: U32, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +again: Bool, +before: Bool, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.failed_last(key, ue, seq, m, again, before, c)))) == True{} : Bool}:
  match again:
    case True{}:
      {==}
    case False{}:
      match before:
        case True{}:
          Om.set_up(key, ue, [], seq, m, c)
        case False{}:
          Om.failed(key, ue, seq, m, c)

def Om.set_up_last(+key: U32, +ue: S.Ue, +transfer: B.Bytes(), +seq: U32, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +again: Bool, +before: Bool, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up_last(key, ue, transfer, seq, m, again, before, c)))) == True{} : Bool}:
  match again:
    case True{}:
      {==}
    case False{}:
      Om.set_up(key, ue, Gsm.Gsm.kept(transfer, before), seq, m, c)

def Om.set_ups(+st: S.State, +key: U32, +ue: S.Ue, +items: G.PDUSessionResourceSetupListSURes(), +fails: G.PDUSessionResourceFailedToSetupListSURes(), +seen: List<&2, U32>, +seq: U32, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_ups(st, key, ue, items, fails, seen, seq, c)))) == True{} : Bool}:
  match items:
    case Nil{}:
      {==}
    case G.PDUSessionResourceSetupItemSURes{+psi, +transfer, x} <> +more:
      +m = S.Sessions.by_psi(key, psi, S.State.sessions(st))
      PW.It.then(o => {Ob.mono(N.Out.tx(o)) == True{} : Bool}, Om.join(), Gsm.Gsm.after((S.BumpSeq{1}, []), Gsm.Gsm.set_up_last(key, ue, transfer, seq, m, Bool.or(Gsm.Gsm.named(psi, more), Gsm.Gsm.named_failed(psi, fails)), S.Owed.has(psi, seen), c)), c2 => Gsm.Gsm.set_ups(st, key, ue, more, fails, psi <> seen, U32.add(seq, 1), c2), PW.It.after(o => {Ob.mono(N.Out.tx(o)) == True{} : Bool}, Om.join(), (S.BumpSeq{1}, []), Gsm.Gsm.set_up_last(key, ue, transfer, seq, m, Bool.or(Gsm.Gsm.named(psi, more), Gsm.Gsm.named_failed(psi, fails)), S.Owed.has(psi, seen), c), {==}, Om.set_up_last(key, ue, transfer, seq, m, Bool.or(Gsm.Gsm.named(psi, more), Gsm.Gsm.named_failed(psi, fails)), S.Owed.has(psi, seen), c)), +c2 => Om.set_ups(st, key, ue, more, fails, psi <> seen, U32.add(seq, 1), c2))

def Om.faileds(+st: S.State, +key: U32, +ue: S.Ue, +items: G.PDUSessionResourceFailedToSetupListSURes(), +seen: List<&2, U32>, +seq: U32, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.faileds(st, key, ue, items, seen, seq, c)))) == True{} : Bool}:
  match items:
    case Nil{}:
      {==}
    case G.PDUSessionResourceFailedToSetupItemSURes{+psi, transfer, x} <> +more:
      +m = S.Sessions.by_psi(key, psi, S.State.sessions(st))
      PW.It.then(o => {Ob.mono(N.Out.tx(o)) == True{} : Bool}, Om.join(), Gsm.Gsm.after((S.BumpSeq{1}, []), Gsm.Gsm.failed_last(key, ue, seq, m, Gsm.Gsm.named_failed(psi, more), S.Owed.has(psi, seen), c)), c2 => Gsm.Gsm.faileds(st, key, ue, more, psi <> seen, U32.add(seq, 1), c2), PW.It.after(o => {Ob.mono(N.Out.tx(o)) == True{} : Bool}, Om.join(), (S.BumpSeq{1}, []), Gsm.Gsm.failed_last(key, ue, seq, m, Gsm.Gsm.named_failed(psi, more), S.Owed.has(psi, seen), c), {==}, Om.failed_last(key, ue, seq, m, Gsm.Gsm.named_failed(psi, more), S.Owed.has(psi, seen), c)), +c2 => Om.faileds(st, key, ue, more, psi <> seen, U32.add(seq, 1), c2))


# The item of a setup response that gives a session up, its tunnel not read,
# owes the session's release while no NAS context is in force, wherever it
# stands, whatever the items around it do.
def Oh.has_join_l(+a: N.GOut(), +b: N.GOut(), +k: U32, +psi: U32, +h: {Ob.has(k, psi, N.Out.tx(a)) == True{} : Bool}) -> {Ob.has(k, psi, N.Out.tx(N.Out.join(a, b))) == True{} : Bool}:
  (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : {Ob.has(k, psi, _) == True{} : Bool}; P.Bool.or_l(Ob.has(k, psi, N.Out.tx(a)), Ob.has(k, psi, N.Out.tx(b)), h))

def Oh.has_join_r(+a: N.GOut(), +b: N.GOut(), +k: U32, +psi: U32, +h: {Ob.has(k, psi, N.Out.tx(b)) == True{} : Bool}) -> {Ob.has(k, psi, N.Out.tx(N.Out.join(a, b))) == True{} : Bool}:
  (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : {Ob.has(k, psi, _) == True{} : Bool}; P.Bool.or_r(Ob.has(k, psi, N.Out.tx(a)), Ob.has(k, psi, N.Out.tx(b)), h))

def Oh.after_r(+o: N.GOut(), +r: Gsm.Gsm.Item(), +k: U32, +psi: U32, +h: {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(r))) == True{} : Bool}) -> {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.after(o, r)))) == True{} : Bool}:
  match r:
    case (c, +o2):
      Oh.has_join_r(o, o2, k, psi, h)

def Oh.after_l(+o: N.GOut(), +r: Gsm.Gsm.Item(), +k: U32, +psi: U32, +h: {Ob.has(k, psi, N.Out.tx(o)) == True{} : Bool}) -> {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.after(o, r)))) == True{} : Bool}:
  match r:
    case (c, +o2):
      Oh.has_join_l(o, o2, k, psi, h)

def Oh.then_l(+r: Gsm.Gsm.Item(), rest: Maybe<&2, Sec.Nas.Ctx> -> Gsm.Gsm.Item(), +k: U32, +psi: U32, +h: {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(r))) == True{} : Bool}) -> {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.then(r, rest)))) == True{} : Bool}:
  match r:
    case (+c, +o):
      Oh.after_l(o, rest(c), k, psi, h)

def Oh.then_none(+r: Gsm.Gsm.Item(), rest: Maybe<&2, Sec.Nas.Ctx> -> Gsm.Gsm.Item(), +k: U32, +psi: U32, +hc: {PF.Fs.ictx(r) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +h: {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(rest(None{})))) == True{} : Bool}) -> {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.then(r, rest)))) == True{} : Bool}:
  match r:
    case (+c, +o):
      (%Equal.sym(Maybe<&2, Sec.Nas.Ctx>, c, None{}, hc) : {Ob.has(k, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.after(o, rest(_))))) == True{} : Bool}; Oh.after_r(o, rest(None{}), k, psi, h))

def Oh.give_up(+key: U32, +ue: S.Ue, +skey: U32, +s: S.Session, +seq: U32) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.give_up_in(key, ue, skey, s, Gsm.Release{}, seq, None{})))) == True{} : Bool}:
  Oh.has_join_l((S.Owe{key, S.Session.psi(s)}, []), Up.N4.deletions([(skey, s)], seq), key, S.Session.psi(s), P.Bool.and_intro(U32.is_eq(key, key), U32.is_eq(S.Session.psi(s), S.Session.psi(s)), P.U32.is_eq_refl(key), P.U32.is_eq_refl(S.Session.psi(s))))

def Oh.set_up_t(+key: U32, +ue: S.Ue, +transfer: B.Bytes(), +seq: U32, m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, em: {m == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, et: {Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>}) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up(key, ue, transfer, seq, m, None{})))) == True{} : Bool}:
  +psi = S.Session.psi(s)
  %Equal.sym(Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, m, Some{(skey, s)}, em) : {Ob.has(key, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up(key, ue, transfer, seq, _, None{})))) == True{} : Bool}
  %Equal.sym(S.SPhase, S.Session.phase(s), S.Setting{guard, pti}, eh) : {Ob.has(key, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up_phase(key, ue, skey, s, transfer, seq, _, None{})))) == True{} : Bool}
  %Equal.sym(Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>, Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})), None{}, et) : {Ob.has(key, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.modify(key, ue, skey, s, seq, _, None{})))) == True{} : Bool}
  Oh.give_up(key, ue, skey, s, seq)

def Oh.set_up_kept(+key: U32, +ue: S.Ue, +transfer: B.Bytes(), +seq: U32, m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +before: Bool, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, em: {m == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, et: {Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>}) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up(key, ue, Gsm.Gsm.kept(transfer, before), seq, m, None{})))) == True{} : Bool}:
  match before:
    case True{}:
      Oh.set_up_t(key, ue, [], seq, m, skey, s, guard, pti, em, eh, {==})
    case False{}:
      Oh.set_up_t(key, ue, transfer, seq, m, skey, s, guard, pti, em, eh, et)

def Oh.set_up_last(+key: U32, +ue: S.Ue, +transfer: B.Bytes(), +seq: U32, m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, again: Bool, +before: Bool, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, em: {m == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, en: {again == False{} : Bool}, eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, et: {Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>}) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up_last(key, ue, transfer, seq, m, again, before, None{})))) == True{} : Bool}:
  (%Equal.sym(Bool, again, False{}, en) : {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_up_last(key, ue, transfer, seq, m, _, before, None{})))) == True{} : Bool}; Oh.set_up_kept(key, ue, transfer, seq, m, before, skey, s, guard, pti, em, eh, et))

def Oh.failed_last(+key: U32, +ue: S.Ue, +seq: U32, m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, again: Bool, before: Bool, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, em: {m == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, en: {again == False{} : Bool}, eb: {before == True{} : Bool}, eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.failed_last(key, ue, seq, m, again, before, None{})))) == True{} : Bool}:
  %Equal.sym(Bool, again, False{}, en) : {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.failed_last(key, ue, seq, m, _, before, None{})))) == True{} : Bool}
  %Equal.sym(Bool, before, True{}, eb) : {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.failed_as(key, ue, seq, m, _, None{})))) == True{} : Bool}
  Oh.set_up_t(key, ue, [], seq, m, skey, s, guard, pti, em, eh, {==})

# With no NAS context, an item leaves none.
def Oh.none_of(+key: U32, +r: Gsm.Gsm.Item(), hi: PF.Fs.Ii(key, None{}, r)) -> {PF.Fs.ictx(r) == None{} : Maybe<&2, Sec.Nas.Ctx>}:
  match hi:
    case (h1, +v1):
      PF.Fs.view_none(PF.Fs.ictx(r), v1)

def Oh.set_ups(+st: S.State, +key: U32, +ue: S.Ue, pre: G.PDUSessionResourceSetupListSURes(), +psi: U32, +transfer: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +post: G.PDUSessionResourceSetupListSURes(), +fails: G.PDUSessionResourceFailedToSetupListSURes(), +seen: List<&2, U32>, +seq: U32, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, +es: {S.Sessions.by_psi(key, psi, S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, +en: {Bool.or(Gsm.Gsm.named(psi, post), Gsm.Gsm.named_failed(psi, fails)) == False{} : Bool}, +eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, +et: {Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>}) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.set_ups(st, key, ue, List.append(&2, G.PDUSessionResourceSetupItemSURes, pre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> post), fails, seen, seq, None{})))) == True{} : Bool}:
  match pre:
    case Nil{}:
      +m = S.Sessions.by_psi(key, psi, S.State.sessions(st))
      +ag = Bool.or(Gsm.Gsm.named(psi, post), Gsm.Gsm.named_failed(psi, fails))
      +a = Gsm.Gsm.set_up_last(key, ue, transfer, seq, m, ag, S.Owed.has(psi, seen), None{})
      Oh.then_l(Gsm.Gsm.after((S.BumpSeq{1}, []), a), c2 => Gsm.Gsm.set_ups(st, key, ue, post, fails, psi <> seen, U32.add(seq, 1), c2), key, S.Session.psi(s), Oh.after_r((S.BumpSeq{1}, []), a, key, S.Session.psi(s), Oh.set_up_last(key, ue, transfer, seq, m, ag, S.Owed.has(psi, seen), skey, s, guard, pti, es, en, eh, et)))
    case G.PDUSessionResourceSetupItemSURes{+p2, +t2, x2} <> +pre2:
      +more = List.append(&2, G.PDUSessionResourceSetupItemSURes, pre2, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> post)
      +m2 = S.Sessions.by_psi(key, p2, S.State.sessions(st))
      +ag = Bool.or(Gsm.Gsm.named(p2, more), Gsm.Gsm.named_failed(p2, fails))
      +a = Gsm.Gsm.set_up_last(key, ue, t2, seq, m2, ag, S.Owed.has(p2, seen), None{})
      +r = Gsm.Gsm.after((S.BumpSeq{1}, []), a)
      Oh.then_none(r, c2 => Gsm.Gsm.set_ups(st, key, ue, more, fails, p2 <> seen, U32.add(seq, 1), c2), key, S.Session.psi(s), Oh.none_of(key, r, PF.Fs.ii_after(key, None{}, (S.BumpSeq{1}, []), a, {==}, PF.Fs.set_up_last_ii(key, ue, t2, seq, m2, ag, S.Owed.has(p2, seen), None{}))), Oh.set_ups(st, key, ue, pre2, psi, transfer, x, post, fails, p2 <> seen, U32.add(seq, 1), skey, s, guard, pti, es, en, eh, et))

# Where the failed list names the session last, after the session was seen,
# it is given up there.
def Oh.faileds(+st: S.State, +key: U32, +ue: S.Ue, pre: G.PDUSessionResourceFailedToSetupListSURes(), +psi: U32, +t: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +post: G.PDUSessionResourceFailedToSetupListSURes(), +seen: List<&2, U32>, +seq: U32, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, +es: {S.Sessions.by_psi(key, psi, S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, +en: {Gsm.Gsm.named_failed(psi, post) == False{} : Bool}, +eb: {S.Owed.has(psi, seen) == True{} : Bool}, +eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.faileds(st, key, ue, List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, pre, G.PDUSessionResourceFailedToSetupItemSURes{psi, t, x} <> post), seen, seq, None{})))) == True{} : Bool}:
  match pre:
    case Nil{}:
      +m = S.Sessions.by_psi(key, psi, S.State.sessions(st))
      +a = Gsm.Gsm.failed_last(key, ue, seq, m, Gsm.Gsm.named_failed(psi, post), S.Owed.has(psi, seen), None{})
      Oh.then_l(Gsm.Gsm.after((S.BumpSeq{1}, []), a), c2 => Gsm.Gsm.faileds(st, key, ue, post, psi <> seen, U32.add(seq, 1), c2), key, S.Session.psi(s), Oh.after_r((S.BumpSeq{1}, []), a, key, S.Session.psi(s), Oh.failed_last(key, ue, seq, m, Gsm.Gsm.named_failed(psi, post), S.Owed.has(psi, seen), skey, s, guard, pti, es, en, eb, eh)))
    case G.PDUSessionResourceFailedToSetupItemSURes{+p2, t2, x2} <> +pre2:
      +more = List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, pre2, G.PDUSessionResourceFailedToSetupItemSURes{psi, t, x} <> post)
      +m2 = S.Sessions.by_psi(key, p2, S.State.sessions(st))
      +a = Gsm.Gsm.failed_last(key, ue, seq, m2, Gsm.Gsm.named_failed(p2, more), S.Owed.has(p2, seen), None{})
      +r = Gsm.Gsm.after((S.BumpSeq{1}, []), a)
      Oh.then_none(r, c2 => Gsm.Gsm.faileds(st, key, ue, more, p2 <> seen, U32.add(seq, 1), c2), key, S.Session.psi(s), Oh.none_of(key, r, PF.Fs.ii_after(key, None{}, (S.BumpSeq{1}, []), a, {==}, PF.Fs.failed_last_ii(key, ue, seq, m2, Gsm.Gsm.named_failed(p2, more), S.Owed.has(p2, seen), None{}))), Oh.faileds(st, key, ue, pre2, psi, t, x, post, p2 <> seen, U32.add(seq, 1), skey, s, guard, pti, es, en, Fo.seen(p2, psi, seen, eb), eh))

def Oh.faileds_split(+st: S.State, +key: U32, +ue: S.Ue, +fails: G.PDUSessionResourceFailedToSetupListSURes(), +psi: U32, +seen: List<&2, U32>, +seq: U32, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, +es: {S.Sessions.by_psi(key, psi, S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, +eb: {S.Owed.has(psi, seen) == True{} : Bool}, +eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, +sp: Fo.Split(psi, fails)) -> {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.faileds(st, key, ue, fails, seen, seq, None{})))) == True{} : Bool}:
  match sp:
    case (+pre, (+t, (+x, (+post, (+e, +en))))):
      (%Equal.sym(G.PDUSessionResourceFailedToSetupListSURes(), fails, List.append(&2, G.PDUSessionResourceFailedToSetupItemSURes, pre, G.PDUSessionResourceFailedToSetupItemSURes{psi, t, x} <> post), e) : {Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.faileds(st, key, ue, _, seen, seq, None{})))) == True{} : Bool}; Oh.faileds(st, key, ue, pre, psi, t, x, post, seen, seq, skey, s, guard, pti, es, en, eb, eh))

# A setup response, its setup list naming the session last there with a
# tunnel that does not read: given up at its last naming in the response.
def Oh.results(+st: S.State, +k: U32, +ue: S.Ue, +opre: G.PDUSessionResourceSetupListSURes(), +psi: U32, +transfer: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +opost: G.PDUSessionResourceSetupListSURes(), +fails: G.PDUSessionResourceFailedToSetupListSURes(), +seq: U32, +seq2: U32, +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, +es: {S.Sessions.by_psi(k, psi, S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, +en: {Gsm.Gsm.named(psi, opost) == False{} : Bool}, +eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, +et: {Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>}, +b: Bool, +eb: {Gsm.Gsm.named_failed(psi, fails) == b : Bool}) -> {Ob.has(k, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.then(Gsm.Gsm.set_ups(st, k, ue, List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost), fails, [], seq, None{}), c2 => Gsm.Gsm.faileds(st, k, ue, fails, Gsm.Gsm.ok_psis(List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost)), seq2, c2))))) == True{} : Bool}:
  match b:
    case False{}:
      +oks = List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost)
      +a = Gsm.Gsm.set_ups(st, k, ue, oks, fails, [], seq, None{})
      en2 : {Bool.or(Gsm.Gsm.named(psi, opost), Gsm.Gsm.named_failed(psi, fails)) == False{} : Bool} = (%Equal.sym(Bool, Gsm.Gsm.named(psi, opost), False{}, en) : {Bool.or(_, Gsm.Gsm.named_failed(psi, fails)) == False{} : Bool}; (%Equal.sym(Bool, Gsm.Gsm.named_failed(psi, fails), False{}, eb) : {Bool.or(False{}, _) == False{} : Bool}; {==}))
      Oh.then_l(a, c2 => Gsm.Gsm.faileds(st, k, ue, fails, Gsm.Gsm.ok_psis(oks), seq2, c2), k, S.Session.psi(s), Oh.set_ups(st, k, ue, opre, psi, transfer, x, opost, fails, [], seq, skey, s, guard, pti, es, en2, eh, et))
    case True{}:
      +oks = List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost)
      +a = Gsm.Gsm.set_ups(st, k, ue, oks, fails, [], seq, None{})
      Oh.then_none(a, c2 => Gsm.Gsm.faileds(st, k, ue, fails, Gsm.Gsm.ok_psis(oks), seq2, c2), k, S.Session.psi(s), Oh.none_of(k, a, PF.Fs.set_ups_ii(st, k, ue, oks, fails, [], seq, None{})), Oh.faileds_split(st, k, ue, fails, psi, Gsm.Gsm.ok_psis(oks), seq2, skey, s, guard, pti, es, Fo.ok_has(psi, opre, transfer, x, opost), eh, Fo.last(psi, fails, eb)))

# A setup response for a UE with no NAS context in force that gives up the session named in
# its last naming item, its tunnel not read, owes the session's release.
def Ob.results(+st: S.State, +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +opre: G.PDUSessionResourceSetupListSURes(), +psi: U32, +transfer: B.Bytes(), +x: Maybe<&2, List<&2, Fr.Ie>>, +opost: G.PDUSessionResourceSetupListSURes(), +fails: G.PDUSessionResourceFailedToSetupListSURes(), +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ecx: {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +enx: {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}, +es: {S.Sessions.by_psi(k, psi, S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, +en: {Gsm.Gsm.named(psi, opost) == False{} : Bool}, +eh: {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, +et: {Gsm.Gsm.tunnel_of(G.PDUSessionResourceSetupResponseTransfer.read(Ap.Cur{0n, Ap.unpack(transfer)})) == None{} : Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>}) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, Gsm.Gsm.results(st, k, ue, List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost), fails))))), S.Session.psi(s)) == True{} : Bool}:
  +oks = List.append(&2, G.PDUSessionResourceSetupItemSURes, opre, G.PDUSessionResourceSetupItemSURes{psi, transfer, x} <> opost)
  +seq = S.State.pfcp_seq(st)
  +seq2 = U32.add(seq, U32.from_nat(List.length(&2, G.PDUSessionResourceSetupItemSURes, oks)))
  +o = Gsm.Gsm.Item.out(Gsm.Gsm.then(Gsm.Gsm.set_ups(st, k, ue, oks, fails, [], seq, None{}), c2 => Gsm.Gsm.faileds(st, k, ue, fails, Gsm.Gsm.ok_psis(oks), seq2, c2)))
  +eo : {Gsm.Gsm.results(st, k, ue, oks, fails) == o : N.GOut()} = (%Equal.sym(Maybe<&2, Sec.Nas.Ctx>, S.Phase.ctx(S.Ue.phase(ue)), None{}, ecx) : {Gsm.Gsm.under_ctx(k, ue, c => Gsm.Gsm.then(Gsm.Gsm.set_ups(st, k, ue, oks, fails, [], seq, c), c2 => Gsm.Gsm.faileds(st, k, ue, fails, Gsm.Gsm.ok_psis(oks), seq2, c2)), _) == o : N.GOut()}; {==})
  +hm = PW.It.then(o2 => {Ob.mono(N.Out.tx(o2)) == True{} : Bool}, Om.join(), Gsm.Gsm.set_ups(st, k, ue, oks, fails, [], seq, None{}), c2 => Gsm.Gsm.faileds(st, k, ue, fails, Gsm.Gsm.ok_psis(oks), seq2, c2), Om.set_ups(st, k, ue, oks, fails, [], seq, None{}), +c2 => Om.faileds(st, k, ue, fails, Gsm.Gsm.ok_psis(oks), seq2, c2))
  +hh = Oh.results(st, k, ue, opre, psi, transfer, x, opost, fails, seq, seq2, skey, s, guard, pti, es, en, eh, et, Gsm.Gsm.named_failed(psi, fails), {==})
  (%Equal.sym(N.GOut(), Gsm.Gsm.results(st, k, ue, oks, fails), o, eo) : {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, _)))), S.Session.psi(s)) == True{} : Bool}; Ob.step(st, o, k, S.Session.psi(s), hm, hh, Ob.due_of(st, k, ue, ctx, eg, ecx, enx)))

# A step that is an outcome's step.
def Ob.by(+r: N.Step(), +st: S.State, +o: N.GOut(), +k: U32, +psi: U32, +eq: {r == N.Step.of(st, o) : N.Step()}, +h: {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, o)))), psi) == True{} : Bool}) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(r))), psi) == True{} : Bool}:
  (%Equal.sym(N.Step(), r, N.Step.of(st, o), eq) : {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(_))), psi) == True{} : Bool}; h)
