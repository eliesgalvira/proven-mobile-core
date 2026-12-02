import Base
import ../bytes.bend as B
import ../table.bend as Tb
import ../state.bend as S
import ../frame.bend as F
import ../step.bend as K
import ../amf/ngap.bend as N
import ../nas/security.bend as Sec
import ../amf/route.bend as R
import ../amf/handover.bend as Ho
import ../smf/gsm.bend as Gsm
import ../smf/n4.bend as Up
import ../pfcp.bend as Pf
import ../tlv.bend as T
import ../ausf.bend as Au
import ../LAWS.bend as L
import ./lib.bend as P
import ./walk.bend as PW
import ./takeover.bend as PT
import ./liveness.bend as PL
import ./fresh.bend as PF
import ./write.bend as PWr
import ./kernel.bend as PK
import ./handover.bend as PH
import ./owed.bend as POw

# The row a step leaves under a key
# ---------------------------------
# Where no two contexts share a key, a transaction is followed for one key k,
# from the row m0 k held before the step. Until a row is written under k it
# holds m0, releases owed added (Ro.Grown), or is gone, evicted; the write
# under k, the only one (PF.Fs.apart), leaves a row judged against m0 and the
# step's messages to k (PWr.Wr.ok), which a release owed after keeps so. A
# transaction that never writes k sends k no message (PF.Fs.sends). So every
# law of one context over any step reads it off Ro.step: what its messages
# are sealed under, the releases it owes, what goes to it while it waits.

# The rows of a table without two under one key
# ---------------------------------------------

def Ro.vacant_if(+k: U32, +u0: S.Ue, +more: Tb.Table(S.Ue), +hc: {S.Ues.clear(k, u0, more) == True{} : Bool}, +m: Maybe<&2, S.Ue>, +em: {Tb.Table.get(S.Ue, k, more) == m : Maybe<&2, S.Ue>}) -> {m == None{} : Maybe<&2, S.Ue>}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      +e = P.Bool.or_false_l(U32.is_eq(k, k), S.Ue.conflicts(u0, u), PT.Uniq.clear_get(k, u0, more, k, u, hc, em))
      Empty.absurd({Some{u} == None{} : Maybe<&2, S.Ue>}, P.Refute.true_false(Equal.trans(Bool, True{}, U32.is_eq(k, k), False{}, Equal.sym(Bool, U32.is_eq(k, k), True{}, P.U32.is_eq_refl(k)), e)))

# No row clear of one under k is under k.
def Ro.vacant(+k: U32, +u0: S.Ue, +more: Tb.Table(S.Ue), +hc: {S.Ues.clear(k, u0, more) == True{} : Bool}) -> {Tb.Table.get(S.Ue, k, more) == None{} : Maybe<&2, S.Ue>}:
  Ro.vacant_if(k, u0, more, hc, Tb.Table.get(S.Ue, k, more), {==})

# m2 is gone, or m.
def Ro.Or(+m2: Maybe<&2, S.Ue>, +m: Maybe<&2, S.Ue>) -> Data:
  Either<&2, &2, {m2 == None{} : Maybe<&2, S.Ue>}, {m2 == m : Maybe<&2, S.Ue>}>

def Ro.or_none(+m2: Maybe<&2, S.Ue>, +m: Maybe<&2, S.Ue>, +em: {m == None{} : Maybe<&2, S.Ue>}, +h: Ro.Or(m2, m)) -> {m2 == None{} : Maybe<&2, S.Ue>}:
  match h:
    case Inl{+e}:
      e
    case Inr{+e}:
      Equal.trans(Maybe<&2, S.Ue>, m2, m, None{}, e, em)

def Ro.sift_if(+s: S.Sieve, +k: U32, +k0: U32, +u0: S.Ue, +more: Tb.Table(S.Ue), +hc: {S.Ues.clear(k0, u0, more) == True{} : Bool}, +b: Bool, +eb: {U32.is_eq(k0, k) == b : Bool}, +c: Bool, +ih: Ro.Or(Tb.Table.get(S.Ue, k, S.Ues.sift(s, more)), Tb.Table.get(S.Ue, k, more))) -> Ro.Or(Tb.Table.get(S.Ue, k, Tb.Table.keep(S.Ue, k0, u0, S.Ues.sift(s, more), c)), Tb.Table.hit(S.Ue, u0, Tb.Table.get(S.Ue, k, more), b)):
  match b c:
    case True{} True{}:
      (%Equal.sym(Bool, U32.is_eq(k0, k), True{}, eb) : Ro.Or(Tb.Table.hit(S.Ue, u0, Tb.Table.get(S.Ue, k, S.Ues.sift(s, more)), _), Some{u0}); Inr{{==}})
    case False{} True{}:
      (%Equal.sym(Bool, U32.is_eq(k0, k), False{}, eb) : Ro.Or(Tb.Table.hit(S.Ue, u0, Tb.Table.get(S.Ue, k, S.Ues.sift(s, more)), _), Tb.Table.get(S.Ue, k, more)); ih)
    case True{} False{}:
      +ek = P.U32.eq_of_is_eq(k0, k, eb)
      +ev : {Tb.Table.get(S.Ue, k, more) == None{} : Maybe<&2, S.Ue>} = (%ek : {Tb.Table.get(S.Ue, _, more) == None{} : Maybe<&2, S.Ue>}; Ro.vacant(k0, u0, more, hc))
      Inl{Ro.or_none(Tb.Table.get(S.Ue, k, S.Ues.sift(s, more)), Tb.Table.get(S.Ue, k, more), ev, ih)}
    case False{} False{}:
      ih

# A sieve keeps the row under k, or none is left there.
def Ro.sift(+s: S.Sieve, +k: U32, ues: Tb.Table(S.Ue), +eu: {S.Ues.unique(ues) == True{} : Bool}) -> Ro.Or(Tb.Table.get(S.Ue, k, S.Ues.sift(s, ues)), Tb.Table.get(S.Ue, k, ues)):
  match ues:
    case Nil{}:
      Inr{{==}}
    case (+k0, +u0) <> +more:
      Ro.sift_if(s, k, k0, u0, more, P.Bool.and_true_l(S.Ues.clear(k0, u0, more), S.Ues.unique(more), eu), U32.is_eq(k0, k), {==}, S.Sieve.keeps(s, k0, u0), Ro.sift(s, k, more, P.Bool.and_true_r(S.Ues.clear(k0, u0, more), S.Ues.unique(more), eu)))

# The row under k after one under key is rephased in place.
def Ro.re(m: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +b: Bool) -> Maybe<&2, S.Ue>:
  match m:
    case None{}:
      None{}
    case Some{+u}:
      Some{S.Ue.rephase_if(u, p, sent, b)}

def Ro.rephase_row(+k: U32, +key: U32, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +k0: U32, +u0: S.Ue, +more: Tb.Table(S.Ue), +c: Bool, +ec: {U32.is_eq(k0, k) == c : Bool}, ih: {Tb.Table.get(S.Ue, k, S.Ues.rephase(key, p, sent, more)) == Ro.re(Tb.Table.get(S.Ue, k, more), p, sent, U32.is_eq(k, key)) : Maybe<&2, S.Ue>}) -> {Tb.Table.hit(S.Ue, S.Ue.rephase_if(u0, p, sent, U32.is_eq(k0, key)), Tb.Table.get(S.Ue, k, S.Ues.rephase(key, p, sent, more)), c) == Ro.re(Tb.Table.hit(S.Ue, u0, Tb.Table.get(S.Ue, k, more), c), p, sent, U32.is_eq(k, key)) : Maybe<&2, S.Ue>}:
  match c:
    case True{}:
      (%Equal.sym(U32, k0, k, P.U32.eq_of_is_eq(k0, k, ec)) : {Some{S.Ue.rephase_if(u0, p, sent, U32.is_eq(_, key))} == Some{S.Ue.rephase_if(u0, p, sent, U32.is_eq(k, key))} : Maybe<&2, S.Ue>}; {==})
    case False{}:
      ih

def Ro.rephase(+k: U32, +key: U32, +p: S.Phase, +sent: Maybe<&2, S.Sent>, ues: Tb.Table(S.Ue)) -> {Tb.Table.get(S.Ue, k, S.Ues.rephase(key, p, sent, ues)) == Ro.re(Tb.Table.get(S.Ue, k, ues), p, sent, U32.is_eq(k, key)) : Maybe<&2, S.Ue>}:
  match ues:
    case Nil{}:
      {==}
    case (+k0, +u0) <> +more:
      Ro.rephase_row(k, key, p, sent, k0, u0, more, U32.is_eq(k0, k), {==}, Ro.rephase(k, key, p, sent, more))

def Ro.unique(+tx: S.Tx, +ues: Tb.Table(S.Ue), +eu: {S.Ues.unique(ues) == True{} : Bool}) -> {S.Ues.unique(PT.Tk.ues(tx, ues)) == True{} : Bool}:
  match tx:
    case S.Put{+key, +ue}:
      P.Bool.and_intro(S.Ues.clear(key, ue, S.Ues.sift(S.Clear{key, ue}, ues)), S.Ues.unique(S.Ues.sift(S.Clear{key, ue}, ues)), PK.Clear.own(key, ue, ues), PK.Unique.sift(S.Clear{key, ue}, ues, eu))
    case S.Rephase{+key, +p, +sent}:
      Equal.trans(Bool, S.Ues.unique(S.Ues.rephase(key, p, sent, ues)), S.Ues.unique(ues), True{}, PK.Unique.rephase(key, p, sent, ues), eu)
    case S.Owe{+key, +psi}:
      Equal.trans(Bool, S.Ues.unique(S.Ues.owe(key, psi, ues)), S.Ues.unique(ues), True{}, PT.Owe.unique(key, psi, ues), eu)
    case S.Del{+key}:
      PK.Unique.sift(S.Except{key}, ues, eu)
    case S.Both{+a, +c}:
      Ro.unique(c, PT.Tk.ues(a, ues), Ro.unique(a, ues, eu))
    case S.Keep{}:
      eu
    case S.PutSession{key, s}:
      eu
    case S.Revar{key, v}:
      eu
    case S.DelSession{key}:
      eu
    case S.Subs{subs}:
      eu
    case S.SetLink{link}:
      eu
    case S.BumpUe{bk}:
      eu
    case S.BumpSeq{n}:
      eu

# The keys the law's last case asks for
# -------------------------------------

def Ro.keys0() -> Sec.Nas.Keys:
  Sec.Keys{[], [], Sec.Nea0{}, Sec.Nia2{}, 0}

def Ro.nil_wit(+b: Maybe<&2, Sec.Nas.Ctx>) -> N.Fresh.Left(b, []):
  match b:
    case None{}:
      (Ro.keys0(), {==})
    case Some{Sec.Ctx{kb, db, ub}}:
      {==}

def Ro.at_present(m: Maybe<&2, Sec.Nas.Count>, +d: Sec.Nas.Count, +h: {N.Fresh.at(m, d) == True{} : Bool}) -> {Tb.Table.present(Sec.Nas.Count, m) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({Tb.Table.present(Sec.Nas.Count, None{}) == True{} : Bool}, P.Refute.bool(h))
    case Some{c}:
      {==}

def Ro.from_wit(+b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.from(b, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match b:
    case None{}:
      Empty.absurd(N.Fresh.Left(None{}, msgs), P.Refute.bool(h))
    case Some{Sec.Ctx{kb, db, ub}}:
      h

def Ro.gone_wit(+b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.gone(b, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match msgs:
    case Nil{}:
      Ro.nil_wit(b)
    case +m <> +more:
      Ro.from_wit(b, m <> more, h)

def Ro.into_wit(+b: Maybe<&2, Sec.Nas.Ctx>, +ka: Sec.Nas.Keys, +da: Sec.Nas.Count, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.into(b, ka, da, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match b:
    case None{}:
      (ka, Ro.at_present(N.Fresh.run(msgs, ka, Sec.Nas.Count.zero()), da, h))
    case Some{Sec.Ctx{+kb, +db, ub}}:
      Ro.at_present(N.Fresh.run(msgs, kb, db), da, P.Bool.and_true_r(Sec.Nas.Keys.same(kb, ka), N.Fresh.at(N.Fresh.run(msgs, kb, db), da), h))

# A renewal's case retires a context.
def Ro.renews_present(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +ka: Sec.Nas.Keys, +da: Sec.Nas.Count, +ua: Maybe<&2, Sec.Nas.Count>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.renews(Some{Sec.Ctx{ka, da, ua}}, b, rb, r, msgs) == True{} : Bool}) -> {Tb.Table.present(Sec.Nas.Ctx, r) == True{} : Bool}:
  match b rb r:
    case Some{Sec.Ctx{kb, db, ub}} None{} Some{c}:
      {==}
    case Some{Sec.Ctx{kb, db, ub}} None{} None{}:
      Empty.absurd({Tb.Table.present(Sec.Nas.Ctx, None{}) == True{} : Bool}, P.Refute.bool(h))
    case Some{Sec.Ctx{kb, db, ub}} Some{x} Some{c}:
      {==}
    case Some{Sec.Ctx{kb, db, ub}} Some{x} None{}:
      Empty.absurd({Tb.Table.present(Sec.Nas.Ctx, None{}) == True{} : Bool}, P.Refute.bool(h))
    case None{} y Some{c}:
      {==}
    case None{} y None{}:
      Empty.absurd({Tb.Table.present(Sec.Nas.Ctx, None{}) == True{} : Bool}, P.Refute.bool(h))

# Not a renewal's row: the messages are sealed in turn from what k held.
def Ro.or_left(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +ka: Sec.Nas.Keys, +da: Sec.Nas.Count, +ua: Maybe<&2, Sec.Nas.Count>, +msgs: List<&2, B.Bytes()>, +er: {Tb.Table.present(Sec.Nas.Ctx, r) == False{} : Bool}, +x: Bool, +ex: {N.Fresh.into(b, ka, da, msgs) == x : Bool}, +h: {Bool.or(x, N.Fresh.renews(Some{Sec.Ctx{ka, da, ua}}, b, rb, r, msgs)) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match x:
    case True{}:
      Ro.into_wit(b, ka, da, msgs, ex)
    case False{}:
      P.Bool.contra(N.Fresh.Left(b, msgs), Tb.Table.present(Sec.Nas.Ctx, r), Ro.renews_present(b, rb, r, ka, da, ua, msgs, h), er)

def Ro.okay_left(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +c: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +er: {Tb.Table.present(Sec.Nas.Ctx, r) == False{} : Bool}, +h: {N.Fresh.okay(b, rb, c, r, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match c:
    case Some{Sec.Ctx{+ka, +da, +ua}}:
      Ro.or_left(b, rb, r, ka, da, ua, msgs, er, N.Fresh.into(b, ka, da, msgs), {==}, h)
    case None{}:
      Ro.gone_wit(b, msgs, PF.Fs.or_got(N.Fresh.gone(b, msgs), h))

# What the row under k is, as the transaction runs
# ------------------------------------------------

# What a step leaves under k: no row, the messages sealed in turn from what k
# held, or a row judged.
def Ro.Fin(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>) -> Data:
  match m:
    case None{}:
      N.Fresh.Left(S.Ue.nas(m0), msgs)
    case Some{u}:
      {PWr.Wr.ok(m0, Some{u}, msgs) == True{} : Bool}

# A row that may go.
def Ro.Loose(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>) -> Data:
  Sigma<&2, &2, N.Fresh.Left(S.Ue.nas(m0), msgs), _ => Ro.Fin(m0, m, msgs)>

# u0 with releases owed, the last one first.
def Ro.grow(+u0: S.Ue, xs: List<&2, U32>) -> S.Ue:
  match xs:
    case Nil{}:
      u0
    case +x <> more:
      +u = Ro.grow(u0, more)
      S.Ue.with_phase(u, S.Phase.owe(S.Ue.phase(u), x))

def Ro.Grown(m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>) -> Data:
  match m0 m:
    case None{} None{}:
      Unit
    case Some{+u0} Some{+u}:
      Sigma<&2, &2, List<&2, U32>, xs => {u == Ro.grow(u0, xs) : S.Ue}>
    case _ _:
      Empty

# No row written yet; one written under another key, which may have taken
# k's; k's written; k's written by a renewal, after which none is.
type Ro.Mode is Data:
  Unwritten{}
  Elsewhere{}
  Written{}
  Renewed{}

def Ro.Now(m: Ro.Mode, +m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>) -> Data:
  match m:
    case Unwritten{}:
      Ro.Grown(m0, mk)
    case Elsewhere{}:
      Either<&2, &2, {mk == None{} : Maybe<&2, S.Ue>}, Ro.Grown(m0, mk)>
    case Written{}:
      Ro.Loose(m0, mk, msgs)
    case Renewed{}:
      Ro.Fin(m0, mk, msgs)

def Ro.here(ret: Bool) -> Ro.Mode:
  match ret:
    case True{}:
      Renewed{}
    case False{}:
      Written{}

def Ro.there(m: Ro.Mode) -> Ro.Mode:
  match m:
    case Unwritten{}:
      Elsewhere{}
    case other:
      other

def Ro.next(here: Bool, ret: Bool, m: Ro.Mode) -> Ro.Mode:
  match here:
    case True{}:
      Ro.here(ret)
    case False{}:
      Ro.there(m)

def Ro.mode(+k: U32, tx: S.Tx, m: Ro.Mode) -> Ro.Mode:
  match tx:
    case S.Put{key, ue}:
      Ro.next(U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(ue))), m)
    case S.Rephase{key, p, +sent}:
      Ro.next(U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), m)
    case S.Del{key}:
      Ro.next(U32.is_eq(key, k), False{}, m)
    case S.Both{a, c}:
      Ro.mode(k, c, Ro.mode(k, a, m))
    case _:
      m

# What the transaction may still write.
def Ro.may(m: Ro.Mode, +k: U32, +tx: S.Tx) -> Bool:
  match m:
    case Unwritten{}:
      True{}
    case Elsewhere{}:
      Bool.not(PF.Fs.renews(tx))
    case Written{}:
      Bool.and(Bool.not(PF.Fs.renews(tx)), Bool.not(PF.Fs.writes(k, tx)))
    case Renewed{}:
      PF.Fs.tmute(tx)

def Ro.mute_renews(+tx: S.Tx, +h: {PF.Fs.tmute(tx) == True{} : Bool}) -> {PF.Fs.renews(tx) == False{} : Bool}:
  match tx:
    case S.Put{key, ue}:
      Empty.absurd({PF.Fs.renews(S.Put{key, ue}) == False{} : Bool}, P.Refute.bool(h))
    case S.Rephase{key, p, +sent}:
      Empty.absurd({PF.Fs.renews(S.Rephase{key, p, sent}) == False{} : Bool}, P.Refute.bool(h))
    case S.Both{+a, +c}:
      P.Bool.or_false(PF.Fs.renews(a), PF.Fs.renews(c), Ro.mute_renews(a, P.Bool.and_true_l(PF.Fs.tmute(a), PF.Fs.tmute(c), h)), Ro.mute_renews(c, P.Bool.and_true_r(PF.Fs.tmute(a), PF.Fs.tmute(c), h)))
    case S.Del{key}:
      {==}
    case S.Keep{}:
      {==}
    case S.Owe{key, psi}:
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

def Ro.mute_writes(+k: U32, +tx: S.Tx, +h: {PF.Fs.tmute(tx) == True{} : Bool}) -> {PF.Fs.writes(k, tx) == False{} : Bool}:
  match tx:
    case S.Put{key, ue}:
      Empty.absurd({PF.Fs.writes(k, S.Put{key, ue}) == False{} : Bool}, P.Refute.bool(h))
    case S.Rephase{key, p, +sent}:
      Empty.absurd({PF.Fs.writes(k, S.Rephase{key, p, sent}) == False{} : Bool}, P.Refute.bool(h))
    case S.Del{key}:
      Empty.absurd({PF.Fs.writes(k, S.Del{key}) == False{} : Bool}, P.Refute.bool(h))
    case S.Both{+a, +c}:
      P.Bool.or_false(PF.Fs.writes(k, a), PF.Fs.writes(k, c), Ro.mute_writes(k, a, P.Bool.and_true_l(PF.Fs.tmute(a), PF.Fs.tmute(c), h)), Ro.mute_writes(k, c, P.Bool.and_true_r(PF.Fs.tmute(a), PF.Fs.tmute(c), h)))
    case S.Keep{}:
      {==}
    case S.Owe{key, psi}:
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

def Ro.mute_mode(+k: U32, +tx: S.Tx, +m: Ro.Mode, +h: {PF.Fs.tmute(tx) == True{} : Bool}) -> {Ro.mode(k, tx, m) == m : Ro.Mode}:
  match tx:
    case S.Put{key, ue}:
      Empty.absurd({Ro.mode(k, S.Put{key, ue}, m) == m : Ro.Mode}, P.Refute.bool(h))
    case S.Rephase{key, p, +sent}:
      Empty.absurd({Ro.mode(k, S.Rephase{key, p, sent}, m) == m : Ro.Mode}, P.Refute.bool(h))
    case S.Del{key}:
      Empty.absurd({Ro.mode(k, S.Del{key}, m) == m : Ro.Mode}, P.Refute.bool(h))
    case S.Both{+a, +c}:
      Equal.trans(Ro.Mode, Ro.mode(k, c, Ro.mode(k, a, m)), Ro.mode(k, a, m), m, Ro.mute_mode(k, c, Ro.mode(k, a, m), P.Bool.and_true_r(PF.Fs.tmute(a), PF.Fs.tmute(c), h)), Ro.mute_mode(k, a, m, P.Bool.and_true_l(PF.Fs.tmute(a), PF.Fs.tmute(c), h)))
    case S.Keep{}:
      {==}
    case S.Owe{key, psi}:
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

def Ro.may_mute(m: Ro.Mode, +k: U32, +tx: S.Tx, +h: {PF.Fs.tmute(tx) == True{} : Bool}) -> {Ro.may(m, k, tx) == True{} : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      P.Bool.not_false(PF.Fs.renews(tx), Ro.mute_renews(tx, h))
    case Written{}:
      P.Bool.and_intro(Bool.not(PF.Fs.renews(tx)), Bool.not(PF.Fs.writes(k, tx)), P.Bool.not_false(PF.Fs.renews(tx), Ro.mute_renews(tx, h)), P.Bool.not_false(PF.Fs.writes(k, tx), Ro.mute_writes(k, tx, h)))
    case Renewed{}:
      h

def Ro.not_l(+a: Bool, +b: Bool, +h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  P.Bool.not_false(a, P.Bool.or_false_l(a, b, P.Bool.not_true(Bool.or(a, b), h)))

def Ro.not_r(+a: Bool, +b: Bool, +h: {Bool.not(Bool.or(a, b)) == True{} : Bool}) -> {Bool.not(b) == True{} : Bool}:
  P.Bool.not_false(b, P.Bool.or_false_r(a, b, P.Bool.not_true(Bool.or(a, b), h)))

def Ro.may_l(m: Ro.Mode, +k: U32, +a: S.Tx, +c: S.Tx, +h: {Ro.may(m, k, S.Both{a, c}) == True{} : Bool}) -> {Ro.may(m, k, a) == True{} : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      Ro.not_l(PF.Fs.renews(a), PF.Fs.renews(c), h)
    case Written{}:
      +r = Bool.not(Bool.or(PF.Fs.renews(a), PF.Fs.renews(c)))
      +w = Bool.not(Bool.or(PF.Fs.writes(k, a), PF.Fs.writes(k, c)))
      P.Bool.and_intro(Bool.not(PF.Fs.renews(a)), Bool.not(PF.Fs.writes(k, a)), Ro.not_l(PF.Fs.renews(a), PF.Fs.renews(c), P.Bool.and_true_l(r, w, h)), Ro.not_l(PF.Fs.writes(k, a), PF.Fs.writes(k, c), P.Bool.and_true_r(r, w, h)))
    case Renewed{}:
      P.Bool.and_true_l(PF.Fs.tmute(a), PF.Fs.tmute(c), h)

def Ro.may_r(m: Ro.Mode, +k: U32, +a: S.Tx, +c: S.Tx, +h: {Ro.may(m, k, S.Both{a, c}) == True{} : Bool}) -> {Ro.may(m, k, c) == True{} : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      Ro.not_r(PF.Fs.renews(a), PF.Fs.renews(c), h)
    case Written{}:
      +r = Bool.not(Bool.or(PF.Fs.renews(a), PF.Fs.renews(c)))
      +w = Bool.not(Bool.or(PF.Fs.writes(k, a), PF.Fs.writes(k, c)))
      P.Bool.and_intro(Bool.not(PF.Fs.renews(c)), Bool.not(PF.Fs.writes(k, c)), Ro.not_r(PF.Fs.renews(a), PF.Fs.renews(c), P.Bool.and_true_l(r, w, h)), Ro.not_r(PF.Fs.writes(k, a), PF.Fs.writes(k, c), P.Bool.and_true_r(r, w, h)))
    case Renewed{}:
      P.Bool.and_true_r(PF.Fs.tmute(a), PF.Fs.tmute(c), h)

# After a transaction that renews nothing: k is written only if it was or the
# transaction writes it, and by a renewal only if it was.
def Ro.done(m: Ro.Mode) -> Bool:
  match m:
    case Written{}:
      True{}
    case _:
      False{}

def Ro.last(m: Ro.Mode) -> Bool:
  match m:
    case Renewed{}:
      True{}
    case _:
      False{}

def Ro.there_done(m: Ro.Mode) -> {Ro.done(Ro.there(m)) == Ro.done(m) : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      {==}
    case Written{}:
      {==}
    case Renewed{}:
      {==}

def Ro.there_last(m: Ro.Mode) -> {Ro.last(Ro.there(m)) == Ro.last(m) : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      {==}
    case Written{}:
      {==}
    case Renewed{}:
      {==}

def Ro.done_next(+m: Ro.Mode, +b: Bool, +r: Bool, +h: {Ro.done(Ro.next(b, r, m)) == True{} : Bool}) -> {Bool.or(Ro.done(m), b) == True{} : Bool}:
  match b:
    case True{}:
      P.Bool.or_r(Ro.done(m), True{}, {==})
    case False{}:
      P.Bool.or_l(Ro.done(m), False{}, Equal.trans(Bool, Ro.done(m), Ro.done(Ro.there(m)), True{}, Equal.sym(Bool, Ro.done(Ro.there(m)), Ro.done(m), Ro.there_done(m)), h))

def Ro.last_next(+m: Ro.Mode, +b: Bool, +r: Bool, +er: {r == False{} : Bool}, +h: {Ro.last(Ro.next(b, r, m)) == True{} : Bool}) -> {Ro.last(m) == True{} : Bool}:
  match b r:
    case True{} True{}:
      Empty.absurd({Ro.last(m) == True{} : Bool}, P.Refute.true_false(er))
    case True{} False{}:
      Empty.absurd({Ro.last(m) == True{} : Bool}, P.Refute.bool(h))
    case False{} _:
      Equal.trans(Bool, Ro.last(m), Ro.last(Ro.there(m)), True{}, Equal.sym(Bool, Ro.last(Ro.there(m)), Ro.last(m), Ro.there_last(m)), h)

def Ro.or_done(+d: Bool, +wa: Bool, +wc: Bool, +d1: Bool, +h: {Bool.or(d1, wc) == True{} : Bool}, f: {d1 == True{} : Bool} -> {Bool.or(d, wa) == True{} : Bool}) -> {Bool.or(d, Bool.or(wa, wc)) == True{} : Bool}:
  match d1:
    case True{}:
      P.Bool.or_mono(d, wa, Bool.or(wa, wc), f({==}), e => P.Bool.or_l(wa, wc, e))
    case False{}:
      P.Bool.or_r(d, Bool.or(wa, wc), P.Bool.or_r(wa, wc, h))

def Ro.done_tx(+k: U32, +tx: S.Tx, +m: Ro.Mode, +h: {Ro.done(Ro.mode(k, tx, m)) == True{} : Bool}) -> {Bool.or(Ro.done(m), PF.Fs.writes(k, tx)) == True{} : Bool}:
  match tx:
    case S.Put{+key, +ue}:
      Ro.done_next(m, U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(ue))), h)
    case S.Rephase{+key, +p, +sent}:
      Ro.done_next(m, U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), h)
    case S.Del{+key}:
      Ro.done_next(m, U32.is_eq(key, k), False{}, h)
    case S.Both{+a, +c}:
      +m1 = Ro.mode(k, a, m)
      +wa = PF.Fs.writes(k, a)
      +wc = PF.Fs.writes(k, c)
      Ro.or_done(Ro.done(m), wa, wc, Ro.done(m1), Ro.done_tx(k, c, m1, h), e => Ro.done_tx(k, a, m, e))
    case S.Keep{}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.Owe{key, psi}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.PutSession{key, s}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.Revar{key, v}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.DelSession{key}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.Subs{subs}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.SetLink{link}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.BumpUe{bk}:
      P.Bool.or_l(Ro.done(m), False{}, h)
    case S.BumpSeq{n}:
      P.Bool.or_l(Ro.done(m), False{}, h)

def Ro.last_tx(+k: U32, +tx: S.Tx, +m: Ro.Mode, +hr: {PF.Fs.renews(tx) == False{} : Bool}, +h: {Ro.last(Ro.mode(k, tx, m)) == True{} : Bool}) -> {Ro.last(m) == True{} : Bool}:
  match tx:
    case S.Put{+key, +ue}:
      Ro.last_next(m, U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(ue))), hr, h)
    case S.Rephase{+key, +p, +sent}:
      Ro.last_next(m, U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), hr, h)
    case S.Del{+key}:
      Ro.last_next(m, U32.is_eq(key, k), False{}, {==}, h)
    case S.Both{+a, +c}:
      Ro.last_tx(k, a, m, P.Bool.or_false_l(PF.Fs.renews(a), PF.Fs.renews(c), hr), Ro.last_tx(k, c, Ro.mode(k, a, m), P.Bool.or_false_r(PF.Fs.renews(a), PF.Fs.renews(c), hr), h))
    case S.Keep{}:
      h
    case S.Owe{key, psi}:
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

def Ro.off_or(+k: U32, +x: S.Tx, +y: S.Tx, +b: S.Tx, +w: Bool, +ew: {PF.Fs.writes(k, x) == w : Bool}, +h: {Bool.or(w, PF.Fs.writes(k, y)) == True{} : Bool}, f: {PF.Fs.writes(k, x) == True{} : Bool} -> {PF.Fs.writes(k, b) == False{} : Bool}, g: {PF.Fs.writes(k, y) == True{} : Bool} -> {PF.Fs.writes(k, b) == False{} : Bool}) -> {PF.Fs.writes(k, b) == False{} : Bool}:
  match w:
    case True{}:
      f(ew)
    case False{}:
      g(h)

# A key a writes, b does not, where no key is written by both.
def Ro.off_at(+k: U32, +a: S.Tx, +b: S.Tx, +ho: {PF.Fs.off(a, b) == True{} : Bool}, +hw: {PF.Fs.writes(k, a) == True{} : Bool}) -> {PF.Fs.writes(k, b) == False{} : Bool}:
  match a:
    case S.Put{+key, ue}:
      (%P.U32.eq_of_is_eq(key, k, hw) : {PF.Fs.writes(_, b) == False{} : Bool}; P.Bool.not_true(PF.Fs.writes(key, b), ho))
    case S.Rephase{+key, p, +sent}:
      (%P.U32.eq_of_is_eq(key, k, hw) : {PF.Fs.writes(_, b) == False{} : Bool}; P.Bool.not_true(PF.Fs.writes(key, b), ho))
    case S.Del{+key}:
      (%P.U32.eq_of_is_eq(key, k, hw) : {PF.Fs.writes(_, b) == False{} : Bool}; P.Bool.not_true(PF.Fs.writes(key, b), ho))
    case S.Both{+x, +y}:
      Ro.off_or(k, x, y, b, PF.Fs.writes(k, x), {==}, hw, e => Ro.off_at(k, x, b, P.Bool.and_true_l(PF.Fs.off(x, b), PF.Fs.off(y, b), ho), e), e => Ro.off_at(k, y, b, P.Bool.and_true_r(PF.Fs.off(x, b), PF.Fs.off(y, b), ho), e))
    case S.Keep{}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.Owe{key, psi}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.PutSession{key, s}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.Revar{key, v}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.DelSession{key}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.Subs{subs}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.SetLink{link}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.BumpUe{bk}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))
    case S.BumpSeq{n}:
      Empty.absurd({PF.Fs.writes(k, b) == False{} : Bool}, P.Refute.bool(hw))

def Ro.may_done(m: Ro.Mode, +k: U32, +a: S.Tx, +c: S.Tx, +hm: {Ro.may(m, k, S.Both{a, c}) == True{} : Bool}, +hd: {Bool.or(Ro.done(m), PF.Fs.writes(k, a)) == True{} : Bool}, +ho: {PF.Fs.off(a, c) == True{} : Bool}) -> {PF.Fs.writes(k, c) == False{} : Bool}:
  match m:
    case Written{}:
      P.Bool.not_true(PF.Fs.writes(k, c), P.Bool.and_true_r(Bool.not(PF.Fs.renews(c)), Bool.not(PF.Fs.writes(k, c)), Ro.may_r(Written{}, k, a, c, hm)))
    case Unwritten{}:
      Ro.off_at(k, a, c, ho, hd)
    case Elsewhere{}:
      Ro.off_at(k, a, c, ho, hd)
    case Renewed{}:
      Ro.off_at(k, a, c, ho, hd)

def Ro.may_last(m: Ro.Mode, +k: U32, +a: S.Tx, +c: S.Tx, +hm: {Ro.may(m, k, S.Both{a, c}) == True{} : Bool}, +hl: {Ro.last(m) == True{} : Bool}) -> {PF.Fs.tmute(c) == True{} : Bool}:
  match m:
    case Renewed{}:
      P.Bool.and_true_r(PF.Fs.tmute(a), PF.Fs.tmute(c), hm)
    case Unwritten{}:
      Empty.absurd({PF.Fs.tmute(c) == True{} : Bool}, P.Refute.bool(hl))
    case Elsewhere{}:
      Empty.absurd({PF.Fs.tmute(c) == True{} : Bool}, P.Refute.bool(hl))
    case Written{}:
      Empty.absurd({PF.Fs.tmute(c) == True{} : Bool}, P.Refute.bool(hl))

# The second of two transactions may write what it does, after the first.
def Ro.may_plain(+k: U32, +a: S.Tx, +c: S.Tx, +m0: Ro.Mode, +hm: {Ro.may(m0, k, S.Both{a, c}) == True{} : Bool}, +hn: {Bool.not(Bool.or(PF.Fs.renews(a), PF.Fs.renews(c))) == True{} : Bool}, +ho: {PF.Fs.off(a, c) == True{} : Bool}, +m: Ro.Mode, +em: {Ro.mode(k, a, m0) == m : Ro.Mode}) -> {Ro.may(m, k, c) == True{} : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      Ro.not_r(PF.Fs.renews(a), PF.Fs.renews(c), hn)
    case Written{}:
      +hd = Ro.done_tx(k, a, m0, (%Equal.sym(Ro.Mode, Ro.mode(k, a, m0), Written{}, em) : {Ro.done(_) == True{} : Bool}; {==}))
      P.Bool.and_intro(Bool.not(PF.Fs.renews(c)), Bool.not(PF.Fs.writes(k, c)), Ro.not_r(PF.Fs.renews(a), PF.Fs.renews(c), hn), P.Bool.not_false(PF.Fs.writes(k, c), Ro.may_done(m0, k, a, c, hm, hd, ho)))
    case Renewed{}:
      +hl = Ro.last_tx(k, a, m0, P.Bool.not_true(PF.Fs.renews(a), Ro.not_l(PF.Fs.renews(a), PF.Fs.renews(c), hn)), (%Equal.sym(Ro.Mode, Ro.mode(k, a, m0), Renewed{}, em) : {Ro.last(_) == True{} : Bool}; {==}))
      Ro.may_last(m0, k, a, c, hm, hl)

def Ro.may_if(+k: U32, +a: S.Tx, +c: S.Tx, +m: Ro.Mode, +hm: {Ro.may(m, k, S.Both{a, c}) == True{} : Bool}, +x: Bool, +ex: {PF.Fs.tmute(a) == x : Bool}, +y: Bool, +ey: {PF.Fs.tmute(c) == y : Bool}, +ha: {Bool.or(x, Bool.or(y, Bool.and(Bool.not(Bool.or(PF.Fs.renews(a), PF.Fs.renews(c))), PF.Fs.off(a, c)))) == True{} : Bool}) -> {Ro.may(Ro.mode(k, a, m), k, c) == True{} : Bool}:
  match x y:
    case True{} _:
      (%Equal.sym(Ro.Mode, Ro.mode(k, a, m), m, Ro.mute_mode(k, a, m, ex)) : {Ro.may(_, k, c) == True{} : Bool}; Ro.may_r(m, k, a, c, hm))
    case False{} True{}:
      Ro.may_mute(Ro.mode(k, a, m), k, c, ey)
    case False{} False{}:
      +n = Bool.not(Bool.or(PF.Fs.renews(a), PF.Fs.renews(c)))
      Ro.may_plain(k, a, c, m, hm, P.Bool.and_true_l(n, PF.Fs.off(a, c), ha), P.Bool.and_true_r(n, PF.Fs.off(a, c), ha), Ro.mode(k, a, m), {==})

# A release owed keeps every other field of a row and adds to what it owes.
def Ro.turn_turn(+u: S.Ue, +p: S.Phase, +q: S.Phase, +sent: Maybe<&2, S.Sent>) -> {S.Ue.turned(S.Ue.with_phase(u, p), q, sent) == S.Ue.turned(u, q, sent) : S.Ue}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

def Ro.grow_turn(+u0: S.Ue, xs: List<&2, U32>, +p: S.Phase, +sent: Maybe<&2, S.Sent>) -> {S.Ue.turned(Ro.grow(u0, xs), p, sent) == S.Ue.turned(u0, p, sent) : S.Ue}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      +u = Ro.grow(u0, more)
      Equal.trans(S.Ue, S.Ue.turned(S.Ue.with_phase(u, S.Phase.owe(S.Ue.phase(u), x)), p, sent), S.Ue.turned(u, p, sent), S.Ue.turned(u0, p, sent), Ro.turn_turn(u, S.Phase.owe(S.Ue.phase(u), x), p, sent), Ro.grow_turn(u0, more, p, sent))

def Ro.grow_ok(+u0: S.Ue, xs: List<&2, U32>) -> {PWr.Wr.ok(Some{u0}, Some{Ro.grow(u0, xs)}, []) == True{} : Bool}:
  match xs:
    case Nil{}:
      +b = S.Phase.nas(S.Ue.phase(u0))
      +r = S.Phase.retired(S.Ue.phase(u0))
      PWr.Wr.ok_intro(Some{u0}, u0, [], PF.Fs.okay_of(b, r, b, r, [], PF.Fs.holds_self(b)), PWr.Wr.self(u0))
    case +x <> +more:
      PWr.Wr.owe(Some{u0}, Ro.grow(u0, more), x, [], Ro.grow_ok(u0, more))

def Ro.grown_self(m0: Maybe<&2, S.Ue>) -> Ro.Grown(m0, m0):
  match m0:
    case None{}:
      Unit{}
    case Some{+u}:
      ([], {==})

def Ro.grown_fin(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +g: Ro.Grown(m0, mk)) -> Ro.Fin(m0, mk, []):
  match m0 mk:
    case None{} None{}:
      Ro.nil_wit(None{})
    case None{} Some{u}:
      Empty.absurd(Ro.Fin(None{}, Some{u}, []), g)
    case Some{+u0} None{}:
      Ro.nil_wit(S.Phase.nas(S.Ue.phase(u0)))
    case Some{+u0} Some{+u}:
      match g:
        case (+xs, +e):
          (%Equal.sym(S.Ue, u, Ro.grow(u0, xs), e) : {PWr.Wr.ok(Some{u0}, Some{_}, []) == True{} : Bool}; Ro.grow_ok(u0, xs))

def Ro.grown_owe_at(+u0: S.Ue, +u: S.Ue, +q: U32, +b: Bool, +g: Ro.Grown(Some{u0}, Some{u})) -> Ro.Grown(Some{u0}, Some{S.Ue.owe_if(u, q, b)}):
  match b:
    case True{}:
      match g:
        case (+xs, +e):
          (q <> xs, Equal.cong(S.Ue, S.Ue, z => S.Ue.with_phase(z, S.Phase.owe(S.Ue.phase(z), q)), u, Ro.grow(u0, xs), e))
    case False{}:
      g

def Ro.grown_owe(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +q: U32, +b: Bool, +g: Ro.Grown(m0, mk)) -> Ro.Grown(m0, POw.Ow.at(mk, q, b)):
  match m0 mk:
    case None{} None{}:
      Unit{}
    case None{} Some{u}:
      Empty.absurd(Ro.Grown(None{}, POw.Ow.at(Some{u}, q, b)), g)
    case Some{u0} None{}:
      Empty.absurd(Ro.Grown(Some{u0}, None{}), g)
    case Some{+u0} Some{+u}:
      Ro.grown_owe_at(u0, u, q, b, g)

def Ro.fin_owe_at(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +q: U32, +b: Bool, +msgs: List<&2, B.Bytes()>, +f: {PWr.Wr.ok(m0, Some{u}, msgs) == True{} : Bool}) -> {PWr.Wr.ok(m0, Some{S.Ue.owe_if(u, q, b)}, msgs) == True{} : Bool}:
  match b:
    case True{}:
      PWr.Wr.owe(m0, u, q, msgs, f)
    case False{}:
      f

def Ro.fin_owe(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +q: U32, +b: Bool, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, mk, msgs)) -> Ro.Fin(m0, POw.Ow.at(mk, q, b), msgs):
  match mk:
    case None{}:
      f
    case Some{+u}:
      Ro.fin_owe_at(m0, u, q, b, msgs, f)

def Ro.now_owe(m: Ro.Mode, +m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +q: U32, +b: Bool, +msgs: List<&2, B.Bytes()>, +n: Ro.Now(m, m0, mk, msgs)) -> Ro.Now(m, m0, POw.Ow.at(mk, q, b), msgs):
  match m:
    case Unwritten{}:
      Ro.grown_owe(m0, mk, q, b, n)
    case Elsewhere{}:
      match n:
        case Inl{+e}:
          Inl{(%Equal.sym(Maybe<&2, S.Ue>, mk, None{}, e) : {POw.Ow.at(_, q, b) == None{} : Maybe<&2, S.Ue>}; {==})}
        case Inr{+g}:
          Inr{Ro.grown_owe(m0, mk, q, b, g)}
    case Written{}:
      match n:
        case (+l, +f):
          (l, Ro.fin_owe(m0, mk, q, b, msgs, f))
    case Renewed{}:
      Ro.fin_owe(m0, mk, q, b, msgs, n)

# A write under another key keeps k's row or takes its place, unless it was
# written by a renewal.
def Ro.or_fin(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +mk2: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +h: Ro.Or(mk2, mk), +l: N.Fresh.Left(S.Ue.nas(m0), msgs), +f: Ro.Fin(m0, mk, msgs)) -> Ro.Fin(m0, mk2, msgs):
  match h:
    case Inl{+e}:
      (%Equal.sym(Maybe<&2, S.Ue>, mk2, None{}, e) : Ro.Fin(m0, _, msgs); l)
    case Inr{+e}:
      (%Equal.sym(Maybe<&2, S.Ue>, mk2, mk, e) : Ro.Fin(m0, _, msgs); f)

def Ro.or_grown(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +mk2: Maybe<&2, S.Ue>, +h: Ro.Or(mk2, mk), +g: Ro.Grown(m0, mk)) -> Either<&2, &2, {mk2 == None{} : Maybe<&2, S.Ue>}, Ro.Grown(m0, mk2)>:
  match h:
    case Inl{+e}:
      Inl{e}
    case Inr{+e}:
      Inr{(%Equal.sym(Maybe<&2, S.Ue>, mk2, mk, e) : Ro.Grown(m0, _); g)}

def Ro.elsewhere(m: Ro.Mode, +m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +mk2: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +hl: {Ro.last(m) == False{} : Bool}, +h: Ro.Or(mk2, mk), +n: Ro.Now(m, m0, mk, msgs)) -> Ro.Now(Ro.there(m), m0, mk2, msgs):
  match m:
    case Unwritten{}:
      Ro.or_grown(m0, mk, mk2, h, n)
    case Elsewhere{}:
      match n:
        case Inl{+e}:
          Inl{Ro.or_none(mk2, mk, e, h)}
        case Inr{+g}:
          Ro.or_grown(m0, mk, mk2, h, g)
    case Written{}:
      match n:
        case (+l, +f):
          (l, Ro.or_fin(m0, mk, mk2, msgs, h, l, f))
    case Renewed{}:
      Empty.absurd(Ro.Fin(m0, mk2, msgs), P.Refute.true_false(hl))

# A row put under k.
def Ro.put_here(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {PWr.Wr.ok(m0, Some{u}, msgs) == True{} : Bool}, +r: Bool, +er: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))) == r : Bool}) -> Ro.Now(Ro.here(r), m0, Some{u}, msgs):
  match r:
    case True{}:
      h
    case False{}:
      (Ro.okay_left(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), msgs, er, PWr.Wr.ok_fresh(m0, u, msgs, h)), h)

# The row under k rephased.
def Ro.turn_left(m0: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +msgs: List<&2, B.Bytes()>, +h: {PWr.Wr.ok(m0, PWr.Wr.rephased(m0, p, sent), msgs) == True{} : Bool}, +er: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)) == False{} : Bool}) -> N.Fresh.Left(S.Ue.nas(m0), msgs):
  match m0:
    case None{}:
      Ro.gone_wit(None{}, msgs, h)
    case Some{+u0}:
      +v = S.Ue.turned(u0, p, sent)
      +b = S.Phase.nas(S.Ue.phase(u0))
      Ro.okay_left(b, S.Phase.retired(S.Ue.phase(u0)), S.Phase.nas(S.Ue.phase(v)), S.Phase.retired(S.Ue.phase(v)), msgs, (%Equal.sym(S.Phase, S.Ue.phase(v), p, PWr.Wr.phase_of(u0, p, sent)) : {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(_)) == False{} : Bool}; er), PWr.Wr.ok_fresh(Some{u0}, v, msgs, h))

def Ro.turn_grown(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +msgs: List<&2, B.Bytes()>, +h: {PWr.Wr.ok(m0, PWr.Wr.rephased(m0, p, sent), msgs) == True{} : Bool}, +g: Ro.Grown(m0, mk)) -> Ro.Fin(m0, Ro.re(mk, p, sent, True{}), msgs):
  match m0 mk:
    case None{} None{}:
      Ro.gone_wit(None{}, msgs, h)
    case None{} Some{u}:
      Empty.absurd(Ro.Fin(None{}, Ro.re(Some{u}, p, sent, True{}), msgs), g)
    case Some{u0} None{}:
      Empty.absurd(Ro.Fin(Some{u0}, None{}, msgs), g)
    case Some{+u0} Some{+u}:
      match g:
        case (+xs, +e):
          +et = Equal.trans(S.Ue, S.Ue.turned(u, p, sent), S.Ue.turned(Ro.grow(u0, xs), p, sent), S.Ue.turned(u0, p, sent), Equal.cong(S.Ue, S.Ue, z => S.Ue.turned(z, p, sent), u, Ro.grow(u0, xs), e), Ro.grow_turn(u0, xs, p, sent))
          (%Equal.sym(S.Ue, S.Ue.turned(u, p, sent), S.Ue.turned(u0, p, sent), et) : {PWr.Wr.ok(Some{u0}, Some{_}, msgs) == True{} : Bool}; h)

def Ro.turn_as(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +msgs: List<&2, B.Bytes()>, +h: {PWr.Wr.ok(m0, PWr.Wr.rephased(m0, p, sent), msgs) == True{} : Bool}, +r: Bool, +er: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)) == r : Bool}, +g: Ro.Grown(m0, mk)) -> Ro.Now(Ro.here(r), m0, Ro.re(mk, p, sent, True{}), msgs):
  match r:
    case True{}:
      Ro.turn_grown(m0, mk, p, sent, msgs, h, g)
    case False{}:
      (Ro.turn_left(m0, p, sent, msgs, h, er), Ro.turn_grown(m0, mk, p, sent, msgs, h, g))

# A row may be written under k: none was, and by a renewal only if no row was.
def Ro.free(m: Ro.Mode, +r: Bool) -> Bool:
  match m:
    case Unwritten{}:
      True{}
    case Elsewhere{}:
      Bool.not(r)
    case _:
      False{}

def Ro.turn_none(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +msgs: List<&2, B.Bytes()>, +h: {PWr.Wr.ok(m0, PWr.Wr.rephased(m0, p, sent), msgs) == True{} : Bool}, +r: Bool, +er: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)) == r : Bool}, +hm: {Bool.not(r) == True{} : Bool}, +e: {mk == None{} : Maybe<&2, S.Ue>}) -> Ro.Now(Ro.here(r), m0, Ro.re(mk, p, sent, True{}), msgs):
  match r:
    case True{}:
      Empty.absurd(Ro.Fin(m0, Ro.re(mk, p, sent, True{}), msgs), P.Refute.bool(hm))
    case False{}:
      +l = Ro.turn_left(m0, p, sent, msgs, h, er)
      (%Equal.sym(Maybe<&2, S.Ue>, mk, None{}, e) : Ro.Loose(m0, Ro.re(_, p, sent, True{}), msgs); (l, l))

def Ro.turn_here(m: Ro.Mode, +m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +msgs: List<&2, B.Bytes()>, +h: {PWr.Wr.ok(m0, PWr.Wr.rephased(m0, p, sent), msgs) == True{} : Bool}, +r: Bool, +er: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)) == r : Bool}, +hm: {Ro.free(m, r) == True{} : Bool}, +n: Ro.Now(m, m0, mk, msgs)) -> Ro.Now(Ro.here(r), m0, Ro.re(mk, p, sent, True{}), msgs):
  match m:
    case Unwritten{}:
      Ro.turn_as(m0, mk, p, sent, msgs, h, r, er, n)
    case Elsewhere{}:
      match n:
        case Inl{+e}:
          Ro.turn_none(m0, mk, p, sent, msgs, h, r, er, hm, e)
        case Inr{+g}:
          Ro.turn_as(m0, mk, p, sent, msgs, h, r, er, g)
    case Written{}:
      Empty.absurd(Ro.Now(Ro.here(r), m0, Ro.re(mk, p, sent, True{}), msgs), P.Refute.bool(hm))
    case Renewed{}:
      Empty.absurd(Ro.Now(Ro.here(r), m0, Ro.re(mk, p, sent, True{}), msgs), P.Refute.bool(hm))

# The transaction, in order
# -------------------------

def Ro.not_free(m: Ro.Mode, +k: U32, +tx: S.Tx, +r: Bool, +er: {PF.Fs.renews(tx) == r : Bool}, +hw: {PF.Fs.writes(k, tx) == True{} : Bool}, +ht: {PF.Fs.tmute(tx) == False{} : Bool}, +hm: {Ro.may(m, k, tx) == True{} : Bool}) -> {Ro.free(m, r) == True{} : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      (%er : {Bool.not(_) == True{} : Bool}; hm)
    case Written{}:
      +w = P.Bool.not_true(PF.Fs.writes(k, tx), P.Bool.and_true_r(Bool.not(PF.Fs.renews(tx)), Bool.not(PF.Fs.writes(k, tx)), hm))
      P.Bool.contra({False{} == True{} : Bool}, PF.Fs.writes(k, tx), hw, w)
    case Renewed{}:
      P.Bool.contra({False{} == True{} : Bool}, PF.Fs.tmute(tx), hm, ht)

def Ro.not_last(m: Ro.Mode, +k: U32, +tx: S.Tx, +ht: {PF.Fs.tmute(tx) == False{} : Bool}, +hm: {Ro.may(m, k, tx) == True{} : Bool}) -> {Ro.last(m) == False{} : Bool}:
  match m:
    case Unwritten{}:
      {==}
    case Elsewhere{}:
      {==}
    case Written{}:
      {==}
    case Renewed{}:
      P.Bool.contra({True{} == False{} : Bool}, PF.Fs.tmute(tx), hm, ht)

def Ro.put(+m: Ro.Mode, +m0: Maybe<&2, S.Ue>, +k: U32, +key: U32, +u: S.Ue, +ues: Tb.Table(S.Ue), +msgs: List<&2, B.Bytes()>, +eu: {S.Ues.unique(ues) == True{} : Bool}, +y: Bool, +ey: {U32.is_eq(key, k) == y : Bool}, hs: {y == True{} : Bool} -> {PWr.Wr.ok(m0, Some{u}, msgs) == True{} : Bool}, +hl: {Ro.last(m) == False{} : Bool}, +n: Ro.Now(m, m0, Tb.Table.get(S.Ue, k, ues), msgs)) -> Ro.Now(Ro.next(y, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))), m), m0, Tb.Table.hit(S.Ue, u, Tb.Table.get(S.Ue, k, S.Ues.sift(S.Clear{key, u}, ues)), y), msgs):
  match y:
    case True{}:
      Ro.put_here(m0, u, msgs, hs({==}), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))), {==})
    case False{}:
      Ro.elsewhere(m, m0, Tb.Table.get(S.Ue, k, ues), Tb.Table.get(S.Ue, k, S.Ues.sift(S.Clear{key, u}, ues)), msgs, hl, Ro.sift(S.Clear{key, u}, k, ues, eu), n)

def Ro.re_off(m: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>) -> {Ro.re(m, p, sent, False{}) == m : Maybe<&2, S.Ue>}:
  match m:
    case None{}:
      {==}
    case Some{u}:
      {==}

def Ro.turned(+m: Ro.Mode, +m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +msgs: List<&2, B.Bytes()>, +y: Bool, hs: {y == True{} : Bool} -> {PWr.Wr.ok(m0, PWr.Wr.rephased(m0, p, sent), msgs) == True{} : Bool}, hf: {y == True{} : Bool} -> {Ro.free(m, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p))) == True{} : Bool}, +hl: {Ro.last(m) == False{} : Bool}, +n: Ro.Now(m, m0, mk, msgs)) -> Ro.Now(Ro.next(y, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), m), m0, Ro.re(mk, p, sent, y), msgs):
  match y:
    case True{}:
      Ro.turn_here(m, m0, mk, p, sent, msgs, hs({==}), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), {==}, hf({==}), n)
    case False{}:
      Ro.elsewhere(m, m0, mk, Ro.re(mk, p, sent, False{}), msgs, hl, Inr{Ro.re_off(mk, p, sent)}, n)

def Ro.del(+m: Ro.Mode, +m0: Maybe<&2, S.Ue>, +k: U32, +key: U32, +ues: Tb.Table(S.Ue), +msgs: List<&2, B.Bytes()>, +eu: {S.Ues.unique(ues) == True{} : Bool}, +y: Bool, +ey: {U32.is_eq(key, k) == y : Bool}, hs: {y == True{} : Bool} -> {PWr.Wr.ok(m0, None{}, msgs) == True{} : Bool}, +hl: {Ro.last(m) == False{} : Bool}, +n: Ro.Now(m, m0, Tb.Table.get(S.Ue, k, ues), msgs)) -> Ro.Now(Ro.next(y, False{}, m), m0, Tb.Table.get(S.Ue, k, S.Ues.del(key, ues)), msgs):
  match y:
    case True{}:
      +l = Ro.gone_wit(S.Ue.nas(m0), msgs, hs({==}))
      +en : {Tb.Table.get(S.Ue, k, S.Ues.del(key, ues)) == None{} : Maybe<&2, S.Ue>} = (%P.U32.eq_of_is_eq(key, k, ey) : {Tb.Table.get(S.Ue, _, S.Ues.del(key, ues)) == None{} : Maybe<&2, S.Ue>}; PK.Del.get(key, ues))
      (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.Ues.del(key, ues)), None{}, en) : Ro.Loose(m0, _, msgs); (l, l))
    case False{}:
      Ro.elsewhere(m, m0, Tb.Table.get(S.Ue, k, ues), Tb.Table.get(S.Ue, k, S.Ues.del(key, ues)), msgs, hl, Ro.sift(S.Except{key}, k, ues, eu), n)

# What key's write is judged by, read for k.
def Ro.judged(+st: S.State, +k: U32, +key: U32, +acts: List<&2, N.Act>, +m: Maybe<&2, S.Ue>, +ek: {U32.is_eq(key, k) == True{} : Bool}, +h: {PF.Fs.leaves(st, key, m, acts) == True{} : Bool}) -> {PF.Fs.leaves(st, k, m, acts) == True{} : Bool}:
  (%P.U32.eq_of_is_eq(key, k, ek) : {PF.Fs.leaves(st, _, m, acts) == True{} : Bool}; h)

def Ro.judged_turn(+st: S.State, +k: U32, +key: U32, +acts: List<&2, N.Act>, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +ek: {U32.is_eq(key, k) == True{} : Bool}, +h: {PF.Fs.leaves(st, key, PWr.Wr.rephased(PF.Fs.at(st, key), p, sent), acts) == True{} : Bool}) -> {PF.Fs.leaves(st, k, PWr.Wr.rephased(PF.Fs.at(st, k), p, sent), acts) == True{} : Bool}:
  (%P.U32.eq_of_is_eq(key, k, ek) : {PF.Fs.leaves(st, _, PWr.Wr.rephased(PF.Fs.at(st, _), p, sent), acts) == True{} : Bool}; h)

def Ro.tx(+st: S.State, +k: U32, +acts: List<&2, N.Act>, +tx: S.Tx, +ues: Tb.Table(S.Ue), +m: Ro.Mode, +hs: {PF.Fs.sealed(st, tx, acts) == True{} : Bool}, +hm: {Ro.may(m, k, tx) == True{} : Bool}, +eu: {S.Ues.unique(ues) == True{} : Bool}, +n: Ro.Now(m, PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, ues), N.Acts.nas(k, acts))) -> Ro.Now(Ro.mode(k, tx, m), PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, PT.Tk.ues(tx, ues)), N.Acts.nas(k, acts)):
  match tx:
    case S.Put{+key, +u}:
      Ro.put(m, PF.Fs.at(st, k), k, key, u, ues, N.Acts.nas(k, acts), eu, U32.is_eq(key, k), {==}, e => Ro.judged(st, k, key, acts, Some{u}, e, hs), Ro.not_last(m, k, S.Put{key, u}, {==}, hm), n)
    case S.Rephase{+key, +p, +sent}:
      +mk = Tb.Table.get(S.Ue, k, ues)
      +e2 = Equal.trans(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.Ues.rephase(key, p, sent, ues)), Ro.re(mk, p, sent, U32.is_eq(k, key)), Ro.re(mk, p, sent, U32.is_eq(key, k)), Ro.rephase(k, key, p, sent, ues), Equal.cong(Bool, Maybe<&2, S.Ue>, b => Ro.re(mk, p, sent, b), U32.is_eq(k, key), U32.is_eq(key, k), P.U32.sym(k, key)))
      (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.Ues.rephase(key, p, sent, ues)), Ro.re(mk, p, sent, U32.is_eq(key, k)), e2) : Ro.Now(Ro.mode(k, S.Rephase{key, p, sent}, m), PF.Fs.at(st, k), _, N.Acts.nas(k, acts)); Ro.turned(m, PF.Fs.at(st, k), mk, p, sent, N.Acts.nas(k, acts), U32.is_eq(key, k), e => Ro.judged_turn(st, k, key, acts, p, sent, e, hs), +e => Ro.not_free(m, k, S.Rephase{key, p, sent}, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), {==}, e, {==}, hm), Ro.not_last(m, k, S.Rephase{key, p, sent}, {==}, hm), n))
    case S.Del{+key}:
      Ro.del(m, PF.Fs.at(st, k), k, key, ues, N.Acts.nas(k, acts), eu, U32.is_eq(key, k), {==}, e => Ro.judged(st, k, key, acts, None{}, e, hs), Ro.not_last(m, k, S.Del{key}, {==}, hm), n)
    case S.Owe{+key, +q}:
      (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.Ues.owe(key, q, ues)), POw.Ow.at(Tb.Table.get(S.Ue, k, ues), q, U32.is_eq(k, key)), POw.Ow.get(k, key, q, ues)) : Ro.Now(m, PF.Fs.at(st, k), _, N.Acts.nas(k, acts)); Ro.now_owe(m, PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, ues), q, U32.is_eq(k, key), N.Acts.nas(k, acts), n))
    case S.Both{+a, +c}:
      Ro.tx(st, k, acts, c, PT.Tk.ues(a, ues), Ro.mode(k, a, m), PF.Fs.sealed_b(st, a, c, acts, hs), Ro.may_if(k, a, c, m, hm, PF.Fs.tmute(a), {==}, PF.Fs.tmute(c), {==}, PF.Fs.sealed_apart(st, a, c, acts, hs)), Ro.unique(a, ues, eu), Ro.tx(st, k, acts, a, ues, m, PF.Fs.sealed_a(st, a, c, acts, hs), Ro.may_l(m, k, a, c, hm), eu, n))
    case S.Keep{}:
      n
    case S.PutSession{key, s}:
      n
    case S.Revar{key, v}:
      n
    case S.DelSession{key}:
      n
    case S.Subs{subs}:
      n
    case S.SetLink{link}:
      n
    case S.BumpUe{bk}:
      n
    case S.BumpSeq{x}:
      n

# A transaction that never writes k sends k nothing
# -------------------------------------------------

def Ro.unwritten(m: Ro.Mode) -> Bool:
  match m:
    case Unwritten{}:
      True{}
    case Elsewhere{}:
      True{}
    case _:
      False{}

def Ro.off_next(+m: Ro.Mode, +b: Bool, +r: Bool, +h: {Ro.unwritten(Ro.next(b, r, m)) == True{} : Bool}) -> {Bool.and(Bool.not(b), Ro.unwritten(m)) == True{} : Bool}:
  match m b r:
    case _ True{} True{}:
      Empty.absurd({False{} == True{} : Bool}, P.Refute.bool(h))
    case _ True{} False{}:
      Empty.absurd({False{} == True{} : Bool}, P.Refute.bool(h))
    case Unwritten{} False{} _:
      {==}
    case Elsewhere{} False{} _:
      {==}
    case Written{} False{} _:
      h
    case Renewed{} False{} _:
      h

def Ro.off_tx(+k: U32, +tx: S.Tx, +m: Ro.Mode, +h: {Ro.unwritten(Ro.mode(k, tx, m)) == True{} : Bool}) -> {Bool.and(Bool.not(PF.Fs.writes(k, tx)), Ro.unwritten(m)) == True{} : Bool}:
  match tx:
    case S.Put{+key, +ue}:
      Ro.off_next(m, U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(ue))), h)
    case S.Rephase{+key, +p, +sent}:
      Ro.off_next(m, U32.is_eq(key, k), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), h)
    case S.Del{+key}:
      Ro.off_next(m, U32.is_eq(key, k), False{}, h)
    case S.Both{+a, +c}:
      +m1 = Ro.mode(k, a, m)
      +na = Bool.not(PF.Fs.writes(k, a))
      +nc = Bool.not(PF.Fs.writes(k, c))
      +hc = Ro.off_tx(k, c, m1, h)
      +ha = Ro.off_tx(k, a, m, P.Bool.and_true_r(nc, Ro.unwritten(m1), hc))
      P.Bool.and_intro(Bool.not(Bool.or(PF.Fs.writes(k, a), PF.Fs.writes(k, c))), Ro.unwritten(m), P.Bool.not_false(Bool.or(PF.Fs.writes(k, a), PF.Fs.writes(k, c)), P.Bool.or_false(PF.Fs.writes(k, a), PF.Fs.writes(k, c), P.Bool.not_true(PF.Fs.writes(k, a), P.Bool.and_true_l(na, Ro.unwritten(m), ha)), P.Bool.not_true(PF.Fs.writes(k, c), P.Bool.and_true_l(nc, Ro.unwritten(m1), hc)))), P.Bool.and_true_r(na, Ro.unwritten(m), ha))
    case S.Keep{}:
      h
    case S.Owe{key, psi}:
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

def Ro.unsent(+st: S.State, +k: U32, +tx: S.Tx, +acts: List<&2, N.Act>, +hn: {PF.Fs.nas(st, tx, acts) == True{} : Bool}, +h: {Ro.unwritten(Ro.mode(k, tx, Unwritten{})) == True{} : Bool}) -> {N.Acts.nas(k, acts) == [] : List<&2, B.Bytes()>}:
  PF.Fs.sends_off(tx, acts, k, PF.Fs.sends_of(st, tx, acts, hn), P.Bool.not_true(PF.Fs.writes(k, tx), P.Bool.and_true_l(Bool.not(PF.Fs.writes(k, tx)), True{}, Ro.off_tx(k, tx, Unwritten{}, h))))

# What an outcome leaves, and that its row may go unless it renews.
def Ro.End(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +r: Bool) -> Data:
  Either<&2, &2, Ro.Loose(m0, mk, msgs), Sigma<&2, &2, {r == True{} : Bool}, _ => Ro.Fin(m0, mk, msgs)>>

def Ro.end_nil(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +en: {msgs == [] : List<&2, B.Bytes()>}, +f: Ro.Fin(m0, mk, [])) -> Ro.Loose(m0, mk, msgs):
  (%Equal.sym(List<&2, B.Bytes()>, msgs, [], en) : Ro.Loose(m0, mk, _); (Ro.nil_wit(S.Ue.nas(m0)), f))

def Ro.away_fin(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +n: Ro.Now(Elsewhere{}, m0, mk, [])) -> Ro.Fin(m0, mk, []):
  match n:
    case Inl{+e}:
      (%Equal.sym(Maybe<&2, S.Ue>, mk, None{}, e) : Ro.Fin(m0, _, []); Ro.nil_wit(S.Ue.nas(m0)))
    case Inr{+g}:
      Ro.grown_fin(m0, mk, g)

def Ro.renewed(+k: U32, +tx: S.Tx, +r: Bool, +er: {PF.Fs.renews(tx) == r : Bool}, +h: {Ro.last(Ro.mode(k, tx, Unwritten{})) == True{} : Bool}) -> {r == True{} : Bool}:
  match r:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({False{} == True{} : Bool}, P.Refute.bool(Ro.last_tx(k, tx, Unwritten{}, er, h)))

def Ro.end(+st: S.State, +k: U32, +tx: S.Tx, +acts: List<&2, N.Act>, +hn: {PF.Fs.nas(st, tx, acts) == True{} : Bool}, +m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +m: Ro.Mode, +em: {Ro.mode(k, tx, Unwritten{}) == m : Ro.Mode}, +n: Ro.Now(m, m0, mk, N.Acts.nas(k, acts))) -> Ro.End(m0, mk, N.Acts.nas(k, acts), PF.Fs.renews(tx)):
  match m:
    case Unwritten{}:
      Inl{Ro.end_nil(m0, mk, N.Acts.nas(k, acts), Ro.unsent(st, k, tx, acts, hn, (%Equal.sym(Ro.Mode, Ro.mode(k, tx, Unwritten{}), Unwritten{}, em) : {Ro.unwritten(_) == True{} : Bool}; {==})), Ro.grown_fin(m0, mk, n))}
    case Elsewhere{}:
      Inl{Ro.end_nil(m0, mk, N.Acts.nas(k, acts), Ro.unsent(st, k, tx, acts, hn, (%Equal.sym(Ro.Mode, Ro.mode(k, tx, Unwritten{}), Elsewhere{}, em) : {Ro.unwritten(_) == True{} : Bool}; {==})), Ro.away_fin(m0, mk, n))}
    case Written{}:
      Inl{n}
    case Renewed{}:
      Inr{(Ro.renewed(k, tx, PF.Fs.renews(tx), {==}, (%Equal.sym(Ro.Mode, Ro.mode(k, tx, Unwritten{}), Renewed{}, em) : {Ro.last(_) == True{} : Bool}; {==})), n)}

# Mute parts of a step
# --------------------

def Ro.drop_mute(+s: S.State, +assoc: U32) -> {PF.Fs.amute(K.Kernel.actions(R.Route.drop(s, assoc))) == True{} : Bool}:
  match s:
    case S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +left = S.Ues.drop_assoc(assoc, ues)
      +rows = S.Sessions.sift(S.SOrphan{left}, sessions)
      +o = Up.N4.deletions(rows, pfcp_seq)
      +st1 = S.Tx.apply(N.Out.tx(o), S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4})
      +kept = S.Sessions.sift(S.SOwned{left}, S.State.sessions(st1))
      PF.Fs.amute_app(N.Out.acts(o), N.Gone.cancels(sessions, kept), P.Bool.and_true_r(PF.Fs.tmute(N.Out.tx(o)), PF.Fs.amute(N.Out.acts(o)), PF.Fs.deletions_mute(rows, pfcp_seq)), PF.Fs.cancels_mute(sessions, kept))

def Ro.notes_mute(+ok: Bool) -> {PF.Fs.amute(Gsm.Gsm.deleted_notes(ok)) == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Ro.resend_mute(+k1: U32, +t: S.Session, +p: S.SPhase, +request: B.Bytes(), +more: Bool) -> {PF.Fs.amute(N.Out.acts(Gsm.Gsm.resend_if(k1, t, p, request, (S.DelSession{k1}, [N.Note{F.Warn{}, "PFCP: no Session Deletion Response; deletion given up"}]), more))) == True{} : Bool}:
  match more:
    case True{}:
      {==}
    case False{}:
      {==}

def Ro.dphase_mute(+skey: U32, +msg: Pf.Msg, +p: S.SPhase) -> {PF.Fs.amute(N.Out.acts(Gsm.Gsm.deleted_phase(skey, msg, p))) == True{} : Bool}:
  match p:
    case S.Deleting{guard, request}:
      Ro.notes_mute(Up.N4.accepted(Up.N4.cause(msg)))
    case S.Creating{guard, pti, accept, request}:
      {==}
    case S.Setting{guard, pti}:
      {==}
    case S.Modifying{guard, request}:
      {==}
    case S.Repointing{guard, request}:
      {==}
    case S.Active{}:
      {==}

def Ro.deleted_mute(+msg: Pf.Msg, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>) -> {PF.Fs.amute(N.Out.acts(Gsm.Gsm.deleted(msg, m))) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{(+skey, +s)}:
      Ro.dphase_mute(skey, msg, S.Session.phase(s))

# Actions no NAS message to key goes in: none under key at all.
def Ro.keep_if(+k: U32, +key: U32, +nas: B.Bytes(), +p: Bool, +xs: List<&2, B.Bytes()>, +ne: {U32.is_eq(key, k) == False{} : Bool}) -> {N.Acts.nas_to(k, N.Act.nas_if(key, nas, p), xs) == xs : List<&2, B.Bytes()>}:
  match p:
    case True{}:
      (%Equal.sym(Bool, U32.is_eq(key, k), False{}, ne) : {N.Acts.nas_keep(nas, xs, _) == xs : List<&2, B.Bytes()>}; {==})
    case False{}:
      {==}

def Ro.spare_one(+k: U32, +a: N.Act, +xs: List<&2, B.Bytes()>, +h: {Bool.not(S.Maybe.same_u32(N.Act.ue(a), Some{k})) == True{} : Bool}) -> {N.Acts.nas_to(k, N.Act.nas(a), xs) == xs : List<&2, B.Bytes()>}:
  match a:
    case N.DlNas{assoc, stream, +key, ran_id, +nas}:
      Ro.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
    case N.Ics{assoc, stream, +key, ran_id, cfg, caps, k_gnb, +nas}:
      Ro.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
    case N.PduSetup{assoc, stream, +key, ran_id, psi, sst, +nas, transfer}:
      Ro.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
    case N.PduRelease{assoc, stream, +key, ran_id, psi, +nas}:
      Ro.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
    case N.Release{assoc, stream, key, ran_id, cause}:
      {==}
    case N.SwitchAck{assoc, stream, key, ran_id, caps, nh, switched, released, sst}:
      {==}
    case N.SwitchFail{assoc, stream, ue, amf, ran_id, psis, cause}:
      {==}
    case N.UeSend{assoc, stream, key, bytes}:
      {==}
    case N.ErrInd{assoc, cause}:
      {==}
    case N.Setup{assoc, answer}:
      {==}
    case N.Pfcp{ue, bytes}:
      {==}
    case N.Note{level, text}:
      {==}
    case N.TimerStart{ue, timer, ms}:
      {==}
    case N.TimerCancel{timer}:
      {==}

def Ro.spare_nas(+k: U32, +acts: List<&2, N.Act>, +h: {N.Acts.spare(k, acts) == True{} : Bool}) -> {N.Acts.nas(k, acts) == [] : List<&2, B.Bytes()>}:
  match acts:
    case Nil{}:
      {==}
    case +a <> +more:
      +x = Bool.not(S.Maybe.same_u32(N.Act.ue(a), Some{k}))
      Equal.trans(List<&2, B.Bytes()>, N.Acts.nas_to(k, N.Act.nas(a), N.Acts.nas(k, more)), N.Acts.nas(k, more), [], Ro.spare_one(k, a, N.Acts.nas(k, more), P.Bool.and_true_l(x, N.Acts.spare(k, more), h)), Ro.spare_nas(k, more, P.Bool.and_true_r(x, N.Acts.spare(k, more), h)))

# From an outcome to the step
# ---------------------------

# What a step leaves under k, against the row k held before it.
def Ro.At(+st: S.State, +k: U32, +o: N.Step()) -> Data:
  Ro.Fin(PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(o))), N.Acts.nas(k, K.Kernel.actions(o)))

def Ro.end_fin(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +r: Bool, +e: Ro.End(m0, mk, msgs, r)) -> Ro.Fin(m0, mk, msgs):
  match e:
    case Inl{(l, +f)}:
      f
    case Inr{(er, +f)}:
      f

def Ro.end_loose(+m0: Maybe<&2, S.Ue>, +mk: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +r: Bool, +er: {r == False{} : Bool}, +e: Ro.End(m0, mk, msgs, r)) -> Ro.Loose(m0, mk, msgs):
  match e:
    case Inl{+l}:
      l
    case Inr{(+ea, f)}:
      Empty.absurd(Ro.Loose(m0, mk, msgs), P.Refute.true_false(Equal.trans(Bool, True{}, r, False{}, Equal.sym(Bool, r, True{}, ea), er)))

def Ro.out_end(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +tx: S.Tx, +acts: List<&2, N.Act>, +hn: {PF.Fs.nas(st, tx, acts) == True{} : Bool}) -> Ro.End(PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts))))), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, (tx, acts)))), PF.Fs.renews(tx)):
  +m0 = PF.Fs.at(st, k)
  +g = N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))
  +t1 = PT.Tk.ues(tx, S.State.ues(st))
  +sr = Equal.sym(Tb.Table(S.Ue), S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts)))), t1, PT.Tk.render(st, (tx, acts)))
  +eg = Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, acts, g)), N.Acts.nas(k, acts), PF.Fs.nas_mute_r(k, acts, g, PF.Fs.gone_mute(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))))
  +n = Ro.tx(st, k, acts, tx, S.State.ues(st), Unwritten{}, PF.Fs.sealed_of(st, tx, acts, hn), {==}, eu, Ro.grown_self(m0))
  (%sr : Ro.End(m0, Tb.Table.get(S.Ue, k, _), N.Acts.nas(k, List.append(&2, N.Act, acts, g)), PF.Fs.renews(tx)); (%eg : Ro.End(m0, Tb.Table.get(S.Ue, k, t1), _, PF.Fs.renews(tx)); Ro.end(st, k, tx, acts, hn, m0, Tb.Table.get(S.Ue, k, t1), Ro.mode(k, tx, Unwritten{}), {==}, n)))

def Ro.unique_nas(+st: S.State, +tx: S.Tx, +acts: List<&2, N.Act>, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +h: {PF.Fs.ok(st, tx, acts) == True{} : Bool}) -> {PF.Fs.nas(st, tx, acts) == True{} : Bool}:
  PH.Nc.unique_or(st, PF.Fs.nas(st, tx, acts), eu, h)

def Ro.out(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +o: N.GOut(), +h: {PL.Lv.ok(st, o) == True{} : Bool}) -> Ro.End(PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, o)))), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, o))), PF.Fs.renews(N.Out.tx(o))):
  match o:
    case (+tx, +acts):
      Ro.out_end(st, k, eu, tx, acts, Ro.unique_nas(st, tx, acts, eu, PL.Lv.does_fs(st, tx, acts, PL.Lv.homed(st, tx, S.State.ues(st)), h)))

def Ro.out_at(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +o: N.GOut(), +h: {PL.Lv.ok(st, o) == True{} : Bool}) -> Ro.At(st, k, N.Step.of(st, o)):
  Ro.end_fin(PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, o)))), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, o))), PF.Fs.renews(N.Out.tx(o)), Ro.out(st, k, eu, o, h))

# A session the UPF settles: its guard's stop in front.
def Ro.settled(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +k1: U32, +tx: S.Tx, +more: List<&2, N.Act>, +h: {PL.Lv.ok(st, (tx, more)) == True{} : Bool}) -> Ro.At(st, k, N.Step.of(st, (tx, N.TimerCancel{k1} <> more))):
  +acts : List<&2, N.Act> = N.TimerCancel{k1} <> more
  +hn = PF.Fs.cons(st, tx, N.TimerCancel{k1}, more, Ro.unique_nas(st, tx, more, eu, PL.Lv.does_fs(st, tx, more, PL.Lv.homed(st, tx, S.State.ues(st)), h)), {==})
  Ro.end_fin(PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts))))), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, (tx, acts)))), PF.Fs.renews(tx), Ro.out_end(st, k, eu, tx, acts, hn))

# Nothing written under k, nothing sent to k.
def Ro.keeps(+m0: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +en: {msgs == [] : List<&2, B.Bytes()>}) -> Ro.Fin(m0, m0, msgs):
  (%Equal.sym(List<&2, B.Bytes()>, msgs, [], en) : Ro.Fin(m0, m0, _); Ro.grown_fin(m0, m0, Ro.grown_self(m0)))

# The session side writes no context and sends no NAS message.
def Ro.sx(+st: S.State, +k: U32, +o: N.GOut(), +hx: {PW.Sx.only(N.Out.tx(o)) == True{} : Bool}, +hm: {PF.Fs.amute(N.Out.acts(o)) == True{} : Bool}) -> Ro.At(st, k, N.Step.of(st, o)):
  match o:
    case (+tx, +acts):
      +m0 = PF.Fs.at(st, k)
      +g = N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))
      +xs = List.append(&2, N.Act, acts, g)
      +en = PF.Fs.amute_nas(k, xs, PF.Fs.amute_app(acts, g, hm, PF.Fs.gone_mute(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))))
      +after = S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts))))
      +er = Equal.trans(Tb.Table(S.Ue), after, PT.Tk.ues(tx, S.State.ues(st)), S.State.ues(st), PT.Tk.render(st, (tx, acts)), PT.Tk.ues_sx(tx, S.State.ues(st), hx))
      (%Equal.sym(Tb.Table(S.Ue), after, S.State.ues(st), er) : Ro.Fin(m0, Tb.Table.get(S.Ue, k, _), N.Acts.nas(k, xs)); Ro.keeps(m0, N.Acts.nas(k, xs), en))

def Ro.keep(+st: S.State, +k: U32, +acts: List<&2, N.Act>, +h: {N.Acts.spare(k, acts) == True{} : Bool}) -> Ro.At(st, k, (st, acts)):
  Ro.keeps(PF.Fs.at(st, k), N.Acts.nas(k, acts), Ro.spare_nas(k, acts, h))

def Ro.dropped(+s: S.State, +assoc: U32, +k: U32, +eu: {S.Ues.unique(S.State.ues(s)) == True{} : Bool}) -> Ro.Or(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(R.Route.drop(s, assoc)))), Tb.Table.get(S.Ue, k, S.State.ues(s))):
  match s:
    case S.State{config, subs, assocs, +ues, sessions, pfcp_seq, next_ue, n4}:
      Ro.sift(S.Others{assoc}, k, ues, eu)

# An association's contexts re-initialised: the handovers it takes part in
# end (an outcome that renews nothing, PL.Lv.quiet), then its contexts go,
# with no NAS message.
def Ro.drop(+s: S.State, +assoc: U32, +k: U32, +eu: {S.Ues.unique(S.State.ues(s)) == True{} : Bool}, +m0: Maybe<&2, S.Ue>, +acts: List<&2, N.Act>, +l: Ro.Loose(m0, Tb.Table.get(S.Ue, k, S.State.ues(s)), N.Acts.nas(k, acts))) -> Ro.Fin(m0, Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(R.Route.drop(s, assoc)))), N.Acts.nas(k, List.append(&2, N.Act, acts, K.Kernel.actions(R.Route.drop(s, assoc))))):
  match l:
    case (+w, +f):
      +d = K.Kernel.actions(R.Route.drop(s, assoc))
      +mk = Tb.Table.get(S.Ue, k, S.State.ues(s))
      (%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, acts, d)), N.Acts.nas(k, acts), PF.Fs.nas_mute_r(k, acts, d, Ro.drop_mute(s, assoc))) : Ro.Fin(m0, Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(R.Route.drop(s, assoc)))), _); Ro.or_fin(m0, mk, Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(R.Route.drop(s, assoc)))), N.Acts.nas(k, acts), Ro.dropped(s, assoc, k, eu), w, f))

def Ro.reset(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +assoc: U32) -> Ro.At(st, k, R.Route.reset(st, assoc)):
  +o = Ho.Ho.down(st, assoc)
  +s1 = N.Step.of(st, o)
  +hq = P.Bool.and_true_r(PL.Lv.okf(st, o), PL.Lv.quiet(N.Out.tx(o)), PL.Lw.ho_down_q(st, assoc))
  +eu1 : {S.Ues.unique(S.State.ues(N.Step.state(s1))) == True{} : Bool} = (%Equal.sym(Tb.Table(S.Ue), S.State.ues(N.Step.state(s1)), PT.Tk.ues(N.Out.tx(o), S.State.ues(st)), PT.Tk.render(st, o)) : {S.Ues.unique(_) == True{} : Bool}; Ro.unique(N.Out.tx(o), S.State.ues(st), eu))
  Ro.drop(N.Step.state(s1), assoc, k, eu1, PF.Fs.at(st, k), N.Step.acts(s1), Ro.end_loose(PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, S.State.ues(N.Step.state(s1))), N.Acts.nas(k, N.Step.acts(s1)), PF.Fs.renews(N.Out.tx(o)), PL.Lv.quiet_renews(N.Out.tx(o), hq), Ro.out(st, k, eu, o, PL.Lw.ho_down(st, assoc))))

def Ro.assocs(+k: U32, +m0: Maybe<&2, S.Ue>, +ms: List<&2, B.Bytes()>, +x: S.State, +as: Tb.Table(B.Bytes()), +f: Ro.Fin(m0, Tb.Table.get(S.Ue, k, S.State.ues(x)), ms)) -> Ro.Fin(m0, Tb.Table.get(S.Ue, k, S.State.ues(S.State.with_assocs(x, as))), ms):
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      f

# NG Setup: the association's contexts re-initialised, then it is set up,
# its answer carrying no message to a UE.
def Ro.ready(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +assoc: U32, +id: B.Bytes(), +ok: Bool, +acts: List<&2, N.Act>, +sp: {N.Acts.spare(k, acts) == True{} : Bool}) -> Ro.At(st, k, (S.State.ready(N.Step.state(R.Route.reset(st, assoc)), assoc, id, ok), List.append(&2, N.Act, N.Step.acts(R.Route.reset(st, assoc)), acts))):
  +rs = R.Route.reset(st, assoc)
  +x = N.Step.state(rs)
  +ms = N.Acts.nas(k, N.Step.acts(rs))
  +e2 : {List.append(&2, B.Bytes(), ms, N.Acts.nas(k, acts)) == ms : List<&2, B.Bytes()>} = (%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, acts), [], Ro.spare_nas(k, acts, sp)) : {List.append(&2, B.Bytes(), ms, _) == ms : List<&2, B.Bytes()>}; PF.Fs.app_nil(ms))
  +en = Equal.trans(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, N.Step.acts(rs), acts)), List.append(&2, B.Bytes(), ms, N.Acts.nas(k, acts)), ms, PF.Fs.nas_app(k, N.Step.acts(rs), acts), e2)
  (%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, N.Step.acts(rs), acts)), ms, en) : Ro.Fin(PF.Fs.at(st, k), Tb.Table.get(S.Ue, k, S.State.ues(S.State.ready(x, assoc, id, ok))), _); Ro.assocs(k, PF.Fs.at(st, k), ms, x, S.Assocs.set(assoc, id, S.State.assocs(x), ok), Ro.reset(st, k, eu, assoc)))

# Configuration writes no context; what it asks the UPF is mute.
def Ro.step_nas(+s: S.State, +o: N.GOut(), +k: U32, +hm: {PF.Fs.amute(N.Out.acts(o)) == True{} : Bool}) -> {N.Acts.nas(k, K.Kernel.actions(N.Step.of(s, o))) == [] : List<&2, B.Bytes()>}:
  match o:
    case (+tx, +acts):
      PF.Fs.amute_nas(k, List.append(&2, N.Act, acts, N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(s), S.State.sessions(S.Tx.apply(tx, s)))), PF.Fs.amute_app(acts, N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(s), S.State.sessions(S.Tx.apply(tx, s))), hm, PF.Fs.gone_mute(S.Tx.keeps_sessions(tx), S.State.sessions(s), S.State.sessions(S.Tx.apply(tx, s)))))

def Ro.config(+complete: Bool, +st: S.State, +tlvs: List<&2, T.Tlv>, +entropy: B.Bytes(), +k: U32) -> Ro.At(st, k, K.Kernel.config(complete, st, tlvs, entropy)):
  match complete:
    case False{}:
      Ro.keeps(PF.Fs.at(st, k), [], {==})
    case True{}:
      match st:
        case S.State{config, subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, n4}:
          +cfg = S.Cfg.of(tlvs)
          +st2 : S.State = S.State{Some{cfg}, Au.Subscribers.of(S.Cfg.subscribers(cfg)), assocs, ues, sessions, pfcp_seq, next_ue, S.N4{List.take(&2, U32, entropy, 4n), S.Idle{}}}
          +o = N.Out.also(Up.N4.start(st2), [N.Note{F.Info{}, "Config: loaded; PFCP association requested"}])
          Ro.keeps(Tb.Table.get(S.Ue, k, ues), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st2, o))), Ro.step_nas(st2, o, k, {==}))

# Every step leaves k the row judged, or none.
def Ro.step(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}) -> Ro.At(st, k, K.Kernel.step(st, ev, entropy)):
  PL.Dw.walk(o => Ro.At(st, k, o), o => Ro.At(st, k, N.Step.of(st, o)), st, ev, entropy, +acts => sp => tc => nr => Ro.keep(st, k, acts, sp(k)), +assoc => ns => +id => +ok => +acts => sp => tc => nr => Ro.ready(st, k, eu, assoc, id, ok, acts, sp(k)), +tlvs => Ro.config(S.Cfg.complete(tlvs), st, tlvs, entropy, k), +assoc => Ro.reset(st, k, eu, assoc), o => h => h, +o => +h => Ro.out_at(st, k, eu, o, h), +k1 => +t => +g => +r => ek => eu2 => em => ep => Ro.sx(st, k, Gsm.Gsm.expired(st, k1, t, S.Deleting{g, r}), PH.Nc.resend_sx(k1, t, S.Deleting{S.Guard{U32.add(S.Guard.retries(g), 1)}, r}, r, U32.is_lt(S.Guard.retries(g), Up.N4.n1())), Ro.resend_mute(k1, t, S.Deleting{S.Guard{U32.add(S.Guard.retries(g), 1)}, r}, r, U32.is_lt(S.Guard.retries(g), Up.N4.n1()))), +len => +bytes => +msg => +rest => ev2 => er => ek => Ro.sx(st, k, Gsm.Gsm.deleted(msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st))), PH.Nc.deleted_sx(msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st))), Ro.deleted_mute(msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)))), +k1 => +tx => +more => ekd => eh => h => Ro.settled(st, k, eu, k1, tx, more, h))

# What each law reads off the row left
# ------------------------------------

def Ro.row_after(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +k: U32) -> Maybe<&2, S.Ue>:
  Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))))

def Ro.msgs(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +k: U32) -> List<&2, B.Bytes()>:
  N.Acts.nas(k, K.Kernel.actions(K.Kernel.step(st, ev, entropy)))

def Ro.fresh_ctx(+m0: Maybe<&2, S.Ue>, +r: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, a: Maybe<&2, Sec.Nas.Ctx>, +h: {N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), a, r, msgs) == True{} : Bool}) -> N.Fresh.Law(S.Ue.nas(m0), S.Ue.retired(m0), a, r, msgs):
  match a:
    case None{}:
      Ro.gone_wit(S.Ue.nas(m0), msgs, P.Bool.or_true_l(N.Fresh.gone(S.Ue.nas(m0), msgs), False{}, {==}, h))
    case Some{+c}:
      h

def Ro.fresh(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, m, msgs)) -> N.Fresh.Law(S.Ue.nas(m0), S.Ue.retired(m0), S.Ue.nas(m), S.Ue.retired(m), msgs):
  match m:
    case None{}:
      f
    case Some{+u}:
      Ro.fresh_ctx(m0, S.Phase.retired(S.Ue.phase(u)), msgs, S.Phase.nas(S.Ue.phase(u)), PWr.Wr.ok_fresh(m0, u, msgs, f))

def L.nas_sec.downlink_fresh(st, ev, entropy, k, eu):
  Ro.fresh(PF.Fs.at(st, k), Ro.row_after(st, ev, entropy, k), Ro.msgs(st, ev, entropy, k), Ro.step(st, ev, entropy, k, eu))

def Ro.empty_nil(xs: List<&2, B.Bytes()>, +h: {List.is_empty(&2, B.Bytes(), xs) == True{} : Bool}) -> {xs == [] : List<&2, B.Bytes()>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      Empty.absurd({(x <> more) == [] : List<&2, B.Bytes()>}, P.Refute.bool(h))

def Ro.hushed(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, m, msgs), +ep: {Tb.Table.present(U32, S.Ue.pending(m)) == True{} : Bool}) -> {msgs == [] : List<&2, B.Bytes()>}:
  match m:
    case None{}:
      Empty.absurd({msgs == [] : List<&2, B.Bytes()>}, P.Refute.bool(ep))
    case Some{+u}:
      Ro.empty_nil(msgs, P.Bool.or_true_r(S.Phase.idle(S.Ue.phase(u)), List.is_empty(&2, B.Bytes(), msgs), (%Equal.sym(Bool, Tb.Table.present(U32, S.Phase.pending(S.Ue.phase(u))), True{}, ep) : {Bool.not(_) == False{} : Bool}; {==}), PWr.Wr.row_hushed(m0, u, msgs, PWr.Wr.ok_row(m0, u, msgs, f))))

def L.amf.handover.quiet(st, ev, entropy, k, eu, ep):
  Ro.hushed(PF.Fs.at(st, k), Ro.row_after(st, ev, entropy, k), Ro.msgs(st, ev, entropy, k), Ro.step(st, ev, entropy, k, eu), ep)

def Ro.once(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, m, msgs), +eo: {S.Ue.owed_once(m0) == True{} : Bool}) -> {S.Ue.owed_once(m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      PWr.Wr.once(m0, u, msgs, PWr.Wr.row_kept(m0, u, msgs, PWr.Wr.ok_row(m0, u, msgs, f)), eo)

def L.amf.handover.owed_once(st, ev, entropy, k, eu, eo):
  Ro.once(PF.Fs.at(st, k), Ro.row_after(st, ev, entropy, k), Ro.msgs(st, ev, entropy, k), Ro.step(st, ev, entropy, k, eu), eo)

def Ro.heeds(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, m, msgs), +ec: {N.Fresh.commanded(m0) == True{} : Bool}) -> {N.Fresh.commanded(m) == True{} : Bool} & {N.Fresh.command_only(m, msgs) == True{} : Bool}:
  match m:
    case None{}:
      ({==}, {==})
    case Some{+u}:
      +h = PWr.Wr.heeded(m0, u, msgs, PWr.Wr.row_kept(m0, u, msgs, PWr.Wr.ok_row(m0, u, msgs, f)), ec)
      (P.Bool.and_true_l(N.Fresh.commanded(Some{u}), N.Fresh.command_only(Some{u}, msgs), h), P.Bool.and_true_r(N.Fresh.commanded(Some{u}), N.Fresh.command_only(Some{u}, msgs), h))

def L.nas_sec.renewal_quiet(st, ev, entropy, k, eu, ec):
  Ro.heeds(PF.Fs.at(st, k), Ro.row_after(st, ev, entropy, k), Ro.msgs(st, ev, entropy, k), Ro.step(st, ev, entropy, k, eu), ec)

def Ro.settled_at(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +psi: U32, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, m, msgs), +ho: {S.Ue.owes(m0, psi) == True{} : Bool}) -> {Bool.or(S.Ue.owes(m, psi), Bool.or(S.Ue.deaf(m), Gsm.Gsm.released_under(S.Ue.nas(m0), psi, msgs))) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      PWr.Wr.paid_one(S.Ue.owed(m0), psi, S.Ue.phase(u), S.Ue.nas(m0), msgs, PWr.Wr.row_paid(m0, u, msgs, PWr.Wr.ok_row(m0, u, msgs, f)), ho)

# A context kept through an N2 handover can be sent to again.
def Ro.waiting_hears(p: S.Phase, +ep: {Tb.Table.present(U32, S.Phase.pending(p)) == True{} : Bool}) -> {S.Phase.deaf(p) == False{} : Bool}:
  match p:
    case S.Handover{c, n, so, l, o}:
      {==}
    case S.Created{}:
      Empty.absurd({S.Phase.deaf(S.Created{}) == False{} : Bool}, P.Refute.bool(ep))
    case S.Identifying{+g}:
      Empty.absurd({S.Phase.deaf(S.Identifying{g}) == False{} : Bool}, P.Refute.bool(ep))
    case S.Authenticating{+g, +av, +r, +sp}:
      Empty.absurd({S.Phase.deaf(S.Authenticating{g, av, r, sp}) == False{} : Bool}, P.Refute.bool(ep))
    case S.SecurityMode{+g, +c, +ka}:
      Empty.absurd({S.Phase.deaf(S.SecurityMode{g, c, ka}) == False{} : Bool}, P.Refute.bool(ep))
    case S.ContextSetup{+g, +c, +n, +r, +cm}:
      Empty.absurd({S.Phase.deaf(S.ContextSetup{g, c, n, r, cm}) == False{} : Bool}, P.Refute.bool(ep))
    case S.Registered{+c, +n, +r}:
      Empty.absurd({S.Phase.deaf(S.Registered{c, n, r}) == False{} : Bool}, P.Refute.bool(ep))
    case S.Switching{+g, +c, +n, +r}:
      Empty.absurd({S.Phase.deaf(S.Switching{g, c, n, r}) == False{} : Bool}, P.Refute.bool(ep))
    case S.Renewing{+g, +c, +n, +s}:
      Empty.absurd({S.Phase.deaf(S.Renewing{g, c, n, s}) == False{} : Bool}, P.Refute.bool(ep))
    case S.Releasing{+g}:
      Empty.absurd({S.Phase.deaf(S.Releasing{g}) == False{} : Bool}, P.Refute.bool(ep))

def Ro.pending_hears(m: Maybe<&2, S.Ue>, +ep: {Tb.Table.present(U32, S.Ue.pending(m)) == True{} : Bool}) -> {S.Ue.deaf(m) == False{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({S.Ue.deaf(None{}) == False{} : Bool}, P.Refute.bool(ep))
    case Some{+u}:
      Ro.waiting_hears(S.Ue.phase(u), ep)

def Ro.none_released(b: Maybe<&2, Sec.Nas.Ctx>, +psi: U32) -> {Gsm.Gsm.released_under(b, psi, []) == False{} : Bool}:
  match b:
    case None{}:
      {==}
    case Some{Sec.Ctx{keys, dl, ul}}:
      {==}

def Ro.kept(+m0: Maybe<&2, S.Ue>, +m: Maybe<&2, S.Ue>, +psi: U32, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, m, msgs), +ho: {S.Ue.owes(m0, psi) == True{} : Bool}, +ep: {Tb.Table.present(U32, S.Ue.pending(m)) == True{} : Bool}) -> {S.Ue.owes(m, psi) == True{} : Bool}:
  +r = Gsm.Gsm.released_under(S.Ue.nas(m0), psi, msgs)
  +er : {r == False{} : Bool} = (%Equal.sym(List<&2, B.Bytes()>, msgs, [], Ro.hushed(m0, m, msgs, f, ep)) : {Gsm.Gsm.released_under(S.Ue.nas(m0), psi, _) == False{} : Bool}; Ro.none_released(S.Ue.nas(m0), psi))
  +eb : {Bool.or(S.Ue.deaf(m), r) == False{} : Bool} = (%Equal.sym(Bool, S.Ue.deaf(m), False{}, Ro.pending_hears(m, ep)) : {Bool.or(_, r) == False{} : Bool}; er)
  P.Bool.or_true_l(S.Ue.owes(m, psi), Bool.or(S.Ue.deaf(m), r), eb, Ro.settled_at(m0, m, psi, msgs, f, ho))

def L.smf.releases.kept(st, ev, entropy, k, psi, eu, ho):
  (Ro.settled_at(PF.Fs.at(st, k), Ro.row_after(st, ev, entropy, k), psi, Ro.msgs(st, ev, entropy, k), Ro.step(st, ev, entropy, k, eu), ho), ep => Ro.kept(PF.Fs.at(st, k), Ro.row_after(st, ev, entropy, k), psi, Ro.msgs(st, ev, entropy, k), Ro.step(st, ev, entropy, k, eu), ho, ep))

def Ro.identified(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>, +f: Ro.Fin(m0, m, msgs), +e: {S.Ue.identified(m0) == True{} : Bool}) -> {S.Ue.identified(m) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{+u}:
      PWr.Wr.identified(m0, u, msgs, PWr.Wr.row_kept(m0, u, msgs, PWr.Wr.ok_row(m0, u, msgs, f)), e)

def Ro.identified_at(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +ei: {S.Ues.identified(S.State.ues(st)) == True{} : Bool}, +k: U32) -> {S.Ue.identified(Ro.row_after(st, ev, entropy, k)) == True{} : Bool}:
  Ro.identified(PF.Fs.at(st, k), Ro.row_after(st, ev, entropy, k), Ro.msgs(st, ev, entropy, k), Ro.step(st, ev, entropy, k, eu), PWr.Wr.got_identified(S.State.ues(st), k, ei))

def Ro.all_identified(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +ei: {S.Ues.identified(S.State.ues(st)) == True{} : Bool}, rows: Tb.Table(S.Ue), +h: PF.Fs.Got(S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy))), rows)) -> {S.Ues.identified(rows) == True{} : Bool}:
  match rows:
    case Nil{}:
      {==}
    case (+k, +u) <> +more:
      match h:
        case (+eg, +hm):
          P.Bool.and_intro(S.Ue.identified(Some{u}), S.Ues.identified(more), (%eg : {S.Ue.identified(_) == True{} : Bool}; Ro.identified_at(st, ev, entropy, eu, ei, k)), Ro.all_identified(st, ev, entropy, eu, ei, more, hm))

def Ro.second(-A: Type, +x: Bool, p: A & {x == True{} : Bool}) -> {x == True{} : Bool}:
  match p:
    case (a, b):
      b

def L.amf.contexts.identified(st, ev, entropy, eu, ei):
  +t = S.State.ues(K.Kernel.state(K.Kernel.step(st, ev, entropy)))
  ({==}, Ro.all_identified(st, ev, entropy, eu, ei, t, PF.Fs.got_self(t, Ro.second({True{} == True{} : Bool}, S.Ues.unique(t), L.amf.indexes.unique(st, ev, entropy, eu)))))
