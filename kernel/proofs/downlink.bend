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
import ./handover.bend as PH

# nas_sec.downlink_fresh
# ----------------------
# Where no two contexts share a key, the row under k before a step is the
# context k names (PH.Nc.base). A transaction then runs in order; until it
# writes k (Fq.mode) every row under k holds what k held with no message
# after it, and from the first write on every row under k holds a context
# the step's messages to k leave, sealed in turn from what k held: each
# write is one PF.Fs.sealed judges, and rows other writes leave or drop keep
# it (PH.Hs.rows). A step that never writes k sends k no message
# (PF.Fs.sends). Every write also gives the keys the law's last case asks
# for (Fq.Wit), whatever row is left.

def Fq.msgs_if(m: Bool, +msgs: List<&2, B.Bytes()>) -> List<&2, B.Bytes()>:
  match m:
    case True{}:
      msgs
    case False{}:
      []

# Whether k has been written, after tx, w saying whether it was before.
def Fq.mode(+k: U32, tx: S.Tx, w: Bool) -> Bool:
  match tx:
    case S.Put{key, ue}:
      Bool.or(U32.is_eq(key, k), w)
    case S.Rephase{key, p}:
      Bool.or(U32.is_eq(key, k), w)
    case S.Del{key}:
      Bool.or(U32.is_eq(key, k), w)
    case S.Both{a, b}:
      Fq.mode(k, b, Fq.mode(k, a, w))
    case _:
      w

# A row a renewal put under k: k has a row, and a renewal's context has
# been put (z), after which no row is written (PF.Fs.tail).
def Fq.Pin(+k: U32, +ues: Tb.Table(S.Ue), +z: Bool) -> Data:
  Sigma<&2, &2, {Tb.Table.has(S.Ue, k, ues) == True{} : Bool}, _ => {z == True{} : Bool}>

# What the law's last case needs once k is written: the messages sealed in
# turn from what k held (N.Fresh.Left), or k's row put by a renewal, which
# no later write takes away.
def Fq.Wit(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool) -> Data:
  Either<&2, &2, N.Fresh.Left(b, msgs), Fq.Pin(k, ues, z)>

def Fq.WitIf(m: Bool, +k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool) -> Data:
  match m:
    case True{}:
      Fq.Wit(k, b, msgs, ues, z)
    case False{}:
      Unit

def Fq.Now(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +m: Bool, +ues: Tb.Table(S.Ue), +z: Bool) -> Data:
  Sigma<&2, &2, {PH.Hs.rows(k, PH.Fresh{b, rb, Fq.msgs_if(m, msgs)}, ues) == True{} : Bool}, _ => Fq.WitIf(m, k, b, msgs, ues, z)>

def Fq.Fin(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool) -> Data:
  Sigma<&2, &2, {PH.Hs.rows(k, PH.Fresh{b, rb, msgs}, ues) == True{} : Bool}, _ => Fq.Wit(k, b, msgs, ues, z)>

def Fq.now_rows(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +m: Bool, +ues: Tb.Table(S.Ue), +z: Bool, +r: Fq.Now(k, b, rb, msgs, m, ues, z)) -> {PH.Hs.rows(k, PH.Fresh{b, rb, Fq.msgs_if(m, msgs)}, ues) == True{} : Bool}:
  match r:
    case (+e, w):
      e

def Fq.now_wit(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +m: Bool, +ues: Tb.Table(S.Ue), +z: Bool, +r: Fq.Now(k, b, rb, msgs, m, ues, z)) -> Fq.WitIf(m, k, b, msgs, ues, z):
  match r:
    case (e, +w):
      w

# The keys the law's last case asks for
# -------------------------------------

def Fq.keys0() -> Sec.Nas.Keys:
  Sec.Keys{[], [], Sec.Nea0{}, Sec.Nia2{}, 0}

def Fq.nil_wit(+b: Maybe<&2, Sec.Nas.Ctx>) -> N.Fresh.Left(b, []):
  match b:
    case None{}:
      (Fq.keys0(), {==})
    case Some{Sec.Ctx{kb, db, ub}}:
      {==}

def Fq.at_present(m: Maybe<&2, Sec.Nas.Count>, +d: Sec.Nas.Count, +h: {N.Fresh.at(m, d) == True{} : Bool}) -> {Tb.Table.present(Sec.Nas.Count, m) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({Tb.Table.present(Sec.Nas.Count, None{}) == True{} : Bool}, P.Refute.bool(h))
    case Some{c}:
      {==}

def Fq.from_wit(+b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.from(b, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match b:
    case None{}:
      Empty.absurd(N.Fresh.Left(None{}, msgs), P.Refute.bool(h))
    case Some{Sec.Ctx{kb, db, ub}}:
      h

def Fq.gone_wit(+b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.gone(b, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match msgs:
    case Nil{}:
      Fq.nil_wit(b)
    case +m <> +more:
      Fq.from_wit(b, m <> more, h)

def Fq.into_wit(+b: Maybe<&2, Sec.Nas.Ctx>, +ka: Sec.Nas.Keys, +da: Sec.Nas.Count, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.into(b, ka, da, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match b:
    case None{}:
      (ka, Fq.at_present(N.Fresh.run(msgs, ka, Sec.Nas.Count.zero()), da, h))
    case Some{Sec.Ctx{+kb, +db, ub}}:
      Fq.at_present(N.Fresh.run(msgs, kb, db), da, P.Bool.and_true_r(Sec.Nas.Keys.same(kb, ka), N.Fresh.at(N.Fresh.run(msgs, kb, db), da), h))

def Fq.wit_of(+b: Maybe<&2, Sec.Nas.Ctx>, +c: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.holds(b, c, msgs) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match c:
    case Some{Sec.Ctx{+ka, +da, ua}}:
      Fq.into_wit(b, ka, da, msgs, h)
    case None{}:
      Fq.gone_wit(b, msgs, h)

# A renewal's case retires a context.
def Fq.renews_present(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +ka: Sec.Nas.Keys, +da: Sec.Nas.Count, +ua: Maybe<&2, Sec.Nas.Count>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.renews(Some{Sec.Ctx{ka, da, ua}}, b, rb, r, msgs) == True{} : Bool}) -> {Tb.Table.present(Sec.Nas.Ctx, r) == True{} : Bool}:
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

def Fq.Case(+b: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>) -> Data:
  Either<&2, &2, N.Fresh.Left(b, msgs), {Tb.Table.present(Sec.Nas.Ctx, r) == True{} : Bool}>

def Fq.or_case(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +ka: Sec.Nas.Keys, +da: Sec.Nas.Count, +ua: Maybe<&2, Sec.Nas.Count>, +msgs: List<&2, B.Bytes()>, +x: Bool, +ex: {N.Fresh.into(b, ka, da, msgs) == x : Bool}, +h: {Bool.or(x, N.Fresh.renews(Some{Sec.Ctx{ka, da, ua}}, b, rb, r, msgs)) == True{} : Bool}) -> Fq.Case(b, r, msgs):
  match x:
    case True{}:
      Inl{Fq.into_wit(b, ka, da, msgs, ex)}
    case False{}:
      Inr{Fq.renews_present(b, rb, r, ka, da, ua, msgs, h)}

# A write under k gives the law's last case its messages' run, or, a
# renewal's, a context retired.
def Fq.okay_case(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +c: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.okay(b, rb, c, r, msgs) == True{} : Bool}) -> Fq.Case(b, r, msgs):
  match c:
    case Some{Sec.Ctx{+ka, +da, +ua}}:
      Fq.or_case(b, rb, r, ka, da, ua, msgs, N.Fresh.into(b, ka, da, msgs), {==}, h)
    case None{}:
      Inl{Fq.gone_wit(b, msgs, PF.Fs.or_got(N.Fresh.gone(b, msgs), h))}

# What the law asks of a context a row holds.
def Fq.law_okay(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +a: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.okay(b, rb, a, r, msgs) == True{} : Bool}) -> N.Fresh.Law(b, rb, a, r, msgs):
  match a:
    case Some{+c}:
      h
    case None{}:
      Fq.gone_wit(b, msgs, PF.Fs.or_got(N.Fresh.gone(b, msgs), h))

def Fq.law_holds(+b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +a: Maybe<&2, Sec.Nas.Ctx>, +r: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {N.Fresh.holds(b, a, msgs) == True{} : Bool}) -> N.Fresh.Law(b, rb, a, r, msgs):
  Fq.law_okay(b, rb, a, r, msgs, PF.Fs.okay_of(b, rb, a, r, msgs, h))

# A row write once a renewal's row is put breaks PF.Fs.tail, so the
# witness so far is the messages' run.
def Fq.unpin(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool, +wi: Fq.Wit(k, b, msgs, ues, z), +hq: {Bool.or(Bool.not(z), False{}) == True{} : Bool}) -> N.Fresh.Left(b, msgs):
  match wi:
    case Inl{+l}:
      l
    case Inr{(h, +ez)}:
      Empty.absurd(N.Fresh.Left(b, msgs), P.Refute.bool((%ez : {Bool.or(Bool.not(_), False{}) == True{} : Bool}; hq)))

def Fq.relay(+w: Bool, +k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool, +ues2: Tb.Table(S.Ue), +z2: Bool, +wi: Fq.WitIf(w, k, b, msgs, ues, z), +hq: {Bool.or(Bool.not(z), False{}) == True{} : Bool}) -> Fq.WitIf(w, k, b, msgs, ues2, z2):
  match w:
    case True{}:
      Inl{Fq.unpin(k, b, msgs, ues, z, wi, hq)}
    case False{}:
      Unit{}

# A context put under k leaves a row under k.
def Fq.put_has(+k: U32, +u: S.Ue, +ues: Tb.Table(S.Ue)) -> {Tb.Table.has(S.Ue, k, S.Ues.put(k, u, ues)) == True{} : Bool}:
  +e = Equal.sym(Bool, U32.is_eq(k, k), True{}, P.U32.is_eq_refl(k))
  (%e : {Tb.Table.present(S.Ue, Tb.Table.hit(S.Ue, u, Tb.Table.get(S.Ue, k, S.Ues.sift(S.Clear{k, u}, ues)), _)) == True{} : Bool}; {==})

def Fq.hit_present(+v1: S.Ue, +v2: S.Ue, +l1: Maybe<&2, S.Ue>, +l2: Maybe<&2, S.Ue>, +y: Bool, +e: {Tb.Table.present(S.Ue, l1) == Tb.Table.present(S.Ue, l2) : Bool}) -> {Tb.Table.present(S.Ue, Tb.Table.hit(S.Ue, v1, l1, y)) == Tb.Table.present(S.Ue, Tb.Table.hit(S.Ue, v2, l2, y)) : Bool}:
  match y:
    case True{}:
      {==}
    case False{}:
      e

# An owed release keeps every row.
def Fq.owe_has(+k: U32, +key: U32, +psi: U32, ues: Tb.Table(S.Ue)) -> {Tb.Table.has(S.Ue, k, S.Ues.owe(key, psi, ues)) == Tb.Table.has(S.Ue, k, ues) : Bool}:
  match ues:
    case Nil{}:
      {==}
    case (+k0, +u) <> +more:
      Fq.hit_present(S.Ue.owe_if(u, psi, U32.is_eq(k0, key)), u, Tb.Table.get(S.Ue, k, S.Ues.owe(key, psi, more)), Tb.Table.get(S.Ue, k, more), U32.is_eq(k0, k), Fq.owe_has(k, key, psi, more))

# The transaction in order
# ------------------------

def Fq.rephase(+st: S.State, +k: U32, +acts: List<&2, N.Act>, +key: U32, +p: S.Phase, +ues: Tb.Table(S.Ue), +w: Bool, +z: Bool, +y: Bool, +ey: {U32.is_eq(key, k) == y : Bool}, +hs: {PF.Fs.write(st, key, S.Phase.nas(p), acts) == True{} : Bool}, +hq: {Bool.or(Bool.not(z), False{}) == True{} : Bool}, +e: {PH.Hs.rows(k, PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}, ues) == True{} : Bool}, +wi: Fq.WitIf(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ues, z)) -> Fq.Now(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts), Bool.or(y, w), S.Ues.rephase(key, p, ues), z):
  match y:
    case True{}:
      +ek = P.U32.eq_of_is_eq(key, k, ey)
      +hk : {PF.Fs.write(st, k, S.Phase.nas(p), acts) == True{} : Bool} = (%ek : {PF.Fs.write(st, _, S.Phase.nas(p), acts) == True{} : Bool}; hs)
      +r : PH.Rw = PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts)}
      ((%Equal.sym(U32, key, k, ek) : {PH.Hs.rows(k, r, S.Ues.rephase(_, p, ues)) == True{} : Bool}; PH.Hs.rephase_on(k, r, p, ues, PF.Fs.wrote_of(st, k, p, acts, hk))), Inl{Fq.wit_of(PF.Fs.ctx(st, k), S.Phase.nas(p), N.Acts.nas(k, acts), hk)})
    case False{}:
      (PH.Hs.rephase_other(k, PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}, key, p, ues, ey, e), Fq.relay(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ues, z, S.Ues.rephase(key, p, ues), z, wi, hq))

def Fq.put_wit(+k: U32, +key: U32, +u: S.Ue, +ues: Tb.Table(S.Ue), +z: Bool, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ek: {key == k : U32}, +c: Fq.Case(b, S.Phase.retired(S.Ue.phase(u)), msgs)) -> Fq.Wit(k, b, msgs, S.Ues.put(key, u, ues), Bool.or(z, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))))):
  match c:
    case Inl{+l}:
      Inl{l}
    case Inr{+hp}:
      +hh : {Tb.Table.has(S.Ue, k, S.Ues.put(key, u, ues)) == True{} : Bool} = (%Equal.sym(U32, key, k, ek) : {Tb.Table.has(S.Ue, k, S.Ues.put(_, u, ues)) == True{} : Bool}; Fq.put_has(k, u, ues))
      Inr{(hh, P.Bool.or_r(z, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))), hp))}

def Fq.put(+st: S.State, +k: U32, +acts: List<&2, N.Act>, +key: U32, +u: S.Ue, +ues: Tb.Table(S.Ue), +w: Bool, +z: Bool, +y: Bool, +ey: {U32.is_eq(key, k) == y : Bool}, +hs: {PF.Fs.wrote(st, key, S.Ue.phase(u), acts) == True{} : Bool}, +hq: {Bool.or(Bool.not(z), False{}) == True{} : Bool}, +e: {PH.Hs.rows(k, PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}, ues) == True{} : Bool}, +wi: Fq.WitIf(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ues, z)) -> Fq.Now(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts), Bool.or(y, w), S.Ues.put(key, u, ues), Bool.or(z, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))))):
  match y:
    case True{}:
      +ek = P.U32.eq_of_is_eq(key, k, ey)
      +hk : {PF.Fs.wrote(st, k, S.Ue.phase(u), acts) == True{} : Bool} = (%ek : {PF.Fs.wrote(st, _, S.Ue.phase(u), acts) == True{} : Bool}; hs)
      +r : PH.Rw = PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts)}
      +hc : {PH.Hs.rows(k, r, S.Ues.sift(S.Clear{key, u}, ues)) == True{} : Bool} = (%Equal.sym(U32, key, k, ek) : {PH.Hs.rows(k, r, S.Ues.sift(S.Clear{_, u}, ues)) == True{} : Bool}; PH.Hs.clear(k, r, u, ues))
      +hh = P.Bool.or_r(Bool.not(U32.is_eq(key, k)), PH.Hs.holds(r, S.Ue.phase(u)), hk)
      (P.Bool.and_intro(Bool.or(Bool.not(U32.is_eq(key, k)), PH.Hs.holds(r, S.Ue.phase(u))), PH.Hs.rows(k, r, S.Ues.sift(S.Clear{key, u}, ues)), hh, hc), Fq.put_wit(k, key, u, ues, z, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ek, Fq.okay_case(PF.Fs.ctx(st, k), PF.Fs.old(st, k), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), N.Acts.nas(k, acts), hk)))
    case False{}:
      +r : PH.Rw = PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}
      +hh = P.Bool.or_l(Bool.not(U32.is_eq(key, k)), PH.Hs.holds(r, S.Ue.phase(u)), (%Equal.sym(Bool, U32.is_eq(key, k), False{}, ey) : {Bool.not(_) == True{} : Bool}; {==}))
      (P.Bool.and_intro(Bool.or(Bool.not(U32.is_eq(key, k)), PH.Hs.holds(r, S.Ue.phase(u))), PH.Hs.rows(k, r, S.Ues.sift(S.Clear{key, u}, ues)), hh, PH.Hs.sift(k, r, S.Clear{key, u}, ues, e)), Fq.relay(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ues, z, S.Ues.put(key, u, ues), Bool.or(z, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u)))), wi, hq))

def Fq.del(+st: S.State, +k: U32, +acts: List<&2, N.Act>, +key: U32, +ues: Tb.Table(S.Ue), +w: Bool, +z: Bool, +y: Bool, +ey: {U32.is_eq(key, k) == y : Bool}, +hs: {PF.Fs.write(st, key, None{}, acts) == True{} : Bool}, +hq: {Bool.or(Bool.not(z), False{}) == True{} : Bool}, +e: {PH.Hs.rows(k, PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}, ues) == True{} : Bool}, +wi: Fq.WitIf(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ues, z)) -> Fq.Now(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts), Bool.or(y, w), S.Ues.del(key, ues), z):
  match y:
    case True{}:
      +ek = P.U32.eq_of_is_eq(key, k, ey)
      +hk : {PF.Fs.write(st, k, None{}, acts) == True{} : Bool} = (%ek : {PF.Fs.write(st, _, None{}, acts) == True{} : Bool}; hs)
      +r : PH.Rw = PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts)}
      ((%Equal.sym(U32, key, k, ek) : {PH.Hs.rows(k, r, S.Ues.sift(S.Except{_}, ues)) == True{} : Bool}; PH.Hs.except(k, r, ues)), Inl{Fq.wit_of(PF.Fs.ctx(st, k), None{}, N.Acts.nas(k, acts), hk)})
    case False{}:
      (PH.Hs.sift(k, PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}, S.Except{key}, ues, e), Fq.relay(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ues, z, S.Ues.del(key, ues), z, wi, hq))

def Fq.owe_wit(+w: Bool, +k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +key: U32, +psi: U32, +ues: Tb.Table(S.Ue), +z: Bool, +wi: Fq.WitIf(w, k, b, msgs, ues, z)) -> Fq.WitIf(w, k, b, msgs, S.Ues.owe(key, psi, ues), z):
  match w:
    case True{}:
      match wi:
        case Inl{+l}:
          Inl{l}
        case Inr{(+h, +ez)}:
          Inr{((%Equal.sym(Bool, Tb.Table.has(S.Ue, k, S.Ues.owe(key, psi, ues)), Tb.Table.has(S.Ue, k, ues), Fq.owe_has(k, key, psi, ues)) : {_ == True{} : Bool}; h), ez)}
    case False{}:
      Unit{}

def Fq.renewing_true(+tx: S.Tx) -> {PF.Fs.renewing(tx, True{}) == True{} : Bool}:
  match tx:
    case S.Put{key, ue}:
      {==}
    case S.Both{+a, +c}:
      (%Equal.sym(Bool, PF.Fs.renewing(a, True{}), True{}, Fq.renewing_true(a)) : {PF.Fs.renewing(c, _) == True{} : Bool}; Fq.renewing_true(c))
    case S.Keep{}:
      {==}
    case S.Rephase{key, p}:
      {==}
    case S.Owe{key, psi}:
      {==}
    case S.Del{key}:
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

# The first part may write rows unless a renewal's row is put already; the
# second, unless one is put already or by the first (PF.Fs.tail).
def Fq.hq_a(+z: Bool, +a: S.Tx, +c: S.Tx, +hq: {Bool.or(Bool.not(z), PF.Fs.tmute(S.Both{a, c})) == True{} : Bool}) -> {Bool.or(Bool.not(z), PF.Fs.tmute(a)) == True{} : Bool}:
  match z:
    case True{}:
      P.Bool.and_true_l(PF.Fs.tmute(a), PF.Fs.tmute(c), hq)
    case False{}:
      {==}

def Fq.hq_c(+z: Bool, +a: S.Tx, +c: S.Tx, +hq: {Bool.or(Bool.not(z), PF.Fs.tmute(S.Both{a, c})) == True{} : Bool}, +ht: {PF.Fs.tail(a, c) == True{} : Bool}) -> {Bool.or(Bool.not(PF.Fs.renewing(a, z)), PF.Fs.tmute(c)) == True{} : Bool}:
  match z:
    case True{}:
      (%Equal.sym(Bool, PF.Fs.renewing(a, True{}), True{}, Fq.renewing_true(a)) : {Bool.or(Bool.not(_), PF.Fs.tmute(c)) == True{} : Bool}; P.Bool.and_true_r(PF.Fs.tmute(a), PF.Fs.tmute(c), hq))
    case False{}:
      ht

def Fq.tx(+st: S.State, +k: U32, +acts: List<&2, N.Act>, +tx: S.Tx, +ues: Tb.Table(S.Ue), +w: Bool, +z: Bool, +hs: {PF.Fs.sealed(st, tx, acts) == True{} : Bool}, +hq: {Bool.or(Bool.not(z), PF.Fs.tmute(tx)) == True{} : Bool}, +e: {PH.Hs.rows(k, PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}, ues) == True{} : Bool}, +wi: Fq.WitIf(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), ues, z)) -> Fq.Now(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts), Fq.mode(k, tx, w), PT.Tk.ues(tx, ues), PF.Fs.renewing(tx, z)):
  match tx:
    case S.Rephase{+key, +p}:
      Fq.rephase(st, k, acts, key, p, ues, w, z, U32.is_eq(key, k), {==}, hs, hq, e, wi)
    case S.Put{+key, +u}:
      Fq.put(st, k, acts, key, u, ues, w, z, U32.is_eq(key, k), {==}, hs, hq, e, wi)
    case S.Del{+key}:
      Fq.del(st, k, acts, key, ues, w, z, U32.is_eq(key, k), {==}, hs, hq, e, wi)
    case S.Both{+a, +c}:
      +b = PF.Fs.ctx(st, k)
      +rb = PF.Fs.old(st, k)
  +rb = PF.Fs.old(st, k)
      +ms = N.Acts.nas(k, acts)
      +m1 = Fq.mode(k, a, w)
      +u1 = PT.Tk.ues(a, ues)
      +z1 = PF.Fs.renewing(a, z)
      +r1 = Fq.tx(st, k, acts, a, ues, w, z, PF.Fs.sealed_a(st, a, c, acts, hs), Fq.hq_a(z, a, c, hq), e, wi)
      Fq.tx(st, k, acts, c, u1, m1, z1, PF.Fs.sealed_b(st, a, c, acts, hs), Fq.hq_c(z, a, c, hq, PF.Fs.sealed_tail(st, a, c, acts, hs)), Fq.now_rows(k, b, rb, ms, m1, u1, z1, r1), Fq.now_wit(k, b, rb, ms, m1, u1, z1, r1))
    case S.Keep{}:
      (e, wi)
    case S.Owe{+key, +psi}:
      (PH.Hs.owe(k, PH.Fresh{PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.msgs_if(w, N.Acts.nas(k, acts))}, key, psi, ues, e), Fq.owe_wit(w, k, PF.Fs.ctx(st, k), N.Acts.nas(k, acts), key, psi, ues, z, wi))
    case S.PutSession{key, s}:
      (e, wi)
    case S.Revar{key, v}:
      (e, wi)
    case S.DelSession{key}:
      (e, wi)
    case S.Subs{subs}:
      (e, wi)
    case S.SetLink{link}:
      (e, wi)
    case S.BumpUe{bk}:
      (e, wi)
    case S.BumpSeq{n}:
      (e, wi)

# A transaction that never writes k sends k nothing
# ------------------------------------------------

def Fq.Off(+k: U32, +tx: S.Tx, +w: Bool) -> Data:
  Sigma<&2, &2, {PF.Fs.writes(k, tx) == False{} : Bool}, _ => {w == False{} : Bool}>

def Fq.off_writes(+k: U32, +tx: S.Tx, +w: Bool, +r: Fq.Off(k, tx, w)) -> {PF.Fs.writes(k, tx) == False{} : Bool}:
  match r:
    case (+x, y):
      x

def Fq.off_before(+k: U32, +tx: S.Tx, +w: Bool, +r: Fq.Off(k, tx, w)) -> {w == False{} : Bool}:
  match r:
    case (x, +y):
      y

def Fq.mode_off(+k: U32, +tx: S.Tx, +w: Bool, +e: {Fq.mode(k, tx, w) == False{} : Bool}) -> Fq.Off(k, tx, w):
  match tx:
    case S.Put{+key, u}:
      (P.Bool.or_false_l(U32.is_eq(key, k), w, e), P.Bool.or_false_r(U32.is_eq(key, k), w, e))
    case S.Rephase{+key, p}:
      (P.Bool.or_false_l(U32.is_eq(key, k), w, e), P.Bool.or_false_r(U32.is_eq(key, k), w, e))
    case S.Owe{key, psi}:
      ({==}, e)
    case S.Del{+key}:
      (P.Bool.or_false_l(U32.is_eq(key, k), w, e), P.Bool.or_false_r(U32.is_eq(key, k), w, e))
    case S.Both{+a, +c}:
      +m1 = Fq.mode(k, a, w)
      +rc = Fq.mode_off(k, c, m1, e)
      +ra = Fq.mode_off(k, a, w, Fq.off_before(k, c, m1, rc))
      (P.Bool.or_false(PF.Fs.writes(k, a), PF.Fs.writes(k, c), Fq.off_writes(k, a, w, ra), Fq.off_writes(k, c, m1, rc)), Fq.off_before(k, a, w, ra))
    case S.Keep{}:
      ({==}, e)
    case S.PutSession{key, s}:
      ({==}, e)
    case S.Revar{key, v}:
      ({==}, e)
    case S.DelSession{key}:
      ({==}, e)
    case S.Subs{subs}:
      ({==}, e)
    case S.SetLink{link}:
      ({==}, e)
    case S.BumpUe{bk}:
      ({==}, e)
    case S.BumpSeq{n}:
      ({==}, e)

def Fq.ne(+j: U32, +k: U32, +tx: S.Tx, +b: Bool, +eb: {U32.is_eq(j, k) == b : Bool}, +hj: {PF.Fs.writes(j, tx) == True{} : Bool}, +hk: {PF.Fs.writes(k, tx) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      +ej = P.U32.eq_of_is_eq(j, k, eb)
      +hw : {PF.Fs.writes(k, tx) == True{} : Bool} = (%ej : {PF.Fs.writes(_, tx) == True{} : Bool}; hj)
      Empty.absurd({True{} == False{} : Bool}, P.Refute.true_false(Equal.trans(Bool, True{}, PF.Fs.writes(k, tx), False{}, Equal.sym(Bool, PF.Fs.writes(k, tx), True{}, hw), hk)))
    case False{}:
      {==}

def Fq.unsent_one(+k: U32, +tx: S.Tx, +m: Maybe<&2, Sigma<&2, &2, U32, _ => B.Bytes()>>, +xs: List<&2, B.Bytes()>, +hk: {PF.Fs.writes(k, tx) == False{} : Bool}, +hj: {PF.Fs.sent(tx, m) == True{} : Bool}) -> {N.Acts.nas_to(k, m, xs) == xs : List<&2, B.Bytes()>}:
  match m:
    case None{}:
      {==}
    case Some{(+j, +x)}:
      +ne = Fq.ne(j, k, tx, U32.is_eq(j, k), {==}, hj, hk)
      (%Equal.sym(Bool, U32.is_eq(j, k), False{}, ne) : {N.Acts.nas_keep(x, xs, _) == xs : List<&2, B.Bytes()>}; {==})

def Fq.unsent(+k: U32, +tx: S.Tx, +acts: List<&2, N.Act>, +hk: {PF.Fs.writes(k, tx) == False{} : Bool}, +hs: {PF.Fs.sends(tx, acts) == True{} : Bool}) -> {N.Acts.nas(k, acts) == [] : List<&2, B.Bytes()>}:
  match acts:
    case Nil{}:
      {==}
    case +a <> +more:
      +h1 = P.Bool.and_true_l(PF.Fs.sent(tx, N.Act.nas(a)), PF.Fs.sends(tx, more), hs)
      +ih = Fq.unsent(k, tx, more, hk, P.Bool.and_true_r(PF.Fs.sent(tx, N.Act.nas(a)), PF.Fs.sends(tx, more), hs))
      Equal.trans(List<&2, B.Bytes()>, N.Acts.nas_to(k, N.Act.nas(a), N.Acts.nas(k, more)), N.Acts.nas(k, more), [], Fq.unsent_one(k, tx, N.Act.nas(a), N.Acts.nas(k, more), hk, h1), ih)

# Mute parts of a step
# --------------------

def Fq.drop_mute(+s: S.State, +assoc: U32) -> {PF.Fs.amute(K.Kernel.actions(R.Route.drop(s, assoc))) == True{} : Bool}:
  match s:
    case S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +left = S.Ues.drop_assoc(assoc, ues)
      +rows = S.Sessions.sift(S.SOrphan{left}, sessions)
      +o = Up.N4.deletions(rows, pfcp_seq)
      +st1 = S.Tx.apply(N.Out.tx(o), S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4})
      +kept = S.Sessions.sift(S.SOwned{left}, S.State.sessions(st1))
      PF.Fs.amute_app(N.Out.acts(o), N.Gone.cancels(sessions, kept), P.Bool.and_true_r(PF.Fs.tmute(N.Out.tx(o)), PF.Fs.amute(N.Out.acts(o)), PF.Fs.deletions_mute(rows, pfcp_seq)), PF.Fs.cancels_mute(sessions, kept))

def Fq.notes_mute(+ok: Bool) -> {PF.Fs.amute(Gsm.Gsm.deleted_notes(ok)) == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def Fq.resend_mute(+k1: U32, +t: S.Session, +p: S.SPhase, +request: B.Bytes(), +more: Bool) -> {PF.Fs.amute(N.Out.acts(Gsm.Gsm.resend_if(k1, t, p, request, (S.DelSession{k1}, [N.Note{F.Warn{}, "PFCP: no Session Deletion Response; deletion given up"}]), more))) == True{} : Bool}:
  match more:
    case True{}:
      {==}
    case False{}:
      {==}

def Fq.dphase_mute(+skey: U32, +msg: Pf.Msg, +p: S.SPhase) -> {PF.Fs.amute(N.Out.acts(Gsm.Gsm.deleted_phase(skey, msg, p))) == True{} : Bool}:
  match p:
    case S.Deleting{guard, request}:
      Fq.notes_mute(Up.N4.accepted(Up.N4.cause(msg)))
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

def Fq.deleted_mute(+msg: Pf.Msg, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>) -> {PF.Fs.amute(N.Out.acts(Gsm.Gsm.deleted(msg, m))) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{(+skey, +s)}:
      Fq.dphase_mute(skey, msg, S.Session.phase(s))

# Actions no NAS message to key goes in: none under key at all.
def Fq.keep_if(+k: U32, +key: U32, +nas: B.Bytes(), +p: Bool, +xs: List<&2, B.Bytes()>, +ne: {U32.is_eq(key, k) == False{} : Bool}) -> {N.Acts.nas_to(k, N.Act.nas_if(key, nas, p), xs) == xs : List<&2, B.Bytes()>}:
  match p:
    case True{}:
      (%Equal.sym(Bool, U32.is_eq(key, k), False{}, ne) : {N.Acts.nas_keep(nas, xs, _) == xs : List<&2, B.Bytes()>}; {==})
    case False{}:
      {==}

def Fq.spare_one(+k: U32, +a: N.Act, +xs: List<&2, B.Bytes()>, +h: {Bool.not(S.Maybe.same_u32(N.Act.ue(a), Some{k})) == True{} : Bool}) -> {N.Acts.nas_to(k, N.Act.nas(a), xs) == xs : List<&2, B.Bytes()>}:
  match a:
    case N.DlNas{assoc, stream, +key, ran_id, +nas}:
      Fq.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
    case N.Ics{assoc, stream, +key, ran_id, cfg, caps, k_gnb, +nas}:
      Fq.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
    case N.PduSetup{assoc, stream, +key, ran_id, psi, sst, +nas, transfer}:
      Fq.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
    case N.PduRelease{assoc, stream, +key, ran_id, psi, +nas}:
      Fq.keep_if(k, key, nas, Sec.Nas.is_protected(nas), xs, P.Bool.not_true(U32.is_eq(key, k), h))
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

def Fq.spare_nas(+k: U32, +acts: List<&2, N.Act>, +h: {N.Acts.spare(k, acts) == True{} : Bool}) -> {N.Acts.nas(k, acts) == [] : List<&2, B.Bytes()>}:
  match acts:
    case Nil{}:
      {==}
    case +a <> +more:
      +x = Bool.not(S.Maybe.same_u32(N.Act.ue(a), Some{k}))
      Equal.trans(List<&2, B.Bytes()>, N.Acts.nas_to(k, N.Act.nas(a), N.Acts.nas(k, more)), N.Acts.nas(k, more), [], Fq.spare_one(k, a, N.Acts.nas(k, more), P.Bool.and_true_l(x, N.Acts.spare(k, more), h)), Fq.spare_nas(k, more, P.Bool.and_true_r(x, N.Acts.spare(k, more), h)))

# From an outcome to the law
# --------------------------

def Fq.Law(+st: S.State, +k: U32, +o: N.Step()) -> Type:
  N.Fresh.Law(PF.Fs.ctx(st, k), PF.Fs.old(st, k), S.Ue.nas(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(o)))), S.Ue.retired(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(o)))), N.Acts.nas(k, K.Kernel.actions(o)))

def Fq.fin_nil(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +ms: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool, +e: {PH.Hs.rows(k, PH.Fresh{b, rb, []}, ues) == True{} : Bool}, +en: {ms == [] : List<&2, B.Bytes()>}) -> Fq.Fin(k, b, rb, ms, ues, z):
  +sn = Equal.sym(List<&2, B.Bytes()>, ms, [], en)
  ((%sn : {PH.Hs.rows(k, PH.Fresh{b, rb, _}, ues) == True{} : Bool}; e), Inl{(%sn : N.Fresh.Left(b, _); Fq.nil_wit(b))})

def Fq.fin_mode(+k: U32, +tx: S.Tx, +acts: List<&2, N.Act>, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +m: Bool, +em: {Fq.mode(k, tx, False{}) == m : Bool}, +hs: {PF.Fs.sends(tx, acts) == True{} : Bool}, +ues: Tb.Table(S.Ue), +z: Bool, +r: Fq.Now(k, b, rb, N.Acts.nas(k, acts), m, ues, z)) -> Fq.Fin(k, b, rb, N.Acts.nas(k, acts), ues, z):
  match m:
    case True{}:
      r
    case False{}:
      +off = Fq.mode_off(k, tx, False{}, em)
      Fq.fin_nil(k, b, rb, N.Acts.nas(k, acts), ues, z, Fq.now_rows(k, b, rb, N.Acts.nas(k, acts), False{}, ues, z, r), Fq.unsent(k, tx, acts, Fq.off_writes(k, tx, False{}, off), hs))

def Fq.fin_tx(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +tx: S.Tx, +acts: List<&2, N.Act>, +hn: {PF.Fs.nas(st, tx, acts) == True{} : Bool}) -> Fq.Fin(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, acts), PT.Tk.ues(tx, S.State.ues(st)), PF.Fs.renewing(tx, False{})):
  +e0 = PH.Nc.base(k, S.State.ues(st), PH.Kept{}, eu)
  +r = Fq.tx(st, k, acts, tx, S.State.ues(st), False{}, False{}, PF.Fs.sealed_of(st, tx, acts, hn), {==}, e0, Unit{})
  Fq.fin_mode(k, tx, acts, PF.Fs.ctx(st, k), PF.Fs.old(st, k), Fq.mode(k, tx, False{}), {==}, PF.Fs.sends_of(st, tx, acts, hn), PT.Tk.ues(tx, S.State.ues(st)), PF.Fs.renewing(tx, False{}), r)

def Fq.fin_of(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +tx: S.Tx, +acts: List<&2, N.Act>, +hn: {PF.Fs.nas(st, tx, acts) == True{} : Bool}) -> Fq.Fin(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, (tx, acts)))), S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts)))), PF.Fs.renewing(tx, False{})):
  +b = PF.Fs.ctx(st, k)
  +rb = PF.Fs.old(st, k)
  +g = N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))
  +t1 = PT.Tk.ues(tx, S.State.ues(st))
  +sr = Equal.sym(Tb.Table(S.Ue), S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts)))), t1, PT.Tk.render(st, (tx, acts)))
  +eg = Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, acts, g)), N.Acts.nas(k, acts), PF.Fs.nas_mute_r(k, acts, g, PF.Fs.gone_mute(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))))
  (%sr : Fq.Fin(k, b, rb, N.Acts.nas(k, List.append(&2, N.Act, acts, g)), _, PF.Fs.renewing(tx, False{})); (%eg : Fq.Fin(k, b, rb, _, t1, PF.Fs.renewing(tx, False{})); Fq.fin_tx(st, k, eu, tx, acts, hn)))

def Fq.unique_nas(+st: S.State, +tx: S.Tx, +acts: List<&2, N.Act>, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +h: {PF.Fs.ok(st, tx, acts) == True{} : Bool}) -> {PF.Fs.nas(st, tx, acts) == True{} : Bool}:
  PH.Nc.unique_or(st, PF.Fs.nas(st, tx, acts), eu, h)

def Fq.fin_out(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +o: N.GOut(), +h: {PL.Lv.ok(st, o) == True{} : Bool}) -> Fq.Fin(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, o))), S.State.ues(K.Kernel.state(N.Step.of(st, o))), PF.Fs.renewing(N.Out.tx(o), False{})):
  match o:
    case (+tx, +acts):
      Fq.fin_of(st, k, eu, tx, acts, Fq.unique_nas(st, tx, acts, eu, PL.Lv.does_fs(st, tx, acts, PL.Lv.homed(st, tx, S.State.ues(st)), h)))

# Where k has no row after the step, it was no renewal's.
def Fq.left(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool, +wt: Fq.Wit(k, b, msgs, ues, z), +em: {Tb.Table.get(S.Ue, k, ues) == None{} : Maybe<&2, S.Ue>}) -> N.Fresh.Left(b, msgs):
  match wt:
    case Inl{+l}:
      l
    case Inr{(+h, ez)}:
      Empty.absurd(N.Fresh.Left(b, msgs), P.Refute.bool((%em : {Tb.Table.present(S.Ue, _) == True{} : Bool}; h)))

def Fq.law_rows(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool, +e: {PH.Hs.rows(k, PH.Fresh{b, rb, msgs}, ues) == True{} : Bool}, +wt: Fq.Wit(k, b, msgs, ues, z), +m: Maybe<&2, S.Ue>, +em: {Tb.Table.get(S.Ue, k, ues) == m : Maybe<&2, S.Ue>}) -> N.Fresh.Law(b, rb, S.Ue.nas(m), S.Ue.retired(m), msgs):
  match m:
    case None{}:
      Fq.left(k, b, msgs, ues, z, wt, em)
    case Some{+v}:
      Fq.law_okay(b, rb, S.Phase.nas(S.Ue.phase(v)), S.Phase.retired(S.Ue.phase(v)), msgs, PH.Nc.found(k, PH.Fresh{b, rb, msgs}, ues, e, v, em))

def Fq.law_fin(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +ues: Tb.Table(S.Ue), +z: Bool, +f: Fq.Fin(k, b, rb, msgs, ues, z)) -> N.Fresh.Law(b, rb, S.Ue.nas(Tb.Table.get(S.Ue, k, ues)), S.Ue.retired(Tb.Table.get(S.Ue, k, ues)), msgs):
  match f:
    case (+e, +wt):
      Fq.law_rows(k, b, rb, msgs, ues, z, e, wt, Tb.Table.get(S.Ue, k, ues), {==})

def Fq.out(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +o: N.GOut(), +h: {PL.Lv.ok(st, o) == True{} : Bool}) -> Fq.Law(st, k, N.Step.of(st, o)):
  Fq.law_fin(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, o))), S.State.ues(K.Kernel.state(N.Step.of(st, o))), PF.Fs.renewing(N.Out.tx(o), False{}), Fq.fin_out(st, k, eu, o, h))

# A session the UPF settles: its guard's stop in front.
def Fq.settled(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +k1: U32, +tx: S.Tx, +more: List<&2, N.Act>, +h: {PL.Lv.ok(st, (tx, more)) == True{} : Bool}) -> Fq.Law(st, k, N.Step.of(st, (tx, N.TimerCancel{k1} <> more))):
  +acts : List<&2, N.Act> = N.TimerCancel{k1} <> more
  +hn = PF.Fs.cons(st, tx, N.TimerCancel{k1}, more, Fq.unique_nas(st, tx, more, eu, PL.Lv.does_fs(st, tx, more, PL.Lv.homed(st, tx, S.State.ues(st)), h)), {==})
  Fq.law_fin(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, K.Kernel.actions(N.Step.of(st, (tx, acts)))), S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts)))), PF.Fs.renewing(tx, False{}), Fq.fin_of(st, k, eu, tx, acts, hn))

# The session side writes no context and sends no NAS message.
def Fq.sx(+st: S.State, +k: U32, +o: N.GOut(), +hx: {PW.Sx.only(N.Out.tx(o)) == True{} : Bool}, +hm: {PF.Fs.amute(N.Out.acts(o)) == True{} : Bool}) -> Fq.Law(st, k, N.Step.of(st, o)):
  match o:
    case (+tx, +acts):
      +b = PF.Fs.ctx(st, k)
      +rb = PF.Fs.old(st, k)
  +rb = PF.Fs.old(st, k)
      +g = N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))
      +xs = List.append(&2, N.Act, acts, g)
      +en = PF.Fs.amute_nas(k, xs, PF.Fs.amute_app(acts, g, hm, PF.Fs.gone_mute(S.Tx.keeps_sessions(tx), S.State.sessions(st), S.State.sessions(S.Tx.apply(tx, st)))))
      +after = S.State.ues(K.Kernel.state(N.Step.of(st, (tx, acts))))
      +er = Equal.trans(Tb.Table(S.Ue), after, PT.Tk.ues(tx, S.State.ues(st)), S.State.ues(st), PT.Tk.render(st, (tx, acts)), PT.Tk.ues_sx(tx, S.State.ues(st), hx))
      (%Equal.sym(Tb.Table(S.Ue), after, S.State.ues(st), er) : N.Fresh.Law(b, rb, S.Ue.nas(Tb.Table.get(S.Ue, k, _)), S.Ue.retired(Tb.Table.get(S.Ue, k, _)), N.Acts.nas(k, xs)); (%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, xs), [], en) : N.Fresh.Law(b, rb, b, S.Ue.retired(Tb.Table.get(S.Ue, k, S.State.ues(st))), _); Fq.law_holds(b, rb, b, S.Ue.retired(Tb.Table.get(S.Ue, k, S.State.ues(st))), [], PF.Fs.holds_self(b))))

# Nothing written, nothing sent to k.
def Fq.keep(+st: S.State, +k: U32, +acts: List<&2, N.Act>, +h: {N.Acts.spare(k, acts) == True{} : Bool}) -> Fq.Law(st, k, (st, acts)):
  +b = PF.Fs.ctx(st, k)
  +rb = PF.Fs.old(st, k)
  +r = S.Ue.retired(Tb.Table.get(S.Ue, k, S.State.ues(st)))
  (%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, acts), [], Fq.spare_nas(k, acts, h)) : N.Fresh.Law(b, rb, b, r, _); Fq.law_holds(b, rb, b, r, [], PF.Fs.holds_self(b)))

# An association's contexts re-initialised: the handovers it takes part in
# end (an outcome), then its contexts go, with no NAS message.
def Fq.drop_fin(+s: S.State, +assoc: U32, +k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +ms0: List<&2, N.Act>, +z: Bool, +f: Fq.Fin(k, b, rb, N.Acts.nas(k, ms0), S.State.ues(s), z), +ez: {z == False{} : Bool}) -> Fq.Fin(k, b, rb, N.Acts.nas(k, List.append(&2, N.Act, ms0, K.Kernel.actions(R.Route.drop(s, assoc)))), S.State.ues(K.Kernel.state(R.Route.drop(s, assoc))), z):
  match f:
    case (+e, +w0):
      +wt = Fq.unpin(k, b, N.Acts.nas(k, ms0), S.State.ues(s), z, w0, (%Equal.sym(Bool, z, False{}, ez) : {Bool.or(Bool.not(_), False{}) == True{} : Bool}; {==}))
      +d = K.Kernel.actions(R.Route.drop(s, assoc))
      +sn = Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, ms0, d)), N.Acts.nas(k, ms0), PF.Fs.nas_mute_r(k, ms0, d, Fq.drop_mute(s, assoc)))
      ((%sn : {PH.Hs.rows(k, PH.Fresh{b, rb, _}, S.State.ues(K.Kernel.state(R.Route.drop(s, assoc)))) == True{} : Bool}; PH.Hs.drop_rows(s, assoc, k, PH.Fresh{b, rb, N.Acts.nas(k, ms0)}, e)), Inl{(%sn : N.Fresh.Left(b, _); wt)})

# The reset's handover part only rephases (PL.Lv.quiet), so no renewal's
# row is put before the association's rows go.
def Fq.reset(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +assoc: U32) -> Fq.Fin(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, N.Step.acts(R.Route.reset(st, assoc))), S.State.ues(N.Step.state(R.Route.reset(st, assoc))), PF.Fs.renewing(N.Out.tx(Ho.Ho.down(st, assoc)), False{})):
  +o = Ho.Ho.down(st, assoc)
  +s1 = N.Step.of(st, o)
  +hq = P.Bool.and_true_r(PL.Lv.okf(st, o), PL.Lv.quiet(N.Out.tx(o)), PL.Lw.ho_down_q(st, assoc))
  Fq.drop_fin(N.Step.state(s1), assoc, k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Step.acts(s1), PF.Fs.renewing(N.Out.tx(o), False{}), Fq.fin_out(st, k, eu, o, PL.Lw.ho_down(st, assoc)), PL.Lv.quiet_renewing(False{}, N.Out.tx(o), hq))

def Fq.down(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +assoc: U32) -> Fq.Law(st, k, R.Route.down(st, assoc)):
  +rs = R.Route.reset(st, assoc)
  Fq.law_fin(k, PF.Fs.ctx(st, k), PF.Fs.old(st, k), N.Acts.nas(k, N.Step.acts(rs)), S.State.ues(N.Step.state(rs)), PF.Fs.renewing(N.Out.tx(Ho.Ho.down(st, assoc)), False{}), Fq.reset(st, k, eu, assoc))

def Fq.assocs_fin(+k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +ms: List<&2, B.Bytes()>, +z: Bool, +x: S.State, +as: Tb.Table(B.Bytes()), +f: Fq.Fin(k, b, rb, ms, S.State.ues(x), z)) -> Fq.Fin(k, b, rb, ms, S.State.ues(S.State.with_assocs(x, as)), z):
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      f

# NG Setup: the association's contexts re-initialised, then it is set up,
# its answer carrying no message to a UE.
def Fq.ready(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +assoc: U32, +id: B.Bytes(), +ok: Bool, +acts: List<&2, N.Act>, +sp: {N.Acts.spare(k, acts) == True{} : Bool}) -> Fq.Law(st, k, (S.State.ready(N.Step.state(R.Route.reset(st, assoc)), assoc, id, ok), List.append(&2, N.Act, N.Step.acts(R.Route.reset(st, assoc)), acts))):
  +b = PF.Fs.ctx(st, k)
  +rb = PF.Fs.old(st, k)
  +rs = R.Route.reset(st, assoc)
  +x = N.Step.state(rs)
  +ms = N.Acts.nas(k, N.Step.acts(rs))
  +x2 = S.State.ready(x, assoc, id, ok)
  +e2 : {List.append(&2, B.Bytes(), ms, N.Acts.nas(k, acts)) == ms : List<&2, B.Bytes()>} = (%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, acts), [], Fq.spare_nas(k, acts, sp)) : {List.append(&2, B.Bytes(), ms, _) == ms : List<&2, B.Bytes()>}; PF.Fs.app_nil(ms))
  +en = Equal.trans(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, N.Step.acts(rs), acts)), List.append(&2, B.Bytes(), ms, N.Acts.nas(k, acts)), ms, PF.Fs.nas_app(k, N.Step.acts(rs), acts), e2)
  +z = PF.Fs.renewing(N.Out.tx(Ho.Ho.down(st, assoc)), False{})
  h = Fq.law_fin(k, b, rb, ms, S.State.ues(x2), z, Fq.assocs_fin(k, b, rb, ms, z, x, S.Assocs.set(assoc, id, S.State.assocs(x), ok), Fq.reset(st, k, eu, assoc)))
  (%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, N.Step.acts(rs), acts)), ms, en) : N.Fresh.Law(b, rb, S.Ue.nas(Tb.Table.get(S.Ue, k, S.State.ues(x2))), S.Ue.retired(Tb.Table.get(S.Ue, k, S.State.ues(x2))), _); h)

# Configuration writes no context; what it asks the UPF is mute.
def Fq.step_nas(+s: S.State, +o: N.GOut(), +k: U32, +hm: {PF.Fs.amute(N.Out.acts(o)) == True{} : Bool}) -> {N.Acts.nas(k, K.Kernel.actions(N.Step.of(s, o))) == [] : List<&2, B.Bytes()>}:
  match o:
    case (+tx, +acts):
      PF.Fs.amute_nas(k, List.append(&2, N.Act, acts, N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(s), S.State.sessions(S.Tx.apply(tx, s)))), PF.Fs.amute_app(acts, N.Gone.when(S.Tx.keeps_sessions(tx), S.State.sessions(s), S.State.sessions(S.Tx.apply(tx, s))), hm, PF.Fs.gone_mute(S.Tx.keeps_sessions(tx), S.State.sessions(s), S.State.sessions(S.Tx.apply(tx, s)))))

def Fq.config_fin(+complete: Bool, +st: S.State, +tlvs: List<&2, T.Tlv>, +entropy: B.Bytes(), +k: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +rb: Maybe<&2, Sec.Nas.Ctx>, +e: {PH.Hs.rows(k, PH.Fresh{b, rb, []}, S.State.ues(st)) == True{} : Bool}) -> Fq.Fin(k, b, rb, N.Acts.nas(k, K.Kernel.actions(K.Kernel.config(complete, st, tlvs, entropy))), S.State.ues(K.Kernel.state(K.Kernel.config(complete, st, tlvs, entropy))), False{}):
  match complete:
    case False{}:
      Fq.fin_nil(k, b, rb, [], S.State.ues(st), False{}, e, {==})
    case True{}:
      match st:
        case S.State{config, subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, n4}:
          +cfg = S.Cfg.of(tlvs)
          +st2 : S.State = S.State{Some{cfg}, Au.Subscribers.of(S.Cfg.subscribers(cfg)), assocs, ues, sessions, pfcp_seq, next_ue, S.N4{List.take(&2, U32, entropy, 4n), S.Idle{}}}
          +o = N.Out.also(Up.N4.start(st2), [N.Note{F.Info{}, "Config: loaded; PFCP association requested"}])
          Fq.fin_nil(k, b, rb, N.Acts.nas(k, K.Kernel.actions(N.Step.of(st2, o))), ues, False{}, e, Fq.step_nas(st2, o, k, {==}))

def Fq.config(+st: S.State, +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +complete: Bool, +tlvs: List<&2, T.Tlv>, +entropy: B.Bytes()) -> Fq.Law(st, k, K.Kernel.config(complete, st, tlvs, entropy)):
  +b = PF.Fs.ctx(st, k)
  +rb = PF.Fs.old(st, k)
  +x = K.Kernel.config(complete, st, tlvs, entropy)
  Fq.law_fin(k, b, rb, N.Acts.nas(k, K.Kernel.actions(x)), S.State.ues(K.Kernel.state(x)), False{}, Fq.config_fin(complete, st, tlvs, entropy, k, b, rb, PH.Nc.base(k, S.State.ues(st), PH.Kept{}, eu)))

def Fq.step(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +k: U32, +eu: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}) -> Fq.Law(st, k, K.Kernel.step(st, ev, entropy)):
  PL.Dw.walk(o => Fq.Law(st, k, o), o => Fq.Law(st, k, N.Step.of(st, o)), st, ev, entropy, +acts => sp => tc => nr => Fq.keep(st, k, acts, sp(k)), +assoc => ns => +id => +ok => +acts => sp => tc => nr => Fq.ready(st, k, eu, assoc, id, ok, acts, sp(k)), +tlvs => Fq.config(st, k, eu, S.Cfg.complete(tlvs), tlvs, entropy), +assoc => Fq.down(st, k, eu, assoc), o => h => h, +o => +h => Fq.out(st, k, eu, o, h), +k1 => +t => +g => +r => ek => eu2 => em => ep => Fq.sx(st, k, Gsm.Gsm.expired(st, k1, t, S.Deleting{g, r}), PH.Nc.resend_sx(k1, t, S.Deleting{S.Guard{U32.add(S.Guard.retries(g), 1)}, r}, r, U32.is_lt(S.Guard.retries(g), Up.N4.n1())), Fq.resend_mute(k1, t, S.Deleting{S.Guard{U32.add(S.Guard.retries(g), 1)}, r}, r, U32.is_lt(S.Guard.retries(g), Up.N4.n1()))), +len => +bytes => +msg => +rest => ev2 => er => ek => Fq.sx(st, k, Gsm.Gsm.deleted(msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st))), PH.Nc.deleted_sx(msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st))), Fq.deleted_mute(msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)))), +k1 => +tx => +more => ekd => eh => h => Fq.settled(st, k, eu, k1, tx, more, h))

def L.nas_sec.downlink_fresh(st, ev, entropy, k, eu):
  Fq.step(st, ev, entropy, k, eu)
