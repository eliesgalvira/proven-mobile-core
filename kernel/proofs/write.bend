import Base
import ../bytes.bend as B
import ../table.bend as Tb
import ../state.bend as S
import ../amf/ngap.bend as N
import ../nas/security.bend as Sec
import ../smf/gsm.bend as Gsm
import ./lib.bend as P
import ./takeover.bend as PT

# Releases owed
# -------------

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

# What holds of the releases a phase owes, and of them with one added, holds
# after a release owed.
def Ow.phase_grows(-f: List<&2, U32> -> Bool, +p: S.Phase, +q: U32, +h: {f(S.Phase.owed(p)) == True{} : Bool}, g: @o:List<&2, U32> -> {f(o) == True{} : Bool} -> {f(S.Owed.add(q, o)) == True{} : Bool}) -> {f(S.Phase.owed(S.Phase.owe(p, q))) == True{} : Bool}:
  match p:
    case S.Handover{ctx, nh, source, leg, +owed}:
      g(owed, h)
    case S.Renewing{guard, ctx, nh, S.Rekey{o, +owed}}:
      g(owed, h)
    case S.Renewing{guard, ctx, nh, S.Challenge{av, rs}}:
      h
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
    case S.Switching{ctx, nh, released}:
      h
    case S.Releasing{guard}:
      h

def Ow.phase_once(+p: S.Phase, +q: U32, +h: {S.Phase.owed_once(p) == True{} : Bool}) -> {S.Phase.owed_once(S.Phase.owe(p, q)) == True{} : Bool}:
  Ow.phase_grows(o => S.Owed.distinct(o), p, q, h, +o => e => Ow.distinct_add(q, o, e))

def Ow.phase_keep(+p: S.Phase, +psi: U32, +q: U32, +h: {S.Phase.owes(p, psi) == True{} : Bool}) -> {S.Phase.owes(S.Phase.owe(p, q), psi) == True{} : Bool}:
  Ow.phase_grows(o => S.Owed.has(psi, o), p, q, h, +o => e => Ow.add_keep(psi, q, o, e))


# What a step leaves under a key, judged
# --------------------------------------
# Each write of a context is judged by the row m0 its key held before the
# step, the row u it leaves and the security protected NAS messages the step's
# actions carry to the key (Wr.ok): what the messages are sealed under
# (N.Fresh.okay), what becomes of the releases the row before owed (Wr.paid),
# what may go to a row left waiting (Wr.hushed, Wr.heeds), and what a row
# keeps being where the one before was: identified, owing each release once,
# last sent its renewal's Security Mode Command.

# Each release owed before is still owed, or went to the UE, or no NAS
# message can go to it any more.
def Wr.settled(+x: U32, +p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>) -> Bool:
  Bool.or(S.Phase.owes(p, x), Bool.or(S.Phase.deaf(p), Gsm.Gsm.released_under(b, x, msgs)))

def Wr.paid(xs: List<&2, U32>, +p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> more:
      Bool.and(Wr.settled(x, p, b, msgs), Wr.paid(more, p, b, msgs))

# No message goes to a row left in N2 handover.
def Wr.hushed(+u: S.Ue, +msgs: List<&2, B.Bytes()>) -> Bool:
  Bool.or(S.Phase.steady(S.Ue.phase(u)), List.is_empty(&2, B.Bytes(), msgs))

# To one left in a renewal's pending Security Mode, only its command again.
def Wr.heeds(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>) -> Bool:
  Bool.and(N.Fresh.same_command(m0, Some{u}), Bool.and(N.Fresh.commanded(Some{u}), N.Fresh.command_only(Some{u}, msgs)))

def Wr.kept(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>) -> Bool:
  Bool.and(Bool.or(S.Ue.identified(Some{u}), Bool.not(S.Ue.identified(m0))), Bool.and(Bool.or(S.Phase.owed_once(S.Ue.phase(u)), Bool.not(S.Ue.owed_once(m0))), Bool.or(Wr.heeds(m0, u, msgs), Bool.not(N.Fresh.commanded(m0)))))

def Wr.row(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>) -> Bool:
  Bool.and(Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs), Bool.and(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs)))

def Wr.ok(+m0: Maybe<&2, S.Ue>, m: Maybe<&2, S.Ue>, +msgs: List<&2, B.Bytes()>) -> Bool:
  match m:
    case None{}:
      N.Fresh.holds(S.Ue.nas(m0), None{}, msgs)
    case Some{+u}:
      Bool.and(N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), msgs), Wr.row(m0, u, msgs))

def Wr.rephased(m: Maybe<&2, S.Ue>, p: S.Phase, +sent: Maybe<&2, S.Sent>) -> Maybe<&2, S.Ue>:
  match m:
    case None{}:
      None{}
    case Some{u}:
      Some{S.Ue.turned(u, p, sent)}

def Wr.ok_intro(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +hf: {N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), msgs) == True{} : Bool}, +hr: {Wr.row(m0, u, msgs) == True{} : Bool}) -> {Wr.ok(m0, Some{u}, msgs) == True{} : Bool}:
  P.Bool.and_intro(N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), msgs), Wr.row(m0, u, msgs), hf, hr)

def Wr.ok_fresh(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.ok(m0, Some{u}, msgs) == True{} : Bool}) -> {N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), msgs) == True{} : Bool}:
  P.Bool.and_true_l(N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), msgs), Wr.row(m0, u, msgs), h)

def Wr.ok_row(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.ok(m0, Some{u}, msgs) == True{} : Bool}) -> {Wr.row(m0, u, msgs) == True{} : Bool}:
  P.Bool.and_true_r(N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Ue.phase(u)), S.Phase.retired(S.Ue.phase(u)), msgs), Wr.row(m0, u, msgs), h)

def Wr.row_paid(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.row(m0, u, msgs) == True{} : Bool}) -> {Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs) == True{} : Bool}:
  P.Bool.and_true_l(Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs), Bool.and(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs)), h)

def Wr.row_hushed(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.row(m0, u, msgs) == True{} : Bool}) -> {Wr.hushed(u, msgs) == True{} : Bool}:
  P.Bool.and_true_l(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs), P.Bool.and_true_r(Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs), Bool.and(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs)), h))

def Wr.row_kept(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.row(m0, u, msgs) == True{} : Bool}) -> {Wr.kept(m0, u, msgs) == True{} : Bool}:
  P.Bool.and_true_r(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs), P.Bool.and_true_r(Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs), Bool.and(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs)), h))

# What holds of a row where it held of the one before.
def Wr.given(+s: Bool, +k: Bool, f: {s == True{} : Bool} -> {k == True{} : Bool}) -> {Bool.or(k, Bool.not(s)) == True{} : Bool}:
  match s:
    case True{}:
      P.Bool.or_l(k, False{}, f({==}))
    case False{}:
      P.Bool.or_r(k, True{}, {==})

def Wr.then(+s: Bool, +k: Bool, +h: {Bool.or(k, Bool.not(s)) == True{} : Bool}, +e: {s == True{} : Bool}) -> {k == True{} : Bool}:
  P.Bool.or_true_l(k, Bool.not(s), (%Equal.sym(Bool, s, True{}, e) : {Bool.not(_) == False{} : Bool}; {==}), h)

def Wr.identified(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.kept(m0, u, msgs) == True{} : Bool}, +e: {S.Ue.identified(m0) == True{} : Bool}) -> {S.Ue.identified(Some{u}) == True{} : Bool}:
  Wr.then(S.Ue.identified(m0), S.Ue.identified(Some{u}), P.Bool.and_true_l(Bool.or(S.Ue.identified(Some{u}), Bool.not(S.Ue.identified(m0))), Bool.and(Bool.or(S.Phase.owed_once(S.Ue.phase(u)), Bool.not(S.Ue.owed_once(m0))), Bool.or(Wr.heeds(m0, u, msgs), Bool.not(N.Fresh.commanded(m0)))), h), e)

def Wr.once(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.kept(m0, u, msgs) == True{} : Bool}, +e: {S.Ue.owed_once(m0) == True{} : Bool}) -> {S.Phase.owed_once(S.Ue.phase(u)) == True{} : Bool}:
  +o = Bool.or(S.Phase.owed_once(S.Ue.phase(u)), Bool.not(S.Ue.owed_once(m0)))
  +c = Bool.or(Wr.heeds(m0, u, msgs), Bool.not(N.Fresh.commanded(m0)))
  Wr.then(S.Ue.owed_once(m0), S.Phase.owed_once(S.Ue.phase(u)), P.Bool.and_true_l(o, c, P.Bool.and_true_r(Bool.or(S.Ue.identified(Some{u}), Bool.not(S.Ue.identified(m0))), Bool.and(o, c), h)), e)

def Wr.heeded(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.kept(m0, u, msgs) == True{} : Bool}, +e: {N.Fresh.commanded(m0) == True{} : Bool}) -> {Wr.heeds(m0, u, msgs) == True{} : Bool}:
  +o = Bool.or(S.Phase.owed_once(S.Ue.phase(u)), Bool.not(S.Ue.owed_once(m0)))
  +c = Bool.or(Wr.heeds(m0, u, msgs), Bool.not(N.Fresh.commanded(m0)))
  Wr.then(N.Fresh.commanded(m0), Wr.heeds(m0, u, msgs), P.Bool.and_true_r(o, c, P.Bool.and_true_r(Bool.or(S.Ue.identified(Some{u}), Bool.not(S.Ue.identified(m0))), Bool.and(o, c), h)), e)

def Wr.row_intro(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +hp: {Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs) == True{} : Bool}, +hh: {Wr.hushed(u, msgs) == True{} : Bool}, hi: {S.Ue.identified(m0) == True{} : Bool} -> {S.Ue.identified(Some{u}) == True{} : Bool}, ho: {S.Ue.owed_once(m0) == True{} : Bool} -> {S.Phase.owed_once(S.Ue.phase(u)) == True{} : Bool}, hc: {N.Fresh.commanded(m0) == True{} : Bool} -> {Wr.heeds(m0, u, msgs) == True{} : Bool}) -> {Wr.row(m0, u, msgs) == True{} : Bool}:
  +i = Bool.or(S.Ue.identified(Some{u}), Bool.not(S.Ue.identified(m0)))
  +o = Bool.or(S.Phase.owed_once(S.Ue.phase(u)), Bool.not(S.Ue.owed_once(m0)))
  +c = Bool.or(Wr.heeds(m0, u, msgs), Bool.not(N.Fresh.commanded(m0)))
  P.Bool.and_intro(Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs), Bool.and(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs)), hp, P.Bool.and_intro(Wr.hushed(u, msgs), Wr.kept(m0, u, msgs), hh, P.Bool.and_intro(i, Bool.and(o, c), Wr.given(S.Ue.identified(m0), S.Ue.identified(Some{u}), hi), P.Bool.and_intro(o, c, Wr.given(S.Ue.owed_once(m0), S.Phase.owed_once(S.Ue.phase(u)), ho), Wr.given(N.Fresh.commanded(m0), Wr.heeds(m0, u, msgs), hc)))))

# The releases owed before
# ------------------------

def Wr.paid_nil(xs: List<&2, U32>, +p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +e: {List.is_empty(&2, U32, xs) == True{} : Bool}) -> {Wr.paid(xs, p, b, msgs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      Empty.absurd({Wr.paid(x <> more, p, b, msgs) == True{} : Bool}, P.Refute.bool(e))

def Wr.paid_deaf(xs: List<&2, U32>, +p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +e: {S.Phase.deaf(p) == True{} : Bool}) -> {Wr.paid(xs, p, b, msgs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      +g = Gsm.Gsm.released_under(b, x, msgs)
      P.Bool.and_intro(Wr.settled(x, p, b, msgs), Wr.paid(more, p, b, msgs), P.Bool.or_r(S.Phase.owes(p, x), Bool.or(S.Phase.deaf(p), g), P.Bool.or_l(S.Phase.deaf(p), g, e)), Wr.paid_deaf(more, p, b, msgs, e))

# Every identity of xs is one of ys.
def Wr.within(xs: List<&2, U32>, +ys: List<&2, U32>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> more:
      Bool.and(S.Owed.has(x, ys), Wr.within(more, ys))

def Wr.within_cons(xs: List<&2, U32>, +y: U32, +ys: List<&2, U32>, +h: {Wr.within(xs, ys) == True{} : Bool}) -> {Wr.within(xs, y <> ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      P.Bool.and_intro(S.Owed.has(x, y <> ys), Wr.within(more, y <> ys), P.Bool.or_r(U32.is_eq(y, x), S.Owed.has(x, ys), P.Bool.and_true_l(S.Owed.has(x, ys), Wr.within(more, ys), h)), Wr.within_cons(more, y, ys, P.Bool.and_true_r(S.Owed.has(x, ys), Wr.within(more, ys), h)))

def Wr.within_self(xs: List<&2, U32>) -> {Wr.within(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      P.Bool.and_intro(S.Owed.has(x, x <> more), Wr.within(more, x <> more), P.Bool.or_l(U32.is_eq(x, x), S.Owed.has(x, more), P.U32.is_eq_refl(x)), Wr.within_cons(more, x, more, Wr.within_self(more)))

def Wr.within_add(xs: List<&2, U32>, +q: U32, +ys: List<&2, U32>, +h: {Wr.within(xs, ys) == True{} : Bool}) -> {Wr.within(xs, S.Owed.add(q, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      P.Bool.and_intro(S.Owed.has(x, S.Owed.add(q, ys)), Wr.within(more, S.Owed.add(q, ys)), Ow.add_keep(x, q, ys, P.Bool.and_true_l(S.Owed.has(x, ys), Wr.within(more, ys), h)), Wr.within_add(more, q, ys, P.Bool.and_true_r(S.Owed.has(x, ys), Wr.within(more, ys), h)))

def Wr.within_all(zs: List<&2, U32>, +xs: List<&2, U32>, +ys: List<&2, U32>, +h: {Wr.within(xs, ys) == True{} : Bool}) -> {Wr.within(xs, S.Owed.add_all(zs, ys)) == True{} : Bool}:
  match zs:
    case Nil{}:
      h
    case +z <> +rest:
      Wr.within_all(rest, xs, S.Owed.add(z, ys), Wr.within_add(xs, z, ys, h))

def Wr.paid_within(xs: List<&2, U32>, +p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {Wr.within(xs, S.Phase.owed(p)) == True{} : Bool}) -> {Wr.paid(xs, p, b, msgs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      +o = S.Phase.owed(p)
      P.Bool.and_intro(Wr.settled(x, p, b, msgs), Wr.paid(more, p, b, msgs), P.Bool.or_l(S.Phase.owes(p, x), Bool.or(S.Phase.deaf(p), Gsm.Gsm.released_under(b, x, msgs)), P.Bool.and_true_l(S.Owed.has(x, o), Wr.within(more, o), h)), Wr.paid_within(more, p, b, msgs, P.Bool.and_true_r(S.Owed.has(x, o), Wr.within(more, o), h)))

# One release of xs, settled.
def Wr.paid_if(+x: U32, +more: List<&2, U32>, +psi: U32, +p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {Wr.paid(x <> more, p, b, msgs) == True{} : Bool}, +c: Bool, +ec: {U32.is_eq(x, psi) == c : Bool}, +hh: {Bool.or(c, S.Owed.has(psi, more)) == True{} : Bool}, ih: {S.Owed.has(psi, more) == True{} : Bool} -> {Wr.settled(psi, p, b, msgs) == True{} : Bool}) -> {Wr.settled(psi, p, b, msgs) == True{} : Bool}:
  match c:
    case True{}:
      (%P.U32.eq_of_is_eq(x, psi, ec) : {Wr.settled(_, p, b, msgs) == True{} : Bool}; P.Bool.and_true_l(Wr.settled(x, p, b, msgs), Wr.paid(more, p, b, msgs), h))
    case False{}:
      ih(hh)

def Wr.paid_one(xs: List<&2, U32>, +psi: U32, +p: S.Phase, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {Wr.paid(xs, p, b, msgs) == True{} : Bool}, +hh: {S.Owed.has(psi, xs) == True{} : Bool}) -> {Wr.settled(psi, p, b, msgs) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({Wr.settled(psi, p, b, msgs) == True{} : Bool}, P.Refute.bool(hh))
    case +x <> +more:
      Wr.paid_if(x, more, psi, p, b, msgs, h, U32.is_eq(x, psi), {==}, hh, e => Wr.paid_one(more, psi, p, b, msgs, P.Bool.and_true_r(Wr.settled(x, p, b, msgs), Wr.paid(more, p, b, msgs), h), e))

# Writes
# ------

# A phase that waits for nothing: no handover, no renewal's Security Mode.
def Wr.calm(+p: S.Phase) -> Bool:
  Bool.and(List.is_empty(&2, U32, S.Phase.owed(p)), Bool.and(S.Phase.steady(p), Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)))))

# One with no NAS security context besides.
def Wr.bare(+p: S.Phase) -> Bool:
  Bool.and(Bool.not(S.Phase.secured(p)), Bool.and(S.Phase.deaf(p), Wr.calm(p)))

def Wr.calm_empty(+p: S.Phase, +h: {Wr.calm(p) == True{} : Bool}) -> {List.is_empty(&2, U32, S.Phase.owed(p)) == True{} : Bool}:
  P.Bool.and_true_l(List.is_empty(&2, U32, S.Phase.owed(p)), Bool.and(S.Phase.steady(p), Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)))), h)

def Wr.calm_idle(+p: S.Phase, +h: {Wr.calm(p) == True{} : Bool}) -> {S.Phase.steady(p) == True{} : Bool}:
  +r = Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)))
  P.Bool.and_true_l(S.Phase.steady(p), r, P.Bool.and_true_r(List.is_empty(&2, U32, S.Phase.owed(p)), Bool.and(S.Phase.steady(p), r), h))

def Wr.calm_heeds(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +h: {Wr.calm(S.Ue.phase(u)) == True{} : Bool}) -> {Wr.heeds(m0, u, msgs) == True{} : Bool}:
  +p = S.Ue.phase(u)
  +r = Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)))
  +er = P.Bool.and_true_r(S.Phase.steady(p), r, P.Bool.and_true_r(List.is_empty(&2, U32, S.Phase.owed(p)), Bool.and(S.Phase.steady(p), r), h))
  P.Bool.and_intro(N.Fresh.same_command(m0, Some{u}), Bool.and(N.Fresh.commanded(Some{u}), N.Fresh.command_only(Some{u}, msgs)), P.Bool.or_l(r, N.Fresh.sent_before(m0, S.Ue.last_dl(u)), er), P.Bool.and_intro(Bool.or(r, N.Fresh.command(S.Ue.last_dl(u))), Bool.or(r, N.Fresh.agains(S.Ue.last_dl(u), msgs)), P.Bool.or_l(r, N.Fresh.command(S.Ue.last_dl(u)), er), P.Bool.or_l(r, N.Fresh.agains(S.Ue.last_dl(u), msgs), er)))

def Wr.empty_once(xs: List<&2, U32>, +e: {List.is_empty(&2, U32, xs) == True{} : Bool}) -> {S.Owed.distinct(xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      Empty.absurd({S.Owed.distinct(x <> more) == True{} : Bool}, P.Refute.bool(e))

# A row left calm, its identity what hi says, where the releases owed before
# are settled.
def Wr.calmed(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +hp: {Wr.paid(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs) == True{} : Bool}, +hc: {Wr.calm(S.Ue.phase(u)) == True{} : Bool}, hi: {S.Ue.identified(m0) == True{} : Bool} -> {S.Ue.identified(Some{u}) == True{} : Bool}) -> {Wr.row(m0, u, msgs) == True{} : Bool}:
  Wr.row_intro(m0, u, msgs, hp, P.Bool.or_l(S.Phase.steady(S.Ue.phase(u)), List.is_empty(&2, B.Bytes(), msgs), Wr.calm_idle(S.Ue.phase(u), hc)), hi, e => Wr.empty_once(S.Phase.owed(S.Ue.phase(u)), Wr.calm_empty(S.Ue.phase(u), hc)), e => Wr.calm_heeds(m0, u, msgs, hc))

# A row left with no NAS security context, whatever the one before.
def Wr.gone(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +p: S.Phase, +msgs: List<&2, B.Bytes()>, +ep: {S.Ue.phase(u) == p : S.Phase}, +hb: {Wr.bare(p) == True{} : Bool}) -> {Wr.row(m0, u, msgs) == True{} : Bool}:
  +h : {Wr.bare(S.Ue.phase(u)) == True{} : Bool} = (%Equal.sym(S.Phase, S.Ue.phase(u), p, ep) : {Wr.bare(_) == True{} : Bool}; hb)
  +q = S.Ue.phase(u)
  +ns = Bool.not(S.Phase.secured(q))
  +t = P.Bool.and_true_r(ns, Bool.and(S.Phase.deaf(q), Wr.calm(q)), h)
  Wr.calmed(m0, u, msgs, Wr.paid_deaf(S.Ue.owed(m0), q, S.Ue.nas(m0), msgs, P.Bool.and_true_l(S.Phase.deaf(q), Wr.calm(q), t)), P.Bool.and_true_r(S.Phase.deaf(q), Wr.calm(q), t), e => P.Bool.or_l(ns, Tb.Table.present(B.Digits(), S.Ue.supi(u)), P.Bool.and_true_l(ns, Bool.and(S.Phase.deaf(q), Wr.calm(q)), h)))

# The SUPI kept, a NAS security context held only where one was.
def Wr.identity(+u0: S.Ue, +u: S.Ue, +es: {S.Ue.supi(u) == S.Ue.supi(u0) : Maybe<&2, B.Digits()>}, +hs: {Bool.or(Bool.not(S.Phase.secured(S.Ue.phase(u))), S.Phase.secured(S.Ue.phase(u0))) == True{} : Bool}, +h: {S.Ue.identified(Some{u0}) == True{} : Bool}) -> {S.Ue.identified(Some{u}) == True{} : Bool}:
  +s = Tb.Table.present(B.Digits(), S.Ue.supi(u0))
  %Equal.sym(Maybe<&2, B.Digits()>, S.Ue.supi(u), S.Ue.supi(u0), es) : {Bool.or(Bool.not(S.Phase.secured(S.Ue.phase(u))), Tb.Table.present(B.Digits(), _)) == True{} : Bool}
  P.Bool.or_mono(Bool.not(S.Phase.secured(S.Ue.phase(u))), S.Phase.secured(S.Ue.phase(u0)), s, hs, e => P.Bool.or_true_r(Bool.not(S.Phase.secured(S.Ue.phase(u0))), s, (%Equal.sym(Bool, S.Phase.secured(S.Ue.phase(u0)), True{}, e) : {Bool.not(_) == False{} : Bool}; {==}), h))

# One phase after another under a key: the releases owed stay the same, a NAS
# security context is held only where one was, and a renewal's Security Mode
# is pending only where it was.
def Wr.follows(+p0: S.Phase, +p: S.Phase) -> Bool:
  Bool.and(Bool.or(Bool.not(S.Phase.secured(p)), S.Phase.secured(p0)), Bool.or(Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p))), Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p0))))

# The row under a key rephased in place: the releases owed, the SUPI and the
# last downlink message stay; hw says what goes to one left waiting.
def Wr.waits(+p: S.Phase, +dl: B.Bytes(), +msgs: List<&2, B.Bytes()>) -> Bool:
  Bool.and(Bool.or(S.Phase.steady(p), List.is_empty(&2, B.Bytes(), msgs)), Bool.or(Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p))), N.Fresh.agains(dl, msgs)))

# A row whose renewal's Security Mode is pending holds a NAS security context.
def Wr.retired_nas(p: S.Phase, +h: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)) == True{} : Bool}) -> {Tb.Table.present(Sec.Nas.Ctx, S.Phase.nas(p)) == True{} : Bool}:
  match p:
    case S.Created{}:
      h
    case S.Identifying{guard}:
      h
    case S.Authenticating{guard, av, resynced, supi}:
      h
    case S.SecurityMode{guard, ctx, k_amf}:
      {==}
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      {==}
    case S.Registered{ctx, nh, released}:
      {==}
    case S.Switching{ctx, nh, released}:
      {==}
    case S.Handover{ctx, nh, source, leg, owed}:
      {==}
    case S.Renewing{guard, ctx, nh, step}:
      {==}
    case S.Releasing{guard}:
      h

def Wr.sent_still(+u: S.Ue, +h: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))) == True{} : Bool}) -> {N.Fresh.sent_before(Some{u}, S.Ue.last_dl(u)) == True{} : Bool}:
  +r = Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(S.Ue.phase(u))))
  P.Bool.and_intro(Tb.Table.present(Sec.Nas.Ctx, S.Phase.nas(S.Ue.phase(u))), Bool.or(r, B.bytes_eq(S.Ue.last_dl(u), S.Ue.last_dl(u))), Wr.retired_nas(S.Ue.phase(u), h), P.Bool.or_r(r, B.bytes_eq(S.Ue.last_dl(u), S.Ue.last_dl(u)), P.Bytes.eq_refl(S.Ue.last_dl(u))))

def Wr.turned(+p0: S.Phase, +a: U32, +r: B.Bytes(), +s: U32, +sp: Maybe<&2, B.Digits()>, +t: Maybe<&2, U32>, +rg: B.Bytes(), +k: U32, +d: B.Bytes(), +p: S.Phase, +msgs: List<&2, B.Bytes()>, +eo: {S.Phase.owed(p0) == S.Phase.owed(p) : List<&2, U32>}, +hf: {Wr.follows(p0, p) == True{} : Bool}, +hw: {Wr.waits(p, d, msgs) == True{} : Bool}) -> {Wr.row(Some{S.Ue{a, r, s, sp, t, rg, k, p0, d}}, S.Ue{a, r, s, sp, t, rg, k, p, d}, msgs) == True{} : Bool}:
  +u0 : S.Ue = S.Ue{a, r, s, sp, t, rg, k, p0, d}
  +u : S.Ue = S.Ue{a, r, s, sp, t, rg, k, p, d}
  +fs = Bool.or(Bool.not(S.Phase.secured(p)), S.Phase.secured(p0))
  +nr = Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)))
  +r0 = Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p0))
  +cm = N.Fresh.command(d)
  +ag = Bool.or(nr, N.Fresh.agains(d, msgs))
  +hh = Bool.or(S.Phase.steady(p), List.is_empty(&2, B.Bytes(), msgs))
  +hp = Wr.paid_within(S.Phase.owed(p0), p, S.Phase.nas(p0), msgs, (%eo : {Wr.within(S.Phase.owed(p0), _) == True{} : Bool}; Wr.within_self(S.Phase.owed(p0))))
  Wr.row_intro(Some{u0}, u, msgs, hp, P.Bool.and_true_l(hh, ag, hw), e => Wr.identity(u0, u, {==}, P.Bool.and_true_l(fs, Bool.or(nr, r0), hf), e), e => (%eo : {S.Owed.distinct(_) == True{} : Bool}; e), +e => P.Bool.and_intro(Bool.or(nr, N.Fresh.sent_before(Some{u0}, d)), Bool.and(Bool.or(nr, cm), ag), P.Bool.or_mono(nr, r0, N.Fresh.sent_before(Some{u0}, d), P.Bool.and_true_r(fs, Bool.or(nr, r0), hf), e3 => Wr.sent_still(u0, e3)), P.Bool.and_intro(Bool.or(nr, cm), ag, P.Bool.or_mono(nr, r0, cm, P.Bool.and_true_r(fs, Bool.or(nr, r0), hf), e2 => P.Bool.or_true_r(Bool.not(r0), cm, (%Equal.sym(Bool, r0, True{}, e2) : {Bool.not(_) == False{} : Bool}; {==}), e)), P.Bool.and_true_r(hh, ag, hw))))

def Wr.turn(+u0: S.Ue, +p0: S.Phase, +p: S.Phase, +msgs: List<&2, B.Bytes()>, +ep: {S.Ue.phase(u0) == p0 : S.Phase}, +eo: {S.Phase.owed(p0) == S.Phase.owed(p) : List<&2, U32>}, +hf: {Wr.follows(p0, p) == True{} : Bool}, +hw: {Wr.waits(p, S.Ue.last_dl(u0), msgs) == True{} : Bool}) -> {Wr.row(Some{u0}, S.Ue.with_phase(u0, p), msgs) == True{} : Bool}:
  match u0:
    case S.Ue{+a, +r, +s, +sp, +t, +rg, +k, +q, +d}:
      +eo2 : {S.Phase.owed(q) == S.Phase.owed(p) : List<&2, U32>} = (%Equal.sym(S.Phase, q, p0, ep) : {S.Phase.owed(_) == S.Phase.owed(p) : List<&2, U32>}; eo)
      +hf2 : {Wr.follows(q, p) == True{} : Bool} = (%Equal.sym(S.Phase, q, p0, ep) : {Wr.follows(_, p) == True{} : Bool}; hf)
      Wr.turned(q, a, r, s, sp, t, rg, k, d, p, msgs, eo2, hf2, hw)

# A context that owed nothing left waiting for nothing, under the SUPI it had.
def Wr.plain(+p0: S.Phase, +p: S.Phase) -> Bool:
  Bool.and(List.is_empty(&2, U32, S.Phase.owed(p0)), Bool.and(Bool.or(Bool.not(S.Phase.secured(p)), S.Phase.secured(p0)), Wr.calm(p)))

def Wr.plain_row(+u0: S.Ue, +u: S.Ue, +msgs: List<&2, B.Bytes()>, +es: {S.Ue.supi(u) == S.Ue.supi(u0) : Maybe<&2, B.Digits()>}, +h: {Wr.plain(S.Ue.phase(u0), S.Ue.phase(u)) == True{} : Bool}) -> {Wr.row(Some{u0}, u, msgs) == True{} : Bool}:
  +p0 = S.Ue.phase(u0)
  +p = S.Ue.phase(u)
  +e = List.is_empty(&2, U32, S.Phase.owed(p0))
  +s = Bool.or(Bool.not(S.Phase.secured(p)), S.Phase.secured(p0))
  +t = P.Bool.and_true_r(e, Bool.and(s, Wr.calm(p)), h)
  Wr.calmed(Some{u0}, u, msgs, Wr.paid_nil(S.Phase.owed(p0), p, S.Phase.nas(p0), msgs, P.Bool.and_true_l(e, Bool.and(s, Wr.calm(p)), h)), P.Bool.and_true_r(s, Wr.calm(p), t), e => Wr.identity(u0, u, es, P.Bool.and_true_l(s, Wr.calm(p), t), e))

def Wr.put(+u0: S.Ue, +p0: S.Phase, +u: S.Ue, +p: S.Phase, +msgs: List<&2, B.Bytes()>, +e0: {S.Ue.phase(u0) == p0 : S.Phase}, +e: {S.Ue.phase(u) == p : S.Phase}, +es: {S.Ue.supi(u) == S.Ue.supi(u0) : Maybe<&2, B.Digits()>}, +h: {Wr.plain(p0, p) == True{} : Bool}) -> {Wr.row(Some{u0}, u, msgs) == True{} : Bool}:
  Wr.plain_row(u0, u, msgs, es, (%Equal.sym(S.Phase, S.Ue.phase(u0), p0, e0) : {Wr.plain(_, S.Ue.phase(u)) == True{} : Bool}; (%Equal.sym(S.Phase, S.Ue.phase(u), p, e) : {Wr.plain(p0, _) == True{} : Bool}; h)))

def Wr.phase_of(+u: S.Ue, +p: S.Phase, +sent: Maybe<&2, S.Sent>) -> {S.Ue.phase(S.Ue.turned(u, p, sent)) == p : S.Phase}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

def Wr.supi_of(+u: S.Ue, +p: S.Phase, +sent: Maybe<&2, S.Sent>) -> {S.Ue.supi(S.Ue.turned(u, p, sent)) == S.Ue.supi(u) : Maybe<&2, B.Digits()>}:
  match u:
    case S.Ue{a, r, s, sp, t, rg, k, q, d}:
      {==}

def Wr.dl_turned(+u: S.Ue, +p: S.Phase, +x: U32, +d: B.Bytes()) -> {S.Ue.last_dl(S.Ue.turned(u, p, Some{S.Sent{x, d}})) == d : B.Bytes()}:
  match u:
    case S.Ue{a, r, s, sp, t, rg, k, q, l}:
      {==}

def Wr.still(+u0: S.Ue, +p0: S.Phase, +p: S.Phase, +msgs: List<&2, B.Bytes()>, +e0: {S.Ue.phase(u0) == p0 : S.Phase}, +h: {Wr.plain(p0, p) == True{} : Bool}) -> {Wr.row(Some{u0}, S.Ue.with_phase(u0, p), msgs) == True{} : Bool}:
  Wr.put(u0, p0, S.Ue.with_phase(u0, p), p, msgs, e0, Wr.phase_of(u0, p, None{}), Wr.supi_of(u0, p, None{}), h)

def Wr.supi_with(+u: S.Ue, +s: B.Digits(), +p: S.Phase, +d: B.Bytes()) -> {S.Ue.supi(S.Ue.with_dl(S.Ue.with_supi(u, s), p, d)) == Some{s} : Maybe<&2, B.Digits()>}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

def Wr.supi_ics(+u: S.Ue, +p: S.Phase, +d: B.Bytes(), +r: B.Bytes(), +t: U32) -> {S.Ue.supi(S.Ue.with_tmsi(S.Ue.with_reg(S.Ue.with_dl(u, p, d), r), t)) == S.Ue.supi(u) : Maybe<&2, B.Digits()>}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

def Wr.supi_moved(+u: S.Ue, +a: U32, +r: B.Bytes(), +s: U32, +p: S.Phase) -> {S.Ue.supi(S.Ue.moved(u, a, r, s, p)) == S.Ue.supi(u) : Maybe<&2, B.Digits()>}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

# A context another NAS security context replaces in the phase that holds it
# in force, or the UE released (N.Out.left).
def Wr.plain_ctx(p: S.Phase, +c: Sec.Nas.Ctx, +h: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.ctx(p)) == True{} : Bool}) -> {Wr.plain(p, S.Phase.with_ctx(p, c)) == True{} : Bool}:
  match p:
    case S.SecurityMode{guard, ctx, k_amf}:
      {==}
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      {==}
    case S.Registered{ctx, nh, released}:
      {==}
    case S.Switching{ctx, nh, released}:
      {==}
    case S.Renewing{guard, ctx, nh, S.Challenge{av, resynced}}:
      {==}
    case S.Renewing{+guard, +ctx, +nh, S.Rekey{+old, +owed}}:
      Empty.absurd({Wr.plain(S.Renewing{guard, ctx, nh, S.Rekey{old, owed}}, S.Renewing{guard, c, nh, S.Rekey{old, owed}}) == True{} : Bool}, P.Refute.bool(h))
    case S.Handover{+ctx, +nh, +source, +leg, +owed}:
      Empty.absurd({Wr.plain(S.Handover{ctx, nh, source, leg, owed}, S.Handover{ctx, nh, source, leg, owed}) == True{} : Bool}, P.Refute.bool(h))
    case S.Created{}:
      {==}
    case S.Identifying{guard}:
      {==}
    case S.Authenticating{guard, av, resynced, supi}:
      {==}
    case S.Releasing{guard}:
      {==}

def Wr.ctx(+u0: S.Ue, +c: Sec.Nas.Ctx, +msgs: List<&2, B.Bytes()>, +h: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.ctx(S.Ue.phase(u0))) == True{} : Bool}) -> {Wr.row(Some{u0}, S.Ue.with_phase(u0, S.Phase.with_ctx(S.Ue.phase(u0), c)), msgs) == True{} : Bool}:
  Wr.still(u0, S.Ue.phase(u0), S.Phase.with_ctx(S.Ue.phase(u0), c), msgs, {==}, Wr.plain_ctx(S.Ue.phase(u0), c, h))

# The first NAS security context under a key, with the SUPI verified.
def Wr.bare_owed(p: S.Phase, +h: {S.Phase.nas(p) == None{} : Maybe<&2, Sec.Nas.Ctx>}) -> {List.is_empty(&2, U32, S.Phase.owed(p)) == True{} : Bool}:
  match p:
    case S.Handover{+ctx, +nh, +source, +leg, +owed}:
      Empty.absurd({List.is_empty(&2, U32, owed) == True{} : Bool}, P.Refute.none_some(Sec.Nas.Ctx, ctx, Equal.sym(Maybe<&2, Sec.Nas.Ctx>, Some{ctx}, None{}, h)))
    case S.Renewing{+guard, +ctx, +nh, +step}:
      Empty.absurd({List.is_empty(&2, U32, S.Phase.owed(S.Renewing{guard, ctx, nh, step})) == True{} : Bool}, P.Refute.none_some(Sec.Nas.Ctx, ctx, Equal.sym(Maybe<&2, Sec.Nas.Ctx>, Some{ctx}, None{}, h)))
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
    case S.Switching{ctx, nh, released}:
      {==}
    case S.Releasing{guard}:
      {==}

def Wr.none_owed(+m0: Maybe<&2, S.Ue>, +h: {S.Ue.nas(m0) == None{} : Maybe<&2, Sec.Nas.Ctx>}) -> {List.is_empty(&2, U32, S.Ue.owed(m0)) == True{} : Bool}:
  match m0:
    case None{}:
      {==}
    case Some{+u}:
      Wr.bare_owed(S.Ue.phase(u), h)

def Wr.first(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +p: S.Phase, +msgs: List<&2, B.Bytes()>, +en: {S.Ue.nas(m0) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +ep: {S.Ue.phase(u) == p : S.Phase}, +hc: {Wr.calm(p) == True{} : Bool}, +hs: {Tb.Table.present(B.Digits(), S.Ue.supi(u)) == True{} : Bool}) -> {Wr.row(m0, u, msgs) == True{} : Bool}:
  Wr.calmed(m0, u, msgs, Wr.paid_nil(S.Ue.owed(m0), S.Ue.phase(u), S.Ue.nas(m0), msgs, Wr.none_owed(m0, en)), (%Equal.sym(S.Phase, S.Ue.phase(u), p, ep) : {Wr.calm(_) == True{} : Bool}; hc), e => P.Bool.or_r(Bool.not(S.Phase.secured(S.Ue.phase(u))), Tb.Table.present(B.Digits(), S.Ue.supi(u)), hs))

# After the write
# ---------------

# A context left as it was, nothing sent.
def Wr.self(+u: S.Ue) -> {Wr.row(Some{u}, u, []) == True{} : Bool}:
  +p = S.Ue.phase(u)
  +r = Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)))
  Wr.row_intro(Some{u}, u, [], Wr.paid_within(S.Phase.owed(p), p, S.Phase.nas(p), [], Wr.within_self(S.Phase.owed(p))), P.Bool.or_r(S.Phase.steady(p), True{}, {==}), e => e, e => e, e => P.Bool.and_intro(N.Fresh.same_command(Some{u}, Some{u}), Bool.and(N.Fresh.commanded(Some{u}), Bool.or(r, True{})), P.Bool.or_mono(r, Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), N.Fresh.sent_before(Some{u}, S.Ue.last_dl(u)), P.Bool.or_swap(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)), r, P.Bool.excluded(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(p)))), e2 => Wr.sent_still(u, e2)), P.Bool.and_intro(N.Fresh.commanded(Some{u}), Bool.or(r, True{}), e, P.Bool.or_r(r, True{}, {==}))))

# A release owed after the write keeps what was judged.
def Wr.settled_owe(+x: U32, +p: S.Phase, +q: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {Wr.settled(x, p, b, msgs) == True{} : Bool}) -> {Wr.settled(x, S.Phase.owe(p, q), b, msgs) == True{} : Bool}:
  +g = Gsm.Gsm.released_under(b, x, msgs)
  %Equal.sym(Bool, S.Phase.deaf(S.Phase.owe(p, q)), S.Phase.deaf(p), PT.Owe.blind(+z => S.Phase.deaf(z), q, c => n => so => l => o => {==}, gg => c => n => r => o => {==}, p)) : {Bool.or(S.Phase.owes(S.Phase.owe(p, q), x), Bool.or(_, g)) == True{} : Bool}
  P.Bool.or_mono_l(S.Phase.owes(p, x), S.Phase.owes(S.Phase.owe(p, q), x), Bool.or(S.Phase.deaf(p), g), h, e => Ow.phase_keep(p, x, q, e))

def Wr.paid_owe(xs: List<&2, U32>, +p: S.Phase, +q: U32, +b: Maybe<&2, Sec.Nas.Ctx>, +msgs: List<&2, B.Bytes()>, +h: {Wr.paid(xs, p, b, msgs) == True{} : Bool}) -> {Wr.paid(xs, S.Phase.owe(p, q), b, msgs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +more:
      P.Bool.and_intro(Wr.settled(x, S.Phase.owe(p, q), b, msgs), Wr.paid(more, S.Phase.owe(p, q), b, msgs), Wr.settled_owe(x, p, q, b, msgs, P.Bool.and_true_l(Wr.settled(x, p, b, msgs), Wr.paid(more, p, b, msgs), h)), Wr.paid_owe(more, p, q, b, msgs, P.Bool.and_true_r(Wr.settled(x, p, b, msgs), Wr.paid(more, p, b, msgs), h)))

def Wr.owe(+m0: Maybe<&2, S.Ue>, +u: S.Ue, +q: U32, +msgs: List<&2, B.Bytes()>, +h: {Wr.ok(m0, Some{u}, msgs) == True{} : Bool}) -> {Wr.ok(m0, Some{S.Ue.with_phase(u, S.Phase.owe(S.Ue.phase(u), q))}, msgs) == True{} : Bool}:
  match u:
    case S.Ue{+a, +r, +s, +sp, +t, +rg, +k, +p, +d}:
      +v : S.Ue = S.Ue{a, r, s, sp, t, rg, k, p, d}
      +o : S.Ue = S.Ue{a, r, s, sp, t, rg, k, S.Phase.owe(p, q), d}
      +hr = Wr.ok_row(m0, v, msgs, h)
      +hk = Wr.row_kept(m0, v, msgs, hr)
      +ef = PT.Owe.blind(+z => N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(z), S.Phase.retired(z), msgs), q, c => n => so => l => oo => {==}, gg => c => n => rr => oo => {==}, p)
      +eh = PT.Owe.blind(+z => Bool.or(S.Phase.steady(z), List.is_empty(&2, B.Bytes(), msgs)), q, c => n => so => l => oo => {==}, gg => c => n => rr => oo => {==}, p)
      +ei = PT.Owe.blind(+z => Bool.or(Bool.not(S.Phase.secured(z)), Tb.Table.present(B.Digits(), sp)), q, c => n => so => l => oo => {==}, gg => c => n => rr => oo => {==}, p)
      +ec = PT.Owe.blind(+z => Bool.and(Bool.or(Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(z))), N.Fresh.sent_before(m0, d)), Bool.and(Bool.or(Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(z))), N.Fresh.command(d)), Bool.or(Bool.not(Tb.Table.present(Sec.Nas.Ctx, S.Phase.retired(z))), N.Fresh.agains(d, msgs)))), q, c => n => so => l => oo => {==}, gg => c => n => rr => oo => {==}, p)
      Wr.ok_intro(m0, o, msgs, Equal.trans(Bool, N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(S.Phase.owe(p, q)), S.Phase.retired(S.Phase.owe(p, q)), msgs), N.Fresh.okay(S.Ue.nas(m0), S.Ue.retired(m0), S.Phase.nas(p), S.Phase.retired(p), msgs), True{}, ef, Wr.ok_fresh(m0, v, msgs, h)), Wr.row_intro(m0, o, msgs, Wr.paid_owe(S.Ue.owed(m0), p, q, S.Ue.nas(m0), msgs, Wr.row_paid(m0, v, msgs, hr)), Equal.trans(Bool, Wr.hushed(o, msgs), Wr.hushed(v, msgs), True{}, eh, Wr.row_hushed(m0, v, msgs, hr)), e => Equal.trans(Bool, S.Ue.identified(Some{o}), S.Ue.identified(Some{v}), True{}, ei, Wr.identified(m0, v, msgs, hk, e)), e => Ow.phase_once(p, q, Wr.once(m0, v, msgs, hk, e)), e => Equal.trans(Bool, Wr.heeds(m0, o, msgs), Wr.heeds(m0, v, msgs), True{}, ec, Wr.heeded(m0, v, msgs, hk, e))))

# The releases owed sent as a handover ends or a renewal completes, the
# context they leave written.
def Wr.drained(+u0: S.Ue, +u: S.Ue, +p: S.Phase, +msgs: List<&2, B.Bytes()>, +ep: {S.Ue.phase(u) == p : S.Phase}, +es: {S.Ue.supi(u) == S.Ue.supi(u0) : Maybe<&2, B.Digits()>}, +hc: {Wr.calm(p) == True{} : Bool}, +hs: {S.Phase.secured(S.Ue.phase(u0)) == True{} : Bool}, +hp: {Wr.paid(S.Phase.owed(S.Ue.phase(u0)), p, S.Phase.nas(S.Ue.phase(u0)), msgs) == True{} : Bool}) -> {Wr.row(Some{u0}, u, msgs) == True{} : Bool}:
  +sp = Equal.sym(S.Phase, S.Ue.phase(u), p, ep)
  Wr.calmed(Some{u0}, u, msgs, (%sp : {Wr.paid(S.Phase.owed(S.Ue.phase(u0)), _, S.Phase.nas(S.Ue.phase(u0)), msgs) == True{} : Bool}; hp), (%sp : {Wr.calm(_) == True{} : Bool}; hc), +e => Wr.identity(u0, u, es, P.Bool.or_r(Bool.not(S.Phase.secured(S.Ue.phase(u))), S.Phase.secured(S.Ue.phase(u0)), hs), e))

# The UE released.
def Wr.released(+u0: S.Ue, +msgs: List<&2, B.Bytes()>) -> {Wr.row(Some{u0}, S.Ue.with_phase(u0, S.Releasing{S.Guard{0}}), msgs) == True{} : Bool}:
  Wr.gone(Some{u0}, S.Ue.with_phase(u0, S.Releasing{S.Guard{0}}), S.Releasing{S.Guard{0}}, msgs, Wr.phase_of(u0, S.Releasing{S.Guard{0}}, None{}), {==})

def Wr.ctx_left(+u0: S.Ue, +c: Sec.Nas.Ctx, +msgs: List<&2, B.Bytes()>, +h: {Tb.Table.present(Sec.Nas.Ctx, S.Phase.ctx(S.Ue.phase(u0))) == True{} : Bool}, +room: Bool) -> {Wr.row(Some{u0}, S.Ue.with_phase(u0, N.Out.left(S.Phase.with_ctx(S.Ue.phase(u0), c), room)), msgs) == True{} : Bool}:
  match room:
    case True{}:
      Wr.ctx(u0, c, msgs, h)
    case False{}:
      Wr.released(u0, msgs)

# A row held under a key, in a table whose contexts are identified, is so.
def Wr.got_if(+k: U32, +u0: S.Ue, +m: Maybe<&2, S.Ue>, b: Bool, +h: {S.Ue.identified(Some{u0}) == True{} : Bool}, +ih: {S.Ue.identified(m) == True{} : Bool}) -> {S.Ue.identified(Tb.Table.hit(S.Ue, u0, m, b)) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      ih

def Wr.got_identified(t: Tb.Table(S.Ue), +k: U32, +h: {S.Ues.identified(t) == True{} : Bool}) -> {S.Ue.identified(Tb.Table.get(S.Ue, k, t)) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k0, +u0) <> +more:
      Wr.got_if(k, u0, Tb.Table.get(S.Ue, k, more), U32.is_eq(k0, k), P.Bool.and_true_l(S.Ue.identified(Some{u0}), S.Ues.identified(more), h), Wr.got_identified(more, k, P.Bool.and_true_r(S.Ue.identified(Some{u0}), S.Ues.identified(more), h)))

# The SUPI of a row holding a NAS security context.
def Wr.supi_held(+u: S.Ue, +ei: {S.Ue.identified(Some{u}) == True{} : Bool}, +hs: {S.Phase.secured(S.Ue.phase(u)) == True{} : Bool}) -> {Tb.Table.present(B.Digits(), S.Ue.supi(u)) == True{} : Bool}:
  P.Bool.or_true_r(Bool.not(S.Phase.secured(S.Ue.phase(u))), Tb.Table.present(B.Digits(), S.Ue.supi(u)), (%Equal.sym(Bool, S.Phase.secured(S.Ue.phase(u)), True{}, hs) : {Bool.not(_) == False{} : Bool}; {==}), ei)
