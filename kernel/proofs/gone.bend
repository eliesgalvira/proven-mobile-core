import Base
import ../table.bend as Tb
import ../state.bend as S
import ../amf/ngap.bend as N
import ./lib.bend as P

# The guards of the sessions gone, stopped without a search per row
# -----------------------------------------------------------------
# N.Gone.stops leaves out only rows whose key is in the table after, for which
# N.Gone.cancels stops nothing.

# Every key of xs is in t.
def Gn.held(xs: Tb.Table(S.Session), +t: Tb.Table(S.Session)) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case (+k, s) <> more:
      Bool.and(Tb.Table.has(S.Session, k, t), Gn.held(more, t))

def Gn.held_hit(+k: U32, +s: S.Session, +t: Tb.Table(S.Session), +h: {Tb.Table.has(S.Session, k, t) == True{} : Bool}, +c: Bool) -> {Tb.Table.present(S.Session, Tb.Table.hit(S.Session, s, Tb.Table.get(S.Session, k, t), c)) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

def Gn.held_more(xs: Tb.Table(S.Session), +j: U32, +s: S.Session, +t: Tb.Table(S.Session), +h: {Gn.held(xs, t) == True{} : Bool}) -> {Gn.held(xs, (j, s) <> t) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case (+k, w) <> +more:
      +a = Tb.Table.has(S.Session, k, t)
      +b = Gn.held(more, t)
      P.Bool.and_intro(Tb.Table.has(S.Session, k, (j, s) <> t), Gn.held(more, (j, s) <> t), Gn.held_hit(k, s, t, P.Bool.and_true_l(a, b, h), U32.is_eq(j, k)), Gn.held_more(more, j, s, t, P.Bool.and_true_r(a, b, h)))

def Gn.held_self(xs: Tb.Table(S.Session)) -> {Gn.held(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      P.Bool.and_intro(Tb.Table.has(S.Session, k, (k, s) <> more), Gn.held(more, (k, s) <> more), (%Equal.sym(Bool, U32.is_eq(k, k), True{}, P.U32.is_eq_refl(k)) : {Tb.Table.present(S.Session, Tb.Table.hit(S.Session, s, Tb.Table.get(S.Session, k, more), _)) == True{} : Bool}; {==}), Gn.held_more(more, k, s, more, Gn.held_self(more)))

def Gn.beside(+k: U32, +r: Tb.Table(S.Session), +t: Tb.Table(S.Session), +hb: {N.Gone.beside(k, r) == True{} : Bool}, +h: {Gn.held(r, t) == True{} : Bool}) -> {Tb.Table.has(S.Session, k, t) == True{} : Bool}:
  match r:
    case Nil{}:
      Empty.absurd({Tb.Table.has(S.Session, k, t) == True{} : Bool}, P.Refute.bool(hb))
    case (+j, +s) <> +more:
      (%P.U32.eq_of_is_eq(j, k, hb) : {Tb.Table.has(S.Session, _, t) == True{} : Bool}; P.Bool.and_true_l(Tb.Table.has(S.Session, j, t), Gn.held(more, t), h))

def Gn.kept(+j: U32, +s: S.Session, +more: Tb.Table(S.Session), +t: Tb.Table(S.Session), +b: Bool, +h: {Gn.held((j, s) <> more, t) == True{} : Bool}) -> {Gn.held(Tb.Table.keep(S.Session, j, s, more, b), t) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      P.Bool.and_true_r(Tb.Table.has(S.Session, j, t), Gn.held(more, t), h)

def Gn.past(+k: U32, +r: Tb.Table(S.Session), +t: Tb.Table(S.Session), +h: {Gn.held(r, t) == True{} : Bool}) -> {Gn.held(N.Gone.past(k, r), t) == True{} : Bool}:
  match r:
    case Nil{}:
      {==}
    case (+j, +s) <> +more:
      Gn.kept(j, s, more, t, Bool.not(U32.is_eq(j, k)), h)

def Gn.row(+k: U32, +s: S.Session, +b: Bool, +e: {b == True{} : Bool}) -> {N.Gone.row(k, s, b) == [] : List<&2, N.Act>}:
  match b:
    case True{}:
      {==}
    case False{}:
      Empty.absurd({N.Gone.row(k, s, False{}) == [] : List<&2, N.Act>}, P.Refute.bool(e))

def Gn.step(+k: U32, +s: S.Session, +more: Tb.Table(S.Session), +less: Tb.Table(S.Session), +t: Tb.Table(S.Session), +b: Bool, hb: {b == True{} : Bool} -> {Tb.Table.has(S.Session, k, t) == True{} : Bool}, +ih: {N.Gone.cancels(less, t) == N.Gone.cancels(more, t) : List<&2, N.Act>}) -> {N.Gone.cancels(Tb.Table.keep(S.Session, k, s, less, Bool.not(b)), t) == N.Gone.cancels((k, s) <> more, t) : List<&2, N.Act>}:
  match b:
    case True{}:
      (%Equal.sym(List<&2, N.Act>, N.Gone.row(k, s, Tb.Table.has(S.Session, k, t)), [], Gn.row(k, s, Tb.Table.has(S.Session, k, t), hb({==}))) : {N.Gone.cancels(less, t) == List.append(&2, N.Act, _, N.Gone.cancels(more, t)) : List<&2, N.Act>}; ih)
    case False{}:
      Equal.cong(List<&2, N.Act>, List<&2, N.Act>, l => List.append(&2, N.Act, N.Gone.row(k, s, Tb.Table.has(S.Session, k, t)), l), N.Gone.cancels(less, t), N.Gone.cancels(more, t), ih)

def Gn.alone(xs: Tb.Table(S.Session), +r: Tb.Table(S.Session), +t: Tb.Table(S.Session), +h: {Gn.held(r, t) == True{} : Bool}) -> {N.Gone.cancels(N.Gone.alone(xs, r), t) == N.Gone.cancels(xs, t) : List<&2, N.Act>}:
  match xs:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      Gn.step(k, s, more, N.Gone.alone(more, N.Gone.past(k, r)), t, N.Gone.beside(k, r), hb => Gn.beside(k, r, t, hb, h), Gn.alone(more, N.Gone.past(k, r), t, Gn.past(k, r, t, h)))

def Gn.tail(+xs: Tb.Table(S.Session), +t: Tb.Table(S.Session), +h: {Gn.held(xs, t) == True{} : Bool}) -> {Gn.held(N.Gone.tail(xs), t) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      P.Bool.and_true_r(Tb.Table.has(S.Session, k, t), Gn.held(more, t), h)

def Gn.old_if(+t: Tb.Table(S.Session), +b: Bool) -> {Gn.held(N.Gone.old_if(t, b), t) == True{} : Bool}:
  match b:
    case True{}:
      Gn.held_self(t)
    case False{}:
      Gn.tail(t, t, Gn.held_self(t))

def Gn.old(+xs: Tb.Table(S.Session), +t: Tb.Table(S.Session)) -> {Gn.held(N.Gone.old(xs, t), t) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case (+k, s) <> more:
      Gn.old_if(t, N.Gone.beside(k, t))

def Gn.stops(+xs: Tb.Table(S.Session), +t: Tb.Table(S.Session)) -> {N.Gone.stops(xs, t) == N.Gone.cancels(xs, t) : List<&2, N.Act>}:
  Gn.alone(xs, N.Gone.old(xs, t), t, Gn.old(xs, t))

# What holds of the one list holds of the other.
def Gn.by(-Q: List<&2, N.Act> -> Type, +xs: Tb.Table(S.Session), +t: Tb.Table(S.Session), h: Q(N.Gone.cancels(xs, t))) -> Q(N.Gone.stops(xs, t)):
  (%Equal.sym(List<&2, N.Act>, N.Gone.stops(xs, t), N.Gone.cancels(xs, t), Gn.stops(xs, t)) : Q(_); h)
