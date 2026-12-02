import Base
import ../bytes.bend as B
import ../aper.bend as Ap
import ../ngap/frame.bend as Fr
import ../ngap/gen/views.bend as V
import ../table.bend as Tb
import ../state.bend as S
import ../frame.bend as F
import ../step.bend as K
import ../smf/n4.bend as Up
import ../nas/security.bend as Sec
import ../ngap/gen/types.bend as G
import ../amf/ngap.bend as N
import ../amf/route.bend as R
import ../amf/handover.bend as Ho
import ../LAWS.bend as L
import ./lib.bend as P
import ./aper.bend as PA
import ./gone.bend as PGn
import ./walk.bend as PW
import ./fresh.bend as PF
import ./liveness.bend as PL
import ./handover.bend as PH
import ./release.bend as PRb
import ./upf.bend as PUp

# amf.reset.bounded
# -----------------
# What an association's reset does is read off its UE contexts' handovers
# (Ho.Ho.downs) and, for the sessions whose contexts go, off which contexts each
# association owns, the sessions and the PFCP sequence number alone (Rt.acts):
# what a context is owed is in neither.

# The associations that own the contexts, by key.
def Rt.shape(ues: Tb.Table(S.Ue)) -> Tb.Table(U32):
  match ues:
    case Nil{}:
      []
    case (k, u) <> more:
      (k, S.Ue.assoc(u)) <> Rt.shape(more)

def Rt.either(kept: Bool, hit: Bool, rest: Bool) -> Bool:
  match kept:
    case True{}:
      Bool.or(hit, rest)
    case False{}:
      rest

# A context under k is owned by an association other than a.
def Rt.has(+k: U32, +a: U32, sh: Tb.Table(U32)) -> Bool:
  match sh:
    case Nil{}:
      False{}
    case (+j, +b) <> more:
      Rt.either(Bool.not(U32.is_eq(b, a)), U32.is_eq(j, k), Rt.has(k, a, more))

def Rt.has_keep(+k: U32, +j: U32, +u: S.Ue, +rest: Tb.Table(S.Ue), +x: Bool, +b: Bool, +h: Bool, +eh: {U32.is_eq(j, k) == h : Bool}, +e: {Tb.Table.has(S.Ue, k, rest) == x : Bool}) -> {Tb.Table.has(S.Ue, k, Tb.Table.keep(S.Ue, j, u, rest, b)) == Rt.either(b, U32.is_eq(j, k), x) : Bool}:
  match b h:
    case False{} _:
      e
    case True{} True{}:
      (%Equal.sym(Bool, U32.is_eq(j, k), True{}, eh) : {Tb.Table.present(S.Ue, Tb.Table.hit(S.Ue, u, Tb.Table.get(S.Ue, k, rest), _)) == Bool.or(_, x) : Bool}; {==})
    case True{} False{}:
      (%Equal.sym(Bool, U32.is_eq(j, k), False{}, eh) : {Tb.Table.present(S.Ue, Tb.Table.hit(S.Ue, u, Tb.Table.get(S.Ue, k, rest), _)) == Bool.or(_, x) : Bool}; e)

def Rt.has_of(+k: U32, +a: U32, ues: Tb.Table(S.Ue)) -> {Tb.Table.has(S.Ue, k, S.Ues.sift(S.Others{a}, ues)) == Rt.has(k, a, Rt.shape(ues)) : Bool}:
  match ues:
    case Nil{}:
      {==}
    case (+j, +u) <> +more:
      Rt.has_keep(k, j, u, S.Ues.sift(S.Others{a}, more), Rt.has(k, a, Rt.shape(more)), Bool.not(U32.is_eq(S.Ue.assoc(u), a)), U32.is_eq(j, k), {==}, Rt.has_of(k, a, more))

# The sessions whose contexts stay, or the others, once those of a go.
def Rt.owned(+s: S.Session, +a: U32, +sh: Tb.Table(U32)) -> Bool:
  Bool.or(Bool.not(Tb.Table.present(U32, S.Session.tag(s))), Rt.has(S.Session.ue(s), a, sh))

def Rt.keeps(+s: S.Session, +a: U32, +sh: Tb.Table(U32), orphans: Bool) -> Bool:
  match orphans:
    case True{}:
      Bool.not(Rt.owned(s, a, sh))
    case False{}:
      Rt.owned(s, a, sh)

def Rt.sift(+orphans: Bool, +a: U32, +sh: Tb.Table(U32), ss: Tb.Table(S.Session)) -> Tb.Table(S.Session):
  match ss:
    case Nil{}:
      []
    case (+k, +s) <> more:
      Tb.Table.keep(S.Session, k, s, Rt.sift(orphans, a, sh, more), Rt.keeps(s, a, sh, orphans))

def Rt.sieve(+left: Tb.Table(S.Ue), orphans: Bool) -> S.SSieve:
  match orphans:
    case True{}:
      S.SOrphan{left}
    case False{}:
      S.SOwned{left}

def Rt.keeps_of(+orphans: Bool, +a: U32, +ues: Tb.Table(S.Ue), +k: U32, +s: S.Session) -> {S.SSieve.keeps(Rt.sieve(S.Ues.drop_assoc(a, ues), orphans), k, s) == Rt.keeps(s, a, Rt.shape(ues), orphans) : Bool}:
  match orphans:
    case True{}:
      Equal.cong(Bool, Bool, x => Bool.not(Bool.or(Bool.not(Tb.Table.present(U32, S.Session.tag(s))), x)), Tb.Table.has(S.Ue, S.Session.ue(s), S.Ues.drop_assoc(a, ues)), Rt.has(S.Session.ue(s), a, Rt.shape(ues)), Rt.has_of(S.Session.ue(s), a, ues))
    case False{}:
      Equal.cong(Bool, Bool, x => Bool.or(Bool.not(Tb.Table.present(U32, S.Session.tag(s))), x), Tb.Table.has(S.Ue, S.Session.ue(s), S.Ues.drop_assoc(a, ues)), Rt.has(S.Session.ue(s), a, Rt.shape(ues)), Rt.has_of(S.Session.ue(s), a, ues))

def Rt.sift_of(+orphans: Bool, +a: U32, +ues: Tb.Table(S.Ue), ss: Tb.Table(S.Session)) -> {S.Sessions.sift(Rt.sieve(S.Ues.drop_assoc(a, ues), orphans), ss) == Rt.sift(orphans, a, Rt.shape(ues), ss) : Tb.Table(S.Session)}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +q = Rt.sieve(S.Ues.drop_assoc(a, ues), orphans)
      +rest = Rt.sift(orphans, a, Rt.shape(ues), more)
      +b = Rt.keeps(s, a, Rt.shape(ues), orphans)
      %Equal.sym(Tb.Table(S.Session), S.Sessions.sift(q, more), rest, Rt.sift_of(orphans, a, ues, more)) : {Tb.Table.keep(S.Session, k, s, _, S.SSieve.keeps(q, k, s)) == Tb.Table.keep(S.Session, k, s, rest, b) : Tb.Table(S.Session)}
      %Equal.sym(Bool, S.SSieve.keeps(q, k, s), b, Rt.keeps_of(orphans, a, ues, k, s)) : {Tb.Table.keep(S.Session, k, s, rest, _) == Tb.Table.keep(S.Session, k, s, rest, b) : Tb.Table(S.Session)}
      {==}

# What a transaction that writes no context makes of the sessions.
def Rt.ss(tx: S.Tx, ss: Tb.Table(S.Session)) -> Tb.Table(S.Session):
  match tx:
    case S.Aside{change}:
      S.Beside.sessions(change, ss)
    case S.Both{a, b}:
      Rt.ss(b, Rt.ss(a, ss))
    case _:
      ss

def Rt.ss_of(+tx: S.Tx, +st: S.State, +h: {PW.Sx.only(tx) == True{} : Bool}) -> {S.State.sessions(S.Tx.apply(tx, st)) == Rt.ss(tx, S.State.sessions(st)) : Tb.Table(S.Session)}:
  match tx:
    case S.Keep{}:
      {==}
    case S.Aside{+x}:
      match st:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          {==}
    case S.Both{+a, +b}:
      +ea = Rt.ss_of(a, st, P.Bool.and_true_l(PW.Sx.only(a), PW.Sx.only(b), h))
      Equal.trans(Tb.Table(S.Session), S.State.sessions(S.Tx.apply(b, S.Tx.apply(a, st))), Rt.ss(b, S.State.sessions(S.Tx.apply(a, st))), Rt.ss(b, Rt.ss(a, S.State.sessions(st))), Rt.ss_of(b, S.Tx.apply(a, st), P.Bool.and_true_r(PW.Sx.only(a), PW.Sx.only(b), h)), Equal.cong(Tb.Table(S.Session), Tb.Table(S.Session), x => Rt.ss(b, x), S.State.sessions(S.Tx.apply(a, st)), Rt.ss(a, S.State.sessions(st)), ea))
    case S.Put{+key, +ue}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Put{key, ue}, st)) == S.State.sessions(st) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Rephase{+key, +p, +sent}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Rephase{key, p, sent}, st)) == S.State.sessions(st) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Owe{+key, +psi}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Owe{key, psi}, st)) == S.State.sessions(st) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Del{+key}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Del{key}, st)) == S.State.sessions(st) : Tb.Table(S.Session)}, P.Refute.bool(h))

# The actions for the sessions whose contexts go.
def Rt.acts(+a: U32, +sh: Tb.Table(U32), +ss: Tb.Table(S.Session), +seq: U32) -> List<&2, N.Act>:
  +o = Up.N4.deletions(Rt.sift(True{}, a, sh, ss), seq)
  List.append(&2, N.Act, N.Out.acts(o), N.Gone.stops(ss, Rt.sift(False{}, a, sh, Rt.ss(N.Out.tx(o), ss))))

def Rt.drop(+st: S.State, +a: U32) -> {K.Kernel.actions(R.Route.drop(st, a)) == Rt.acts(a, Rt.shape(S.State.ues(st)), S.State.sessions(st), S.State.pfcp_seq(st)) : List<&2, N.Act>}:
  match st:
    case S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +s0 : S.State = S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}
      +left = S.Ues.drop_assoc(a, ues)
      +sh = Rt.shape(ues)
      +rows = Rt.sift(True{}, a, sh, sessions)
      +o = Up.N4.deletions(rows, pfcp_seq)
      +after = Rt.ss(N.Out.tx(o), sessions)
      +res = Rt.acts(a, sh, sessions, pfcp_seq)
      %Equal.sym(Tb.Table(S.Session), S.Sessions.sift(S.SOrphan{left}, sessions), rows, Rt.sift_of(True{}, a, ues, sessions)) : {List.append(&2, N.Act, N.Out.acts(Up.N4.deletions(_, pfcp_seq)), N.Gone.stops(sessions, S.Sessions.sift(S.SOwned{left}, S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.deletions(_, pfcp_seq)), s0))))) == res : List<&2, N.Act>}
      %Equal.sym(Tb.Table(S.Session), S.State.sessions(S.Tx.apply(N.Out.tx(o), s0)), after, Rt.ss_of(N.Out.tx(o), s0, PW.Sx.deletions(rows, pfcp_seq))) : {List.append(&2, N.Act, N.Out.acts(o), N.Gone.stops(sessions, S.Sessions.sift(S.SOwned{left}, _))) == res : List<&2, N.Act>}
      %Equal.sym(Tb.Table(S.Session), S.Sessions.sift(S.SOwned{left}, after), Rt.sift(False{}, a, sh, after), Rt.sift_of(False{}, a, ues, after)) : {List.append(&2, N.Act, N.Out.acts(o), N.Gone.stops(sessions, _)) == res : List<&2, N.Act>}
      {==}

# The handovers ending move no context, no session and no sequence number.
def Rt.assoc_turned(+u: S.Ue, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +hit: Bool) -> {S.Ue.assoc(S.Ue.rephase_if(u, p, sent, hit)) == S.Ue.assoc(u) : U32}:
  match u hit:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl} True{}:
      {==}
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl} False{}:
      {==}

def Rt.assoc_owe(+u: S.Ue, +psi: U32, +hit: Bool) -> {S.Ue.assoc(S.Ue.owe_if(u, psi, hit)) == S.Ue.assoc(u) : U32}:
  match u hit:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl} True{}:
      {==}
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl} False{}:
      {==}

def Rt.row(+k: U32, +a: U32, +b: U32, +x: Tb.Table(U32), +y: Tb.Table(U32), +ea: {a == b : U32}, +ex: {x == y : Tb.Table(U32)}) -> {((k, a) <> x) == ((k, b) <> y) : Tb.Table(U32)}:
  (%Equal.sym(U32, a, b, ea) : {((k, _) <> x) == ((k, b) <> y) : Tb.Table(U32)}; (%Equal.sym(Tb.Table(U32), x, y, ex) : {((k, b) <> _) == ((k, b) <> y) : Tb.Table(U32)}; {==}))

def Rt.rephased(+key: U32, +p: S.Phase, +sent: Maybe<&2, S.Sent>, ues: Tb.Table(S.Ue)) -> {Rt.shape(S.Ues.rephase(key, p, sent, ues)) == Rt.shape(ues) : Tb.Table(U32)}:
  match ues:
    case Nil{}:
      {==}
    case (+k, +u) <> +more:
      Rt.row(k, S.Ue.assoc(S.Ue.rephase_if(u, p, sent, U32.is_eq(k, key))), S.Ue.assoc(u), Rt.shape(S.Ues.rephase(key, p, sent, more)), Rt.shape(more), Rt.assoc_turned(u, p, sent, U32.is_eq(k, key)), Rt.rephased(key, p, sent, more))

def Rt.owes(+key: U32, +psi: U32, ues: Tb.Table(S.Ue)) -> {Rt.shape(S.Ues.owe(key, psi, ues)) == Rt.shape(ues) : Tb.Table(U32)}:
  match ues:
    case Nil{}:
      {==}
    case (+k, +u) <> +more:
      Rt.row(k, S.Ue.assoc(S.Ue.owe_if(u, psi, U32.is_eq(k, key))), S.Ue.assoc(u), Rt.shape(S.Ues.owe(key, psi, more)), Rt.shape(more), Rt.assoc_owe(u, psi, U32.is_eq(k, key)), Rt.owes(key, psi, more))

def Rt.same(+x: S.State, +y: S.State) -> Data:
  Sigma<&2, &2, {Rt.shape(S.State.ues(x)) == Rt.shape(S.State.ues(y)) : Tb.Table(U32)}, _ => Sigma<&2, &2, {S.State.sessions(x) == S.State.sessions(y) : Tb.Table(S.Session)}, _ => {S.State.pfcp_seq(x) == S.State.pfcp_seq(y) : U32}>>

def Rt.same_then(+x: S.State, +y: S.State, +z: S.State, a: Rt.same(x, y), b: Rt.same(y, z)) -> Rt.same(x, z):
  match a:
    case (+a1, (+a2, +a3)):
      match b:
        case (+b1, (+b2, +b3)):
          (Equal.trans(Tb.Table(U32), Rt.shape(S.State.ues(x)), Rt.shape(S.State.ues(y)), Rt.shape(S.State.ues(z)), a1, b1), (Equal.trans(Tb.Table(S.Session), S.State.sessions(x), S.State.sessions(y), S.State.sessions(z), a2, b2), Equal.trans(U32, S.State.pfcp_seq(x), S.State.pfcp_seq(y), S.State.pfcp_seq(z), a3, b3)))

def Rt.quiet(+tx: S.Tx, +st: S.State, +h: {PL.Lv.quiet(tx) == True{} : Bool}) -> Rt.same(S.Tx.apply(tx, st), st):
  match tx:
    case S.Keep{}:
      ({==}, ({==}, {==}))
    case S.Rephase{+key, +p, +sent}:
      match st:
        case S.State{config, subs, assocs, +ues, sessions, pfcp_seq, next_ue, n4}:
          (Rt.rephased(key, p, sent, ues), ({==}, {==}))
    case S.Owe{+key, +psi}:
      match st:
        case S.State{config, subs, assocs, +ues, sessions, pfcp_seq, next_ue, n4}:
          (Rt.owes(key, psi, ues), ({==}, {==}))
    case S.Both{+a, +b}:
      Rt.same_then(S.Tx.apply(b, S.Tx.apply(a, st)), S.Tx.apply(a, st), st, Rt.quiet(b, S.Tx.apply(a, st), P.Bool.and_true_r(PL.Lv.quiet(a), PL.Lv.quiet(b), h)), Rt.quiet(a, st, P.Bool.and_true_l(PL.Lv.quiet(a), PL.Lv.quiet(b), h)))
    case S.Put{+key, +ue}:
      Empty.absurd(Rt.same(S.Tx.apply(S.Put{key, ue}, st), st), P.Refute.bool(h))
    case S.Del{+key}:
      Empty.absurd(Rt.same(S.Tx.apply(S.Del{key}, st), st), P.Refute.bool(h))
    case S.Aside{+x}:
      Empty.absurd(Rt.same(S.Tx.apply(S.Aside{x}, st), st), P.Refute.bool(h))

def Rt.keeps_all(tx: S.Tx, +h: {PL.Lv.quiet(tx) == True{} : Bool}) -> {S.Tx.keeps_sessions(tx) == True{} : Bool}:
  match tx:
    case S.Keep{}:
      {==}
    case S.Rephase{key, p, sent}:
      {==}
    case S.Owe{key, psi}:
      {==}
    case S.Both{+a, +b}:
      P.Bool.and_intro(S.Tx.keeps_sessions(a), S.Tx.keeps_sessions(b), Rt.keeps_all(a, P.Bool.and_true_l(PL.Lv.quiet(a), PL.Lv.quiet(b), h)), Rt.keeps_all(b, P.Bool.and_true_r(PL.Lv.quiet(a), PL.Lv.quiet(b), h)))
    case S.Put{+key, +ue}:
      Empty.absurd({S.Tx.keeps_sessions(S.Put{key, ue}) == True{} : Bool}, P.Refute.bool(h))
    case S.Del{+key}:
      Empty.absurd({S.Tx.keeps_sessions(S.Del{key}) == True{} : Bool}, P.Refute.bool(h))
    case S.Aside{+x}:
      Empty.absurd({S.Tx.keeps_sessions(S.Aside{x}) == True{} : Bool}, P.Refute.bool(h))

# The actions of a reset.
def Rt.all(+st: S.State, +a: U32) -> List<&2, N.Act>:
  List.append(&2, N.Act, N.Out.acts(Ho.Ho.downs(a, S.State.ues(st))), Rt.acts(a, Rt.shape(S.State.ues(st)), S.State.sessions(st), S.State.pfcp_seq(st)))

def Rt.drop_same(+x: S.State, +y: S.State, +a: U32, h: Rt.same(x, y)) -> {K.Kernel.actions(R.Route.drop(x, a)) == Rt.acts(a, Rt.shape(S.State.ues(y)), S.State.sessions(y), S.State.pfcp_seq(y)) : List<&2, N.Act>}:
  match h:
    case (+h1, (+h2, +h3)):
      +z = Rt.acts(a, Rt.shape(S.State.ues(y)), S.State.sessions(y), S.State.pfcp_seq(y))
      %Equal.sym(List<&2, N.Act>, K.Kernel.actions(R.Route.drop(x, a)), Rt.acts(a, Rt.shape(S.State.ues(x)), S.State.sessions(x), S.State.pfcp_seq(x)), Rt.drop(x, a)) : {_ == z : List<&2, N.Act>}
      %Equal.sym(Tb.Table(U32), Rt.shape(S.State.ues(x)), Rt.shape(S.State.ues(y)), h1) : {Rt.acts(a, _, S.State.sessions(x), S.State.pfcp_seq(x)) == z : List<&2, N.Act>}
      %Equal.sym(Tb.Table(S.Session), S.State.sessions(x), S.State.sessions(y), h2) : {Rt.acts(a, Rt.shape(S.State.ues(y)), _, S.State.pfcp_seq(x)) == z : List<&2, N.Act>}
      %Equal.sym(U32, S.State.pfcp_seq(x), S.State.pfcp_seq(y), h3) : {Rt.acts(a, Rt.shape(S.State.ues(y)), S.State.sessions(y), _) == z : List<&2, N.Act>}
      {==}

def Rt.applied(+st: S.State, +o: N.GOut(), +h: {PL.Lv.quiet(N.Out.tx(o)) == True{} : Bool}) -> Rt.same(N.Step.state(N.Step.of(st, o)), st):
  match o:
    case (+tx, acts):
      Rt.quiet(tx, st, h)

def Rt.app_nil(xs: List<&2, N.Act>) -> {List.append(&2, N.Act, xs, []) == xs : List<&2, N.Act>}:
  match xs:
    case Nil{}:
      {==}
    case +a <> +more:
      Equal.cong(List<&2, N.Act>, List<&2, N.Act>, l => a <> l, List.append(&2, N.Act, more, []), more, Rt.app_nil(more))

def Rt.ended(+st: S.State, +o: N.GOut(), +h: {PL.Lv.quiet(N.Out.tx(o)) == True{} : Bool}) -> {N.Step.acts(N.Step.of(st, o)) == N.Out.acts(o) : List<&2, N.Act>}:
  +g = S.State.sessions(S.Tx.apply(N.Out.tx(o), st))
  %Equal.sym(List<&2, N.Act>, N.Step.acts(N.Step.of(st, o)), List.append(&2, N.Act, N.Out.acts(o), N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), g)), PRb.Rb.step_acts(st, o)) : {_ == N.Out.acts(o) : List<&2, N.Act>}
  %Equal.sym(Bool, S.Tx.keeps_sessions(N.Out.tx(o)), True{}, Rt.keeps_all(N.Out.tx(o), h)) : {List.append(&2, N.Act, N.Out.acts(o), N.Gone.when(_, S.State.sessions(st), g)) == N.Out.acts(o) : List<&2, N.Act>}
  Rt.app_nil(N.Out.acts(o))

def Rt.reset(+st: S.State, +a: U32) -> {K.Kernel.actions(R.Route.reset(st, a)) == Rt.all(st, a) : List<&2, N.Act>}:
  +o = Ho.Ho.down(st, a)
  +hq = P.Bool.and_true_r(PL.Lv.okl(st, o), PL.Lv.quiet(N.Out.tx(o)), PL.Lw.ho_down_q(st, a))
  +x = N.Step.state(N.Step.of(st, o))
  %Equal.sym(List<&2, N.Act>, N.Step.acts(N.Step.of(st, o)), N.Out.acts(o), Rt.ended(st, o, hq)) : {List.append(&2, N.Act, _, N.Step.acts(R.Route.drop(x, a))) == Rt.all(st, a) : List<&2, N.Act>}
  %Equal.sym(List<&2, N.Act>, N.Step.acts(R.Route.drop(x, a)), Rt.acts(a, Rt.shape(S.State.ues(st)), S.State.sessions(st), S.State.pfcp_seq(st)), Rt.drop_same(x, st, a, Rt.applied(st, o, hq))) : {List.append(&2, N.Act, N.Out.acts(o), _) == Rt.all(st, a) : List<&2, N.Act>}
  {==}

# No security protected NAS message
# ---------------------------------
def Rt.mute(+st: S.State, +a: U32) -> {PF.Fs.amute(Rt.all(st, a)) == True{} : Bool}:
  +sh = Rt.shape(S.State.ues(st))
  +ss = S.State.sessions(st)
  +rows = Rt.sift(True{}, a, sh, ss)
  +o = Up.N4.deletions(rows, S.State.pfcp_seq(st))
  +kept = Rt.sift(False{}, a, sh, Rt.ss(N.Out.tx(o), ss))
  PF.Fs.amute_app(N.Out.acts(Ho.Ho.downs(a, S.State.ues(st))), List.append(&2, N.Act, N.Out.acts(o), N.Gone.stops(ss, kept)), PF.Fs.downs_mute(a, S.State.ues(st)), PF.Fs.amute_app(N.Out.acts(o), N.Gone.stops(ss, kept), P.Bool.and_true_r(PF.Fs.tmute(N.Out.tx(o)), PF.Fs.amute(N.Out.acts(o)), PF.Fs.deletions_mute(rows, S.State.pfcp_seq(st))), PF.Fs.gone_mute(False{}, ss, kept)))

# How many actions
# ----------------
def Rt.settle_short(+k: U32, +u: S.Ue, +room: Bool) -> {PUp.Us.short(1n, List.append(&2, N.Act, Ho.Ho.settle(k, u, room, False{}), [])) == True{} : Bool}:
  match room:
    case True{}:
      {==}
    case False{}:
      {==}

def Rt.lost_short(+k: U32, +u: S.Ue, +leg: S.Leg) -> {PUp.Us.short(1n, Ho.Ho.lost(k, u, leg)) == True{} : Bool}:
  match leg:
    case S.Asked{t}:
      {==}
    case S.Acked{t, r, s, ts}:
      {==}
    case S.Gone{}:
      {==}

def Rt.drop_short(+k: U32, +leg: S.Leg) -> {PUp.Us.short(2n, Ho.Ho.drop(k, leg, Ho.Ho.radio(G.CauseRadioNetwork.unspecified()))) == True{} : Bool}:
  match leg:
    case S.Asked{t}:
      {==}
    case S.Acked{t, r, s, ts}:
      {==}
    case S.Gone{}:
      {==}

def Rt.leg_short(+k: U32, +u: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +leg: S.Leg, +owed: List<&2, U32>, +t: Bool, +s: Bool) -> {PUp.Us.short(2n, N.Out.acts(Ho.Ho.down_leg(k, u, ctx, nh, leg, owed, t, s))) == True{} : Bool}:
  match owed t s:
    case Nil{} True{} _:
      PUp.Us.short_app(1n, 1n, Ho.Ho.lost(k, u, leg), List.append(&2, N.Act, Ho.Ho.settle(k, u, N.Out.room(ctx), False{}), []), Rt.lost_short(k, u, leg), Rt.settle_short(k, u, N.Out.room(ctx)))
    case p <> more True{} _:
      PUp.Us.short_app(1n, 1n, Ho.Ho.lost(k, u, leg), [N.TimerStart{Some{k}, k, Ho.Ho.turn_ms()}], Rt.lost_short(k, u, leg), {==})
    case _ False{} True{}:
      Rt.drop_short(k, leg)
    case _ False{} False{}:
      {==}

def Rt.side_short(+k: U32, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +b: Bool) -> {PUp.Us.short(2n, N.Out.acts(Ho.Ho.down_side(k, ctx, nh, b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Rt.row_short(+a: U32, +k: U32, +u: S.Ue, +p: S.Phase) -> {PUp.Us.short(2n, N.Out.acts(Ho.Ho.down_row(a, k, u, p))) == True{} : Bool}:
  match p:
    case S.Handover{+ctx, +nh, source, +leg, +owed}:
      Rt.leg_short(k, u, ctx, nh, leg, owed, Ho.Ho.aimed(u, a), U32.is_eq(S.Ue.assoc(u), a))
    case S.Registered{+ctx, +nh, +released}:
      Rt.side_short(k, ctx, nh, Ho.Ho.waits(u, a, S.Side.assoc(released)))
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
    case S.Switching{ctx, nh, released}:
      {==}
    case S.Renewing{guard, ctx, nh, step}:
      {==}
    case S.Releasing{guard}:
      {==}

def Rt.downs_short(+a: U32, ues: Tb.Table(S.Ue)) -> {PUp.Us.short(S.Rows.times(S.Ue, 2n, ues), N.Out.acts(Ho.Ho.downs(a, ues))) == True{} : Bool}:
  match ues:
    case Nil{}:
      {==}
    case (+k, +u) <> +more:
      +x = Ho.Ho.down_row(a, k, u, S.Ue.phase(u))
      +y = Ho.Ho.downs(a, more)
      (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(x, y)), List.append(&2, N.Act, N.Out.acts(x), N.Out.acts(y)), PF.Fs.acts_join(x, y)) : {PUp.Us.short(Nat.add(2n, S.Rows.times(S.Ue, 2n, more)), _) == True{} : Bool}; PUp.Us.short_app(2n, S.Rows.times(S.Ue, 2n, more), N.Out.acts(x), N.Out.acts(y), Rt.row_short(a, k, u, S.Ue.phase(u)), Rt.downs_short(a, more)))

def Rt.del_short(+k: U32, +s: S.Session, +seq: U32, +rows: Tb.Table(S.Session), +n: Nat, +known: Bool, ih: @q:U32 -> {PUp.Us.short(n, N.Out.acts(Up.N4.deletions(rows, q))) == True{} : Bool}) -> {PUp.Us.short(Nat.add(2n, n), N.Out.acts(Up.N4.delete_if(k, s, seq, q => Up.N4.deletions(rows, q), known))) == True{} : Bool}:
  match known:
    case True{}:
      +x : N.GOut() = (S.Both{S.Aside{S.Revar{k, S.SVar{S.Session.up_seid(s), seq, S.Deleting{S.Guard{0}, Up.N4.delete(S.Session.up_seid(s), seq)}}}}, S.Aside{S.BumpSeq{1}}}, [N.Pfcp{S.Session.tag(s), Up.N4.delete(S.Session.up_seid(s), seq)}, N.TimerStart{None{}, k, Up.N4.t1_ms()}])
      +y = Up.N4.deletions(rows, U32.add(seq, 1))
      (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(x, y)), List.append(&2, N.Act, N.Out.acts(x), N.Out.acts(y)), PF.Fs.acts_join(x, y)) : {PUp.Us.short(Nat.add(2n, n), _) == True{} : Bool}; ih(U32.add(seq, 1)))
    case False{}:
      +x : N.GOut() = (S.Aside{S.DelSession{k}}, [])
      +y = Up.N4.deletions(rows, seq)
      (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(x, y)), N.Out.acts(y), PF.Fs.acts_join(x, y)) : {PUp.Us.short(Nat.add(2n, n), _) == True{} : Bool}; PUp.Us.short_after(2n, n, N.Out.acts(y), ih(seq)))

def Rt.dels_keep(+k: U32, +s: S.Session, +rest: Tb.Table(S.Session), +n: Nat, +b: Bool, +seq: U32, ih: @q:U32 -> {PUp.Us.short(n, N.Out.acts(Up.N4.deletions(rest, q))) == True{} : Bool}) -> {PUp.Us.short(Nat.add(2n, n), N.Out.acts(Up.N4.deletions(Tb.Table.keep(S.Session, k, s, rest, b), seq))) == True{} : Bool}:
  match b:
    case True{}:
      Rt.del_short(k, s, seq, rest, n, S.Session.known(s), ih)
    case False{}:
      PUp.Us.short_after(2n, n, N.Out.acts(Up.N4.deletions(rest, seq)), ih(seq))

def Rt.dels_short(+a: U32, +sh: Tb.Table(U32), ss: Tb.Table(S.Session), +seq: U32) -> {PUp.Us.short(S.Rows.times(S.Session, 2n, ss), N.Out.acts(Up.N4.deletions(Rt.sift(True{}, a, sh, ss), seq))) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      Rt.dels_keep(k, s, Rt.sift(True{}, a, sh, more), S.Rows.times(S.Session, 2n, more), Rt.keeps(s, a, sh, True{}), seq, q => Rt.dels_short(a, sh, more, q))

def Rt.cancel_short(+k: U32, +g: Maybe<&2, S.Guard>) -> {PUp.Us.short(1n, N.Guard.cancel(k, g)) == True{} : Bool}:
  match g:
    case None{}:
      {==}
    case Some{guard}:
      {==}

def Rt.gone_row(+k: U32, +s: S.Session, +kept: Bool) -> {PUp.Us.short(1n, N.Gone.row(k, s, kept)) == True{} : Bool}:
  match kept:
    case True{}:
      {==}
    case False{}:
      Rt.cancel_short(k, S.SPhase.guard(S.Session.phase(s)))

def Rt.stops_short(ss: Tb.Table(S.Session), +after: Tb.Table(S.Session)) -> {PUp.Us.short(S.Rows.times(S.Session, 1n, ss), N.Gone.cancels(ss, after)) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      PUp.Us.short_app(1n, S.Rows.times(S.Session, 1n, more), N.Gone.row(k, s, Tb.Table.has(S.Session, k, after)), N.Gone.cancels(more, after), Rt.gone_row(k, s, Tb.Table.has(S.Session, k, after)), Rt.stops_short(more, after))

def Rt.thrice(ss: Tb.Table(S.Session)) -> {Nat.add(S.Rows.times(S.Session, 2n, ss), S.Rows.times(S.Session, 1n, ss)) == S.Rows.times(S.Session, 3n, ss) : Nat}:
  match ss:
    case Nil{}:
      {==}
    case (k, s) <> +more:
      +x = S.Rows.times(S.Session, 2n, more)
      +y = S.Rows.times(S.Session, 1n, more)
      +z = S.Rows.times(S.Session, 3n, more)
      Equal.cong(Nat, Nat, n => 2n+n, Nat.add(x, 1n+y), 1n+z, Equal.trans(Nat, Nat.add(x, 1n+y), 1n+Nat.add(x, y), 1n+z, Equal.sym(Nat, 1n+Nat.add(x, y), Nat.add(x, 1n+y), PA.Nat.add_succ(x, y)), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(x, y), z, Rt.thrice(more))))

def Rt.most(+st: S.State) -> Nat:
  Nat.add(S.Rows.times(S.Ue, 2n, S.State.ues(st)), S.Rows.times(S.Session, 3n, S.State.sessions(st)))

def Rt.short(+st: S.State, +a: U32) -> {PUp.Us.short(Rt.most(st), Rt.all(st, a)) == True{} : Bool}:
  +sh = Rt.shape(S.State.ues(st))
  +ss = S.State.sessions(st)
  +o = Up.N4.deletions(Rt.sift(True{}, a, sh, ss), S.State.pfcp_seq(st))
  +kept = Rt.sift(False{}, a, sh, Rt.ss(N.Out.tx(o), ss))
  +x = S.Rows.times(S.Session, 2n, ss)
  +y = S.Rows.times(S.Session, 1n, ss)
  +hs : {PUp.Us.short(y, N.Gone.stops(ss, kept)) == True{} : Bool} = PGn.Gn.by(g => {PUp.Us.short(y, g) == True{} : Bool}, ss, kept, Rt.stops_short(ss, kept))
  +hd : {PUp.Us.short(S.Rows.times(S.Session, 3n, ss), Rt.acts(a, sh, ss, S.State.pfcp_seq(st))) == True{} : Bool} = (%Rt.thrice(ss) : {PUp.Us.short(_, Rt.acts(a, sh, ss, S.State.pfcp_seq(st))) == True{} : Bool}; PUp.Us.short_app(x, y, N.Out.acts(o), N.Gone.stops(ss, kept), Rt.dels_short(a, sh, ss, S.State.pfcp_seq(st)), hs))
  PUp.Us.short_app(S.Rows.times(S.Ue, 2n, S.State.ues(st)), S.Rows.times(S.Session, 3n, ss), N.Out.acts(Ho.Ho.downs(a, S.State.ues(st))), Rt.acts(a, sh, ss, S.State.pfcp_seq(st)), Rt.downs_short(a, S.State.ues(st)), hd)

# Whatever is owed
# ----------------
def Rt.lost_same(+k: U32, +a0: U32, +ri: B.Bytes(), +sm: U32, +sp: Maybe<&2, B.Digits()>, +tm: Maybe<&2, U32>, +rg: B.Bytes(), +n: U32, +ld: B.Bytes(), +p: S.Phase, +q: S.Phase, +leg: S.Leg) -> {Ho.Ho.lost(k, S.Ue{a0, ri, sm, sp, tm, rg, n, p, ld}, leg) == Ho.Ho.lost(k, S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, leg) : List<&2, N.Act>}:
  match leg:
    case S.Asked{t}:
      {==}
    case S.Acked{t, r, s, ts}:
      {==}
    case S.Gone{}:
      {==}

def Rt.settle_same(+k: U32, +a0: U32, +ri: B.Bytes(), +sm: U32, +sp: Maybe<&2, B.Digits()>, +tm: Maybe<&2, U32>, +rg: B.Bytes(), +n: U32, +ld: B.Bytes(), +p: S.Phase, +q: S.Phase, +room: Bool) -> {Ho.Ho.settle(k, S.Ue{a0, ri, sm, sp, tm, rg, n, p, ld}, room, False{}) == Ho.Ho.settle(k, S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, room, False{}) : List<&2, N.Act>}:
  match room:
    case True{}:
      {==}
    case False{}:
      {==}

def Rt.leg_same(+k: U32, +a0: U32, +ri: B.Bytes(), +sm: U32, +sp: Maybe<&2, B.Digits()>, +tm: Maybe<&2, U32>, +rg: B.Bytes(), +n: U32, +ld: B.Bytes(), +p: S.Phase, +q: S.Phase, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +leg: S.Leg, +owed: List<&2, U32>, +psi: U32, +more: List<&2, U32>, +t: Bool, +s: Bool) -> {N.Out.acts(Ho.Ho.down_leg(k, S.Ue{a0, ri, sm, sp, tm, rg, n, p, ld}, ctx, nh, leg, S.Owed.instead(owed, psi <> more), t, s)) == N.Out.acts(Ho.Ho.down_leg(k, S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, ctx, nh, leg, owed, t, s)) : List<&2, N.Act>}:
  match owed t s:
    case Nil{} True{} _:
      +z = List.append(&2, N.Act, Ho.Ho.lost(k, S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, leg), List.append(&2, N.Act, Ho.Ho.settle(k, S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, N.Out.room(ctx), False{}), []))
      (%Rt.lost_same(k, a0, ri, sm, sp, tm, rg, n, ld, q, p, leg) : {List.append(&2, N.Act, _, List.append(&2, N.Act, Ho.Ho.settle(k, S.Ue{a0, ri, sm, sp, tm, rg, n, p, ld}, N.Out.room(ctx), False{}), [])) == z : List<&2, N.Act>}; (%Rt.settle_same(k, a0, ri, sm, sp, tm, rg, n, ld, q, p, N.Out.room(ctx)) : {List.append(&2, N.Act, Ho.Ho.lost(k, S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, leg), List.append(&2, N.Act, _, [])) == z : List<&2, N.Act>}; {==}))
    case o <> rest True{} _:
      +x : List<&2, N.Act> = [N.TimerStart{Some{k}, k, Ho.Ho.turn_ms()}]
      (%Rt.lost_same(k, a0, ri, sm, sp, tm, rg, n, ld, q, p, leg) : {List.append(&2, N.Act, _, x) == List.append(&2, N.Act, Ho.Ho.lost(k, S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, leg), x) : List<&2, N.Act>}; {==})
    case _ False{} True{}:
      {==}
    case _ False{} False{}:
      {==}

def Rt.phase_same(+k: U32, +a: U32, +a0: U32, +ri: B.Bytes(), +sm: U32, +sp: Maybe<&2, B.Digits()>, +tm: Maybe<&2, U32>, +rg: B.Bytes(), +n: U32, +ld: B.Bytes(), +p: S.Phase, +psi: U32, +more: List<&2, U32>) -> {N.Out.acts(Ho.Ho.down_row(a, k, S.Ue{a0, ri, sm, sp, tm, rg, n, S.Phase.owing(psi <> more, p), ld}, S.Phase.owing(psi <> more, p))) == N.Out.acts(Ho.Ho.down_row(a, k, S.Ue{a0, ri, sm, sp, tm, rg, n, p, ld}, p)) : List<&2, N.Act>}:
  match p:
    case S.Handover{+ctx, +nh, +source, +leg, +owed}:
      +q : S.Phase = S.Handover{ctx, nh, source, leg, owed}
      Rt.leg_same(k, a0, ri, sm, sp, tm, rg, n, ld, S.Phase.owing(psi <> more, q), q, ctx, nh, leg, owed, psi, more, Ho.Ho.aimed(S.Ue{a0, ri, sm, sp, tm, rg, n, q, ld}, a), U32.is_eq(a0, a))
    case S.Registered{ctx, nh, released}:
      {==}
    case S.Renewing{guard, ctx, nh, S.Challenge{av, resynced}}:
      {==}
    case S.Renewing{guard, ctx, nh, S.Rekey{old, owed}}:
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
    case S.Switching{ctx, nh, released}:
      {==}
    case S.Releasing{guard}:
      {==}

def Rt.row_same(+k: U32, +a: U32, +u: S.Ue, +psi: U32, +more: List<&2, U32>) -> {N.Out.acts(Ho.Ho.down_row(a, k, S.Ue.with_phase(u, S.Phase.owing(psi <> more, S.Ue.phase(u))), S.Ue.phase(S.Ue.with_phase(u, S.Phase.owing(psi <> more, S.Ue.phase(u)))))) == N.Out.acts(Ho.Ho.down_row(a, k, u, S.Ue.phase(u))) : List<&2, N.Act>}:
  match u:
    case S.Ue{+a0, +ri, +sm, +sp, +tm, +rg, +n, +p, +ld}:
      Rt.phase_same(k, a, a0, ri, sm, sp, tm, rg, n, ld, p, psi, more)

def Rt.downs_same(+a: U32, ues: Tb.Table(S.Ue), +psi: U32, +more: List<&2, U32>) -> {N.Out.acts(Ho.Ho.downs(a, S.Ues.owing(psi <> more, ues))) == N.Out.acts(Ho.Ho.downs(a, ues)) : List<&2, N.Act>}:
  match ues:
    case Nil{}:
      {==}
    case (+k, +u) <> +rest:
      +v = S.Ue.with_phase(u, S.Phase.owing(psi <> more, S.Ue.phase(u)))
      +x1 = Ho.Ho.down_row(a, k, v, S.Ue.phase(v))
      +y1 = Ho.Ho.downs(a, S.Ues.owing(psi <> more, rest))
      +x = Ho.Ho.down_row(a, k, u, S.Ue.phase(u))
      +y = Ho.Ho.downs(a, rest)
      %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(x1, y1)), List.append(&2, N.Act, N.Out.acts(x1), N.Out.acts(y1)), PF.Fs.acts_join(x1, y1)) : {_ == N.Out.acts(N.Out.join(x, y)) : List<&2, N.Act>}
      %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(x, y)), List.append(&2, N.Act, N.Out.acts(x), N.Out.acts(y)), PF.Fs.acts_join(x, y)) : {List.append(&2, N.Act, N.Out.acts(x1), N.Out.acts(y1)) == _ : List<&2, N.Act>}
      %Equal.sym(List<&2, N.Act>, N.Out.acts(x1), N.Out.acts(x), Rt.row_same(k, a, u, psi, more)) : {List.append(&2, N.Act, _, N.Out.acts(y1)) == List.append(&2, N.Act, N.Out.acts(x), N.Out.acts(y)) : List<&2, N.Act>}
      %Equal.sym(List<&2, N.Act>, N.Out.acts(y1), N.Out.acts(y), Rt.downs_same(a, rest, psi, more)) : {List.append(&2, N.Act, N.Out.acts(x), _) == List.append(&2, N.Act, N.Out.acts(x), N.Out.acts(y)) : List<&2, N.Act>}
      {==}

def Rt.assoc_owing(+u: S.Ue, +p: S.Phase) -> {S.Ue.assoc(S.Ue.with_phase(u, p)) == S.Ue.assoc(u) : U32}:
  match u:
    case S.Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      {==}

def Rt.shape_same(+o: List<&2, U32>, ues: Tb.Table(S.Ue)) -> {Rt.shape(S.Ues.owing(o, ues)) == Rt.shape(ues) : Tb.Table(U32)}:
  match ues:
    case Nil{}:
      {==}
    case (+k, +u) <> +more:
      Rt.row(k, S.Ue.assoc(S.Ue.with_phase(u, S.Phase.owing(o, S.Ue.phase(u)))), S.Ue.assoc(u), Rt.shape(S.Ues.owing(o, more)), Rt.shape(more), Rt.assoc_owing(u, S.Phase.owing(o, S.Ue.phase(u))), Rt.shape_same(o, more))

def Rt.all_same(+st: S.State, +a: U32, +psi: U32, +more: List<&2, U32>) -> {Rt.all(S.State.owing(psi <> more, st), a) == Rt.all(st, a) : List<&2, N.Act>}:
  match st:
    case S.State{config, subs, assocs, +ues, +sessions, +pfcp_seq, next_ue, n4}:
      +z = List.append(&2, N.Act, N.Out.acts(Ho.Ho.downs(a, ues)), Rt.acts(a, Rt.shape(ues), sessions, pfcp_seq))
      %Equal.sym(List<&2, N.Act>, N.Out.acts(Ho.Ho.downs(a, S.Ues.owing(psi <> more, ues))), N.Out.acts(Ho.Ho.downs(a, ues)), Rt.downs_same(a, ues, psi, more)) : {List.append(&2, N.Act, _, Rt.acts(a, Rt.shape(S.Ues.owing(psi <> more, ues)), sessions, pfcp_seq)) == z : List<&2, N.Act>}
      %Equal.sym(Tb.Table(U32), Rt.shape(S.Ues.owing(psi <> more, ues)), Rt.shape(ues), Rt.shape_same(psi <> more, ues)) : {List.append(&2, N.Act, N.Out.acts(Ho.Ho.downs(a, ues)), Rt.acts(a, _, sessions, pfcp_seq)) == z : List<&2, N.Act>}
      {==}

def Rt.reset_same(+st: S.State, +a: U32, +psi: U32, +more: List<&2, U32>) -> {K.Kernel.actions(R.Route.reset(S.State.owing(psi <> more, st), a)) == K.Kernel.actions(R.Route.reset(st, a)) : List<&2, N.Act>}:
  +x = S.State.owing(psi <> more, st)
  Equal.trans(List<&2, N.Act>, K.Kernel.actions(R.Route.reset(x, a)), Rt.all(x, a), K.Kernel.actions(R.Route.reset(st, a)), Rt.reset(x, a), Equal.trans(List<&2, N.Act>, Rt.all(x, a), Rt.all(st, a), K.Kernel.actions(R.Route.reset(st, a)), Rt.all_same(st, a, psi, more), Equal.sym(List<&2, N.Act>, K.Kernel.actions(R.Route.reset(st, a)), Rt.all(st, a), Rt.reset(st, a))))

def Rt.config(+st: S.State, +o: List<&2, U32>) -> {S.State.config(S.State.owing(o, st)) == S.State.config(st) : Maybe<&2, S.Cfg>}:
  match st:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}

def Rt.mutes(+st: S.State, +a: U32) -> {PF.Fs.amute(K.Kernel.actions(R.Route.reset(st, a))) == True{} : Bool}:
  (%Equal.sym(List<&2, N.Act>, K.Kernel.actions(R.Route.reset(st, a)), Rt.all(st, a), Rt.reset(st, a)) : {PF.Fs.amute(_) == True{} : Bool}; Rt.mute(st, a))

def Rt.shorts(+st: S.State, +a: U32) -> {PUp.Us.short(Rt.most(st), K.Kernel.actions(R.Route.reset(st, a))) == True{} : Bool}:
  (%Equal.sym(List<&2, N.Act>, K.Kernel.actions(R.Route.reset(st, a)), Rt.all(st, a), Rt.reset(st, a)) : {PUp.Us.short(Rt.most(st), _) == True{} : Bool}; Rt.short(st, a))

# NG Setup's step: the reset, then its answer.
def Rt.Setup(+st: S.State, +a: U32, +k: U32, +psi: U32, +more: List<&2, U32>, +s: N.Step(), +s2: N.Step()) -> Type:
  {N.Acts.nas(k, K.Kernel.actions(s)) == [] : List<&2, B.Bytes()>}
  & {Nat.is_le(List.length(&2, N.Act, K.Kernel.actions(s)), 1n+Rt.most(st)) == True{} : Bool}
  & {K.Kernel.actions(s2) == K.Kernel.actions(s) : List<&2, N.Act>}

def Rt.setup(+st: S.State, +a: U32, +k: U32, +psi: U32, +more: List<&2, U32>, +v: V.NGSetupRequest.View) -> Rt.Setup(st, a, k, psi, more, R.Route.setup(st, a, Done{v}), R.Route.setup(S.State.owing(psi <> more, st), a, Done{v})):
  +x = S.State.owing(psi <> more, st)
  +xs = K.Kernel.actions(R.Route.reset(st, a))
  +t : List<&2, N.Act> = [N.Setup{a, N.NgSetup.reply(S.State.config(st), v)}]
  (PF.Fs.amute_nas(k, List.append(&2, N.Act, xs, t), PF.Fs.amute_app(xs, t, Rt.mutes(st, a), {==})),
   PUp.Us.short_is(1n+Rt.most(st), List.append(&2, N.Act, xs, t), PUp.Us.short_rev(1n, Rt.most(st), xs, t, Rt.shorts(st, a), {==})),
   (%Equal.sym(List<&2, N.Act>, K.Kernel.actions(R.Route.reset(x, a)), xs, Rt.reset_same(st, a, psi, more)) : {List.append(&2, N.Act, _, [N.Setup{a, N.NgSetup.reply(S.State.config(x), v)}]) == List.append(&2, N.Act, xs, t) : List<&2, N.Act>}; (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(x), S.State.config(st), Rt.config(st, psi <> more)) : {List.append(&2, N.Act, xs, [N.Setup{a, N.NgSetup.reply(_, v)}]) == List.append(&2, N.Act, xs, t) : List<&2, N.Act>}; {==})))

def L.amf.reset.bounded(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, v, k, psi, more):
  +x = S.State.owing(psi <> more, st)
  +note : N.Act = N.Note{F.Info{}, "NGAP: association down; its UE contexts and sessions released"}
  +xs = K.Kernel.actions(R.Route.reset(st, assoc))
  ((PF.Fs.amute_nas(k, xs, Rt.mutes(st, assoc)),
    PUp.Us.short_is(1n+Rt.most(st), note <> xs, Rt.shorts(st, assoc)),
    Equal.cong(List<&2, N.Act>, List<&2, N.Act>, l => note <> l, K.Kernel.actions(R.Route.reset(x, assoc)), xs, Rt.reset_same(st, assoc, psi, more))),
   +ep => +ei => +ev => (%Equal.sym(N.Step(), K.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy), R.Route.setup(st, assoc, Done{v}), PH.Rs.setup_step(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, v, ep, ei, ev)) : Rt.Setup(st, assoc, k, psi, more, _, K.Kernel.step(x, F.NgapData{assoc, stream, len, bytes}, entropy)); (%Equal.sym(N.Step(), K.Kernel.step(x, F.NgapData{assoc, stream, len, bytes}, entropy), R.Route.setup(x, assoc, Done{v}), PH.Rs.setup_step(x, entropy, assoc, stream, len, bytes, crit, value, ies, c, v, ep, ei, ev)) : Rt.Setup(st, assoc, k, psi, more, R.Route.setup(st, assoc, Done{v}), _); Rt.setup(st, assoc, k, psi, more, v))))
