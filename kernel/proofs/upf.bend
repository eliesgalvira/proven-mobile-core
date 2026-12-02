import Base
import ../bytes.bend as B
import ../tlv.bend as T
import ../ngap/gen/types.bend as G
import ../nas/security.bend as Sec
import ../pfcp.bend as Pf
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ../smf/n4.bend as Up
import ../smf/gsm.bend as Gsm
import ../LAWS.bend as L
import ./lib.bend as P
import ./walk.bend as PW
import ./fresh.bend as PF
import ./takeover.bend as PT
import ./liveness.bend as PL
import ./smf.bend as PSm
import ./owed.bend as PO
import ./release.bend as PRb

# The sessions the UPF lost (Gsm.Gsm.lost): the laws of a UPF that restarted or
# took an association set up anew.

# The session table
# -----------------
# Every live row of a table has its key among the rows forgotten.
def Us.covers(+rows: Tb.Table(S.Session), t: Tb.Table(S.Session)) -> Bool:
  match t:
    case Nil{}:
      True{}
    case (+k, s) <> more:
      Bool.and(Bool.or(Bool.not(S.SPhase.live(S.Session.phase(s))), Tb.Table.has(S.Session, k, rows)), Us.covers(rows, more))

def Us.has_cons(+k: U32, +k0: U32, +s0: S.Session, +rows: Tb.Table(S.Session), +b: Bool, +h: {Tb.Table.has(S.Session, k, rows) == True{} : Bool}) -> {Tb.Table.present(S.Session, Tb.Table.hit(S.Session, s0, Tb.Table.get(S.Session, k, rows), b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def Us.covers_cons(+k0: U32, +s0: S.Session, +rows: Tb.Table(S.Session), t: Tb.Table(S.Session), +h: {Us.covers(rows, t) == True{} : Bool}) -> {Us.covers((k0, s0) <> rows, t) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +n = Bool.not(S.SPhase.live(S.Session.phase(s)))
      +a = Bool.or(n, Tb.Table.has(S.Session, k, rows))
      P.Bool.and_intro(Bool.or(n, Tb.Table.has(S.Session, k, (k0, s0) <> rows)), Us.covers((k0, s0) <> rows, more), P.Bool.or_mono(n, Tb.Table.has(S.Session, k, rows), Tb.Table.has(S.Session, k, (k0, s0) <> rows), P.Bool.and_true_l(a, Us.covers(rows, more), h), e => Us.has_cons(k, k0, s0, rows, U32.is_eq(k0, k), e)), Us.covers_cons(k0, s0, rows, more, P.Bool.and_true_r(a, Us.covers(rows, more), h)))

def Us.covers_row(+k: U32, +s: S.Session, +rows: Tb.Table(S.Session), +more: Tb.Table(S.Session), +b: Bool, +eb: {S.SPhase.live(S.Session.phase(s)) == b : Bool}, +h: {Us.covers(rows, more) == True{} : Bool}) -> {Us.covers(Tb.Table.keep(S.Session, k, s, rows, b), (k, s) <> more) == True{} : Bool}:
  match b:
    case True{}:
      +n = Bool.not(S.SPhase.live(S.Session.phase(s)))
      +hk : {Tb.Table.has(S.Session, k, (k, s) <> rows) == True{} : Bool} = (%Equal.sym(Bool, U32.is_eq(k, k), True{}, P.U32.is_eq_refl(k)) : {Tb.Table.present(S.Session, Tb.Table.hit(S.Session, s, Tb.Table.get(S.Session, k, rows), _)) == True{} : Bool}; {==})
      P.Bool.and_intro(Bool.or(n, Tb.Table.has(S.Session, k, (k, s) <> rows)), Us.covers((k, s) <> rows, more), P.Bool.or_r(n, Tb.Table.has(S.Session, k, (k, s) <> rows), hk), Us.covers_cons(k, s, rows, more, h))
    case False{}:
      (%Equal.sym(Bool, S.SPhase.live(S.Session.phase(s)), False{}, eb) : {Bool.and(Bool.or(Bool.not(_), Tb.Table.has(S.Session, k, rows)), Us.covers(rows, more)) == True{} : Bool}; h)

def Us.covers_living(t: Tb.Table(S.Session)) -> {Us.covers(S.Sessions.sift(S.SLiving{}, t), t) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      Us.covers_row(k, s, S.Sessions.sift(S.SLiving{}, more), more, S.SPhase.live(S.Session.phase(s)), {==}, Us.covers_living(more))

def Us.covers_none(t: Tb.Table(S.Session), +h: {Us.covers([], t) == True{} : Bool}) -> {S.Sessions.dying(t) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +n = Bool.not(S.SPhase.live(S.Session.phase(s)))
      P.Bool.and_intro(n, S.Sessions.dying(more), P.Bool.or_true_l(n, False{}, {==}, P.Bool.and_true_l(Bool.or(n, False{}), Us.covers([], more), h)), Us.covers_none(more, P.Bool.and_true_r(Bool.or(n, False{}), Us.covers([], more), h)))

def Us.covers_del_row(+key: U32, +s0: S.Session, +rows: Tb.Table(S.Session), +k: U32, +s: S.Session, +rest: Tb.Table(S.Session), +b: Bool, +eb: {U32.is_eq(key, k) == b : Bool}, +h: {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(s))), Tb.Table.present(S.Session, Tb.Table.hit(S.Session, s0, Tb.Table.get(S.Session, k, rows), b))) == True{} : Bool}, +ih: {Us.covers(rows, rest) == True{} : Bool}) -> {Us.covers(rows, Tb.Table.keep(S.Session, k, s, rest, Bool.not(U32.is_eq(k, key)))) == True{} : Bool}:
  match b:
    case True{}:
      +e : {U32.is_eq(k, key) == True{} : Bool} = Equal.trans(Bool, U32.is_eq(k, key), U32.is_eq(key, k), True{}, P.U32.sym(k, key), eb)
      (%Equal.sym(Bool, U32.is_eq(k, key), True{}, e) : {Us.covers(rows, Tb.Table.keep(S.Session, k, s, rest, Bool.not(_))) == True{} : Bool}; ih)
    case False{}:
      +e : {U32.is_eq(k, key) == False{} : Bool} = Equal.trans(Bool, U32.is_eq(k, key), U32.is_eq(key, k), False{}, P.U32.sym(k, key), eb)
      (%Equal.sym(Bool, U32.is_eq(k, key), False{}, e) : {Us.covers(rows, Tb.Table.keep(S.Session, k, s, rest, Bool.not(_))) == True{} : Bool}; P.Bool.and_intro(Bool.or(Bool.not(S.SPhase.live(S.Session.phase(s))), Tb.Table.has(S.Session, k, rows)), Us.covers(rows, rest), h, ih))

def Us.covers_del(+key: U32, +s0: S.Session, +rows: Tb.Table(S.Session), t: Tb.Table(S.Session), +h: {Us.covers((key, s0) <> rows, t) == True{} : Bool}) -> {Us.covers(rows, S.Sessions.del(key, t)) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +a = Bool.or(Bool.not(S.SPhase.live(S.Session.phase(s))), Tb.Table.has(S.Session, k, (key, s0) <> rows))
      +rest = Us.covers((key, s0) <> rows, more)
      Us.covers_del_row(key, s0, rows, k, s, S.Sessions.del(key, more), U32.is_eq(key, k), {==}, P.Bool.and_true_l(a, rest, h), Us.covers_del(key, s0, rows, more, P.Bool.and_true_r(a, rest, h)))

def Us.del_sessions(+x: S.State, +key: U32) -> {S.State.sessions(S.Tx.apply(S.Aside{S.DelSession{key}}, x)) == S.Sessions.del(key, S.State.sessions(x)) : Tb.Table(S.Session)}:
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}

def Us.forgotten(rows: Tb.Table(S.Session), +x: S.State, +h: {Us.covers(rows, S.State.sessions(x)) == True{} : Bool}) -> {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.forgotten(rows)), x))) == True{} : Bool}:
  match rows:
    case Nil{}:
      Us.covers_none(S.State.sessions(x), h)
    case (+key, +s) <> +more:
      +o = Gsm.Gsm.forgotten(more)
      +a : N.GOut() = (S.Aside{S.DelSession{key}}, [])
      +y = S.Tx.apply(S.Aside{S.DelSession{key}}, x)
      (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, o)), S.Both{S.Aside{S.DelSession{key}}, N.Out.tx(o)}, PW.Out.tx_join(a, o)) : {S.Sessions.dying(S.State.sessions(S.Tx.apply(_, x))) == True{} : Bool}; Us.forgotten(more, y, (%Equal.sym(Tb.Table(S.Session), S.State.sessions(y), S.Sessions.del(key, S.State.sessions(x)), Us.del_sessions(x, key)) : {Us.covers(more, _) == True{} : Bool}; Us.covers_del(key, s, more, S.State.sessions(x), h))))

# A row whose session is now being deleted belongs to no UE.
def Us.var_dead(+s: S.Session, +v: S.SVar, +hv: {S.SPhase.live(S.SVar.phase(v)) == False{} : Bool}) -> {Bool.not(S.SPhase.live(S.Session.phase(S.Session.with_var(s, v)))) == True{} : Bool}:
  match s:
    case S.Session{id, var}:
      P.Bool.not_false(S.SPhase.live(S.SVar.phase(v)), hv)

def Us.revar_row(+key: U32, +s0: S.Session, +rows: Tb.Table(S.Session), +v: S.SVar, +k: U32, +s: S.Session, +b: Bool, +eb: {U32.is_eq(key, k) == b : Bool}, +hv: {S.SPhase.live(S.SVar.phase(v)) == False{} : Bool}, +h: {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(s))), Tb.Table.present(S.Session, Tb.Table.hit(S.Session, s0, Tb.Table.get(S.Session, k, rows), b))) == True{} : Bool}) -> {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(S.Session.revar_if(s, v, Bool.and(U32.is_eq(k, key), S.SVar.follows(v, s)))))), Tb.Table.has(S.Session, k, rows)) == True{} : Bool}:
  match b:
    case True{}:
      +e : {U32.is_eq(k, key) == True{} : Bool} = Equal.trans(Bool, U32.is_eq(k, key), U32.is_eq(key, k), True{}, P.U32.sym(k, key), eb)
      %Equal.sym(Bool, U32.is_eq(k, key), True{}, e) : {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(S.Session.revar_if(s, v, Bool.and(_, S.SVar.follows(v, s)))))), Tb.Table.has(S.Session, k, rows)) == True{} : Bool}
      %Equal.sym(Bool, S.SPhase.live(S.SVar.phase(v)), False{}, hv) : {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(S.Session.revar_if(s, v, Bool.or(Bool.not(_), S.SPhase.live(S.Session.phase(s))))))), Tb.Table.has(S.Session, k, rows)) == True{} : Bool}
      P.Bool.or_l(Bool.not(S.SPhase.live(S.Session.phase(S.Session.with_var(s, v)))), Tb.Table.has(S.Session, k, rows), Us.var_dead(s, v, hv))
    case False{}:
      +e : {U32.is_eq(k, key) == False{} : Bool} = Equal.trans(Bool, U32.is_eq(k, key), U32.is_eq(key, k), False{}, P.U32.sym(k, key), eb)
      (%Equal.sym(Bool, U32.is_eq(k, key), False{}, e) : {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(S.Session.revar_if(s, v, Bool.and(_, S.SVar.follows(v, s)))))), Tb.Table.has(S.Session, k, rows)) == True{} : Bool}; h)

def Us.covers_revar(+key: U32, +s0: S.Session, +rows: Tb.Table(S.Session), +v: S.SVar, t: Tb.Table(S.Session), +hv: {S.SPhase.live(S.SVar.phase(v)) == False{} : Bool}, +h: {Us.covers((key, s0) <> rows, t) == True{} : Bool}) -> {Us.covers(rows, S.Sessions.revar(key, v, t)) == True{} : Bool}:
  match t:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +a = Bool.or(Bool.not(S.SPhase.live(S.Session.phase(s))), Tb.Table.has(S.Session, k, (key, s0) <> rows))
      +rest = Us.covers((key, s0) <> rows, more)
      P.Bool.and_intro(Bool.or(Bool.not(S.SPhase.live(S.Session.phase(S.Session.revar_if(s, v, Bool.and(U32.is_eq(k, key), S.SVar.follows(v, s)))))), Tb.Table.has(S.Session, k, rows)), Us.covers(rows, S.Sessions.revar(key, v, more)), Us.revar_row(key, s0, rows, v, k, s, U32.is_eq(key, k), {==}, hv, P.Bool.and_true_l(a, rest, h)), Us.covers_revar(key, s0, rows, v, more, hv, P.Bool.and_true_r(a, rest, h)))

def Us.revar_sessions(+x: S.State, +key: U32, +v: S.SVar) -> {S.State.sessions(S.Tx.apply(S.Both{S.Aside{S.Revar{key, v}}, S.Aside{S.BumpSeq{1}}}, x)) == S.Sessions.revar(key, v, S.State.sessions(x)) : Tb.Table(S.Session)}:
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}

def Us.dying_join(+x: S.State, +a: N.GOut(), +b: N.GOut(), +h: {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(b), S.Tx.apply(N.Out.tx(a), x)))) == True{} : Bool}) -> {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(N.Out.join(a, b)), x))) == True{} : Bool}:
  (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : {S.Sessions.dying(S.State.sessions(S.Tx.apply(_, x))) == True{} : Bool}; h)

def Us.delete_if(+x: S.State, +key: U32, +s: S.Session, +seq: U32, +more: Tb.Table(S.Session), +known: Bool, +h: {Us.covers((key, s) <> more, S.State.sessions(x)) == True{} : Bool}, ih: @q:U32 -> @y:S.State -> {Us.covers(more, S.State.sessions(y)) == True{} : Bool} -> {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.deletions(more, q)), y))) == True{} : Bool}) -> {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.delete_if(key, s, seq, q => Up.N4.deletions(more, q), known)), x))) == True{} : Bool}:
  match known:
    case True{}:
      +request = Up.N4.delete(S.Session.up_seid(s), seq)
      +v : S.SVar = S.SVar{S.Session.up_seid(s), seq, S.Deleting{S.Guard{0}, request}}
      +a : N.GOut() = (S.Both{S.Aside{S.Revar{key, v}}, S.Aside{S.BumpSeq{1}}}, [N.Pfcp{S.Session.tag(s), request}, N.TimerStart{None{}, key, Up.N4.t1_ms()}])
      +y = S.Tx.apply(S.Both{S.Aside{S.Revar{key, v}}, S.Aside{S.BumpSeq{1}}}, x)
      Us.dying_join(x, a, Up.N4.deletions(more, U32.add(seq, 1)), ih(U32.add(seq, 1), y, (%Equal.sym(Tb.Table(S.Session), S.State.sessions(y), S.Sessions.revar(key, v, S.State.sessions(x)), Us.revar_sessions(x, key, v)) : {Us.covers(more, _) == True{} : Bool}; Us.covers_revar(key, s, more, v, S.State.sessions(x), {==}, h))))
    case False{}:
      +a : N.GOut() = (S.Aside{S.DelSession{key}}, [])
      +y = S.Tx.apply(S.Aside{S.DelSession{key}}, x)
      Us.dying_join(x, a, Up.N4.deletions(more, seq), ih(seq, y, (%Equal.sym(Tb.Table(S.Session), S.State.sessions(y), S.Sessions.del(key, S.State.sessions(x)), Us.del_sessions(x, key)) : {Us.covers(more, _) == True{} : Bool}; Us.covers_del(key, s, more, S.State.sessions(x), h))))

def Us.deletions(rows: Tb.Table(S.Session), +seq: U32, +x: S.State, +h: {Us.covers(rows, S.State.sessions(x)) == True{} : Bool}) -> {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.deletions(rows, seq)), x))) == True{} : Bool}:
  match rows:
    case Nil{}:
      Us.covers_none(S.State.sessions(x), h)
    case (+key, +s) <> +more:
      Us.delete_if(x, key, s, seq, more, S.Session.known(s), h, +q => +y => +hy => Us.deletions(more, q, y, hy))

# The UPF is asked to delete each session it knows among the rows.
def Us.sent_head(+key: U32, +s: S.Session, +seq: U32, +more: Tb.Table(S.Session), +kn: {S.Session.known(s) == True{} : Bool}, +lv: {S.SPhase.live(S.Session.phase(s)) == True{} : Bool}) -> Up.N4.deleted(key, s, N.Out.acts(Up.N4.deletions((key, s) <> more, seq))):
  +request = Up.N4.delete(S.Session.up_seid(s), seq)
  +xs : List<&2, N.Act> = [N.Pfcp{S.Session.tag(s), request}, N.TimerStart{None{}, key, Up.N4.t1_ms()}]
  +a : N.GOut() = (S.Both{S.Aside{S.Revar{key, S.SVar{S.Session.up_seid(s), seq, S.Deleting{S.Guard{0}, request}}}}, S.Aside{S.BumpSeq{1}}}, xs)
  +b = Up.N4.deletions(more, U32.add(seq, 1))
  %Equal.sym(Bool, S.Session.known(s), True{}, kn) : Up.N4.deleted(key, s, N.Out.acts(Up.N4.delete_if(key, s, seq, q => Up.N4.deletions(more, q), _)))
  %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, xs, N.Out.acts(b)), PF.Fs.acts_join(a, b)) : Up.N4.deleted(key, s, _)
  PSm.Del.app_l(key, s, xs, N.Out.acts(b), (%kn : Up.N4.deleted(key, s, N.Out.acts(Up.N4.delete_if(key, s, seq, q => Up.N4.deletions([], q), _))); PSm.Del.one(key, s, seq, kn, lv)))

def Us.sent_join(+key: U32, +s: S.Session, +a: N.GOut(), +b: N.GOut(), h: Up.N4.deleted(key, s, N.Out.acts(b))) -> Up.N4.deleted(key, s, N.Out.acts(N.Out.join(a, b))):
  (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)), PF.Fs.acts_join(a, b)) : Up.N4.deleted(key, s, _); PSm.Del.app_r(key, s, N.Out.acts(a), N.Out.acts(b), h))

def Us.sent_rest(+k1: U32, +s1: S.Session, +seq: U32, +more: Tb.Table(S.Session), +skey: U32, +s: S.Session, +known: Bool, ih: @q:U32 -> Up.N4.deleted(skey, s, N.Out.acts(Up.N4.deletions(more, q)))) -> Up.N4.deleted(skey, s, N.Out.acts(Up.N4.delete_if(k1, s1, seq, q => Up.N4.deletions(more, q), known))):
  match known:
    case True{}:
      +request = Up.N4.delete(S.Session.up_seid(s1), seq)
      Us.sent_join(skey, s, (S.Both{S.Aside{S.Revar{k1, S.SVar{S.Session.up_seid(s1), seq, S.Deleting{S.Guard{0}, request}}}}, S.Aside{S.BumpSeq{1}}}, [N.Pfcp{S.Session.tag(s1), request}, N.TimerStart{None{}, k1, Up.N4.t1_ms()}]), Up.N4.deletions(more, U32.add(seq, 1)), ih(U32.add(seq, 1)))
    case False{}:
      Us.sent_join(skey, s, (S.Aside{S.DelSession{k1}}, []), Up.N4.deletions(more, seq), ih(seq))

def Us.sent_if(+k1: U32, +s1: S.Session, +seq: U32, +more: Tb.Table(S.Session), +skey: U32, +s: S.Session, +b: Bool, +eb: {U32.is_eq(k1, skey) == b : Bool}, +kn: {S.Session.known(s) == True{} : Bool}, +lv: {S.SPhase.live(S.Session.phase(s)) == True{} : Bool}, +er: {Tb.Table.hit(S.Session, s1, Tb.Table.get(S.Session, skey, more), b) == Some{s} : Maybe<&2, S.Session>}, ih: @q:U32 -> {Tb.Table.get(S.Session, skey, more) == Some{s} : Maybe<&2, S.Session>} -> Up.N4.deleted(skey, s, N.Out.acts(Up.N4.deletions(more, q)))) -> Up.N4.deleted(skey, s, N.Out.acts(Up.N4.deletions((k1, s1) <> more, seq))):
  match b:
    case True{}:
      %Equal.sym(S.Session, s1, s, P.Some.inj(S.Session, s1, s, er)) : Up.N4.deleted(skey, s, N.Out.acts(Up.N4.deletions((k1, _) <> more, seq)))
      %Equal.sym(U32, k1, skey, P.U32.eq_of_is_eq(k1, skey, eb)) : Up.N4.deleted(skey, s, N.Out.acts(Up.N4.deletions((_, s) <> more, seq)))
      Us.sent_head(skey, s, seq, more, kn, lv)
    case False{}:
      Us.sent_rest(k1, s1, seq, more, skey, s, S.Session.known(s1), +q => ih(q, er))

def Us.sent(rows: Tb.Table(S.Session), +seq: U32, +skey: U32, +s: S.Session, +kn: {S.Session.known(s) == True{} : Bool}, +lv: {S.SPhase.live(S.Session.phase(s)) == True{} : Bool}, +er: {Tb.Table.get(S.Session, skey, rows) == Some{s} : Maybe<&2, S.Session>}) -> Up.N4.deleted(skey, s, N.Out.acts(Up.N4.deletions(rows, seq))):
  match rows:
    case Nil{}:
      Empty.absurd(Up.N4.deleted(skey, s, N.Out.acts(Up.N4.deletions([], seq))), P.Refute.none_some(S.Session, s, er))
    case (+k1, +s1) <> +more:
      Us.sent_if(k1, s1, seq, more, skey, s, U32.is_eq(k1, skey), {==}, kn, lv, er, +q => +e => Us.sent(more, q, skey, s, kn, lv, e))

# What is done beside the contexts and sessions
# ---------------------------------------------
def Us.idle(tx: S.Tx) -> Bool:
  match tx:
    case S.Keep{}:
      True{}
    case S.Aside{S.SetLink{link}}:
      True{}
    case S.Aside{S.BumpSeq{n}}:
      True{}
    case S.Both{a, b}:
      Bool.and(Us.idle(a), Us.idle(b))
    case _:
      False{}

def Us.idle_sessions(+tx: S.Tx, +x: S.State, +h: {Us.idle(tx) == True{} : Bool}) -> {S.State.sessions(S.Tx.apply(tx, x)) == S.State.sessions(x) : Tb.Table(S.Session)}:
  match tx:
    case S.Keep{}:
      {==}
    case S.Aside{S.SetLink{link}}:
      match x:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          {==}
    case S.Aside{S.BumpSeq{n}}:
      match x:
        case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          {==}
    case S.Both{+a, +b}:
      Equal.trans(Tb.Table(S.Session), S.State.sessions(S.Tx.apply(b, S.Tx.apply(a, x))), S.State.sessions(S.Tx.apply(a, x)), S.State.sessions(x), Us.idle_sessions(b, S.Tx.apply(a, x), P.Bool.and_true_r(Us.idle(a), Us.idle(b), h)), Us.idle_sessions(a, x, P.Bool.and_true_l(Us.idle(a), Us.idle(b), h)))
    case S.Put{key, ue}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Put{key, ue}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Rephase{key, phase, +sent}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Rephase{key, phase, sent}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Owe{key, psi}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Owe{key, psi}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Del{key}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Del{key}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Aside{S.PutSession{key, s}}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Aside{S.PutSession{key, s}}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Aside{S.Revar{key, v}}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Aside{S.Revar{key, v}}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Aside{S.DelSession{key}}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Aside{S.DelSession{key}}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Aside{S.Subs{subs}}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Aside{S.Subs{subs}}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))
    case S.Aside{S.BumpUe{key}}:
      Empty.absurd({S.State.sessions(S.Tx.apply(S.Aside{S.BumpUe{key}}, x)) == S.State.sessions(x) : Tb.Table(S.Session)}, P.Refute.bool(h))

def Us.idle_ues(tx: S.Tx, +ues: Tb.Table(S.Ue), +h: {Us.idle(tx) == True{} : Bool}) -> {PT.Tk.ues(tx, ues) == ues : Tb.Table(S.Ue)}:
  match tx:
    case S.Keep{}:
      {==}
    case S.Both{+a, +b}:
      Equal.trans(Tb.Table(S.Ue), PT.Tk.ues(b, PT.Tk.ues(a, ues)), PT.Tk.ues(a, ues), ues, Us.idle_ues(b, PT.Tk.ues(a, ues), P.Bool.and_true_r(Us.idle(a), Us.idle(b), h)), Us.idle_ues(a, ues, P.Bool.and_true_l(Us.idle(a), Us.idle(b), h)))
    case S.Aside{x}:
      {==}
    case S.Put{key, ue}:
      Empty.absurd({PT.Tk.ues(S.Put{key, ue}, ues) == ues : Tb.Table(S.Ue)}, P.Refute.bool(h))
    case S.Rephase{key, phase, +sent}:
      Empty.absurd({PT.Tk.ues(S.Rephase{key, phase, sent}, ues) == ues : Tb.Table(S.Ue)}, P.Refute.bool(h))
    case S.Owe{key, psi}:
      Empty.absurd({PT.Tk.ues(S.Owe{key, psi}, ues) == ues : Tb.Table(S.Ue)}, P.Refute.bool(h))
    case S.Del{key}:
      Empty.absurd({PT.Tk.ues(S.Del{key}, ues) == ues : Tb.Table(S.Ue)}, P.Refute.bool(h))

def Us.forgotten_ues(rows: Tb.Table(S.Session), +ues: Tb.Table(S.Ue)) -> {PT.Tk.ues(N.Out.tx(Gsm.Gsm.forgotten(rows)), ues) == ues : Tb.Table(S.Ue)}:
  match rows:
    case Nil{}:
      {==}
    case (+key, +s) <> +more:
      +o = Gsm.Gsm.forgotten(more)
      +a : N.GOut() = (S.Aside{S.DelSession{key}}, [])
      (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, o)), S.Both{S.Aside{S.DelSession{key}}, N.Out.tx(o)}, PW.Out.tx_join(a, o)) : {PT.Tk.ues(_, ues) == ues : Tb.Table(S.Ue)}; Us.forgotten_ues(more, ues))

# The outcome that gives the sessions up, with nothing else done to a context
# or a session and no NAS message around it.
def Us.Whole(+st: S.State, +o: N.GOut()) -> Data:
  Sigma<&2, &2, {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(o), st))) == True{} : Bool}, _ => Sigma<&2, &2, {PT.Tk.ues(N.Out.tx(o), S.State.ues(st)) == PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, S.State.ues(st))), S.State.ues(st)) : Tb.Table(S.Ue)}, _ => Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => Sigma<&2, &2, {N.Out.acts(o) == List.append(&2, N.Act, pre, List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost_ues(st, S.State.ues(st))), post)) : List<&2, N.Act>}, _ => Sigma<&2, &2, {PF.Fs.amute(pre) == True{} : Bool}, _ => {PF.Fs.amute(post) == True{} : Bool}>>>>>>

# What ends the sessions, then the UEs told.
def Us.gone(+st: S.State, +f: N.GOut(), +hd: {S.Sessions.dying(S.State.sessions(S.Tx.apply(N.Out.tx(f), st))) == True{} : Bool}, +hu: {PT.Tk.ues(N.Out.tx(f), S.State.ues(st)) == S.State.ues(st) : Tb.Table(S.Ue)}, +hm: {PF.Fs.amute(N.Out.acts(f)) == True{} : Bool}) -> Us.Whole(st, N.Out.join(f, Gsm.Gsm.lost_ues(st, S.State.ues(st)))):
  +l = Gsm.Gsm.lost_ues(st, S.State.ues(st))
  +y = S.Tx.apply(N.Out.tx(f), st)
  +et = Equal.sym(S.Tx, N.Out.tx(N.Out.join(f, l)), S.Both{N.Out.tx(f), N.Out.tx(l)}, PW.Out.tx_join(f, l))
  +hq = P.Bool.and_true_r(PL.Lv.okf(st, l), PL.Lv.quiet(N.Out.tx(l)), PL.Lw.lost_ues(st, S.State.ues(st), P.Bool.excluded(S.Ues.unique(S.State.ues(st)))))
  +xs = N.Out.acts(l)
  ((%et : {S.Sessions.dying(S.State.sessions(S.Tx.apply(_, st))) == True{} : Bool}; (%Equal.sym(Tb.Table(S.Session), S.State.sessions(S.Tx.apply(N.Out.tx(l), y)), S.State.sessions(y), PL.Lv.quiet_sessions(N.Out.tx(l), y, hq)) : {S.Sessions.dying(_) == True{} : Bool}; hd)), ((%et : {PT.Tk.ues(_, S.State.ues(st)) == PT.Tk.ues(N.Out.tx(l), S.State.ues(st)) : Tb.Table(S.Ue)}; (%Equal.sym(Tb.Table(S.Ue), PT.Tk.ues(N.Out.tx(f), S.State.ues(st)), S.State.ues(st), hu) : {PT.Tk.ues(N.Out.tx(l), _) == PT.Tk.ues(N.Out.tx(l), S.State.ues(st)) : Tb.Table(S.Ue)}; {==})), (N.Out.acts(f), ([], ((%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(f, l)), List.append(&2, N.Act, N.Out.acts(f), xs), PF.Fs.acts_join(f, l)) : {_ == List.append(&2, N.Act, N.Out.acts(f), List.append(&2, N.Act, xs, [])) : List<&2, N.Act>}; (%Equal.sym(List<&2, N.Act>, List.append(&2, N.Act, xs, []), xs, PL.Lv.app_nil(xs)) : {List.append(&2, N.Act, N.Out.acts(f), xs) == List.append(&2, N.Act, N.Out.acts(f), _) : List<&2, N.Act>}; {==})), (hm, {==}))))))

def Us.lost(+st: S.State) -> Us.Whole(st, Gsm.Gsm.lost(st)):
  +rows = Gsm.Gsm.living(st)
  +f = Gsm.Gsm.forgotten(rows)
  Us.gone(st, f, Us.forgotten(rows, st, Us.covers_living(S.State.sessions(st))), Us.forgotten_ues(rows, S.State.ues(st)), P.Bool.and_true_r(PF.Fs.tmute(N.Out.tx(f)), PF.Fs.amute(N.Out.acts(f)), PL.Lu.forgotten_mute(rows)))

def Us.outlived(+st: S.State) -> Us.Whole(st, Gsm.Gsm.outlived(st)):
  +rows = Gsm.Gsm.living(st)
  +seq = U32.add(S.State.pfcp_seq(st), 1)
  +f = Up.N4.deletions(rows, seq)
  Us.gone(st, f, Us.deletions(rows, seq, st, Us.covers_living(S.State.sessions(st))), PT.Tk.ues_sx(N.Out.tx(f), S.State.ues(st), PW.Sx.deletions(rows, seq)), P.Bool.and_true_r(PF.Fs.tmute(N.Out.tx(f)), PF.Fs.amute(N.Out.acts(f)), PF.Fs.deletions_mute(rows, seq)))

def Us.after(+st: S.State, +a: N.GOut(), +b: N.GOut(), w: Us.Whole(st, a), +hi: {Us.idle(N.Out.tx(b)) == True{} : Bool}, +hm: {PF.Fs.amute(N.Out.acts(b)) == True{} : Bool}) -> Us.Whole(st, N.Out.join(a, b)):
  match a:
    case (+ta, +aa):
      match b:
        case (+tb, +ab):
          match w:
            case (+hd, (+hu, (+pre, (+post, (+ea, (+hp, +hq)))))):
              +xs = N.Out.acts(Gsm.Gsm.lost_ues(st, S.State.ues(st)))
              +y = S.Tx.apply(ta, st)
              +m = List.append(&2, N.Act, xs, post)
              +z = List.append(&2, N.Act, xs, List.append(&2, N.Act, post, ab))
              +ez = Equal.trans(List<&2, N.Act>, List.append(&2, N.Act, List.append(&2, N.Act, pre, m), ab), List.append(&2, N.Act, pre, List.append(&2, N.Act, m, ab)), List.append(&2, N.Act, pre, z), Equal.sym(List<&2, N.Act>, List.append(&2, N.Act, pre, List.append(&2, N.Act, m, ab)), List.append(&2, N.Act, List.append(&2, N.Act, pre, m), ab), PL.Lv.app_assoc(pre, m, ab)), (%PL.Lv.app_assoc(xs, post, ab) : {List.append(&2, N.Act, pre, _) == List.append(&2, N.Act, pre, z) : List<&2, N.Act>}; {==}))
              ((%Equal.sym(Tb.Table(S.Session), S.State.sessions(S.Tx.apply(tb, y)), S.State.sessions(y), Us.idle_sessions(tb, y, hi)) : {S.Sessions.dying(_) == True{} : Bool}; hd), (Equal.trans(Tb.Table(S.Ue), PT.Tk.ues(tb, PT.Tk.ues(ta, S.State.ues(st))), PT.Tk.ues(ta, S.State.ues(st)), PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, S.State.ues(st))), S.State.ues(st)), Us.idle_ues(tb, PT.Tk.ues(ta, S.State.ues(st)), hi), hu), (pre, (List.append(&2, N.Act, post, ab), ((%Equal.sym(List<&2, N.Act>, aa, List.append(&2, N.Act, pre, m), ea) : {List.append(&2, N.Act, _, ab) == List.append(&2, N.Act, pre, z) : List<&2, N.Act>}; ez), (hp, PF.Fs.amute_app(post, ab, hq, hm)))))))

def Us.unkept(+st: S.State, +tx: S.Tx, +xs: List<&2, N.Act>, w: Us.Whole(st, (S.Both{tx, S.Keep{}}, xs))) -> Us.Whole(st, (tx, xs)):
  match w:
    case (hd, (hu, r)):
      (hd, (hu, r))

def Us.also(+st: S.State, +a: N.GOut(), +more: List<&2, N.Act>, w: Us.Whole(st, a), +hm: {PF.Fs.amute(more) == True{} : Bool}) -> Us.Whole(st, N.Out.also(a, more)):
  match a:
    case (+ta, +aa):
      Us.unkept(st, ta, List.append(&2, N.Act, aa, more), Us.after(st, (ta, aa), (S.Keep{}, more), w, {==}, hm))

# An answer sent first.
def Us.before(+st: S.State, +x: N.Act, +a: N.GOut(), w: Us.Whole(st, a), +hm: {PF.Fs.amute([x]) == True{} : Bool}) -> Us.Whole(st, N.Out.join((S.Keep{}, [x]), a)):
  match a:
    case (+ta, +aa):
      match w:
        case (hd, (hu, (+pre, (+post, (+ea, (+hp, hq)))))):
          +m = List.append(&2, N.Act, pre, List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost_ues(st, S.State.ues(st))), post))
          (hd, (hu, (x <> pre, (post, ((%Equal.sym(List<&2, N.Act>, aa, m, ea) : {x <> _ == x <> m : List<&2, N.Act>}; {==}), (PF.Fs.amute_app([x], pre, hm, hp), hq))))))

def Us.asked(+st: S.State, +cfg: Maybe<&2, S.Cfg>) -> {Bool.and(Us.idle(N.Out.tx(Up.N4.asked(st, cfg))), PF.Fs.amute(N.Out.acts(Up.N4.asked(st, cfg)))) == True{} : Bool}:
  match cfg:
    case None{}:
      {==}
    case Some{c}:
      {==}

def Us.restarted(+st: S.State) -> Us.Whole(st, Up.N4.restarted(st, u => Gsm.Gsm.lost(st))):
  +s = Up.N4.start(st)
  +h = Us.asked(st, S.State.config(st))
  Us.also(st, N.Out.join(Gsm.Gsm.lost(st), s), [N.Note{F.Warn{}, "PFCP: the UPF restarted; its sessions are given up"}], Us.after(st, Gsm.Gsm.lost(st), s, Us.lost(st), P.Bool.and_true_l(Us.idle(N.Out.tx(s)), PF.Fs.amute(N.Out.acts(s)), h), P.Bool.and_true_r(Us.idle(N.Out.tx(s)), PF.Fs.amute(N.Out.acts(s)), h)), {==})

# What a UE is told
# -----------------
def Us.ne(+k1: U32, +k: U32, +key: U32, +h: {U32.is_eq(key, k1) == True{} : Bool}, +ne: {U32.is_eq(k1, k) == False{} : Bool}) -> {U32.is_eq(k, key) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(k, key), U32.is_eq(key, k), False{}, P.U32.sym(k, key), (%Equal.sym(U32, key, k1, P.U32.eq_of_is_eq(key, k1, h)) : {U32.is_eq(_, k) == False{} : Bool}; ne))

def Us.off(+k1: U32, +k: U32, tx: S.Tx, +u: S.Ue, +ues: Tb.Table(S.Ue), +h: {PL.Lu.mine(k1, tx) == True{} : Bool}, +ne: {U32.is_eq(k1, k) == False{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, ues) == Some{u} : Maybe<&2, S.Ue>}) -> {Tb.Table.get(S.Ue, k, PT.Tk.ues(tx, ues)) == Some{u} : Maybe<&2, S.Ue>}:
  match tx:
    case S.Keep{}:
      eg
    case S.Rephase{+key, +p, +sent}:
      PT.Rephase.get(key, p, sent, k, u, ues, eg, Us.ne(k1, k, key, h, ne))
    case S.Owe{+key, +psi}:
      PT.Owe.get(key, psi, k, u, ues, eg, Us.ne(k1, k, key, h, ne))
    case S.Both{+a, +b}:
      Us.off(k1, k, b, u, PT.Tk.ues(a, ues), P.Bool.and_true_r(PL.Lu.mine(k1, a), PL.Lu.mine(k1, b), h), ne, Us.off(k1, k, a, u, ues, P.Bool.and_true_l(PL.Lu.mine(k1, a), PL.Lu.mine(k1, b), h), ne, eg))
    case S.Put{key, ue}:
      Empty.absurd({Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Put{key, ue}, ues)) == Some{u} : Maybe<&2, S.Ue>}, P.Refute.bool(h))
    case S.Del{key}:
      Empty.absurd({Tb.Table.get(S.Ue, k, PT.Tk.ues(S.Del{key}, ues)) == Some{u} : Maybe<&2, S.Ue>}, P.Refute.bool(h))
    case S.Aside{x}:
      eg

# The outcome of one context of st.
def Us.one(+st: S.State, +k: U32) -> N.GOut():
  Gsm.Gsm.lost_ue(k, S.Sessions.of_ue(k, S.State.sessions(st)), Tb.Table.get(S.Ue, k, S.State.ues(st)))

def Us.one_own(+st: S.State, +k: U32) -> {PL.Lu.own(k, Us.one(st, k)) == True{} : Bool}:
  P.Bool.and_true_r(PL.Lv.okf(st, Us.one(st, k)), PL.Lu.own(k, Us.one(st, k)), PL.Lw.lost_ue(st, k, S.Sessions.of_ue(k, S.State.sessions(st)), Tb.Table.get(S.Ue, k, S.State.ues(st)), {==}))

def Us.clear_ne(+k: U32, +u: S.Ue, +k1: U32, +u1: S.Ue, +more: Tb.Table(S.Ue), +hc: {S.Ues.clear(k, u, (k1, u1) <> more) == True{} : Bool}) -> {U32.is_eq(k1, k) == False{} : Bool}:
  +c = S.Row.conflicts(k, u, k1, u1)
  P.Bool.or_false_l(U32.is_eq(k1, k), S.Ue.conflicts(u, u1), P.Bool.not_true(c, P.Bool.and_true_l(Bool.not(c), S.Ues.clear(k, u, more), hc)))

# Rows under other keys leave the row under k as it is.
def Us.rest(+st: S.State, rows: Tb.Table(S.Ue), +k: U32, +u: S.Ue, +w: S.Ue, +x: Tb.Table(S.Ue), +hc: {S.Ues.clear(k, u, rows) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, x) == Some{w} : Maybe<&2, S.Ue>}) -> {Tb.Table.get(S.Ue, k, PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, rows)), x)) == Some{w} : Maybe<&2, S.Ue>}:
  match rows:
    case Nil{}:
      eg
    case (+k1, +u1) <> +more:
      +a = Us.one(st, k1)
      +b = Gsm.Gsm.lost_ues(st, more)
      (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : {Tb.Table.get(S.Ue, k, PT.Tk.ues(_, x)) == Some{w} : Maybe<&2, S.Ue>}; Us.rest(st, more, k, u, w, PT.Tk.ues(N.Out.tx(a), x), P.Bool.and_true_r(Bool.not(S.Row.conflicts(k, u, k1, u1)), S.Ues.clear(k, u, more), hc), Us.off(k1, k, N.Out.tx(a), w, x, PL.Lu.own_mine(k1, a, Us.one_own(st, k1)), Us.clear_ne(k, u, k1, u1, more, hc), eg)))

# The row under k after the step, known from its own outcome: what holds of it
# (D) wherever k holds u holds after the whole.
def Us.Own(-D: S.Ue -> Data, +st: S.State, +k: U32, +u: S.Ue) -> Type:
  @y:Tb.Table(S.Ue) -> {Tb.Table.get(S.Ue, k, y) == Some{u} : Maybe<&2, S.Ue>} -> Sigma<&2, &2, S.Ue, w => Sigma<&2, &2, {Tb.Table.get(S.Ue, k, PT.Tk.ues(N.Out.tx(Us.one(st, k)), y)) == Some{w} : Maybe<&2, S.Ue>}, _ => D(w)>>

def Us.End(-D: S.Ue -> Data, +k: U32, +ues: Tb.Table(S.Ue)) -> Data:
  Sigma<&2, &2, S.Ue, w => Sigma<&2, &2, {Tb.Table.get(S.Ue, k, ues) == Some{w} : Maybe<&2, S.Ue>}, _ => D(w)>>

def Us.past(-D: S.Ue -> Data, +st: S.State, +more: Tb.Table(S.Ue), +k: U32, +u: S.Ue, +z: Tb.Table(S.Ue), +hc: {S.Ues.clear(k, u, more) == True{} : Bool}, e: Us.End(D, k, z)) -> Us.End(D, k, PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, more)), z)):
  match e:
    case (+w, (+eg, d)):
      (w, (Us.rest(st, more, k, u, w, z, hc, eg), d))

def Us.row_if(-D: S.Ue -> Data, +st: S.State, +k: U32, +u: S.Ue, +k1: U32, +u1: S.Ue, +more: Tb.Table(S.Ue), +x: Tb.Table(S.Ue), +b: Bool, +eb: {U32.is_eq(k1, k) == b : Bool}, +hc: {S.Ues.clear(k1, u1, more) == True{} : Bool}, +er: {Tb.Table.hit(S.Ue, u1, Tb.Table.get(S.Ue, k, more), b) == Some{u} : Maybe<&2, S.Ue>}, +eg: {Tb.Table.get(S.Ue, k, x) == Some{u} : Maybe<&2, S.Ue>}, own: Us.Own(D, st, k, u), ih: {Tb.Table.get(S.Ue, k, more) == Some{u} : Maybe<&2, S.Ue>} -> {Tb.Table.get(S.Ue, k, PT.Tk.ues(N.Out.tx(Us.one(st, k1)), x)) == Some{u} : Maybe<&2, S.Ue>} -> Us.Own(D, st, k, u) -> Us.End(D, k, PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, more)), PT.Tk.ues(N.Out.tx(Us.one(st, k1)), x)))) -> Us.End(D, k, PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, more)), PT.Tk.ues(N.Out.tx(Us.one(st, k1)), x))):
  match b:
    case True{}:
      +ek = Equal.sym(U32, k1, k, P.U32.eq_of_is_eq(k1, k, eb))
      %ek : Us.End(D, k, PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, more)), PT.Tk.ues(N.Out.tx(Us.one(st, _)), x)))
      Us.past(D, st, more, k, u1, PT.Tk.ues(N.Out.tx(Us.one(st, k)), x), (%P.U32.eq_of_is_eq(k1, k, eb) : {S.Ues.clear(_, u1, more) == True{} : Bool}; hc), own(x, eg))
    case False{}:
      ih(er, Us.off(k1, k, N.Out.tx(Us.one(st, k1)), u, x, PL.Lu.own_mine(k1, Us.one(st, k1), Us.one_own(st, k1)), eb, eg), own)

def Us.row(-D: S.Ue -> Data, +st: S.State, +rows: Tb.Table(S.Ue), +k: U32, +u: S.Ue, +x: Tb.Table(S.Ue), +un: {S.Ues.unique(rows) == True{} : Bool}, +er: {Tb.Table.get(S.Ue, k, rows) == Some{u} : Maybe<&2, S.Ue>}, +eg: {Tb.Table.get(S.Ue, k, x) == Some{u} : Maybe<&2, S.Ue>}, own: Us.Own(D, st, k, u)) -> Us.End(D, k, PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, rows)), x)):
  match rows:
    case Nil{}:
      Empty.absurd(Us.End(D, k, PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, [])), x)), P.Refute.none_some(S.Ue, u, er))
    case (+k1, +u1) <> +more:
      +a = Us.one(st, k1)
      +b = Gsm.Gsm.lost_ues(st, more)
      %Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : Us.End(D, k, PT.Tk.ues(_, x))
      Us.row_if(D, st, k, u, k1, u1, more, x, U32.is_eq(k1, k), {==}, P.Bool.and_true_l(S.Ues.clear(k1, u1, more), S.Ues.unique(more), un), er, eg, own, +e1 => +e2 => o => Us.row(D, st, more, k, u, PT.Tk.ues(N.Out.tx(a), x), P.Bool.and_true_r(S.Ues.clear(k1, u1, more), S.Ues.unique(more), un), e1, e2, o))

def Us.mute_one(+st: S.State, +k: U32, +k1: U32, +ne: {U32.is_eq(k1, k) == False{} : Bool}) -> {N.Acts.nas(k, N.Out.acts(Us.one(st, k1))) == [] : List<&2, B.Bytes()>}:
  PF.Fs.nas_off(k1, k, N.Out.acts(Us.one(st, k1)), PL.Lu.own_to(k1, Us.one(st, k1), Us.one_own(st, k1)), Equal.trans(Bool, U32.is_eq(k, k1), U32.is_eq(k1, k), False{}, P.U32.sym(k, k1), ne))

# The actions of the row under k stand whole among the actions, with no NAS
# message to k around them.
def Us.silent(+st: S.State, rows: Tb.Table(S.Ue), +k: U32, +u: S.Ue, +hc: {S.Ues.clear(k, u, rows) == True{} : Bool}) -> {N.Acts.nas(k, N.Out.acts(Gsm.Gsm.lost_ues(st, rows))) == [] : List<&2, B.Bytes()>}:
  match rows:
    case Nil{}:
      {==}
    case (+k1, +u1) <> +more:
      +a = Us.one(st, k1)
      +b = Gsm.Gsm.lost_ues(st, more)
      (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)), PF.Fs.acts_join(a, b)) : {N.Acts.nas(k, _) == [] : List<&2, B.Bytes()>}; PRb.Rb.nas_nil(k, N.Out.acts(a), N.Out.acts(b), Us.mute_one(st, k, k1, Us.clear_ne(k, u, k1, u1, more, hc)), Us.silent(st, more, k, u, P.Bool.and_true_r(Bool.not(S.Row.conflicts(k, u, k1, u1)), S.Ues.clear(k, u, more), hc))))

def Us.block_if(+st: S.State, +k: U32, +u: S.Ue, +k1: U32, +u1: S.Ue, +more: Tb.Table(S.Ue), +b: Bool, +eb: {U32.is_eq(k1, k) == b : Bool}, +hc: {S.Ues.clear(k1, u1, more) == True{} : Bool}, +er: {Tb.Table.hit(S.Ue, u1, Tb.Table.get(S.Ue, k, more), b) == Some{u} : Maybe<&2, S.Ue>}, ih: {Tb.Table.get(S.Ue, k, more) == Some{u} : Maybe<&2, S.Ue>} -> PRb.Rb.Block(k, N.Out.acts(Gsm.Gsm.lost_ues(st, more)), N.Out.acts(Us.one(st, k)))) -> PRb.Rb.Block(k, List.append(&2, N.Act, N.Out.acts(Us.one(st, k1)), N.Out.acts(Gsm.Gsm.lost_ues(st, more))), N.Out.acts(Us.one(st, k))):
  match b:
    case True{}:
      +bs = N.Out.acts(Gsm.Gsm.lost_ues(st, more))
      +ek = Equal.sym(U32, k1, k, P.U32.eq_of_is_eq(k1, k, eb))
      %ek : PRb.Rb.Block(k, List.append(&2, N.Act, N.Out.acts(Us.one(st, _)), bs), N.Out.acts(Us.one(st, k)))
      ([], (bs, ({==}, ({==}, Us.silent(st, more, k, u1, (%P.U32.eq_of_is_eq(k1, k, eb) : {S.Ues.clear(_, u1, more) == True{} : Bool}; hc))))))
    case False{}:
      PRb.Rb.block_l(k, N.Out.acts(Us.one(st, k1)), Us.mute_one(st, k, k1, eb), N.Out.acts(Gsm.Gsm.lost_ues(st, more)), N.Out.acts(Us.one(st, k)), ih(er))

def Us.block(+st: S.State, +rows: Tb.Table(S.Ue), +k: U32, +u: S.Ue, +un: {S.Ues.unique(rows) == True{} : Bool}, +er: {Tb.Table.get(S.Ue, k, rows) == Some{u} : Maybe<&2, S.Ue>}) -> PRb.Rb.Block(k, N.Out.acts(Gsm.Gsm.lost_ues(st, rows)), N.Out.acts(Us.one(st, k))):
  match rows:
    case Nil{}:
      Empty.absurd(PRb.Rb.Block(k, N.Out.acts(Gsm.Gsm.lost_ues(st, [])), N.Out.acts(Us.one(st, k))), P.Refute.none_some(S.Ue, u, er))
    case (+k1, +u1) <> +more:
      +a = Us.one(st, k1)
      +b = Gsm.Gsm.lost_ues(st, more)
      %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)), PF.Fs.acts_join(a, b)) : PRb.Rb.Block(k, _, N.Out.acts(Us.one(st, k)))
      Us.block_if(st, k, u, k1, u1, more, U32.is_eq(k1, k), {==}, P.Bool.and_true_l(S.Ues.clear(k1, u1, more), S.Ues.unique(more), un), er, e2 => Us.block(st, more, k, u, P.Bool.and_true_r(S.Ues.clear(k1, u1, more), S.Ues.unique(more), un), e2))

# The UE is told of a session among its rows, whatever the rows around it.
def Us.release(+psi: U32, +p: S.SPhase, +h: {S.SPhase.created(p) == True{} : Bool}) -> {Gsm.Gsm.lost_tell(psi, p) == Gsm.Release{} : Gsm.Tell}:
  match p:
    case S.Creating{guard, pti, accept, request}:
      Empty.absurd({Gsm.Gsm.lost_tell(psi, S.Creating{guard, pti, accept, request}) == Gsm.Release{} : Gsm.Tell}, P.Refute.bool(h))
    case S.Setting{guard, pti}:
      {==}
    case S.Modifying{guard, request}:
      {==}
    case S.Repointing{guard, request}:
      {==}
    case S.Deleting{guard, request}:
      {==}
    case S.Active{}:
      {==}

def Us.tells_if(+key: U32, +ue: S.Ue, +k1: U32, +s1: S.Session, +more: Tb.Table(S.Session), +c: Maybe<&2, Sec.Nas.Ctx>, +skey: U32, +s: S.Session, +ctx: Sec.Nas.Ctx, +b: Bool, kc: PSm.Dd.KeyIs(Sec.Nas.Ctx.keys(ctx), c), +er: {Tb.Table.hit(S.Session, s1, Tb.Table.get(S.Session, skey, more), b) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, ih: @c2:Maybe<&2, Sec.Nas.Ctx> -> PSm.Dd.KeyIs(Sec.Nas.Ctx.keys(ctx), c2) -> {Tb.Table.get(S.Session, skey, more) == Some{s} : Maybe<&2, S.Session>} -> PSm.Dd.ISpec(Gsm.Gsm.lost_tells(key, ue, more, c2), PSm.Released{ue, key, ctx, s})) -> PSm.Dd.ISpec(Gsm.Gsm.lost_tells(key, ue, (k1, s1) <> more, c), PSm.Released{ue, key, ctx, s}):
  match b:
    case True{}:
      +psi = S.Session.psi(s)
      +none : N.GOut() = (S.Keep{}, [])
      %Equal.sym(S.Session, s1, s, P.Some.inj(S.Session, s1, s, er)) : PSm.Dd.ISpec(Gsm.Gsm.lost_tells(key, ue, (k1, _) <> more, c), PSm.Released{ue, key, ctx, s})
      %Equal.sym(Gsm.Tell, Gsm.Gsm.lost_tell(psi, S.Session.phase(s)), Gsm.Release{}, Us.release(psi, S.Session.phase(s), ep)) : PSm.Dd.ISpec(Gsm.Gsm.then(Gsm.Gsm.tell(key, ue, psi, _, none, c), c2 => Gsm.Gsm.lost_tells(key, ue, more, c2)), PSm.Released{ue, key, ctx, s})
      PSm.Dd.then_l(key, Gsm.Gsm.tell(key, ue, psi, Gsm.Release{}, none, c), c2 => Gsm.Gsm.lost_tells(key, ue, more, c2), PSm.Released{ue, key, ctx, s}, PSm.Dd.told_rel(key, ue, s, none, c, ctx, kc), +c2 => PF.Fs.lost_ii(key, ue, more, c2))
    case False{}:
      +psi = S.Session.psi(s1)
      +t = Gsm.Gsm.lost_tell(psi, S.Session.phase(s1))
      +none : N.GOut() = (S.Keep{}, [])
      +r = Gsm.Gsm.tell(key, ue, psi, t, none, c)
      PSm.Dd.then_rk(PSm.Tell{ctx}, r, c2 => Gsm.Gsm.lost_tells(key, ue, more, c2), PSm.Released{ue, key, ctx, s}, PSm.Dd.keep_if(PSm.Tell{ctx}, key, c, r, kc, PF.Fs.tell_ii(key, ue, psi, t, none, c, {==})), +c2 => k2 => ih(c2, k2, er))

def Us.tells(+key: U32, +ue: S.Ue, rows: Tb.Table(S.Session), +c: Maybe<&2, Sec.Nas.Ctx>, +skey: U32, +s: S.Session, +ctx: Sec.Nas.Ctx, kc: PSm.Dd.KeyIs(Sec.Nas.Ctx.keys(ctx), c), +er: {Tb.Table.get(S.Session, skey, rows) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}) -> PSm.Dd.ISpec(Gsm.Gsm.lost_tells(key, ue, rows, c), PSm.Released{ue, key, ctx, s}):
  match rows:
    case Nil{}:
      Empty.absurd(PSm.Dd.ISpec(Gsm.Gsm.lost_tells(key, ue, [], c), PSm.Released{ue, key, ctx, s}), P.Refute.none_some(S.Session, s, er))
    case (+k1, +s1) <> +more:
      Us.tells_if(key, ue, k1, s1, more, c, skey, s, ctx, U32.is_eq(k1, skey), kc, er, ep, +c2 => k2 => +e2 => Us.tells(key, ue, more, c2, skey, s, ctx, k2, e2, ep))

def Us.told(+key: U32, +ue: S.Ue, +rows: Tb.Table(S.Session), +skey: U32, +s: S.Session, +ctx: Sec.Nas.Ctx, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}, +er: {Tb.Table.get(S.Session, skey, rows) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}) -> Gsm.Gsm.told_gnb(ue, key, ctx, s, N.Out.acts(Gsm.Gsm.under(key, ue, c => Gsm.Gsm.lost_tells(key, ue, rows, c)))):
  PSm.Dd.told(key, ue, s, ctx, c => Gsm.Gsm.lost_tells(key, ue, rows, c), S.Phase.ctx(S.Ue.phase(ue)), ec, +c => kc => Us.tells(key, ue, rows, c, skey, s, ctx, kc, er, ep), +c => PF.Fs.lost_ii(key, ue, rows, c))

# What the row's own actions tell, the step's do.
def Us.nas_block(+k: U32, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, +pre: List<&2, N.Act>, +post: List<&2, N.Act>, +e: {xs == List.append(&2, N.Act, pre, List.append(&2, N.Act, x, post)) : List<&2, N.Act>}, +hp: {N.Acts.nas(k, pre) == [] : List<&2, B.Bytes()>}, +hq: {N.Acts.nas(k, post) == [] : List<&2, B.Bytes()>}) -> {N.Acts.nas(k, xs) == N.Acts.nas(k, x) : List<&2, B.Bytes()>}:
  +m = List.append(&2, N.Act, x, post)
  +nx = N.Acts.nas(k, x)
  %Equal.sym(List<&2, N.Act>, xs, List.append(&2, N.Act, pre, m), e) : {N.Acts.nas(k, _) == nx : List<&2, B.Bytes()>}
  %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, List.append(&2, N.Act, pre, m)), List.append(&2, B.Bytes(), N.Acts.nas(k, pre), N.Acts.nas(k, m)), PF.Fs.nas_app(k, pre, m)) : {_ == nx : List<&2, B.Bytes()>}
  %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, pre), [], hp) : {List.append(&2, B.Bytes(), _, N.Acts.nas(k, m)) == nx : List<&2, B.Bytes()>}
  %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, m), List.append(&2, B.Bytes(), nx, N.Acts.nas(k, post)), PF.Fs.nas_app(k, x, post)) : {_ == nx : List<&2, B.Bytes()>}
  %Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, post), [], hq) : {List.append(&2, B.Bytes(), nx, _) == nx : List<&2, B.Bytes()>}
  PF.Fs.app_nil(nx)

def Us.block_sealed(+k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +s: S.Session, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, b: PRb.Rb.Block(k, xs, x), h: Gsm.Gsm.told_sealed(ue, k, Sec.Nas.Ctx.keys(ctx), s, x)) -> Gsm.Gsm.told_gnb(ue, k, ctx, s, xs):
  match b:
    case (+pre, (+post, (+e, (hp, hq)))):
      (%Equal.sym(List<&2, N.Act>, xs, List.append(&2, N.Act, pre, List.append(&2, N.Act, x, post)), e) : Gsm.Gsm.told_gnb(ue, k, ctx, s, _); Inl{PSm.Rt.app_r(ue, k, Sec.Nas.Ctx.keys(ctx), s, pre, List.append(&2, N.Act, x, post), PSm.Rt.app_l(ue, k, Sec.Nas.Ctx.keys(ctx), s, x, post, h))})

# An action among the row's is among the step's.
def Us.among(+a: N.Act, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, +p: List<&2, N.Act>, +q: List<&2, N.Act>, +e: {xs == List.append(&2, N.Act, p, List.append(&2, N.Act, x, q)) : List<&2, N.Act>}, +r: List<&2, N.Act>, +t: List<&2, N.Act>, +ex: {x == List.append(&2, N.Act, r, a <> t) : List<&2, N.Act>}) -> {xs == List.append(&2, N.Act, List.append(&2, N.Act, p, r), a <> List.append(&2, N.Act, t, q)) : List<&2, N.Act>}:
  +z : List<&2, N.Act> = a <> List.append(&2, N.Act, t, q)
  %Equal.sym(List<&2, N.Act>, xs, List.append(&2, N.Act, p, List.append(&2, N.Act, x, q)), e) : {_ == List.append(&2, N.Act, List.append(&2, N.Act, p, r), z) : List<&2, N.Act>}
  %Equal.sym(List<&2, N.Act>, x, List.append(&2, N.Act, r, a <> t), ex) : {List.append(&2, N.Act, p, List.append(&2, N.Act, _, q)) == List.append(&2, N.Act, List.append(&2, N.Act, p, r), z) : List<&2, N.Act>}
  %PL.Lv.app_assoc(r, a <> t, q) : {List.append(&2, N.Act, p, _) == List.append(&2, N.Act, List.append(&2, N.Act, p, r), z) : List<&2, N.Act>}
  PL.Lv.app_assoc(p, r, z)

def Us.block_out(+k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +s: S.Session, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, b: PRb.Rb.Block(k, xs, x), +c: Sec.Nas.Count, +er: {N.Fresh.run(N.Acts.nas(k, x), Sec.Nas.Ctx.keys(ctx), Sec.Nas.Ctx.dl(ctx)) == Some{c} : Maybe<&2, Sec.Nas.Count>}, +eo: {Sec.Nas.Count.room(c) == False{} : Bool}, +r: List<&2, N.Act>, +t: List<&2, N.Act>, +ex: {x == List.append(&2, N.Act, r, N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), k, S.Ue.ran_id(ue), N.Ngap.nas_cause(G.CauseNas.unspecified())} <> t) : List<&2, N.Act>}) -> Gsm.Gsm.told_gnb(ue, k, ctx, s, xs):
  match b:
    case (+pre, (+post, (+e, (+hp, +hq)))):
      +a : N.Act = N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), k, S.Ue.ran_id(ue), N.Ngap.nas_cause(G.CauseNas.unspecified())}
      Inr{((c, ((%Equal.sym(List<&2, B.Bytes()>, N.Acts.nas(k, xs), N.Acts.nas(k, x), Us.nas_block(k, xs, x, pre, post, e, hp, hq)) : {N.Fresh.run(_, Sec.Nas.Ctx.keys(ctx), Sec.Nas.Ctx.dl(ctx)) == Some{c} : Maybe<&2, Sec.Nas.Count>}; er), eo)), (List.append(&2, N.Act, pre, r), (List.append(&2, N.Act, t, post), Us.among(a, xs, x, pre, post, e, r, t, ex))))}

def Us.block_told(+k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +s: S.Session, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, b: PRb.Rb.Block(k, xs, x), h: Gsm.Gsm.told_gnb(ue, k, ctx, s, x)) -> Gsm.Gsm.told_gnb(ue, k, ctx, s, xs):
  match h:
    case Inl{a}:
      Us.block_sealed(k, ue, ctx, s, xs, x, b, a)
    case Inr{((+c, (+er, +eo)), (+r, (+t, +ex)))}:
      Us.block_out(k, ue, ctx, s, xs, x, b, c, er, eo, r, t, ex)

# With no NAS context in force, its release is owed.
def Us.owed_if(+key: U32, +ue: S.Ue, +k1: U32, +s1: S.Session, +more: Tb.Table(S.Session), +skey: U32, +s: S.Session, +b: Bool, +er: {Tb.Table.hit(S.Session, s1, Tb.Table.get(S.Session, skey, more), b) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, ih: {Tb.Table.get(S.Session, skey, more) == Some{s} : Maybe<&2, S.Session>} -> {PO.Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.lost_tells(key, ue, more, None{})))) == True{} : Bool}) -> {PO.Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.lost_tells(key, ue, (k1, s1) <> more, None{})))) == True{} : Bool}:
  match b:
    case True{}:
      +psi = S.Session.psi(s)
      +none : N.GOut() = (S.Keep{}, [])
      %Equal.sym(S.Session, s1, s, P.Some.inj(S.Session, s1, s, er)) : {PO.Ob.has(key, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.lost_tells(key, ue, (k1, _) <> more, None{})))) == True{} : Bool}
      %Equal.sym(Gsm.Tell, Gsm.Gsm.lost_tell(psi, S.Session.phase(s)), Gsm.Release{}, Us.release(psi, S.Session.phase(s), ep)) : {PO.Ob.has(key, psi, N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.then(Gsm.Gsm.tell(key, ue, psi, _, none, None{}), c2 => Gsm.Gsm.lost_tells(key, ue, more, c2))))) == True{} : Bool}
      PO.Oh.then_l(Gsm.Gsm.tell(key, ue, psi, Gsm.Release{}, none, None{}), c2 => Gsm.Gsm.lost_tells(key, ue, more, c2), key, psi, P.Bool.or_l(Bool.and(U32.is_eq(key, key), U32.is_eq(psi, psi)), False{}, P.Bool.and_intro(U32.is_eq(key, key), U32.is_eq(psi, psi), P.U32.is_eq_refl(key), P.U32.is_eq_refl(psi))))
    case False{}:
      +psi = S.Session.psi(s1)
      PO.Oh.then_none(Gsm.Gsm.tell(key, ue, psi, Gsm.Gsm.lost_tell(psi, S.Session.phase(s1)), (S.Keep{}, []), None{}), c2 => Gsm.Gsm.lost_tells(key, ue, more, c2), key, S.Session.psi(s), {==}, ih(er))

def Us.owed(+key: U32, +ue: S.Ue, rows: Tb.Table(S.Session), +skey: U32, +s: S.Session, +er: {Tb.Table.get(S.Session, skey, rows) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}) -> {PO.Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.lost_tells(key, ue, rows, None{})))) == True{} : Bool}:
  match rows:
    case Nil{}:
      Empty.absurd({PO.Ob.has(key, S.Session.psi(s), N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.lost_tells(key, ue, [], None{})))) == True{} : Bool}, P.Refute.none_some(S.Session, s, er))
    case (+k1, +s1) <> +more:
      Us.owed_if(key, ue, k1, s1, more, skey, s, U32.is_eq(k1, skey), er, ep, +e2 => Us.owed(key, ue, more, skey, s, e2, ep))

def Us.mono(+key: U32, +ue: S.Ue, rows: Tb.Table(S.Session), +c: Maybe<&2, Sec.Nas.Ctx>) -> {PO.Ob.mono(N.Out.tx(Gsm.Gsm.Item.out(Gsm.Gsm.lost_tells(key, ue, rows, c)))) == True{} : Bool}:
  match rows:
    case Nil{}:
      {==}
    case (+k1, +s1) <> +more:
      +psi = S.Session.psi(s1)
      +t = Gsm.Gsm.lost_tell(psi, S.Session.phase(s1))
      +none : N.GOut() = (S.Keep{}, [])
      PW.It.then(o => {PO.Ob.mono(N.Out.tx(o)) == True{} : Bool}, PO.Om.join(), Gsm.Gsm.tell(key, ue, psi, t, none, c), c2 => Gsm.Gsm.lost_tells(key, ue, more, c2), PW.It.tell(o => {PO.Ob.mono(N.Out.tx(o)) == True{} : Bool}, PO.Om.join(), key, ue, psi, t, none, c, x => {==}, PO.Om.owed(key, psi, t), {==}), +c2 => Us.mono(key, ue, more, c2))

def Us.held(+w: Maybe<&2, S.Ue>, +psi: U32, +h: {S.Ue.owes(w, psi) == True{} : Bool}) -> Sigma<&2, &2, S.Ue, v => Sigma<&2, &2, {w == Some{v} : Maybe<&2, S.Ue>}, _ => {S.Ue.owes(Some{v}, psi) == True{} : Bool}>>:
  match w:
    case None{}:
      Empty.absurd(Sigma<&2, &2, S.Ue, v => Sigma<&2, &2, {None{} == Some{v} : Maybe<&2, S.Ue>}, _ => {S.Ue.owes(Some{v}, psi) == True{} : Bool}>>, P.Refute.bool(h))
    case Some{+v}:
      (v, ({==}, h))

# The outcome of the context st has under k, which holds a session.
def Us.rows_if(+key: U32, +ue: S.Ue, +rows: Tb.Table(S.Session), +skey: U32, +s: S.Session, +er: {Tb.Table.get(S.Session, skey, rows) == Some{s} : Maybe<&2, S.Session>}) -> {Gsm.Gsm.lost_ue(key, rows, Some{ue}) == Gsm.Gsm.lost_phase(key, ue, rows, S.Ue.phase(ue)) : N.GOut()}:
  match rows:
    case Nil{}:
      Empty.absurd({Gsm.Gsm.lost_ue(key, [], Some{ue}) == Gsm.Gsm.lost_phase(key, ue, [], S.Ue.phase(ue)) : N.GOut()}, P.Refute.none_some(S.Session, s, er))
    case r <> more:
      {==}

def Us.one_is(+st: S.State, +k: U32, +ue: S.Ue, +skey: U32, +s: S.Session, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +er: {Tb.Table.get(S.Session, skey, S.Sessions.of_ue(k, S.State.sessions(st))) == Some{s} : Maybe<&2, S.Session>}) -> {Us.one(st, k) == Gsm.Gsm.lost_phase(k, ue, S.Sessions.of_ue(k, S.State.sessions(st)), S.Ue.phase(ue)) : N.GOut()}:
  +rows = S.Sessions.of_ue(k, S.State.sessions(st))
  %Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, S.State.ues(st)), Some{ue}, eg) : {Gsm.Gsm.lost_ue(k, rows, _) == Gsm.Gsm.lost_phase(k, ue, rows, S.Ue.phase(ue)) : N.GOut()}
  Us.rows_if(k, ue, rows, skey, s, er)

def Us.settles(+key: U32, +ue: S.Ue, +rows: Tb.Table(S.Session), +p: S.Phase, +h: {Gsm.Gsm.settles(p) == True{} : Bool}) -> {Gsm.Gsm.lost_phase(key, ue, rows, p) == Gsm.Gsm.under(key, ue, c => Gsm.Gsm.lost_tells(key, ue, rows, c)) : N.GOut()}:
  match p:
    case S.Switching{ctx, nh, released}:
      Empty.absurd({Gsm.Gsm.lost_phase(key, ue, rows, S.Switching{ctx, nh, released}) == Gsm.Gsm.under(key, ue, c => Gsm.Gsm.lost_tells(key, ue, rows, c)) : N.GOut()}, P.Refute.bool(h))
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
    case S.Renewing{guard, ctx, nh, step}:
      {==}
    case S.Handover{ctx, nh, source, leg, owed}:
      {==}
    case S.Releasing{guard}:
      {==}

# A context with none in force is in no Path Switch.
def Us.unforced(+p: S.Phase, +h: {S.Phase.ctx(p) == None{} : Maybe<&2, Sec.Nas.Ctx>}) -> {Gsm.Gsm.settles(p) == True{} : Bool}:
  match p:
    case S.Switching{ctx, nh, released}:
      Empty.absurd({False{} == True{} : Bool}, P.Refute.none_some(Sec.Nas.Ctx, ctx, Equal.sym(Maybe<&2, Sec.Nas.Ctx>, Some{ctx}, None{}, h)))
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
    case S.Renewing{guard, ctx, nh, step}:
      {==}
    case S.Handover{ctx, nh, source, leg, owed}:
      {==}
    case S.Releasing{guard}:
      {==}

# The step
# --------
def Us.state(+st: S.State, +o: N.GOut()) -> {K.Kernel.state(N.Step.of(st, o)) == S.Tx.apply(N.Out.tx(o), st) : S.State}:
  match o:
    case (tx, acts):
      {==}

def Us.around(+k: U32, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, +pre: List<&2, N.Act>, +post: List<&2, N.Act>, +e: {xs == List.append(&2, N.Act, pre, List.append(&2, N.Act, x, post)) : List<&2, N.Act>}, +hp: {PF.Fs.amute(pre) == True{} : Bool}, +hq: {PF.Fs.amute(post) == True{} : Bool}, +y: List<&2, N.Act>, b: PRb.Rb.Block(k, x, y)) -> PRb.Rb.Block(k, xs, y):
  %Equal.sym(List<&2, N.Act>, xs, List.append(&2, N.Act, pre, List.append(&2, N.Act, x, post)), e) : PRb.Rb.Block(k, _, y)
  PRb.Rb.block_l(k, pre, PF.Fs.amute_nas(k, pre, hp), List.append(&2, N.Act, x, post), y, PRb.Rb.block_r(k, x, y, b, post, PF.Fs.amute_nas(k, post, hq)))

def Us.step_block(+st: S.State, +o: N.GOut(), w: Us.Whole(st, o), +k: U32, +u: S.Ue, +un: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}) -> PRb.Rb.Block(k, K.Kernel.actions(N.Step.of(st, o)), N.Out.acts(Us.one(st, k))):
  match w:
    case (hd, (hu, (+pre, (+post, (+ea, (+hp, +hq)))))):
      +g = N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))
      %Equal.sym(List<&2, N.Act>, N.Step.acts(N.Step.of(st, o)), List.append(&2, N.Act, N.Out.acts(o), g), PRb.Rb.step_acts(st, o)) : PRb.Rb.Block(k, _, N.Out.acts(Us.one(st, k)))
      PRb.Rb.block_r(k, N.Out.acts(o), N.Out.acts(Us.one(st, k)), Us.around(k, N.Out.acts(o), N.Out.acts(Gsm.Gsm.lost_ues(st, S.State.ues(st))), pre, post, ea, hp, hq, N.Out.acts(Us.one(st, k)), Us.block(st, S.State.ues(st), k, u, un, eg)), g, PF.Fs.amute_nas(k, g, PF.Fs.gone_mute(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))))

def Us.step_end(-D: S.Ue -> Data, +st: S.State, +o: N.GOut(), w: Us.Whole(st, o), +k: U32, +u: S.Ue, +un: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{u} : Maybe<&2, S.Ue>}, own: Us.Own(D, st, k, u)) -> Us.End(D, k, S.State.ues(K.Kernel.state(N.Step.of(st, o)))):
  match w:
    case (hd, (+hu, r)):
      %Equal.sym(Tb.Table(S.Ue), S.State.ues(K.Kernel.state(N.Step.of(st, o))), PT.Tk.ues(N.Out.tx(o), S.State.ues(st)), PT.Tk.render(st, o)) : Us.End(D, k, _)
      %Equal.sym(Tb.Table(S.Ue), PT.Tk.ues(N.Out.tx(o), S.State.ues(st)), PT.Tk.ues(N.Out.tx(Gsm.Gsm.lost_ues(st, S.State.ues(st))), S.State.ues(st)), hu) : Us.End(D, k, _)
      Us.row(D, st, S.State.ues(st), k, u, S.State.ues(st), un, eg, eg, own)

def Us.step_dying(+st: S.State, +o: N.GOut(), w: Us.Whole(st, o)) -> {S.Sessions.dying(S.State.sessions(K.Kernel.state(N.Step.of(st, o)))) == True{} : Bool}:
  match w:
    case (+hd, r):
      (%Equal.sym(S.State, K.Kernel.state(N.Step.of(st, o)), S.Tx.apply(N.Out.tx(o), st), Us.state(st, o)) : {S.Sessions.dying(S.State.sessions(_)) == True{} : Bool}; hd)

def Us.end_owes(+k: U32, +ues: Tb.Table(S.Ue), +psi: U32, e: Sigma<&2, &2, S.Ue, w => Sigma<&2, &2, {Tb.Table.get(S.Ue, k, ues) == Some{w} : Maybe<&2, S.Ue>}, _ => {S.Ue.owes(Some{w}, psi) == True{} : Bool}>>) -> {S.Ue.owes(Tb.Table.get(S.Ue, k, ues), psi) == True{} : Bool}:
  match e:
    case (+w, (+eg, +h)):
      (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, ues), Some{w}, eg) : {S.Ue.owes(_, psi) == True{} : Bool}; h)

def Us.end_is(+k: U32, +ues: Tb.Table(S.Ue), +v: S.Ue, e: Sigma<&2, &2, S.Ue, w => Sigma<&2, &2, {Tb.Table.get(S.Ue, k, ues) == Some{w} : Maybe<&2, S.Ue>}, _ => {w == v : S.Ue}>>) -> {Tb.Table.get(S.Ue, k, ues) == Some{v} : Maybe<&2, S.Ue>}:
  match e:
    case (+w, (+eg, +h)):
      (%h : {Tb.Table.get(S.Ue, k, ues) == Some{_} : Maybe<&2, S.Ue>}; eg)

def Us.told_step(+st: S.State, +o: N.GOut(), w: Us.Whole(st, o), +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +skey: U32, +s: S.Session, +un: {S.Ues.unique(S.State.ues(st)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +er: {Tb.Table.get(S.Session, skey, S.Sessions.of_ue(k, S.State.sessions(st))) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}, +et: {Gsm.Gsm.settles(S.Ue.phase(ue)) == True{} : Bool}) -> Gsm.Gsm.told_gnb(ue, k, ctx, s, K.Kernel.actions(N.Step.of(st, o))):
  +rows = S.Sessions.of_ue(k, S.State.sessions(st))
  +f = Gsm.Gsm.under(k, ue, c => Gsm.Gsm.lost_tells(k, ue, rows, c))
  +e1 = Equal.trans(N.GOut(), Us.one(st, k), Gsm.Gsm.lost_phase(k, ue, rows, S.Ue.phase(ue)), f, Us.one_is(st, k, ue, skey, s, eg, er), Us.settles(k, ue, rows, S.Ue.phase(ue), et))
  Us.block_told(k, ue, ctx, s, K.Kernel.actions(N.Step.of(st, o)), N.Out.acts(Us.one(st, k)), Us.step_block(st, o, w, k, ue, un, eg), (%Equal.sym(N.GOut(), Us.one(st, k), f, e1) : Gsm.Gsm.told_gnb(ue, k, ctx, s, N.Out.acts(_)); Us.told(k, ue, rows, skey, s, ctx, ec, er, ep)))

def Us.owed_own(+st: S.State, +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +skey: U32, +s: S.Session, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +er: {Tb.Table.get(S.Session, skey, S.Sessions.of_ue(k, S.State.sessions(st))) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +en: {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}, +y: Tb.Table(S.Ue), +ey: {Tb.Table.get(S.Ue, k, y) == Some{ue} : Maybe<&2, S.Ue>}) -> Us.End(w => {S.Ue.owes(Some{w}, S.Session.psi(s)) == True{} : Bool}, k, PT.Tk.ues(N.Out.tx(Us.one(st, k)), y)):
  +rows = S.Sessions.of_ue(k, S.State.sessions(st))
  +psi = S.Session.psi(s)
  +f = Gsm.Gsm.Item.out(Gsm.Gsm.lost_tells(k, ue, rows, None{}))
  +g = Gsm.Gsm.under(k, ue, c => Gsm.Gsm.lost_tells(k, ue, rows, c))
  +eu : {g == f : N.GOut()} = (%Equal.sym(Maybe<&2, Sec.Nas.Ctx>, S.Phase.ctx(S.Ue.phase(ue)), None{}, ec) : {Gsm.Gsm.under_ctx(k, ue, c => Gsm.Gsm.lost_tells(k, ue, rows, c), _) == f : N.GOut()}; {==})
  +e1 = Equal.trans(N.GOut(), Us.one(st, k), Gsm.Gsm.lost_phase(k, ue, rows, S.Ue.phase(ue)), g, Us.one_is(st, k, ue, skey, s, eg, er), Us.settles(k, ue, rows, S.Ue.phase(ue), Us.unforced(S.Ue.phase(ue), ec)))
  +e = Equal.trans(N.GOut(), Us.one(st, k), g, f, e1, eu)
  %Equal.sym(N.GOut(), Us.one(st, k), f, e) : Us.End(w => {S.Ue.owes(Some{w}, psi) == True{} : Bool}, k, PT.Tk.ues(N.Out.tx(_), y))
  +due : {PO.Ob.due(Tb.Table.get(S.Ue, k, y)) == True{} : Bool} = (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, k, y), Some{ue}, ey) : {PO.Ob.due(_) == True{} : Bool}; (%eg : {PO.Ob.due(_) == True{} : Bool}; PO.Ob.due_of(st, k, ue, ctx, eg, ec, en)))
  Us.held(Tb.Table.get(S.Ue, k, PT.Tk.ues(N.Out.tx(f), y)), psi, PO.Ob.read(k, psi, N.Out.tx(f), y, Us.mono(k, ue, rows, None{}), Us.owed(k, ue, rows, skey, s, er, ep), due))

def Us.switch_is(+st: S.State, +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +skey: U32, +s: S.Session, +eg: {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +er: {Tb.Table.get(S.Session, skey, S.Sessions.of_ue(k, S.State.sessions(st))) == Some{s} : Maybe<&2, S.Session>}, +ep: {S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase}) -> {Us.one(st, k) == Gsm.Gsm.switch_failed(k, ue, List.append(&2, U32, released, Gsm.Gsm.psis(S.Sessions.of_ue(k, S.State.sessions(st))))) : N.GOut()}:
  +rows = S.Sessions.of_ue(k, S.State.sessions(st))
  +f = Gsm.Gsm.switch_failed(k, ue, List.append(&2, U32, released, Gsm.Gsm.psis(rows)))
  Equal.trans(N.GOut(), Us.one(st, k), Gsm.Gsm.lost_phase(k, ue, rows, S.Ue.phase(ue)), f, Us.one_is(st, k, ue, skey, s, eg, er), (%Equal.sym(S.Phase, S.Ue.phase(ue), S.Switching{ctx, nh, released}, ep) : {Gsm.Gsm.lost_phase(k, ue, rows, _) == f : N.GOut()}; {==}))

def Us.switch_own(+st: S.State, +k: U32, +ue: S.Ue, +f: N.GOut(), +q: S.Phase, +e: {Us.one(st, k) == f : N.GOut()}, +ef: {N.Out.tx(f) == S.Rephase{k, q, None{}} : S.Tx}, +y: Tb.Table(S.Ue), +ey: {Tb.Table.get(S.Ue, k, y) == Some{ue} : Maybe<&2, S.Ue>}) -> Us.End(w => {w == S.Ue.with_phase(ue, q) : S.Ue}, k, PT.Tk.ues(N.Out.tx(Us.one(st, k)), y)):
  %Equal.sym(N.GOut(), Us.one(st, k), f, e) : Us.End(w => {w == S.Ue.with_phase(ue, q) : S.Ue}, k, PT.Tk.ues(N.Out.tx(_), y))
  %Equal.sym(S.Tx, N.Out.tx(f), S.Rephase{k, q, None{}}, ef) : Us.End(w => {w == S.Ue.with_phase(ue, q) : S.Ue}, k, PT.Tk.ues(_, y))
  (S.Ue.with_phase(ue, q), (PT.Rephase.self(k, q, None{}, ue, y, ey), {==}))

def Us.switch_acts(+k: U32, +xs: List<&2, N.Act>, +x: List<&2, N.Act>, +a: N.Act, +c: N.Act, +t: List<&2, N.Act>, b: PRb.Rb.Block(k, xs, x), +ex: {x == a <> c <> t : List<&2, N.Act>}) -> Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {xs == List.append(&2, N.Act, pre, a <> c <> post) : List<&2, N.Act>}>>:
  match b:
    case (+pre, (+post, (+e, r))):
      (pre, (List.append(&2, N.Act, t, post), (%Equal.sym(List<&2, N.Act>, xs, List.append(&2, N.Act, pre, List.append(&2, N.Act, x, post)), e) : {_ == List.append(&2, N.Act, pre, a <> c <> List.append(&2, N.Act, t, post)) : List<&2, N.Act>}; (%Equal.sym(List<&2, N.Act>, x, a <> c <> t, ex) : {List.append(&2, N.Act, pre, List.append(&2, N.Act, _, post)) == List.append(&2, N.Act, pre, a <> c <> List.append(&2, N.Act, t, post)) : List<&2, N.Act>}; {==}))))

# What the message is
# -------------------
def Us.read(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}) -> {N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1))) == K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) : N.Step()}:
  (%Equal.sym(B.Read(Pf.Msg), Pf.Msg.read(bytes), Done{(msg, rest)}, em) : {N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1))) == N.Step.of(st, Gsm.Gsm.pfcp_msg(st, _)) : N.Step()}; {==})

def Us.request(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 1 : U32}) -> {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Up.N4.heartbeat_answer(st, u => Gsm.Gsm.lost(st), msg) : N.GOut()}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), 1, ek) : {Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1)) == Up.N4.heartbeat_answer(st, u => Gsm.Gsm.lost(st), msg) : N.GOut()}; {==})

def Us.response(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 2 : U32}) -> {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), S.N4.link(S.State.n4(st)), msg) : N.GOut()}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), 2, ek) : {Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1)) == Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), S.N4.link(S.State.n4(st)), msg) : N.GOut()}; {==})

def Us.setup(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 6 : U32}) -> {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Up.N4.assoc_for(st, u => Gsm.Gsm.outlived(st), S.N4.link(S.State.n4(st)), msg) : N.GOut()}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), 6, ek) : {Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1)) == Up.N4.assoc_for(st, u => Gsm.Gsm.outlived(st), S.N4.link(S.State.n4(st)), msg) : N.GOut()}; {==})

def Us.is_gt(+c: Cmp, +h: {Cmp.is_gt(c) == True{} : Bool}) -> {c == GT{} : Cmp}:
  match c:
    case GT{}:
      {==}
    case EQ{}:
      Empty.absurd({EQ{} == GT{} : Cmp}, P.Refute.bool(h))
    case LT{}:
      Empty.absurd({LT{} == GT{} : Cmp}, P.Refute.bool(h))

def Us.newer(+known: Maybe<&2, U32>, +stamp: Maybe<&2, U32>, +h: {Up.N4.newer(known, stamp) == True{} : Bool}) -> {Up.N4.against(known, stamp) == GT{} : Cmp}:
  match known stamp:
    case Some{+k} Some{+s}:
      Us.is_gt(U32.cmp(s, k), h)
    case None{} Some{s}:
      Empty.absurd({EQ{} == GT{} : Cmp}, P.Refute.bool(h))
    case Some{k} None{}:
      Empty.absurd({LT{} == GT{} : Cmp}, P.Refute.bool(h))
    case None{} None{}:
      Empty.absurd({LT{} == GT{} : Cmp}, P.Refute.bool(h))

# The outcome that gives the sessions up, by the message: the answer to a
# Heartbeat Request first, if any, then the restart; or the association set up.
type Us.Case is Data:
  Asked{}
  Answered{}
  SetUp{}

def Us.out(+st: S.State, +msg: Pf.Msg, c: Us.Case) -> N.GOut():
  match c:
    case Asked{}:
      N.Out.join(Up.N4.answer(st, Pf.Msg.seq(msg)), Up.N4.restarted(st, u => Gsm.Gsm.lost(st)))
    case Answered{}:
      Up.N4.restarted(st, u => Gsm.Gsm.lost(st))
    case SetUp{}:
      N.Out.join(Gsm.Gsm.outlived(st), N.Out.also(Up.N4.beat(st, None{}), [N.Note{F.Info{}, "PFCP: association with the UPF up"}]))

def Us.six(+msg: Pf.Msg, c: Us.Case) -> Data:
  match c:
    case SetUp{}:
      {Pf.Msg.kind(msg) == 6 : U32}
    case _:
      {U32.is_eq(Pf.Msg.kind(msg), 6) == False{} : Bool}

def Us.whole(+st: S.State, +msg: Pf.Msg, +c: Us.Case) -> Us.Whole(st, Us.out(st, msg, c)):
  match c:
    case Asked{}:
      Us.before(st, N.Pfcp{None{}, Up.N4.heartbeat(Pf.Type.heartbeat_response(), S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}, Up.N4.restarted(st, u => Gsm.Gsm.lost(st)), Us.restarted(st), {==})
    case Answered{}:
      Us.restarted(st)
    case SetUp{}:
      Us.after(st, Gsm.Gsm.outlived(st), N.Out.also(Up.N4.beat(st, None{}), [N.Note{F.Info{}, "PFCP: association with the UPF up"}]), Us.outlived(st), {==}, {==})

def Us.Is(+st: S.State, +msg: Pf.Msg) -> Data:
  Sigma<&2, &2, Us.Case, c => Sigma<&2, &2, {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Us.out(st, msg, c) : N.GOut()}, _ => Us.six(msg, c)>>

def Us.kind_of(+msg: Pf.Msg, +n: U32, +ek: {Pf.Msg.kind(msg) == n : U32}, +e: {U32.is_eq(n, 6) == False{} : Bool}) -> {U32.is_eq(Pf.Msg.kind(msg), 6) == False{} : Bool}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), n, ek) : {U32.is_eq(_, 6) == False{} : Bool}; e)

def Us.asks(+st: S.State, +msg: Pf.Msg, +known: Maybe<&2, U32>, +ek: {Pf.Msg.kind(msg) == 1 : U32}, +el: {Up.Link.stamp(S.N4.link(S.State.n4(st))) == known : Maybe<&2, U32>}, +h: {Up.N4.newer(known, Up.N4.stamp(msg)) == True{} : Bool}) -> Us.Is(st, msg):
  +T = Us.out(st, msg, Asked{})
  +e : {Up.N4.heartbeat_answer(st, u => Gsm.Gsm.lost(st), msg) == T : N.GOut()} = (%Equal.sym(Maybe<&2, U32>, Up.Link.stamp(S.N4.link(S.State.n4(st))), known, el) : {Up.N4.asked_as(st, u => Gsm.Gsm.lost(st), Pf.Msg.seq(msg), Up.N4.against(_, Up.N4.stamp(msg))) == T : N.GOut()}; (%Equal.sym(Cmp, Up.N4.against(known, Up.N4.stamp(msg)), GT{}, Us.newer(known, Up.N4.stamp(msg), h)) : {Up.N4.asked_as(st, u => Gsm.Gsm.lost(st), Pf.Msg.seq(msg), _) == T : N.GOut()}; {==}))
  (Asked{}, (Equal.trans(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.heartbeat_answer(st, u => Gsm.Gsm.lost(st), msg), T, Us.request(st, msg, ek), e), Us.kind_of(msg, 1, ek, {==})))

def Us.answers(+st: S.State, +msg: Pf.Msg, +known: Maybe<&2, U32>, +request: B.Bytes(), +seq: U32, +resent: U32, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Heartbeat{known}, request, seq, resent} : S.Link}, +ek: {Pf.Msg.kind(msg) == 2 : U32}, +es: {U32.is_eq(seq, Pf.Msg.seq(msg)) == True{} : Bool}, +h: {Up.N4.newer(known, Up.N4.stamp(msg)) == True{} : Bool}) -> Us.Is(st, msg):
  +T = Us.out(st, msg, Answered{})
  +e : {Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), S.N4.link(S.State.n4(st)), msg) == T : N.GOut()} = (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Heartbeat{known}, request, seq, resent}, el) : {Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), _, msg) == T : N.GOut()}; (%Equal.sym(Bool, U32.is_eq(seq, Pf.Msg.seq(msg)), True{}, es) : {Up.N4.alive_seq(st, u => Gsm.Gsm.lost(st), known, Up.N4.stamp(msg), _) == T : N.GOut()}; (%Equal.sym(Cmp, Up.N4.against(known, Up.N4.stamp(msg)), GT{}, Us.newer(known, Up.N4.stamp(msg), h)) : {Up.N4.alive_as(st, u => Gsm.Gsm.lost(st), Up.N4.stamp(msg), _) == T : N.GOut()}; {==})))
  (Answered{}, (Equal.trans(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), S.N4.link(S.State.n4(st)), msg), T, Us.response(st, msg, ek), e), Us.kind_of(msg, 2, ek, {==})))

def Us.sets_up(+st: S.State, +msg: Pf.Msg, +request: B.Bytes(), +seq: U32, +resent: U32, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Setup{}, request, seq, resent} : S.Link}, +ek: {Pf.Msg.kind(msg) == 6 : U32}, +es: {U32.is_eq(seq, Pf.Msg.seq(msg)) == True{} : Bool}, +ea: {Up.N4.accepted(Up.N4.cause(msg)) == True{} : Bool}) -> Us.Is(st, msg):
  +T = Us.out(st, msg, SetUp{})
  +e : {Up.N4.assoc_for(st, u => Gsm.Gsm.outlived(st), S.N4.link(S.State.n4(st)), msg) == T : N.GOut()} = (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Setup{}, request, seq, resent}, el) : {Up.N4.assoc_for(st, u => Gsm.Gsm.outlived(st), _, msg) == T : N.GOut()}; (%Equal.sym(Bool, U32.is_eq(seq, Pf.Msg.seq(msg)), True{}, es) : {Up.N4.assoc_seq(st, u => Gsm.Gsm.outlived(st), msg, _) == T : N.GOut()}; (%Equal.sym(Bool, Up.N4.accepted(Up.N4.cause(msg)), True{}, ea) : {Up.N4.assoc_answer(st, u => Gsm.Gsm.outlived(st), _) == T : N.GOut()}; {==})))
  (SetUp{}, (Equal.trans(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.assoc_for(st, u => Gsm.Gsm.outlived(st), S.N4.link(S.State.n4(st)), msg), T, Us.setup(st, msg, ek), e), ek))

def Us.beat_is(+st: S.State, +msg: Pf.Msg, +known: Maybe<&2, U32>, +request: B.Bytes(), +seq: U32, +resent: U32, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Heartbeat{known}, request, seq, resent} : S.Link}, +h: {Up.N4.newer(known, Up.N4.stamp(msg)) == True{} : Bool}, +a: Bool, +ea: {U32.is_eq(Pf.Msg.kind(msg), 1) == a : Bool}, +hk: {Bool.or(a, Bool.and(U32.is_eq(Pf.Msg.kind(msg), 2), U32.is_eq(seq, Pf.Msg.seq(msg)))) == True{} : Bool}) -> Us.Is(st, msg):
  match a:
    case True{}:
      Us.asks(st, msg, known, P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 1, ea), (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Heartbeat{known}, request, seq, resent}, el) : {Up.Link.stamp(_) == known : Maybe<&2, U32>}; {==}), h)
    case False{}:
      +k2 = U32.is_eq(Pf.Msg.kind(msg), 2)
      +sq = U32.is_eq(seq, Pf.Msg.seq(msg))
      Us.answers(st, msg, known, request, seq, resent, el, P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 2, P.Bool.and_true_l(k2, sq, hk)), P.Bool.and_true_r(k2, sq, hk), h)

def Us.is(+st: S.State, +msg: Pf.Msg, +l: S.Link, +el: {S.N4.link(S.State.n4(st)) == l : S.Link}, +h: {Up.N4.ends(l, msg) == True{} : Bool}) -> Us.Is(st, msg):
  match l:
    case S.Idle{}:
      Empty.absurd(Us.Is(st, msg), P.Refute.bool(h))
    case S.Waiting{S.Setup{}, +request, +seq, +resent}:
      +k6 = U32.is_eq(Pf.Msg.kind(msg), 6)
      +sq = U32.is_eq(seq, Pf.Msg.seq(msg))
      +ok = Up.N4.accepted(Up.N4.cause(msg))
      +r = P.Bool.and_true_r(k6, Bool.and(sq, ok), h)
      Us.sets_up(st, msg, request, seq, resent, el, P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 6, P.Bool.and_true_l(k6, Bool.and(sq, ok), h)), P.Bool.and_true_l(sq, ok, r), P.Bool.and_true_r(sq, ok, r))
    case S.Waiting{S.Heartbeat{+known}, +request, +seq, +resent}:
      +nw = Up.N4.newer(known, Up.N4.stamp(msg))
      +ks = Bool.or(U32.is_eq(Pf.Msg.kind(msg), 1), Bool.and(U32.is_eq(Pf.Msg.kind(msg), 2), U32.is_eq(seq, Pf.Msg.seq(msg))))
      Us.beat_is(st, msg, known, request, seq, resent, el, P.Bool.and_true_l(nw, ks, h), U32.is_eq(Pf.Msg.kind(msg), 1), {==}, P.Bool.and_true_r(nw, ks, h))
    case S.Paused{}:
      Empty.absurd(Us.Is(st, msg), P.Refute.bool(h))
    case S.Up{+known}:
      +nw = Up.N4.newer(known, Up.N4.stamp(msg))
      +k1 = U32.is_eq(Pf.Msg.kind(msg), 1)
      Us.asks(st, msg, known, P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 1, P.Bool.and_true_r(nw, k1, h)), (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Up{known}, el) : {Up.Link.stamp(_) == known : Maybe<&2, U32>}; {==}), P.Bool.and_true_l(nw, k1, h))

# The association asked for again
# -------------------------------
def Us.acts_also(+o: N.GOut(), +m: List<&2, N.Act>) -> {N.Out.acts(N.Out.also(o, m)) == List.append(&2, N.Act, N.Out.acts(o), m) : List<&2, N.Act>}:
  match o:
    case (tx, acts):
      {==}

def Us.start_sends(+st: S.State, +cfg: S.Cfg, +ec: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}) -> {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), N.Out.acts(Up.N4.start(st))) == True{} : Bool}:
  +r = Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st))
  %Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, ec) : {N.Acts.sends(r, N.Out.acts(Up.N4.asked(st, _))) == True{} : Bool}
  P.Bool.or_l(B.bytes_eq(r, r), False{}, P.Bytes.eq_refl(r))

def Us.restart_sends(+st: S.State, +cfg: S.Cfg, +ec: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}) -> {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), N.Out.acts(Up.N4.restarted(st, u => Gsm.Gsm.lost(st)))) == True{} : Bool}:
  +r = Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st))
  +l = Gsm.Gsm.lost(st)
  +s = Up.N4.start(st)
  +n : List<&2, N.Act> = [N.Note{F.Warn{}, "PFCP: the UPF restarted; its sessions are given up"}]
  %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.also(N.Out.join(l, s), n)), List.append(&2, N.Act, N.Out.acts(N.Out.join(l, s)), n), Us.acts_also(N.Out.join(l, s), n)) : {N.Acts.sends(r, _) == True{} : Bool}
  %Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(l, s)), List.append(&2, N.Act, N.Out.acts(l), N.Out.acts(s)), PF.Fs.acts_join(l, s)) : {N.Acts.sends(r, List.append(&2, N.Act, _, n)) == True{} : Bool}
  PL.Lv.sends_l(r, List.append(&2, N.Act, N.Out.acts(l), N.Out.acts(s)), n, PL.Lv.sends_r(r, N.Out.acts(l), N.Out.acts(s), Us.start_sends(st, cfg, ec)))

def Us.out_sends(+st: S.State, +msg: Pf.Msg, +c: Us.Case, +cfg: S.Cfg, +ec: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}, +e6: {U32.is_eq(Pf.Msg.kind(msg), 6) == False{} : Bool}, +hk: Us.six(msg, c)) -> {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), N.Out.acts(Us.out(st, msg, c))) == True{} : Bool}:
  match c:
    case Asked{}:
      +r = Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st))
      +a = Up.N4.answer(st, Pf.Msg.seq(msg))
      +b = Up.N4.restarted(st, u => Gsm.Gsm.lost(st))
      (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)), PF.Fs.acts_join(a, b)) : {N.Acts.sends(r, _) == True{} : Bool}; PL.Lv.sends_r(r, N.Out.acts(a), N.Out.acts(b), Us.restart_sends(st, cfg, ec)))
    case Answered{}:
      Us.restart_sends(st, cfg, ec)
    case SetUp{}:
      +r = Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st))
      Empty.absurd({N.Acts.sends(r, N.Out.acts(Us.out(st, msg, SetUp{}))) == True{} : Bool}, P.Refute.bool(Equal.sym(Bool, True{}, False{}, (%hk : {U32.is_eq(_, 6) == False{} : Bool}; e6))))

def Us.step_sends(+st: S.State, +o: N.GOut(), +r: B.Bytes(), +h: {N.Acts.sends(r, N.Out.acts(o)) == True{} : Bool}) -> {N.Acts.sends(r, K.Kernel.actions(N.Step.of(st, o))) == True{} : Bool}:
  +g = N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))
  (%Equal.sym(List<&2, N.Act>, N.Step.acts(N.Step.of(st, o)), List.append(&2, N.Act, N.Out.acts(o), g), PRb.Rb.step_acts(st, o)) : {N.Acts.sends(r, _) == True{} : Bool}; PL.Lv.sends_l(r, N.Out.acts(o), g, h))

# The laws
# --------
def Us.Law(+st: S.State, +msg: Pf.Msg, +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +skey: U32, +s: S.Session, +cfg: S.Cfg, +o: N.Step()) -> Type:
  {S.Sessions.dying(S.State.sessions(K.Kernel.state(o))) == True{} : Bool}
  & (({S.Ues.unique(S.State.ues(st)) == True{} : Bool} -> {Tb.Table.get(S.Ue, k, S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>} -> {Tb.Table.get(S.Session, skey, S.State.sessions(st)) == Some{s} : Maybe<&2, S.Session>} -> {S.Maybe.same_u32(S.Session.tag(s), Some{k}) == True{} : Bool} -> {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}
    -> ({S.Phase.ctx(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>} -> {Gsm.Gsm.settles(S.Ue.phase(ue)) == True{} : Bool} -> Gsm.Gsm.told_gnb(ue, k, ctx, s, K.Kernel.actions(o)))
    & ({S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>} -> {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>} -> {S.Ue.owes(Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(o))), S.Session.psi(s)) == True{} : Bool})
    & ({S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase} -> {Tb.Table.get(S.Ue, k, S.State.ues(K.Kernel.state(o))) == Some{S.Ue.with_phase(ue, S.Releasing{S.Guard{0}})} : Maybe<&2, S.Ue>} & Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {K.Kernel.actions(o) == List.append(&2, N.Act, pre, N.SwitchFail{S.Ue.assoc(ue), S.Ue.stream(ue), Some{k}, N.Ngap.big(k), S.Ue.ran_id(ue), List.append(&2, U32, released, Gsm.Gsm.psis(S.Sessions.of_ue(k, S.State.sessions(st)))), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())} <> N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), k, S.Ue.ran_id(ue), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())} <> post) : List<&2, N.Act>}>>))
  & ({S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>} -> {U32.is_eq(Pf.Msg.kind(msg), 6) == False{} : Bool} -> {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), K.Kernel.actions(o)) == True{} : Bool})
  & ({Pf.Msg.kind(msg) == 6 : U32} -> {Tb.Table.get(S.Session, skey, S.State.sessions(st)) == Some{s} : Maybe<&2, S.Session>} -> {S.SPhase.live(S.Session.phase(s)) == True{} : Bool} -> {S.Session.known(s) == True{} : Bool} -> Up.N4.deleted(skey, s, K.Kernel.actions(o))))

def Us.in_rows(+st: S.State, +k: U32, +skey: U32, +s: S.Session, +es: {Tb.Table.get(S.Session, skey, S.State.sessions(st)) == Some{s} : Maybe<&2, S.Session>}, +et: {S.Maybe.same_u32(S.Session.tag(s), Some{k}) == True{} : Bool}) -> {Tb.Table.get(S.Session, skey, S.Sessions.of_ue(k, S.State.sessions(st))) == Some{s} : Maybe<&2, S.Session>}:
  PSm.Hd.get_sift(S.SOf{k}, S.State.sessions(st), skey, s, es, et)

def Us.joined_l(+skey: U32, +s: S.Session, +a: N.GOut(), +b: N.GOut(), h: Up.N4.deleted(skey, s, N.Out.acts(a))) -> Up.N4.deleted(skey, s, N.Out.acts(N.Out.join(a, b))):
  (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(a, b)), List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)), PF.Fs.acts_join(a, b)) : Up.N4.deleted(skey, s, _); PSm.Del.app_l(skey, s, N.Out.acts(a), N.Out.acts(b), h))

def Us.out_deletes(+st: S.State, +msg: Pf.Msg, +c: Us.Case, +skey: U32, +s: S.Session, +ek: {Pf.Msg.kind(msg) == 6 : U32}, +hk: Us.six(msg, c), +es: {Tb.Table.get(S.Session, skey, S.State.sessions(st)) == Some{s} : Maybe<&2, S.Session>}, +lv: {S.SPhase.live(S.Session.phase(s)) == True{} : Bool}, +kn: {S.Session.known(s) == True{} : Bool}) -> Up.N4.deleted(skey, s, N.Out.acts(Us.out(st, msg, c))):
  match c:
    case SetUp{}:
      +rows = Gsm.Gsm.living(st)
      +d = Up.N4.deletions(rows, U32.add(S.State.pfcp_seq(st), 1))
      Us.joined_l(skey, s, Gsm.Gsm.outlived(st), N.Out.also(Up.N4.beat(st, None{}), [N.Note{F.Info{}, "PFCP: association with the UPF up"}]), Us.joined_l(skey, s, d, Gsm.Gsm.lost_ues(st, S.State.ues(st)), Us.sent(rows, U32.add(S.State.pfcp_seq(st), 1), skey, s, kn, lv, PSm.Hd.get_sift(S.SLiving{}, S.State.sessions(st), skey, s, es, lv))))
    case Asked{}:
      Empty.absurd(Up.N4.deleted(skey, s, N.Out.acts(Us.out(st, msg, Asked{}))), P.Refute.true_false((%ek : {U32.is_eq(_, 6) == False{} : Bool}; hk)))
    case Answered{}:
      Empty.absurd(Up.N4.deleted(skey, s, N.Out.acts(Us.out(st, msg, Answered{}))), P.Refute.true_false((%ek : {U32.is_eq(_, 6) == False{} : Bool}; hk)))

def Us.step_deletes(+st: S.State, +msg: Pf.Msg, +c: Us.Case, +skey: U32, +s: S.Session, +ek: {Pf.Msg.kind(msg) == 6 : U32}, +hk: Us.six(msg, c), +es: {Tb.Table.get(S.Session, skey, S.State.sessions(st)) == Some{s} : Maybe<&2, S.Session>}, +lv: {S.SPhase.live(S.Session.phase(s)) == True{} : Bool}, +kn: {S.Session.known(s) == True{} : Bool}) -> Up.N4.deleted(skey, s, K.Kernel.actions(N.Step.of(st, Us.out(st, msg, c)))):
  +o = Us.out(st, msg, c)
  +g = N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(o)), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))
  (%Equal.sym(List<&2, N.Act>, N.Step.acts(N.Step.of(st, o)), List.append(&2, N.Act, N.Out.acts(o), g), PRb.Rb.step_acts(st, o)) : Up.N4.deleted(skey, s, _); PSm.Del.app_l(skey, s, N.Out.acts(o), g, Us.out_deletes(st, msg, c, skey, s, ek, hk, es, lv, kn)))

def Us.law(+st: S.State, +msg: Pf.Msg, +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +skey: U32, +s: S.Session, +cfg: S.Cfg, +c: Us.Case, +hk: Us.six(msg, c)) -> Us.Law(st, msg, k, ue, ctx, nh, released, skey, s, cfg, N.Step.of(st, Us.out(st, msg, c))):
  +o = Us.out(st, msg, c)
  +w = Us.whole(st, msg, c)
  +q : S.Phase = S.Releasing{S.Guard{0}}
  +f = Gsm.Gsm.switch_failed(k, ue, List.append(&2, U32, released, Gsm.Gsm.psis(S.Sessions.of_ue(k, S.State.sessions(st)))))
  (Us.step_dying(st, o, w), ((+un => +eg => +es => +et => +ep => ((+ec => +ez => Us.told_step(st, o, w, k, ue, ctx, skey, s, un, eg, Us.in_rows(st, k, skey, s, es, et), ep, ec, ez)), ((+ec => +en => Us.end_owes(k, S.State.ues(K.Kernel.state(N.Step.of(st, o))), S.Session.psi(s), Us.step_end(v => {S.Ue.owes(Some{v}, S.Session.psi(s)) == True{} : Bool}, st, o, w, k, ue, un, eg, +y => +ey => Us.owed_own(st, k, ue, ctx, skey, s, eg, Us.in_rows(st, k, skey, s, es, et), ep, ec, en, y, ey)))), (+eph => (Us.end_is(k, S.State.ues(K.Kernel.state(N.Step.of(st, o))), S.Ue.with_phase(ue, q), Us.step_end(v => {v == S.Ue.with_phase(ue, q) : S.Ue}, st, o, w, k, ue, un, eg, +y => +ey => Us.switch_own(st, k, ue, f, q, Us.switch_is(st, k, ue, ctx, nh, released, skey, s, eg, Us.in_rows(st, k, skey, s, es, et), eph), {==}, y, ey))), Us.switch_acts(k, K.Kernel.actions(N.Step.of(st, o)), N.Out.acts(Us.one(st, k)), N.SwitchFail{S.Ue.assoc(ue), S.Ue.stream(ue), Some{k}, N.Ngap.big(k), S.Ue.ran_id(ue), List.append(&2, U32, released, Gsm.Gsm.psis(S.Sessions.of_ue(k, S.State.sessions(st)))), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), k, S.Ue.ran_id(ue), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, [N.TimerStart{Some{k}, k, N.Ue.guard_ms()}, N.Note{F.Warn{}, "NGAP: Path Switch failed; UE released"}], Us.step_block(st, o, w, k, ue, un, eg), (%Equal.sym(N.GOut(), Us.one(st, k), f, Us.switch_is(st, k, ue, ctx, nh, released, skey, s, eg, Us.in_rows(st, k, skey, s, es, et), eph)) : {N.Out.acts(_) == N.Out.acts(f) : List<&2, N.Act>}; {==}))))))), ((+ec => +e6 => Us.step_sends(st, o, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), Us.out_sends(st, msg, c, cfg, ec, e6, hk))), (+ek => +es => +lv => +kn => Us.step_deletes(st, msg, c, skey, s, ek, hk, es, lv, kn)))))

def Us.law_of(+st: S.State, +msg: Pf.Msg, +k: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +skey: U32, +s: S.Session, +cfg: S.Cfg, i: Us.Is(st, msg)) -> Us.Law(st, msg, k, ue, ctx, nh, released, skey, s, cfg, N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)))):
  match i:
    case (+c, (+e, +hk)):
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Us.out(st, msg, c), e) : Us.Law(st, msg, k, ue, ctx, nh, released, skey, s, cfg, N.Step.of(st, _)); Us.law(st, msg, k, ue, ctx, nh, released, skey, s, cfg, c, hk))

def L.smf.upf.sessions_lost(st, entropy, len, bytes, msg, rest, k, ue, ctx, nh, released, skey, s, cfg, em, el):
  (%Us.read(st, entropy, len, bytes, msg, rest, em) : Us.Law(st, msg, k, ue, ctx, nh, released, skey, s, cfg, _); Us.law_of(st, msg, k, ue, ctx, nh, released, skey, s, cfg, Us.is(st, msg, S.N4.link(S.State.n4(st)), {==}, el)))

# Any other message keeps the tables.
def Us.asked_cmp(+st: S.State, +seq: U32, +c: Cmp, +h: {Cmp.is_gt(c) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.asked_as(st, u => Gsm.Gsm.lost(st), seq, c))) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      {==}
    case GT{}:
      Empty.absurd({Us.idle(N.Out.tx(Up.N4.asked_as(st, u => Gsm.Gsm.lost(st), seq, GT{}))) == True{} : Bool}, P.Refute.true_false(h))

def Us.asked_idle(+st: S.State, +seq: U32, +known: Maybe<&2, U32>, +stamp: Maybe<&2, U32>, +h: {Up.N4.newer(known, stamp) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.asked_as(st, u => Gsm.Gsm.lost(st), seq, Up.N4.against(known, stamp)))) == True{} : Bool}:
  match known stamp:
    case Some{+k} Some{+s}:
      Us.asked_cmp(st, seq, U32.cmp(s, k), h)
    case None{} Some{s}:
      {==}
    case Some{k} None{}:
      {==}
    case None{} None{}:
      {==}

def Us.alive_cmp(+st: S.State, +stamp: Maybe<&2, U32>, +c: Cmp, +h: {Cmp.is_gt(c) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.alive_as(st, u => Gsm.Gsm.lost(st), stamp, c))) == True{} : Bool}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      {==}
    case GT{}:
      Empty.absurd({Us.idle(N.Out.tx(Up.N4.alive_as(st, u => Gsm.Gsm.lost(st), stamp, GT{}))) == True{} : Bool}, P.Refute.true_false(h))

def Us.alive_idle(+st: S.State, +known: Maybe<&2, U32>, +stamp: Maybe<&2, U32>, +h: {Up.N4.newer(known, stamp) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.alive_as(st, u => Gsm.Gsm.lost(st), stamp, Up.N4.against(known, stamp)))) == True{} : Bool}:
  match known stamp:
    case Some{+k} Some{+s}:
      Us.alive_cmp(st, Some{s}, U32.cmp(s, k), h)
    case None{} Some{s}:
      {==}
    case Some{k} None{}:
      {==}
    case None{} None{}:
      {==}

def Us.and_false_l(+a: Bool, +b: Bool, +eb: {b == True{} : Bool}, +h: {Bool.and(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, eb), h)

def Us.none_newer(+stamp: Maybe<&2, U32>) -> {Up.N4.newer(None{}, stamp) == False{} : Bool}:
  match stamp:
    case None{}:
      {==}
    case Some{s}:
      {==}

def Us.request_old(+msg: Pf.Msg, +l: S.Link, +ek: {Pf.Msg.kind(msg) == 1 : U32}, +h: {Up.N4.ends(l, msg) == False{} : Bool}) -> {Up.N4.newer(Up.Link.stamp(l), Up.N4.stamp(msg)) == False{} : Bool}:
  match l:
    case S.Waiting{S.Heartbeat{+known}, request, +seq, resent}:
      +k1 : {U32.is_eq(Pf.Msg.kind(msg), 1) == True{} : Bool} = (%Equal.sym(U32, Pf.Msg.kind(msg), 1, ek) : {U32.is_eq(_, 1) == True{} : Bool}; {==})
      Us.and_false_l(Up.N4.newer(known, Up.N4.stamp(msg)), Bool.or(U32.is_eq(Pf.Msg.kind(msg), 1), Bool.and(U32.is_eq(Pf.Msg.kind(msg), 2), U32.is_eq(seq, Pf.Msg.seq(msg)))), P.Bool.or_l(U32.is_eq(Pf.Msg.kind(msg), 1), Bool.and(U32.is_eq(Pf.Msg.kind(msg), 2), U32.is_eq(seq, Pf.Msg.seq(msg))), k1), h)
    case S.Up{+known}:
      +k1 : {U32.is_eq(Pf.Msg.kind(msg), 1) == True{} : Bool} = (%Equal.sym(U32, Pf.Msg.kind(msg), 1, ek) : {U32.is_eq(_, 1) == True{} : Bool}; {==})
      Us.and_false_l(Up.N4.newer(known, Up.N4.stamp(msg)), U32.is_eq(Pf.Msg.kind(msg), 1), k1, h)
    case S.Idle{}:
      Us.none_newer(Up.N4.stamp(msg))
    case S.Waiting{S.Setup{}, request, seq, resent}:
      Us.none_newer(Up.N4.stamp(msg))
    case S.Paused{}:
      Us.none_newer(Up.N4.stamp(msg))

def Us.alive_seq(+st: S.State, +msg: Pf.Msg, +known: Maybe<&2, U32>, +sq: Bool, +h: {Bool.and(Up.N4.newer(known, Up.N4.stamp(msg)), sq) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.alive_seq(st, u => Gsm.Gsm.lost(st), known, Up.N4.stamp(msg), sq))) == True{} : Bool}:
  match sq:
    case True{}:
      Us.alive_idle(st, known, Up.N4.stamp(msg), Us.and_false_l(Up.N4.newer(known, Up.N4.stamp(msg)), True{}, {==}, h))
    case False{}:
      {==}

def Us.response_old(+st: S.State, +msg: Pf.Msg, +l: S.Link, +ek: {Pf.Msg.kind(msg) == 2 : U32}, +h: {Up.N4.ends(l, msg) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), l, msg))) == True{} : Bool}:
  match l:
    case S.Waiting{S.Heartbeat{+known}, request, +seq, resent}:
      Us.alive_seq(st, msg, known, U32.is_eq(seq, Pf.Msg.seq(msg)), (%ek : {Bool.and(Up.N4.newer(known, Up.N4.stamp(msg)), Bool.or(U32.is_eq(_, 1), Bool.and(U32.is_eq(_, 2), U32.is_eq(seq, Pf.Msg.seq(msg))))) == False{} : Bool}; h))
    case S.Up{known}:
      {==}
    case S.Idle{}:
      {==}
    case S.Waiting{S.Setup{}, request, seq, resent}:
      {==}
    case S.Paused{}:
      {==}

def Us.setup_ok(+st: S.State, +ok: Bool, +h: {ok == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.assoc_answer(st, u => Gsm.Gsm.outlived(st), ok))) == True{} : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({Us.idle(N.Out.tx(Up.N4.assoc_answer(st, u => Gsm.Gsm.outlived(st), True{}))) == True{} : Bool}, P.Refute.true_false(h))

def Us.setup_seq(+st: S.State, +msg: Pf.Msg, +sq: Bool, +h: {Bool.and(sq, Up.N4.accepted(Up.N4.cause(msg))) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.assoc_seq(st, u => Gsm.Gsm.outlived(st), msg, sq))) == True{} : Bool}:
  match sq:
    case True{}:
      Us.setup_ok(st, Up.N4.accepted(Up.N4.cause(msg)), h)
    case False{}:
      {==}

def Us.setup_old(+st: S.State, +msg: Pf.Msg, +l: S.Link, +ek: {Pf.Msg.kind(msg) == 6 : U32}, +h: {Up.N4.ends(l, msg) == False{} : Bool}) -> {Us.idle(N.Out.tx(Up.N4.assoc_for(st, u => Gsm.Gsm.outlived(st), l, msg))) == True{} : Bool}:
  match l:
    case S.Waiting{S.Setup{}, request, +seq, resent}:
      Us.setup_seq(st, msg, U32.is_eq(seq, Pf.Msg.seq(msg)), (%ek : {Bool.and(U32.is_eq(_, 6), Bool.and(U32.is_eq(seq, Pf.Msg.seq(msg)), Up.N4.accepted(Up.N4.cause(msg)))) == False{} : Bool}; h))
    case S.Waiting{S.Heartbeat{known}, request, seq, resent}:
      {==}
    case S.Up{known}:
      {==}
    case S.Idle{}:
      {==}
    case S.Paused{}:
      {==}

def Us.idle_kind(+st: S.State, +msg: Pf.Msg, +a: Bool, +ea: {U32.is_eq(Pf.Msg.kind(msg), 1) == a : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 2) == b : Bool}, +hk: {Bool.or(a, Bool.or(b, U32.is_eq(Pf.Msg.kind(msg), 6))) == True{} : Bool}, +h: {Up.N4.ends(S.N4.link(S.State.n4(st)), msg) == False{} : Bool}) -> {Us.idle(N.Out.tx(Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)))) == True{} : Bool}:
  match a b:
    case True{} _:
      +ek = P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 1, ea)
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.heartbeat_answer(st, u => Gsm.Gsm.lost(st), msg), Us.request(st, msg, ek)) : {Us.idle(N.Out.tx(_)) == True{} : Bool}; Us.asked_idle(st, Pf.Msg.seq(msg), Up.Link.stamp(S.N4.link(S.State.n4(st))), Up.N4.stamp(msg), Us.request_old(msg, S.N4.link(S.State.n4(st)), ek, h)))
    case False{} True{}:
      +ek = P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 2, eb)
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), S.N4.link(S.State.n4(st)), msg), Us.response(st, msg, ek)) : {Us.idle(N.Out.tx(_)) == True{} : Bool}; Us.response_old(st, msg, S.N4.link(S.State.n4(st)), ek, h))
    case False{} False{}:
      +ek = P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 6, hk)
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.assoc_for(st, u => Gsm.Gsm.outlived(st), S.N4.link(S.State.n4(st)), msg), Us.setup(st, msg, ek)) : {Us.idle(N.Out.tx(_)) == True{} : Bool}; Us.setup_old(st, msg, S.N4.link(S.State.n4(st)), ek, h))

def Us.idle_step(+st: S.State, +o: N.GOut(), +h: {Us.idle(N.Out.tx(o)) == True{} : Bool}) -> {S.State.sessions(K.Kernel.state(N.Step.of(st, o))) == S.State.sessions(st) : Tb.Table(S.Session)} & {S.State.ues(K.Kernel.state(N.Step.of(st, o))) == S.State.ues(st) : Tb.Table(S.Ue)}:
  ((%Equal.sym(S.State, K.Kernel.state(N.Step.of(st, o)), S.Tx.apply(N.Out.tx(o), st), Us.state(st, o)) : {S.State.sessions(_) == S.State.sessions(st) : Tb.Table(S.Session)}; Us.idle_sessions(N.Out.tx(o), st, h)), Equal.trans(Tb.Table(S.Ue), S.State.ues(K.Kernel.state(N.Step.of(st, o))), PT.Tk.ues(N.Out.tx(o), S.State.ues(st)), S.State.ues(st), PT.Tk.render(st, o), Us.idle_ues(N.Out.tx(o), S.State.ues(st), h)))

# The link moved.
def Us.link_set(+x: S.State, +l: S.Link) -> {S.N4.link(S.State.n4(S.Tx.apply(S.Aside{S.SetLink{l}}, x))) == l : S.Link}:
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, S.N4{recovery, link}}:
      {==}

def Us.first(+st: S.State, +msg: Pf.Msg, +request: B.Bytes(), +resent: U32, +v: U32, +ek: {Pf.Msg.kind(msg) == 2 : U32}, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Heartbeat{None{}}, request, Pf.Msg.seq(msg), resent} : S.Link}, +ev: {Up.N4.stamp(msg) == Some{v} : Maybe<&2, U32>}) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)))))) == S.Up{Some{v}} : S.Link}:
  %Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), S.N4.link(S.State.n4(st)), msg), Us.response(st, msg, ek)) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, _)))) == S.Up{Some{v}} : S.Link}
  %Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Heartbeat{None{}}, request, Pf.Msg.seq(msg), resent}, el) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.alive_for(st, u => Gsm.Gsm.lost(st), _, msg))))) == S.Up{Some{v}} : S.Link}
  %Equal.sym(Bool, U32.is_eq(Pf.Msg.seq(msg), Pf.Msg.seq(msg)), True{}, P.U32.is_eq_refl(Pf.Msg.seq(msg))) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.alive_seq(st, u => Gsm.Gsm.lost(st), None{}, Up.N4.stamp(msg), _))))) == S.Up{Some{v}} : S.Link}
  %Equal.sym(Maybe<&2, U32>, Up.N4.stamp(msg), Some{v}, ev) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.alive_as(st, u => Gsm.Gsm.lost(st), _, Up.N4.against(None{}, _)))))) == S.Up{Some{v}} : S.Link}
  Us.link_set(st, S.Up{Some{v}})

def Us.beat_link(+st: S.State, +msg: Pf.Msg, +c: Us.Case, +ek: {Pf.Msg.kind(msg) == 6 : U32}, +hk: Us.six(msg, c)) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Us.out(st, msg, c))))) == S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link}:
  match c:
    case SetUp{}:
      +l : S.Link = S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}
      +a = Gsm.Gsm.outlived(st)
      +b = N.Out.also(Up.N4.beat(st, None{}), [N.Note{F.Info{}, "PFCP: association with the UPF up"}])
      %Equal.sym(S.State, K.Kernel.state(N.Step.of(st, N.Out.join(a, b))), S.Tx.apply(N.Out.tx(N.Out.join(a, b)), st), Us.state(st, N.Out.join(a, b))) : {S.N4.link(S.State.n4(_)) == l : S.Link}
      %Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : {S.N4.link(S.State.n4(S.Tx.apply(_, st))) == l : S.Link}
      Us.link_set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, S.Tx.apply(N.Out.tx(a), st)), l)
    case Asked{}:
      Empty.absurd({S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Us.out(st, msg, Asked{}))))) == S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link}, P.Refute.true_false((%ek : {U32.is_eq(_, 6) == False{} : Bool}; hk)))
    case Answered{}:
      Empty.absurd({S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Us.out(st, msg, Answered{}))))) == S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link}, P.Refute.true_false((%ek : {U32.is_eq(_, 6) == False{} : Bool}; hk)))

def Us.beat_of(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 6 : U32}, i: Us.Is(st, msg)) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)))))) == S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link}:
  match i:
    case (+c, (+e, +hk)):
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Us.out(st, msg, c), e) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, _)))) == S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link}; Us.beat_link(st, msg, c, ek, hk))

def L.smf.upf.heartbeat_keeps(st, entropy, len, bytes, msg, rest, request, resent, v, t, em):
  +r = Us.read(st, entropy, len, bytes, msg, rest, em)
  ((+hk => +h => (%r : {S.State.sessions(K.Kernel.state(_)) == S.State.sessions(st) : Tb.Table(S.Session)} & {S.State.ues(K.Kernel.state(_)) == S.State.ues(st) : Tb.Table(S.Ue)}; Us.idle_step(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Us.idle_kind(st, msg, U32.is_eq(Pf.Msg.kind(msg), 1), {==}, U32.is_eq(Pf.Msg.kind(msg), 2), {==}, hk, h)))), ((+ek => +el => +ev => (%r : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Up{Some{v}} : S.Link}; Us.first(st, msg, request, resent, v, ek, el, ev))), ((+ek => +h => (%r : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link}; Us.beat_of(st, msg, ek, Us.is(st, msg, S.N4.link(S.State.n4(st)), {==}, h)))), (+ef => +ev => (%Equal.sym(Maybe<&2, T.Tlv>, T.Tlvs.find(96, Pf.Msg.ies(msg)), Some{t}, ef) : {Up.N4.word_of(_) == Some{v} : Maybe<&2, U32>}; (%Equal.sym(Result<&2, &2, B.Err, U32>, Pf.Word.read(T.Tlv.body(t)), Done{v}, ev) : {Up.N4.value_of(_) == Some{v} : Maybe<&2, U32>}; {==}))))))
