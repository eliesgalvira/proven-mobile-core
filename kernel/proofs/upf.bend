import Base
import ../bytes.bend as B
import ../tlv.bend as T
import ../pfcp.bend as Pf
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../nas/security.bend as Sec
import ../nas/sm.bend as Sm
import ../ngap/gen/types.bend as G
import ../ausf.bend as Au
import ../amf/ngap.bend as N
import ../amf/route.bend as R
import ../amf/handover.bend as Ho
import ../smf/n4.bend as Up
import ../smf/gsm.bend as Gsm
import ../LAWS.bend as L
import ./lib.bend as P
import ./gone.bend as PGn
import ./walk.bend as PW
import ./takeover.bend as PT
import ./liveness.bend as PL
import ./smf.bend as PSm
import ./owed.bend as POw
import ./aper.bend as PAp

# The N4 association (smf.upf.*)
# ------------------------------
def Us.read(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}) -> {N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1))) == K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) : N.Step()}:
  %Equal.sym(B.Read(Pf.Msg), Pf.Msg.read(bytes), Done{(msg, rest)}, em) : {N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1))) == N.Step.of(st, Gsm.Gsm.pfcp_msg(st, _)) : N.Step()}
  {==}

def Us.request(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 1 : U32}) -> {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Up.N4.asked_by(st, Pf.Msg.seq(msg), Up.N4.stamp(msg)) : N.GOut()}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), 1, ek) : {Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1)) == Up.N4.asked_by(st, Pf.Msg.seq(msg), Up.N4.stamp(msg)) : N.GOut()}; {==})

def Us.response(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 2 : U32}) -> {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg) : N.GOut()}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), 2, ek) : {Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1)) == Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg) : N.GOut()}; {==})

def Us.taken(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 6 : U32}) -> {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Up.N4.assoc_for(st, S.N4.link(S.State.n4(st)), msg) : N.GOut()}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), 6, ek) : {Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1)) == Up.N4.assoc_for(st, S.N4.link(S.State.n4(st)), msg) : N.GOut()}; {==})

# What its messages do: nothing but the link and the sequence numbers.
def Us.also(+a: N.GOut(), +n: List<&2, N.Act>, +ha: {PSm.Ex.still(N.Out.tx(a)) == True{} : Bool}) -> {PSm.Ex.still(N.Out.tx(N.Out.also(a, n))) == True{} : Bool}:
  match a:
    case (+ta, +aa):
      ha

def Us.start(+st: S.State) -> {PSm.Ex.still(N.Out.tx(Up.N4.start(st))) == True{} : Bool}:
  PSm.Ex.asked(st, S.State.pfcp_seq(st), 1, S.State.config(st))

def Us.restarted(+st: S.State) -> {PSm.Ex.still(N.Out.tx(Up.N4.restarted(st))) == True{} : Bool}:
  Us.also(Up.N4.start(st), [N.Note{F.Warn{}, "PFCP: the UPF restarted; association asked for again"}], Us.start(st))

def Us.cleared(+st: S.State, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>) -> {PSm.Ex.still(N.Out.tx(Up.N4.cleared(st, m))) == True{} : Bool}:
  match m:
    case None{}:
      {==}
    case Some{found}:
      {==}

def Us.answer_if(+st: S.State, +ok: Bool) -> {PSm.Ex.still(N.Out.tx(Up.N4.assoc_answer(st, ok))) == True{} : Bool}:
  match ok:
    case True{}:
      Us.cleared(st, S.Sessions.living(S.State.sessions(st)))
    case False{}:
      {==}

def Us.assoc_seq(+st: S.State, +msg: Pf.Msg, +ok: Bool) -> {PSm.Ex.still(N.Out.tx(Up.N4.assoc_seq(st, msg, ok))) == True{} : Bool}:
  match ok:
    case True{}:
      Us.answer_if(st, Up.N4.accepted(Up.N4.cause(msg)))
    case False{}:
      {==}

def Us.assoc_for(+st: S.State, +msg: Pf.Msg, +l: S.Link) -> {PSm.Ex.still(N.Out.tx(Up.N4.assoc_for(st, l, msg))) == True{} : Bool}:
  match l:
    case S.Idle{}:
      {==}
    case S.Waiting{S.Setup{}, request, +seq, resent}:
      Us.assoc_seq(st, msg, S.Seq.answers(Pf.Msg.seq(msg), seq))
    case S.Waiting{S.Heartbeat{+known}, +request, +seq, +resent}:
      {==}
    case S.Waiting{S.Probe{+stamp}, +request, +seq, +resent}:
      {==}
    case S.Paused{}:
      {==}
    case S.Clearing{}:
      {==}
    case S.Up{+known}:
      {==}

def Us.probe_with(+st: S.State, +v: U32, +cfg: Maybe<&2, S.Cfg>) -> {PSm.Ex.still(N.Out.tx(Up.N4.probe_with(st, v, cfg))) == True{} : Bool}:
  match cfg:
    case None{}:
      {==}
    case Some{c}:
      {==}

def Us.alive_ok(+st: S.State, +known: Maybe<&2, U32>, +v: U32) -> {PSm.Ex.still(N.Out.tx(Up.N4.alive_ok(st, known, v))) == True{} : Bool}:
  match known:
    case None{}:
      {==}
    case Some{h}:
      Us.probe_with(st, v, S.State.config(st))

def Us.alive_as(+st: S.State, +known: Maybe<&2, U32>, +v: U32, +c: Cmp) -> {PSm.Ex.still(N.Out.tx(Up.N4.alive_as(st, known, v, c))) == True{} : Bool}:
  match c:
    case EQ{}:
      Us.alive_ok(st, known, v)
    case GT{}:
      Us.restarted(st)
    case LT{}:
      {==}

def Us.alive_stamp(+st: S.State, +known: Maybe<&2, U32>, +stamp: Maybe<&2, U32>) -> {PSm.Ex.still(N.Out.tx(Up.N4.alive_stamp(st, known, stamp))) == True{} : Bool}:
  match stamp:
    case None{}:
      {==}
    case Some{+v}:
      Us.alive_as(st, known, v, Up.N4.stamp_cmp(known, v))

def Us.alive_seq(+st: S.State, +known: Maybe<&2, U32>, +stamp: Maybe<&2, U32>, +ok: Bool) -> {PSm.Ex.still(N.Out.tx(Up.N4.alive_seq(st, known, stamp, ok))) == True{} : Bool}:
  match ok:
    case True{}:
      Us.alive_stamp(st, known, stamp)
    case False{}:
      {==}

def Us.alive_for(+st: S.State, +msg: Pf.Msg, +l: S.Link) -> {PSm.Ex.still(N.Out.tx(Up.N4.alive_for(st, l, msg))) == True{} : Bool}:
  match l:
    case S.Idle{}:
      {==}
    case S.Waiting{S.Setup{}, request, +seq, resent}:
      {==}
    case S.Waiting{S.Heartbeat{+known}, +request, +seq, +resent}:
      Us.alive_seq(st, known, Up.N4.stamp(msg), S.Seq.answers(Pf.Msg.seq(msg), seq))
    case S.Waiting{S.Probe{+stamp}, +request, +seq, +resent}:
      {==}
    case S.Paused{}:
      {==}
    case S.Clearing{}:
      {==}
    case S.Up{+known}:
      {==}

def Us.asked_as(+st: S.State, +seq: U32, +c: Cmp) -> {PSm.Ex.still(N.Out.tx(Up.N4.asked_as(st, seq, c))) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Us.asked_by(+st: S.State, +seq: U32, +stamp: Maybe<&2, U32>) -> {PSm.Ex.still(N.Out.tx(Up.N4.asked_by(st, seq, stamp))) == True{} : Bool}:
  match stamp:
    case None{}:
      {==}
    case Some{+v}:
      Us.asked_as(st, seq, Up.N4.stamp_cmp(Up.Link.stamp(S.N4.link(S.State.n4(st))), v))

def Us.keeps(+st: S.State, +o: N.GOut(), +h: {PSm.Ex.still(N.Out.tx(o)) == True{} : Bool}) -> {S.State.sessions(K.Kernel.state(N.Step.of(st, o))) == S.State.sessions(st) : Tb.Table(S.Session)} & {S.State.ues(K.Kernel.state(N.Step.of(st, o))) == S.State.ues(st) : Tb.Table(S.Ue)}:
  match o:
    case (+tx, +acts):
      (PSm.Ex.sessions(tx, st, h), PSm.Ex.ues(tx, st, h))

def Us.probe_other_still(+stamp: U32, +cause: Maybe<&2, U32>) -> {PSm.Ex.still(N.Out.tx(Up.N4.probe_other(stamp, cause))) == True{} : Bool}:
  match cause:
    case None{}:
      {==}
    case Some{+c}:
      {==}

def Us.probe_refused_still(+st: S.State, +stamp: U32, +cause: Maybe<&2, U32>, +gone: Bool) -> {PSm.Ex.still(N.Out.tx(Up.N4.probe_refused(st, stamp, cause, gone))) == True{} : Bool}:
  match gone:
    case True{}:
      Us.also(Up.N4.start(st), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}], Us.start(st))
    case False{}:
      Us.probe_other_still(stamp, cause)

def Us.probe_answer_still(+st: S.State, +stamp: U32, +cause: Maybe<&2, U32>, +ok: Bool) -> {PSm.Ex.still(N.Out.tx(Up.N4.probe_answer(st, stamp, cause, ok))) == True{} : Bool}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Us.probe_refused_still(st, stamp, cause, Up.N4.none_there(cause))

def Us.probe_seq_still(+st: S.State, +stamp: U32, +msg: Pf.Msg, +ok: Bool) -> {PSm.Ex.still(N.Out.tx(Up.N4.probe_seq(st, stamp, msg, ok))) == True{} : Bool}:
  match ok:
    case True{}:
      Us.probe_answer_still(st, stamp, Up.N4.cause(msg), Up.N4.accepted(Up.N4.cause(msg)))
    case False{}:
      {==}

def Us.probe_for_still(+st: S.State, +msg: Pf.Msg, +l: S.Link) -> {PSm.Ex.still(N.Out.tx(Up.N4.probe_for(st, l, msg))) == True{} : Bool}:
  match l:
    case S.Idle{}:
      {==}
    case S.Waiting{S.Setup{}, request, +seq, resent}:
      {==}
    case S.Waiting{S.Heartbeat{+known}, +request, +seq, +resent}:
      {==}
    case S.Waiting{S.Probe{+stamp}, +request, +seq, +resent}:
      Us.probe_seq_still(st, stamp, msg, S.Seq.answers(Pf.Msg.seq(msg), seq))
    case S.Paused{}:
      {==}
    case S.Clearing{}:
      {==}
    case S.Up{+known}:
      {==}

def Us.probed_out(+st: S.State, +msg: Pf.Msg, +ek: {Pf.Msg.kind(msg) == 8 : U32}) -> {Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)) == Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg) : N.GOut()}:
  (%Equal.sym(U32, Pf.Msg.kind(msg), 8, ek) : {Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1)) == Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg) : N.GOut()}; {==})

def Us.kind_if(+st: S.State, +msg: Pf.Msg, +a: Bool, +ea: {U32.is_eq(Pf.Msg.kind(msg), 1) == a : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 2) == b : Bool}, +c: Bool, +ec: {U32.is_eq(Pf.Msg.kind(msg), 6) == c : Bool}, +h: {Bool.or(a, Bool.or(b, Bool.or(c, U32.is_eq(Pf.Msg.kind(msg), 8)))) == True{} : Bool}) -> {PSm.Ex.still(N.Out.tx(Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)))) == True{} : Bool}:
  match a b c:
    case True{} _ _:
      +e = P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 1, ea)
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.asked_by(st, Pf.Msg.seq(msg), Up.N4.stamp(msg)), Us.request(st, msg, e)) : {PSm.Ex.still(N.Out.tx(_)) == True{} : Bool}; Us.asked_by(st, Pf.Msg.seq(msg), Up.N4.stamp(msg)))
    case False{} True{} _:
      +e = P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 2, eb)
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg), Us.response(st, msg, e)) : {PSm.Ex.still(N.Out.tx(_)) == True{} : Bool}; Us.alive_for(st, msg, S.N4.link(S.State.n4(st))))
    case False{} False{} True{}:
      +e = P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 6, ec)
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.assoc_for(st, S.N4.link(S.State.n4(st)), msg), Us.taken(st, msg, e)) : {PSm.Ex.still(N.Out.tx(_)) == True{} : Bool}; Us.assoc_for(st, msg, S.N4.link(S.State.n4(st))))
    case False{} False{} False{}:
      +e = P.U32.eq_of_is_eq(Pf.Msg.kind(msg), 8, h)
      (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg), Us.probed_out(st, msg, e)) : {PSm.Ex.still(N.Out.tx(_)) == True{} : Bool}; Us.probe_for_still(st, msg, S.N4.link(S.State.n4(st))))

def L.smf.upf.node_keeps(st, entropy, len, bytes, msg, rest, em, ek):
  (%Us.read(st, entropy, len, bytes, msg, rest, em) : {S.State.sessions(K.Kernel.state(_)) == S.State.sessions(st) : Tb.Table(S.Session)} & {S.State.ues(K.Kernel.state(_)) == S.State.ues(st) : Tb.Table(S.Ue)}; Us.keeps(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Us.kind_if(st, msg, U32.is_eq(Pf.Msg.kind(msg), 1), {==}, U32.is_eq(Pf.Msg.kind(msg), 2), {==}, U32.is_eq(Pf.Msg.kind(msg), 6), {==}, ek)))

def Us.set(+x: S.State, +l: S.Link) -> {S.N4.link(S.State.n4(S.Tx.apply(S.Aside{S.SetLink{l}}, x))) == l : S.Link}:
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, S.N4{recovery, link}}:
      {==}

# A new request leaves its sequence number spent.
def Us.spent(+x: S.State, +l: S.Link) -> {S.State.pfcp_seq(S.Tx.apply(S.Aside{S.SetLink{l}}, S.Tx.apply(S.Aside{S.BumpSeq{1}}, x))) == U32.add(S.State.pfcp_seq(x), 1) : U32}:
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}

def Us.stamp(+msg: Pf.Msg, +t: T.Tlv, +v: U32, +et: {T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>}, +er: {Pf.Word.read(T.Tlv.body(t)) == Done{v} : Result<&2, &2, B.Err, U32>}) -> {Up.N4.stamp(msg) == Some{v} : Maybe<&2, U32>}:
  (%Equal.sym(Maybe<&2, T.Tlv>, T.Tlvs.find(96, Pf.Msg.ies(msg)), Some{t}, et) : {Up.N4.word_of(_) == Some{v} : Maybe<&2, U32>}; (%Equal.sym(Result<&2, &2, B.Err, U32>, Pf.Word.read(T.Tlv.body(t)), Done{v}, er) : {Up.N4.value_of(_) == Some{v} : Maybe<&2, U32>}; {==}))

def Us.unstamped(+msg: Pf.Msg, +et: {T.Tlvs.find(96, Pf.Msg.ies(msg)) == None{} : Maybe<&2, T.Tlv>}) -> {Up.N4.stamp(msg) == None{} : Maybe<&2, U32>}:
  (%Equal.sym(Maybe<&2, T.Tlv>, T.Tlvs.find(96, Pf.Msg.ies(msg)), None{}, et) : {Up.N4.word_of(_) == None{} : Maybe<&2, U32>}; {==})

# The step of a Heartbeat Request.
def Us.asks(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 1 : U32}, +m: Maybe<&2, U32>, +es: {Up.N4.stamp(msg) == m : Maybe<&2, U32>}) -> {K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), m)) : N.Step()}:
  (%Us.read(st, entropy, len, bytes, msg, rest, em) : {_ == N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), m)) : N.Step()}; (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.asked_by(st, Pf.Msg.seq(msg), Up.N4.stamp(msg)), Us.request(st, msg, ek)) : {N.Step.of(st, _) == N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), m)) : N.Step()}; (%Equal.sym(Maybe<&2, U32>, Up.N4.stamp(msg), m, es) : {N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), _)) == N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), m)) : N.Step()}; {==})))

# The step of a Heartbeat Request with stamp v where the stamp known is m.
def Us.heard_as(+st: S.State, +msg: Pf.Msg, +v: U32, +m: Maybe<&2, U32>, +c: Cmp, +x: N.Step(), +el: {Up.Link.stamp(S.N4.link(S.State.n4(st))) == m : Maybe<&2, U32>}, +ec: {Up.N4.stamp_cmp(m, v) == c : Cmp}, +ex: {N.Step.of(st, Up.N4.asked_as(st, Pf.Msg.seq(msg), c)) == x : N.Step()}) -> {N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})) == x : N.Step()}:
  (%Equal.sym(Maybe<&2, U32>, Up.Link.stamp(S.N4.link(S.State.n4(st))), m, el) : {N.Step.of(st, Up.N4.asked_as(st, Pf.Msg.seq(msg), Up.N4.stamp_cmp(_, v))) == x : N.Step()}; (%Equal.sym(Cmp, Up.N4.stamp_cmp(m, v), c, ec) : {N.Step.of(st, Up.N4.asked_as(st, Pf.Msg.seq(msg), _)) == x : N.Step()}; ex))

def Us.stamp_at(+l: S.Link, +l0: S.Link, +el: {l == l0 : S.Link}) -> {Up.Link.stamp(l) == Up.Link.stamp(l0) : Maybe<&2, U32>}:
  Equal.cong(S.Link, Maybe<&2, U32>, x => Up.Link.stamp(x), l, l0, el)

def Us.stamp_known(+l: S.Link, +h: U32, +request: B.Bytes(), +q: U32, +resent: U32, e: Either<&2, &2, {l == S.Up{h} : S.Link}, Either<&2, &2, {l == S.Waiting{S.Heartbeat{Some{h}}, request, q, resent} : S.Link}, {l == S.Waiting{S.Probe{h}, request, q, resent} : S.Link}>>) -> {Up.Link.stamp(l) == Some{h} : Maybe<&2, U32>}:
  match e:
    case Inl{+el}:
      Us.stamp_at(l, S.Up{h}, el)
    case Inr{Inl{+el}}:
      Us.stamp_at(l, S.Waiting{S.Heartbeat{Some{h}}, request, q, resent}, el)
    case Inr{Inr{+el}}:
      Us.stamp_at(l, S.Waiting{S.Probe{h}, request, q, resent}, el)

def Us.unread(+msg: Pf.Msg, +t: T.Tlv, +bad: B.Err, +et: {T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>}, +er: {Pf.Word.read(T.Tlv.body(t)) == Fail{bad} : Result<&2, &2, B.Err, U32>}) -> {Up.N4.stamp(msg) == None{} : Maybe<&2, U32>}:
  (%Equal.sym(Maybe<&2, T.Tlv>, T.Tlvs.find(96, Pf.Msg.ies(msg)), Some{t}, et) : {Up.N4.word_of(_) == None{} : Maybe<&2, U32>}; (%Equal.sym(Result<&2, &2, B.Err, U32>, Pf.Word.read(T.Tlv.body(t)), Fail{bad}, er) : {Up.N4.value_of(_) == None{} : Maybe<&2, U32>}; {==}))

def L.smf.upf.heartbeat_heard(st, entropy, len, bytes, msg, rest, t, bad, v, h, request, q, resent, em, ek):
  (+et => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), None{})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, None{}, Us.unstamped(msg, et))) : {_ == (st, [N.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : N.Step()}; {==}),
   +et => +er => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), None{})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, None{}, Us.unread(msg, t, bad, et, er))) : {_ == (st, [N.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : N.Step()}; {==}),
   +et => +er => (
    el => +ec => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : N.Step()}; Us.heard_as(st, msg, v, Some{h}, LT{}, (st, [N.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]), Us.stamp_known(S.N4.link(S.State.n4(st)), h, request, q, resent, el), ec, {==})),
    el => +ec => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]) : N.Step()}; Us.heard_as(st, msg, v, Some{h}, EQ{}, (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]), Us.stamp_known(S.N4.link(S.State.n4(st)), h, request, q, resent, el), ec, {==})),
    el => +ec => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]) : N.Step()}; Us.heard_as(st, msg, v, Some{h}, GT{}, (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]), Us.stamp_known(S.N4.link(S.State.n4(st)), h, request, q, resent, el), ec, {==})),
    +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]) : N.Step()}; Us.heard_as(st, msg, v, None{}, EQ{}, (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]), Us.stamp_at(S.N4.link(S.State.n4(st)), S.Waiting{S.Heartbeat{None{}}, request, q, resent}, el), {==}, {==})),
    +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]) : N.Step()}; Us.heard_as(st, msg, v, None{}, EQ{}, (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]), Us.stamp_at(S.N4.link(S.State.n4(st)), S.Waiting{S.Setup{}, request, q, resent}, el), {==}, {==})),
    +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]) : N.Step()}; Us.heard_as(st, msg, v, None{}, EQ{}, (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]), Us.stamp_at(S.N4.link(S.State.n4(st)), S.Clearing{}, el), {==}, {==})),
    +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]) : N.Step()}; Us.heard_as(st, msg, v, None{}, EQ{}, (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]), Us.stamp_at(S.N4.link(S.State.n4(st)), S.Idle{}, el), {==}, {==})),
    +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.asked_by(st, Pf.Msg.seq(msg), Some{v})), Us.asks(st, entropy, len, bytes, msg, rest, em, ek, Some{v}, Us.stamp(msg, t, v, et, er))) : {_ == (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]) : N.Step()}; Us.heard_as(st, msg, v, None{}, EQ{}, (st, [N.Pfcp{None{}, Up.N4.heartbeat(2, S.N4.recovery(S.State.n4(st)), Pf.Msg.seq(msg))}]), Us.stamp_at(S.N4.link(S.State.n4(st)), S.Paused{}, el), {==}, {==}))))

def Us.answers(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 2 : U32}) -> {K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) : N.Step()}:
  (%Us.read(st, entropy, len, bytes, msg, rest, em) : {_ == N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) : N.Step()}; (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg), Us.response(st, msg, ek)) : {N.Step.of(st, _) == N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) : N.Step()}; {==}))

def Us.answered_other(+st: S.State, +msg: Pf.Msg, +known: Maybe<&2, U32>, +request: B.Bytes(), +q: U32, +resent: U32, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Heartbeat{known}, request, q, resent} : S.Link}, +eq: {S.Seq.answers(Pf.Msg.seq(msg), q) == False{} : Bool}) -> {N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) == (st, []) : N.Step()}:
  (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Heartbeat{known}, request, q, resent}, el) : {N.Step.of(st, Up.N4.alive_for(st, _, msg)) == (st, []) : N.Step()}; (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), False{}, eq) : {N.Step.of(st, Up.N4.alive_seq(st, known, Up.N4.stamp(msg), _)) == (st, []) : N.Step()}; {==}))

def Us.answered_up(+st: S.State, +msg: Pf.Msg, +h: U32, +el: {S.N4.link(S.State.n4(st)) == S.Up{h} : S.Link}) -> {N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) == (st, []) : N.Step()}:
  (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Up{h}, el) : {N.Step.of(st, Up.N4.alive_for(st, _, msg)) == (st, []) : N.Step()}; {==})

def Us.answered_clearing(+st: S.State, +msg: Pf.Msg, +el: {S.N4.link(S.State.n4(st)) == S.Clearing{} : S.Link}) -> {N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) == (st, []) : N.Step()}:
  (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Clearing{}, el) : {N.Step.of(st, Up.N4.alive_for(st, _, msg)) == (st, []) : N.Step()}; {==})

def Us.answered_setup(+st: S.State, +msg: Pf.Msg, +request: B.Bytes(), +q: U32, +resent: U32, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Setup{}, request, q, resent} : S.Link}) -> {N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) == (st, []) : N.Step()}:
  (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Setup{}, request, q, resent}, el) : {N.Step.of(st, Up.N4.alive_for(st, _, msg)) == (st, []) : N.Step()}; {==})

def Us.answered_probe(+st: S.State, +msg: Pf.Msg, +h: U32, +request: B.Bytes(), +q: U32, +resent: U32, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Probe{h}, request, q, resent} : S.Link}) -> {N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) == (st, []) : N.Step()}:
  (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Probe{h}, request, q, resent}, el) : {N.Step.of(st, Up.N4.alive_for(st, _, msg)) == (st, []) : N.Step()}; {==})

def Us.same_seq(+n: U32, +q: U32, +eq: {U32.and(16777215, q) == n : U32}) -> {S.Seq.answers(n, q) == True{} : Bool}:
  (%Equal.sym(U32, U32.and(16777215, q), n, eq) : {U32.is_eq(_, n) == True{} : Bool}; P.U32.is_eq_refl(n))

def Us.answered_at(+st: S.State, +msg: Pf.Msg, +known: Maybe<&2, U32>, +request: B.Bytes(), +q: U32, +resent: U32, +t: T.Tlv, +v: U32, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Heartbeat{known}, request, q, resent} : S.Link}, +eq: {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32}, +et: {T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>}, +er: {Pf.Word.read(T.Tlv.body(t)) == Done{v} : Result<&2, &2, B.Err, U32>}, +c: Cmp, +ec: {Up.N4.stamp_cmp(known, v) == c : Cmp}) -> {N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)) == N.Step.of(st, Up.N4.alive_as(st, known, v, c)) : N.Step()}:
  +T = N.Step.of(st, Up.N4.alive_as(st, known, v, c))
  (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Heartbeat{known}, request, q, resent}, el) : {N.Step.of(st, Up.N4.alive_for(st, _, msg)) == T : N.Step()}; (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), True{}, Us.same_seq(Pf.Msg.seq(msg), q, eq)) : {N.Step.of(st, Up.N4.alive_seq(st, known, Up.N4.stamp(msg), _)) == T : N.Step()}; (%Equal.sym(Maybe<&2, U32>, Up.N4.stamp(msg), Some{v}, Us.stamp(msg, t, v, et, er)) : {N.Step.of(st, Up.N4.alive_stamp(st, known, _)) == T : N.Step()}; (%Equal.sym(Cmp, Up.N4.stamp_cmp(known, v), c, ec) : {N.Step.of(st, Up.N4.alive_as(st, known, v, _)) == T : N.Step()}; {==}))))

# The answer to the Heartbeat Request outstanding with no stamp that reads.
def Us.answered_bare(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +known: Maybe<&2, U32>, +request: B.Bytes(), +q: U32, +resent: U32, +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 2 : U32}, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Heartbeat{known}, request, q, resent} : S.Link}, +eq: {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32}, +es: {Up.N4.stamp(msg) == None{} : Maybe<&2, U32>}) -> {K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == (st, [N.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : N.Step()}:
  +T : N.Step() = (st, [N.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}])
  (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), Us.answers(st, entropy, len, bytes, msg, rest, em, ek)) : {_ == T : N.Step()}; (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Heartbeat{known}, request, q, resent}, el) : {N.Step.of(st, Up.N4.alive_for(st, _, msg)) == T : N.Step()}; (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), True{}, Us.same_seq(Pf.Msg.seq(msg), q, eq)) : {N.Step.of(st, Up.N4.alive_seq(st, known, Up.N4.stamp(msg), _)) == T : N.Step()}; (%Equal.sym(Maybe<&2, U32>, Up.N4.stamp(msg), None{}, es) : {N.Step.of(st, Up.N4.alive_stamp(st, known, _)) == T : N.Step()}; {==}))))

def Us.is_up(+st: S.State, +v: U32) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.alive_as(st, None{}, v, EQ{}))))) == S.Up{v} : S.Link} & {N.Acts.runs(0, Up.N4.heartbeat_ms(), K.Kernel.actions(N.Step.of(st, Up.N4.alive_as(st, None{}, v, EQ{})))) == True{} : Bool}:
  (Us.set(st, S.Up{v}), {==})

def Us.Probes(+st: S.State, +v: U32, +cfg: S.Cfg, +o: N.Step()) -> Type:
  {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Waiting{S.Probe{v}, Up.N4.assoc_update(cfg, S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link} & {K.Kernel.actions(o) == [N.Pfcp{None{}, Up.N4.assoc_update(cfg, S.State.pfcp_seq(st))}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}] : List<&2, N.Act>} & {S.State.pfcp_seq(K.Kernel.state(o)) == U32.add(S.State.pfcp_seq(st), 1) : U32}

def Us.is_probed(+st: S.State, +h: U32, +v: U32, +cfg: S.Cfg, +eg: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}) -> Us.Probes(st, v, cfg, N.Step.of(st, Up.N4.alive_as(st, Some{h}, v, EQ{}))):
  (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, eg) : Us.Probes(st, v, cfg, N.Step.of(st, Up.N4.probe_with(st, v, _))); (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Probe{v}, Up.N4.assoc_update(cfg, S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), ({==}, Us.spent(st, S.Waiting{S.Probe{v}, Up.N4.assoc_update(cfg, S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}))))

def Us.sends_more(+bs: B.Bytes(), +more: List<&2, N.Act>) -> {N.Acts.sends(bs, N.Pfcp{None{}, bs} <> more) == True{} : Bool}:
  P.Bool.or_l(B.bytes_eq(bs, bs), N.Acts.sends(bs, more), P.Bytes.eq_refl(bs))

def Us.Gone(+st: S.State, +cfg: S.Cfg, +o: N.Step()) -> Type:
  {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), K.Kernel.actions(o)) == True{} : Bool} & {S.State.pfcp_seq(K.Kernel.state(o)) == U32.add(S.State.pfcp_seq(st), 1) : U32}

def Us.is_gone(+st: S.State, +known: Maybe<&2, U32>, +v: U32, +cfg: S.Cfg, +eg: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}) -> Us.Gone(st, cfg, N.Step.of(st, Up.N4.alive_as(st, known, v, GT{}))):
  (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, eg) : Us.Gone(st, cfg, N.Step.of(st, N.Out.also(Up.N4.asked(st, S.State.pfcp_seq(st), 1, _), [N.Note{F.Warn{}, "PFCP: the UPF restarted; association asked for again"}]))); (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), (Us.sends_more(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Warn{}, "PFCP: the UPF restarted; association asked for again"}]), Us.spent(st, S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}))))

# What holds of the step of the answer to the Heartbeat Request outstanding.
def Us.answered(-Q: N.Step() -> Type, +st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +known: Maybe<&2, U32>, +t: T.Tlv, +v: U32, +request: B.Bytes(), +q: U32, +resent: U32, +c: Cmp, +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 2 : U32}, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Heartbeat{known}, request, q, resent} : S.Link}, +eq: {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32}, +et: {T.Tlvs.find(96, Pf.Msg.ies(msg)) == Some{t} : Maybe<&2, T.Tlv>}, +er: {Pf.Word.read(T.Tlv.body(t)) == Done{v} : Result<&2, &2, B.Err, U32>}, +ec: {Up.N4.stamp_cmp(known, v) == c : Cmp}, h: Q(N.Step.of(st, Up.N4.alive_as(st, known, v, c)))) -> Q(K.Kernel.step(st, F.PfcpData{len, bytes}, entropy)):
  (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), Us.answers(st, entropy, len, bytes, msg, rest, em, ek)) : Q(_); (%Equal.sym(N.Step(), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), N.Step.of(st, Up.N4.alive_as(st, known, v, c)), Us.answered_at(st, msg, known, request, q, resent, t, v, el, eq, et, er, c, ec)) : Q(_); h))

def L.smf.upf.heartbeat_answered(st, entropy, len, bytes, msg, rest, known, t, bad, v, h, request, q, resent, cfg, em, ek):
  (+el => +eq => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), Us.answers(st, entropy, len, bytes, msg, rest, em, ek)) : {_ == (st, []) : N.Step()}; Us.answered_other(st, msg, known, request, q, resent, el, eq)),
   +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), Us.answers(st, entropy, len, bytes, msg, rest, em, ek)) : {_ == (st, []) : N.Step()}; Us.answered_up(st, msg, h, el)),
   +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), Us.answers(st, entropy, len, bytes, msg, rest, em, ek)) : {_ == (st, []) : N.Step()}; Us.answered_clearing(st, msg, el)),
   +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), Us.answers(st, entropy, len, bytes, msg, rest, em, ek)) : {_ == (st, []) : N.Step()}; Us.answered_setup(st, msg, request, q, resent, el)),
   +el => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)), Us.answers(st, entropy, len, bytes, msg, rest, em, ek)) : {_ == (st, []) : N.Step()}; Us.answered_probe(st, msg, h, request, q, resent, el)),
   +el => +eq => +et => Us.answered_bare(st, entropy, len, bytes, msg, rest, known, request, q, resent, em, ek, el, eq, Us.unstamped(msg, et)),
   +el => +eq => +et => +er => Us.answered_bare(st, entropy, len, bytes, msg, rest, known, request, q, resent, em, ek, el, eq, Us.unread(msg, t, bad, et, er)),
   +eq => +et => +er => (
    +el => Us.answered(o => {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Up{v} : S.Link} & {N.Acts.runs(0, Up.N4.heartbeat_ms(), K.Kernel.actions(o)) == True{} : Bool}, st, entropy, len, bytes, msg, rest, None{}, t, v, request, q, resent, EQ{}, em, ek, el, eq, et, er, {==}, Us.is_up(st, v)),
    +el => +ec => +eg => Us.answered(o => Us.Probes(st, v, cfg, o), st, entropy, len, bytes, msg, rest, Some{h}, t, v, request, q, resent, EQ{}, em, ek, el, eq, et, er, ec, Us.is_probed(st, h, v, cfg, eg)),
    +el => +ec => Us.answered(o => {o == (st, [N.Note{F.Warn{}, "PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one"}]) : N.Step()}, st, entropy, len, bytes, msg, rest, Some{h}, t, v, request, q, resent, LT{}, em, ek, el, eq, et, er, ec, {==}),
    +el => +ec => +eg => Us.answered(o => Us.Gone(st, cfg, o), st, entropy, len, bytes, msg, rest, Some{h}, t, v, request, q, resent, GT{}, em, ek, el, eq, et, er, ec, Us.is_gone(st, Some{h}, v, cfg, eg))))

# The sessions of the last association stay to be given up
# ----------------------------------------------------------
def Us.lives_in(+k: U32, +t: S.Session, +more: Tb.Table(S.Session), +e: {S.Sessions.lives(k, more) == True{} : Bool}, +k0: U32) -> {S.Sessions.lives(k, (k0, t) <> more) == True{} : Bool}:
  P.Bool.or_r(Bool.and(U32.is_eq(k0, k), S.SPhase.live(S.Session.phase(t))), S.Sessions.lives(k, more), e)

def Us.within_cons(ss: Tb.Table(S.Session), +more: Tb.Table(S.Session), +k0: U32, +t0: S.Session, +e: {S.Sessions.within(ss, more) == True{} : Bool}) -> {S.Sessions.within(ss, (k0, t0) <> more) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +rest:
      +d = Bool.not(S.SPhase.live(S.Session.phase(t)))
      P.Bool.and_intro(Bool.or(d, S.Sessions.lives(k, (k0, t0) <> more)), S.Sessions.within(rest, (k0, t0) <> more), P.Bool.or_mono(d, S.Sessions.lives(k, more), S.Sessions.lives(k, (k0, t0) <> more), P.Bool.and_true_l(Bool.or(d, S.Sessions.lives(k, more)), S.Sessions.within(rest, more), e), h => Us.lives_in(k, t0, more, h, k0)), Us.within_cons(rest, more, k0, t0, P.Bool.and_true_r(Bool.or(d, S.Sessions.lives(k, more)), S.Sessions.within(rest, more), e)))

def Us.alive(+k: U32, +x: Bool, +y: Bool) -> {Bool.or(Bool.not(x), Bool.or(Bool.and(U32.is_eq(k, k), x), y)) == True{} : Bool}:
  match x:
    case True{}:
      (%Equal.sym(Bool, U32.is_eq(k, k), True{}, P.U32.is_eq_refl(k)) : {Bool.or(Bool.and(_, True{}), y) == True{} : Bool}; {==})
    case False{}:
      {==}

def Us.within_self(ss: Tb.Table(S.Session)) -> {S.Sessions.within(ss, ss) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +rest:
      +l = S.SPhase.live(S.Session.phase(t))
      P.Bool.and_intro(Bool.or(Bool.not(l), S.Sessions.lives(k, (k, t) <> rest)), S.Sessions.within(rest, (k, t) <> rest), Us.alive(k, l, S.Sessions.lives(k, rest)), Us.within_cons(rest, rest, k, t, Us.within_self(rest)))

def Us.within_sift(+v: S.SSieve, ss: Tb.Table(S.Session), +b: Tb.Table(S.Session), +e: {S.Sessions.within(ss, b) == True{} : Bool}) -> {S.Sessions.within(S.Sessions.sift(v, ss), b) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +rest:
      +d = Bool.or(Bool.not(S.SPhase.live(S.Session.phase(t))), S.Sessions.lives(k, b))
      +he = P.Bool.and_true_r(d, S.Sessions.within(rest, b), e)
      P.Keep.by(S.Session, tb => {S.Sessions.within(tb, b) == True{} : Bool}, k, t, S.Sessions.sift(v, rest), S.SSieve.keeps(v, k, t), e1 => h => P.Bool.and_intro(d, S.Sessions.within(S.Sessions.sift(v, rest), b), P.Bool.and_true_l(d, S.Sessions.within(rest, b), e), h), Us.within_sift(v, rest, b, he))

# A change in place makes none live that was not.
def Us.follows(+a: Bool, +l: Bool, +x: Bool, +h: {Bool.or(Bool.not(l), x) == True{} : Bool}, +c: {Bool.or(Bool.not(a), l) == True{} : Bool}) -> {Bool.or(Bool.not(a), x) == True{} : Bool}:
  match a l:
    case True{} True{}:
      h
    case True{} False{}:
      Empty.absurd({Bool.or(Bool.not(True{}), x) == True{} : Bool}, P.Refute.bool(c))
    case False{} _:
      {==}

def Us.changed(+t: S.Session, +v: S.SVar, +x: Bool, +b: Bool, +c: Bool, +ec: {S.SVar.follows(v, t) == c : Bool}, +h: {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(t))), x) == True{} : Bool}) -> {Bool.or(Bool.not(S.SPhase.live(S.Session.phase(S.Session.revar_if(t, v, Bool.and(b, c))))), x) == True{} : Bool}:
  match t b c:
    case S.Session{id, +var} True{} True{}:
      Us.follows(S.SPhase.live(S.SVar.phase(v)), S.SPhase.live(S.SVar.phase(var)), x, h, ec)
    case S.Session{id, var} True{} False{}:
      h
    case S.Session{id, var} False{} _:
      h

def Us.within_revar(+key: U32, +v: S.SVar, ss: Tb.Table(S.Session), +b: Tb.Table(S.Session), +e: {S.Sessions.within(ss, b) == True{} : Bool}) -> {S.Sessions.within(S.Sessions.revar(key, v, ss), b) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +rest:
      +d = Bool.or(Bool.not(S.SPhase.live(S.Session.phase(t))), S.Sessions.lives(k, b))
      +t2 = S.Session.revar_if(t, v, Bool.and(U32.is_eq(k, key), S.SVar.follows(v, t)))
      P.Bool.and_intro(Bool.or(Bool.not(S.SPhase.live(S.Session.phase(t2))), S.Sessions.lives(k, b)), S.Sessions.within(S.Sessions.revar(key, v, rest), b), Us.changed(t, v, S.Sessions.lives(k, b), U32.is_eq(k, key), S.SVar.follows(v, t), {==}, P.Bool.and_true_l(d, S.Sessions.within(rest, b), e)), Us.within_revar(key, v, rest, b, P.Bool.and_true_r(d, S.Sessions.within(rest, b), e)))

def Wi.pre(+st0: S.State) -> Bool:
  Bool.not(Up.N4.up(st0))

def Wi.inv(+st0: S.State, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session)) -> Bool:
  S.Sessions.within(ss, S.State.sessions(st0))

def Wi.tx_put(+st0: S.State, +ep: {Wi.pre(st0) == True{} : Bool}, +key: U32, +ue: S.Ue, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Wi.inv(st0, ues, ss) == True{} : Bool}, +h: {PL.Lv.homedw(st0, S.Put{key, ue}, ues) == True{} : Bool}) -> {Wi.inv(st0, S.Ues.put(key, ue, ues), S.Sessions.sift(S.SOwned{S.Ues.put(key, ue, ues)}, ss)) == True{} : Bool}:
  Us.within_sift(S.SOwned{S.Ues.put(key, ue, ues)}, ss, S.State.sessions(st0), e)

def Wi.tx_rephase(+st0: S.State, +ep: {Wi.pre(st0) == True{} : Bool}, +key: U32, +p: S.Phase, +sent: Maybe<&2, S.Sent>, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Wi.inv(st0, ues, ss) == True{} : Bool}, +h: {PL.Lv.homedw(st0, S.Rephase{key, p, sent}, ues) == True{} : Bool}) -> {Wi.inv(st0, S.Ues.rephase(key, p, sent, ues), ss) == True{} : Bool}:
  e

def Wi.tx_owe(+st0: S.State, +ep: {Wi.pre(st0) == True{} : Bool}, +key: U32, +psi: U32, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Wi.inv(st0, ues, ss) == True{} : Bool}) -> {Wi.inv(st0, S.Ues.owe(key, psi, ues), ss) == True{} : Bool}:
  e

def Wi.tx_del(+st0: S.State, +ep: {Wi.pre(st0) == True{} : Bool}, +key: U32, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Wi.inv(st0, ues, ss) == True{} : Bool}) -> {Wi.inv(st0, S.Ues.del(key, ues), S.Sessions.drop_ue(key, ss)) == True{} : Bool}:
  Us.within_sift(S.SOthers{key}, ss, S.State.sessions(st0), e)

def Wi.tx_put_session(+st0: S.State, +ep: {Wi.pre(st0) == True{} : Bool}, +key: U32, +s: S.Session, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Wi.inv(st0, ues, ss) == True{} : Bool}, +up: {Up.N4.up(st0) == True{} : Bool}, +h: {PL.Lv.puts(key, s, ues) == True{} : Bool}) -> {Wi.inv(st0, ues, S.Sessions.put(key, s, ss)) == True{} : Bool}:
  P.Bool.contra({Wi.inv(st0, ues, S.Sessions.put(key, s, ss)) == True{} : Bool}, Up.N4.up(st0), up, P.Bool.not_true(Up.N4.up(st0), ep))

def Wi.tx_revar(+st0: S.State, +ep: {Wi.pre(st0) == True{} : Bool}, +key: U32, +v: S.SVar, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Wi.inv(st0, ues, ss) == True{} : Bool}, +h: {PL.Lv.revar_ok(st0, v) == True{} : Bool}) -> {Wi.inv(st0, ues, S.Sessions.revar(key, v, ss)) == True{} : Bool}:
  Us.within_revar(key, v, ss, S.State.sessions(st0), e)

def Wi.tx_del_session(+st0: S.State, +ep: {Wi.pre(st0) == True{} : Bool}, +key: U32, +ues: Tb.Table(S.Ue), +ss: Tb.Table(S.Session), +e: {Wi.inv(st0, ues, ss) == True{} : Bool}) -> {Wi.inv(st0, ues, S.Sessions.del(key, ss)) == True{} : Bool}:
  Us.within_sift(S.SExcept{key}, ss, S.State.sessions(st0), e)

def Us.within_mark(+k: U32, +v: S.SVar, x: S.State, +b: Tb.Table(S.Session), +e: {S.Sessions.within(S.State.sessions(x), b) == True{} : Bool}) -> {S.Sessions.within(S.State.sessions(S.Tx.apply(S.Both{S.Aside{S.Revar{k, v}}, S.Aside{S.BumpSeq{1}}}, x)), b) == True{} : Bool}:
  match x:
    case S.State{config, subs, assocs, ues, +sessions, pfcp_seq, next_ue, n4}:
      Us.within_revar(k, v, sessions, b, e)

def Us.within_gone(+k: U32, x: S.State, +b: Tb.Table(S.Session), +e: {S.Sessions.within(S.State.sessions(x), b) == True{} : Bool}) -> {S.Sessions.within(S.State.sessions(S.Tx.apply(S.Aside{S.DelSession{k}}, x)), b) == True{} : Bool}:
  match x:
    case S.State{config, subs, assocs, ues, +sessions, pfcp_seq, next_ue, n4}:
      Us.within_sift(S.SExcept{k}, sessions, b, e)

def Us.within_del(+k: U32, +s: S.Session, +seq: U32, +more: Tb.Table(S.Session), +known: Bool, +x: S.State, +b: Tb.Table(S.Session), +e: {S.Sessions.within(S.State.sessions(x), b) == True{} : Bool}, ih: @+q:U32 -> @+y:S.State -> @+h:{S.Sessions.within(S.State.sessions(y), b) == True{} : Bool} -> {S.Sessions.within(S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.deletions(more, q)), y)), b) == True{} : Bool}) -> {S.Sessions.within(S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.delete_if(k, s, seq, q => Up.N4.deletions(more, q), known)), x)), b) == True{} : Bool}:
  match known:
    case True{}:
      +request = Up.N4.delete(S.Session.up_seid(s), seq)
      +v : S.SVar = S.SVar{S.Session.up_seid(s), seq, S.Deleting{S.Guard{0}, request}}
      +tx : S.Tx = S.Both{S.Aside{S.Revar{k, v}}, S.Aside{S.BumpSeq{1}}}
      +a : N.GOut() = (tx, [N.Pfcp{S.Session.tag(s), request}, N.TimerStart{None{}, k, Up.N4.t1_ms()}])
      +d = Up.N4.deletions(more, U32.add(seq, 1))
      (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, d)), S.Both{tx, N.Out.tx(d)}, PW.Out.tx_join(a, d)) : {S.Sessions.within(S.State.sessions(S.Tx.apply(_, x)), b) == True{} : Bool}; ih(U32.add(seq, 1), S.Tx.apply(tx, x), Us.within_mark(k, v, x, b, e)))
    case False{}:
      +a : N.GOut() = (S.Aside{S.DelSession{k}}, [])
      +d = Up.N4.deletions(more, seq)
      (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, d)), S.Both{S.Aside{S.DelSession{k}}, N.Out.tx(d)}, PW.Out.tx_join(a, d)) : {S.Sessions.within(S.State.sessions(S.Tx.apply(_, x)), b) == True{} : Bool}; ih(seq, S.Tx.apply(S.Aside{S.DelSession{k}}, x), Us.within_gone(k, x, b, e)))

# The deletions of rows change sessions in place and forget some.
def Us.within_dels(rows: Tb.Table(S.Session), +seq: U32, +x: S.State, +b: Tb.Table(S.Session), +e: {S.Sessions.within(S.State.sessions(x), b) == True{} : Bool}) -> {S.Sessions.within(S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.deletions(rows, seq)), x)), b) == True{} : Bool}:
  match rows:
    case Nil{}:
      e
    case (+k, +s) <> +more:
      Us.within_del(k, s, seq, more, S.Session.known(s), x, b, e, +q => +y => +h => Us.within_dels(more, q, y, b, h))

def Us.within_down(+st0: S.State, +a: U32, +s: S.State, +e: {Wi.inv(st0, S.State.ues(s), S.State.sessions(s)) == True{} : Bool}) -> {S.Sessions.within(S.State.sessions(K.Kernel.state(R.Route.drop(s, a))), S.State.sessions(st0)) == True{} : Bool}:
  match s:
    case S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +rows = S.Sessions.sift(S.SOrphan{S.Ues.drop_assoc(a, ues)}, sessions)
      +x : S.State = S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}
      Us.within_sift(S.SOwned{S.Ues.drop_assoc(a, ues)}, S.State.sessions(S.Tx.apply(N.Out.tx(Up.N4.deletions(rows, pfcp_seq)), x)), S.State.sessions(st0), Us.within_dels(rows, pfcp_seq, x, S.State.sessions(st0), e))

def Us.within_step(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +eu: {Up.N4.up(st) == False{} : Bool}) -> {S.Sessions.within(S.State.sessions(K.Kernel.state(K.Kernel.step(st, ev, entropy))), S.State.sessions(st)) == True{} : Bool}:
  PL.Inv.step(~Wi.inv, ~Wi.pre, ~Wi.tx_put, ~Wi.tx_rephase, ~Wi.tx_owe, ~Wi.tx_del, ~Wi.tx_put_session, ~Wi.tx_revar, ~Wi.tx_del_session, ~(+st0 => a => s => e1 => Us.within_down(st0, a, s, e1)), st, ev, entropy, P.Bool.not_false(Up.N4.up(st), eu), Us.within_self(S.State.sessions(st)))

def Us.and_false(b: Bool) -> {Bool.and(b, False{}) == False{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# No session belongs to a UE after a step that makes none, when none did before.
def Us.dead(+k: U32, ss: Tb.Table(S.Session), +e: {S.Sessions.dying(ss) == True{} : Bool}) -> {S.Sessions.lives(k, ss) == False{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k0, +t) <> +more:
      +l = S.SPhase.live(S.Session.phase(t))
      P.Bool.or_false(Bool.and(U32.is_eq(k0, k), l), S.Sessions.lives(k, more), (%Equal.sym(Bool, l, False{}, P.Bool.not_true(l, P.Bool.and_true_l(Bool.not(l), S.Sessions.dying(more), e))) : {Bool.and(U32.is_eq(k0, k), _) == False{} : Bool}; Us.and_false(U32.is_eq(k0, k))), Us.dead(k, more, P.Bool.and_true_r(Bool.not(l), S.Sessions.dying(more), e)))

def Us.dying_within(ss: Tb.Table(S.Session), +b: Tb.Table(S.Session), +e: {S.Sessions.dying(b) == True{} : Bool}, +h: {S.Sessions.within(ss, b) == True{} : Bool}) -> {S.Sessions.dying(ss) == True{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +more:
      +d = Bool.not(S.SPhase.live(S.Session.phase(t)))
      P.Bool.and_intro(d, S.Sessions.dying(more), P.Bool.or_true_l(d, S.Sessions.lives(k, b), Us.dead(k, b, e), P.Bool.and_true_l(Bool.or(d, S.Sessions.lives(k, b)), S.Sessions.within(more, b), h)), Us.dying_within(more, b, e, P.Bool.and_true_r(Bool.or(d, S.Sessions.lives(k, b)), S.Sessions.within(more, b), h)))

# The link up only when no session belonged to a UE
# --------------------------------------------------
def Lk.ok(+st0: S.State, +x: S.State) -> Bool:
  Bool.or(Bool.not(Up.N4.up(x)), S.Sessions.dying(S.State.sessions(st0)))

def Lk.down(+u: Bool, +x: Bool, +d: Bool, +e: {u == False{} : Bool}, +h: {Bool.or(Bool.not(x), Bool.or(u, d)) == True{} : Bool}) -> {Bool.or(Bool.not(x), d) == True{} : Bool}:
  match u:
    case True{}:
      Empty.absurd({Bool.or(Bool.not(x), d) == True{} : Bool}, P.Refute.bool(Equal.sym(Bool, True{}, False{}, e)))
    case False{}:
      h

def Lk.tx(+st0: S.State, +eu: {Up.N4.up(st0) == False{} : Bool}, +tx: S.Tx, +x: S.State, +ues: Tb.Table(S.Ue), +e: {Lk.ok(st0, x) == True{} : Bool}, +h: {PL.Lv.homedw(st0, tx, ues) == True{} : Bool}) -> {Lk.ok(st0, S.Tx.apply(tx, x)) == True{} : Bool}:
  match tx x:
    case S.Keep{} _:
      e
    case S.Put{key, ue} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Rephase{key, p, +sent} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Owe{key, psi} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Del{key} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Aside{S.SetLink{+l}} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, S.N4{recovery, link}}:
      Lk.down(Up.N4.up(st0), Up.Link.up(l), S.Sessions.dying(S.State.sessions(st0)), eu, h)
    case S.Aside{S.PutSession{k, s}} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Aside{S.Revar{k, v}} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Aside{S.DelSession{k}} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Aside{S.Subs{new}} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Aside{S.BumpUe{k}} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Aside{S.BumpSeq{n}} S.State{config, subs, assocs, us, sessions, pfcp_seq, next_ue, n4}:
      e
    case S.Both{+a, +b} _:
      Lk.tx(st0, eu, b, S.Tx.apply(a, x), PT.Tk.ues(a, ues), Lk.tx(st0, eu, a, x, ues, e, P.Bool.and_true_l(PL.Lv.homedw(st0, a, ues), PL.Lv.homedw(st0, b, PT.Tk.ues(a, ues)), h)), P.Bool.and_true_r(PL.Lv.homedw(st0, a, ues), PL.Lv.homedw(st0, b, PT.Tk.ues(a, ues)), h))

def Lk.out(+st: S.State, +eu: {Up.N4.up(st) == False{} : Bool}, +o: N.GOut(), +h: {PL.Lv.okw(st, o) == True{} : Bool}) -> {Lk.ok(st, K.Kernel.state(N.Step.of(st, o))) == True{} : Bool}:
  match o:
    case (+tx, +acts):
      Lk.tx(st, eu, tx, st, S.State.ues(st), P.Bool.or_l(Bool.not(Up.N4.up(st)), S.Sessions.dying(S.State.sessions(st)), P.Bool.not_false(Up.N4.up(st), eu)), P.Bool.and_true_r(PL.Lv.actsw(st, acts), PL.Lv.homedw(st, tx, S.State.ues(st)), h))

# The deletions touch no link.
def Lk.del(+k: U32, +s: S.Session, +seq: U32, +more: Tb.Table(S.Session), +known: Bool, +x: S.State, ih: @+q:U32 -> @+y:S.State -> {Up.N4.up(S.Tx.apply(N.Out.tx(Up.N4.deletions(more, q)), y)) == Up.N4.up(y) : Bool}) -> {Up.N4.up(S.Tx.apply(N.Out.tx(Up.N4.delete_if(k, s, seq, q => Up.N4.deletions(more, q), known)), x)) == Up.N4.up(x) : Bool}:
  match known x:
    case True{} S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +request = Up.N4.delete(S.Session.up_seid(s), seq)
      +tx : S.Tx = S.Both{S.Aside{S.Revar{k, S.SVar{S.Session.up_seid(s), seq, S.Deleting{S.Guard{0}, request}}}}, S.Aside{S.BumpSeq{1}}}
      +a : N.GOut() = (tx, [N.Pfcp{S.Session.tag(s), request}, N.TimerStart{None{}, k, Up.N4.t1_ms()}])
      +d = Up.N4.deletions(more, U32.add(seq, 1))
      +x0 : S.State = S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}
      (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, d)), S.Both{tx, N.Out.tx(d)}, PW.Out.tx_join(a, d)) : {Up.N4.up(S.Tx.apply(_, x0)) == Up.N4.up(x0) : Bool}; ih(U32.add(seq, 1), S.Tx.apply(tx, x0)))
    case False{} S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +a : N.GOut() = (S.Aside{S.DelSession{k}}, [])
      +d = Up.N4.deletions(more, seq)
      +x0 : S.State = S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}
      (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, d)), S.Both{S.Aside{S.DelSession{k}}, N.Out.tx(d)}, PW.Out.tx_join(a, d)) : {Up.N4.up(S.Tx.apply(_, x0)) == Up.N4.up(x0) : Bool}; ih(seq, S.Tx.apply(S.Aside{S.DelSession{k}}, x0)))

def Lk.dels(rows: Tb.Table(S.Session), +seq: U32, +x: S.State) -> {Up.N4.up(S.Tx.apply(N.Out.tx(Up.N4.deletions(rows, seq)), x)) == Up.N4.up(x) : Bool}:
  match rows:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      Lk.del(k, s, seq, more, S.Session.known(s), x, +q => +y => Lk.dels(more, q, y))

def Lk.drop(+st0: S.State, +a: U32, s: S.State, +e: {Lk.ok(st0, s) == True{} : Bool}) -> {Lk.ok(st0, K.Kernel.state(R.Route.drop(s, a))) == True{} : Bool}:
  match s:
    case S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +rows = S.Sessions.sift(S.SOrphan{S.Ues.drop_assoc(a, ues)}, sessions)
      +x : S.State = S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}
      (%Equal.sym(Bool, Up.N4.up(S.Tx.apply(N.Out.tx(Up.N4.deletions(rows, pfcp_seq)), x)), Up.N4.up(x), Lk.dels(rows, pfcp_seq, x)) : {Bool.or(Bool.not(_), S.Sessions.dying(S.State.sessions(st0))) == True{} : Bool}; e)

def Lk.reset(+st: S.State, +eu: {Up.N4.up(st) == False{} : Bool}, +a: U32) -> {Lk.ok(st, K.Kernel.state(R.Route.reset(st, a))) == True{} : Bool}:
  Lk.drop(st, a, K.Kernel.state(N.Step.of(st, Ho.Ho.down(st, a))), Lk.out(st, eu, Ho.Ho.down(st, a), PL.Lv.ok_w(st, Ho.Ho.down(st, a), PL.Lw.ho_down(st, a))))

def Lk.assocs(+st0: S.State, x: S.State, +as: Tb.Table(B.Bytes()), +e: {Lk.ok(st0, x) == True{} : Bool}) -> {Lk.ok(st0, S.State.with_assocs(x, as)) == True{} : Bool}:
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      e

def Lk.config(+st: S.State, +eu: {Up.N4.up(st) == False{} : Bool}, +tlvs: List<&2, T.Tlv>, +entropy: B.Bytes(), +ok: Bool) -> {Lk.ok(st, K.Kernel.state(K.Kernel.config(ok, st, tlvs, entropy))) == True{} : Bool}:
  match st ok:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4} True{}:
      {==}
    case S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4} False{}:
      P.Bool.or_l(Bool.not(Up.Link.up(S.N4.link(n4))), S.Sessions.dying(sessions), P.Bool.not_false(Up.Link.up(S.N4.link(n4)), eu))

def Lk.step(+st: S.State, +ev: F.Evt, +entropy: B.Bytes(), +eu: {Up.N4.up(st) == False{} : Bool}) -> {Lk.ok(st, K.Kernel.state(K.Kernel.step(st, ev, entropy))) == True{} : Bool}:
  +here = P.Bool.or_l(Bool.not(Up.N4.up(st)), S.Sessions.dying(S.State.sessions(st)), P.Bool.not_false(Up.N4.up(st), eu))
  PL.Lv.walk(o => {Lk.ok(st, K.Kernel.state(o)) == True{} : Bool}, st, ev, entropy, acts => h => cx => nr => here, +a => ns => +id => +ok => +acts => h => cx => er => Lk.assocs(st, K.Kernel.state(R.Route.reset(st, a)), S.Assocs.set(a, id, S.State.assocs(K.Kernel.state(R.Route.reset(st, a))), ok), Lk.reset(st, eu, a)), +tlvs => Lk.config(st, eu, tlvs, entropy, S.Cfg.complete(tlvs)), +a => Lk.reset(st, eu, a), +o => h => Lk.out(st, eu, o, h))

def Lk.lost(+x: Bool, +d0: Bool, +d: Bool, +h: {Bool.or(x, d0) == True{} : Bool}, f: {d0 == True{} : Bool} -> {d == True{} : Bool}) -> {Bool.or(x, d) == True{} : Bool}:
  P.Bool.or_mono(x, d0, d, h, f)

def L.smf.upf.lost_until_turn(st, ev, entropy, k, eu):
  +r = K.Kernel.step(st, ev, entropy)
  (Us.within_step(st, ev, entropy, eu), (Lk.lost(Bool.not(Up.N4.up(K.Kernel.state(r))), S.Sessions.dying(S.State.sessions(st)), S.Sessions.dying(S.State.sessions(K.Kernel.state(r))), Lk.step(st, ev, entropy, eu), +e => Us.dying_within(S.State.sessions(K.Kernel.state(r)), S.State.sessions(st), e, Us.within_step(st, ev, entropy, eu))), (%Equal.sym(Bool, Up.N4.up(st), False{}, eu) : {Gsm.Gsm.usable_if(S.Sessions.of_ue(k, S.State.sessions(st)), _) == [] : Tb.Table(S.Session)}; {==})))

# An association set up
# ---------------------
def Us.Beats(+st: S.State, +o: N.Step()) -> Type:
  {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0} : S.Link} & {K.Kernel.actions(o) == [N.Pfcp{None{}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st))}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Info{}, "PFCP: association with the UPF up"}] : List<&2, N.Act>} & {S.State.pfcp_seq(K.Kernel.state(o)) == U32.add(S.State.pfcp_seq(st), 1) : U32}

def Us.is_clear(+st: S.State) -> Us.Beats(st, N.Step.of(st, Up.N4.cleared(st, None{}))):
  (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), ({==}, Us.spent(st, S.Waiting{S.Heartbeat{None{}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0})))

def Us.takes(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +request: B.Bytes(), +q: U32, +resent: U32, +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 6 : U32}, +ec: {Up.N4.accepted(Up.N4.cause(msg)) == True{} : Bool}, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Setup{}, request, q, resent} : S.Link}, +eq: {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32}) -> {K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))) : N.Step()}:
  (%Us.read(st, entropy, len, bytes, msg, rest, em) : {_ == N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))) : N.Step()}; (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.assoc_for(st, S.N4.link(S.State.n4(st)), msg), Us.taken(st, msg, ek)) : {N.Step.of(st, _) == N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))) : N.Step()}; (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Setup{}, request, q, resent}, el) : {N.Step.of(st, Up.N4.assoc_for(st, _, msg)) == N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))) : N.Step()}; (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), True{}, Us.same_seq(Pf.Msg.seq(msg), q, eq)) : {N.Step.of(st, Up.N4.assoc_seq(st, msg, _)) == N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))) : N.Step()}; (%Equal.sym(Bool, Up.N4.accepted(Up.N4.cause(msg)), True{}, ec) : {N.Step.of(st, Up.N4.assoc_answer(st, _)) == N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))) : N.Step()}; {==})))))

def L.smf.upf.association_taken(st, entropy, len, bytes, msg, rest, request, q, resent, found, em, ek, ec, el, eq):
  (+en => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))), Us.takes(st, entropy, len, bytes, msg, rest, request, q, resent, em, ek, ec, el, eq)) : Us.Beats(st, _); (%Equal.sym(Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, S.Sessions.living(S.State.sessions(st)), None{}, en) : Us.Beats(st, N.Step.of(st, Up.N4.cleared(st, _))); Us.is_clear(st))), +en => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.cleared(st, S.Sessions.living(S.State.sessions(st)))), Us.takes(st, entropy, len, bytes, msg, rest, request, q, resent, em, ek, ec, el, eq)) : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Clearing{} : S.Link} & {K.Kernel.actions(_) == [N.TimerStart{None{}, 0, 2}] : List<&2, N.Act>}; (%Equal.sym(Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, S.Sessions.living(S.State.sessions(st)), Some{found}, en) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.cleared(st, _))))) == S.Clearing{} : S.Link} & {K.Kernel.actions(N.Step.of(st, Up.N4.cleared(st, _))) == [N.TimerStart{None{}, 0, 2}] : List<&2, N.Act>}; (Us.set(st, S.Clearing{}), {==}))))

# Timer 0 is no session's guard
# -----------------------------
def Us.ne_if(+k: U32, +t: S.Session, +m: Maybe<&2, S.Session>, +c: Bool, +e: {Tb.Table.hit(S.Session, t, m, c) == None{} : Maybe<&2, S.Session>}) -> Sigma<&2, &2, {c == False{} : Bool}, _ => {m == None{} : Maybe<&2, S.Session>}>:
  match c:
    case True{}:
      Empty.absurd(Sigma<&2, &2, {True{} == False{} : Bool}, _ => {m == None{} : Maybe<&2, S.Session>}>, P.Refute.none_some(S.Session, t, Equal.sym(Maybe<&2, S.Session>, Some{t}, None{}, e)))
    case False{}:
      ({==}, e)

def Us.gone_row(+k: U32, +t: S.Session, +more: Tb.Table(S.Session), +after: Tb.Table(S.Session), +h: Sigma<&2, &2, {U32.is_eq(k, 0) == False{} : Bool}, _ => {Tb.Table.get(S.Session, 0, more) == None{} : Maybe<&2, S.Session>}>, ih: {Tb.Table.get(S.Session, 0, more) == None{} : Maybe<&2, S.Session>} -> {N.Acts.touches(0, N.Gone.cancels(more, after)) == False{} : Bool}) -> {N.Acts.touches(0, N.Gone.cancels((k, t) <> more, after)) == False{} : Bool}:
  match h:
    case (+ne, +em):
      PSm.Run.app(0, N.Gone.row(k, t, Tb.Table.has(S.Session, k, after)), N.Gone.cancels(more, after), PSm.Run.row(k, t, Tb.Table.has(S.Session, k, after), 0, ne), ih(em))

def Us.gone(ss: Tb.Table(S.Session), +after: Tb.Table(S.Session), +ez: {Tb.Table.get(S.Session, 0, ss) == None{} : Maybe<&2, S.Session>}) -> {N.Acts.touches(0, N.Gone.cancels(ss, after)) == False{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +more:
      Us.gone_row(k, t, more, after, Us.ne_if(k, t, Tb.Table.get(S.Session, 0, more), U32.is_eq(k, 0), ez), +h => Us.gone(more, after, h))

def Us.gone_when(+keeps: Bool, +ss: Tb.Table(S.Session), +after: Tb.Table(S.Session), +ez: {Tb.Table.get(S.Session, 0, ss) == None{} : Maybe<&2, S.Session>}) -> {N.Acts.touches(0, N.Gone.when(keeps, ss, after)) == False{} : Bool}:
  match keeps:
    case True{}:
      {==}
    case False{}:
      PGn.Gn.by(g => {N.Acts.touches(0, g) == False{} : Bool}, ss, after, Us.gone(ss, after, ez))

# Started by one action and touched by none after it, the timer runs.
def Us.runs(xs: List<&2, N.Act>, +ms: U32, +ys: List<&2, N.Act>, +h: {N.Acts.touches(0, ys) == False{} : Bool}) -> {N.Acts.runs(0, ms, List.append(&2, N.Act, xs, N.TimerStart{None{}, 0, ms} <> ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      P.Bool.or_r(N.Acts.runs(0, ms, ys), Bool.and(N.Act.starts_for(0, ms, N.TimerStart{None{}, 0, ms}), Bool.not(N.Acts.touches(0, ys))), P.Bool.and_intro(N.Act.starts_for(0, ms, N.TimerStart{None{}, 0, ms}), Bool.not(N.Acts.touches(0, ys)), P.Bool.and_intro(True{}, U32.is_eq(ms, ms), {==}, P.U32.is_eq_refl(ms)), P.Bool.not_false(N.Acts.touches(0, ys), h)))
    case +a <> +more:
      +zs = List.append(&2, N.Act, more, N.TimerStart{None{}, 0, ms} <> ys)
      P.Bool.or_l(N.Acts.runs(0, ms, zs), Bool.and(N.Act.starts_for(0, ms, a), Bool.not(N.Acts.touches(0, zs))), Us.runs(more, ms, ys, h))

def Us.sends(xs: List<&2, N.Act>, +bs: B.Bytes(), +ys: List<&2, N.Act>) -> {N.Acts.sends(bs, List.append(&2, N.Act, xs, N.Pfcp{None{}, bs} <> ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Us.sends_more(bs, ys)
    case +a <> +more:
      P.Bool.or_r(N.Act.sends(bs, a), N.Acts.sends(bs, List.append(&2, N.Act, more, N.Pfcp{None{}, bs} <> ys)), Us.sends(more, bs, ys))

# The association asked for again
# -------------------------------
def Us.app3(xs: List<&2, N.Act>, +p: N.Act, +q: N.Act, +n: N.Act, +g: List<&2, N.Act>) -> {List.append(&2, N.Act, List.append(&2, N.Act, List.append(&2, N.Act, xs, [p, q]), [n]), g) == List.append(&2, N.Act, xs, p <> q <> n <> g) : List<&2, N.Act>}:
  match xs:
    case Nil{}:
      {==}
    case +a <> +more:
      Equal.cong(List<&2, N.Act>, List<&2, N.Act>, l => a <> l, List.append(&2, N.Act, List.append(&2, N.Act, List.append(&2, N.Act, more, [p, q]), [n]), g), List.append(&2, N.Act, more, p <> q <> n <> g), Us.app3(more, p, q, n, g))

def Us.app1(xs: List<&2, N.Act>, +p: N.Act, +ys: List<&2, N.Act>) -> {List.append(&2, N.Act, List.append(&2, N.Act, xs, [p]), ys) == List.append(&2, N.Act, xs, p <> ys) : List<&2, N.Act>}:
  match xs:
    case Nil{}:
      {==}
    case +a <> +more:
      Equal.cong(List<&2, N.Act>, List<&2, N.Act>, l => a <> l, List.append(&2, N.Act, List.append(&2, N.Act, more, [p]), ys), List.append(&2, N.Act, more, p <> ys), Us.app1(more, p, ys))

def Us.asked_again(+st: S.State, +tx: S.Tx, +acts: List<&2, N.Act>, +cfg: S.Cfg, +eg: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}, +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, N.Out.also(N.Out.join((tx, acts), Up.N4.asked(st, U32.add(S.State.pfcp_seq(st), 1), 2, S.State.config(st))), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}]))))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(N.Step.of(st, N.Out.also(N.Out.join((tx, acts), Up.N4.asked(st, U32.add(S.State.pfcp_seq(st), 1), 2, S.State.config(st))), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}])))) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(N.Step.of(st, N.Out.also(N.Out.join((tx, acts), Up.N4.asked(st, U32.add(S.State.pfcp_seq(st), 1), 2, S.State.config(st))), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}])))) == True{} : Bool}:
  +g = N.Gone.when(Bool.and(S.Tx.keeps_sessions(tx), True{}), S.State.sessions(st), S.State.sessions(S.Tx.apply(S.Both{tx, S.Both{S.Aside{S.BumpSeq{2}}, S.Aside{S.SetLink{S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0}}}}}, st)))
  +hg = Us.gone_when(Bool.and(S.Tx.keeps_sessions(tx), True{}), S.State.sessions(st), S.State.sessions(S.Tx.apply(S.Both{tx, S.Both{S.Aside{S.BumpSeq{2}}, S.Aside{S.SetLink{S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0}}}}}, st)), ez)
  (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, eg) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, N.Out.also(N.Out.join((tx, acts), Up.N4.asked(st, U32.add(S.State.pfcp_seq(st), 1), 2, _)), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}]))))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(N.Step.of(st, N.Out.also(N.Out.join((tx, acts), Up.N4.asked(st, U32.add(S.State.pfcp_seq(st), 1), 2, _)), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}])))) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(N.Step.of(st, N.Out.also(N.Out.join((tx, acts), Up.N4.asked(st, U32.add(S.State.pfcp_seq(st), 1), 2, _)), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}])))) == True{} : Bool}; (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{2}}, S.Tx.apply(tx, st)), S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0}), ((%Equal.sym(List<&2, N.Act>, List.append(&2, N.Act, List.append(&2, N.Act, List.append(&2, N.Act, acts, [N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}]), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}]), g), List.append(&2, N.Act, acts, N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))} <> N.TimerStart{None{}, 0, Up.N4.t1_ms()} <> N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"} <> g), Us.app3(acts, N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}, g)) : {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), _) == True{} : Bool}; Us.sends(acts, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), N.TimerStart{None{}, 0, Up.N4.t1_ms()} <> N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"} <> g)), (%Equal.sym(List<&2, N.Act>, List.append(&2, N.Act, List.append(&2, N.Act, List.append(&2, N.Act, acts, [N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}]), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}]), g), List.append(&2, N.Act, acts, N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))} <> N.TimerStart{None{}, 0, Up.N4.t1_ms()} <> N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"} <> g), Us.app3(acts, N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}, g)) : {N.Acts.runs(0, Up.N4.t1_ms(), _) == True{} : Bool}; (%Us.app1(acts, N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))}, N.TimerStart{None{}, 0, Up.N4.t1_ms()} <> N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"} <> g) : {N.Acts.runs(0, Up.N4.t1_ms(), _) == True{} : Bool}; Us.runs(List.append(&2, N.Act, acts, [N.Pfcp{None{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1))}]), Up.N4.t1_ms(), N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"} <> g, hg))))))

def Us.cut(+st: S.State, +msg: Pf.Msg, +o: N.GOut(), +cfg: S.Cfg, +ec: {Up.N4.cause(msg) == Some{72} : Maybe<&2, U32>}, +eu: {Up.Link.set_up(S.N4.link(S.State.n4(st))) == True{} : Bool}, +eg: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}, +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.refused(st, msg, o))))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(N.Step.of(st, Up.N4.refused(st, msg, o)))) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(N.Step.of(st, Up.N4.refused(st, msg, o)))) == True{} : Bool}:
  match o:
    case (+tx, +acts):
      (%Equal.sym(Maybe<&2, U32>, Up.N4.cause(msg), Some{72}, ec) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.again_if(st, (tx, acts), Bool.and(Up.N4.none_there(_), Up.Link.set_up(S.N4.link(S.State.n4(st))))))))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(N.Step.of(st, Up.N4.again_if(st, (tx, acts), Bool.and(Up.N4.none_there(_), Up.Link.set_up(S.N4.link(S.State.n4(st)))))))) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(N.Step.of(st, Up.N4.again_if(st, (tx, acts), Bool.and(Up.N4.none_there(_), Up.Link.set_up(S.N4.link(S.State.n4(st)))))))) == True{} : Bool}; (%Equal.sym(Bool, Up.Link.set_up(S.N4.link(S.State.n4(st))), True{}, eu) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.again_if(st, (tx, acts), Bool.and(True{}, _)))))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(N.Step.of(st, Up.N4.again_if(st, (tx, acts), Bool.and(True{}, _))))) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(N.Step.of(st, Up.N4.again_if(st, (tx, acts), Bool.and(True{}, _))))) == True{} : Bool}; Us.asked_again(st, tx, acts, cfg, eg, ez)))

# A repointing refused.
def Us.unswitched(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +skey: U32, +s: S.Session, +guard: S.Guard, +request: B.Bytes(), +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 53 : U32}, +es: {S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, +ep: {S.Session.phase(s) == S.Repointing{guard, request} : S.SPhase}, +ec: {Up.N4.accepted(Up.N4.cause(msg)) == False{} : Bool}) -> {K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == N.Step.of(st, Up.N4.refused(st, msg, Gsm.Gsm.refused(st, skey, s))) : N.Step()}:
  +T = N.Step.of(st, Up.N4.refused(st, msg, Gsm.Gsm.refused(st, skey, s)))
  (%Equal.sym(B.Read(Pf.Msg), Pf.Msg.read(bytes), Done{(msg, rest)}, em) : {N.Step.of(st, Gsm.Gsm.pfcp_msg(st, _)) == T : N.Step()}; (%Equal.sym(U32, Pf.Msg.kind(msg), 53, ek) : {N.Step.of(st, Gsm.Gsm.pfcp_k1(st, msg, _, U32.is_eq(_, 1))) == T : N.Step()}; (%Equal.sym(Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)), Some{(skey, s)}, es) : {N.Step.of(st, Gsm.Gsm.modified(st, msg, _)) == T : N.Step()}; (%Equal.sym(S.SPhase, S.Session.phase(s), S.Repointing{guard, request}, ep) : {N.Step.of(st, Gsm.Gsm.modified_phase(st, skey, s, msg, _)) == T : N.Step()}; (%Equal.sym(Bool, Up.N4.accepted(Up.N4.cause(msg)), False{}, ec) : {N.Step.of(st, Gsm.Gsm.repointed_as(st, skey, s, msg, _)) == T : N.Step()}; {==})))))

def Us.refuses(+msg: Pf.Msg, +ec: {Up.N4.cause(msg) == Some{72} : Maybe<&2, U32>}) -> {Up.N4.accepted(Up.N4.cause(msg)) == False{} : Bool}:
  (%Equal.sym(Maybe<&2, U32>, Up.N4.cause(msg), Some{72}, ec) : {Up.N4.accepted(_) == False{} : Bool}; {==})

def Us.unassociated(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +skey: U32, +s: S.Session, +guard: S.Guard, +pti: U32, +accept: Sm.Sm, +request: B.Bytes(), +cfg: S.Cfg, +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ec: {Up.N4.cause(msg) == Some{72} : Maybe<&2, U32>}, +eu: {Up.Link.set_up(S.N4.link(S.State.n4(st))) == True{} : Bool}, +eg: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}, +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}, +es: {S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, +ep: Either<&2, &2, Sigma<&2, &2, {Pf.Msg.kind(msg) == 51 : U32}, _ => {S.Session.phase(s) == S.Creating{guard, pti, accept, request} : S.SPhase}>, Either<&2, &2, Sigma<&2, &2, {Pf.Msg.kind(msg) == 55 : U32}, _ => {S.Session.phase(s) == S.Deleting{guard, request} : S.SPhase}>, Sigma<&2, &2, {Pf.Msg.kind(msg) == 53 : U32}, _ => Either<&2, &2, {S.Session.phase(s) == S.Modifying{guard, request} : S.SPhase}, {S.Session.phase(s) == S.Repointing{guard, request} : S.SPhase}>>>>) -> {S.N4.link(S.State.n4(K.Kernel.state(K.Kernel.step(st, F.PfcpData{len, bytes}, entropy)))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(K.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(K.Kernel.step(st, F.PfcpData{len, bytes}, entropy))) == True{} : Bool}:
  match ep:
    case Inl{(+ek, +eh)}:
      (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.refused(st, msg, Gsm.Gsm.abort(st, skey, s, pti, 38, S.State.pfcp_seq(st)))), PSm.Step.refused(st, entropy, len, bytes, msg, rest, skey, s, guard, pti, accept, request, em, ek, es, eh, Us.refuses(msg, ec))) : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(_)) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(_)) == True{} : Bool}; Us.cut(st, msg, Gsm.Gsm.abort(st, skey, s, pti, 38, S.State.pfcp_seq(st)), cfg, ec, eu, eg, ez))
    case Inr{Inl{(+ek, +eh)}}:
      (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.refused(st, msg, (S.Aside{S.DelSession{skey}}, Gsm.Gsm.deleted_notes(Up.N4.accepted(Up.N4.cause(msg)))))), PSm.Step.answered(st, entropy, len, bytes, msg, rest, skey, s, guard, request, em, ek, es, eh)) : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(_)) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(_)) == True{} : Bool}; Us.cut(st, msg, (S.Aside{S.DelSession{skey}}, Gsm.Gsm.deleted_notes(Up.N4.accepted(Up.N4.cause(msg)))), cfg, ec, eu, eg, ez))
    case Inr{Inr{(+ek, Inl{+eh})}}:
      (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.refused(st, msg, Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)))), PSm.Step.unmodified(st, entropy, len, bytes, msg, rest, skey, s, guard, request, em, ek, es, eh, Us.refuses(msg, ec))) : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(_)) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(_)) == True{} : Bool}; Us.cut(st, msg, Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)), cfg, ec, eu, eg, ez))
    case Inr{Inr{(+ek, Inr{+eh})}}:
      (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.refused(st, msg, Gsm.Gsm.refused(st, skey, s))), Us.unswitched(st, entropy, len, bytes, msg, rest, skey, s, guard, request, em, ek, es, eh, Us.refuses(msg, ec))) : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), U32.add(S.State.pfcp_seq(st), 1), 0} : S.Link} & {N.Acts.sends(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), U32.add(S.State.pfcp_seq(st), 1)), K.Kernel.actions(_)) == True{} : Bool} & {N.Acts.runs(0, Up.N4.t1_ms(), K.Kernel.actions(_)) == True{} : Bool}; Us.cut(st, msg, Gsm.Gsm.refused(st, skey, s), cfg, ec, eu, eg, ez))

# The links an association is set up on.
def Us.set_up_at(+l: S.Link, +l0: S.Link, +el: {l == l0 : S.Link}) -> {Up.Link.set_up(l) == Up.Link.set_up(l0) : Bool}:
  Equal.cong(S.Link, Bool, x => Up.Link.set_up(x), l, l0, el)

def Us.set_up(+l: S.Link, +h: U32, +known: Maybe<&2, U32>, +beat: B.Bytes(), +q: U32, +resent: U32, e: Either<&2, &2, {l == S.Up{h} : S.Link}, Either<&2, &2, {l == S.Waiting{S.Heartbeat{known}, beat, q, resent} : S.Link}, Either<&2, &2, {l == S.Waiting{S.Probe{h}, beat, q, resent} : S.Link}, {l == S.Clearing{} : S.Link}>>>) -> {Up.Link.set_up(l) == True{} : Bool}:
  match e:
    case Inl{+el}:
      Us.set_up_at(l, S.Up{h}, el)
    case Inr{Inl{+el}}:
      Us.set_up_at(l, S.Waiting{S.Heartbeat{known}, beat, q, resent}, el)
    case Inr{Inr{Inl{+el}}}:
      Us.set_up_at(l, S.Waiting{S.Probe{h}, beat, q, resent}, el)
    case Inr{Inr{Inr{+el}}}:
      Us.set_up_at(l, S.Clearing{}, el)

def L.smf.upf.unassociated(st, entropy, len, bytes, msg, rest, skey, s, guard, pti, accept, request, h, known, beat, q, resent, cfg, em, ec, eu, eg, ez, es, ep):
  Us.unassociated(st, entropy, len, bytes, msg, rest, skey, s, guard, pti, accept, request, cfg, em, ec, Us.set_up(S.N4.link(S.State.n4(st)), h, known, beat, q, resent, eu), eg, ez, es, ep)

# The turn of a session of the last association
# ----------------------------------------------
# A session given up: nothing but its own row, and its UE's phase, changes.
def Us.near(+k: U32, tx: S.Tx) -> Bool:
  match tx:
    case S.Keep{}:
      True{}
    case S.Rephase{key, p, sent}:
      True{}
    case S.Owe{key, psi}:
      True{}
    case S.Aside{S.Revar{key, v}}:
      U32.is_eq(k, key)
    case S.Aside{S.DelSession{key}}:
      U32.is_eq(k, key)
    case S.Aside{S.BumpSeq{n}}:
      True{}
    case S.Both{a, b}:
      Bool.and(Us.near(k, a), Us.near(k, b))
    case _:
      False{}

def Us.near_joined(+k: U32, +a: N.GOut(), +b: N.GOut(), +ha: {Us.near(k, N.Out.tx(a)) == True{} : Bool}, +hb: {Us.near(k, N.Out.tx(b)) == True{} : Bool}) -> {Us.near(k, N.Out.tx(N.Out.join(a, b))) == True{} : Bool}:
  (%Equal.sym(S.Tx, N.Out.tx(N.Out.join(a, b)), S.Both{N.Out.tx(a), N.Out.tx(b)}, PW.Out.tx_join(a, b)) : {Us.near(k, _) == True{} : Bool}; P.Bool.and_intro(Us.near(k, N.Out.tx(a)), Us.near(k, N.Out.tx(b)), ha, hb))

def Us.near_join(+k: U32) -> PW.It.Join(o => {Us.near(k, N.Out.tx(o)) == True{} : Bool}):
  +a => +b => ha => hb => Us.near_joined(k, a, b, ha, hb)

def Us.near_link(+k: U32, +tx: S.Tx, +x: S.State, +h: {Us.near(k, tx) == True{} : Bool}) -> {S.N4.link(S.State.n4(S.Tx.apply(tx, x))) == S.N4.link(S.State.n4(x)) : S.Link}:
  match tx x:
    case S.Keep{} _:
      {==}
    case S.Rephase{key, p, sent} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Owe{key, psi} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Aside{S.Revar{key, v}} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Aside{S.DelSession{key}} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Aside{S.BumpSeq{n}} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Both{+a, +b} _:
      Equal.trans(S.Link, S.N4.link(S.State.n4(S.Tx.apply(b, S.Tx.apply(a, x)))), S.N4.link(S.State.n4(S.Tx.apply(a, x))), S.N4.link(S.State.n4(x)), Us.near_link(k, b, S.Tx.apply(a, x), P.Bool.and_true_r(Us.near(k, a), Us.near(k, b), h)), Us.near_link(k, a, x, P.Bool.and_true_l(Us.near(k, a), Us.near(k, b), h)))
    case S.Put{key, ue} _:
      Empty.absurd({S.N4.link(S.State.n4(S.Tx.apply(S.Put{key, ue}, x))) == S.N4.link(S.State.n4(x)) : S.Link}, P.Refute.bool(h))
    case S.Del{key} _:
      Empty.absurd({S.N4.link(S.State.n4(S.Tx.apply(S.Del{key}, x))) == S.N4.link(S.State.n4(x)) : S.Link}, P.Refute.bool(h))
    case S.Aside{S.PutSession{key, s}} _:
      Empty.absurd({S.N4.link(S.State.n4(S.Tx.apply(S.Aside{S.PutSession{key, s}}, x))) == S.N4.link(S.State.n4(x)) : S.Link}, P.Refute.bool(h))
    case S.Aside{S.SetLink{link}} _:
      Empty.absurd({S.N4.link(S.State.n4(S.Tx.apply(S.Aside{S.SetLink{link}}, x))) == S.N4.link(S.State.n4(x)) : S.Link}, P.Refute.bool(h))
    case S.Aside{S.Subs{new}} _:
      Empty.absurd({S.N4.link(S.State.n4(S.Tx.apply(S.Aside{S.Subs{new}}, x))) == S.N4.link(S.State.n4(x)) : S.Link}, P.Refute.bool(h))
    case S.Aside{S.BumpUe{key}} _:
      Empty.absurd({S.N4.link(S.State.n4(S.Tx.apply(S.Aside{S.BumpUe{key}}, x))) == S.N4.link(S.State.n4(x)) : S.Link}, P.Refute.bool(h))

# Every other row stays.
def Us.hit_ne(+k: U32, +j: U32, +c: Bool, +ec: {U32.is_eq(k, j) == c : Bool}, +a: S.Session, +b: S.Session, +m: Maybe<&2, S.Session>, +n: Maybe<&2, S.Session>, +e: {m == n : Maybe<&2, S.Session>}, he: {c == True{} : Bool} -> {a == b : S.Session}) -> {Tb.Table.hit(S.Session, a, m, c) == Tb.Table.hit(S.Session, b, n, c) : Maybe<&2, S.Session>}:
  match c:
    case True{}:
      Equal.cong(S.Session, Maybe<&2, S.Session>, x => Some{x}, a, b, he({==}))
    case False{}:
      e

def Us.other_key(+k: U32, +key: U32, +j: U32, +ne: {U32.is_eq(key, j) == False{} : Bool}, +hj: {U32.is_eq(k, j) == True{} : Bool}) -> {U32.is_eq(k, key) == False{} : Bool}:
  (%Equal.sym(U32, k, j, P.U32.eq_of_is_eq(k, j, hj)) : {U32.is_eq(_, key) == False{} : Bool}; PL.Lv.u32_ne(j, key, ne))

def Us.revar_same(+t: S.Session, +v: S.SVar, +b: Bool, +c: Bool, +e: {b == False{} : Bool}) -> {S.Session.revar_if(t, v, Bool.and(b, c)) == t : S.Session}:
  match b:
    case True{}:
      Empty.absurd({S.Session.revar_if(t, v, Bool.and(True{}, c)) == t : S.Session}, P.Refute.bool(Equal.sym(Bool, True{}, False{}, e)))
    case False{}:
      {==}

def Us.get_revar(+key: U32, +v: S.SVar, ss: Tb.Table(S.Session), +j: U32, +ne: {U32.is_eq(key, j) == False{} : Bool}) -> {Tb.Table.get(S.Session, j, S.Sessions.revar(key, v, ss)) == Tb.Table.get(S.Session, j, ss) : Maybe<&2, S.Session>}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +more:
      Us.hit_ne(k, j, U32.is_eq(k, j), {==}, S.Session.revar_if(t, v, Bool.and(U32.is_eq(k, key), S.SVar.follows(v, t))), t, Tb.Table.get(S.Session, j, S.Sessions.revar(key, v, more)), Tb.Table.get(S.Session, j, more), Us.get_revar(key, v, more, j, ne), hj => Us.revar_same(t, v, U32.is_eq(k, key), S.SVar.follows(v, t), Us.other_key(k, key, j, ne, hj)))

def Us.keep_row(+k: U32, +t: S.Session, +j: U32, +rest: Tb.Table(S.Session), +more: Tb.Table(S.Session), +key: U32, +b: Bool, +eb: {U32.is_eq(k, key) == b : Bool}, +ne: {U32.is_eq(key, j) == False{} : Bool}, +e: {Tb.Table.get(S.Session, j, rest) == Tb.Table.get(S.Session, j, more) : Maybe<&2, S.Session>}) -> {Tb.Table.get(S.Session, j, Tb.Table.keep(S.Session, k, t, rest, Bool.not(b))) == Tb.Table.hit(S.Session, t, Tb.Table.get(S.Session, j, more), U32.is_eq(k, j)) : Maybe<&2, S.Session>}:
  match b:
    case True{}:
      (%Equal.sym(U32, k, key, P.U32.eq_of_is_eq(k, key, eb)) : {Tb.Table.get(S.Session, j, rest) == Tb.Table.hit(S.Session, t, Tb.Table.get(S.Session, j, more), U32.is_eq(_, j)) : Maybe<&2, S.Session>}; (%Equal.sym(Bool, U32.is_eq(key, j), False{}, ne) : {Tb.Table.get(S.Session, j, rest) == Tb.Table.hit(S.Session, t, Tb.Table.get(S.Session, j, more), _) : Maybe<&2, S.Session>}; e))
    case False{}:
      (%Equal.sym(Maybe<&2, S.Session>, Tb.Table.get(S.Session, j, rest), Tb.Table.get(S.Session, j, more), e) : {Tb.Table.hit(S.Session, t, _, U32.is_eq(k, j)) == Tb.Table.hit(S.Session, t, Tb.Table.get(S.Session, j, more), U32.is_eq(k, j)) : Maybe<&2, S.Session>}; {==})

def Us.get_del(+key: U32, ss: Tb.Table(S.Session), +j: U32, +ne: {U32.is_eq(key, j) == False{} : Bool}) -> {Tb.Table.get(S.Session, j, S.Sessions.del(key, ss)) == Tb.Table.get(S.Session, j, ss) : Maybe<&2, S.Session>}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +t) <> +more:
      Us.keep_row(k, t, j, S.Sessions.del(key, more), more, key, U32.is_eq(k, key), {==}, ne, Us.get_del(key, more, j, ne))

def Us.near_other(+k: U32, +j: U32, +tx: S.Tx, +x: S.State, +h: {Us.near(k, tx) == True{} : Bool}, +ne: {U32.is_eq(k, j) == False{} : Bool}) -> {Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(tx, x))) == Tb.Table.get(S.Session, j, S.State.sessions(x)) : Maybe<&2, S.Session>}:
  match tx x:
    case S.Keep{} _:
      {==}
    case S.Rephase{key, p, sent} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Owe{key, psi} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Aside{S.BumpSeq{n}} S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}
    case S.Aside{S.Revar{+key, +v}} S.State{config, subs, assocs, ues, +sessions, pfcp_seq, next_ue, n4}:
      Us.get_revar(key, v, sessions, j, (%P.U32.eq_of_is_eq(k, key, h) : {U32.is_eq(_, j) == False{} : Bool}; ne))
    case S.Aside{S.DelSession{+key}} S.State{config, subs, assocs, ues, +sessions, pfcp_seq, next_ue, n4}:
      Us.get_del(key, sessions, j, (%P.U32.eq_of_is_eq(k, key, h) : {U32.is_eq(_, j) == False{} : Bool}; ne))
    case S.Both{+a, +b} _:
      Equal.trans(Maybe<&2, S.Session>, Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(b, S.Tx.apply(a, x)))), Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(a, x))), Tb.Table.get(S.Session, j, S.State.sessions(x)), Us.near_other(k, j, b, S.Tx.apply(a, x), P.Bool.and_true_r(Us.near(k, a), Us.near(k, b), h), ne), Us.near_other(k, j, a, x, P.Bool.and_true_l(Us.near(k, a), Us.near(k, b), h), ne))
    case S.Put{key, ue} _:
      Empty.absurd({Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(S.Put{key, ue}, x))) == Tb.Table.get(S.Session, j, S.State.sessions(x)) : Maybe<&2, S.Session>}, P.Refute.bool(h))
    case S.Del{key} _:
      Empty.absurd({Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(S.Del{key}, x))) == Tb.Table.get(S.Session, j, S.State.sessions(x)) : Maybe<&2, S.Session>}, P.Refute.bool(h))
    case S.Aside{S.PutSession{key, s}} _:
      Empty.absurd({Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(S.Aside{S.PutSession{key, s}}, x))) == Tb.Table.get(S.Session, j, S.State.sessions(x)) : Maybe<&2, S.Session>}, P.Refute.bool(h))
    case S.Aside{S.SetLink{link}} _:
      Empty.absurd({Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(S.Aside{S.SetLink{link}}, x))) == Tb.Table.get(S.Session, j, S.State.sessions(x)) : Maybe<&2, S.Session>}, P.Refute.bool(h))
    case S.Aside{S.Subs{new}} _:
      Empty.absurd({Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(S.Aside{S.Subs{new}}, x))) == Tb.Table.get(S.Session, j, S.State.sessions(x)) : Maybe<&2, S.Session>}, P.Refute.bool(h))
    case S.Aside{S.BumpUe{key}} _:
      Empty.absurd({Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(S.Aside{S.BumpUe{key}}, x))) == Tb.Table.get(S.Session, j, S.State.sessions(x)) : Maybe<&2, S.Session>}, P.Refute.bool(h))

def Us.near_del(+skey: U32, +s: S.Session, +seq: U32, +b: Bool) -> {Us.near(skey, N.Out.tx(Up.N4.delete_if(skey, s, seq, q => Up.N4.deletions([], q), b))) == True{} : Bool}:
  match b:
    case True{}:
      (%Equal.sym(Bool, U32.is_eq(skey, skey), True{}, P.U32.is_eq_refl(skey)) : {Bool.and(Bool.and(_, True{}), True{}) == True{} : Bool}; {==})
    case False{}:
      (%Equal.sym(Bool, U32.is_eq(skey, skey), True{}, P.U32.is_eq_refl(skey)) : {Bool.and(_, True{}) == True{} : Bool}; {==})

def Us.near_dels(+skey: U32, +s: S.Session, +seq: U32) -> {Us.near(skey, N.Out.tx(Up.N4.deletions([(skey, s)], seq))) == True{} : Bool}:
  Us.near_del(skey, s, seq, S.Session.known(s))

def Us.near_owed(+skey: U32, +key: U32, +psi: U32, +t: Gsm.Tell) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.owed(key, psi, t))) == True{} : Bool}:
  match t:
    case Gsm.Reply{sm}:
      {==}
    case Gsm.Release{}:
      {==}

def Us.near_written(+skey: U32, +key: U32, +ue: S.Ue, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.ctx_written(key, ue, c))) == True{} : Bool}:
  match c:
    case None{}:
      {==}
    case Some{x}:
      {==}

def Us.near_give(+skey: U32, +s: S.Session, +t: Gsm.Tell, +seq: U32, +m: Maybe<&2, S.Ue>) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.give_up_ue(skey, s, t, seq, m))) == True{} : Bool}:
  match m:
    case None{}:
      Us.near_dels(skey, s, seq)
    case Some{+ue}:
      +key = S.Session.ue(s)
      PW.It.under(o => {Us.near(skey, N.Out.tx(o)) == True{} : Bool}, Us.near_join(skey), key, ue, c => Gsm.Gsm.give_up_in(key, ue, skey, s, t, seq, c), +c => PW.It.tell(o => {Us.near(skey, N.Out.tx(o)) == True{} : Bool}, Us.near_join(skey), key, ue, S.Session.psi(s), t, Up.N4.deletions([(skey, s)], seq), c, x => {==}, Us.near_owed(skey, key, S.Session.psi(s), t), Us.near_dels(skey, s, seq)), ep => +c => Us.near_written(skey, key, ue, c))

def Us.near_end(+skey: U32, +key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +switched: List<&2, U32>, +cfg: Maybe<&2, S.Cfg>) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.switch_end(key, ue, ctx, nh, released, switched, cfg))) == True{} : Bool}:
  match switched cfg:
    case Nil{} None{}:
      {==}
    case Nil{} Some{c}:
      {==}
    case p <> more None{}:
      {==}
    case p <> more Some{c}:
      {==}

def Us.near_next(+st: S.State, +skey: U32, +key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +switched: List<&2, U32>, +w: Bool) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.switch_next(st, key, ue, ctx, nh, released, switched, w))) == True{} : Bool}:
  match w:
    case True{}:
      {==}
    case False{}:
      Us.near_end(skey, key, ue, ctx, nh, released, switched, S.State.config(st))

def Us.near_refused_in(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +p: S.Phase) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.refused_in(st, skey, s, ue, p))) == True{} : Bool}:
  match p:
    case S.Switching{+ctx, +nh, +released}:
      Us.near_joined(skey, Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st))), Us.near_dels(skey, s, S.State.pfcp_seq(st)), Us.near_next(st, skey, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st))))
    case S.Created{}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Identifying{guard}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Authenticating{guard, av, resynced, supi}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.SecurityMode{guard, ctx, k_amf}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Registered{ctx, nh, released}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Handover{ctx, nh, source, leg, owed}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Renewing{guard, ctx, nh, step}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Releasing{guard}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))

def Us.near_refused(+st: S.State, +skey: U32, +s: S.Session, +m: Maybe<&2, S.Ue>) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.refused_of(st, skey, s, m))) == True{} : Bool}:
  match m:
    case None{}:
      Us.near_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case Some{+ue}:
      Us.near_refused_in(st, skey, s, ue, S.Ue.phase(ue))

def Us.near_lost(+st: S.State, +skey: U32, +s: S.Session, +p: S.SPhase) -> {Us.near(skey, N.Out.tx(Gsm.Gsm.lost(st, skey, s, p))) == True{} : Bool}:
  match p:
    case S.Creating{guard, +pti, accept, request}:
      Us.near_give(skey, s, Gsm.Reply{Gsm.Gsm.reject(S.Session.psi(s), pti, 38)}, S.State.pfcp_seq(st), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Setting{guard, pti}:
      Us.near_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Modifying{guard, request}:
      Us.near_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Repointing{guard, request}:
      Us.near_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Active{}:
      Us.near_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Deleting{guard, request}:
      Us.near_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))

def Us.quiet_end(+key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +switched: List<&2, U32>, +cfg: Maybe<&2, S.Cfg>) -> {PSm.Dl.quiet(N.Out.tx(Gsm.Gsm.switch_end(key, ue, ctx, nh, released, switched, cfg))) == True{} : Bool}:
  match switched cfg:
    case Nil{} None{}:
      {==}
    case Nil{} Some{c}:
      {==}
    case p <> more None{}:
      {==}
    case p <> more Some{c}:
      {==}

def Us.quiet_next(+st: S.State, +key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +switched: List<&2, U32>, +w: Bool) -> {PSm.Dl.quiet(N.Out.tx(Gsm.Gsm.switch_next(st, key, ue, ctx, nh, released, switched, w))) == True{} : Bool}:
  match w:
    case True{}:
      {==}
    case False{}:
      Us.quiet_end(key, ue, ctx, nh, released, switched, S.State.config(st))

def Us.spec_refused_in(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +p: S.Phase, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ep: {S.Ue.phase(ue) == p : S.Phase}) -> PSm.Rel.Spec(Gsm.Gsm.refused_in(st, skey, s, ue, p), skey, s):
  match p:
    case S.Switching{+ctx, +nh, +released}:
      PSm.Rel.join_l(st, Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_ue(st, skey, s, False{}, ue, ctx, nh, released), skey, s, PSm.Rel.deleted(skey, s, S.State.pfcp_seq(st)), PL.Lv.okf_free(st, Gsm.Gsm.switch_ue(st, skey, s, False{}, ue, ctx, nh, released), PL.Lw.switch_ue(st, skey, s, False{}, ue, ctx, nh, released, eg, ep)), Us.quiet_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st))))
    case S.Created{}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.Identifying{guard}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.Authenticating{guard, av, resynced, supi}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.SecurityMode{guard, ctx, k_amf}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.Registered{ctx, nh, released}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.Handover{ctx, nh, source, leg, owed}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.Renewing{guard, ctx, nh, step}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case S.Releasing{guard}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))

def Us.spec_refused(+st: S.State, +skey: U32, +s: S.Session, +m: Maybe<&2, S.Ue>, +em: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == m : Maybe<&2, S.Ue>}) -> PSm.Rel.Spec(Gsm.Gsm.refused_of(st, skey, s, m), skey, s):
  match m:
    case None{}:
      PSm.Rel.drop(st, skey, s, S.State.pfcp_seq(st))
    case Some{+ue}:
      Us.spec_refused_in(st, skey, s, ue, S.Ue.phase(ue), em, {==})

def Us.spec_lost(+st: S.State, +skey: U32, +s: S.Session, +p: S.SPhase) -> PSm.Rel.Spec(Gsm.Gsm.lost(st, skey, s, p), skey, s):
  match p:
    case S.Creating{guard, +pti, accept, request}:
      PSm.Rel.abort(st, skey, s, pti, 38, S.State.pfcp_seq(st))
    case S.Setting{guard, pti}:
      Us.spec_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), {==})
    case S.Modifying{guard, request}:
      Us.spec_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), {==})
    case S.Repointing{guard, request}:
      Us.spec_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), {==})
    case S.Active{}:
      Us.spec_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), {==})
    case S.Deleting{guard, request}:
      Us.spec_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), {==})

# Timer 0 fires on the link l.
def Us.fires(+st: S.State, +entropy: B.Bytes(), +l: S.Link, +et: {Tb.Table.get(S.Ue, 0, S.State.ues(st)) == None{} : Maybe<&2, S.Ue>}, +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}, +el: {S.N4.link(S.State.n4(st)) == l : S.Link}) -> {K.Kernel.step(st, F.TimerFired{0}, entropy) == N.Step.of(st, Gsm.Gsm.node_fired(st, l)) : N.Step()}:
  (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, 0, S.State.ues(st)), None{}, et) : {N.Step.of(st, K.Kernel.fired_ue(st, 0, _)) == N.Step.of(st, Gsm.Gsm.node_fired(st, l)) : N.Step()}; (%Equal.sym(Maybe<&2, S.Session>, Tb.Table.get(S.Session, 0, S.State.sessions(st)), None{}, ez) : {N.Step.of(st, K.Kernel.fired_session(st, 0, _)) == N.Step.of(st, Gsm.Gsm.node_fired(st, l)) : N.Step()}; (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), l, el) : {N.Step.of(st, Gsm.Gsm.node_fired(st, _)) == N.Step.of(st, Gsm.Gsm.node_fired(st, l)) : N.Step()}; {==})))

def Us.turns(+st: S.State, +entropy: B.Bytes(), +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +et: {Tb.Table.get(S.Ue, 0, S.State.ues(st)) == None{} : Maybe<&2, S.Ue>}, +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}, +el: {S.N4.link(S.State.n4(st)) == S.Clearing{} : S.Link}, +em: {S.Sessions.living(S.State.sessions(st)) == m : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}) -> {K.Kernel.step(st, F.TimerFired{0}, entropy) == N.Step.of(st, Gsm.Gsm.clear(st, m)) : N.Step()}:
  (%em : {K.Kernel.step(st, F.TimerFired{0}, entropy) == N.Step.of(st, Gsm.Gsm.clear(st, _)) : N.Step()}; Us.fires(st, entropy, S.Clearing{}, et, ez, el))

def Us.tx_also(+o: N.GOut(), +n: List<&2, N.Act>) -> {N.Out.tx(N.Out.also(o, n)) == N.Out.tx(o) : S.Tx}:
  match o:
    case (tx, acts):
      {==}

# The actions of the turn: those of the session given up, the next turn, and
# the guard of a row gone.
def Us.turn_acts(+st: S.State, +skey: U32, +s: S.Session) -> {K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) == List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))) : List<&2, N.Act>}:
  +o = Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))
  +g = N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))
  Equal.trans(List<&2, N.Act>, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))), List.append(&2, N.Act, List.append(&2, N.Act, N.Out.acts(o), Up.N4.turn()), g), List.append(&2, N.Act, N.Out.acts(o), N.TimerStart{None{}, 0, 2} <> g), PSm.Ex.acts(st, o, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()), None{}, Up.N4.turn(), PSm.Ex.also(o, Up.N4.turn())), Us.app1(N.Out.acts(o), N.TimerStart{None{}, 0, 2}, g))

def Us.turn_link(+st: S.State, +skey: U32, +s: S.Session, +el: {S.N4.link(S.State.n4(st)) == S.Clearing{} : S.Link}) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == S.Clearing{} : S.Link}:
  +o = Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))
  (%Equal.sym(S.State, K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))), S.Tx.apply(N.Out.tx(N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), st), PSm.Ex.state(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) : {S.N4.link(S.State.n4(_)) == S.Clearing{} : S.Link}; (%Equal.sym(S.Tx, N.Out.tx(N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), N.Out.tx(o), Us.tx_also(o, Up.N4.turn())) : {S.N4.link(S.State.n4(S.Tx.apply(_, st))) == S.Clearing{} : S.Link}; Equal.trans(S.Link, S.N4.link(S.State.n4(S.Tx.apply(N.Out.tx(o), st))), S.N4.link(S.State.n4(st)), S.Clearing{}, Us.near_link(skey, N.Out.tx(o), st, Us.near_lost(st, skey, s, S.Session.phase(s))), el)))

def Us.turn_other(+st: S.State, +skey: U32, +s: S.Session, +j: U32, +ne: {U32.is_eq(skey, j) == False{} : Bool}) -> {Tb.Table.get(S.Session, j, S.State.sessions(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == Tb.Table.get(S.Session, j, S.State.sessions(st)) : Maybe<&2, S.Session>}:
  +o = Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))
  (%Equal.sym(S.State, K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))), S.Tx.apply(N.Out.tx(N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), st), PSm.Ex.state(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) : {Tb.Table.get(S.Session, j, S.State.sessions(_)) == Tb.Table.get(S.Session, j, S.State.sessions(st)) : Maybe<&2, S.Session>}; (%Equal.sym(S.Tx, N.Out.tx(N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), N.Out.tx(o), Us.tx_also(o, Up.N4.turn())) : {Tb.Table.get(S.Session, j, S.State.sessions(S.Tx.apply(_, st))) == Tb.Table.get(S.Session, j, S.State.sessions(st)) : Maybe<&2, S.Session>}; Us.near_other(skey, j, N.Out.tx(o), st, Us.near_lost(st, skey, s, S.Session.phase(s)), ne)))

# How many actions a turn makes
# -----------------------------
def Us.short(n: Nat, xs: List<&2, N.Act>) -> Bool:
  match n xs:
    case 0n Nil{}:
      True{}
    case 0n x <> more:
      False{}
    case 1n+p Nil{}:
      True{}
    case 1n+p x <> more:
      Us.short(p, more)

def Us.short_is(n: Nat, xs: List<&2, N.Act>, +h: {Us.short(n, xs) == True{} : Bool}) -> {Nat.is_le(List.length(&2, N.Act, xs), n) == True{} : Bool}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n x <> more:
      Empty.absurd({Nat.is_le(List.length(&2, N.Act, x <> more), 0n) == True{} : Bool}, P.Refute.bool(h))
    case 1n+p Nil{}:
      {==}
    case 1n+p x <> more:
      Us.short_is(p, more, h)

def Us.short_nil(n: Nat) -> {Us.short(n, []) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      {==}

def Us.short_more(a: Nat, +b: Nat, xs: List<&2, N.Act>, +h: {Us.short(a, xs) == True{} : Bool}) -> {Us.short(Nat.add(a, b), xs) == True{} : Bool}:
  match a xs:
    case 0n Nil{}:
      Us.short_nil(b)
    case 0n x <> more:
      Empty.absurd({Us.short(b, x <> more) == True{} : Bool}, P.Refute.bool(h))
    case 1n+p Nil{}:
      {==}
    case 1n+p x <> more:
      Us.short_more(p, b, more, h)

def Us.short_up(n: Nat, xs: List<&2, N.Act>, +h: {Us.short(n, xs) == True{} : Bool}) -> {Us.short(1n+n, xs) == True{} : Bool}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n x <> more:
      Empty.absurd({Us.short(1n, x <> more) == True{} : Bool}, P.Refute.bool(h))
    case 1n+p Nil{}:
      {==}
    case 1n+p x <> more:
      Us.short_up(p, more, h)

def Us.short_after(a: Nat, +b: Nat, +ys: List<&2, N.Act>, +h: {Us.short(b, ys) == True{} : Bool}) -> {Us.short(Nat.add(a, b), ys) == True{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+p:
      +q = p
      Us.short_up(Nat.add(q, b), ys, Us.short_after(q, b, ys, h))

def Us.short_app(a: Nat, +b: Nat, xs: List<&2, N.Act>, +ys: List<&2, N.Act>, +ha: {Us.short(a, xs) == True{} : Bool}, +hb: {Us.short(b, ys) == True{} : Bool}) -> {Us.short(Nat.add(a, b), List.append(&2, N.Act, xs, ys)) == True{} : Bool}:
  match a xs:
    case 0n Nil{}:
      hb
    case 0n x <> more:
      Empty.absurd({Us.short(b, x <> List.append(&2, N.Act, more, ys)) == True{} : Bool}, P.Refute.bool(ha))
    case 1n+p Nil{}:
      Us.short_after(1n+p, b, ys, hb)
    case 1n+p x <> more:
      Us.short_app(p, b, more, ys, ha, hb)

# The same, the sum the other way round.
def Us.short_rev(+b: Nat, a: Nat, xs: List<&2, N.Act>, +ys: List<&2, N.Act>, +ha: {Us.short(a, xs) == True{} : Bool}, +hb: {Us.short(b, ys) == True{} : Bool}) -> {Us.short(Nat.add(b, a), List.append(&2, N.Act, xs, ys)) == True{} : Bool}:
  match a xs:
    case 0n Nil{}:
      Us.short_more(b, 0n, ys, hb)
    case 0n x <> more:
      Empty.absurd({Us.short(Nat.add(b, 0n), x <> List.append(&2, N.Act, more, ys)) == True{} : Bool}, P.Refute.bool(ha))
    case 1n+p Nil{}:
      Us.short_more(b, 1n+p, ys, hb)
    case 1n+p x <> +more:
      +q = p
      (%PAp.Nat.add_succ(b, q) : {Us.short(_, x <> List.append(&2, N.Act, more, ys)) == True{} : Bool}; Us.short_rev(b, q, more, ys, ha, hb))

def Us.short_dels_if(+skey: U32, +s: S.Session, +seq: U32, +b: Bool) -> {Us.short(2n, N.Out.acts(Up.N4.delete_if(skey, s, seq, q => Up.N4.deletions([], q), b))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Us.short_dels(+skey: U32, +s: S.Session, +seq: U32) -> {Us.short(2n, N.Out.acts(Up.N4.deletions([(skey, s)], seq))) == True{} : Bool}:
  Us.short_dels_if(skey, s, seq, S.Session.known(s))

def Us.acts_join(+a: N.GOut(), +b: N.GOut()) -> {N.Out.acts(N.Out.join(a, b)) == List.append(&2, N.Act, N.Out.acts(a), N.Out.acts(b)) : List<&2, N.Act>}:
  match a:
    case (ta, aa):
      match b:
        case (tb, ab):
          {==}

def Us.short_join(+a: Nat, +b: Nat, +x: N.GOut(), +y: N.GOut(), +ha: {Us.short(a, N.Out.acts(x)) == True{} : Bool}, +hb: {Us.short(b, N.Out.acts(y)) == True{} : Bool}) -> {Us.short(Nat.add(a, b), N.Out.acts(N.Out.join(x, y))) == True{} : Bool}:
  (%Equal.sym(List<&2, N.Act>, N.Out.acts(N.Out.join(x, y)), List.append(&2, N.Act, N.Out.acts(x), N.Out.acts(y)), Us.acts_join(x, y)) : {Us.short(Nat.add(a, b), _) == True{} : Bool}; Us.short_app(a, b, N.Out.acts(x), N.Out.acts(y), ha, hb))

def Us.short_seal(+ctx: Sec.Nas.Ctx, +prot: Sec.Nas.Protection, +plain: B.Bytes(), mk: B.Bytes() -> N.Act, +room: Bool) -> {Us.short(1n, Gsm.Gsm.Told.acts(N.Out.seal_if(ctx, prot, plain, mk, room))) == True{} : Bool}:
  match room:
    case True{}:
      {==}
    case False{}:
      {==}

def Us.short_told(+key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +psi: U32, +t: Gsm.Tell) -> {Us.short(1n, Gsm.Gsm.Told.acts(Gsm.Gsm.told(key, ue, ctx, psi, t))) == True{} : Bool}:
  match t:
    case Gsm.Reply{sm}:
      Us.short_seal(ctx, Sec.Ciphered{}, Gsm.Gsm.dl_transport(psi, sm), m => N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), key, S.Ue.ran_id(ue), m}, Sec.Nas.Count.room(Sec.Nas.Ctx.dl(ctx)))
    case Gsm.Release{}:
      Us.short_seal(ctx, Sec.Ciphered{}, Gsm.Gsm.release_plain(psi), m => N.PduRelease{S.Ue.assoc(ue), S.Ue.stream(ue), key, S.Ue.ran_id(ue), psi, m}, Sec.Nas.Count.room(Sec.Nas.Ctx.dl(ctx)))

def Us.short_left(+key: U32, +ue: S.Ue, +room: Bool) -> {Us.short(2n, N.Out.left_acts(key, ue, room)) == True{} : Bool}:
  match room:
    case True{}:
      {==}
    case False{}:
      {==}

def Us.short_settled(+key: U32, +ue: S.Ue, +r: N.Told(), +d: N.GOut(), +hr: {Us.short(1n, Gsm.Gsm.Told.acts(r)) == True{} : Bool}, +hd: {Us.short(2n, N.Out.acts(d)) == True{} : Bool}) -> {Us.short(5n, N.Out.acts(Gsm.Gsm.settled(key, ue, Gsm.Gsm.told_then(r, d)))) == True{} : Bool}:
  match r:
    case (+c, +acts):
      Us.short_join(2n, 3n, Gsm.Gsm.ctx_left(key, ue, c, N.Out.room(c)), N.Out.join((S.Keep{}, acts), d), Us.short_left(key, ue, N.Out.room(c)), Us.short_join(1n, 2n, (S.Keep{}, acts), d, hr, hd))

def Us.short_owed(+key: U32, +psi: U32, +t: Gsm.Tell) -> {Us.short(0n, N.Out.acts(Gsm.Gsm.owed(key, psi, t))) == True{} : Bool}:
  match t:
    case Gsm.Reply{sm}:
      {==}
    case Gsm.Release{}:
      {==}

def Us.short_under(+key: U32, +ue: S.Ue, +skey: U32, +s: S.Session, +t: Gsm.Tell, +seq: U32, +c: Maybe<&2, Sec.Nas.Ctx>) -> {Us.short(5n, N.Out.acts(Gsm.Gsm.under_ctx(key, ue, x => Gsm.Gsm.give_up_in(key, ue, skey, s, t, seq, x), c))) == True{} : Bool}:
  match c:
    case None{}:
      Us.short_more(2n, 3n, N.Out.acts(N.Out.join(Gsm.Gsm.owed(key, S.Session.psi(s), t), Up.N4.deletions([(skey, s)], seq))), Us.short_join(0n, 2n, Gsm.Gsm.owed(key, S.Session.psi(s), t), Up.N4.deletions([(skey, s)], seq), Us.short_owed(key, S.Session.psi(s), t), Us.short_dels(skey, s, seq)))
    case Some{+x}:
      Us.short_settled(key, ue, Gsm.Gsm.told(key, ue, x, S.Session.psi(s), t), Up.N4.deletions([(skey, s)], seq), Us.short_told(key, ue, x, S.Session.psi(s), t), Us.short_dels(skey, s, seq))

def Us.short_give(+skey: U32, +s: S.Session, +t: Gsm.Tell, +seq: U32, +n: Nat, +m: Maybe<&2, S.Ue>) -> {Us.short(Nat.add(8n, n), N.Out.acts(Gsm.Gsm.give_up_ue(skey, s, t, seq, m))) == True{} : Bool}:
  match m:
    case None{}:
      Us.short_more(2n, Nat.add(6n, n), N.Out.acts(Up.N4.deletions([(skey, s)], seq)), Us.short_dels(skey, s, seq))
    case Some{+ue}:
      +key = S.Session.ue(s)
      Us.short_more(5n, Nat.add(3n, n), N.Out.acts(Gsm.Gsm.under(key, ue, c => Gsm.Gsm.give_up_in(key, ue, skey, s, t, seq, c))), Us.short_under(key, ue, skey, s, t, seq, S.Phase.ctx(S.Ue.phase(ue))))

def Us.short_after_told(+b: Nat, +acts: List<&2, N.Act>, +r: N.Told(), +ha: {Us.short(1n, acts) == True{} : Bool}, +hr: {Us.short(b, Gsm.Gsm.Told.acts(r)) == True{} : Bool}) -> {Us.short(1n+b, Gsm.Gsm.Told.acts(N.Out.told_after(acts, r))) == True{} : Bool}:
  match r:
    case (c, +more):
      Us.short_app(1n, b, acts, more, ha, hr)

def Us.short_then(+b: Nat, +r: N.Told(), rest: Sec.Nas.Ctx -> N.Told(), +ha: {Us.short(1n, Gsm.Gsm.Told.acts(r)) == True{} : Bool}, hr: @c:Sec.Nas.Ctx -> {Us.short(b, Gsm.Gsm.Told.acts(rest(c))) == True{} : Bool}) -> {Us.short(1n+b, Gsm.Gsm.Told.acts(N.Out.then(r, rest))) == True{} : Bool}:
  match r:
    case (+c, +acts):
      Us.short_after_told(b, acts, rest(c), ha, hr(c))

def Us.short_releases(+key: U32, +assoc: U32, +stream: U32, +ran: B.Bytes(), +held: Maybe<&2, List<&2, U32>>, psis: List<&2, U32>, +ctx: Sec.Nas.Ctx) -> {Us.short(List.length(&2, U32, psis), Gsm.Gsm.Told.acts(Gsm.Gsm.releases_held(key, assoc, stream, ran, held, psis, ctx))) == True{} : Bool}:
  match psis:
    case Nil{}:
      {==}
    case +p <> +more:
      Us.short_then(List.length(&2, U32, more), N.Out.seal(ctx, Sec.Ciphered{}, Gsm.Gsm.release_plain(p), m => Gsm.Gsm.release_in(assoc, stream, key, ran, p, Gsm.Gsm.holds(p, held), m)), c => Gsm.Gsm.releases_held(key, assoc, stream, ran, held, more, c), Us.short_seal(ctx, Sec.Ciphered{}, Gsm.Gsm.release_plain(p), m => Gsm.Gsm.release_in(assoc, stream, key, ran, p, Gsm.Gsm.holds(p, held), m), Sec.Nas.Count.room(Sec.Nas.Ctx.dl(ctx))), +c => Us.short_releases(key, assoc, stream, ran, held, more, c))

def Us.short_end(+key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +switched: List<&2, U32>, +cfg: Maybe<&2, S.Cfg>) -> {Us.short(Nat.add(5n, List.length(&2, U32, released)), N.Out.acts(Gsm.Gsm.switch_end(key, ue, ctx, nh, released, switched, cfg))) == True{} : Bool}:
  match switched cfg:
    case Nil{} None{}:
      {==}
    case Nil{} Some{c}:
      {==}
    case p <> more None{}:
      {==}
    case p <> more Some{c}:
      +r = Gsm.Gsm.releases(key, S.Ue.assoc(ue), S.Ue.stream(ue), S.Ue.ran_id(ue), released, ctx)
      +room = N.Out.room(Gsm.Gsm.Told.ctx(r))
      Us.short_rev(4n, List.length(&2, U32, released), Gsm.Gsm.Told.acts(r), N.TimerCancel{key} <> List.append(&2, N.Act, N.Out.left_acts(key, ue, room), [N.Note{F.Info{}, "NGAP: Path Switch done"}]), Us.short_releases(key, S.Ue.assoc(ue), S.Ue.stream(ue), S.Ue.ran_id(ue), Some{[]}, released, ctx), Us.short_app(2n, 1n, N.Out.left_acts(key, ue, room), [N.Note{F.Info{}, "NGAP: Path Switch done"}], Us.short_left(key, ue, room), {==}))

def Us.short_next(+st: S.State, +key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +switched: List<&2, U32>, +w: Bool) -> {Us.short(Nat.add(5n, List.length(&2, U32, released)), N.Out.acts(Gsm.Gsm.switch_next(st, key, ue, ctx, nh, released, switched, w))) == True{} : Bool}:
  match w:
    case True{}:
      {==}
    case False{}:
      Us.short_end(key, ue, ctx, nh, released, switched, S.State.config(st))

def Us.short_refused_in(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +p: S.Phase) -> {Us.short(Nat.add(8n, List.length(&2, U32, S.Phase.refused(p))), N.Out.acts(Gsm.Gsm.refused_in(st, skey, s, ue, p))) == True{} : Bool}:
  match p:
    case S.Switching{+ctx, +nh, +released}:
      Us.short_join(2n, Nat.add(6n, List.length(&2, U32, released)), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st))), Us.short_dels(skey, s, S.State.pfcp_seq(st)), Us.short_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st))))
    case S.Created{}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Identifying{guard}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Authenticating{guard, av, resynced, supi}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.SecurityMode{guard, ctx, k_amf}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Registered{ctx, nh, released}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Handover{ctx, nh, source, leg, owed}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Renewing{guard, ctx, nh, step}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Releasing{guard}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))

def Us.short_refused(+st: S.State, +skey: U32, +s: S.Session, +m: Maybe<&2, S.Ue>) -> {Us.short(Nat.add(8n, List.length(&2, U32, S.Ue.refused(m))), N.Out.acts(Gsm.Gsm.refused_of(st, skey, s, m))) == True{} : Bool}:
  match m:
    case None{}:
      Us.short_give(skey, s, Gsm.Release{}, S.State.pfcp_seq(st), 0n, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case Some{+ue}:
      Us.short_refused_in(st, skey, s, ue, S.Ue.phase(ue))

def Us.short_lost(+st: S.State, +skey: U32, +s: S.Session, +p: S.SPhase) -> {Us.short(Nat.add(8n, List.length(&2, U32, S.Ue.refused(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st))))), N.Out.acts(Gsm.Gsm.lost(st, skey, s, p))) == True{} : Bool}:
  match p:
    case S.Creating{guard, +pti, accept, request}:
      Us.short_give(skey, s, Gsm.Reply{Gsm.Gsm.reject(S.Session.psi(s), pti, 38)}, S.State.pfcp_seq(st), List.length(&2, U32, S.Ue.refused(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))), Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Setting{guard, pti}:
      Us.short_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Modifying{guard, request}:
      Us.short_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Repointing{guard, request}:
      Us.short_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Active{}:
      Us.short_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))
    case S.Deleting{guard, request}:
      Us.short_refused(st, skey, s, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))

# No guard is stopped but the one of the row gone.
def Us.kept(+o: N.GOut(), +st: S.State, +skey: U32, +k: U32, +hn: {Us.near(skey, N.Out.tx(o)) == True{} : Bool}, +ne: {U32.is_eq(skey, k) == False{} : Bool}, +h: {Tb.Table.has(S.Session, k, S.State.sessions(st)) == True{} : Bool}) -> {Tb.Table.has(S.Session, k, S.State.sessions(S.Tx.apply(N.Out.tx(o), st))) == True{} : Bool}:
  (%Equal.sym(Maybe<&2, S.Session>, Tb.Table.get(S.Session, k, S.State.sessions(S.Tx.apply(N.Out.tx(o), st))), Tb.Table.get(S.Session, k, S.State.sessions(st)), Us.near_other(skey, k, N.Out.tx(o), st, hn, ne)) : {Tb.Table.present(S.Session, _) == True{} : Bool}; h)

def Us.cancel_one(+k: U32, +g: Maybe<&2, S.Guard>) -> {Us.short(1n, N.Guard.cancel(k, g)) == True{} : Bool}:
  match g:
    case None{}:
      {==}
    case Some{x}:
      {==}

def Us.row_one(+k: U32, +s: S.Session, +b: Bool) -> {Us.short(1n, N.Gone.row(k, s, b)) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      Us.cancel_one(k, S.SPhase.guard(S.Session.phase(s)))

def Us.gone_none(xs: Tb.Table(S.Session), +o: N.GOut(), +st: S.State, +skey: U32, +w: S.Session, +hn: {Us.near(skey, N.Out.tx(o)) == True{} : Bool}, +hc: {S.Sessions.clear(skey, w, xs) == True{} : Bool}, +hh: {PGn.Gn.held(xs, S.State.sessions(st)) == True{} : Bool}) -> {N.Gone.cancels(xs, S.State.sessions(S.Tx.apply(N.Out.tx(o), st))) == [] : List<&2, N.Act>}:
  match xs:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +after = S.State.sessions(S.Tx.apply(N.Out.tx(o), st))
      +a = Bool.not(S.SRow.conflicts(skey, w, k, s))
      +b = S.Sessions.clear(skey, w, more)
      +c = Tb.Table.has(S.Session, k, S.State.sessions(st))
      +d = PGn.Gn.held(more, S.State.sessions(st))
      +ne = P.Bool.or_false_l(U32.is_eq(k, skey), S.Session.conflicts(w, s), P.Bool.not_true(S.SRow.conflicts(skey, w, k, s), P.Bool.and_true_l(a, b, hc)))
      +er = PGn.Gn.row(k, s, Tb.Table.has(S.Session, k, after), Us.kept(o, st, skey, k, hn, PL.Lv.u32_ne(skey, k, ne), P.Bool.and_true_l(c, d, hh)))
      (%Equal.sym(List<&2, N.Act>, N.Gone.row(k, s, Tb.Table.has(S.Session, k, after)), [], er) : {List.append(&2, N.Act, _, N.Gone.cancels(more, after)) == [] : List<&2, N.Act>}; Us.gone_none(more, o, st, skey, w, hn, P.Bool.and_true_r(a, b, hc), P.Bool.and_true_r(c, d, hh)))

def Us.one_row(+k: U32, +s: S.Session, +more: Tb.Table(S.Session), +o: N.GOut(), +st: S.State, +skey: U32, +hn: {Us.near(skey, N.Out.tx(o)) == True{} : Bool}, +hc: {S.Sessions.clear(k, s, more) == True{} : Bool}, +hk: {Tb.Table.has(S.Session, k, S.State.sessions(st)) == True{} : Bool}, +hh: {PGn.Gn.held(more, S.State.sessions(st)) == True{} : Bool}, +ih: {Us.short(1n, N.Gone.cancels(more, S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))) == True{} : Bool}, +b: Bool, +eb: {U32.is_eq(skey, k) == b : Bool}) -> {Us.short(1n, N.Gone.cancels((k, s) <> more, S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))) == True{} : Bool}:
  match b:
    case True{}:
      +en = Us.gone_none(more, o, st, skey, s, hn, (%Equal.sym(U32, skey, k, P.U32.eq_of_is_eq(skey, k, eb)) : {S.Sessions.clear(_, s, more) == True{} : Bool}; hc), hh)
      (%Equal.sym(List<&2, N.Act>, N.Gone.cancels(more, S.State.sessions(S.Tx.apply(N.Out.tx(o), st))), [], en) : {Us.short(1n, List.append(&2, N.Act, N.Gone.row(k, s, Tb.Table.has(S.Session, k, S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))), _)) == True{} : Bool}; Us.short_app(1n, 0n, N.Gone.row(k, s, Tb.Table.has(S.Session, k, S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))), [], Us.row_one(k, s, Tb.Table.has(S.Session, k, S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))), {==}))
    case False{}:
      (%Equal.sym(List<&2, N.Act>, N.Gone.row(k, s, Tb.Table.has(S.Session, k, S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))), [], PGn.Gn.row(k, s, Tb.Table.has(S.Session, k, S.State.sessions(S.Tx.apply(N.Out.tx(o), st))), Us.kept(o, st, skey, k, hn, eb, hk))) : {Us.short(1n, List.append(&2, N.Act, _, N.Gone.cancels(more, S.State.sessions(S.Tx.apply(N.Out.tx(o), st))))) == True{} : Bool}; ih)

def Us.gone_one(xs: Tb.Table(S.Session), +o: N.GOut(), +st: S.State, +skey: U32, +hn: {Us.near(skey, N.Out.tx(o)) == True{} : Bool}, +hu: {S.Sessions.unique(xs) == True{} : Bool}, +hh: {PGn.Gn.held(xs, S.State.sessions(st)) == True{} : Bool}) -> {Us.short(1n, N.Gone.cancels(xs, S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +a = S.Sessions.clear(k, s, more)
      +b = S.Sessions.unique(more)
      +c = Tb.Table.has(S.Session, k, S.State.sessions(st))
      +d = PGn.Gn.held(more, S.State.sessions(st))
      +hm = P.Bool.and_true_r(c, d, hh)
      Us.one_row(k, s, more, o, st, skey, hn, P.Bool.and_true_l(a, b, hu), P.Bool.and_true_l(c, d, hh), hm, Us.gone_one(more, o, st, skey, hn, P.Bool.and_true_r(a, b, hu), hm), U32.is_eq(skey, k), {==})

def Us.gone_few(+keeps: Bool, +o: N.GOut(), +st: S.State, +skey: U32, +hn: {Us.near(skey, N.Out.tx(o)) == True{} : Bool}, +hu: {S.Sessions.unique(S.State.sessions(st)) == True{} : Bool}) -> {Us.short(1n, N.Gone.when(keeps, S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)))) == True{} : Bool}:
  match keeps:
    case True{}:
      {==}
    case False{}:
      PGn.Gn.by(g => {Us.short(1n, g) == True{} : Bool}, S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(o), st)), Us.gone_one(S.State.sessions(st), o, st, skey, hn, hu, PGn.Gn.held_self(S.State.sessions(st))))

# What the turn does
# ------------------
def Us.past(+st: S.State, +skey: U32, +s: S.Session, +p: S.SPhase, +h: {S.SPhase.created(p) == True{} : Bool}) -> {Gsm.Gsm.lost(st, skey, s, p) == Gsm.Gsm.refused(st, skey, s) : N.GOut()}:
  match p:
    case S.Creating{guard, +pti, +accept, +request}:
      Empty.absurd({Gsm.Gsm.lost(st, skey, s, S.Creating{guard, pti, accept, request}) == Gsm.Gsm.refused(st, skey, s) : N.GOut()}, P.Refute.bool(h))
    case S.Setting{guard, pti}:
      {==}
    case S.Modifying{guard, request}:
      {==}
    case S.Repointing{guard, request}:
      {==}
    case S.Active{}:
      {==}
    case S.Deleting{guard, request}:
      {==}

def Us.dropped_in(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +p: S.Phase, +h: {Gsm.Gsm.settles(p) == True{} : Bool}) -> {Gsm.Gsm.refused_in(st, skey, s, ue, p) == Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)) : N.GOut()}:
  match p:
    case S.Switching{+ctx, +nh, +released}:
      Empty.absurd({Gsm.Gsm.refused_in(st, skey, s, ue, S.Switching{ctx, nh, released}) == Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)) : N.GOut()}, P.Refute.bool(h))
    case S.Created{}:
      {==}
    case S.Identifying{guard}:
      {==}
    case S.Authenticating{guard, av, resynced, supi}:
      {==}
    case S.SecurityMode{guard, cx, k_amf}:
      {==}
    case S.ContextSetup{guard, cx, nh, response, complete}:
      {==}
    case S.Registered{cx, nh, released}:
      {==}
    case S.Handover{cx, nh, source, leg, owed}:
      {==}
    case S.Renewing{guard, cx, nh, step}:
      {==}
    case S.Releasing{guard}:
      {==}

def Us.refuses_in(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}) -> {Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)) == Gsm.Gsm.refused_in(st, skey, s, ue, S.Ue.phase(ue)) : N.GOut()}:
  Equal.trans(N.GOut(), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Gsm.Gsm.refused(st, skey, s), Gsm.Gsm.refused_in(st, skey, s, ue, S.Ue.phase(ue)), Us.past(st, skey, s, S.Session.phase(s), hc), (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), Some{ue}, eg) : {Gsm.Gsm.refused_of(st, skey, s, _) == Gsm.Gsm.refused_in(st, skey, s, ue, S.Ue.phase(ue)) : N.GOut()}; {==}))

def Us.drops(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +hs: {Gsm.Gsm.settles(S.Ue.phase(ue)) == True{} : Bool}) -> {Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)) == Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)) : N.GOut()}:
  Equal.trans(N.GOut(), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Gsm.Gsm.refused_in(st, skey, s, ue, S.Ue.phase(ue)), Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)), Us.refuses_in(st, skey, s, ue, hc, eg), Us.dropped_in(st, skey, s, ue, S.Ue.phase(ue), hs))

def Us.acts_also(+o: N.GOut(), +n: List<&2, N.Act>) -> {N.Out.acts(N.Out.also(o, n)) == List.append(&2, N.Act, N.Out.acts(o), n) : List<&2, N.Act>}:
  match o:
    case (tx, acts):
      {==}

def Us.turn_drop(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +hs: {Gsm.Gsm.settles(S.Ue.phase(ue)) == True{} : Bool}) -> {N.Out.acts(N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())) == List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st))), Up.N4.turn()) : List<&2, N.Act>}:
  (%Equal.sym(N.GOut(), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)), Us.drops(st, skey, s, ue, hc, eg, hs)) : {N.Out.acts(N.Out.also(_, Up.N4.turn())) == List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st))), Up.N4.turn()) : List<&2, N.Act>}; Us.acts_also(Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)), Up.N4.turn()))

def Us.turn_tells(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +hs: {Gsm.Gsm.settles(S.Ue.phase(ue)) == True{} : Bool}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}) -> Gsm.Gsm.tells_gnb(ue, ctx, s, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())))):
  PSm.Rel.told_at(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), st, skey, s, S.State.pfcp_seq(st), N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()), ue, ctx, {==}, Up.N4.turn(), Us.turn_drop(st, skey, s, ue, hc, eg, hs))(eg, ec)

def Us.no_switch(+p: S.Phase, +ec: {S.Phase.ctx(p) == None{} : Maybe<&2, Sec.Nas.Ctx>}) -> {Gsm.Gsm.settles(p) == True{} : Bool}:
  match p:
    case S.Switching{+cx, +nh, released}:
      Empty.absurd({False{} == True{} : Bool}, P.Refute.none_some(Sec.Nas.Ctx, cx, Equal.sym(Maybe<&2, Sec.Nas.Ctx>, Some{cx}, None{}, ec)))
    case S.Created{}:
      {==}
    case S.Identifying{guard}:
      {==}
    case S.Authenticating{guard, av, resynced, supi}:
      {==}
    case S.SecurityMode{guard, cx, k_amf}:
      {==}
    case S.ContextSetup{guard, cx, nh, response, complete}:
      {==}
    case S.Registered{cx, nh, released}:
      {==}
    case S.Handover{cx, nh, source, leg, owed}:
      {==}
    case S.Renewing{guard, cx, nh, step}:
      {==}
    case S.Releasing{guard}:
      {==}

def Us.turn_owes(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>}, +en: {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>}) -> {S.Ue.owes(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))), S.Session.psi(s)) == True{} : Bool}:
  PSm.Ex.owes(st, Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()), None{}, Up.N4.turn(), PSm.Ex.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()), S.Session.ue(s), S.Session.psi(s), (%Equal.sym(N.GOut(), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Gsm.Gsm.drop(st, skey, s, S.State.pfcp_seq(st)), Us.drops(st, skey, s, ue, hc, eg, Us.no_switch(S.Ue.phase(ue), ec))) : {S.Ue.owes(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, _)))), S.Session.psi(s)) == True{} : Bool}; POw.Ob.drop(st, skey, s, S.State.pfcp_seq(st), ue, ctx, eg, ec, en)))

def Us.sealed(+ue: S.Ue, +s: S.Session, +keys: Sec.Nas.Keys, +dl: Sec.Nas.Count, +ul: Maybe<&2, Sec.Nas.Count>, +pti: U32, +hr: {Sec.Nas.Count.room(dl) == True{} : Bool}) -> {Gsm.Gsm.told(S.Session.ue(s), ue, Sec.Ctx{keys, dl, ul}, S.Session.psi(s), Gsm.Reply{Gsm.Gsm.reject(S.Session.psi(s), pti, 38)}) == (Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]) : N.Told()}:
  (%Equal.sym(Bool, Sec.Nas.Count.room(dl), True{}, hr) : {N.Out.seal_if(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)), m => N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), m}, _) == (Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]) : N.Told()}; {==})

def Us.lost_sealed(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +keys: Sec.Nas.Keys, +dl: Sec.Nas.Count, +ul: Maybe<&2, Sec.Nas.Count>, +guard: S.Guard, +pti: U32, +accept: Sm.Sm, +request: B.Bytes(), +ep: {S.Session.phase(s) == S.Creating{guard, pti, accept, request} : S.SPhase}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == Some{Sec.Ctx{keys, dl, ul}} : Maybe<&2, Sec.Nas.Ctx>}, +hr: {Sec.Nas.Count.room(dl) == True{} : Bool}) -> {Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)) == Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))) : N.GOut()}:
  (%Equal.sym(S.SPhase, S.Session.phase(s), S.Creating{guard, pti, accept, request}, ep) : {Gsm.Gsm.lost(st, skey, s, _) == Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))) : N.GOut()}; (%Equal.sym(Maybe<&2, S.Ue>, Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)), Some{ue}, eg) : {Gsm.Gsm.give_up_ue(skey, s, Gsm.Reply{Gsm.Gsm.reject(S.Session.psi(s), pti, 38)}, S.State.pfcp_seq(st), _) == Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))) : N.GOut()}; (%Equal.sym(Maybe<&2, Sec.Nas.Ctx>, S.Phase.ctx(S.Ue.phase(ue)), Some{Sec.Ctx{keys, dl, ul}}, ec) : {Gsm.Gsm.under_ctx(S.Session.ue(s), ue, c => Gsm.Gsm.give_up_in(S.Session.ue(s), ue, skey, s, Gsm.Reply{Gsm.Gsm.reject(S.Session.psi(s), pti, 38)}, S.State.pfcp_seq(st), c), _) == Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))) : N.GOut()}; (%Equal.sym(N.Told(), Gsm.Gsm.told(S.Session.ue(s), ue, Sec.Ctx{keys, dl, ul}, S.Session.psi(s), Gsm.Reply{Gsm.Gsm.reject(S.Session.psi(s), pti, 38)}), (Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Us.sealed(ue, s, keys, dl, ul, pti, hr)) : {Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then(_, Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))) == Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))) : N.GOut()}; {==}))))

def Us.turn_rejects(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +keys: Sec.Nas.Keys, +dl: Sec.Nas.Count, +ul: Maybe<&2, Sec.Nas.Count>, +guard: S.Guard, +pti: U32, +accept: Sm.Sm, +request: B.Bytes(), +ep: {S.Session.phase(s) == S.Creating{guard, pti, accept, request} : S.SPhase}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ec: {S.Phase.ctx(S.Ue.phase(ue)) == Some{Sec.Ctx{keys, dl, ul}} : Maybe<&2, Sec.Nas.Ctx>}, +hr: {Sec.Nas.Count.room(dl) == True{} : Bool}) -> Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) == List.append(&2, N.Act, pre, N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))} <> post) : List<&2, N.Act>}>>:
  +r : N.Told() = (Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}])
  +t : List<&2, N.Act> = N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))
  +l = N.Out.left_acts(S.Session.ue(s), ue, N.Out.room(Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38))))))
  +post = List.append(&2, N.Act, N.Out.acts(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st))), t)
  +e1 = Us.turn_acts(st, skey, s)
  +e2 = Equal.cong(N.GOut(), List<&2, N.Act>, o => List.append(&2, N.Act, N.Out.acts(o), N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))), Us.lost_sealed(st, skey, s, ue, keys, dl, ul, guard, pti, accept, request, ep, eg, ec, hr))
  +e3 = PSm.Rel.tells_r(ue, Sec.Ctx{keys, dl, ul}, s, r, Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), t)
  +e4 = Us.app1(l, N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}, post)
  (l, (post, Equal.trans(List<&2, N.Act>, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))), List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), t), List.append(&2, N.Act, l, N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))} <> post), e1, Equal.trans(List<&2, N.Act>, List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), t), List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st))))), t), List.append(&2, N.Act, l, N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))} <> post), e2, Equal.trans(List<&2, N.Act>, List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.settled(S.Session.ue(s), ue, Gsm.Gsm.told_then((Sec.Nas.Protected.ctx(Sec.Nas.protect(Sec.Ctx{keys, dl, ul}, Sec.Ciphered{}, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))), [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st))))), t), List.append(&2, N.Act, List.append(&2, N.Act, l, [N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))}]), post), List.append(&2, N.Act, l, N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))} <> post), e3, e4)))))

def Us.switch_is(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ew: {S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase}, +w: Bool, +hw: {Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == w : Bool}) -> {Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)) == N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), w)) : N.GOut()}:
  Equal.trans(N.GOut(), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Gsm.Gsm.refused_in(st, skey, s, ue, S.Ue.phase(ue)), N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), w)), Us.refuses_in(st, skey, s, ue, hc, eg), (%Equal.sym(S.Phase, S.Ue.phase(ue), S.Switching{ctx, nh, released}, ew) : {Gsm.Gsm.refused_in(st, skey, s, ue, _) == N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), w)) : N.GOut()}; (%Equal.sym(Bool, Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)), w, hw) : {N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), _)) == N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), w)) : N.GOut()}; {==})))

def Us.end_none(+key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +cfg: Maybe<&2, S.Cfg>) -> {Gsm.Gsm.switch_end(key, ue, ctx, nh, released, [], cfg) == Gsm.Gsm.switch_failed(key, ue, List.append(&2, U32, released, [])) : N.GOut()}:
  match cfg:
    case None{}:
      {==}
    case Some{c}:
      {==}

# The context after the deletion and an outcome that rephases it.
def Us.phase_after(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +q: S.Phase, +acts: List<&2, N.Act>, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +e: {Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)) == N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), (S.Rephase{S.Session.ue(s), q, None{}}, acts)) : N.GOut()}) -> {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == Some{S.Ue.with_phase(ue, q)} : Maybe<&2, S.Ue>}:
  +b : N.GOut() = (S.Rephase{S.Session.ue(s), q, None{}}, acts)
  +o = N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), b)
  (%Equal.sym(Tb.Table(S.Ue), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())))), PT.Tk.ues(N.Out.tx(N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), S.State.ues(st)), PT.Tk.render(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) : {Tb.Table.get(S.Ue, S.Session.ue(s), _) == Some{S.Ue.with_phase(ue, q)} : Maybe<&2, S.Ue>}; (%Equal.sym(S.Tx, N.Out.tx(N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), Us.tx_also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())) : {Tb.Table.get(S.Ue, S.Session.ue(s), PT.Tk.ues(_, S.State.ues(st))) == Some{S.Ue.with_phase(ue, q)} : Maybe<&2, S.Ue>}; (%Equal.sym(N.GOut(), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), o, e) : {Tb.Table.get(S.Ue, S.Session.ue(s), PT.Tk.ues(N.Out.tx(_), S.State.ues(st))) == Some{S.Ue.with_phase(ue, q)} : Maybe<&2, S.Ue>}; (%Equal.sym(S.Tx, N.Out.tx(o), S.Both{N.Out.tx(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st))), N.Out.tx(b)}, PW.Out.tx_join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), b)) : {Tb.Table.get(S.Ue, S.Session.ue(s), PT.Tk.ues(_, S.State.ues(st))) == Some{S.Ue.with_phase(ue, q)} : Maybe<&2, S.Ue>}; (%Equal.sym(Tb.Table(S.Ue), PT.Tk.ues(N.Out.tx(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st))), S.State.ues(st)), S.State.ues(st), PT.Tk.ues_deletions([(skey, s)], S.State.pfcp_seq(st), S.State.ues(st))) : {Tb.Table.get(S.Ue, S.Session.ue(s), PT.Tk.ues(N.Out.tx(b), _)) == Some{S.Ue.with_phase(ue, q)} : Maybe<&2, S.Ue>}; PT.Rephase.self(S.Session.ue(s), q, None{}, ue, S.State.ues(st), eg))))))

def Us.turn_waits(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ew: {S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase}, +hw: {Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == True{} : Bool}) -> {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == Some{S.Ue.with_phase(ue, S.Switching{ctx, nh, S.Session.psi(s) <> released})} : Maybe<&2, S.Ue>}:
  Us.phase_after(st, skey, s, ue, S.Switching{ctx, nh, S.Session.psi(s) <> released}, [], eg, Us.switch_is(st, skey, s, ue, ctx, nh, released, hc, eg, ew, True{}, hw))

def Us.switch_over(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ew: {S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase}, +hw: {Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == False{} : Bool}, +hn: {Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)) == [] : List<&2, U32>}) -> {Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)) == N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, []))) : N.GOut()}:
  Equal.trans(N.GOut(), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_next(st, S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), False{})), N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, []))), Us.switch_is(st, skey, s, ue, ctx, nh, released, hc, eg, ew, False{}, hw), (%Equal.sym(List<&2, U32>, Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)), [], hn) : {N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_end(S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, _, S.State.config(st))) == N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, []))) : N.GOut()}; (%Equal.sym(N.GOut(), Gsm.Gsm.switch_end(S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, [], S.State.config(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, [])), Us.end_none(S.Session.ue(s), ue, ctx, nh, S.Session.psi(s) <> released, S.State.config(st))) : {N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), _) == N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, []))) : N.GOut()}; {==})))

def Us.turn_fails(+st: S.State, +skey: U32, +s: S.Session, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +nh: S.Nh, +released: List<&2, U32>, +hc: {S.SPhase.created(S.Session.phase(s)) == True{} : Bool}, +eg: {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>}, +ew: {S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase}, +hw: {Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == False{} : Bool}, +hn: {Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)) == [] : List<&2, U32>}) -> {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == Some{S.Ue.with_phase(ue, S.Releasing{S.Guard{0}})} : Maybe<&2, S.Ue>} & Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) == List.append(&2, N.Act, pre, List.append(&2, N.Act, [N.SwitchFail{S.Ue.assoc(ue), S.Ue.stream(ue), Some{S.Session.ue(s)}, N.Ngap.big(S.Session.ue(s)), S.Ue.ran_id(ue), List.append(&2, U32, S.Session.psi(s) <> released, []), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}], post)) : List<&2, N.Act>}>>:
  +e = Us.switch_over(st, skey, s, ue, ctx, nh, released, hc, eg, ew, hw, hn)
  +t : List<&2, N.Act> = N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))
  +d = N.Out.acts(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)))
  +f = N.Out.acts(Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, [])))
  +post : List<&2, N.Act> = N.TimerStart{Some{S.Session.ue(s)}, S.Session.ue(s), N.Ue.guard_ms()} <> N.Note{F.Warn{}, "NGAP: Path Switch failed; UE released"} <> t
  +e2 = Equal.cong(N.GOut(), List<&2, N.Act>, o => List.append(&2, N.Act, N.Out.acts(o), N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, []))), e)
  +e3 = Equal.cong(List<&2, N.Act>, List<&2, N.Act>, x => List.append(&2, N.Act, x, N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))), N.Out.acts(N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, [])))), List.append(&2, N.Act, d, f), Us.acts_join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, []))))
  +e4 = Equal.sym(List<&2, N.Act>, List.append(&2, N.Act, d, List.append(&2, N.Act, f, t)), List.append(&2, N.Act, List.append(&2, N.Act, d, f), t), PL.Lv.app_assoc(d, f, t))
  +z = List.append(&2, N.Act, d, List.append(&2, N.Act, f, t))
  (Us.phase_after(st, skey, s, ue, S.Releasing{S.Guard{0}}, N.Out.acts(Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, []))), eg, e), (d, (post, Equal.trans(List<&2, N.Act>, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))), List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), t), z, Us.turn_acts(st, skey, s), Equal.trans(List<&2, N.Act>, List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), t), List.append(&2, N.Act, N.Out.acts(N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, [])))), t), z, e2, Equal.trans(List<&2, N.Act>, List.append(&2, N.Act, N.Out.acts(N.Out.join(Up.N4.deletions([(skey, s)], S.State.pfcp_seq(st)), Gsm.Gsm.switch_failed(S.Session.ue(s), ue, List.append(&2, U32, S.Session.psi(s) <> released, [])))), t), List.append(&2, N.Act, List.append(&2, N.Act, d, f), t), z, e3, e4))))))

def Us.turn_few(+st: S.State, +skey: U32, +s: S.Session, +hu: {S.Sessions.unique(S.State.sessions(st)) == True{} : Bool}) -> {Nat.is_le(List.length(&2, N.Act, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())))), Nat.add(10n, List.length(&2, U32, S.Ue.refused(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))))) == True{} : Bool}:
  +n = Nat.add(8n, List.length(&2, U32, S.Ue.refused(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))))
  +xs = N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))
  +t : List<&2, N.Act> = N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))
  (%Equal.sym(List<&2, N.Act>, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))), List.append(&2, N.Act, xs, t), Us.turn_acts(st, skey, s)) : {Nat.is_le(List.length(&2, N.Act, _), Nat.add(2n, n)) == True{} : Bool}; Us.short_is(Nat.add(2n, n), List.append(&2, N.Act, xs, t), Us.short_rev(2n, n, xs, t, Us.short_lost(st, skey, s, S.Session.phase(s)), Us.short_app(1n, 1n, [N.TimerStart{None{}, 0, 2}], N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st))), {==}, Us.gone_few(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), st, skey, Us.near_lost(st, skey, s, S.Session.phase(s)), hu)))))

def Us.live(+st: S.State, +skey: U32, +s: S.Session, +em: {S.Sessions.living(S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}) -> {S.SPhase.live(S.Session.phase(s)) == True{} : Bool}:
  (%em : {PL.Lv.lives(_) == True{} : Bool}; PL.Lv.lives_living(S.State.sessions(st)))

def Us.turn_runs(+st: S.State, +skey: U32, +s: S.Session, +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}) -> {N.Acts.runs(0, 2, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())))) == True{} : Bool}:
  (%Equal.sym(List<&2, N.Act>, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))), List.append(&2, N.Act, N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), N.TimerStart{None{}, 0, 2} <> N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)))), Us.turn_acts(st, skey, s)) : {N.Acts.runs(0, 2, _) == True{} : Bool}; Us.runs(N.Out.acts(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), 2, N.Gone.when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st))), Us.gone_when(S.Tx.keeps_sessions(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)))), S.State.sessions(st), S.State.sessions(S.Tx.apply(N.Out.tx(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s))), st)), ez)))

def Us.turn(+st: S.State, +skey: U32, +s: S.Session, +j: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, +keys: Sec.Nas.Keys, +dl: Sec.Nas.Count, +ul: Maybe<&2, Sec.Nas.Count>, +nh: S.Nh, +released: List<&2, U32>, +guard: S.Guard, +pti: U32, +accept: Sm.Sm, +request: B.Bytes(), +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}, +el: {S.N4.link(S.State.n4(st)) == S.Clearing{} : S.Link}, +em: {S.Sessions.living(S.State.sessions(st)) == Some{(skey, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}, h: PSm.Rel.Law(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())), skey, s)) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == S.Clearing{} : S.Link} & {N.Acts.runs(0, 2, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())))) == True{} : Bool} & {S.Sessions.each(skey, S.SFresh{}, S.State.sessions(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == True{} : Bool} & ({U32.is_eq(skey, j) == False{} : Bool} -> {Tb.Table.get(S.Session, j, S.State.sessions(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == Tb.Table.get(S.Session, j, S.State.sessions(st)) : Maybe<&2, S.Session>}) & ({S.Session.known(s) == False{} : Bool} -> {Tb.Table.get(S.Session, skey, S.State.sessions(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == None{} : Maybe<&2, S.Session>}) & ({S.Session.known(s) == True{} : Bool} -> Up.N4.deleted(skey, s, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) & ({S.Sessions.unique(S.State.sessions(st)) == True{} : Bool} -> {Nat.is_le(List.length(&2, N.Act, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn())))), Nat.add(10n, List.length(&2, U32, S.Ue.refused(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))))) == True{} : Bool}) & ({Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>} -> ({S.SPhase.created(S.Session.phase(s)) == True{} : Bool} -> {S.Phase.ctx(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>} -> {Gsm.Gsm.settles(S.Ue.phase(ue)) == True{} : Bool} -> Gsm.Gsm.tells_gnb(ue, ctx, s, K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) & ({S.SPhase.created(S.Session.phase(s)) == True{} : Bool} -> {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>} -> {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>} -> {S.Ue.owes(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))), S.Session.psi(s)) == True{} : Bool}) & ({S.Session.phase(s) == S.Creating{guard, pti, accept, request} : S.SPhase} -> {S.Phase.ctx(S.Ue.phase(ue)) == Some{Sec.Ctx{keys, dl, ul}} : Maybe<&2, Sec.Nas.Ctx>} -> {Sec.Nas.Count.room(dl) == True{} : Bool} -> Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) == List.append(&2, N.Act, pre, N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))} <> post) : List<&2, N.Act>}>>) & ({S.SPhase.created(S.Session.phase(s)) == True{} : Bool} -> {S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase} -> ({Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == True{} : Bool} -> {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == Some{S.Ue.with_phase(ue, S.Switching{ctx, nh, S.Session.psi(s) <> released})} : Maybe<&2, S.Ue>}) & ({Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == False{} : Bool} -> {Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)) == [] : List<&2, U32>} -> {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))))) == Some{S.Ue.with_phase(ue, S.Releasing{S.Guard{0}})} : Maybe<&2, S.Ue>} & Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {K.Kernel.actions(N.Step.of(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()))) == List.append(&2, N.Act, pre, List.append(&2, N.Act, [N.SwitchFail{S.Ue.assoc(ue), S.Ue.stream(ue), Some{S.Session.ue(s)}, N.Ngap.big(S.Session.ue(s)), S.Ue.ran_id(ue), List.append(&2, U32, S.Session.psi(s) <> released, []), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}], post)) : List<&2, N.Act>}>>))):
  (g, (n, d)) = h
  (Us.turn_link(st, skey, s, el), (Us.turn_runs(st, skey, s, ez), (g, (+ne => Us.turn_other(st, skey, s, j, ne), (n, (k => d(k, Us.live(st, skey, s, em)), (+hu => Us.turn_few(st, skey, s, hu), +eg => (+hc => +ec => +hs => Us.turn_tells(st, skey, s, ue, ctx, hc, eg, hs, ec), (+hc => +ec => +en => Us.turn_owes(st, skey, s, ue, ctx, hc, eg, ec, en), (+ep => +ec => +hr => Us.turn_rejects(st, skey, s, ue, keys, dl, ul, guard, pti, accept, request, ep, eg, ec, hr), +hc => +ew => (+hw => Us.turn_waits(st, skey, s, ue, ctx, nh, released, hc, eg, ew, hw), +hw => +hn => Us.turn_fails(st, skey, s, ue, ctx, nh, released, hc, eg, ew, hw, hn))))))))))))

def L.smf.upf.sessions_lost(st, entropy, skey, s, j, ue, ctx, keys, dl, ul, nh, released, guard, pti, accept, request, et, ez, el):
  (+en => (%Equal.sym(N.Step(), K.Kernel.step(st, F.TimerFired{0}, entropy), N.Step.of(st, Gsm.Gsm.clear(st, None{})), Us.turns(st, entropy, None{}, et, ez, el, en)) : Us.Beats(st, _); Us.is_clear(st)), +em => (%Equal.sym(N.Step(), K.Kernel.step(st, F.TimerFired{0}, entropy), N.Step.of(st, Gsm.Gsm.clear(st, Some{(skey, s)})), Us.turns(st, entropy, Some{(skey, s)}, et, ez, el, em)) : {S.N4.link(S.State.n4(K.Kernel.state(_))) == S.Clearing{} : S.Link} & {N.Acts.runs(0, 2, K.Kernel.actions(_)) == True{} : Bool} & {S.Sessions.each(skey, S.SFresh{}, S.State.sessions(K.Kernel.state(_))) == True{} : Bool} & ({U32.is_eq(skey, j) == False{} : Bool} -> {Tb.Table.get(S.Session, j, S.State.sessions(K.Kernel.state(_))) == Tb.Table.get(S.Session, j, S.State.sessions(st)) : Maybe<&2, S.Session>}) & ({S.Session.known(s) == False{} : Bool} -> {Tb.Table.get(S.Session, skey, S.State.sessions(K.Kernel.state(_))) == None{} : Maybe<&2, S.Session>}) & ({S.Session.known(s) == True{} : Bool} -> Up.N4.deleted(skey, s, K.Kernel.actions(_))) & ({S.Sessions.unique(S.State.sessions(st)) == True{} : Bool} -> {Nat.is_le(List.length(&2, N.Act, K.Kernel.actions(_)), Nat.add(10n, List.length(&2, U32, S.Ue.refused(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)))))) == True{} : Bool}) & ({Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(st)) == Some{ue} : Maybe<&2, S.Ue>} -> ({S.SPhase.created(S.Session.phase(s)) == True{} : Bool} -> {S.Phase.ctx(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>} -> {Gsm.Gsm.settles(S.Ue.phase(ue)) == True{} : Bool} -> Gsm.Gsm.tells_gnb(ue, ctx, s, K.Kernel.actions(_))) & ({S.SPhase.created(S.Session.phase(s)) == True{} : Bool} -> {S.Phase.ctx(S.Ue.phase(ue)) == None{} : Maybe<&2, Sec.Nas.Ctx>} -> {S.Phase.nas(S.Ue.phase(ue)) == Some{ctx} : Maybe<&2, Sec.Nas.Ctx>} -> {S.Ue.owes(Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(_))), S.Session.psi(s)) == True{} : Bool}) & ({S.Session.phase(s) == S.Creating{guard, pti, accept, request} : S.SPhase} -> {S.Phase.ctx(S.Ue.phase(ue)) == Some{Sec.Ctx{keys, dl, ul}} : Maybe<&2, Sec.Nas.Ctx>} -> {Sec.Nas.Count.room(dl) == True{} : Bool} -> Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {K.Kernel.actions(_) == List.append(&2, N.Act, pre, N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), Sec.Nas.seal(keys, Sec.Ciphered{}, Sec.Nas.downlink(), dl, Gsm.Gsm.dl_transport(S.Session.psi(s), Gsm.Gsm.reject(S.Session.psi(s), pti, 38)))} <> post) : List<&2, N.Act>}>>) & ({S.SPhase.created(S.Session.phase(s)) == True{} : Bool} -> {S.Ue.phase(ue) == S.Switching{ctx, nh, released} : S.Phase} -> ({Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == True{} : Bool} -> {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(_))) == Some{S.Ue.with_phase(ue, S.Switching{ctx, nh, S.Session.psi(s) <> released})} : Maybe<&2, S.Ue>}) & ({Gsm.Gsm.waits(S.Session.ue(s), skey, S.State.sessions(st)) == False{} : Bool} -> {Gsm.Gsm.active_psis(S.Session.ue(s), S.State.sessions(st)) == [] : List<&2, U32>} -> {Tb.Table.get(S.Ue, S.Session.ue(s), S.State.ues(K.Kernel.state(_))) == Some{S.Ue.with_phase(ue, S.Releasing{S.Guard{0}})} : Maybe<&2, S.Ue>} & Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {K.Kernel.actions(_) == List.append(&2, N.Act, pre, List.append(&2, N.Act, [N.SwitchFail{S.Ue.assoc(ue), S.Ue.stream(ue), Some{S.Session.ue(s)}, N.Ngap.big(S.Session.ue(s)), S.Ue.ran_id(ue), List.append(&2, U32, S.Session.psi(s) <> released, []), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}, N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), S.Session.ue(s), S.Ue.ran_id(ue), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())}], post)) : List<&2, N.Act>}>>))); Us.turn(st, skey, s, j, ue, ctx, keys, dl, ul, nh, released, guard, pti, accept, request, ez, el, em, PSm.Rel.step(st, N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()), skey, s, PSm.Ex.spec(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), N.Out.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()), skey, s, None{}, Up.N4.turn(), PSm.Ex.also(Gsm.Gsm.lost(st, skey, s, S.Session.phase(s)), Up.N4.turn()), Us.spec_lost(st, skey, s, S.Session.phase(s)))))))

# A new request on timer 0
# ------------------------
def Us.Sends(+st: S.State, +req: S.Req, +request: B.Bytes(), +notes: List<&2, N.Act>, +o: N.Step()) -> Type:
  {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Waiting{req, request, S.State.pfcp_seq(st), 0} : S.Link} & {K.Kernel.actions(o) == N.Pfcp{None{}, request} <> N.TimerStart{None{}, 0, Up.N4.t1_ms()} <> notes : List<&2, N.Act>} & {S.State.pfcp_seq(K.Kernel.state(o)) == U32.add(S.State.pfcp_seq(st), 1) : U32}

def Us.kept_seq(+x: S.State, +l: S.Link) -> {S.State.pfcp_seq(S.Tx.apply(S.Aside{S.SetLink{l}}, x)) == S.State.pfcp_seq(x) : U32}:
  match x:
    case S.State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      {==}

def Us.sent_on(-Q: N.Step() -> Type, +st: S.State, +entropy: B.Bytes(), +l: S.Link, +et: {Tb.Table.get(S.Ue, 0, S.State.ues(st)) == None{} : Maybe<&2, S.Ue>}, +ez: {Tb.Table.get(S.Session, 0, S.State.sessions(st)) == None{} : Maybe<&2, S.Session>}, +el: {S.N4.link(S.State.n4(st)) == l : S.Link}, h: Q(N.Step.of(st, Gsm.Gsm.node_fired(st, l)))) -> Q(K.Kernel.step(st, F.TimerFired{0}, entropy)):
  (%Equal.sym(N.Step(), K.Kernel.step(st, F.TimerFired{0}, entropy), N.Step.of(st, Gsm.Gsm.node_fired(st, l)), Us.fires(st, entropy, l, et, ez, el)) : Q(_); h)

def L.smf.upf.timer_requests(st, entropy, h, known, request, q, resent, cfg, et, ez):
  (+el => Us.sent_on(o => Us.Sends(st, S.Heartbeat{Some{h}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [], o), st, entropy, S.Up{h}, et, ez, el, (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Heartbeat{Some{h}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), ({==}, Us.spent(st, S.Waiting{S.Heartbeat{Some{h}}, Up.N4.heartbeat(1, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0})))),
   +el => +eg => Us.sent_on(o => Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [], o), st, entropy, S.Paused{}, et, ez, el, (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, eg) : Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [], N.Step.of(st, Up.N4.asked(st, S.State.pfcp_seq(st), 1, _))); (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), ({==}, Us.spent(st, S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}))))),
   +el => +er => +eg => Us.sent_on(o => Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.Note{F.Warn{}, "PFCP: no Heartbeat Response; association with the UPF lost"}], o), st, entropy, S.Waiting{S.Heartbeat{known}, request, q, resent}, et, ez, el, (%Equal.sym(Bool, U32.is_lt(resent, Up.N4.n1()), False{}, er) : Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.Note{F.Warn{}, "PFCP: no Heartbeat Response; association with the UPF lost"}], N.Step.of(st, Up.N4.again(st, S.Heartbeat{known}, request, q, resent, _))); (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, eg) : Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.Note{F.Warn{}, "PFCP: no Heartbeat Response; association with the UPF lost"}], N.Step.of(st, N.Out.also(Up.N4.asked(st, S.State.pfcp_seq(st), 1, _), [N.Note{F.Warn{}, "PFCP: no Heartbeat Response; association with the UPF lost"}]))); (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), ({==}, Us.spent(st, S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0})))))))

# Association Update Response (kind 8) and probe retries
# ------------------------------------------------------
def Us.probe_step(+st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 8 : U32}) -> {K.Kernel.step(st, F.PfcpData{len, bytes}, entropy) == N.Step.of(st, Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg)) : N.Step()}:
  (%Us.read(st, entropy, len, bytes, msg, rest, em) : {_ == N.Step.of(st, Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg)) : N.Step()}; (%Equal.sym(N.GOut(), Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), U32.is_eq(Pf.Msg.kind(msg), 1)), Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg), Us.probed_out(st, msg, ek)) : {N.Step.of(st, _) == N.Step.of(st, Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg)) : N.Step()}; {==}))

def Us.probe_at(-Q: N.Step() -> Type, +st: S.State, +entropy: B.Bytes(), +len: U32, +bytes: B.Bytes(), +msg: Pf.Msg, +rest: B.Bytes(), +h: U32, +request: B.Bytes(), +q: U32, +resent: U32, +em: {Pf.Msg.read(bytes) == Done{(msg, rest)} : B.Read(Pf.Msg)}, +ek: {Pf.Msg.kind(msg) == 8 : U32}, +el: {S.N4.link(S.State.n4(st)) == S.Waiting{S.Probe{h}, request, q, resent} : S.Link}, +eq: {U32.and(16777215, q) == Pf.Msg.seq(msg) : U32}, +c: Maybe<&2, U32>, +ec: {Up.N4.cause(msg) == c : Maybe<&2, U32>}, f: Q(N.Step.of(st, Up.N4.probe_answer(st, h, c, Up.N4.accepted(c))))) -> Q(K.Kernel.step(st, F.PfcpData{len, bytes}, entropy)):
  (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg)), Us.probe_step(st, entropy, len, bytes, msg, rest, em, ek)) : Q(_); (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Probe{h}, request, q, resent}, el) : Q(N.Step.of(st, Up.N4.probe_for(st, _, msg))); (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), True{}, Us.same_seq(Pf.Msg.seq(msg), q, eq)) : Q(N.Step.of(st, Up.N4.probe_seq(st, h, msg, _))); (%Equal.sym(Maybe<&2, U32>, Up.N4.cause(msg), c, ec) : Q(N.Step.of(st, Up.N4.probe_answer(st, h, _, Up.N4.accepted(_)))); f))))

def Us.probe_gone(+st: S.State, +h: U32, +cfg: S.Cfg, +eg: {S.State.config(st) == Some{cfg} : Maybe<&2, S.Cfg>}) -> Us.Gone(st, cfg, N.Step.of(st, Up.N4.probe_answer(st, h, Some{72}, False{}))):
  (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, eg) : Us.Gone(st, cfg, N.Step.of(st, N.Out.also(Up.N4.asked(st, S.State.pfcp_seq(st), 1, _), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}]))); (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), (Us.sends_more(Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}]), Us.spent(st, S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}))))

def Us.probe_other_up(+st: S.State, +h: U32, +c: U32, +na: {Up.N4.accepted(Some{c}) == False{} : Bool}, +ng: {Up.N4.none_there(Some{c}) == False{} : Bool}) -> {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.probe_answer(st, h, Some{c}, Up.N4.accepted(Some{c})))))) == S.Up{h} : S.Link} & {N.Acts.runs(0, Up.N4.heartbeat_ms(), K.Kernel.actions(N.Step.of(st, Up.N4.probe_answer(st, h, Some{c}, Up.N4.accepted(Some{c}))))) == True{} : Bool}:
  (%Equal.sym(Bool, Up.N4.accepted(Some{c}), False{}, na) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.probe_answer(st, h, Some{c}, _))))) == S.Up{h} : S.Link} & {N.Acts.runs(0, Up.N4.heartbeat_ms(), K.Kernel.actions(N.Step.of(st, Up.N4.probe_answer(st, h, Some{c}, _)))) == True{} : Bool}; (%Equal.sym(Bool, Up.N4.none_there(Some{c}), False{}, ng) : {S.N4.link(S.State.n4(K.Kernel.state(N.Step.of(st, Up.N4.probe_refused(st, h, Some{c}, _))))) == S.Up{h} : S.Link} & {N.Acts.runs(0, Up.N4.heartbeat_ms(), K.Kernel.actions(N.Step.of(st, Up.N4.probe_refused(st, h, Some{c}, _)))) == True{} : Bool}; (Us.set(st, S.Up{h}), {==})))

def Us.ProbeRetry(+st: S.State, +h: U32, +request: B.Bytes(), +q: U32, +resent: U32, +o: N.Step()) -> Type:
  {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Waiting{S.Probe{h}, request, q, U32.add(resent, 1)} : S.Link} & {K.Kernel.actions(o) == [N.Pfcp{None{}, request}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}] : List<&2, N.Act>} & {S.State.pfcp_seq(K.Kernel.state(o)) == S.State.pfcp_seq(st) : U32}

def L.smf.upf.probe_answered(st, entropy, len, bytes, msg, rest, h, c, request, q, resent, cfg, et, ez, el):
  (+em => +ek => (
    +eq => (%Equal.sym(N.Step(), K.Kernel.step(st, F.PfcpData{len, bytes}, entropy), N.Step.of(st, Up.N4.probe_for(st, S.N4.link(S.State.n4(st)), msg)), Us.probe_step(st, entropy, len, bytes, msg, rest, em, ek)) : {_ == (st, []) : N.Step()}; (%Equal.sym(S.Link, S.N4.link(S.State.n4(st)), S.Waiting{S.Probe{h}, request, q, resent}, el) : {N.Step.of(st, Up.N4.probe_for(st, _, msg)) == (st, []) : N.Step()}; (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), False{}, eq) : {N.Step.of(st, Up.N4.probe_seq(st, h, msg, _)) == (st, []) : N.Step()}; {==}))),
    +eq => (
      +ec => Us.probe_at(o => {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Up{h} : S.Link} & {N.Acts.runs(0, Up.N4.heartbeat_ms(), K.Kernel.actions(o)) == True{} : Bool}, st, entropy, len, bytes, msg, rest, h, request, q, resent, em, ek, el, eq, Some{1}, ec, (Us.set(st, S.Up{h}), {==})),
      +ec => +eg => Us.probe_at(o => Us.Gone(st, cfg, o), st, entropy, len, bytes, msg, rest, h, request, q, resent, em, ek, el, eq, Some{72}, ec, Us.probe_gone(st, h, cfg, eg)),
      +ec => Us.probe_at(o => {o == (st, [N.Note{F.Warn{}, "PFCP: Association Update Response without Cause; discarded"}]) : N.Step()}, st, entropy, len, bytes, msg, rest, h, request, q, resent, em, ek, el, eq, None{}, ec, {==}),
      +ec => +na => +ng => Us.probe_at(o => {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Up{h} : S.Link} & {N.Acts.runs(0, Up.N4.heartbeat_ms(), K.Kernel.actions(o)) == True{} : Bool}, st, entropy, len, bytes, msg, rest, h, request, q, resent, em, ek, el, eq, Some{c}, ec, Us.probe_other_up(st, h, c, na, ng)))),
   +er => Us.sent_on(o => Us.ProbeRetry(st, h, request, q, resent, o), st, entropy, S.Waiting{S.Probe{h}, request, q, resent}, et, ez, el, (%Equal.sym(Bool, U32.is_lt(resent, Up.N4.n1()), True{}, er) : Us.ProbeRetry(st, h, request, q, resent, N.Step.of(st, Up.N4.again(st, S.Probe{h}, request, q, resent, _))); (Us.set(st, S.Waiting{S.Probe{h}, request, q, U32.add(resent, 1)}), ({==}, Us.kept_seq(st, S.Waiting{S.Probe{h}, request, q, U32.add(resent, 1)}))))),
   +er => +eg => Us.sent_on(o => Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.Note{F.Warn{}, "PFCP: no Association Update Response; association with the UPF lost"}], o), st, entropy, S.Waiting{S.Probe{h}, request, q, resent}, et, ez, el, (%Equal.sym(Bool, U32.is_lt(resent, Up.N4.n1()), False{}, er) : Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.Note{F.Warn{}, "PFCP: no Association Update Response; association with the UPF lost"}], N.Step.of(st, Up.N4.again(st, S.Probe{h}, request, q, resent, _))); (%Equal.sym(Maybe<&2, S.Cfg>, S.State.config(st), Some{cfg}, eg) : Us.Sends(st, S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), [N.Note{F.Warn{}, "PFCP: no Association Update Response; association with the UPF lost"}], N.Step.of(st, N.Out.also(Up.N4.asked(st, S.State.pfcp_seq(st), 1, _), [N.Note{F.Warn{}, "PFCP: no Association Update Response; association with the UPF lost"}]))); (Us.set(S.Tx.apply(S.Aside{S.BumpSeq{1}}, st), S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0}), ({==}, Us.spent(st, S.Waiting{S.Setup{}, Up.N4.assoc_setup(cfg, S.N4.recovery(S.State.n4(st)), S.State.pfcp_seq(st)), S.State.pfcp_seq(st), 0})))))))

# A message nothing of ours waits for
# -----------------------------------
def Un.Q(+st: S.State, +o: N.GOut()) -> Type:
  {K.Kernel.state(N.Step.of(st, o)) == st : S.State} & {Up.N4.mute(K.Kernel.actions(N.Step.of(st, o))) == True{} : Bool}

def Un.and_false(+a: Bool, +b: Bool, +h: {Bool.and(a, b) == False{} : Bool}, +eb: {b == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, eb), h)
    case False{}:
      {==}

# The session a number answers does not wait for a message of this type.
def Un.waits(+kind: U32, m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{(k, s)}:
      Up.N4.awaits_as(kind, S.Session.phase(s))

def Un.pick(+kind: U32, +n: U32, +k: U32, +s: S.Session, +later: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +b: Bool, +eb: {S.Session.answered_by(s, n) == b : Bool}, +h: {Bool.and(Up.N4.awaits_as(kind, S.Session.phase(s)), U32.is_eq(U32.and(16777215, S.Session.seq(s)), n)) == False{} : Bool}, +ih: {Un.waits(kind, later) == False{} : Bool}) -> {Un.waits(kind, S.Sessions.pick(k, s, later, b)) == False{} : Bool}:
  match b:
    case True{}:
      Un.and_false(Up.N4.awaits_as(kind, S.Session.phase(s)), U32.is_eq(U32.and(16777215, S.Session.seq(s)), n), h, P.Bool.and_true_r(S.SPhase.asked(S.Session.phase(s)), S.Seq.answers(n, S.Session.seq(s)), eb))
    case False{}:
      ih

def Un.found(+kind: U32, +n: U32, ss: Tb.Table(S.Session), +e: {Up.N4.awaits_session(kind, n, ss) == False{} : Bool}) -> {Un.waits(kind, S.Sessions.by_seq(n, ss)) == False{} : Bool}:
  match ss:
    case Nil{}:
      {==}
    case (+k, +s) <> +more:
      +a = Bool.and(Up.N4.awaits_as(kind, S.Session.phase(s)), U32.is_eq(U32.and(16777215, S.Session.seq(s)), n))
      Un.pick(kind, n, k, s, S.Sessions.by_seq(n, more), S.Session.answered_by(s, n), {==}, P.Bool.or_false_l(a, Up.N4.awaits_session(kind, n, more), e), Un.found(kind, n, more, P.Bool.or_false_r(a, Up.N4.awaits_session(kind, n, more), e)))

def Un.refuted(-G: Type, +h: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, P.Refute.bool(Equal.sym(Bool, True{}, False{}, h)))

def Un.established_phase(+st: S.State, +k: U32, +s: S.Session, +msg: Pf.Msg, +p: S.SPhase, +e: {Up.N4.awaits_as(51, p) == False{} : Bool}) -> Un.Q(st, Gsm.Gsm.established_phase(st, k, s, msg, p)):
  match p:
    case S.Creating{+guard, +pti, +accept, +request}:
      Un.refuted(Un.Q(st, Gsm.Gsm.established_phase(st, k, s, msg, S.Creating{guard, pti, accept, request})), e)
    case S.Setting{guard, pti}:
      ({==}, {==})
    case S.Modifying{guard, request}:
      ({==}, {==})
    case S.Repointing{guard, request}:
      ({==}, {==})
    case S.Deleting{guard, request}:
      ({==}, {==})
    case S.Active{}:
      ({==}, {==})

def Un.established(+st: S.State, +msg: Pf.Msg, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +e: {Un.waits(51, m) == False{} : Bool}) -> Un.Q(st, Gsm.Gsm.established(st, msg, m)):
  match m:
    case None{}:
      ({==}, {==})
    case Some{(+k, +s)}:
      Un.established_phase(st, k, s, msg, S.Session.phase(s), e)

def Un.modified_phase(+st: S.State, +k: U32, +s: S.Session, +msg: Pf.Msg, +p: S.SPhase, +e: {Up.N4.awaits_as(53, p) == False{} : Bool}) -> Un.Q(st, Gsm.Gsm.modified_phase(st, k, s, msg, p)):
  match p:
    case S.Creating{guard, pti, accept, request}:
      ({==}, {==})
    case S.Setting{guard, pti}:
      ({==}, {==})
    case S.Modifying{+guard, +request}:
      Un.refuted(Un.Q(st, Gsm.Gsm.modified_phase(st, k, s, msg, S.Modifying{guard, request})), e)
    case S.Repointing{+guard, +request}:
      Un.refuted(Un.Q(st, Gsm.Gsm.modified_phase(st, k, s, msg, S.Repointing{guard, request})), e)
    case S.Deleting{guard, request}:
      ({==}, {==})
    case S.Active{}:
      ({==}, {==})

def Un.modified(+st: S.State, +msg: Pf.Msg, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +e: {Un.waits(53, m) == False{} : Bool}) -> Un.Q(st, Gsm.Gsm.modified(st, msg, m)):
  match m:
    case None{}:
      ({==}, {==})
    case Some{(+k, +s)}:
      Un.modified_phase(st, k, s, msg, S.Session.phase(s), e)

def Un.deleted_phase(+st: S.State, +k: U32, +msg: Pf.Msg, +p: S.SPhase, +e: {Up.N4.awaits_as(55, p) == False{} : Bool}) -> Un.Q(st, Gsm.Gsm.deleted_phase(st, k, msg, p)):
  match p:
    case S.Creating{guard, pti, accept, request}:
      ({==}, {==})
    case S.Setting{guard, pti}:
      ({==}, {==})
    case S.Modifying{guard, request}:
      ({==}, {==})
    case S.Repointing{guard, request}:
      ({==}, {==})
    case S.Deleting{+guard, +request}:
      Un.refuted(Un.Q(st, Gsm.Gsm.deleted_phase(st, k, msg, S.Deleting{guard, request})), e)
    case S.Active{}:
      ({==}, {==})

def Un.deleted(+st: S.State, +msg: Pf.Msg, +m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>, +e: {Un.waits(55, m) == False{} : Bool}) -> Un.Q(st, Gsm.Gsm.deleted(st, msg, m)):
  match m:
    case None{}:
      ({==}, {==})
    case Some{(+k, +s)}:
      Un.deleted_phase(st, k, msg, S.Session.phase(s), e)

def Un.assoc(+st: S.State, +msg: Pf.Msg, +l: S.Link, +e: {Up.N4.awaits_node(6, Pf.Msg.seq(msg), l) == False{} : Bool}) -> Un.Q(st, Up.N4.assoc_for(st, l, msg)):
  match l:
    case S.Idle{}:
      ({==}, {==})
    case S.Waiting{S.Setup{}, request, +q, resent}:
      (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), False{}, e) : Un.Q(st, Up.N4.assoc_seq(st, msg, _)); ({==}, {==}))
    case S.Waiting{S.Heartbeat{known}, request, q, resent}:
      ({==}, {==})
    case S.Waiting{S.Probe{h}, request, q, resent}:
      ({==}, {==})
    case S.Paused{}:
      ({==}, {==})
    case S.Clearing{}:
      ({==}, {==})
    case S.Up{h}:
      ({==}, {==})

def Un.alive(+st: S.State, +msg: Pf.Msg, +l: S.Link, +e: {Up.N4.awaits_node(2, Pf.Msg.seq(msg), l) == False{} : Bool}) -> Un.Q(st, Up.N4.alive_for(st, l, msg)):
  match l:
    case S.Idle{}:
      ({==}, {==})
    case S.Waiting{S.Setup{}, request, q, resent}:
      ({==}, {==})
    case S.Waiting{S.Heartbeat{+known}, request, +q, resent}:
      (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), False{}, e) : Un.Q(st, Up.N4.alive_seq(st, known, Up.N4.stamp(msg), _)); ({==}, {==}))
    case S.Waiting{S.Probe{h}, request, q, resent}:
      ({==}, {==})
    case S.Paused{}:
      ({==}, {==})
    case S.Clearing{}:
      ({==}, {==})
    case S.Up{h}:
      ({==}, {==})

def Un.probe(+st: S.State, +msg: Pf.Msg, +l: S.Link, +e: {Up.N4.awaits_node(8, Pf.Msg.seq(msg), l) == False{} : Bool}) -> Un.Q(st, Up.N4.probe_for(st, l, msg)):
  match l:
    case S.Idle{}:
      ({==}, {==})
    case S.Waiting{S.Setup{}, request, q, resent}:
      ({==}, {==})
    case S.Waiting{S.Heartbeat{known}, request, q, resent}:
      ({==}, {==})
    case S.Waiting{S.Probe{+h}, request, +q, resent}:
      (%Equal.sym(Bool, S.Seq.answers(Pf.Msg.seq(msg), q), False{}, e) : Un.Q(st, Up.N4.probe_seq(st, h, msg, _)); ({==}, {==}))
    case S.Paused{}:
      ({==}, {==})
    case S.Clearing{}:
      ({==}, {==})
    case S.Up{h}:
      ({==}, {==})

def Un.asked_as(+st: S.State, +n: U32, +c: Cmp) -> Un.Q(st, Up.N4.asked_as(st, n, c)):
  match c:
    case LT{}:
      ({==}, {==})
    case EQ{}:
      ({==}, {==})
    case GT{}:
      ({==}, {==})

def Un.asked(+st: S.State, +n: U32, +m: Maybe<&2, U32>) -> Un.Q(st, Up.N4.asked_by(st, n, m)):
  match m:
    case None{}:
      ({==}, {==})
    case Some{+v}:
      Un.asked_as(st, n, Up.N4.stamp_cmp(Up.Link.stamp(S.N4.link(S.State.n4(st))), v))

# The premise under the type a message turned out to have: of the sessions, and of the association.
def Un.session(+st: S.State, +msg: Pf.Msg, +kind: U32, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +ek: {U32.is_eq(Pf.Msg.kind(msg), kind) == True{} : Bool}) -> {Un.waits(kind, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st))) == False{} : Bool}:
  Un.found(kind, Pf.Msg.seq(msg), S.State.sessions(st), (%P.U32.eq_of_is_eq(Pf.Msg.kind(msg), kind, ek) : {Up.N4.awaits_session(_, Pf.Msg.seq(msg), S.State.sessions(st)) == False{} : Bool}; P.Bool.or_false_r(Up.N4.awaits_node(Pf.Msg.kind(msg), Pf.Msg.seq(msg), S.N4.link(S.State.n4(st))), Up.N4.awaits_session(Pf.Msg.kind(msg), Pf.Msg.seq(msg), S.State.sessions(st)), e)))

def Un.node(+st: S.State, +msg: Pf.Msg, +kind: U32, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +ek: {U32.is_eq(Pf.Msg.kind(msg), kind) == True{} : Bool}) -> {Up.N4.awaits_node(kind, Pf.Msg.seq(msg), S.N4.link(S.State.n4(st))) == False{} : Bool}:
  (%P.U32.eq_of_is_eq(Pf.Msg.kind(msg), kind, ek) : {Up.N4.awaits_node(_, Pf.Msg.seq(msg), S.N4.link(S.State.n4(st))) == False{} : Bool}; P.Bool.or_false_l(Up.N4.awaits_node(Pf.Msg.kind(msg), Pf.Msg.seq(msg), S.N4.link(S.State.n4(st))), Up.N4.awaits_session(Pf.Msg.kind(msg), Pf.Msg.seq(msg), S.State.sessions(st)), e))

def Un.k6(+st: S.State, +msg: Pf.Msg, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 53) == b : Bool}) -> Un.Q(st, Gsm.Gsm.pfcp_k6(st, msg, b)):
  match b:
    case True{}:
      Un.modified(st, msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)), Un.session(st, msg, 53, e, eb))
    case False{}:
      ({==}, {==})

def Un.k5(+st: S.State, +msg: Pf.Msg, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 51) == b : Bool}) -> Un.Q(st, Gsm.Gsm.pfcp_k5(st, msg, Pf.Msg.kind(msg), b)):
  match b:
    case True{}:
      Un.established(st, msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)), Un.session(st, msg, 51, e, eb))
    case False{}:
      Un.k6(st, msg, e, U32.is_eq(Pf.Msg.kind(msg), 53), {==})

def Un.k4(+st: S.State, +msg: Pf.Msg, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 55) == b : Bool}) -> Un.Q(st, Gsm.Gsm.pfcp_k4(st, msg, Pf.Msg.kind(msg), b)):
  match b:
    case True{}:
      Un.deleted(st, msg, S.Sessions.by_seq(Pf.Msg.seq(msg), S.State.sessions(st)), Un.session(st, msg, 55, e, eb))
    case False{}:
      Un.k5(st, msg, e, U32.is_eq(Pf.Msg.kind(msg), 51), {==})

def Un.k3b(+st: S.State, +msg: Pf.Msg, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 8) == b : Bool}) -> Un.Q(st, Gsm.Gsm.pfcp_k3b(st, msg, Pf.Msg.kind(msg), b)):
  match b:
    case True{}:
      Un.probe(st, msg, S.N4.link(S.State.n4(st)), Un.node(st, msg, 8, e, eb))
    case False{}:
      Un.k4(st, msg, e, U32.is_eq(Pf.Msg.kind(msg), 55), {==})

def Un.k3(+st: S.State, +msg: Pf.Msg, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 6) == b : Bool}) -> Un.Q(st, Gsm.Gsm.pfcp_k3(st, msg, Pf.Msg.kind(msg), b)):
  match b:
    case True{}:
      Un.assoc(st, msg, S.N4.link(S.State.n4(st)), Un.node(st, msg, 6, e, eb))
    case False{}:
      Un.k3b(st, msg, e, U32.is_eq(Pf.Msg.kind(msg), 8), {==})

def Un.k2(+st: S.State, +msg: Pf.Msg, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +b: Bool, +eb: {U32.is_eq(Pf.Msg.kind(msg), 2) == b : Bool}) -> Un.Q(st, Gsm.Gsm.pfcp_k2(st, msg, Pf.Msg.kind(msg), b)):
  match b:
    case True{}:
      Un.alive(st, msg, S.N4.link(S.State.n4(st)), Un.node(st, msg, 2, e, eb))
    case False{}:
      Un.k3(st, msg, e, U32.is_eq(Pf.Msg.kind(msg), 6), {==})

def Un.k1(+st: S.State, +msg: Pf.Msg, +e: {Up.N4.awaits(Pf.Msg.kind(msg), Pf.Msg.seq(msg), st) == False{} : Bool}, +b: Bool) -> Un.Q(st, Gsm.Gsm.pfcp_k1(st, msg, Pf.Msg.kind(msg), b)):
  match b:
    case True{}:
      Un.asked(st, Pf.Msg.seq(msg), Up.N4.stamp(msg))
    case False{}:
      Un.k2(st, msg, e, U32.is_eq(Pf.Msg.kind(msg), 2), {==})

def L.smf.upf.unasked(st, entropy, len, bytes, msg, rest, bad):
  (+em => (%Equal.sym(B.Read(Pf.Msg), Pf.Msg.read(bytes), Fail{bad}, em) : Un.Q(st, Gsm.Gsm.pfcp_msg(st, _)); ({==}, {==})), +em => +e => (%Equal.sym(B.Read(Pf.Msg), Pf.Msg.read(bytes), Done{(msg, rest)}, em) : Un.Q(st, Gsm.Gsm.pfcp_msg(st, _)); Un.k1(st, msg, e, U32.is_eq(Pf.Msg.kind(msg), 1))))

# The session a number answers
# ----------------------------
def Un.asked_phase(+s: S.Session, +p: S.SPhase, +b: Bool, +ep: {S.Session.phase(s) == p : S.SPhase}, +ea: {S.SPhase.asked(p) == b : Bool}) -> {S.SPhase.asked(S.Session.phase(s)) == b : Bool}:
  (%Equal.sym(S.SPhase, S.Session.phase(s), p, ep) : {S.SPhase.asked(_) == b : Bool}; ea)

def Un.takes(+n: U32, +k: U32, +s: S.Session, +more: Tb.Table(S.Session), +ea: {S.SPhase.asked(S.Session.phase(s)) == True{} : Bool}, +en: {U32.and(16777215, S.Session.seq(s)) == n : U32}) -> {S.Sessions.by_seq(n, (k, s) <> more) == Some{(k, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}:
  (%Equal.sym(Bool, S.SPhase.asked(S.Session.phase(s)), True{}, ea) : {S.Sessions.pick(k, s, S.Sessions.by_seq(n, more), Bool.and(_, S.Seq.answers(n, S.Session.seq(s)))) == Some{(k, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}; (%Equal.sym(Bool, S.Seq.answers(n, S.Session.seq(s)), True{}, Us.same_seq(n, S.Session.seq(s), en)) : {S.Sessions.pick(k, s, S.Sessions.by_seq(n, more), _) == Some{(k, s)} : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}; {==}))

def Un.passes(+n: U32, +k: U32, +s: S.Session, +more: Tb.Table(S.Session), +ea: {S.Session.answered_by(s, n) == False{} : Bool}) -> {S.Sessions.by_seq(n, (k, s) <> more) == S.Sessions.by_seq(n, more) : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}:
  (%Equal.sym(Bool, S.Session.answered_by(s, n), False{}, ea) : {S.Sessions.pick(k, s, S.Sessions.by_seq(n, more), _) == S.Sessions.by_seq(n, more) : Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>}; {==})

def Un.and_right(+a: Bool, +b: Bool, +e: {b == False{} : Bool}) -> {Bool.and(a, b) == False{} : Bool}:
  match a:
    case True{}:
      e
    case False{}:
      {==}

def Un.idle(+s: S.Session, +n: U32, +ea: {S.SPhase.asked(S.Session.phase(s)) == False{} : Bool}) -> {S.Session.answered_by(s, n) == False{} : Bool}:
  (%Equal.sym(Bool, S.SPhase.asked(S.Session.phase(s)), False{}, ea) : {Bool.and(_, S.Seq.answers(n, S.Session.seq(s))) == False{} : Bool}; {==})

def Un.waiting(+s: S.Session, +guard: S.Guard, +pti: U32, +accept: Sm.Sm, +request: B.Bytes(), e: Either<&2, &2, {S.Session.phase(s) == S.Creating{guard, pti, accept, request} : S.SPhase}, Either<&2, &2, {S.Session.phase(s) == S.Modifying{guard, request} : S.SPhase}, Either<&2, &2, {S.Session.phase(s) == S.Repointing{guard, request} : S.SPhase}, {S.Session.phase(s) == S.Deleting{guard, request} : S.SPhase}>>>) -> {S.SPhase.asked(S.Session.phase(s)) == True{} : Bool}:
  match e:
    case Inl{+ep}:
      Un.asked_phase(s, S.Creating{guard, pti, accept, request}, True{}, ep, {==})
    case Inr{Inl{+ep}}:
      Un.asked_phase(s, S.Modifying{guard, request}, True{}, ep, {==})
    case Inr{Inr{Inl{+ep}}}:
      Un.asked_phase(s, S.Repointing{guard, request}, True{}, ep, {==})
    case Inr{Inr{Inr{+ep}}}:
      Un.asked_phase(s, S.Deleting{guard, request}, True{}, ep, {==})

def Un.other(+s: S.Session, +n: U32, +guard: S.Guard, +pti: U32, e: Either<&2, &2, {U32.is_eq(U32.and(16777215, S.Session.seq(s)), n) == False{} : Bool}, Either<&2, &2, {S.Session.phase(s) == S.Setting{guard, pti} : S.SPhase}, {S.Session.phase(s) == S.Active{} : S.SPhase}>>) -> {S.Session.answered_by(s, n) == False{} : Bool}:
  match e:
    case Inl{+en}:
      Un.and_right(S.SPhase.asked(S.Session.phase(s)), S.Seq.answers(n, S.Session.seq(s)), en)
    case Inr{Inl{+ep}}:
      Un.idle(s, n, Un.asked_phase(s, S.Setting{guard, pti}, False{}, ep, {==}))
    case Inr{Inr{+ep}}:
      Un.idle(s, n, Un.asked_phase(s, S.Active{}, False{}, ep, {==}))

def L.smf.upf.answer_found(n, k, s, more, guard, pti, accept, request):
  ({==}, (ew => +en => Un.takes(n, k, s, more, Un.waiting(s, guard, pti, accept, request, ew), en), eo => Un.passes(n, k, s, more, Un.other(s, n, guard, pti, eo))))

# The first sequence number
# -------------------------
def Fn.seq(+x: U32, +y: U32, +z: U32) -> U32:
  B.cat8(z, B.cat8(y, B.cat8(x, 0)))

def Fn.tail(bs: B.Bytes()) -> B.Bytes():
  match bs:
    case Nil{}:
      []
    case b <> more:
      more

def Fn.octets(+x: U32, +y: U32, +z: U32, +rest: B.Bytes(), +eb: {B.all_bytes([x, y, z]) == True{} : Bool}) -> {B.write_u24(Fn.seq(x, y, z), rest) == x <> y <> z <> rest : B.Bytes()}:
  +yz = P.Bool.and_true_r(B.is_byte(x), Bool.and(B.is_byte(y), Bool.and(B.is_byte(z), True{})), eb)
  +zt = P.Bool.and_true_r(B.is_byte(y), Bool.and(B.is_byte(z), True{}), yz)
  Equal.cong(B.Bytes(), B.Bytes(), w => Fn.tail(w), B.write_u32(Fn.seq(x, y, z), rest), 0 <> x <> y <> z <> rest, P.Bytes.u32_sx(0, x, y, z, {==}, P.U32.lt256_mask8(x, P.Bool.and_true_l(B.is_byte(x), Bool.and(B.is_byte(y), Bool.and(B.is_byte(z), True{})), eb)), P.U32.lt256_mask8(y, P.Bool.and_true_l(B.is_byte(y), Bool.and(B.is_byte(z), True{}), yz)), P.U32.lt256_mask8(z, P.Bool.and_true_l(B.is_byte(z), True{}, zt)), rest))

def Fn.Law(+tlvs: List<&2, T.Tlv>, +a: U32, +b: U32, +c: U32, +d: U32, +x: U32, +y: U32, +z: U32, +o: N.Step()) -> Type:
  Sigma<&2, &2, B.Bytes(), ies => Sigma<&2, &2, U32, l1 => Sigma<&2, &2, U32, l0 => {K.Kernel.actions(o) == [N.Pfcp{None{}, 32 <> 5 <> l1 <> l0 <> x <> y <> z <> 0 <> ies}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Info{}, "Config: loaded; PFCP association requested"}] : List<&2, N.Act>}>>> & {S.N4.link(S.State.n4(K.Kernel.state(o))) == S.Waiting{S.Setup{}, Up.N4.assoc_setup(S.Cfg.of(tlvs), [a, b, c, d], Fn.seq(x, y, z)), Fn.seq(x, y, z), 0} : S.Link} & {B.write_u24(Fn.seq(x, y, z), []) == [x, y, z] : B.Bytes()} & {S.State.pfcp_seq(K.Kernel.state(o)) == U32.add(Fn.seq(x, y, z), 1) : U32}

def Fn.drawn(+x: U32, +y: U32, +z: U32, more: B.Bytes()) -> {N.Ngap.of_big(List.take(&2, U32, x <> y <> z <> more, 3n)) == Fn.seq(x, y, z) : U32}:
  match more:
    case Nil{}:
      {==}
    case b <> rest:
      {==}

def Fn.config(+st: S.State, +tlvs: List<&2, T.Tlv>, +a: U32, +b: U32, +c: U32, +d: U32, +x: U32, +y: U32, +z: U32, +more: B.Bytes(), +eb: {B.all_bytes([x, y, z]) == True{} : Bool}) -> Fn.Law(tlvs, a, b, c, d, x, y, z, K.Kernel.config(True{}, st, tlvs, a <> b <> c <> d <> x <> y <> z <> more)):
  match st:
    case S.State{+config, +subs, +assocs, +ues, +sessions, +pfcp_seq, +next_ue, +n4}:
      +ies : List<&2, T.Tlv> = [Up.N4.node(S.Cfg.of(tlvs)), T.Tlv.make(96, [a, b, c, d])]
      +len = U32.from_nat(Pf.Msg.body_size(None{}, ies))
      +l1 = U32.and(255, U32.shrn(len, 8n))
      +l0 = U32.and(255, len)
      +body = T.Tlvs.write(ies, [])
      +acts : List<&2, N.Act> = [N.Pfcp{None{}, 32 <> 5 <> l1 <> l0 <> x <> y <> z <> 0 <> body}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Info{}, "Config: loaded; PFCP association requested"}]
      (%Equal.sym(U32, N.Ngap.of_big(List.take(&2, U32, x <> y <> z <> more, 3n)), Fn.seq(x, y, z), Fn.drawn(x, y, z, more)) : Fn.Law(tlvs, a, b, c, d, x, y, z, N.Step.of(S.State{Some{S.Cfg.of(tlvs)}, Au.Subscribers.of(S.Cfg.subscribers(S.Cfg.of(tlvs))), assocs, ues, sessions, _, next_ue, S.N4{[a, b, c, d], S.Idle{}}}, N.Out.also(Up.N4.start(S.State{Some{S.Cfg.of(tlvs)}, Au.Subscribers.of(S.Cfg.subscribers(S.Cfg.of(tlvs))), assocs, ues, sessions, _, next_ue, S.N4{[a, b, c, d], S.Idle{}}}), [N.Note{F.Info{}, "Config: loaded; PFCP association requested"}]))); ((body, (l1, (l0, (%Equal.sym(B.Bytes(), B.write_u24(Fn.seq(x, y, z), 0 <> body), x <> y <> z <> 0 <> body, Fn.octets(x, y, z, 0 <> body, eb)) : {[N.Pfcp{None{}, 32 <> 5 <> l1 <> l0 <> _}, N.TimerStart{None{}, 0, Up.N4.t1_ms()}, N.Note{F.Info{}, "Config: loaded; PFCP association requested"}] == acts : List<&2, N.Act>}; {==})))), ({==}, (Fn.octets(x, y, z, [], eb), {==}))))

def L.smf.upf.first_number(st, len, tlvs, a, b, c, d, x, y, z, more, ec, eb):
  (%Equal.sym(Bool, S.Cfg.complete(tlvs), True{}, ec) : Fn.Law(tlvs, a, b, c, d, x, y, z, K.Kernel.config(_, st, tlvs, a <> b <> c <> d <> x <> y <> z <> more)); Fn.config(st, tlvs, a, b, c, d, x, y, z, more, eb))
