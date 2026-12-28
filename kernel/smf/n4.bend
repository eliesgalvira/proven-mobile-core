import Base
import ../bytes.bend as B
import ../tlv.bend as T
import ../pfcp.bend as Pf
import ../table.bend as Tb
import ../frame.bend as F
import ../state.bend as S
import ../amf/ngap.bend as N

# N4: the SMF's PFCP messages to the UPF (TS 29.244, the subset of
# docs/research/eupf-pfcp.md) and the association with it, which the SMF
# starts: T1 = 3 s, N1 = 3, a 10 s pause, then again; once up, heartbeats every
# 5 s followed on an unchanged Recovery Time Stamp by an Association Update
# Request confirming the peer still holds the association, and before that the
# sessions of the last association given up one every 2 ms, on timer 0
# (S.N4.timer).

def N4.t1_ms() -> U32:
  3000

def N4.pause_ms() -> U32:
  10000

def N4.heartbeat_ms() -> U32:
  5000

def N4.clear_ms() -> U32:
  2

def N4.n1() -> U32:
  3

# Messages
# --------

def N4.byte(kind: U32, v: U32) -> T.Tlv:
  T.Tlv.make(kind, Pf.Byte.write(v))

def N4.short(kind: U32, v: U32) -> T.Tlv:
  T.Tlv.make(kind, Pf.Short.write(v))

def N4.word(kind: U32, v: U32) -> T.Tlv:
  T.Tlv.make(kind, Pf.Word.write(v))

def N4.group(kind: U32, items: List<&2, T.Tlv>) -> T.Tlv:
  T.Tlv.make(kind, T.Tlvs.write(items, []))

def N4.node(cfg: S.Cfg) -> T.Tlv:
  T.Tlv.make(Pf.Ie.node_id(), Pf.NodeId.write(Pf.NodeV4{S.Cfg.smf_n4(cfg)}))

def N4.msg(kind: U32, seid: Maybe<&2, B.Bytes()>, seq: U32, ies: List<&2, T.Tlv>) -> B.Bytes():
  Pf.Msg.write(Pf.Msg.make(kind, seid, seq, ies), [])

def N4.assoc_setup(cfg: S.Cfg, recovery: B.Bytes(), seq: U32) -> B.Bytes():
  N4.msg(Pf.Type.association_setup_request(), None{}, seq, [N4.node(cfg), T.Tlv.make(Pf.Ie.recovery(), recovery)])

# Association Update Request carrying only Node ID (TS 29.244 §7.4.4.3): confirms the peer still holds our association.
def N4.assoc_update(cfg: S.Cfg, seq: U32) -> B.Bytes():
  N4.msg(Pf.Type.association_update_request(), None{}, seq, [N4.node(cfg)])

# Heartbeat Request (1) or Response (2): the recovery stamp.
def N4.heartbeat(kind: U32, recovery: B.Bytes(), seq: U32) -> B.Bytes():
  N4.msg(kind, None{}, seq, [T.Tlv.make(Pf.Ie.recovery(), recovery)])

# A local SEID as the eight octets of the F-SEID.
def N4.seid8(seid: U32) -> B.Bytes():
  B.write_u32(0, B.write_u32(seid, []))

# 1 Gbit/s in kbit/s, forty bits.
def N4.kbps() -> B.Bytes():
  [0, 0, 15, 66, 64]

# Uplink: packets to the N3 TEID, GTP-U removed, forwarded to the core.
def N4.uplink_pdr(cfg: S.Cfg, teid: U32) -> T.Tlv:
  N4.group(Pf.Ie.create_pdr(), [N4.short(Pf.Ie.pdr_id(), 1), N4.word(Pf.Ie.precedence(), 255), N4.group(Pf.Ie.pdi(), [N4.byte(Pf.Ie.source_interface(), 0), T.Tlv.make(Pf.Ie.fteid(), Pf.Fteid.write(Pf.Teid{teid, Some{S.Cfg.upf_n3(cfg)}, None{}}))]), N4.byte(Pf.Ie.outer_header_removal(), 0), N4.word(Pf.Ie.far_id(), 1), N4.word(Pf.Ie.qer_id(), 1)])

# Downlink: packets to the UE's address; its FAR drops them until the gNB's tunnel is known.
def N4.downlink_pdr(ip: U32) -> T.Tlv:
  N4.group(Pf.Ie.create_pdr(), [N4.short(Pf.Ie.pdr_id(), 2), N4.word(Pf.Ie.precedence(), 255), N4.group(Pf.Ie.pdi(), [N4.byte(Pf.Ie.source_interface(), 1), T.Tlv.make(Pf.Ie.ue_ip(), Pf.UeIp.write(Pf.UeIp{True{}, Some{B.write_u32(ip, [])}, None{}}))]), N4.word(Pf.Ie.far_id(), 2), N4.word(Pf.Ie.qer_id(), 1)])

def N4.far(id: U32, action: U32, dest: U32) -> T.Tlv:
  N4.group(Pf.Ie.create_far(), [N4.word(Pf.Ie.far_id(), id), T.Tlv.make(Pf.Ie.apply_action(), [action, 0]), N4.group(Pf.Ie.forwarding(), [N4.byte(Pf.Ie.destination_interface(), dest)])])

# QoS flow 1, gates open, 1 Gbit/s each way.
def N4.qer() -> T.Tlv:
  N4.group(Pf.Ie.create_qer(), [N4.word(Pf.Ie.qer_id(), 1), N4.byte(Pf.Ie.gate_status(), 0), T.Tlv.make(Pf.Ie.mbr(), Pf.Mbr.write(Pf.Mbr{N4.kbps(), N4.kbps()})), N4.byte(Pf.Ie.qfi(), 1)])

def N4.establish(+cfg: S.Cfg, seid: U32, ip: U32, teid: U32, seq: U32) -> B.Bytes():
  N4.msg(Pf.Type.session_establishment_request(), Some{N4.seid8(0)}, seq, [N4.node(cfg), T.Tlv.make(Pf.Ie.fseid(), Pf.Fseid.write(Pf.Fseid{N4.seid8(seid), Some{S.Cfg.smf_n4(cfg)}, None{}})), N4.uplink_pdr(cfg, teid), N4.downlink_pdr(ip), N4.far(1, 2, 1), N4.far(2, 1, 0), N4.qer()])

# The downlink FAR forwards into the gNB's tunnel.
def N4.modify(up_seid: B.Bytes(), gnb_teid: U32, gnb_addr: B.Bytes(), seq: U32) -> B.Bytes():
  N4.msg(Pf.Type.session_modification_request(), Some{up_seid}, seq, [N4.group(Pf.Ie.update_far(), [N4.word(Pf.Ie.far_id(), 2), T.Tlv.make(Pf.Ie.apply_action(), [2, 0]), N4.group(Pf.Ie.update_forwarding(), [N4.byte(Pf.Ie.destination_interface(), 0), T.Tlv.make(Pf.Ie.outer_header_creation(), Pf.Ohc.write(Pf.Ohc{256, Some{gnb_teid}, Some{gnb_addr}, None{}, None{}}))])])])

def N4.delete(up_seid: B.Bytes(), seq: U32) -> B.Bytes():
  N4.msg(Pf.Type.session_deletion_request(), Some{up_seid}, seq, [])

# A Session Deletion Request for the session is among the actions, at some
# sequence number, and right after it its guard, timer key, starts for T1.
def N4.deleted(+key: U32, +s: S.Session, +acts: List<&2, N.Act>) -> Data:
  Sigma<&2, &2, U32, seq => Sigma<&2, &2, List<&2, N.Act>, pre => Sigma<&2, &2, List<&2, N.Act>, post => {acts == List.append(&2, N.Act, pre, N.Pfcp{Some{S.Session.ue(s)}, N4.delete(S.Session.up_seid(s), seq)} <> N.TimerStart{None{}, key, N4.t1_ms()} <> post) : List<&2, N.Act>}>>>

# A Session Modification Request, message type 52, for the session the UPF
# knows as up_seid, among the actions.
def N4.modifies(+up_seid: B.Bytes(), msg: B.Bytes()) -> Bool:
  match msg:
    case flags <> kind <> l0 <> l1 <> rest:
      Bool.and(U32.is_eq(kind, 52), B.bytes_eq(List.take(&2, U32, rest, 8n), up_seid))
    case _:
      False{}

def N4.modifies_in(+up_seid: B.Bytes(), a: N.Act) -> Bool:
  match a:
    case N.Pfcp{ue, bytes}:
      N4.modifies(up_seid, bytes)
    case _:
      False{}

def N4.modified(+up_seid: B.Bytes(), acts: List<&2, N.Act>) -> Bool:
  match acts:
    case Nil{}:
      False{}
    case a <> more:
      Bool.or(N4.modifies_in(up_seid, a), N4.modified(up_seid, more))

# A Session Deletion Request for each session row the UPF knows, numbered
# from seq: the row waits, being deleted, under its guard, until the UPF
# answers or the retries run out (TS 29.244 §6.4); a row the UPF does not know
# goes at once.
def N4.delete_if(+key: U32, +s: S.Session, +seq: U32, later: U32 -> N.GOut(), known: Bool) -> N.GOut():
  match known:
    case True{}:
      +request = N4.delete(S.Session.up_seid(s), seq)
      N.Out.join((S.Both{S.Aside{S.Revar{key, S.SVar{S.Session.up_seid(s), seq, S.Deleting{S.Guard{0}, request}}}}, S.Aside{S.BumpSeq{1}}}, [N.Pfcp{S.Session.tag(s), request}, N.TimerStart{None{}, key, N4.t1_ms()}]), later(U32.add(seq, 1)))
    case False{}:
      N.Out.join((S.Aside{S.DelSession{key}}, []), later(seq))

def N4.deletions(rows: Tb.Table(S.Session), seq: U32) -> N.GOut():
  match rows:
    case Nil{}:
      (S.Keep{}, [])
    case (+key, +s) <> more:
      N4.delete_if(key, s, seq, q => N4.deletions(more, q), S.Session.known(s))

# Reading responses
# -----------------

def N4.value_of(r: Result<&2, &2, B.Err, U32>) -> Maybe<&2, U32>:
  match r:
    case Fail{e}:
      None{}
    case Done{v}:
      Some{v}

def N4.byte_of(m: Maybe<&2, T.Tlv>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      N4.value_of(Pf.Byte.read(T.Tlv.body(t)))

def N4.cause(msg: Pf.Msg) -> Maybe<&2, U32>:
  N4.byte_of(T.Tlvs.find(Pf.Ie.cause(), Pf.Msg.ies(msg)))

def N4.word_of(m: Maybe<&2, T.Tlv>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      N4.value_of(Pf.Word.read(T.Tlv.body(t)))

def N4.stamp(msg: Pf.Msg) -> Maybe<&2, U32>:
  N4.word_of(T.Tlvs.find(Pf.Ie.recovery(), Pf.Msg.ies(msg)))

def N4.seid_of(r: Result<&2, &2, B.Err, Pf.Fseid>) -> Maybe<&2, B.Bytes()>:
  match r:
    case Fail{e}:
      None{}
    case Done{Pf.Fseid{seid, v4, v6}}:
      Some{seid}

def N4.fseid_of(m: Maybe<&2, T.Tlv>) -> Maybe<&2, B.Bytes()>:
  match m:
    case None{}:
      None{}
    case Some{t}:
      N4.seid_of(Pf.Fseid.read(T.Tlv.body(t)))

def N4.up_seid(msg: Pf.Msg) -> Maybe<&2, B.Bytes()>:
  N4.fseid_of(T.Tlvs.find(Pf.Ie.fseid(), Pf.Msg.ies(msg)))

def N4.accepted(c: Maybe<&2, U32>) -> Bool:
  match c:
    case Some{1}:
      True{}
    case _:
      False{}

def N4.none_there(c: Maybe<&2, U32>) -> Bool:
  match c:
    case Some{72}:
      True{}
    case _:
      False{}

# The answers awaited
# -------------------
# What smf.upf.unasked asks of a message of a type and number: that it answers a
# request a session waits on, or the one the association does (TS 29.244 Table
# 7.3-1). And what a step does about any other: a log line, or the Heartbeat
# Response.

def N4.awaits_as(+kind: U32, p: S.SPhase) -> Bool:
  match p:
    case S.Creating{guard, pti, accept, request}:
      U32.is_eq(kind, 51)
    case S.Modifying{guard, request}:
      U32.is_eq(kind, 53)
    case S.Repointing{guard, request}:
      U32.is_eq(kind, 53)
    case S.Deleting{guard, request}:
      U32.is_eq(kind, 55)
    case _:
      False{}

def N4.awaits_session(+kind: U32, +n: U32, ss: Tb.Table(S.Session)) -> Bool:
  match ss:
    case Nil{}:
      False{}
    case (k, +s) <> more:
      Bool.or(Bool.and(N4.awaits_as(kind, S.Session.phase(s)), U32.is_eq(U32.and(16777215, S.Session.seq(s)), n)), N4.awaits_session(kind, n, more))

def N4.awaits_node(+kind: U32, +n: U32, l: S.Link) -> Bool:
  match l:
    case S.Waiting{S.Setup{}, request, seq, resent}:
      Bool.and(U32.is_eq(kind, 6), U32.is_eq(U32.and(16777215, seq), n))
    case S.Waiting{S.Heartbeat{stamp}, request, seq, resent}:
      Bool.and(U32.is_eq(kind, 2), U32.is_eq(U32.and(16777215, seq), n))
    case S.Waiting{S.Probe{stamp}, request, seq, resent}:
      Bool.and(U32.is_eq(kind, 8), U32.is_eq(U32.and(16777215, seq), n))
    case _:
      False{}

def N4.awaits(+kind: U32, +n: U32, +st: S.State) -> Bool:
  Bool.or(N4.awaits_node(kind, n, S.N4.link(S.State.n4(st))), N4.awaits_session(kind, n, S.State.sessions(st)))

def N4.mute(acts: List<&2, N.Act>) -> Bool:
  match acts:
    case Nil{}:
      True{}
    case N.Note{level, text} <> Nil{}:
      True{}
    case N.Pfcp{None{}, flags <> +kind <> more} <> Nil{}:
      U32.is_eq(kind, 2)
    case _:
      False{}

# The association
# ---------------
# A request goes again unchanged, T1 apart, up to N1 times (TS 29.244 §6.4).
# Without an answer to the Association Setup Request the SMF pauses; without
# one to a Heartbeat or Association Update Request the association is lost,
# and asked for again, as when the UPF restarted or says it has none. A session
# message goes to the UPF once the association is set up (§6.2.6.2.1), and the
# sessions of the last one are given up then (Gsm.clear).

# The association is up: sessions are set up, switched and handed over on it.
def Link.up(l: S.Link) -> Bool:
  match l:
    case S.Up{stamp}:
      True{}
    case S.Waiting{S.Heartbeat{stamp}, request, seq, resent}:
      True{}
    case S.Waiting{S.Probe{stamp}, request, seq, resent}:
      True{}
    case _:
      False{}

def N4.up(st: S.State) -> Bool:
  Link.up(S.N4.link(S.State.n4(st)))

# The request sent, timer 0 started for T1, the link waiting on its answer.
def N4.wait(+req: S.Req, +request: B.Bytes(), +seq: U32, +resent: U32) -> N.GOut():
  (S.Aside{S.SetLink{S.Waiting{req, request, seq, resent}}}, [N.Pfcp{None{}, request}, N.TimerStart{None{}, S.N4.timer(), N4.t1_ms()}])

# The Association Setup Request numbered seq, the next request n after the
# number the state holds.
def N4.asked(+st: S.State, +seq: U32, n: U32, cfg: Maybe<&2, S.Cfg>) -> N.GOut():
  match cfg:
    case None{}:
      (S.Keep{}, [])
    case Some{c}:
      N.Out.join((S.Aside{S.BumpSeq{n}}, []), N4.wait(S.Setup{}, N4.assoc_setup(c, S.N4.recovery(S.State.n4(st)), seq), seq, 0))

def N4.pause() -> N.GOut():
  (S.Aside{S.SetLink{S.Paused{}}}, [N.TimerStart{None{}, S.N4.timer(), N4.pause_ms()}, N.Note{F.Warn{}, "PFCP: no association with the UPF; trying again later"}])

# Config, the pause over or the association lost: a new Association Setup Request.
def N4.start(+st: S.State) -> N.GOut():
  N4.asked(st, S.State.pfcp_seq(st), 1, S.State.config(st))

# A Heartbeat Request on an association whose UPF has that stamp, if it is known.
def N4.beat(+st: S.State, stamp: Maybe<&2, U32>) -> N.GOut():
  +seq = S.State.pfcp_seq(st)
  N.Out.join((S.Aside{S.BumpSeq{1}}, []), N4.wait(S.Heartbeat{stamp}, N4.heartbeat(Pf.Type.heartbeat_request(), S.N4.recovery(S.State.n4(st)), seq), seq, 0))

def N4.gave_up(+st: S.State, req: S.Req) -> N.GOut():
  match req:
    case S.Setup{}:
      N4.pause()
    case S.Heartbeat{stamp}:
      N.Out.also(N4.start(st), [N.Note{F.Warn{}, "PFCP: no Heartbeat Response; association with the UPF lost"}])
    case S.Probe{stamp}:
      N.Out.also(N4.start(st), [N.Note{F.Warn{}, "PFCP: no Association Update Response; association with the UPF lost"}])

def N4.again(+st: S.State, +req: S.Req, +request: B.Bytes(), +seq: U32, +resent: U32, more: Bool) -> N.GOut():
  match more:
    case True{}:
      N4.wait(req, request, seq, U32.add(resent, 1))
    case False{}:
      N4.gave_up(st, req)

# Timer 0 started for the next session to give up.
def N4.turn() -> List<&2, N.Act>:
  [N.TimerStart{None{}, S.N4.timer(), N4.clear_ms()}]

# An association set up, or a session of the last one given up: the next one's
# turn, or, with none left, the association is up and its first Heartbeat
# Request goes (TS 23.527 §4.2).
def N4.cleared(+st: S.State, m: Maybe<&2, Sigma<&2, &2, U32, _ => S.Session>>) -> N.GOut():
  match m:
    case None{}:
      N.Out.also(N4.beat(st, None{}), [N.Note{F.Info{}, "PFCP: association with the UPF up"}])
    case Some{found}:
      (S.Aside{S.SetLink{S.Clearing{}}}, N4.turn())

def N4.assoc_answer(+st: S.State, ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      N4.cleared(st, S.Sessions.living(S.State.sessions(st)))
    case False{}:
      N4.pause()

def N4.assoc_seq(+st: S.State, msg: Pf.Msg, ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      N4.assoc_answer(st, N4.accepted(N4.cause(msg)))
    case False{}:
      N.Out.warn("PFCP: Association Setup Response for no pending request")

# An Association Setup Response answers the Association Setup Request
# outstanding, by its sequence number. The stamp in it is not read (TS 23.527
# §4.2).
def N4.assoc_for(+st: S.State, link: S.Link, +msg: Pf.Msg) -> N.GOut():
  match link:
    case S.Waiting{S.Setup{}, request, seq, resent}:
      N4.assoc_seq(st, msg, S.Seq.answers(Pf.Msg.seq(msg), seq))
    case _:
      N.Out.warn("PFCP: Association Setup Response for no pending request")

def N4.assoc_response(+st: S.State, msg: Pf.Msg) -> N.GOut():
  N4.assoc_for(st, S.N4.link(S.State.n4(st)), msg)

# A restart of the UPF
# --------------------
# TS 23.007 §19A: a stamp larger than the one known is of a UPF that
# restarted; with a smaller one, or none, the message is discarded. Only the
# answer to a Heartbeat Request of ours, by its sequence number, says what the
# UPF's stamp is. A Heartbeat Request carries no number of ours, so anyone who
# can write the UPF's address could send one: it is answered or discarded, and
# what it says is neither kept nor acted on.

# How the stamp s compares with the one known: equal where none is known.
def N4.stamp_cmp(known: Maybe<&2, U32>, +s: U32) -> Cmp:
  match known:
    case None{}:
      EQ{}
    case Some{v}:
      U32.cmp(s, v)

# The sessions of a UPF that restarted are gone, and so is the association.
def N4.restarted(+st: S.State) -> N.GOut():
  N.Out.also(N4.start(st), [N.Note{F.Warn{}, "PFCP: the UPF restarted; association asked for again"}])

def N4.discarded() -> N.GOut():
  N.Out.warn("PFCP: Heartbeat discarded, no Recovery Time Stamp or an old one")

def N4.keep_up(+stamp: U32) -> N.GOut():
  (S.Aside{S.SetLink{S.Up{stamp}}}, [N.TimerStart{None{}, S.N4.timer(), N4.heartbeat_ms()}])

# An Association Update Request verifying the peer still holds the association.
def N4.probe_with(+st: S.State, +stamp: U32, cfg: Maybe<&2, S.Cfg>) -> N.GOut():
  match cfg:
    case None{}:
      N4.keep_up(stamp)
    case Some{c}:
      +seq = S.State.pfcp_seq(st)
      N.Out.join((S.Aside{S.BumpSeq{1}}, []), N4.wait(S.Probe{stamp}, N4.assoc_update(c, seq), seq, 0))

def N4.alive_ok(+st: S.State, known: Maybe<&2, U32>, +stamp: U32) -> N.GOut():
  match known:
    case None{}:
      N4.keep_up(stamp)
    case Some{h}:
      N4.probe_with(st, stamp, S.State.config(st))

def N4.alive_as(+st: S.State, known: Maybe<&2, U32>, stamp: U32, c: Cmp) -> N.GOut():
  match c:
    case EQ{}:
      N4.alive_ok(st, known, stamp)
    case GT{}:
      N4.restarted(st)
    case LT{}:
      N4.discarded()

def N4.alive_stamp(+st: S.State, +known: Maybe<&2, U32>, stamp: Maybe<&2, U32>) -> N.GOut():
  match stamp:
    case None{}:
      N4.discarded()
    case Some{+s}:
      N4.alive_as(st, known, s, N4.stamp_cmp(known, s))

def N4.alive_seq(+st: S.State, known: Maybe<&2, U32>, stamp: Maybe<&2, U32>, ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      N4.alive_stamp(st, known, stamp)
    case False{}:
      (S.Keep{}, [])

# A Heartbeat Response answers the Heartbeat Request outstanding, by its sequence number.
def N4.alive_for(+st: S.State, link: S.Link, +msg: Pf.Msg) -> N.GOut():
  match link:
    case S.Waiting{S.Heartbeat{known}, request, s, resent}:
      N4.alive_seq(st, known, N4.stamp(msg), S.Seq.answers(Pf.Msg.seq(msg), s))
    case _:
      (S.Keep{}, [])

def N4.alive(+st: S.State, msg: Pf.Msg) -> N.GOut():
  N4.alive_for(st, S.N4.link(S.State.n4(st)), msg)

# An Association Update Response answers the probe outstanding, by its sequence
# number: Cause 1 confirms the association; Cause 72 says the UPF dropped it
# (without restarting) and asks for a new one; no Cause is discarded; any other
# cause is logged and keeps the association.
def N4.probe_other(+stamp: U32, cause: Maybe<&2, U32>) -> N.GOut():
  match cause:
    case None{}:
      N.Out.warn("PFCP: Association Update Response without Cause; discarded")
    case Some{c}:
      N.Out.also(N4.keep_up(stamp), [N.Note{F.Warn{}, "PFCP: Association Update Response refused; keeping association"}])

def N4.probe_refused(+st: S.State, +stamp: U32, +cause: Maybe<&2, U32>, gone: Bool) -> N.GOut():
  match gone:
    case True{}:
      N.Out.also(N4.start(st), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}])
    case False{}:
      N4.probe_other(stamp, cause)

def N4.probe_answer(+st: S.State, +stamp: U32, +cause: Maybe<&2, U32>, ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      N4.keep_up(stamp)
    case False{}:
      N4.probe_refused(st, stamp, cause, N4.none_there(cause))

def N4.probe_seq(+st: S.State, +stamp: U32, +msg: Pf.Msg, ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      +c = N4.cause(msg)
      N4.probe_answer(st, stamp, c, N4.accepted(c))
    case False{}:
      (S.Keep{}, [])

def N4.probe_for(+st: S.State, link: S.Link, +msg: Pf.Msg) -> N.GOut():
  match link:
    case S.Waiting{S.Probe{stamp}, request, s, resent}:
      N4.probe_seq(st, stamp, msg, S.Seq.answers(Pf.Msg.seq(msg), s))
    case _:
      (S.Keep{}, [])

def N4.probe_response(+st: S.State, msg: Pf.Msg) -> N.GOut():
  N4.probe_for(st, S.N4.link(S.State.n4(st)), msg)

# The UPF's stamp as a link knows it.
def Link.stamp(l: S.Link) -> Maybe<&2, U32>:
  match l:
    case S.Waiting{S.Heartbeat{known}, request, seq, resent}:
      known
    case S.Waiting{S.Probe{stamp}, request, seq, resent}:
      Some{stamp}
    case S.Up{stamp}:
      Some{stamp}
    case _:
      None{}

# A Heartbeat Request from the UPF, answered whatever the association is at,
# unless its stamp is old or missing.
def N4.asked_as(+st: S.State, +seq: U32, c: Cmp) -> N.GOut():
  match c:
    case LT{}:
      N4.discarded()
    case _:
      (S.Keep{}, [N.Pfcp{None{}, N4.heartbeat(Pf.Type.heartbeat_response(), S.N4.recovery(S.State.n4(st)), seq)}])

def N4.asked_by(+st: S.State, +seq: U32, stamp: Maybe<&2, U32>) -> N.GOut():
  match stamp:
    case None{}:
      N4.discarded()
    case Some{+s}:
      N4.asked_as(st, seq, N4.stamp_cmp(Link.stamp(S.N4.link(S.State.n4(st))), s))

def N4.heartbeat_answer(+st: S.State, +msg: Pf.Msg) -> N.GOut():
  N4.asked_by(st, Pf.Msg.seq(msg), N4.stamp(msg))

# A session request refused with cause 72, No established PFCP Association
# (TS 29.244 §8.2.1): the UPF restarted unnoticed, and the association is asked
# for again, unless it is already. Its request is numbered after the one the
# refusal itself may send.
def Link.set_up(l: S.Link) -> Bool:
  match l:
    case S.Clearing{}:
      True{}
    case other:
      Link.up(other)

def N4.again_if(+st: S.State, o: N.GOut(), gone: Bool) -> N.GOut():
  match gone:
    case True{}:
      N.Out.also(N.Out.join(o, N4.asked(st, U32.add(S.State.pfcp_seq(st), 1), 2, S.State.config(st))), [N.Note{F.Warn{}, "PFCP: the UPF has no association; asked for again"}])
    case False{}:
      o

def N4.refused(+st: S.State, +msg: Pf.Msg, o: N.GOut()) -> N.GOut():
  N4.again_if(st, o, Bool.and(N4.none_there(N4.cause(msg)), Link.set_up(S.N4.link(S.State.n4(st)))))

# Timer 0 fired, the association not being cleared.
def N4.expired(+st: S.State, link: S.Link) -> N.GOut():
  match link:
    case S.Waiting{req, request, seq, +resent}:
      N4.again(st, req, request, seq, resent, U32.is_lt(resent, N4.n1()))
    case S.Paused{}:
      N4.start(st)
    case S.Up{stamp}:
      N4.beat(st, Some{stamp})
    case _:
      (S.Keep{}, [])
