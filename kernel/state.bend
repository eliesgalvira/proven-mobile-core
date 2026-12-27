import Base
import ./bytes.bend as B
import ./tlv.bend as T
import ./frame.bend as F
import ./table.bend as Tb
import ./plmn.bend as P
import ./ausf.bend as Au
import ./nas/security.bend as N
import ./nas/sm.bend as Sm
import ./crypto/kdf.bend as Kd

# The kernel state (docs/spec/milestone-1.md § The step function): one record.
# Each UE context is owned by one row keyed by AMF-UE-NGAP-ID; everything else
# that refers to a UE holds that key.

# Operator configuration, as the Config event gives it (§ The frame protocol).
type Cfg is Data:
  Cfg{plmn: B.Bytes(), region: B.Bytes(), set_id: B.Bytes(), pointer: B.Bytes(), tac: B.Bytes(), name: B.Bytes(), sst: B.Bytes(), dnn: B.Bytes(), pool: B.Bytes(), prefix: B.Bytes(), dns: B.Bytes(), smf_n4: B.Bytes(), upf_n3: B.Bytes(), upf_n4: B.Bytes(), suci_key: B.Bytes(), suci_key_id: B.Bytes(), nea: B.Bytes(), nia: B.Bytes(), subscribers: List<&2, B.Bytes()>}

def Cfg.need(m: Maybe<&2, B.Bytes()>) -> B.Bytes():
  match m:
    case None{}:
      []
    case Some{v}:
      v

def Cfg.given(+tag: U32, tl: List<&2, T.Tlv>) -> Bool:
  Tb.Table.present(B.Bytes(), F.Config.get(tag, tl))

def Cfg.tag(+tag: U32, tl: List<&2, T.Tlv>) -> B.Bytes():
  Cfg.need(F.Config.get(tag, tl))

def Cfg.of(+tl: List<&2, T.Tlv>) -> Cfg:
  Cfg{Cfg.tag(1, tl), Cfg.tag(2, tl), Cfg.tag(3, tl), Cfg.tag(4, tl), Cfg.tag(5, tl), Cfg.tag(6, tl), Cfg.tag(7, tl), Cfg.tag(8, tl), Cfg.tag(9, tl), Cfg.tag(10, tl), Cfg.tag(11, tl), Cfg.tag(12, tl), Cfg.tag(13, tl), Cfg.tag(14, tl), Cfg.tag(15, tl), Cfg.tag(16, tl), Cfg.tag(17, tl), Cfg.tag(18, tl), F.Config.subscribers(tl)}

def Cfg.plmn(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      plmn

def Cfg.region(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      region

def Cfg.set_id(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      set_id

def Cfg.pointer(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      pointer

def Cfg.tac(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      tac

def Cfg.name(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      name

def Cfg.sst(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      sst

def Cfg.dnn(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      dnn

def Cfg.pool(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      pool

def Cfg.prefix(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      prefix

def Cfg.dns(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      dns

def Cfg.upf_n3(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      upf_n3

def Cfg.suci_key(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      suci_key

def Cfg.subscribers(c: Cfg) -> List<&2, B.Bytes()>:
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      subscribers

def Cfg.nea(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      nea

def Cfg.nia(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      nia

def Cfg.smf_n4(c: Cfg) -> B.Bytes():
  match c:
    case Cfg{plmn, region, set_id, pointer, tac, name, sst, dnn, pool, prefix, dns, smf_n4, upf_n3, upf_n4, suci_key, suci_key_id, nea, nia, subscribers}:
      smf_n4

# The whole value, below a limit.
def Cfg.below(r: B.Read(U32), +limit: U32) -> Bool:
  match r:
    case Fail{e}:
      False{}
    case Done{(v, rest)}:
      Bool.and(List.is_empty(&2, U32, rest), U32.is_lt(v, limit))

# An AMF Set ID of 10 bits in two octets and an AMF Pointer of 6 in one, as
# the GUAMI and the 5G-GUTI pack them.
def Cfg.fits(+c: Cfg) -> Bool:
  Bool.and(Cfg.below(B.u16(Cfg.set_id(c)), 1024), Cfg.below(B.u8(Cfg.pointer(c)), 64))

# What the kernel relies on beyond the tags being given: a PLMN of three
# octets that decodes, which the serving network name is built from, a DNS
# server of four octets, which the Accept's ePCO carries, and the AMF Set ID
# and Pointer in range.
def Cfg.valid(+c: Cfg) -> Bool:
  Bool.and(F.Len.is(Cfg.plmn(c), 3n), Bool.and(F.Result.ok(B.ReadValue(P.Plmn), P.Plmn.read(Cfg.plmn(c))), Bool.and(F.Len.is(Cfg.dns(c), 4n), Cfg.fits(c))))

# Every tag the milestone needs is given (0x0001 to 0x0012); subscribers may be absent.
def Cfg.given_all(+tl: List<&2, T.Tlv>) -> Bool:
  Bool.and(Cfg.given(1, tl), Bool.and(Cfg.given(2, tl), Bool.and(Cfg.given(3, tl), Bool.and(Cfg.given(4, tl), Bool.and(Cfg.given(5, tl), Bool.and(Cfg.given(6, tl), Bool.and(Cfg.given(7, tl), Bool.and(Cfg.given(8, tl), Bool.and(Cfg.given(9, tl), Bool.and(Cfg.given(10, tl), Bool.and(Cfg.given(11, tl), Bool.and(Cfg.given(12, tl), Bool.and(Cfg.given(13, tl), Bool.and(Cfg.given(14, tl), Bool.and(Cfg.given(15, tl), Bool.and(Cfg.given(16, tl), Bool.and(Cfg.given(17, tl), Cfg.given(18, tl))))))))))))))))))

# A configuration the kernel takes: every tag given, and valid.
def Cfg.complete(+tl: List<&2, T.Tlv>) -> Bool:
  Bool.and(Cfg.given_all(tl), Cfg.valid(Cfg.of(tl)))

# A guard timer the edge runs for a row, and how often it has fired; its id
# is the row's key (§ Keys).
type Guard is Data:
  Guard{retries: U32}

def Guard.retries(g: Guard) -> U32:
  match g:
    case Guard{retries}:
      retries

# The AMF's NH chain (TS 33.501 §6.9.2.1.1): the KAMF it hangs from and the
# latest {NH, NCC} pair, the only one kept.
type Nh is Data:
  Nh{k_amf: B.Bytes(), nh: B.Bytes(), ncc: U32}

def Nh.next(c: Nh) -> Nh:
  match c:
    case Nh{+k_amf, nh, ncc}:
      Nh{k_amf, Kd.kdf.nh(k_amf, nh), U32.mod(U32.add(ncc, 1), 8)}

def Nh.same(x: Nh, y: Nh) -> Bool:
  match x y:
    case Nh{+a, +h, +c} Nh{+a2, +h2, +c2}:
      Bool.and(B.bytes_eq(a, a2), Bool.and(B.bytes_eq(h, h2), U32.is_eq(c, c2)))

# At initial setup KgNB is a virtual NH with NCC 0, and the AMF keeps the
# first NH, NCC 1, unsent: the first pair a target gNB gets has NCC 2.
def Nh.initial(k_amf: B.Bytes(), k_gnb: B.Bytes()) -> Nh:
  Nh.next(Nh{k_amf, k_gnb, 0})

# A target gNB's downlink NG-U tunnel for a PDU session: the session's
# identity, the TEID and the IPv4 address.
type Tunnel is Data:
  Tunnel{psi: U32, teid: U32, addr: B.Bytes()}

# The target of an N2 handover (TS 23.502 §4.9.1.3), which knows the UE by
# its AMF-UE-NGAP-ID too: asked with Handover Request; acknowledged, having
# acknowledged with its RAN-UE-NGAP-ID, on a stream, with its tunnels; or gone,
# its UE contexts re-initialised, so that no handover is pending to it and all
# that is left is to send the UE the releases it is owed.
type Leg is Data:
  Asked{target: U32}
  Acked{target: U32, ran: B.Bytes(), stream: U32, tunnels: List<&2, Tunnel>}
  Gone{}

# The target a handover is pending to.
def Leg.pending(l: Leg) -> Maybe<&2, U32>:
  match l:
    case Asked{target}:
      Some{target}
    case Acked{target, ran, stream, tunnels}:
      Some{target}
    case Gone{}:
      None{}

# The side an N2 handover released, the source after Handover Notify or the
# target after a cancel or the guard firing, kept so that its UE Context
# Release Complete is taken as the answer it is: its association and the
# RAN-UE-NGAP-ID it gave, if it gave one.
type Side is Data:
  Side{assoc: U32, ran: Maybe<&2, B.Bytes()>}

# The side released with a handover's target, none when it is gone.
def Leg.side(l: Leg) -> Maybe<&2, Side>:
  match l:
    case Asked{target}:
      Some{Side{target, None{}}}
    case Acked{target, ran, stream, tunnels}:
      Some{Side{target, Some{ran}}}
    case Gone{}:
      None{}

def Side.is(m: Maybe<&2, Side>, +a: U32, +r: B.Bytes()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{Side{assoc, None{}}}:
      U32.is_eq(assoc, a)
    case Some{Side{assoc, Some{ran}}}:
      Bool.and(U32.is_eq(assoc, a), B.bytes_eq(ran, r))

def Side.assoc(m: Maybe<&2, Side>) -> Maybe<&2, U32>:
  match m:
    case Some{Side{assoc, ran}}:
      Some{assoc}
    case None{}:
      None{}

# Association a is a side released before it answered: an answer it sent may
# still be on its way.
def Side.unanswered(m: Maybe<&2, Side>, +a: U32) -> Bool:
  match m:
    case Some{Side{assoc, None{}}}:
      U32.is_eq(assoc, a)
    case _:
      False{}

# Where a UE is in registration. Every phase but Registered carries the guard
# timer that bounds it (T3570 identifying, T3560 authenticating and in security
# mode, T3550 setting up the context, the Path Switch waiting on the UPF, the
# N2 handover's preparation then completion, and the wait for the gNB's UE
# Context Release Complete), so no context waits forever. The Path Switch's
# guard and the N2 handover's are never retried, so their phases hold no retry
# count. A UE in N2 handover stays with its owner, the source, until the
# target's Handover Notify; it holds the {NH, NCC} sent to the target, and the
# PDU session identities it is owed the release of: those of the sessions
# dropped after their Accept while the handover is pending, released once its
# route is fixed (Phase.owe); where its target is gone (Leg), it stays in the
# phase until they are. A registered UE keeps the side its last N2
# handover released until it leaves Registered or that side's association is
# re-initialised. Created is a context the InitialUEMessage has just made,
# before its first procedure places it; no stored context is in it
# (amf.contexts.never_created). The SUPI a SUCI de-conceals to stays in
# Authenticating, out of the SUPI index, until 5G-AKA verifies it. A registered
# UE whose NAS COUNT nears its end renews its keys (Renewing, under T3560): its
# context stays in force through the new challenge, and the context Security
# Mode takes into use replaces it while the old one is kept, retired, until the
# UE completes. Until then no NAS message may go to the UE (TS 33.501 §6.7.2),
# so, as in N2 handover, St.Phase.ctx gives no context and a session's release
# is owed.
type Phase is Data:
  Created{}
  Identifying{guard: Guard}
  Authenticating{guard: Guard, av: Au.Av, resynced: Bool, supi: B.Digits()}
  SecurityMode{guard: Guard, ctx: N.Nas.Ctx, k_amf: B.Bytes()}
  ContextSetup{guard: Guard, ctx: N.Nas.Ctx, nh: Nh, response: Bool, complete: Bool}
  Registered{ctx: N.Nas.Ctx, nh: Nh, released: Maybe<&2, Side>}
  Switching{ctx: N.Nas.Ctx, nh: Nh, released: List<&2, U32>}
  Handover{ctx: N.Nas.Ctx, nh: Nh, source: U32, leg: Leg, owed: List<&2, U32>}
  Renewing{guard: Guard, ctx: N.Nas.Ctx, nh: Nh, step: Renewal}
  Releasing{guard: Guard}

# A renewal's step: the Authentication Request out under the context in
# force, re-synchronised already or not; or the Security Mode Command out
# under the new one, the old context kept and the releases owed meanwhile.
type Renewal is Data:
  Challenge{av: Au.Av, resynced: Bool}
  Rekey{old: N.Nas.Ctx, owed: List<&2, U32>}

# The context a renewal retired, kept until Security Mode completes.
def Renewal.retired(r: Renewal) -> Maybe<&2, N.Nas.Ctx>:
  match r:
    case Challenge{av, resynced}:
      None{}
    case Rekey{old, owed}:
      Some{old}

# The context in force at a renewal's step, c: none while its Security
# Mode is pending.
def Renewal.ctx(r: Renewal, c: N.Nas.Ctx) -> Maybe<&2, N.Nas.Ctx>:
  match r:
    case Challenge{av, resynced}:
      Some{c}
    case Rekey{old, owed}:
      None{}

def Phase.guard(p: Phase) -> Maybe<&2, Guard>:
  match p:
    case Created{}:
      None{}
    case Identifying{guard}:
      Some{guard}
    case Authenticating{guard, av, resynced, supi}:
      Some{guard}
    case SecurityMode{guard, ctx, k_amf}:
      Some{guard}
    case ContextSetup{guard, ctx, nh, response, complete}:
      Some{guard}
    case Registered{ctx, nh, released}:
      None{}
    case Switching{ctx, nh, released}:
      Some{Guard{0}}
    case Handover{ctx, nh, source, leg, owed}:
      Some{Guard{0}}
    case Renewing{guard, ctx, nh, step}:
      Some{guard}
    case Releasing{guard}:
      Some{guard}

# Registered, or waiting under its guard; Created is neither.
def Phase.guarded(p: Phase) -> Bool:
  match p:
    case Created{}:
      False{}
    case Registered{ctx, nh, released}:
      True{}
    case other:
      Tb.Table.present(Guard, Phase.guard(other))

def Phase.with_guard(p: Phase, g: Guard) -> Phase:
  match p:
    case Identifying{guard}:
      Identifying{g}
    case Authenticating{guard, av, resynced, supi}:
      Authenticating{g, av, resynced, supi}
    case SecurityMode{guard, ctx, k_amf}:
      SecurityMode{g, ctx, k_amf}
    case ContextSetup{guard, ctx, nh, response, complete}:
      ContextSetup{g, ctx, nh, response, complete}
    case Renewing{guard, ctx, nh, step}:
      Renewing{g, ctx, nh, step}
    case Releasing{guard}:
      Releasing{g}
    case other:
      other

# The NAS security context in force, once there is one.
def Phase.ctx(p: Phase) -> Maybe<&2, N.Nas.Ctx>:
  match p:
    case SecurityMode{guard, ctx, k_amf}:
      Some{ctx}
    case ContextSetup{guard, ctx, nh, response, complete}:
      Some{ctx}
    case Registered{ctx, nh, released}:
      Some{ctx}
    case Switching{ctx, nh, released}:
      Some{ctx}
    case Renewing{guard, ctx, nh, step}:
      Renewal.ctx(step, ctx)
    case _:
      None{}

# The NAS security context a phase holds, in force or not: a UE in N2
# handover holds the one it goes back to, and one whose renewal's Security
# Mode is pending the new one, which Phase.ctx does not give, as no NAS
# message goes to it meanwhile.
def Phase.nas(p: Phase) -> Maybe<&2, N.Nas.Ctx>:
  match p:
    case Handover{ctx, nh, source, leg, owed}:
      Some{ctx}
    case Renewing{guard, ctx, nh, step}:
      Some{ctx}
    case other:
      Phase.ctx(other)

def Phase.with_ctx(p: Phase, c: N.Nas.Ctx) -> Phase:
  match p:
    case SecurityMode{guard, ctx, k_amf}:
      SecurityMode{guard, c, k_amf}
    case ContextSetup{guard, ctx, nh, response, complete}:
      ContextSetup{guard, c, nh, response, complete}
    case Registered{ctx, nh, released}:
      Registered{c, nh, released}
    case Switching{ctx, nh, released}:
      Switching{c, nh, released}
    case Renewing{guard, ctx, nh, step}:
      Renewing{guard, c, nh, step}
    case other:
      other

# A session dropped after its Accept while the UE's N2 handover is pending is
# owed to the UE, once: its PDU Session Release Command goes when the
# handover's route is fixed (TS 23.502 §4.9.1.3.1), not through a source the
# target may already have taken the UE from; while its renewal's Security
# Mode is pending, once Security Mode completes (TS 33.501 §6.7.2). Any
# other phase owes nothing, as the UE is told at once or has no context left
# to tell.
def Owed.has(+psi: U32, owed: List<&2, U32>) -> Bool:
  match owed:
    case Nil{}:
      False{}
    case +p <> more:
      Bool.or(U32.is_eq(p, psi), Owed.has(psi, more))

def Owed.add_if(+psi: U32, +owed: List<&2, U32>, held: Bool) -> List<&2, U32>:
  match held:
    case True{}:
      owed
    case False{}:
      List.append(&2, U32, owed, [psi])

# The identity added last, unless it is owed already.
def Owed.add(+psi: U32, +owed: List<&2, U32>) -> List<&2, U32>:
  Owed.add_if(psi, owed, Owed.has(psi, owed))

# The identities of more added in turn, each unless it is owed already.
def Owed.add_all(more: List<&2, U32>, +owed: List<&2, U32>) -> List<&2, U32>:
  match more:
    case Nil{}:
      owed
    case +p <> rest:
      Owed.add_all(rest, Owed.add(p, owed))

# No identity listed twice.
def Owed.distinct(owed: List<&2, U32>) -> Bool:
  match owed:
    case Nil{}:
      True{}
    case p <> +more:
      Bool.and(Bool.not(Owed.has(p, more)), Owed.distinct(more))

def Phase.owe(p: Phase, +psi: U32) -> Phase:
  match p:
    case Handover{ctx, nh, source, leg, +owed}:
      Handover{ctx, nh, source, leg, Owed.add(psi, owed)}
    case Renewing{guard, ctx, nh, Rekey{old, +owed}}:
      Renewing{guard, ctx, nh, Rekey{old, Owed.add(psi, owed)}}
    case other:
      other

# The releases a phase owes the UE, each listed once.
def Phase.owed(p: Phase) -> List<&2, U32>:
  match p:
    case Handover{ctx, nh, source, leg, owed}:
      owed
    case Renewing{guard, ctx, nh, Rekey{old, owed}}:
      owed
    case _:
      []

def Phase.owes(p: Phase, +psi: U32) -> Bool:
  Owed.has(psi, Phase.owed(p))

def Phase.owed_once(p: Phase) -> Bool:
  Owed.distinct(Phase.owed(p))

# The target of the N2 handover pending, if any.
def Phase.pending(p: Phase) -> Maybe<&2, U32>:
  match p:
    case Handover{ctx, nh, source, leg, owed}:
      Leg.pending(leg)
    case _:
      None{}

# The {NH, NCC} pair the phase holds, from Security Mode Complete on.
def Phase.nh(p: Phase) -> Maybe<&2, Nh>:
  match p:
    case ContextSetup{guard, ctx, nh, response, complete}:
      Some{nh}
    case Registered{ctx, nh, released}:
      Some{nh}
    case Switching{ctx, nh, released}:
      Some{nh}
    case Handover{ctx, nh, source, leg, owed}:
      Some{nh}
    case Renewing{guard, ctx, nh, step}:
      Some{nh}
    case _:
      None{}

# The context a renewal retired, while its new one is not yet complete.
def Phase.retired(p: Phase) -> Maybe<&2, N.Nas.Ctx>:
  match p:
    case Renewing{guard, ctx, nh, step}:
      Renewal.retired(step)
    case _:
      None{}

# The K_AMF a context in Security Mode derived, which its NH chain will start
# from; none in any other phase.
def Phase.mode_k_amf(p: Phase) -> Maybe<&2, B.Bytes()>:
  match p:
    case SecurityMode{guard, ctx, k_amf}:
      Some{k_amf}
    case _:
      None{}

# Association a, under RAN-UE-NGAP-ID r, is the side a handover released.
def Phase.released(p: Phase, +a: U32, +r: B.Bytes()) -> Bool:
  match p:
    case Registered{ctx, nh, released}:
      Side.is(released, a, r)
    case _:
      False{}

def Phase.refused(p: Phase) -> List<&2, U32>:
  match p:
    case Switching{ctx, nh, released}:
      released
    case _:
      []

def Phase.idle(p: Phase) -> Bool:
  Bool.not(Tb.Table.present(U32, Phase.pending(p)))

# In no N2 handover, pending or ended with the releases its UE is owed still to go.
def Phase.steady(p: Phase) -> Bool:
  match p:
    case Handover{ctx, nh, source, leg, owed}:
      False{}
    case _:
      True{}

# A UE in N2 handover, or whose renewal's Security Mode is pending, keeps
# its NAS security context, though no NAS message goes to it meanwhile.
def Phase.secured(p: Phase) -> Bool:
  Tb.Table.present(N.Nas.Ctx, Phase.nas(p))

# No NAS message can go to the UE any more: the phase holds no NAS security
# context, or one in force at a downlink COUNT with no room. One kept through
# an N2 handover or a renewal's pending Security Mode is not yet in force.
def Phase.deaf_in(m: Maybe<&2, N.Nas.Ctx>, secured: Bool) -> Bool:
  match m:
    case None{}:
      Bool.not(secured)
    case Some{c}:
      Bool.not(N.Nas.Count.room(N.Nas.Ctx.dl(c)))

def Phase.deaf(+p: Phase) -> Bool:
  Phase.deaf_in(Phase.ctx(p), Phase.secured(p))

# A UE whose handover's target is gone waits for its guard, which sends it the
# releases it is owed.
def Leg.gone(l: Leg) -> Bool:
  match l:
    case Gone{}:
      True{}
    case _:
      False{}

def Phase.gone(p: Phase) -> Bool:
  match p:
    case Handover{ctx, nh, source, leg, owed}:
      Leg.gone(leg)
    case _:
      False{}

# A registered UE whose NAS context has no room left waits for its guard,
# which releases it.
def Phase.spent(p: Phase) -> Bool:
  match p:
    case Registered{ctx, nh, released}:
      Bool.not(N.Nas.Count.room(N.Nas.Ctx.dl(ctx)))
    case _:
      False{}

# A handover pending to target t belongs to association a when a is the source
# it started from and not its target.
def Leg.owned_by(t: Maybe<&2, U32>, +source: U32, +a: U32) -> Bool:
  match t:
    case Some{target}:
      Bool.and(U32.is_eq(a, source), Bool.not(U32.is_eq(target, source)))
    case None{}:
      True{}

def Phase.owned_by(p: Phase, +a: U32) -> Bool:
  match p:
    case Handover{ctx, nh, +source, leg, owed}:
      Leg.owned_by(Leg.pending(leg), source, a)
    case _:
      True{}

# A UE context: the NGAP association that owns it, its RAN-UE-NGAP-ID there,
# the stream its InitialUEMessage arrived on, its SUPI once authenticated and
# its 5G-TMSI once given,
# the plain Registration Request, the ngKSI in use, its phase and the last
# downlink NAS message, plain: when the guard fires it goes again, sealed
# afresh under the phase's NAS context if it holds one (Gmm.again).
type Ue is Data:
  Ue{assoc: U32, ran_id: B.Bytes(), stream: U32, supi: Maybe<&2, B.Digits()>, tmsi: Maybe<&2, U32>, reg: B.Bytes(), ngksi: U32, phase: Phase, last_dl: B.Bytes()}

def Ue.assoc(u: Ue) -> U32:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      assoc

def Ue.ran_id(u: Ue) -> B.Bytes():
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      ran_id

def Ue.stream(u: Ue) -> U32:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      stream

def Ue.supi(u: Ue) -> Maybe<&2, B.Digits()>:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      supi

def Ue.tmsi(u: Ue) -> Maybe<&2, U32>:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      tmsi

def Ue.reg(u: Ue) -> B.Bytes():
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      reg

def Ue.ngksi(u: Ue) -> U32:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      ngksi

def Ue.phase(u: Ue) -> Phase:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      phase

def Ue.last_dl(u: Ue) -> B.Bytes():
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      last_dl

def Ue.guard(u: Ue) -> Maybe<&2, Guard>:
  Phase.guard(Ue.phase(u))

# What a renewal sends its UE, changed with the phase: the ngKSI it names and
# the message T3560 repeats.
type Sent is Data:
  Sent{ngksi: U32, dl: B.Bytes()}

def Sent.ngksi(m: Maybe<&2, Sent>, before: U32) -> U32:
  match m:
    case None{}:
      before
    case Some{Sent{ngksi, dl}}:
      ngksi

def Sent.dl(m: Maybe<&2, Sent>, before: B.Bytes()) -> B.Bytes():
  match m:
    case None{}:
      before
    case Some{Sent{ngksi, dl}}:
      dl

# The context in another phase, its identity as it was.
def Ue.turned(u: Ue, p: Phase, +sent: Maybe<&2, Sent>) -> Ue:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      Ue{assoc, ran_id, stream, supi, tmsi, reg, Sent.ngksi(sent, ngksi), p, Sent.dl(sent, last_dl)}

def Ue.with_phase(u: Ue, p: Phase) -> Ue:
  Ue.turned(u, p, None{})

def Ue.with_dl(u: Ue, p: Phase, dl: B.Bytes()) -> Ue:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, p, dl}

def Ue.with_supi(u: Ue, s: B.Digits()) -> Ue:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      Ue{assoc, ran_id, stream, Some{s}, tmsi, reg, ngksi, phase, last_dl}

def Ue.with_tmsi(u: Ue, t: U32) -> Ue:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      Ue{assoc, ran_id, stream, supi, Some{t}, reg, ngksi, phase, last_dl}

def Ue.with_reg(u: Ue, r: B.Bytes()) -> Ue:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      Ue{assoc, ran_id, stream, supi, tmsi, r, ngksi, phase, last_dl}

# The context owned by another association, under its RAN-UE-NGAP-ID and stream there.
def Ue.moved(u: Ue, a: U32, r: B.Bytes(), s: U32, p: Phase) -> Ue:
  match u:
    case Ue{assoc, ran_id, stream, supi, tmsi, reg, ngksi, phase, last_dl}:
      Ue{a, r, s, supi, tmsi, reg, ngksi, p, last_dl}

# The context is owned by the source of its pending handover, if any.
def Ue.single(+u: Ue) -> Bool:
  Phase.owned_by(Ue.phase(u), Ue.assoc(u))

# The phase p belongs to the context m, if any.
def Ue.fits(p: Phase, m: Maybe<&2, Ue>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{w}:
      Phase.owned_by(p, Ue.assoc(w))

def Ue.pending(m: Maybe<&2, Ue>) -> Maybe<&2, U32>:
  match m:
    case None{}:
      None{}
    case Some{u}:
      Phase.pending(Ue.phase(u))

def Ue.steady(m: Maybe<&2, Ue>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{u}:
      Phase.steady(Ue.phase(u))

def Ue.nh(m: Maybe<&2, Ue>) -> Maybe<&2, Nh>:
  match m:
    case None{}:
      None{}
    case Some{u}:
      Phase.nh(Ue.phase(u))

def Ue.nas(m: Maybe<&2, Ue>) -> Maybe<&2, N.Nas.Ctx>:
  match m:
    case None{}:
      None{}
    case Some{u}:
      Phase.nas(Ue.phase(u))

def Ue.retired(m: Maybe<&2, Ue>) -> Maybe<&2, N.Nas.Ctx>:
  match m:
    case None{}:
      None{}
    case Some{u}:
      Phase.retired(Ue.phase(u))

def Ue.owed(m: Maybe<&2, Ue>) -> List<&2, U32>:
  match m:
    case None{}:
      []
    case Some{u}:
      Phase.owed(Ue.phase(u))

def Ue.owes(m: Maybe<&2, Ue>, +psi: U32) -> Bool:
  Owed.has(psi, Ue.owed(m))

# The sessions refused so far in the Path Switch the context is in.
def Ue.refused(m: Maybe<&2, Ue>) -> List<&2, U32>:
  match m:
    case None{}:
      []
    case Some{u}:
      Phase.refused(Ue.phase(u))

def Ue.owed_once(m: Maybe<&2, Ue>) -> Bool:
  Owed.distinct(Ue.owed(m))

def Ue.deaf(m: Maybe<&2, Ue>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{u}:
      Phase.deaf(Ue.phase(u))

def Ue.mode_k_amf(m: Maybe<&2, Ue>) -> Maybe<&2, B.Bytes()>:
  match m:
    case None{}:
      None{}
    case Some{u}:
      Phase.mode_k_amf(Ue.phase(u))

def Ue.released(m: Maybe<&2, Ue>, +a: U32, +r: B.Bytes()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{u}:
      Phase.released(Ue.phase(u), a, r)

# Both absent, or both owned by the same association under the same RAN-UE-NGAP-ID.
def Ue.same_owner(a: Maybe<&2, Ue>, b: Maybe<&2, Ue>) -> Bool:
  match a b:
    case None{} None{}:
      True{}
    case Some{+u} Some{+v}:
      Bool.and(U32.is_eq(Ue.assoc(u), Ue.assoc(v)), B.bytes_eq(Ue.ran_id(u), Ue.ran_id(v)))
    case _ _:
      False{}

# Present, and owned by association a.
def Ue.on(m: Maybe<&2, Ue>, +a: U32) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{u}:
      U32.is_eq(Ue.assoc(u), a)

# A PDU session, keyed by its local SEID. Its identity (the UE, the PDU
# session identity, the UE IPv4 address, the N3 uplink TEID) never changes;
# the rest does as the procedure advances.
type SId is Data:
  SId{ue: U32, psi: U32, ip: U32, teid: U32}

# Where a session is: PFCP Session Establishment pending (the PTI, the Accept
# to send on success and the request, kept to send again), the gNB's resource
# setup pending, the PFCP Session Modification with the gNB's tunnel pending
# (the request kept the same way), the one repointing the downlink to a Path
# Switch's target pending (likewise), active, or the PFCP Session Deletion
# pending (likewise): its address, TEID and SEID stay held until the UPF
# answers or the retries run out, and it belongs to no UE any more. A guard
# counts its PFCP request's retransmissions.
type SPhase is Data:
  Creating{guard: Guard, pti: U32, accept: Sm.Sm, request: B.Bytes()}
  Setting{guard: Guard, pti: U32}
  Modifying{guard: Guard, request: B.Bytes()}
  Repointing{guard: Guard, request: B.Bytes()}
  Deleting{guard: Guard, request: B.Bytes()}
  Active{}

def SPhase.guard(p: SPhase) -> Maybe<&2, Guard>:
  match p:
    case Creating{guard, pti, accept, request}:
      Some{guard}
    case Setting{guard, pti}:
      Some{guard}
    case Modifying{guard, request}:
      Some{guard}
    case Repointing{guard, request}:
      Some{guard}
    case Deleting{guard, request}:
      Some{guard}
    case Active{}:
      None{}

# A session repointed by a Path Switch or an N2 handover, waiting for the UPF.
def SPhase.repointing(p: SPhase) -> Bool:
  match p:
    case Repointing{guard, request}:
      True{}
    case _:
      False{}

# The UPF has been asked something and has not answered.
def SPhase.asked(p: SPhase) -> Bool:
  match p:
    case Setting{guard, pti}:
      False{}
    case Active{}:
      False{}
    case _:
      True{}

# Not being deleted: a session belongs to its UE until it is.
def SPhase.live(p: SPhase) -> Bool:
  match p:
    case Deleting{guard, request}:
      False{}
    case _:
      True{}

# The UPF knows a session exactly when it is past Creating.
def SPhase.knows(p: SPhase, +known: Bool) -> Bool:
  match p:
    case Creating{guard, pti, accept, request}:
      Bool.not(known)
    case _:
      known

# The UP function's SEID, the sequence number of the PFCP request pending, the phase.
type SVar is Data:
  SVar{up_seid: B.Bytes(), seq: U32, phase: SPhase}

type Session is Data:
  Session{id: SId, var: SVar}

def Session.id(s: Session) -> SId:
  match s:
    case Session{id, var}:
      id

def Session.var(s: Session) -> SVar:
  match s:
    case Session{id, var}:
      var

def Session.with_var(s: Session, v: SVar) -> Session:
  match s:
    case Session{id, var}:
      Session{id, v}

def SId.ue(i: SId) -> U32:
  match i:
    case SId{ue, psi, ip, teid}:
      ue

def SId.psi(i: SId) -> U32:
  match i:
    case SId{ue, psi, ip, teid}:
      psi

def SId.ip(i: SId) -> U32:
  match i:
    case SId{ue, psi, ip, teid}:
      ip

def SId.teid(i: SId) -> U32:
  match i:
    case SId{ue, psi, ip, teid}:
      teid

def Session.ue(s: Session) -> U32:
  SId.ue(Session.id(s))

def Session.psi(s: Session) -> U32:
  SId.psi(Session.id(s))

def Session.ip(s: Session) -> U32:
  SId.ip(Session.id(s))

def Session.teid(s: Session) -> U32:
  SId.teid(Session.id(s))

def SVar.up_seid(v: SVar) -> B.Bytes():
  match v:
    case SVar{up_seid, seq, phase}:
      up_seid

def SVar.seq(v: SVar) -> U32:
  match v:
    case SVar{up_seid, seq, phase}:
      seq

def SVar.phase(v: SVar) -> SPhase:
  match v:
    case SVar{up_seid, seq, phase}:
      phase

def Session.up_seid(s: Session) -> B.Bytes():
  SVar.up_seid(Session.var(s))

def Session.seq(s: Session) -> U32:
  SVar.seq(Session.var(s))

def Session.phase(s: Session) -> SPhase:
  SVar.phase(Session.var(s))

# The UPF knows a session once it has answered with its UP SEID, eight octets.
def Session.known(s: Session) -> Bool:
  Nat.is_eq(List.length(&2, U32, Session.up_seid(s)), 8n)

# The response numbered n answers the request that went with seq: a message has
# the low 24 bits (TS 29.244 §7.2.2) of a count that goes on past them.
def Seq.answers(+n: U32, +seq: U32) -> Bool:
  U32.is_eq(U32.and(16777215, seq), n)

# It answers the request the session waits on.
def Session.answered_by(+s: Session, +n: U32) -> Bool:
  Bool.and(SPhase.asked(Session.phase(s)), Seq.answers(n, Session.seq(s)))

# The UE a session belongs to, which its actions are tagged with: none once it
# is being deleted, as that UE may be gone (amf.sessions.owned).
def Session.tag(+s: Session) -> Maybe<&2, U32>:
  Tb.Table.hit(U32, Session.ue(s), None{}, SPhase.live(Session.phase(s)))

# The session's UE holds a context, or the session is being deleted.
def Session.owned(+s: Session, +ues: Tb.Table(Ue)) -> Bool:
  Bool.or(Bool.not(Tb.Table.present(U32, Session.tag(s))), Tb.Table.has(Ue, Session.ue(s), ues))

# The PFCP request the SMF waits on the answer to: an Association Setup
# Request, a Heartbeat Request while the association is up (with the UPF's
# Recovery Time Stamp once known), or an Association Update Request verifying
# that the UPF still holds the association after a same-stamp Heartbeat Response.
type Req is Data:
  Setup{}
  Heartbeat{stamp: Maybe<&2, U32>}
  Probe{stamp: U32}

# The PFCP association with the UPF, which the SMF starts: waiting on the
# answer to a request (its bytes, its sequence number and how often it was
# sent again), paused after too many tries, set up with sessions of the last
# one still to be given up, or up.
type Link is Data:
  Idle{}
  Waiting{req: Req, request: B.Bytes(), seq: U32, resent: U32}
  Paused{}
  Clearing{}
  Up{stamp: U32}

# N4: the PFCP recovery stamp chosen at Config, and the association.
type N4 is Data:
  N4{recovery: B.Bytes(), link: Link}

# Timer 0 is the N4 association's; a context's or a session's guard is its key.
def N4.timer() -> U32:
  0

def N4.recovery(n: N4) -> B.Bytes():
  match n:
    case N4{recovery, link}:
      recovery

def N4.link(n: N4) -> Link:
  match n:
    case N4{recovery, link}:
      link

def N4.with_link(n: N4, l: Link) -> N4:
  match n:
    case N4{recovery, link}:
      N4{recovery, l}

type State is Data:
  State{config: Maybe<&2, Cfg>, subs: List<&2, Au.Subscriber>, assocs: Tb.Table(B.Bytes()), ues: Tb.Table(Ue), sessions: Tb.Table(Session), pfcp_seq: U32, next_ue: U32, n4: N4}

def State.initial() -> State:
  State{None{}, [], [], [], [], 1, 1, N4{[], Idle{}}}

def State.config(st: State) -> Maybe<&2, Cfg>:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      config

def State.subs(st: State) -> List<&2, Au.Subscriber>:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      subs

def State.assocs(st: State) -> Tb.Table(B.Bytes()):
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      assocs

def State.ues(st: State) -> Tb.Table(Ue):
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      ues

def State.sessions(st: State) -> Tb.Table(Session):
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      sessions

def State.pfcp_seq(st: State) -> U32:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      pfcp_seq

def State.next_ue(st: State) -> U32:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      next_ue

def State.n4(st: State) -> N4:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      n4

# Associations
# ------------
# The NGAP associations whose gNB has completed NG Setup (TS 38.413 §8.7.1),
# each with its Global RAN Node ID as NGAP encodes it.

def Assocs.has(+a: U32, as: Tb.Table(B.Bytes())) -> Bool:
  Tb.Table.has(B.Bytes(), a, as)

def Assocs.drop(+a: U32, as: Tb.Table(B.Bytes())) -> Tb.Table(B.Bytes()):
  match as:
    case Nil{}:
      []
    case (+b, id) <> more:
      Tb.Table.keep(B.Bytes(), b, id, Assocs.drop(a, more), Bool.not(U32.is_eq(b, a)))

def Assocs.set(+a: U32, id: B.Bytes(), +as: Tb.Table(B.Bytes()), ok: Bool) -> Tb.Table(B.Bytes()):
  match ok:
    case True{}:
      (a, id) <> Assocs.drop(a, as)
    case False{}:
      Assocs.drop(a, as)

# The association of the gNB with a Global RAN Node ID, the latest set up.
def Assocs.of(+id: B.Bytes(), as: Tb.Table(B.Bytes())) -> Maybe<&2, U32>:
  match as:
    case Nil{}:
      None{}
    case (a, gid) <> more:
      Tb.Table.hit(U32, a, Assocs.of(id, more), B.bytes_eq(gid, id))

def State.with_assocs(st: State, as: Tb.Table(B.Bytes())) -> State:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      State{config, subs, as, ues, sessions, pfcp_seq, next_ue, n4}

def State.with_subs(st: State, subs2: List<&2, Au.Subscriber>) -> State:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      State{config, subs2, assocs, ues, sessions, pfcp_seq, next_ue, n4}

# The state but for its UE contexts.
def State.rowless(st: State) -> State:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      State{config, subs, assocs, [], sessions, pfcp_seq, next_ue, n4}

# NG Setup answered: the association is set up when it succeeded, and not
# otherwise.
def State.ready(+st: State, +a: U32, id: B.Bytes(), ok: Bool) -> State:
  State.with_assocs(st, Assocs.set(a, id, State.assocs(st), ok))

# UE contexts of an association
# -----------------------------

# No context is owned by association a.
def Ues.none_assoc(+a: U32, ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (key, u) <> more:
      Bool.and(Bool.not(U32.is_eq(Ue.assoc(u), a)), Ues.none_assoc(a, more))

# Every context is owned by an association that has completed NG Setup.
def Ues.set_up(ues: Tb.Table(Ue), +as: Tb.Table(B.Bytes())) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (key, u) <> more:
      Bool.and(Assocs.has(Ue.assoc(u), as), Ues.set_up(more, as))

# Indexes
# -------
# The secondary indexes (SUPI, 5G-TMSI, RAN-UE-NGAP-ID per association) are
# the contexts themselves, searched; two rows conflict when they share a key
# or an identity. A sieve names the rows to keep.

def Maybe.same_bytes(a: Maybe<&2, B.Bytes()>, b: Maybe<&2, B.Bytes()>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      B.bytes_eq(x, y)
    case _ _:
      False{}

def Maybe.same_u32(a: Maybe<&2, U32>, b: Maybe<&2, U32>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      U32.is_eq(x, y)
    case _ _:
      False{}

def Ue.conflicts(+u: Ue, +v: Ue) -> Bool:
  Bool.or(Maybe.same_bytes(Ue.supi(u), Ue.supi(v)), Bool.or(Maybe.same_u32(Ue.tmsi(u), Ue.tmsi(v)), Bool.and(U32.is_eq(Ue.assoc(u), Ue.assoc(v)), B.bytes_eq(Ue.ran_id(u), Ue.ran_id(v)))))

def Row.conflicts(key: U32, u: Ue, k: U32, v: Ue) -> Bool:
  Bool.or(U32.is_eq(k, key), Ue.conflicts(u, v))

def Ues.clear(+key: U32, +u: Ue, ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (k, v) <> more:
      Bool.and(Bool.not(Row.conflicts(key, u, k, v)), Ues.clear(key, u, more))

# Some context holds 5G-TMSI t.
def Ues.has_tmsi(+t: U32, ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      False{}
    case (key, u) <> more:
      Bool.or(Maybe.same_u32(Some{t}, Ue.tmsi(u)), Ues.has_tmsi(t, more))

# Some context with this SUPI holds a NAS security context, which exists only
# once 5G-AKA has verified the SUPI.
def Ue.secures(+u: Ue, s: Maybe<&2, B.Digits()>) -> Bool:
  Bool.and(Maybe.same_bytes(Ue.supi(u), s), Phase.secured(Ue.phase(u)))

def Ues.secured(+s: Maybe<&2, B.Digits()>, ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      False{}
    case (key, u) <> more:
      Bool.or(Ue.secures(u, s), Ues.secured(s, more))

# A context that holds a NAS security context has its SUPI, as it exists only
# once 5G-AKA has verified the SUPI.
def Ue.identified(m: Maybe<&2, Ue>) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{+u}:
      Bool.or(Bool.not(Phase.secured(Ue.phase(u))), Tb.Table.present(B.Digits(), Ue.supi(u)))

def Ue.gone(m: Maybe<&2, Ue>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{u}:
      Phase.gone(Ue.phase(u))

def Ue.spent(m: Maybe<&2, Ue>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{u}:
      Phase.spent(Ue.phase(u))

def Ues.identified(ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (key, u) <> more:
      Bool.and(Ue.identified(Some{u}), Ues.identified(more))

# No two rows share a key or an index.
def Ues.unique(ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (+key, +u) <> +more:
      Bool.and(Ues.clear(key, u, more), Ues.unique(more))

# Every context with a pending handover is owned by its source.
def Ues.single(ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (key, +u) <> more:
      Bool.and(Ue.single(u), Ues.single(more))

# Every context with a pending handover waits under its guard.
def Ues.timed(ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (key, +u) <> more:
      Bool.and(Bool.or(Phase.idle(Ue.phase(u)), Tb.Table.present(Guard, Ue.guard(u))), Ues.timed(more))

# Every context is registered or waits under its guard.
def Ues.guarded(ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (key, u) <> more:
      Bool.and(Phase.guarded(Ue.phase(u)), Ues.guarded(more))

type Sieve is Data:
  Others{assoc: U32}
  Clear{key: U32, u: Ue}
  Victims{key: U32, u: Ue}
  Except{key: U32}

def Sieve.keeps(s: Sieve, k: U32, v: Ue) -> Bool:
  match s:
    case Others{a}:
      Bool.not(U32.is_eq(Ue.assoc(v), a))
    case Clear{key, u}:
      Bool.not(Row.conflicts(key, u, k, v))
    case Victims{key, u}:
      Bool.and(Bool.not(U32.is_eq(k, key)), Ue.conflicts(u, v))
    case Except{key}:
      Bool.not(U32.is_eq(k, key))

def Ues.sift(+s: Sieve, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  match ues:
    case Nil{}:
      []
    case (+k, +v) <> more:
      Tb.Table.keep(Ue, k, v, Ues.sift(s, more), Sieve.keeps(s, k, v))

# The contexts not owned by association a.
def Ues.drop_assoc(a: U32, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  Ues.sift(Others{a}, ues)

# RAN-UE-NGAP-ID ran names no context on association assoc but the one keyed key.
def Ues.ran_free(+key: U32, +assoc: U32, +ran: B.Bytes(), ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (+k, +v) <> more:
      Bool.and(Bool.not(Bool.and(Bool.not(U32.is_eq(k, key)), Bool.and(U32.is_eq(Ue.assoc(v), assoc), B.bytes_eq(Ue.ran_id(v), ran)))), Ues.ran_free(key, assoc, ran, more))

# The context takes the place of its key and of every context it conflicts with.
def Ues.put(+key: U32, +u: Ue, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  (key, u) <> Ues.sift(Clear{key, u}, ues)

# The rows under other keys that a context would take the place of.
def Ues.evicted(key: U32, u: Ue, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  Ues.sift(Victims{key, u}, ues)

def Ues.del(key: U32, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  Ues.sift(Except{key}, ues)

# A phase change in place: the row under the key, its identity untouched.
def Ue.rephase_if(u: Ue, p: Phase, +sent: Maybe<&2, Sent>, hit: Bool) -> Ue:
  match hit:
    case True{}:
      Ue.turned(u, p, sent)
    case False{}:
      u

def Ues.rephase(+key: U32, +p: Phase, +sent: Maybe<&2, Sent>, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  match ues:
    case Nil{}:
      []
    case (+k, u) <> more:
      (k, Ue.rephase_if(u, p, sent, U32.is_eq(k, key))) <> Ues.rephase(key, p, sent, more)

def Ue.owe_if(+u: Ue, +psi: U32, hit: Bool) -> Ue:
  match hit:
    case True{}:
      Ue.with_phase(u, Phase.owe(Ue.phase(u), psi))
    case False{}:
      u

def Ues.owe(+key: U32, +psi: U32, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  match ues:
    case Nil{}:
      []
    case (+k, +u) <> more:
      (k, Ue.owe_if(u, psi, U32.is_eq(k, key))) <> Ues.owe(key, psi, more)

# Each context that is owed something, owed those instead.
def Owed.instead(was: List<&2, U32>, +owed: List<&2, U32>) -> List<&2, U32>:
  match was:
    case Nil{}:
      []
    case p <> more:
      owed

def Phase.owing(+owed: List<&2, U32>, p: Phase) -> Phase:
  match p:
    case Handover{ctx, nh, source, leg, was}:
      Handover{ctx, nh, source, leg, Owed.instead(was, owed)}
    case Renewing{guard, ctx, nh, Rekey{old, was}}:
      Renewing{guard, ctx, nh, Rekey{old, Owed.instead(was, owed)}}
    case other:
      other

def Ues.owing(+owed: List<&2, U32>, ues: Tb.Table(Ue)) -> Tb.Table(Ue):
  match ues:
    case Nil{}:
      []
    case (k, +u) <> more:
      (k, Ue.with_phase(u, Phase.owing(owed, Ue.phase(u)))) <> Ues.owing(owed, more)

def State.owing(+owed: List<&2, U32>, st: State) -> State:
  match st:
    case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
      State{config, subs, assocs, Ues.owing(owed, ues), sessions, pfcp_seq, next_ue, n4}

# n for each row of a table.
def Rows.times(-V: Data, +n: Nat, t: Tb.Table(V)) -> Nat:
  match t:
    case Nil{}:
      0n
    case row <> more:
      Nat.add(n, Rows.times(V, n, more))

# Sessions
# --------
# The session indexes (UE IPv4, uplink TEID, the PDU session identity of a
# UE) are the sessions themselves, searched, like the UE indexes. A session
# being deleted keeps its address and TEID but no PDU session identity, which
# its UE may give a new session.

def Session.conflicts(+a: Session, +b: Session) -> Bool:
  Bool.or(U32.is_eq(Session.ip(a), Session.ip(b)), Bool.or(U32.is_eq(Session.teid(a), Session.teid(b)), Bool.and(Maybe.same_u32(Session.tag(a), Session.tag(b)), U32.is_eq(Session.psi(a), Session.psi(b)))))

def SRow.conflicts(key: U32, s: Session, k: U32, t: Session) -> Bool:
  Bool.or(U32.is_eq(k, key), Session.conflicts(s, t))

def Sessions.clear(+key: U32, +s: Session, sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (k, t) <> more:
      Bool.and(Bool.not(SRow.conflicts(key, s, k, t)), Sessions.clear(key, s, more))

def Sessions.unique(sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (+key, +s) <> +more:
      Bool.and(Sessions.clear(key, s, more), Sessions.unique(more))

# Every session belongs to a context of the table, but those being deleted.
def Sessions.owned(sessions: Tb.Table(Session), +ues: Tb.Table(Ue)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (k, +s) <> more:
      Bool.and(Session.owned(s, ues), Sessions.owned(more, ues))

# The UPF knows every session past Creating and none being created.
def Sessions.known(sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (k, +s) <> more:
      Bool.and(SPhase.knows(Session.phase(s), Session.known(s)), Sessions.known(more))

# Being deleted under a guard that has not fired yet.
def SPhase.fresh(p: SPhase) -> Bool:
  match p:
    case Deleting{guard, request}:
      U32.is_eq(Guard.retries(guard), 0)
    case _:
      False{}

# No session belongs to a UE: those left are being deleted.
def Sessions.dying(sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (k, s) <> more:
      Bool.and(Bool.not(SPhase.live(Session.phase(s))), Sessions.dying(more))

# Some session under the key belongs to a UE; and every session of one table
# that does is of the other under its key.
def Sessions.lives(+key: U32, sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      False{}
    case (+k, s) <> more:
      Bool.or(Bool.and(U32.is_eq(k, key), SPhase.live(Session.phase(s))), Sessions.lives(key, more))

def Sessions.within(sessions: Tb.Table(Session), +before: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (k, s) <> more:
      Bool.and(Bool.or(Bool.not(SPhase.live(Session.phase(s))), Sessions.lives(k, before)), Sessions.within(more, before))

# The Accept went out, or the session is being deleted.
def SPhase.created(p: SPhase) -> Bool:
  match p:
    case Creating{guard, pti, accept, request}:
      False{}
    case _:
      True{}

# What every session under a key is: not being deleted, or being deleted
# under a guard that has not fired yet (its Session Deletion Request has just
# gone). A key no session holds has every such property.
type SEach is Data:
  SLive{}
  SFresh{}

def SEach.holds(e: SEach, +s: Session) -> Bool:
  match e:
    case SLive{}:
      SPhase.live(Session.phase(s))
    case SFresh{}:
      SPhase.fresh(Session.phase(s))

def Sessions.each(+key: U32, +e: SEach, sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (+k, +s) <> more:
      Bool.and(Bool.or(Bool.not(U32.is_eq(k, key)), SEach.holds(e, s)), Sessions.each(key, e, more))

# Which sessions to keep: those not of a UE, those of one UE, those owned, the
# orphans, those clear of a session, the victims of one, all but a key, those
# of a UE being repointed. A session being deleted is of no UE and owned
# (Session.tag, Session.owned).
type SSieve is Data:
  SOthers{ue: U32}
  SOf{ue: U32}
  SOwned{ues: Tb.Table(Ue)}
  SOrphan{ues: Tb.Table(Ue)}
  SClear{key: U32, s: Session}
  SVictims{key: U32, s: Session}
  SExcept{key: U32}
  SRepointing{ue: U32}

def SSieve.keeps(s: SSieve, k: U32, +t: Session) -> Bool:
  match s:
    case SOthers{ue}:
      Bool.not(Maybe.same_u32(Session.tag(t), Some{ue}))
    case SOf{ue}:
      Maybe.same_u32(Session.tag(t), Some{ue})
    case SOwned{ues}:
      Session.owned(t, ues)
    case SOrphan{ues}:
      Bool.not(Session.owned(t, ues))
    case SClear{key, u}:
      Bool.not(SRow.conflicts(key, u, k, t))
    case SVictims{key, u}:
      Bool.and(Bool.not(U32.is_eq(k, key)), Session.conflicts(u, t))
    case SExcept{key}:
      Bool.not(U32.is_eq(k, key))
    case SRepointing{ue}:
      Bool.and(Maybe.same_u32(Session.tag(t), Some{ue}), SPhase.repointing(Session.phase(t)))

def Sessions.sift(+s: SSieve, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  match sessions:
    case Nil{}:
      []
    case (+k, +t) <> more:
      Tb.Table.keep(Session, k, t, Sessions.sift(s, more), SSieve.keeps(s, k, t))

def Sessions.drop_ue(ue: U32, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  Sessions.sift(SOthers{ue}, sessions)

def Sessions.of_ue(ue: U32, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  Sessions.sift(SOf{ue}, sessions)

def Sessions.put(+key: U32, +s: Session, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  (key, s) <> Sessions.sift(SClear{key, s}, sessions)

def Sessions.evicted(key: U32, s: Session, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  Sessions.sift(SVictims{key, s}, sessions)

def Sessions.del(key: U32, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  Sessions.sift(SExcept{key}, sessions)

def Session.revar_if(s: Session, v: SVar, hit: Bool) -> Session:
  match hit:
    case True{}:
      Session.with_var(s, v)
    case False{}:
      s

# A session being deleted changes only to go on being deleted.
def SVar.follows(v: SVar, s: Session) -> Bool:
  Bool.or(Bool.not(SPhase.live(SVar.phase(v))), SPhase.live(Session.phase(s)))

def Sessions.revar(+key: U32, +v: SVar, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  match sessions:
    case Nil{}:
      []
    case (+k, +s) <> more:
      (k, Session.revar_if(s, v, Bool.and(U32.is_eq(k, key), SVar.follows(v, s)))) <> Sessions.revar(key, v, more)

# A session's UE IPv4 address or uplink TEID.
type Field is Data:
  Ip{}
  Teid{}

def Field.of(f: Field, s: Session) -> U32:
  match f:
    case Ip{}:
      Session.ip(s)
    case Teid{}:
      Session.teid(s)

# Some session holds v in the field; the session a PFCP sequence number
# answers, or with a UE and PDU session identity.
def Sessions.holds(+f: Field, +v: U32, sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      False{}
    case (k, s) <> more:
      Bool.or(U32.is_eq(Field.of(f, s), v), Sessions.holds(f, v, more))

def Sessions.pick(key: U32, s: Session, later: Maybe<&2, Sigma<&2, &2, U32, _ => Session>>, hit: Bool) -> Maybe<&2, Sigma<&2, &2, U32, _ => Session>>:
  match hit:
    case True{}:
      Some{(key, s)}
    case False{}:
      later

def Sessions.by_seq(+seq: U32, sessions: Tb.Table(Session)) -> Maybe<&2, Sigma<&2, &2, U32, _ => Session>>:
  match sessions:
    case Nil{}:
      None{}
    case (key, +s) <> more:
      Sessions.pick(key, s, Sessions.by_seq(seq, more), Session.answered_by(s, seq))

# The first session that belongs to a UE.
def Sessions.living(sessions: Tb.Table(Session)) -> Maybe<&2, Sigma<&2, &2, U32, _ => Session>>:
  match sessions:
    case Nil{}:
      None{}
    case (key, +s) <> more:
      Sessions.pick(key, s, Sessions.living(more), SPhase.live(Session.phase(s)))

def Sessions.by_psi(+ue: U32, +psi: U32, sessions: Tb.Table(Session)) -> Maybe<&2, Sigma<&2, &2, U32, _ => Session>>:
  match sessions:
    case Nil{}:
      None{}
    case (key, +s) <> more:
      Sessions.pick(key, s, Sessions.by_psi(ue, psi, more), Bool.and(Maybe.same_u32(Session.tag(s), Some{ue}), U32.is_eq(Session.psi(s), psi)))

# Keys
# ----
# A context's guard timer is its key, its AMF-UE-NGAP-ID, and a session's is
# its key, its local SEID; timer 0 is the N4 association's. AMF-UE-NGAP-IDs
# are odd and local SEIDs even and not zero, so no two rows share a guard
# timer (state.ids.free).

def Ids.odd(+k: U32) -> Bool:
  Bool.not(U32.is_eq(U32.and(1, k), 0))

def Ids.seid(+k: U32) -> Bool:
  Bool.and(Bool.not(Ids.odd(k)), Bool.not(U32.is_eq(k, 0)))

def Ues.keyed(ues: Tb.Table(Ue)) -> Bool:
  match ues:
    case Nil{}:
      True{}
    case (+k, u) <> more:
      Bool.and(Ids.odd(k), Ues.keyed(more))

def Sessions.keyed(sessions: Tb.Table(Session)) -> Bool:
  match sessions:
    case Nil{}:
      True{}
    case (+k, s) <> more:
      Bool.and(Ids.seid(k), Sessions.keyed(more))

def Ids.free(ues: Tb.Table(Ue), sessions: Tb.Table(Session)) -> Bool:
  Bool.and(Ues.keyed(ues), Sessions.keyed(sessions))

def Ids.next(id: U32, later: Unit -> Maybe<&2, U32>, taken: Bool) -> Maybe<&2, U32>:
  match taken:
    case True{}:
      later(Unit{})
    case False{}:
      Some{id}

# The first odd id from the counter that no context holds, among one more
# than there are contexts: none only when every odd id is held.
def Ues.free_key(fuel: Nat, +id: U32, +ues: Tb.Table(Ue)) -> Maybe<&2, U32>:
  match fuel:
    case 0n:
      None{}
    case 1n+n:
      +c = U32.or(1, id)
      Ids.next(c, u => Ues.free_key(n, U32.add(c, 2), ues), Tb.Table.has(Ue, c, ues))

# The AMF-UE-NGAP-ID the next InitialUEMessage gives its context.
def State.fresh(+st: State) -> Maybe<&2, U32>:
  +ues = State.ues(st)
  Ues.free_key(1n+List.length(&2, Sigma<&2, &2, U32, _ => Ue>, ues), State.next_ue(st), ues)

# Transactions
# ------------
# A procedure answers with what to change, applied by one interpreter: a
# context put (evicting the contexts it conflicts with, and their sessions) or
# rephased in place, with what a renewal sent it, a release owed to it,
# or a context and its sessions forgotten.
# Beside the contexts, a session put (evicting likewise), changed in place or
# forgotten, the subscribers replaced, the N4 link moved, an AMF-UE-NGAP-ID
# given and PFCP sequence numbers consumed.

type Beside is Data:
  PutSession{key: U32, s: Session}
  Revar{key: U32, v: SVar}
  DelSession{key: U32}
  Subs{subs: List<&2, Au.Subscriber>}
  SetLink{link: Link}
  BumpUe{key: U32}
  BumpSeq{n: U32}

type Tx is Data:
  Keep{}
  Put{key: U32, ue: Ue}
  Rephase{key: U32, phase: Phase, sent: Maybe<&2, Sent>}
  Owe{key: U32, psi: U32}
  Del{key: U32}
  Aside{change: Beside}
  Both{first: Tx, second: Tx}

def Beside.sessions(change: Beside, sessions: Tb.Table(Session)) -> Tb.Table(Session):
  match change:
    case PutSession{key, s}:
      Sessions.put(key, s, sessions)
    case Revar{key, v}:
      Sessions.revar(key, v, sessions)
    case DelSession{key}:
      Sessions.del(key, sessions)
    case _:
      sessions

def Beside.subs(change: Beside, subs: List<&2, Au.Subscriber>) -> List<&2, Au.Subscriber>:
  match change:
    case Subs{new}:
      new
    case _:
      subs

def Beside.n4(change: Beside, n4: N4) -> N4:
  match change:
    case SetLink{link}:
      N4.with_link(n4, link)
    case _:
      n4

def Beside.next_ue(change: Beside, next_ue: U32) -> U32:
  match change:
    case BumpUe{key}:
      U32.add(key, 2)
    case _:
      next_ue

def Beside.pfcp_seq(change: Beside, pfcp_seq: U32) -> U32:
  match change:
    case BumpSeq{n}:
      U32.add(pfcp_seq, n)
    case _:
      pfcp_seq

def Tx.apply(tx: Tx, st: State) -> State:
  match tx:
    case Keep{}:
      st
    case Put{+key, +ue}:
      match st:
        case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          +left = Ues.put(key, ue, ues)
          State{config, subs, assocs, left, Sessions.sift(SOwned{left}, sessions), pfcp_seq, next_ue, n4}
    case Rephase{key, phase, sent}:
      match st:
        case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          State{config, subs, assocs, Ues.rephase(key, phase, sent, ues), sessions, pfcp_seq, next_ue, n4}
    case Owe{key, psi}:
      match st:
        case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          State{config, subs, assocs, Ues.owe(key, psi, ues), sessions, pfcp_seq, next_ue, n4}
    case Del{+key}:
      match st:
        case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          State{config, subs, assocs, Ues.del(key, ues), Sessions.drop_ue(key, sessions), pfcp_seq, next_ue, n4}
    case Aside{+change}:
      match st:
        case State{config, subs, assocs, ues, sessions, pfcp_seq, next_ue, n4}:
          State{config, Beside.subs(change, subs), assocs, ues, Beside.sessions(change, sessions), Beside.pfcp_seq(change, pfcp_seq), Beside.next_ue(change, next_ue), Beside.n4(change, n4)}
    case Both{first, second}:
      Tx.apply(second, Tx.apply(first, st))

# The transactions that leave every session row in place.
def Tx.keeps_sessions(tx: Tx) -> Bool:
  match tx:
    case Put{key, ue}:
      False{}
    case Del{key}:
      False{}
    case Aside{PutSession{key, s}}:
      False{}
    case Aside{DelSession{key}}:
      False{}
    case Both{first, second}:
      Bool.and(Tx.keeps_sessions(first), Tx.keeps_sessions(second))
    case _:
      True{}
