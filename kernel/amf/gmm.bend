import Base
import ../bytes.bend as B
import ../ngap/gen/types.bend as G
import ../ngap/gen/views.bend as V
import ../nas/ie.bend as I
import ../nas/mm.bend as Mm
import ../nas/mobile_id.bend as Mi
import ../nas/security.bend as Sec
import ../crypto/kdf.bend as Kd
import ../suci.bend as Su
import ../plmn.bend as P
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../ausf.bend as Au
import ../smf/n4.bend as Up
import ../smf/gsm.bend as Gsm
import ./ngap.bend as N
import ./handover.bend as Ho

# Registration (TS 24.501 §5.5.1, §5.4.1 to §5.4.3, §5.5.2) and UE context
# release (TS 38.413 §8.3.2, §8.3.3): the UE is identified by its SUCI,
# authenticated with 5G-AKA, given a NAS security context, set up at the gNB,
# accepted, and later released. Every outcome is a transaction on the state and
# a list of semantic actions (`N.Act`), applied and rendered at the boundary.

def Gmm.max_retries() -> U32:
  4

# 5GMM messages
# -------------

def Gmm.nas(mt: Mm.Mm.Type, fields: List<&2, I.Field>, opts: List<&2, I.Ie>) -> B.Bytes():
  Mm.Mm.write(Mm.Mm{mt, fields, opts})

def Gmm.auth_request(ngksi: U32, +av: Au.Av) -> B.Bytes():
  Gmm.nas(Mm.AuthenticationRequest{}, [I.FByte{ngksi}, I.FLv{I.LenBody{2, [0, 0]}}], [I.Ie{33, I.Tv{16n}, 0, Au.Av.rand(av)}, I.Ie{32, I.Tlv{}, 16, Au.Av.autn(av)}])

def Gmm.identity_request() -> B.Bytes():
  Gmm.nas(Mm.IdentityRequest{}, [I.FByte{1}], [])

def Gmm.registration_reject(cause: U32) -> B.Bytes():
  Gmm.nas(Mm.RegistrationReject{}, [I.FByte{cause}], [])

# #9, UE identity cannot be derived by the network: the UE registers again.
def Gmm.service_reject() -> B.Bytes():
  Gmm.nas(Mm.ServiceReject{}, [I.FByte{9}], [])

def Gmm.authentication_reject() -> B.Bytes():
  Gmm.nas(Mm.AuthenticationReject{}, [], [])

# Security Mode Command: the selected algorithms, ngKSI, the UE's capabilities
# replayed, and the optional IEs given.
def Gmm.security_mode_command(alg: U32, ngksi: U32, +caps: B.Bytes(), opts: List<&2, I.Ie>) -> B.Bytes():
  Gmm.nas(Mm.SecurityModeCommand{}, [I.FByte{alg}, I.FByte{ngksi}, I.FLv{I.LenBody{U32.from_nat(List.length(&2, U32, caps)), caps}}], opts)

# A registration's Security Mode Command asks for the IMEISV and for RINMR
# (the Registration Request again, whole); a renewal's, for a registered UE,
# asks for neither.
def Gmm.registration_asks() -> List<&2, I.Ie>:
  [I.Ie{225, I.T1{}, 0, []}, I.Ie{54, I.Tlv{}, 1, [2]}]

# 5G-GUTI (TS 24.501 §9.11.3.4): the AMF set identifier above the pointer.
def Gmm.guti(+cfg: S.Cfg, tmsi: U32) -> B.Bytes():
  Mi.MobileId.guti() <> List.append(&2, U32, S.Cfg.plmn(cfg), List.append(&2, U32, S.Cfg.region(cfg), B.write_u16(U32.or(U32.shln(N.Ngap.of_big(S.Cfg.set_id(cfg)), 6n), N.Ngap.of_big(S.Cfg.pointer(cfg))), B.write_u32(tmsi, []))))

# T3512 (TS 24.008 §10.5.7.4a): five units of ten minutes, the closest to the fifty-four minutes asked for.
def Gmm.t3512() -> U32:
  5

# Registration Accept: 3GPP access, the 5G-GUTI, the TAI, the slice, T3512.
def Gmm.registration_accept(+cfg: S.Cfg, tmsi: U32) -> B.Bytes():
  Gmm.nas(Mm.RegistrationAccept{}, [I.FLv{I.LenBody{1, [1]}}], [I.Ie{119, I.TlvE{}, 11, Gmm.guti(cfg, tmsi)}, I.Ie{84, I.Tlv{}, 7, 0 <> List.append(&2, U32, S.Cfg.plmn(cfg), S.Cfg.tac(cfg))}, I.Ie{21, I.Tlv{}, 2, 1 <> S.Cfg.sst(cfg)}, I.Ie{94, I.Tlv{}, 1, [Gmm.t3512()]}])

def Gmm.deregistration_accept() -> B.Bytes():
  Gmm.nas(Mm.DeregistrationAcceptUe{}, [], [])

# Outcomes
# --------

def Gmm.dl(key: U32, +ue: S.Ue, nas: B.Bytes()) -> N.Act:
  N.DlNas{S.Ue.assoc(ue), S.Ue.stream(ue), key, S.Ue.ran_id(ue), nas}

# Forgetting contexts
# -------------------

# A context forgotten, its sessions deleted at the UPF first.
def Gmm.forget(+st: S.State, +key: U32) -> N.GOut():
  N.Out.join(Up.N4.deletions(S.Sessions.of_ue(key, S.State.sessions(st)), S.State.pfcp_seq(st)), (S.Del{key}, []))

def Gmm.evict(victims: Tb.Table(S.Ue)) -> List<&2, N.Act>:
  match victims:
    case Nil{}:
      []
    case (+key, +v) <> more:
      +cause = N.Ngap.nas_cause(G.CauseNas.deregister())
      N.Release{S.Ue.assoc(v), S.Ue.stream(v), key, S.Ue.ran_id(v), cause} <> List.append(&2, N.Act, Ho.Ho.leg_drop(key, S.Ue.phase(v), cause), Gmm.evict(more))

# The sessions of the contexts given.
def Gmm.sessions(ues: Tb.Table(S.Ue), +sessions: Tb.Table(S.Session)) -> Tb.Table(S.Session):
  match ues:
    case Nil{}:
      []
    case (key, u) <> more:
      List.append(&2, Sigma<&2, &2, U32, _ => S.Session>, S.Sessions.of_ue(key, sessions), Gmm.sessions(more, sessions))

# The one write of a context's identity: it takes its place, and every live
# context it conflicts with (the same SUPI, 5G-TMSI or RAN id on the
# association) goes with its sessions, deleted at the UPF first, and with the
# target of its pending handover, released. A SUPI enters a context
# only once 5G-AKA has verified it (Gmm.secure) and a 5G-TMSI is drawn free
# (Gmm.tmsi), so another gNB's UE is taken over only after authentication.
def Gmm.place(+st: S.State, +key: U32, +ue: S.Ue) -> N.GOut():
  +victims = S.Ues.evicted(key, ue, S.State.ues(st))
  N.Out.join(Up.N4.deletions(Gmm.sessions(victims, S.State.sessions(st)), S.State.pfcp_seq(st)), (S.Put{key, ue}, Gmm.evict(victims)))

# UE Context Release Command; the context waits, releasing, for the gNB, and
# its guard, started again, bounds the wait; the target of its pending
# handover is released.
def Gmm.release(+st: S.State, +key: U32, +ue: S.Ue, +cause: G.Cause) -> N.GOut():
  N.Out.prepend(N.Release{S.Ue.assoc(ue), S.Ue.stream(ue), key, S.Ue.ran_id(ue), cause}, N.Out.also(Gmm.place(st, key, S.Ue.with_phase(ue, S.Releasing{S.Guard{0}})), N.TimerStart{Some{key}, key, N.Ue.guard_ms()} <> Ho.Ho.leg_drop(key, S.Ue.phase(ue), cause)))

# A 5GMM reject, then release.
def Gmm.refuse(st: S.State, +key: U32, +ue: S.Ue, nas: B.Bytes()) -> N.GOut():
  N.Out.prepend(Gmm.dl(key, ue, nas), Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified())))

def Gmm.reject(st: S.State, +key: U32, +ue: S.Ue, cause: U32) -> N.GOut():
  Gmm.refuse(st, key, ue, Gmm.registration_reject(cause))

def Gmm.auth_reject(st: S.State, +key: U32, +ue: S.Ue) -> N.GOut():
  N.Out.prepend(Gmm.dl(key, ue, Gmm.authentication_reject()), Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.authentication_failure())))

# The context ue2 put, holding the context a message was just sealed under,
# with what it was told and its guard started again; or, if that context has
# no room left (N.Out.spent), ue released after what it was told.
def Gmm.placed(+st: S.State, +key: U32, +ue: S.Ue, ue2: S.Ue, +acts: List<&2, N.Act>, room: Bool) -> N.GOut():
  match room:
    case True{}:
      N.Out.also(Gmm.place(st, key, ue2), List.append(&2, N.Act, acts, [N.TimerStart{Some{key}, key, N.Ue.guard_ms()}]))
    case False{}:
      N.Out.prepend_all(acts, Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified())))

# Identification
# --------------

# A Registration Request carrying a SUCI, a 5G-GUTI we do not know, or no usable identity.
type Start is Data:
  Identified{suci: Su.Suci}
  Ask{}
  Unknown{}

def Gmm.start_of(id: Mi.MobileId) -> Start:
  match id:
    case Mi.Suci{suci}:
      Identified{suci}
    case Mi.Guti{plmn, region, amf, tmsi}:
      Ask{}
    case Mi.STmsi{amf, tmsi}:
      Ask{}
    case _:
      Unknown{}

def Gmm.identity_ask(+st: S.State, +key: U32, ue: S.Ue) -> N.GOut():
  +nas = Gmm.identity_request()
  +ue2 = S.Ue.with_dl(ue, S.Identifying{S.Guard{0}}, nas)
  N.Out.also(Gmm.place(st, key, ue2), [Gmm.dl(key, ue2, nas), N.TimerStart{Some{key}, key, N.Ue.guard_ms()}])

# Authentication Request from a fresh vector, its guard started again.
def Gmm.challenge(+st: S.State, +key: U32, +ue: S.Ue, +sub: Au.Subscriber, snn: B.Bytes(), entropy: B.Bytes(), resynced: Bool) -> N.GOut():
  +sub2 = Au.Subscriber.with_sqn(sub, Au.Sqn.next(Au.Subscriber.sqn(sub)))
  +av = Au.Av.make(sub2, snn, List.take(&2, U32, entropy, 16n))
  +nas = Gmm.auth_request(0, av)
  +ue2 = S.Ue.with_dl(ue, S.Authenticating{S.Guard{0}, av, resynced, Au.Subscriber.supi(sub2)}, nas)
  N.Out.join(Gmm.place(st, key, ue2), (S.Aside{S.Subs{Au.Subscribers.update(sub2, S.State.subs(st))}}, [Gmm.dl(key, ue2, nas), N.TimerStart{Some{key}, key, N.Ue.guard_ms()}]))

def Gmm.by_sub(+st: S.State, key: U32, +ue: S.Ue, cfg: S.Cfg, m: Maybe<&2, Au.Subscriber>, entropy: B.Bytes()) -> N.GOut():
  match m:
    case None{}:
      Gmm.reject(st, key, ue, 7)
    case Some{sub}:
      Gmm.challenge(st, key, ue, sub, Au.Ausf.snn(S.Cfg.plmn(cfg)), entropy, False{})

def Gmm.by_supi(+st: S.State, key: U32, +ue: S.Ue, cfg: S.Cfg, r: Result<&2, &2, B.Err, Su.Supi>, entropy: B.Bytes()) -> N.GOut():
  match r:
    case Fail{e}:
      Gmm.reject(st, key, ue, 7)
    case Done{Su.Imsi{+plmn, msin}}:
      Gmm.by_sub(st, key, ue, cfg, Au.Subscribers.find(List.append(&2, U32, P.Plmn.mcc(plmn), List.append(&2, U32, P.Plmn.mnc(plmn), msin)), S.State.subs(st)), entropy)

def Gmm.with_cfg(+st: S.State, key: U32, +ue: S.Ue, suci: Su.Suci, entropy: B.Bytes(), cfg: Maybe<&2, S.Cfg>) -> N.GOut():
  match cfg:
    case None{}:
      Gmm.reject(st, key, ue, 7)
    case Some{+c}:
      Gmm.by_supi(st, key, ue, c, Su.Suci.deconceal(S.Cfg.suci_key(c), suci), entropy)

def Gmm.identified(+st: S.State, key: U32, ue: S.Ue, suci: Su.Suci, entropy: B.Bytes()) -> N.GOut():
  Gmm.with_cfg(st, key, ue, suci, entropy, S.State.config(st))

def Gmm.proceed(st: S.State, key: U32, ue: S.Ue, how: Start, entropy: B.Bytes()) -> N.GOut():
  match how:
    case Identified{suci}:
      Gmm.identified(st, key, ue, suci, entropy)
    case Ask{}:
      Gmm.identity_ask(st, key, ue)
    case Unknown{}:
      Gmm.reject(st, key, ue, 7)

# A new context, owned by the association, keyed by the AMF-UE-NGAP-ID the step gives.
def Gmm.fresh(assoc: U32, ran: B.Bytes(), stream: U32, nas: B.Bytes()) -> S.Ue:
  S.Ue{assoc, ran, stream, None{}, None{}, nas, 0, S.Created{}, []}

def Gmm.register(+st: S.State, +key: U32, assoc: U32, stream: U32, entropy: B.Bytes(), ran: B.Bytes(), nas: B.Bytes(), r: Mi.MobileId.Res()) -> N.GOut():
  match r:
    case Fail{e}:
      (S.Keep{}, N.Ngap.bad_nas(assoc))
    case Done{id}:
      N.Out.join((S.Aside{S.BumpUe{key}}, []), Gmm.proceed(st, key, Gmm.fresh(assoc, ran, stream, nas), Gmm.start_of(id), entropy))

# A Service Request finds no context, as there is no CM-IDLE: the UE is told
# to register again.
def Gmm.serve(+st: S.State, +key: U32, assoc: U32, stream: U32, ran: B.Bytes(), nas: B.Bytes()) -> N.GOut():
  N.Out.join((S.Aside{S.BumpUe{key}}, []), Gmm.refuse(st, key, Gmm.fresh(assoc, ran, stream, nas), Gmm.service_reject()))

def Gmm.initial_mm(+st: S.State, +key: U32, assoc: U32, stream: U32, entropy: B.Bytes(), ran: B.Bytes(), nas: B.Bytes(), m: Mm.Mm) -> N.GOut():
  match m:
    case Mm.Mm{mt, fields, opts}:
      match mt:
        case Mm.RegistrationRequest{}:
          Gmm.register(st, key, assoc, stream, entropy, ran, nas, Mi.MobileId.read(I.Fields.lve2(fields)))
        case Mm.ServiceRequest{}:
          Gmm.serve(st, key, assoc, stream, ran, nas)
        case _:
          (S.Keep{}, N.Ngap.bad_nas(assoc))

def Gmm.initial_nas(st: S.State, key: U32, assoc: U32, stream: U32, entropy: B.Bytes(), ran: B.Bytes(), nas: B.Bytes(), r: Result<&2, &2, B.Err, Mm.Mm>) -> N.GOut():
  match r:
    case Fail{e}:
      (S.Keep{}, N.Ngap.bad_nas(assoc))
    case Done{m}:
      Gmm.initial_mm(st, key, assoc, stream, entropy, ran, nas, m)

# A returning UE protects its initial message with a security context the AMF
# no longer holds (security header type 1): it is read without verification
# (TS 24.501 §4.4.6) and leads to identification and authentication anew.
def Gmm.unprotected(nas: B.Bytes()) -> B.Bytes():
  match nas:
    case 126 <> 1 <> m0 <> m1 <> m2 <> m3 <> sqn <> plain:
      plain
    case _:
      nas

# No AMF-UE-NGAP-ID is free: the InitialUEMessage is refused.
def Gmm.initial_key(st: S.State, assoc: U32, stream: U32, entropy: B.Bytes(), ran: B.Bytes(), +nas: B.Bytes(), m: Maybe<&2, U32>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.no_key(assoc))
    case Some{key}:
      Gmm.initial_nas(st, key, assoc, stream, entropy, ran, nas, Mm.Mm.read(nas))

# InitialUEMessage: a context is created only once its Registration Request or
# Service Request parses.
def Gmm.initial(+st: S.State, assoc: U32, stream: U32, entropy: B.Bytes(), v: V.InitialUEMessage.View) -> N.GOut():
  match v:
    case V.InitialUEMessage.View{ran_ue_ngap_id, nas_pdu, userlocationinformation, rrcestablishmentcause, fiveg_s_tmsi, amfsetid, allowednssai, selectedplmnidentity, iabnodeindication, cemodebsupport_indicator, npn_accessinformation}:
      Gmm.initial_key(st, assoc, stream, entropy, ran_ue_ngap_id, Gmm.unprotected(nas_pdu), S.State.fresh(st))

def Gmm.initial_of_view(st: S.State, assoc: U32, stream: U32, entropy: B.Bytes(), r: Result<&2, &2, B.Err, V.InitialUEMessage.View>) -> N.GOut():
  match r:
    case Fail{e}:
      (S.Keep{}, N.Ngap.bad_view(assoc))
    case Done{v}:
      Gmm.initial(st, assoc, stream, entropy, v)

# Security mode
# -------------

# The UE supports algorithm id (0 to 7) when its bit is set in the capability
# octet, bit 8 being algorithm 0 (TS 24.501 §9.11.3.54).
def Alg.supported(+byte: U32, +id: U32) -> Bool:
  Bool.not(U32.is_eq(U32.and(byte, U32.shrn(128, U32.to_nat(id))), 0))

def Alg.ea_or(m: Maybe<&2, Sec.Nas.Ea>, ok: Bool, later: Maybe<&2, Sec.Nas.Ea>) -> Maybe<&2, Sec.Nas.Ea>:
  match m ok:
    case Some{ea} True{}:
      Some{ea}
    case _ _:
      later

def Alg.ia_or(m: Maybe<&2, Sec.Nas.Ia>, ok: Bool, later: Maybe<&2, Sec.Nas.Ia>) -> Maybe<&2, Sec.Nas.Ia>:
  match m ok:
    case Some{ia} True{}:
      Some{ia}
    case _ _:
      later

# The first preferred algorithm the UE supports among those the kernel
# implements; NIA0 is not one of them.
def Alg.pick_ea(prefs: B.Bytes(), +byte: U32) -> Maybe<&2, Sec.Nas.Ea>:
  match prefs:
    case Nil{}:
      None{}
    case +id <> more:
      Alg.ea_or(Sec.Nas.Ea.of(id), Alg.supported(byte, id), Alg.pick_ea(more, byte))

def Alg.pick_ia(prefs: B.Bytes(), +byte: U32) -> Maybe<&2, Sec.Nas.Ia>:
  match prefs:
    case Nil{}:
      None{}
    case +id <> more:
      Alg.ia_or(Sec.Nas.Ia.of(id), Alg.supported(byte, id), Alg.pick_ia(more, byte))

# The NAS security context K_AMF gives under the algorithms chosen, at
# downlink COUNT 0 and no uplink COUNT yet.
def Gmm.nas_ctx(+k_amf: B.Bytes(), +ea: Sec.Nas.Ea, +ia: Sec.Nas.Ia) -> Sec.Nas.Ctx:
  Sec.Ctx{Sec.Keys{Kd.kdf.k_nas_int(k_amf, Sec.Nas.Ia.id(ia)), Kd.kdf.k_nas_enc(k_amf, Sec.Nas.Ea.id(ea)), ea, ia, 1}, Sec.Nas.Count.zero(), None{}}

def Gmm.alg(+ea: Sec.Nas.Ea, +ia: Sec.Nas.Ia) -> U32:
  U32.or(U32.shln(Sec.Nas.Ea.id(ea), 4n), Sec.Nas.Ia.id(ia))

def Gmm.secure_told(+st: S.State, +key: U32, +ue1: S.Ue, k_amf: B.Bytes(), smc: B.Bytes(), r: N.Told()) -> N.GOut():
  match r:
    case (+c, acts):
      Gmm.placed(st, key, ue1, S.Ue.with_dl(ue1, S.SecurityMode{S.Guard{0}, c, k_amf}, smc), acts, N.Out.room(c))

# Security Mode Command, integrity protected with the new context, which
# starts at downlink COUNT 0, its guard started again; the verified SUPI
# takes its place in the index.
def Gmm.secure(+st: S.State, +key: U32, +ue: S.Ue, supi: B.Digits(), +k_amf: B.Bytes(), +ea: Sec.Nas.Ea, +ia: Sec.Nas.Ia, caps: B.Bytes()) -> N.GOut():
  +ctx = Gmm.nas_ctx(k_amf, ea, ia)
  +smc = Gmm.security_mode_command(Gmm.alg(ea, ia), S.Ue.ngksi(ue), caps, Gmm.registration_asks())
  +ue1 = S.Ue.with_supi(ue, supi)
  Gmm.secure_told(st, key, ue1, k_amf, smc, N.Out.seal(ctx, Sec.IntegrityNew{}, smc, m => Gmm.dl(key, ue1, m)))

# No algorithm in common is a UE security capabilities mismatch (cause #23).
def Gmm.algorithms(st: S.State, key: U32, ue: S.Ue, supi: B.Digits(), k_amf: B.Bytes(), caps: B.Bytes(), mea: Maybe<&2, Sec.Nas.Ea>, mia: Maybe<&2, Sec.Nas.Ia>) -> N.GOut():
  match mea mia:
    case Some{ea} Some{ia}:
      Gmm.secure(st, key, ue, supi, k_amf, ea, ia, caps)
    case _ _:
      Gmm.reject(st, key, ue, 23)

# Authentication
# --------------

def Gmm.keys(st: S.State, key: U32, +ue: S.Ue, av: Au.Av, +supi: B.Digits(), cfg: Maybe<&2, S.Cfg>) -> N.GOut():
  match cfg:
    case Some{+c}:
      +caps = N.Ue.caps(ue)
      Gmm.algorithms(st, key, ue, supi, Au.Ausf.k_amf(av, Au.Ausf.snn(S.Cfg.plmn(c)), supi), caps, Alg.pick_ea(S.Cfg.nea(c), N.Ngap.cap_byte(caps, 0n)), Alg.pick_ia(S.Cfg.nia(c), N.Ngap.cap_byte(caps, 1n)))
    case None{}:
      Gmm.auth_reject(st, key, ue)

def Gmm.verified(+st: S.State, key: U32, +ue: S.Ue, av: Au.Av, supi: B.Digits(), ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      Gmm.keys(st, key, ue, av, supi, S.State.config(st))
    case False{}:
      Gmm.auth_reject(st, key, ue)

def Gmm.response(st: S.State, key: U32, ue: S.Ue, +av: Au.Av, supi: B.Digits(), res: Maybe<&2, B.Bytes()>) -> N.GOut():
  match res:
    case None{}:
      Gmm.auth_reject(st, key, ue)
    case Some{r}:
      Gmm.verified(st, key, ue, av, supi, Au.Ausf.verify(av, r))

# A renewal changes its UE's row in place, so no other row, session or PFCP
# sequence number changes with it. One that fails releases the UE.
def Gmm.abandon(+key: U32, +ue: S.Ue, cause: G.Cause) -> N.GOut():
  (S.Rephase{key, S.Releasing{S.Guard{0}}, None{}}, N.Out.release(key, ue, cause))

# The renewal's step q, with what it was told and T3560 started again; or, if
# the context that message was sealed under has no room left (N.Out.spent),
# the UE released after it.
def Gmm.told(+key: U32, +ue: S.Ue, q: S.Phase, +sent: S.Sent, +acts: List<&2, N.Act>, room: Bool) -> N.GOut():
  match room:
    case True{}:
      (S.Rephase{key, q, Some{sent}}, List.append(&2, N.Act, acts, [N.TimerStart{Some{key}, key, N.Ue.guard_ms()}]))
    case False{}:
      (S.Rephase{key, S.Releasing{S.Guard{0}}, None{}}, List.append(&2, N.Act, acts, N.Out.spent(key, ue)))

# A renewal's challenge, sealed under c's keys.
def Gmm.renewed(+key: U32, +ue: S.Ue, ngksi: U32, nas: B.Bytes(), av: Au.Av, resynced: Bool, nh: S.Nh, r: N.Told()) -> N.GOut():
  match r:
    case (+c, acts):
      Gmm.told(key, ue, S.Renewing{S.Guard{0}, c, nh, S.Challenge{av, resynced}}, S.Sent{ngksi, nas}, acts, N.Out.room(c))

# A renewal's Authentication Request from a fresh vector, for the new
# context's ngKSI, ciphered under the context in force.
def Gmm.rechallenge(+st: S.State, +key: U32, +ue: S.Ue, +ngksi: U32, +sub: Au.Subscriber, snn: B.Bytes(), entropy: B.Bytes(), ctx: Sec.Nas.Ctx, nh: S.Nh, resynced: Bool) -> N.GOut():
  +sub2 = Au.Subscriber.with_sqn(sub, Au.Sqn.next(Au.Subscriber.sqn(sub)))
  +av = Au.Av.make(sub2, snn, List.take(&2, U32, entropy, 16n))
  +nas = Gmm.auth_request(ngksi, av)
  N.Out.join(Gmm.renewed(key, ue, ngksi, nas, av, resynced, nh, N.Out.seal(ctx, Sec.Ciphered{}, nas, m => Gmm.dl(key, ue, m))), (S.Aside{S.Subs{Au.Subscribers.update(sub2, S.State.subs(st))}}, []))

# How an authentication goes on: a registration's, or a renewal's under the
# context in force with its {NH, NCC}.
type Auth is Data:
  Registering{}
  Renewal{ctx: Sec.Nas.Ctx, nh: S.Nh}

# A new challenge after a Synch failure.
def Gmm.auth_again(+st: S.State, +key: U32, +ue: S.Ue, +sub: Au.Subscriber, snn: B.Bytes(), entropy: B.Bytes(), how: Auth) -> N.GOut():
  match how:
    case Registering{}:
      Gmm.challenge(st, key, ue, sub, snn, entropy, True{})
    case Renewal{ctx, nh}:
      Gmm.rechallenge(st, key, ue, S.Ue.ngksi(ue), sub, snn, entropy, ctx, nh, True{})

# An authentication given up: a registration's with Authentication Reject; a
# renewal's by releasing the UE, as Authentication Reject would make it count
# its USIM invalid for 5GS (TS 24.501 §5.4.1.3.5) though it answered under
# the keys in force.
def Gmm.auth_fail(st: S.State, +key: U32, +ue: S.Ue, how: Auth) -> N.GOut():
  match how:
    case Registering{}:
      Gmm.auth_reject(st, key, ue)
    case Renewal{ctx, nh}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))

def Gmm.resynced(st: S.State, key: U32, ue: S.Ue, sub: Au.Subscriber, cfg: S.Cfg, entropy: B.Bytes(), how: Auth, m: Maybe<&2, B.Bytes()>) -> N.GOut():
  match m:
    case None{}:
      Gmm.auth_fail(st, key, ue, how)
    case Some{sqn_ms}:
      Gmm.auth_again(st, key, ue, Au.Subscriber.with_sqn(sub, sqn_ms), Au.Ausf.snn(S.Cfg.plmn(cfg)), entropy, how)

def Gmm.resync_sub(st: S.State, key: U32, ue: S.Ue, av: Au.Av, auts: B.Bytes(), entropy: B.Bytes(), cfg: S.Cfg, how: Auth, m: Maybe<&2, Au.Subscriber>) -> N.GOut():
  match m:
    case None{}:
      Gmm.auth_fail(st, key, ue, how)
    case Some{+sub}:
      Gmm.resynced(st, key, ue, sub, cfg, entropy, how, Au.Ausf.resync(sub, Au.Av.rand(av), auts))

def Gmm.resync(+st: S.State, key: U32, ue: S.Ue, av: Au.Av, auts: B.Bytes(), entropy: B.Bytes(), supi: B.Digits(), how: Auth, cfg: Maybe<&2, S.Cfg>) -> N.GOut():
  match cfg:
    case Some{+c}:
      Gmm.resync_sub(st, key, ue, av, auts, entropy, c, how, Au.Subscribers.find(supi, S.State.subs(st)))
    case None{}:
      Gmm.auth_fail(st, key, ue, how)

# Synch failure with an AUTS re-synchronises once (TS 24.501 §5.4.1.3.7 f,
# TS 33.501 §6.1.3.3); anything else gives the authentication up.
def Gmm.failure_kind(+st: S.State, key: U32, +ue: S.Ue, av: Au.Av, supi: B.Digits(), auts: Maybe<&2, B.Bytes()>, entropy: B.Bytes(), how: Auth, retry: Bool) -> N.GOut():
  match auts retry:
    case Some{a} True{}:
      Gmm.resync(st, key, ue, av, a, entropy, supi, how, S.State.config(st))
    case _ _:
      Gmm.auth_fail(st, key, ue, how)

def Gmm.failure(st: S.State, key: U32, ue: S.Ue, av: Au.Av, resynced: Bool, supi: B.Digits(), cause: U32, auts: Maybe<&2, B.Bytes()>, entropy: B.Bytes(), how: Auth) -> N.GOut():
  Gmm.failure_kind(st, key, ue, av, supi, auts, entropy, how, Bool.and(U32.is_eq(cause, 21), Bool.not(resynced)))

def Gmm.identity_answer(st: S.State, key: U32, ue: S.Ue, entropy: B.Bytes(), r: Mi.MobileId.Res()) -> N.GOut():
  match r:
    case Fail{e}:
      Gmm.reject(st, key, ue, 7)
    case Done{Mi.Suci{suci}}:
      Gmm.identified(st, key, ue, suci, entropy)
    case Done{other}:
      Gmm.reject(st, key, ue, 7)

# A plain 5GMM message from a UE without a security context, read against its phase.
def Gmm.phase(st: S.State, key: U32, ue: S.Ue, entropy: B.Bytes(), mt: Mm.Mm.Type, fields: List<&2, I.Field>, opts: List<&2, I.Ie>, p: S.Phase) -> N.GOut():
  match mt p:
    case Mm.AuthenticationResponse{} S.Authenticating{guard, av, resynced, supi}:
      Gmm.response(st, key, ue, av, supi, I.Opts.find(I.Iei.authentication_response_parameter(), opts))
    case Mm.AuthenticationFailure{} S.Authenticating{guard, av, resynced, supi}:
      Gmm.failure(st, key, ue, av, resynced, supi, I.Fields.byte1(fields), I.Opts.find(I.Iei.authentication_failure_parameter(), opts), entropy, Registering{})
    case Mm.IdentityResponse{} S.Identifying{guard}:
      Gmm.identity_answer(st, key, ue, entropy, Mi.MobileId.read(I.Fields.lve1(fields)))
    case _ _:
      N.Out.warn("5GMM: message not expected in this phase")

def Gmm.plain(st: S.State, key: U32, +ue: S.Ue, entropy: B.Bytes(), r: Result<&2, &2, B.Err, Mm.Mm>) -> N.GOut():
  match r:
    case Fail{e}:
      N.Out.warn("5GMM: message not understood")
    case Done{Mm.Mm{mt, fields, opts}}:
      Gmm.phase(st, key, ue, entropy, mt, fields, opts, S.Ue.phase(ue))

# Renewing the NAS keys
# ---------------------

# A registered UE's NAS COUNT nearing its end (Sec.Nas.Ctx.due) renews its
# keys before any COUNT runs out (TS 33.501 §6.4.3.1, §6.9.4): a primary
# authentication under the context in force, then Security Mode with the
# K_AMF it gives, under a new ngKSI. The UE keeps its sessions, its owner
# and its AMF-UE-NGAP-ID; it is released only if the renewal fails, as it
# is when a COUNT runs out first (N.Out.spent).

# The renewal's first challenge names the next ngKSI, its new context's.
def Gmm.renew_sub(+st: S.State, +key: U32, +ue: S.Ue, snn: B.Bytes(), entropy: B.Bytes(), ctx: Sec.Nas.Ctx, nh: S.Nh, m: Maybe<&2, Au.Subscriber>) -> N.GOut():
  match m:
    case None{}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))
    case Some{sub}:
      Gmm.rechallenge(st, key, ue, U32.xor(S.Ue.ngksi(ue), 1), sub, snn, entropy, ctx, nh, False{})

def Gmm.renew(+st: S.State, +key: U32, +ue: S.Ue, entropy: B.Bytes(), ctx: Sec.Nas.Ctx, nh: S.Nh, cfg: Maybe<&2, S.Cfg>, supi: Maybe<&2, B.Digits()>) -> N.GOut():
  match cfg supi:
    case Some{c} Some{s}:
      Gmm.renew_sub(st, key, ue, Au.Ausf.snn(S.Cfg.plmn(c)), entropy, ctx, nh, Au.Subscribers.find(s, S.State.subs(st)))
    case _ _:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))

# A registered UE's UL NAS Transport is read unless a COUNT is due: the
# renewal starts instead, and the 5GSM message it carried is left to the
# UE's own retransmission.
def Gmm.ul_if(+st: S.State, +key: U32, +ue: S.Ue, entropy: B.Bytes(), ctx: Sec.Nas.Ctx, nh: S.Nh, fields: List<&2, I.Field>, opts: List<&2, I.Ie>, due: Bool) -> N.GOut():
  match due:
    case False{}:
      Gsm.Gsm.ul_transport(st, key, ue, ctx, fields, opts, entropy)
    case True{}:
      Gmm.renew(st, key, ue, entropy, ctx, nh, S.State.config(st), S.Ue.supi(ue))

def Gmm.ul(+st: S.State, +key: U32, +ue: S.Ue, entropy: B.Bytes(), +ctx: Sec.Nas.Ctx, nh: S.Nh, fields: List<&2, I.Field>, opts: List<&2, I.Ie>) -> N.GOut():
  Gmm.ul_if(st, key, ue, entropy, ctx, nh, fields, opts, Sec.Nas.Ctx.due(ctx))

# Security Mode Command under the new context, integrity protected only, its
# guard started again; the context in force until now is kept, retired.
def Gmm.rekey_told(+key: U32, +ue: S.Ue, old: Sec.Nas.Ctx, nh: S.Nh, smc: B.Bytes(), r: N.Told()) -> N.GOut():
  match r:
    case (+c, acts):
      Gmm.told(key, ue, S.Renewing{S.Guard{0}, c, nh, S.Rekey{old, []}}, S.Sent{S.Ue.ngksi(ue), smc}, acts, N.Out.room(c))

# New keys one of which is in force already would seal again at a COUNT used
# under it: the UE is released instead.
def Gmm.rekey_if(+key: U32, +ue: S.Ue, old: Sec.Nas.Ctx, nh: S.Nh, +ea: Sec.Nas.Ea, +ia: Sec.Nas.Ia, new: Sec.Nas.Ctx, apart: Bool) -> N.GOut():
  match apart:
    case False{}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))
    case True{}:
      +smc = Gmm.security_mode_command(Gmm.alg(ea, ia), S.Ue.ngksi(ue), N.Ue.caps(ue), [])
      Gmm.rekey_told(key, ue, old, nh, smc, N.Out.seal(new, Sec.IntegrityNew{}, smc, m => Gmm.dl(key, ue, m)))

# The new context keeps the algorithms in force.
def Gmm.rekey(+key: U32, +ue: S.Ue, +old: Sec.Nas.Ctx, nh: S.Nh, +k_amf: B.Bytes()) -> N.GOut():
  +keys = Sec.Nas.Ctx.keys(old)
  +ea = Sec.Nas.Keys.ea(keys)
  +ia = Sec.Nas.Keys.ia(keys)
  +new = Gmm.nas_ctx(k_amf, ea, ia)
  Gmm.rekey_if(key, ue, old, nh, ea, ia, new, Sec.Nas.Keys.apart(keys, Sec.Nas.Ctx.keys(new)))

def Gmm.renew_keys(+key: U32, +ue: S.Ue, ctx: Sec.Nas.Ctx, nh: S.Nh, +av: Au.Av, cfg: Maybe<&2, S.Cfg>, supi: Maybe<&2, B.Digits()>) -> N.GOut():
  match cfg supi:
    case Some{c} Some{s}:
      Gmm.rekey(key, ue, ctx, nh, Au.Ausf.k_amf(av, Au.Ausf.snn(S.Cfg.plmn(c)), s))
    case _ _:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))

def Gmm.renew_verified(+st: S.State, key: U32, +ue: S.Ue, ctx: Sec.Nas.Ctx, nh: S.Nh, av: Au.Av, ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      Gmm.renew_keys(key, ue, ctx, nh, av, S.State.config(st), S.Ue.supi(ue))
    case False{}:
      Gmm.auth_fail(st, key, ue, Renewal{ctx, nh})

# A wrong or missing RES* gives the renewal up (Gmm.auth_fail).
def Gmm.renew_response(st: S.State, key: U32, ue: S.Ue, ctx: Sec.Nas.Ctx, nh: S.Nh, +av: Au.Av, res: Maybe<&2, B.Bytes()>) -> N.GOut():
  match res:
    case None{}:
      Gmm.auth_fail(st, key, ue, Renewal{ctx, nh})
    case Some{r}:
      Gmm.renew_verified(st, key, ue, ctx, nh, av, Au.Ausf.verify(av, r))

# Authentication Failure to the renewal's challenge.
def Gmm.renew_failed(st: S.State, +key: U32, +ue: S.Ue, ctx: Sec.Nas.Ctx, nh: S.Nh, av: Au.Av, resynced: Bool, cause: U32, auts: Maybe<&2, B.Bytes()>, entropy: B.Bytes(), supi: Maybe<&2, B.Digits()>) -> N.GOut():
  match supi:
    case Some{s}:
      Gmm.failure(st, key, ue, av, resynced, s, cause, auts, entropy, Renewal{ctx, nh})
    case None{}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))

# Security Mode Complete under the new context: registered again under it,
# the retired context dropped, both COUNTs where the new context has them,
# and the releases owed meanwhile sent under it to the UE's gNB, which holds
# their resources, as at the end of an N2 handover (Ho.Ho.back).
def Gmm.rekeyed(+key: U32, +ue: S.Ue, ctx: Sec.Nas.Ctx, nh: S.Nh, owed: List<&2, U32>) -> N.GOut():
  Ho.Ho.back(True{}, key, ue, ctx, nh, owed, None{}, [], [N.Note{F.Info{}, "5GMM: NAS keys renewed"}])

# Completing registration
# -----------------------

# The 5G-TMSI: the first word of entropy that no context holds, since a
# 5G-GUTI names one UE (TS 23.003 §2.10); a collision never evicts.
def Gmm.tmsi(+ues: Tb.Table(S.Ue), words: B.Bytes()) -> Maybe<&2, U32>:
  match words:
    case a <> b <> c <> d <> more:
      +t = N.Ngap.of_big([a, b, c, d])
      Tb.Table.hit(U32, t, Gmm.tmsi(ues, more), Bool.not(S.Ues.has_tmsi(t, ues)))
    case _:
      None{}

# Context Setup takes the context the Accept leaves; T3550 guards it.
def Gmm.accept_told(+st: S.State, +key: U32, +ue: S.Ue, k_amf: B.Bytes(), +k_gnb: B.Bytes(), accept: B.Bytes(), reg: B.Bytes(), tmsi: U32, r: N.Told()) -> N.GOut():
  match r:
    case (+c, acts):
      Gmm.placed(st, key, ue, S.Ue.with_tmsi(S.Ue.with_reg(S.Ue.with_dl(ue, S.ContextSetup{S.Guard{0}, c, S.Nh.initial(k_amf, k_gnb), False{}, False{}}, accept), reg), tmsi), acts, N.Out.room(c))

# Security Mode Complete: the Registration Request in its NAS message container
# replaces the initial one; KgNB comes from the uplink COUNT of this message
# and starts the UE's NH chain; Initial Context Setup carries Registration
# Accept, ciphered, and T3550 guards it.
def Gmm.sm_complete(+st: S.State, +key: U32, +ue: S.Ue, +k_amf: B.Bytes(), ctx: Sec.Nas.Ctx, count: Sec.Nas.Count, opts: List<&2, I.Ie>, cfg: Maybe<&2, S.Cfg>, m: Maybe<&2, U32>) -> N.GOut():
  match cfg m:
    case Some{+c} Some{+tmsi}:
      +reg = I.Bytes.or(I.Opts.find(I.Iei.nas_message_container(), opts), S.Ue.reg(ue))
      +accept = Gmm.registration_accept(c, tmsi)
      +k_gnb = Kd.kdf.k_gnb(k_amf, Sec.Nas.Count.value(count))
      Gmm.accept_told(st, key, ue, k_amf, k_gnb, accept, reg, tmsi, N.Out.seal(ctx, Sec.Ciphered{}, accept, nas => N.Ics{S.Ue.assoc(ue), S.Ue.stream(ue), key, S.Ue.ran_id(ue), c, N.Ue.caps_of(Mm.Mm.read(reg)), k_gnb, nas}))
    case _ _:
      Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))

# Registered once both Initial Context Setup Response and Registration Complete are in.
def Gmm.setup_done(st: S.State, +key: U32, +ue: S.Ue, guard: S.Guard, ctx: Sec.Nas.Ctx, nh: S.Nh, response: Bool, complete: Bool, both: Bool) -> N.GOut():
  match both:
    case True{}:
      (S.Rephase{key, S.Registered{ctx, nh, None{}}, None{}}, [N.TimerCancel{key}, N.Note{F.Info{}, "5GMM: UE registered"}])
    case False{}:
      (S.Rephase{key, S.ContextSetup{guard, ctx, nh, response, complete}, None{}}, [])

def Gmm.setup_step(st: S.State, key: U32, ue: S.Ue, guard: S.Guard, ctx: Sec.Nas.Ctx, nh: S.Nh, +response: Bool, +complete: Bool) -> N.GOut():
  Gmm.setup_done(st, key, ue, guard, ctx, nh, response, complete, Bool.and(response, complete))

# Deregistration Request from the UE: Accept unless it is switching off, then release.
def Gmm.dereg_answer(st: S.State, +key: U32, +ue: S.Ue, ctx: Sec.Nas.Ctx, switch_off: Bool) -> N.GOut():
  match switch_off:
    case True{}:
      Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.deregister()))
    case False{}:
      N.Out.before(N.Out.told_dl(key, ue, ctx, Gmm.deregistration_accept()), Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.deregister())))

def Gmm.deregister(st: S.State, key: U32, ue: S.Ue, ctx: Sec.Nas.Ctx, kind: U32) -> N.GOut():
  Gmm.dereg_answer(st, key, ue, ctx, Bool.not(U32.is_eq(U32.and(kind, 8), 0)))

# A verified 5GMM message, read against the UE's phase, with the context that verified it.
def Gmm.sphase(+st: S.State, key: U32, +ue: S.Ue, entropy: B.Bytes(), count: Sec.Nas.Count, ctx: Sec.Nas.Ctx, mt: Mm.Mm.Type, fields: List<&2, I.Field>, opts: List<&2, I.Ie>, p: S.Phase) -> N.GOut():
  match mt p:
    case Mm.SecurityModeComplete{} S.SecurityMode{guard, old, k_amf}:
      Gmm.sm_complete(st, key, ue, k_amf, ctx, count, opts, S.State.config(st), Gmm.tmsi(S.State.ues(st), List.drop(&2, U32, entropy, 16n)))
    case Mm.SecurityModeReject{} S.SecurityMode{guard, old, k_amf}:
      Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))
    case Mm.RegistrationComplete{} S.ContextSetup{guard, old, nh, response, complete}:
      Gmm.setup_step(st, key, ue, guard, ctx, nh, response, True{})
    case Mm.DeregistrationRequestUe{} S.ContextSetup{guard, old, nh, response, complete}:
      Gmm.deregister(st, key, ue, ctx, I.Fields.byte1(fields))
    case Mm.DeregistrationRequestUe{} S.Registered{old, nh, released}:
      Gmm.deregister(st, key, ue, ctx, I.Fields.byte1(fields))
    case Mm.UlNasTransport{} S.Registered{old, nh, released}:
      Gmm.ul(st, key, ue, entropy, ctx, nh, fields, opts)
    case Mm.AuthenticationResponse{} S.Renewing{guard, old, nh, S.Challenge{av, resynced}}:
      Gmm.renew_response(st, key, ue, ctx, nh, av, I.Opts.find(I.Iei.authentication_response_parameter(), opts))
    case Mm.AuthenticationFailure{} S.Renewing{guard, old, nh, S.Challenge{av, resynced}}:
      Gmm.renew_failed(st, key, ue, ctx, nh, av, resynced, I.Fields.byte1(fields), I.Opts.find(I.Iei.authentication_failure_parameter(), opts), entropy, S.Ue.supi(ue))
    case Mm.DeregistrationRequestUe{} S.Renewing{guard, old, nh, step}:
      Gmm.deregister(st, key, ue, ctx, I.Fields.byte1(fields))
    case _ _:
      N.Out.verified(key, ue, ctx, "5GMM: message not expected in this phase")

def Gmm.protected(st: S.State, key: U32, +ue: S.Ue, entropy: B.Bytes(), count: Sec.Nas.Count, ctx: Sec.Nas.Ctx, r: Result<&2, &2, B.Err, Mm.Mm>) -> N.GOut():
  match r:
    case Fail{e}:
      N.Out.verified(key, ue, ctx, "5GMM: message not understood")
    case Done{Mm.Mm{mt, fields, opts}}:
      Gmm.sphase(st, key, ue, entropy, count, ctx, mt, fields, opts, S.Ue.phase(ue))

# With a security context in force, only a message that verifies under it is read.
def Gmm.opened(st: S.State, key: U32, ue: S.Ue, entropy: B.Bytes(), r: Result<&2, &2, B.Err, Sec.Nas.Unprotected>) -> N.GOut():
  match r:
    case Fail{e}:
      N.Out.warn("NAS: message fails integrity verification")
    case Done{Sec.Unprotected{prot, plain, count, ctx}}:
      Gmm.protected(st, key, ue, entropy, count, ctx, Mm.Mm.read(plain))

def Gmm.secured(st: S.State, key: U32, ue: S.Ue, entropy: B.Bytes(), nas: B.Bytes(), m: Maybe<&2, Sec.Nas.Ctx>) -> N.GOut():
  match m:
    case None{}:
      Gmm.plain(st, key, ue, entropy, Mm.Mm.read(nas))
    case Some{ctx}:
      Gmm.opened(st, key, ue, entropy, Sec.Nas.unprotect(ctx, nas))

# A message under the context in force before a renewal, while its Security
# Mode is pending: Security Mode Reject (TS 24.501 §5.4.2.5) and
# Deregistration Request (§5.5.2.2.6) end the renewal and release the UE with
# no Deregistration Accept (loop/decisions.md); the UE released counts itself
# deregistered. Nothing else is acted on, and the retired context is not read
# again once the UE completes or is released.
def Gmm.retired_kind(+key: U32, +ue: S.Ue, mt: Mm.Mm.Type) -> N.GOut():
  match mt:
    case Mm.SecurityModeReject{}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))
    case Mm.DeregistrationRequestUe{}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.deregister()))
    case _:
      N.Out.warn("5GMM: message not expected in this phase")

def Gmm.retired_mm(+key: U32, +ue: S.Ue, r: Result<&2, &2, B.Err, Mm.Mm>) -> N.GOut():
  match r:
    case Fail{e}:
      N.Out.warn("5GMM: message not understood")
    case Done{Mm.Mm{mt, fields, opts}}:
      Gmm.retired_kind(key, ue, mt)

def Gmm.retired_opened(+key: U32, +ue: S.Ue, r: Result<&2, &2, B.Err, Sec.Nas.Unprotected>) -> N.GOut():
  match r:
    case Fail{e}:
      N.Out.warn("NAS: message fails integrity verification")
    case Done{Sec.Unprotected{prot, plain, count, ctx}}:
      Gmm.retired_mm(key, ue, Mm.Mm.read(plain))

# A message under the new context while it waits for Security Mode Complete,
# which registers the UE again under it; Security Mode Reject and
# Deregistration Request end the renewal as under the retired context, the
# Deregistration Accept sealed under the new context the UE holds.
def Gmm.rekey_kind(st: S.State, +key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, nh: S.Nh, owed: List<&2, U32>, mt: Mm.Mm.Type, fields: List<&2, I.Field>) -> N.GOut():
  match mt:
    case Mm.SecurityModeComplete{}:
      Gmm.rekeyed(key, ue, ctx, nh, owed)
    case Mm.SecurityModeReject{}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))
    case Mm.DeregistrationRequestUe{}:
      Gmm.deregister(st, key, ue, ctx, I.Fields.byte1(fields))
    case _:
      N.Out.warn("5GMM: message not expected in this phase")

def Gmm.rekey_mm(st: S.State, +key: U32, +ue: S.Ue, +ctx: Sec.Nas.Ctx, nh: S.Nh, owed: List<&2, U32>, r: Result<&2, &2, B.Err, Mm.Mm>) -> N.GOut():
  match r:
    case Fail{e}:
      N.Out.warn("5GMM: message not understood")
    case Done{Mm.Mm{mt, fields, opts}}:
      Gmm.rekey_kind(st, key, ue, ctx, nh, owed, mt, fields)

# While a renewal's Security Mode is pending the UE protects Security Mode
# Complete with the new context, and Security Mode Reject with the one in
# force before: a message the new context does not verify is tried under
# the retired one.
def Gmm.rekey_opened(st: S.State, +key: U32, +ue: S.Ue, +nas: B.Bytes(), nh: S.Nh, old: Sec.Nas.Ctx, owed: List<&2, U32>, r: Result<&2, &2, B.Err, Sec.Nas.Unprotected>) -> N.GOut():
  match r:
    case Fail{e}:
      Gmm.retired_opened(key, ue, Sec.Nas.unprotect(old, nas))
    case Done{Sec.Unprotected{prot, plain, count, ctx}}:
      Gmm.rekey_mm(st, key, ue, ctx, nh, owed, Mm.Mm.read(plain))

def Gmm.mm_in(st: S.State, key: U32, +ue: S.Ue, entropy: B.Bytes(), +nas: B.Bytes(), p: S.Phase) -> N.GOut():
  match p:
    case S.Renewing{guard, ctx, nh, S.Rekey{old, owed}}:
      Gmm.rekey_opened(st, key, ue, nas, nh, old, owed, Sec.Nas.unprotect(ctx, nas))
    case other:
      Gmm.secured(st, key, ue, entropy, nas, S.Phase.ctx(other))

def Gmm.mm(st: S.State, key: U32, +ue: S.Ue, entropy: B.Bytes(), nas: B.Bytes()) -> N.GOut():
  Gmm.mm_in(st, key, ue, entropy, nas, S.Ue.phase(ue))

# UE-associated NGAP
# ------------------

def Gmm.owner(st: S.State, assoc: U32, key: U32, ran: B.Bytes()) -> Maybe<&2, S.Ue>:
  N.Owner.of(Tb.Table.get(S.Ue, key, S.State.ues(st)), assoc, ran)

def Gmm.uplink_ue(st: S.State, assoc: U32, key: U32, nas: B.Bytes(), entropy: B.Bytes(), m: Maybe<&2, S.Ue>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.unknown_ue(assoc))
    case Some{ue}:
      Gmm.mm(st, key, ue, entropy, nas)

def Gmm.uplink_key(+st: S.State, +assoc: U32, ran: B.Bytes(), nas: B.Bytes(), entropy: B.Bytes(), m: Maybe<&2, U32>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.unknown_ue(assoc))
    case Some{+key}:
      Gmm.uplink_ue(st, assoc, key, nas, entropy, Gmm.owner(st, assoc, key, ran))

def Gmm.uplink(+st: S.State, +assoc: U32, stream: U32, entropy: B.Bytes(), v: V.UplinkNASTransport.View) -> N.GOut():
  match v:
    case V.UplinkNASTransport.View{amf_ue_ngap_id, ran_ue_ngap_id, nas_pdu, userlocationinformation}:
      Gmm.uplink_key(st, assoc, ran_ue_ngap_id, nas_pdu, entropy, N.Ngap.ue_key(amf_ue_ngap_id))

def Gmm.uplink_of_view(st: S.State, assoc: U32, stream: U32, entropy: B.Bytes(), r: Result<&2, &2, B.Err, V.UplinkNASTransport.View>) -> N.GOut():
  match r:
    case Fail{e}:
      (S.Keep{}, N.Ngap.bad_view(assoc))
    case Done{v}:
      Gmm.uplink(st, assoc, stream, entropy, v)

def Gmm.setup_phase(st: S.State, key: U32, ue: S.Ue, p: S.Phase) -> N.GOut():
  match p:
    case S.ContextSetup{guard, ctx, nh, response, complete}:
      Gmm.setup_step(st, key, ue, guard, ctx, nh, True{}, complete)
    case _:
      N.Out.warn("NGAP: Initial Context Setup Response not expected in this phase")

def Gmm.ics_response_ue(st: S.State, assoc: U32, key: U32, m: Maybe<&2, S.Ue>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.unknown_ue(assoc))
    case Some{+ue}:
      Gmm.setup_phase(st, key, ue, S.Ue.phase(ue))

def Gmm.ics_response_key(+st: S.State, +assoc: U32, ran: B.Bytes(), m: Maybe<&2, U32>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.unknown_ue(assoc))
    case Some{+key}:
      Gmm.ics_response_ue(st, assoc, key, Gmm.owner(st, assoc, key, ran))

def Gmm.ics_response(+st: S.State, +assoc: U32, v: V.InitialContextSetupResponse.View) -> N.GOut():
  match v:
    case V.InitialContextSetupResponse.View{amf_ue_ngap_id, ran_ue_ngap_id, diagnostics}:
      Gmm.ics_response_key(st, assoc, ran_ue_ngap_id, N.Ngap.ue_key(amf_ue_ngap_id))

def Gmm.ics_response_of_view(st: S.State, assoc: U32, r: Result<&2, &2, B.Err, V.InitialContextSetupResponse.View>) -> N.GOut():
  match r:
    case Fail{e}:
      (S.Keep{}, N.Ngap.bad_view(assoc))
    case Done{v}:
      Gmm.ics_response(st, assoc, v)

# UE Context Release Request from the owner: Release Command with its cause.
def Gmm.release_request_ue(st: S.State, assoc: U32, key: U32, cause: G.Cause, m: Maybe<&2, S.Ue>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.unknown_ue(assoc))
    case Some{ue}:
      Gmm.release(st, key, ue, cause)

def Gmm.release_request_key(+st: S.State, +assoc: U32, ran: B.Bytes(), cause: G.Cause, m: Maybe<&2, U32>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.unknown_ue(assoc))
    case Some{+key}:
      Gmm.release_request_ue(st, assoc, key, cause, Gmm.owner(st, assoc, key, ran))

def Gmm.release_request(+st: S.State, +assoc: U32, v: V.UEContextReleaseRequest.View) -> N.GOut():
  match v:
    case V.UEContextReleaseRequest.View{amf_ue_ngap_id, ran_ue_ngap_id, pdusessionresourcelistcxtrelreq, cause}:
      Gmm.release_request_key(st, assoc, ran_ue_ngap_id, cause, N.Ngap.ue_key(amf_ue_ngap_id))

def Gmm.release_request_of_view(st: S.State, assoc: U32, r: Result<&2, &2, B.Err, V.UEContextReleaseRequest.View>) -> N.GOut():
  match r:
    case Fail{e}:
      (S.Keep{}, N.Ngap.bad_view(assoc))
    case Done{v}:
      Gmm.release_request(st, assoc, v)

# UE Context Release Complete from another association: the answer of the
# side a handover released, or an unknown UE.
def Gmm.unowned(assoc: U32, released: Bool) -> List<&2, N.Act>:
  match released:
    case True{}:
      [N.Note{F.Info{}, "NGAP: UE Context Release Complete from the side a handover released"}]
    case False{}:
      N.Ngap.unknown_ue(assoc)

# UE Context Release Complete from the owner: the context is forgotten, its guard stopped.
def Gmm.release_complete_ue(+st: S.State, assoc: U32, +key: U32, m: Maybe<&2, S.Ue>, released: Bool) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, Gmm.unowned(assoc, released))
    case Some{+ue}:
      N.Out.also(Gmm.forget(st, key), List.append(&2, N.Act, N.Guard.cancel(key, S.Ue.guard(ue)), List.append(&2, N.Act, Ho.Ho.leg_drop(key, S.Ue.phase(ue), N.Ngap.radio_cause(G.CauseRadioNetwork.unspecified())), [N.Note{F.Info{}, "NGAP: UE context released"}])))

def Gmm.release_complete_key(+st: S.State, +assoc: U32, +ran: B.Bytes(), m: Maybe<&2, U32>) -> N.GOut():
  match m:
    case None{}:
      (S.Keep{}, N.Ngap.unknown_ue(assoc))
    case Some{+key}:
      Gmm.release_complete_ue(st, assoc, key, Gmm.owner(st, assoc, key, ran), S.Ue.released(Tb.Table.get(S.Ue, key, S.State.ues(st)), assoc, ran))

def Gmm.release_complete(+st: S.State, +assoc: U32, v: V.UEContextReleaseComplete.View) -> N.GOut():
  match v:
    case V.UEContextReleaseComplete.View{amf_ue_ngap_id, ran_ue_ngap_id, userlocationinformation, pdusessionresourcelistcxtrelcpl, diagnostics}:
      Gmm.release_complete_key(st, assoc, ran_ue_ngap_id, N.Ngap.ue_key(amf_ue_ngap_id))

def Gmm.release_complete_of_view(st: S.State, assoc: U32, r: Result<&2, &2, B.Err, V.UEContextReleaseComplete.View>) -> N.GOut():
  match r:
    case Fail{e}:
      (S.Keep{}, N.Ngap.bad_view(assoc))
    case Done{v}:
      Gmm.release_complete(st, assoc, v)

# Guard timers
# ------------

# The last downlink message again, under phase p: before a NAS context only
# as it went, plain, never with a security header no context sealed; under
# one sealed afresh, at the COUNT after the last one sent (TS 24.501
# §4.4.3.1), integrity protected with the new context in Security Mode,
# ciphered after.
def Gmm.protection(p: S.Phase) -> Sec.Nas.Protection:
  match p:
    case S.SecurityMode{guard, ctx, k_amf}:
      Sec.IntegrityNew{}
    case S.Renewing{guard, ctx, nh, S.Rekey{old, owed}}:
      Sec.IntegrityNew{}
    case _:
      Sec.Ciphered{}

def Gmm.plain_again(+key: U32, +ue: S.Ue, p: S.Phase, protected: Bool) -> N.GOut():
  match protected:
    case True{}:
      (S.Rephase{key, p, None{}}, [])
    case False{}:
      (S.Rephase{key, p, None{}}, [Gmm.dl(key, ue, S.Ue.last_dl(ue))])

def Gmm.again_in(+key: U32, +ue: S.Ue, +p: S.Phase, c: Maybe<&2, Sec.Nas.Ctx>) -> N.GOut():
  match c:
    case None{}:
      Gmm.plain_again(key, ue, p, Sec.Nas.is_protected(S.Ue.last_dl(ue)))
    case Some{x}:
      N.Out.rephased(key, ue, p, N.Out.seal(x, Gmm.protection(p), S.Ue.last_dl(ue), m => Gmm.dl(key, ue, m)))

def Gmm.again(+key: U32, +ue: S.Ue, +p: S.Phase) -> N.GOut():
  Gmm.again_in(key, ue, p, S.Phase.nas(p))

def Gmm.retry_if(st: S.State, +key: U32, +ue: S.Ue, +guard: S.Guard, p: S.Phase, ok: Bool) -> N.GOut():
  match ok:
    case True{}:
      N.Out.also(Gmm.again(key, ue, S.Phase.with_guard(p, S.Guard{U32.add(S.Guard.retries(guard), 1)})), [N.TimerStart{Some{key}, key, N.Ue.guard_ms()}])
    case False{}:
      Gmm.release(st, key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))

# A registered UE waits for nothing, so its guard runs only where a context
# without room was left to it (Ho.Ho.settle): the UE is released.
def Gmm.idle(+key: U32, +ue: S.Ue, room: Bool) -> N.GOut():
  match room:
    case True{}:
      (S.Keep{}, [])
    case False{}:
      Gmm.abandon(key, ue, N.Ngap.nas_cause(G.CauseNas.unspecified()))

# The guard fired: retransmit the last downlink message, or give up and
# release; a Path Switch the UPF never finished ends with what it has
# (Gsm.Gsm.switch_expired); an N2 handover ends with the UE at its owner; a
# release the gNB never completed ends here, sessions deleted.
def Gmm.expired(st: S.State, key: U32, ue: S.Ue, +p: S.Phase) -> N.GOut():
  match p:
    case S.Created{}:
      (S.Keep{}, [])
    case S.Identifying{+guard}:
      Gmm.retry_if(st, key, ue, guard, p, U32.is_lt(S.Guard.retries(guard), Gmm.max_retries()))
    case S.Authenticating{+guard, av, resynced, supi}:
      Gmm.retry_if(st, key, ue, guard, p, U32.is_lt(S.Guard.retries(guard), Gmm.max_retries()))
    case S.SecurityMode{+guard, ctx, k_amf}:
      Gmm.retry_if(st, key, ue, guard, p, U32.is_lt(S.Guard.retries(guard), Gmm.max_retries()))
    case S.ContextSetup{+guard, ctx, nh, response, complete}:
      Gmm.retry_if(st, key, ue, guard, p, U32.is_lt(S.Guard.retries(guard), Gmm.max_retries()))
    case S.Registered{+ctx, nh, released}:
      Gmm.idle(key, ue, N.Out.room(ctx))
    case S.Switching{ctx, nh, released}:
      Gsm.Gsm.switch_expired(st, key, ue, ctx, nh, released)
    case S.Handover{ctx, nh, source, leg, owed}:
      Ho.Ho.expired(key, ue, ctx, nh, leg, owed)
    case S.Renewing{+guard, ctx, nh, step}:
      Gmm.retry_if(st, key, ue, guard, p, U32.is_lt(S.Guard.retries(guard), Gmm.max_retries()))
    case S.Releasing{guard}:
      N.Out.also(Gmm.forget(st, key), [N.Note{F.Warn{}, "NGAP: no UE Context Release Complete; UE context released"}])
