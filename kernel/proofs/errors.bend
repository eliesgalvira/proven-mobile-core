import Base
import ../bytes.bend as B
import ../aper.bend as Ap
import ../ngap/frame.bend as Fr
import ../ngap/gen/types.bend as G
import ../ngap/gen/views.bend as V
import ../frame.bend as F
import ../table.bend as Tb
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ../amf/gmm.bend as Gmm
import ../amf/route.bend as R
import ../amf/path_switch.bend as Ps
import ../amf/handover.bend as Ho
import ../smf/gsm.bend as Gsm
import ../LAWS.bend as L
import ./lib.bend as P
import ./walk.bend as PW
import ./ngap_frame.bend as PNf

# Error handling, the syntax of a message first (TS 38.413 §10)
# -------------------------------------------------------------
# A message refused with the same actions whether its association has
# completed NG Setup (b) or not.
def Er.ready(+st: S.State, +entropy: B.Bytes(), +assoc: U32, +stream: U32, +kind: Nat, +code: Nat, +ies: List<&2, Fr.Ie>, +a: N.Act, +n: N.Act, +b: Bool, e: {R.Route.d2(b, st, assoc, stream, kind, code, ies, entropy, N.Ngap.is_initial_ue_message(kind, code)) == (S.Keep{}, [a, n]) : N.GOut()}) -> {R.Route.ready(st, assoc, stream, kind, code, ies, entropy, b) == (st, [a, n]) : N.Step()}:
  match b:
    case True{}:
      Equal.cong(N.GOut(), N.Step(), o => N.Step.of(st, o), R.Route.d2(True{}, st, assoc, stream, kind, code, ies, entropy, N.Ngap.is_initial_ue_message(kind, code)), (S.Keep{}, [a, n]), e)
    case False{}:
      Equal.cong(N.GOut(), N.Step(), o => (st, N.Out.acts(o)), R.Route.d2(False{}, st, assoc, stream, kind, code, ies, entropy, N.Ngap.is_initial_ue_message(kind, code)), (S.Keep{}, [a, n]), e)

def Er.step(+st: S.State, +entropy: B.Bytes(), +assoc: U32, +stream: U32, +len: U32, +bytes: B.Bytes(), +kind: U32, +code: U32, +crit: U32, +value: B.Bytes(), +ies: List<&2, Fr.Ie>, +c: Ap.Cur, +a: N.Act, +n: N.Act, +b: Bool, ep: {Fr.Pdu.read(bytes) == Done{Fr.Pdu{kind, code, crit, value}} : Result<&2, &2, B.Err, Fr.Pdu>}, ei: {Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}) == Done{(ies, c)} : Ap.Rd(List<&2, Fr.Ie>)}, en: {N.Ngap.is_ng_setup(U32.to_nat(kind), U32.to_nat(code)) == False{} : Bool}, eb: {S.Assocs.has(assoc, S.State.assocs(st)) == b : Bool}, e: {R.Route.d2(b, st, assoc, stream, U32.to_nat(kind), U32.to_nat(code), ies, entropy, N.Ngap.is_initial_ue_message(U32.to_nat(kind), U32.to_nat(code))) == (S.Keep{}, [a, n]) : N.GOut()}) -> {K.Kernel.step(st, F.NgapData{assoc, stream, len, bytes}, entropy) == (st, [a, n]) : N.Step()}:
  %Equal.sym(Result<&2, &2, B.Err, Fr.Pdu>, Fr.Pdu.read(bytes), Done{Fr.Pdu{kind, code, crit, value}}, ep) : {R.Route.of_pdu(st, assoc, stream, entropy, _) == (st, [a, n]) : N.Step()}
  %Equal.sym(Ap.Rd(List<&2, Fr.Ie>), Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}), Done{(ies, c)}, ei) : {R.Route.of_ies(st, assoc, stream, U32.to_nat(kind), U32.to_nat(code), entropy, _) == (st, [a, n]) : N.Step()}
  %Equal.sym(Bool, N.Ngap.is_ng_setup(U32.to_nat(kind), U32.to_nat(code)), False{}, en) : {R.Route.d1(st, assoc, stream, U32.to_nat(kind), U32.to_nat(code), ies, entropy, _) == (st, [a, n]) : N.Step()}
  %Equal.sym(Bool, S.Assocs.has(assoc, S.State.assocs(st)), b, eb) : {R.Route.ready(st, assoc, stream, U32.to_nat(kind), U32.to_nat(code), ies, entropy, _) == (st, [a, n]) : N.Step()}
  Er.ready(st, entropy, assoc, stream, U32.to_nat(kind), U32.to_nat(code), ies, a, n, b, e)

# A view that does not read, or reads before NG Setup.
def Er.abstract(-A: Data, +assoc: U32, -f: Result<&2, &2, B.Err, A> -> N.GOut(), +b: Bool, +r: Result<&2, &2, B.Err, A>, +e: {N.Ngap.reads(A, r) == False{} : Bool}, ef: @err:B.Err -> {f(Fail{err}) == (S.Keep{}, N.Ngap.bad_view(assoc)) : N.GOut()}) -> {N.Ngap.once_set_up(A, b, assoc, r, f) == (S.Keep{}, N.Ngap.bad_view(assoc)) : N.GOut()}:
  match b r:
    case True{} Fail{err}:
      ef(err)
    case False{} Fail{err}:
      {==}
    case True{} Done{v}:
      Empty.absurd({f(Done{v}) == (S.Keep{}, N.Ngap.bad_view(assoc)) : N.GOut()}, P.Refute.true_false(e))
    case False{} Done{v}:
      Empty.absurd({N.Ngap.early(A, assoc, Done{v}) == (S.Keep{}, N.Ngap.bad_view(assoc)) : N.GOut()}, P.Refute.true_false(e))

def Er.early(-A: Data, +assoc: U32, +r: Result<&2, &2, B.Err, A>, +e: {N.Ngap.reads(A, r) == True{} : Bool}) -> {N.Ngap.early(A, assoc, r) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}:
  match r:
    case Fail{err}:
      Empty.absurd({N.Ngap.early(A, assoc, Fail{err}) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}, P.Refute.bool(e))
    case Done{v}:
      {==}

def Er.plain_abstract(+m: N.Plain, +st: S.State, +entropy: B.Bytes(), +assoc: U32, +stream: U32, +ies: List<&2, Fr.Ie>, +b: Bool, +e: {N.Plain.reads(m, ies) == False{} : Bool}) -> {R.Route.d2(b, st, assoc, stream, U32.to_nat(N.Plain.kind(m)), U32.to_nat(N.Plain.code(m)), ies, entropy, N.Ngap.is_initial_ue_message(U32.to_nat(N.Plain.kind(m)), U32.to_nat(N.Plain.code(m)))) == (S.Keep{}, N.Ngap.bad_view(assoc)) : N.GOut()}:
  match m:
    case N.InitialUe{}:
      Er.abstract(V.InitialUEMessage.View, assoc, x => Gmm.Gmm.initial_of_view(st, assoc, stream, entropy, x), b, V.InitialUEMessage.view(ies), e, err => {==})
    case N.UplinkNas{}:
      Er.abstract(V.UplinkNASTransport.View, assoc, x => Gmm.Gmm.uplink_of_view(st, assoc, stream, entropy, x), b, V.UplinkNASTransport.view(ies), e, err => {==})
    case N.ContextSetupResponse{}:
      Er.abstract(V.InitialContextSetupResponse.View, assoc, x => Gmm.Gmm.ics_response_of_view(st, assoc, x), b, V.InitialContextSetupResponse.view(ies), e, err => {==})
    case N.ReleaseRequest{}:
      Er.abstract(V.UEContextReleaseRequest.View, assoc, x => Gmm.Gmm.release_request_of_view(st, assoc, x), b, V.UEContextReleaseRequest.view(ies), e, err => {==})
    case N.ReleaseComplete{}:
      Er.abstract(V.UEContextReleaseComplete.View, assoc, x => Gmm.Gmm.release_complete_of_view(st, assoc, x), b, V.UEContextReleaseComplete.view(ies), e, err => {==})
    case N.SessionSetupResponse{}:
      Er.abstract(V.PDUSessionResourceSetupResponse.View, assoc, x => Gsm.Gsm.setup_response_of_view(st, assoc, x), b, V.PDUSessionResourceSetupResponse.view(ies), e, err => {==})
    case N.SessionReleaseResponse{}:
      Er.abstract(V.PDUSessionResourceReleaseResponse.View, assoc, x => Gsm.Gsm.release_response_of_view(st, assoc, x), b, V.PDUSessionResourceReleaseResponse.view(ies), e, err => {==})
    case N.HandoverAck{}:
      Er.abstract(V.HandoverRequestAcknowledge.View, assoc, x => Ho.Ho.ack_of_view(st, assoc, stream, x), b, V.HandoverRequestAcknowledge.view(ies), e, err => {==})
    case N.HandoverFailure{}:
      Er.abstract(V.HandoverFailure.View, assoc, x => Ho.Ho.failure_of_view(st, assoc, x), b, V.HandoverFailure.view(ies), e, err => {==})
    case N.HandoverNotify{}:
      Er.abstract(V.HandoverNotify.View, assoc, x => Ho.Ho.notify_of_view(st, assoc, x), b, V.HandoverNotify.view(ies), e, err => {==})
    case N.HandoverCancel{}:
      Er.abstract(V.HandoverCancel.View, assoc, x => Ho.Ho.cancel_of_view(st, assoc, x), b, V.HandoverCancel.view(ies), e, err => {==})
    case N.RanStatus{}:
      Er.abstract(V.UplinkRANStatusTransfer.View, assoc, x => Ho.Ho.status_of_view(st, assoc, x), b, V.UplinkRANStatusTransfer.view(ies), e, err => {==})

def Er.plain_early(+m: N.Plain, +st: S.State, +entropy: B.Bytes(), +assoc: U32, +stream: U32, +ies: List<&2, Fr.Ie>, +e: {N.Plain.reads(m, ies) == True{} : Bool}) -> {R.Route.d2(False{}, st, assoc, stream, U32.to_nat(N.Plain.kind(m)), U32.to_nat(N.Plain.code(m)), ies, entropy, N.Ngap.is_initial_ue_message(U32.to_nat(N.Plain.kind(m)), U32.to_nat(N.Plain.code(m)))) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}:
  match m:
    case N.InitialUe{}:
      Er.early(V.InitialUEMessage.View, assoc, V.InitialUEMessage.view(ies), e)
    case N.UplinkNas{}:
      Er.early(V.UplinkNASTransport.View, assoc, V.UplinkNASTransport.view(ies), e)
    case N.ContextSetupResponse{}:
      Er.early(V.InitialContextSetupResponse.View, assoc, V.InitialContextSetupResponse.view(ies), e)
    case N.ReleaseRequest{}:
      Er.early(V.UEContextReleaseRequest.View, assoc, V.UEContextReleaseRequest.view(ies), e)
    case N.ReleaseComplete{}:
      Er.early(V.UEContextReleaseComplete.View, assoc, V.UEContextReleaseComplete.view(ies), e)
    case N.SessionSetupResponse{}:
      Er.early(V.PDUSessionResourceSetupResponse.View, assoc, V.PDUSessionResourceSetupResponse.view(ies), e)
    case N.SessionReleaseResponse{}:
      Er.early(V.PDUSessionResourceReleaseResponse.View, assoc, V.PDUSessionResourceReleaseResponse.view(ies), e)
    case N.HandoverAck{}:
      Er.early(V.HandoverRequestAcknowledge.View, assoc, V.HandoverRequestAcknowledge.view(ies), e)
    case N.HandoverFailure{}:
      Er.early(V.HandoverFailure.View, assoc, V.HandoverFailure.view(ies), e)
    case N.HandoverNotify{}:
      Er.early(V.HandoverNotify.View, assoc, V.HandoverNotify.view(ies), e)
    case N.HandoverCancel{}:
      Er.early(V.HandoverCancel.View, assoc, V.HandoverCancel.view(ies), e)
    case N.RanStatus{}:
      Er.early(V.UplinkRANStatusTransfer.View, assoc, V.UplinkRANStatusTransfer.view(ies), e)

def Er.plain_not_setup(+m: N.Plain) -> {N.Ngap.is_ng_setup(U32.to_nat(N.Plain.kind(m)), U32.to_nat(N.Plain.code(m))) == False{} : Bool}:
  match m:
    case N.InitialUe{}:
      {==}
    case N.UplinkNas{}:
      {==}
    case N.ContextSetupResponse{}:
      {==}
    case N.ReleaseRequest{}:
      {==}
    case N.ReleaseComplete{}:
      {==}
    case N.SessionSetupResponse{}:
      {==}
    case N.SessionReleaseResponse{}:
      {==}
    case N.HandoverAck{}:
      {==}
    case N.HandoverFailure{}:
      {==}
    case N.HandoverNotify{}:
      {==}
    case N.HandoverCancel{}:
      {==}
    case N.RanStatus{}:
      {==}

def L.amf.errors.syntax_first(m, st, entropy, assoc, stream, len, bytes, crit, value, ies, c, ep, ei, er):
  +b = S.Assocs.has(assoc, S.State.assocs(st))
  Er.step(st, entropy, assoc, stream, len, bytes, N.Plain.kind(m), N.Plain.code(m), crit, value, ies, c, N.ErrInd{assoc, N.Ngap.abstract()}, N.Note{F.Warn{}, "NGAP: message rejected, abstract syntax error"}, b, ep, ei, Er.plain_not_setup(m), {==}, Er.plain_abstract(m, st, entropy, assoc, stream, ies, b, er))

def L.amf.errors.before_setup(m, st, entropy, assoc, stream, len, bytes, crit, value, ies, c, ep, ei, er, ea):
  Er.step(st, entropy, assoc, stream, len, bytes, N.Plain.kind(m), N.Plain.code(m), crit, value, ies, c, N.ErrInd{assoc, N.Ngap.incompatible()}, N.Note{F.Warn{}, "NGAP: message not handled"}, False{}, ep, ei, Er.plain_not_setup(m), ea, Er.plain_early(m, st, entropy, assoc, stream, ies, er))

def Er.others(+st: S.State, +entropy: B.Bytes(), +assoc: U32, +stream: U32, +kind: Nat, +code: Nat, +ies: List<&2, Fr.Ie>, +b: Bool, +e0: {Bool.or(N.Ngap.numbered(kind, code, 0n, 15n), Bool.or(N.Ngap.numbered(kind, code, 0n, 46n), Bool.or(N.Ngap.numbered(kind, code, 1n, 14n), Bool.or(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))))))))))) == False{} : Bool}) -> {R.Route.d2(b, st, assoc, stream, kind, code, ies, entropy, N.Ngap.is_initial_ue_message(kind, code)) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}:
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 15n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 0n, 15n), Bool.or(N.Ngap.numbered(kind, code, 0n, 46n), Bool.or(N.Ngap.numbered(kind, code, 1n, 14n), Bool.or(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))))))))), e0)) : {R.Route.d2(b, st, assoc, stream, kind, code, ies, entropy, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e1 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 0n, 15n), Bool.or(N.Ngap.numbered(kind, code, 0n, 46n), Bool.or(N.Ngap.numbered(kind, code, 1n, 14n), Bool.or(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))))))))), e0)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 46n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 0n, 46n), Bool.or(N.Ngap.numbered(kind, code, 1n, 14n), Bool.or(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))))))))), e1)) : {R.Route.d3(b, st, assoc, stream, kind, code, ies, entropy, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e2 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 0n, 46n), Bool.or(N.Ngap.numbered(kind, code, 1n, 14n), Bool.or(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))))))))), e1)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 1n, 14n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 1n, 14n), Bool.or(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))))))), e2)) : {R.Route.d4(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e3 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 1n, 14n), Bool.or(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))))))), e2)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 42n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))))))), e3)) : {R.Route.d5(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e4 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 0n, 42n), Bool.or(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))))))), e3)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 1n, 41n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))))), e4)) : {R.Route.d6(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e5 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 1n, 41n), Bool.or(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))))), e4)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 1n, 29n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))))), e5)) : {R.Route.d7(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e6 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 1n, 29n), Bool.or(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))))), e5)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 25n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))), e6)) : {R.Route.d8(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e7 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 0n, 25n), Bool.or(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))))), e6)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 1n, 28n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))), e7)) : {R.Route.d9(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e8 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 1n, 28n), Bool.or(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))))), e7)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 12n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))), e8)) : {Ho.Ho.r1(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e9 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 0n, 12n), Bool.or(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))))), e8)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 1n, 13n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))), e9)) : {Ho.Ho.r2(b, st, assoc, stream, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e10 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 1n, 13n), Bool.or(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)))), e9)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 2n, 13n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))), e10)) : {Ho.Ho.r3(b, st, assoc, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e11 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 2n, 13n), Bool.or(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n))), e10)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 11n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)), e11)) : {Ho.Ho.r4(b, st, assoc, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e12 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 0n, 11n), Bool.or(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n)), e11)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 10n), False{}, P.Bool.or_false_l(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n), e12)) : {Ho.Ho.r5(b, st, assoc, kind, code, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  +e13 = P.Bool.or_false_r(N.Ngap.numbered(kind, code, 0n, 10n), N.Ngap.numbered(kind, code, 0n, 49n), e12)
  %Equal.sym(Bool, N.Ngap.numbered(kind, code, 0n, 49n), False{}, e13) : {Ho.Ho.r6(b, st, assoc, ies, _) == (S.Keep{}, N.Ngap.unhandled(assoc)) : N.GOut()}
  {==}

def L.amf.errors.not_implemented(st, entropy, assoc, stream, len, bytes, kind, code, crit, value, ies, c, ep, ei, en):
  +b = S.Assocs.has(assoc, S.State.assocs(st))
  +rest = Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 15n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 46n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 1n, 14n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 42n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 1n, 41n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 1n, 29n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 25n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 1n, 28n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 12n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 1n, 13n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 2n, 13n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 11n), Bool.or(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 10n), N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 49n))))))))))))))
  Er.step(st, entropy, assoc, stream, len, bytes, kind, code, crit, value, ies, c, N.ErrInd{assoc, N.Ngap.incompatible()}, N.Note{F.Warn{}, "NGAP: message not handled"}, b, ep, ei, P.Bool.or_false_l(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 21n), rest, en), {==}, Er.others(st, entropy, assoc, stream, U32.to_nat(kind), U32.to_nat(code), ies, b, P.Bool.or_false_r(N.Ngap.numbered(U32.to_nat(kind), U32.to_nat(code), 0n, 21n), rest, en)))

def L.amf.errors.sent(assoc, cause):
  {==}

def L.amf.ng_setup.syntax(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, err, ep, ei, ev):
  +acts : List<&2, N.Act> = [N.Setup{assoc, N.NgSetup.failure(N.Ngap.abstract())}, N.Note{F.Warn{}, "NGAP: NG Setup Request rejected, abstract syntax error"}]
  %Equal.sym(Result<&2, &2, B.Err, Fr.Pdu>, Fr.Pdu.read(bytes), Done{Fr.Pdu{0, 21, crit, value}}, ep) : {R.Route.of_pdu(st, assoc, stream, entropy, _) == (st, acts) : N.Step()}
  %Equal.sym(Ap.Rd(List<&2, Fr.Ie>), Fr.Ies.read(Ap.Cur{7n, List.drop(&2, Bool, Ap.unpack(value), 1n)}), Done{(ies, c)}, ei) : {R.Route.of_ies(st, assoc, stream, 0n, 21n, entropy, _) == (st, acts) : N.Step()}
  %Equal.sym(Result<&2, &2, B.Err, V.NGSetupRequest.View>, V.NGSetupRequest.view(ies), Fail{err}, ev) : {R.Route.setup(st, assoc, _) == (st, acts) : N.Step()}
  {==}

def Er.listed(+ies: List<&2, Fr.Ie>, +id: U32, +v: B.Bytes(), +ed: {Fr.Ies.once(ies) == True{} : Bool}, el: {Fr.Ies.lookup(id, ies) == Some{v} : Maybe<&2, B.Bytes()>}) -> {Fr.Ies.lookup(id, N.Ngap.single(ies, Fr.Ies.once(ies))) == Some{v} : Maybe<&2, B.Bytes()>}:
  %Equal.sym(Bool, Fr.Ies.once(ies), True{}, ed) : {Fr.Ies.lookup(id, N.Ngap.single(ies, _)) == Some{v} : Maybe<&2, B.Bytes()>}
  el

def Er.given(-A: Data, -f: Maybe<&2, B.Bytes()> -> Maybe<&2, A>, -g: Result<&2, &2, B.Err, A> -> Maybe<&2, A>, +m: Maybe<&2, B.Bytes()>, +r: Result<&2, &2, B.Err, A>, +v: B.Bytes(), +a: A, em: {m == Some{v} : Maybe<&2, B.Bytes()>}, er: {r == Done{a} : Result<&2, &2, B.Err, A>}, efg: {g(r) == f(Some{v}) : Maybe<&2, A>}, eg: {g(Done{a}) == Some{a} : Maybe<&2, A>}) -> {f(m) == Some{a} : Maybe<&2, A>}:
  %Equal.sym(Maybe<&2, B.Bytes()>, m, Some{v}, em) : {f(_) == Some{a} : Maybe<&2, A>}
  %efg : {_ == Some{a} : Maybe<&2, A>}
  %Equal.sym(Result<&2, &2, B.Err, A>, r, Done{a}, er) : {g(_) == Some{a} : Maybe<&2, A>}
  eg

def Er.amf(+ies: List<&2, Fr.Ie>, +id: U32, +v: B.Bytes(), +a: B.Bytes(), +ed: {Fr.Ies.once(ies) == True{} : Bool}, el: {Fr.Ies.lookup(id, ies) == Some{v} : Maybe<&2, B.Bytes()>}, er: {Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(v)})) == Done{a} : Result<&2, &2, B.Err, B.Bytes()>}) -> {N.Ngap.amf_id_in(Fr.Ies.lookup(id, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{a} : Maybe<&2, B.Bytes()>}:
  Er.given(B.Bytes(), m => N.Ngap.amf_id_in(m), r => N.Ngap.bytes_of(r), Fr.Ies.lookup(id, N.Ngap.single(ies, Fr.Ies.once(ies))), Fr.View.exact(G.AMF_UE_NGAP_ID(), G.AMF_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(v)})), v, a, Er.listed(ies, id, v, ed, el), er, {==}, {==})

def Er.ran(+ies: List<&2, Fr.Ie>, +id: U32, +v: B.Bytes(), +a: B.Bytes(), +ed: {Fr.Ies.once(ies) == True{} : Bool}, el: {Fr.Ies.lookup(id, ies) == Some{v} : Maybe<&2, B.Bytes()>}, er: {Fr.View.exact(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(v)})) == Done{a} : Result<&2, &2, B.Err, B.Bytes()>}) -> {N.Ngap.ran_id_in(Fr.Ies.lookup(id, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{a} : Maybe<&2, B.Bytes()>}:
  Er.given(B.Bytes(), m => N.Ngap.ran_id_in(m), r => N.Ngap.bytes_of(r), Fr.Ies.lookup(id, N.Ngap.single(ies, Fr.Ies.once(ies))), Fr.View.exact(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read(Ap.Cur{0n, Ap.unpack(v)})), v, a, Er.listed(ies, id, v, ed, el), er, {==}, {==})

def Er.items(+ies: List<&2, Fr.Ie>, +v: B.Bytes(), +a: G.PDUSessionResourceToBeSwitchedDLList(), +ed: {Fr.Ies.once(ies) == True{} : Bool}, el: {Fr.Ies.lookup(76, ies) == Some{v} : Maybe<&2, B.Bytes()>}, er: {Fr.View.exact(G.PDUSessionResourceToBeSwitchedDLList(), G.PDUSessionResourceToBeSwitchedDLList.read(Ap.Cur{0n, Ap.unpack(v)})) == Done{a} : Result<&2, &2, B.Err, G.PDUSessionResourceToBeSwitchedDLList()>}) -> {Ps.Ps.items_in(Fr.Ies.lookup(76, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{a} : Maybe<&2, G.PDUSessionResourceToBeSwitchedDLList()>}:
  Er.given(G.PDUSessionResourceToBeSwitchedDLList(), m => Ps.Ps.items_in(m), r => Ps.Ps.items_of(r), Fr.Ies.lookup(76, N.Ngap.single(ies, Fr.Ies.once(ies))), Fr.View.exact(G.PDUSessionResourceToBeSwitchedDLList(), G.PDUSessionResourceToBeSwitchedDLList.read(Ap.Cur{0n, Ap.unpack(v)})), v, a, Er.listed(ies, 76, v, ed, el), er, {==}, {==})

def Er.switch_if(+st: S.State, +assoc: U32, +stream: U32, +ies: List<&2, Fr.Ie>, +err: B.Err, +b: Bool) -> {Ps.Ps.unread(assoc, stream, ies) == Ps.Ps.once_set_up(b, st, assoc, stream, ies, Fail{err}) : N.GOut()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def Er.switch(+st: S.State, +assoc: U32, +stream: U32, +ies: List<&2, Fr.Ie>, +err: B.Err, +b: Bool, +amf: B.Bytes(), +ran: B.Bytes(), +items: G.PDUSessionResourceToBeSwitchedDLList(), ev: {V.PathSwitchRequest.view(ies) == Fail{err} : Result<&2, &2, B.Err, V.PathSwitchRequest.View>}, ea: {N.Ngap.amf_id_in(Fr.Ies.lookup(100, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{amf} : Maybe<&2, B.Bytes()>}, er: {N.Ngap.ran_id_in(Fr.Ies.lookup(85, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{ran} : Maybe<&2, B.Bytes()>}, el: {Ps.Ps.items_in(Fr.Ies.lookup(76, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{items} : Maybe<&2, G.PDUSessionResourceToBeSwitchedDLList()>}) -> {Ps.Ps.once_set_up(b, st, assoc, stream, ies, V.PathSwitchRequest.view(ies)) == Ps.Ps.fail(assoc, stream, amf, ran, items, N.Ngap.abstract()) : N.GOut()}:
  +T = Ps.Ps.fail(assoc, stream, amf, ran, items, N.Ngap.abstract())
  +once = N.Ngap.single(ies, Fr.Ies.once(ies))
  %Equal.sym(Result<&2, &2, B.Err, V.PathSwitchRequest.View>, V.PathSwitchRequest.view(ies), Fail{err}, ev) : {Ps.Ps.once_set_up(b, st, assoc, stream, ies, _) == T : N.GOut()}
  %Er.switch_if(st, assoc, stream, ies, err, b) : {_ == T : N.GOut()}
  %Equal.sym(Maybe<&2, B.Bytes()>, N.Ngap.amf_id_in(Fr.Ies.lookup(100, once)), Some{amf}, ea) : {Ps.Ps.unread_as(assoc, stream, _, N.Ngap.ran_id_in(Fr.Ies.lookup(85, once)), Ps.Ps.items_in(Fr.Ies.lookup(76, once))) == T : N.GOut()}
  %Equal.sym(Maybe<&2, B.Bytes()>, N.Ngap.ran_id_in(Fr.Ies.lookup(85, once)), Some{ran}, er) : {Ps.Ps.unread_as(assoc, stream, Some{amf}, _, Ps.Ps.items_in(Fr.Ies.lookup(76, once))) == T : N.GOut()}
  %Equal.sym(Maybe<&2, G.PDUSessionResourceToBeSwitchedDLList()>, Ps.Ps.items_in(Fr.Ies.lookup(76, once)), Some{items}, el) : {Ps.Ps.unread_as(assoc, stream, Some{amf}, Some{ran}, _) == T : N.GOut()}
  {==}

def L.amf.path_switch.syntax(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, err, va, vr, amf, ran, vl, items, ep, ei, ev, ed, en, ela, era, elr, erv, ell, erl):
  +eo1 = Equal.trans(Bool, Fr.Ies.once(ies), Fr.Ies.no_dups(ies), True{}, PNf.Once.is(ies, en), ed)
  +b = S.Assocs.has(assoc, S.State.assocs(st))
  Er.step(st, entropy, assoc, stream, len, bytes, 0, 25, crit, value, ies, c, N.SwitchFail{assoc, stream, None{}, amf, ran, S.Owed.add_all(Ps.Ps.psis(items), []), N.Ngap.abstract()}, N.Note{F.Warn{}, "NGAP: Path Switch Request refused"}, b, ep, ei, {==}, {==}, Er.switch(st, assoc, stream, ies, err, b, amf, ran, items, ev, Er.amf(ies, 100, va, amf, eo1, ela, era), Er.ran(ies, 85, vr, ran, eo1, elr, erv), Er.items(ies, vl, items, eo1, ell, erl)))

def L.amf.path_switch.before_setup(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, ran, amf, uli, caps, items, failed, rrc, ep, ei, ev, ea):
  +v : V.PathSwitchRequest.View = V.PathSwitchRequest.View{ran, amf, uli, caps, items, failed, rrc}
  Er.step(st, entropy, assoc, stream, len, bytes, 0, 25, crit, value, ies, c, N.SwitchFail{assoc, stream, None{}, amf, ran, S.Owed.add_all(Ps.Ps.psis(items), []), N.Ngap.incompatible()}, N.Note{F.Warn{}, "NGAP: Path Switch Request refused"}, False{}, ep, ei, {==}, ea, (%Equal.sym(Result<&2, &2, B.Err, V.PathSwitchRequest.View>, V.PathSwitchRequest.view(ies), Done{v}, ev) : {Ps.Ps.early(assoc, stream, ies, _) == Ps.Ps.fail(assoc, stream, amf, ran, items, N.Ngap.incompatible()) : N.GOut()}; {==}))

def Er.required(+st: S.State, +assoc: U32, +ies: List<&2, Fr.Ie>, +err: B.Err, +amf: B.Bytes(), +ran: B.Bytes(), +k: U32, +u: S.Ue, ev: {V.HandoverRequired.view(ies) == Fail{err} : Result<&2, &2, B.Err, V.HandoverRequired.View>}, ea: {N.Ngap.amf_id_in(Fr.Ies.lookup(10, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{amf} : Maybe<&2, B.Bytes()>}, er: {N.Ngap.ran_id_in(Fr.Ies.lookup(85, N.Ngap.single(ies, Fr.Ies.once(ies)))) == Some{ran} : Maybe<&2, B.Bytes()>}, ek: {N.Ngap.ue_key(amf) == Some{k} : Maybe<&2, U32>}, eo: {N.Owner.of(Tb.Table.get(S.Ue, k, S.State.ues(st)), assoc, ran) == Some{u} : Maybe<&2, S.Ue>}) -> {Ho.Ho.required_of_view(st, assoc, ies, V.HandoverRequired.view(ies)) == Ho.Ho.fail(k, u, N.Ngap.abstract()) : N.GOut()}:
  +T = Ho.Ho.fail(k, u, N.Ngap.abstract())
  +once = N.Ngap.single(ies, Fr.Ies.once(ies))
  %Equal.sym(Result<&2, &2, B.Err, V.HandoverRequired.View>, V.HandoverRequired.view(ies), Fail{err}, ev) : {Ho.Ho.required_of_view(st, assoc, ies, _) == T : N.GOut()}
  %Equal.sym(Maybe<&2, B.Bytes()>, N.Ngap.amf_id_in(Fr.Ies.lookup(10, once)), Some{amf}, ea) : {Ho.Ho.unread_as(st, assoc, _, N.Ngap.ran_id_in(Fr.Ies.lookup(85, once))) == T : N.GOut()}
  %Equal.sym(Maybe<&2, B.Bytes()>, N.Ngap.ran_id_in(Fr.Ies.lookup(85, once)), Some{ran}, er) : {Ho.Ho.unread_as(st, assoc, Some{amf}, _) == T : N.GOut()}
  PW.Walk.keyed_eq(N.Ngap.ue_key(amf), x => N.Owner.of(Tb.Table.get(S.Ue, x, S.State.ues(st)), assoc, ran), k, u, (S.Keep{}, N.Ngap.bad_view(assoc)), +key => +ue => Ho.Ho.fail(key, ue, N.Ngap.abstract()), ek, eo)

def L.amf.handover.required_syntax(st, entropy, assoc, stream, len, bytes, crit, value, ies, c, err, va, vr, amf, ran, k, u, ep, ei, ev, ed, en, ela, era, elr, erv, ek, eo, eup):
  +eo1 = Equal.trans(Bool, Fr.Ies.once(ies), Fr.Ies.no_dups(ies), True{}, PNf.Once.is(ies, en), ed)
  Er.step(st, entropy, assoc, stream, len, bytes, 0, 12, crit, value, ies, c, Ho.Ho.preparation_failure(k, u, N.Ngap.abstract()), N.Note{F.Warn{}, "NGAP: Handover Required refused"}, True{}, ep, ei, {==}, eup, Er.required(st, assoc, ies, err, amf, ran, k, u, ev, Er.amf(ies, 10, va, amf, eo1, ela, era), Er.ran(ies, 85, vr, ran, eo1, elr, erv), ek, eo))
