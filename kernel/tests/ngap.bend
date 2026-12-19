import Base
import ../bytes.bend as B
import ../aper.bend as A
import ../ngap/frame.bend as F
import ../ngap/gen/types.bend as G
import ../ngap/gen/views.bend as W
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./lib/ngap_vectors.bend as N
import ./lib/handover.bend as H

# Every NGAP message of the vectors decodes and re-encodes to its bytes, its IE
# container leaves only zero padding, each IE of a type in tiers M+R decodes
# with that type and re-encodes to its octets, and it passes its message's
# view; a captured one has the kind, procedure code, criticality and IEs the
# capture records. ngap.*.decode_valid make what decodes valid, and the
# ngap.*.mandatory laws refuse a view without a mandatory IE or with one twice.
# Then the frame's refusals, and the views' over what no law states.

def crit_code(s: String) -> U32:
  match s:
    case "reject":
      F.Criticality.reject()
    case "ignore":
      F.Criticality.ignore()
    case "notify":
      F.Criticality.notify()
    case _:
      255

def pdu_code(s: String) -> U32:
  match s:
    case "initiatingMessage":
      F.Pdu.initiating()
    case "successfulOutcome":
      F.Pdu.successful()
    case "unsuccessfulOutcome":
      F.Pdu.unsuccessful()
    case _:
      255

def ies_match(expected: List<&2, V.Vec>, ies: List<&2, F.Ie>) -> Bool:
  match expected ies:
    case Nil{} Nil{}:
      True{}
    case Nil{} ie <> more:
      False{}
    case v <> vs Nil{}:
      False{}
    case +v <> vs +ie <> more:
      Bool.and(U32.is_eq(F.Ie.id(ie), U32.from_nat(V.Vec.nat(V.Vec.field(v, "id")))), Bool.and(U32.is_eq(F.Ie.crit(ie), crit_code(V.Vec.text(V.Vec.field(v, "criticality")))), ies_match(vs, more)))

type Tally is Data:
  Tally{known: Nat, unknown: Nat, failed: Nat}

def step(t: Tally, r: Maybe<&2, Bool>) -> Tally:
  match t:
    case Tally{known, unknown, failed}:
      match r:
        case None{}:
          Tally{known, 1n+unknown, failed}
        case Some{ok}:
          match ok:
            case True{}:
              Tally{1n+known, unknown, failed}
            case False{}:
              Tally{known, unknown, 1n+failed}

def tally(+kind: Nat, +code: Nat, ies: List<&2, F.Ie>, t: Tally) -> Tally:
  match ies:
    case Nil{}:
      t
    case +ie <> more:
      tally(kind, code, more, step(t, G.Ie.check(kind, code, U32.to_nat(F.Ie.id(ie)), F.Ie.value(ie))))

def known(+name: String, t: Tally) -> IO(Unit):
  match t:
    case Tally{+known, unknown, failed}:
      C.Check.report(name ++ ": " ++ Nat.show(known) ++ " known IEs decode, validate and re-encode (" ++ Nat.show(unknown) ++ " outside tiers M+R)", Bool.and(Nat.is_eq(failed, 0n), Nat.is_lt(0n, known)))

def passes(r: Maybe<&2, Bool>) -> Bool:
  match r:
    case None{}:
      False{}
    case Some{ok}:
      ok

# What the capture records of a message: its kind, procedure code and
# criticality, and the ids and criticalities of its IEs in order.
def recorded(+name: String, +m: V.Vec, +p: F.Pdu, ies: List<&2, F.Ie>, pdu: Maybe<&2, V.Vec>) -> IO(Unit):
  match pdu:
    case None{}:
      IO.pure(Unit, Unit{})
    case Some{+kind}:
      C.Check.report(name ++ ": the " ++ V.Vec.text(kind) ++ ", procedure code, criticality and IEs the capture records", Bool.and(U32.is_eq(F.Pdu.kind(p), pdu_code(V.Vec.text(kind))), Bool.and(U32.is_eq(F.Pdu.code(p), U32.from_nat(V.Vec.nat(V.Vec.field(m, "procedure_code")))), Bool.and(U32.is_eq(F.Pdu.crit(p), crit_code(V.Vec.text(V.Vec.field(m, "criticality")))), ies_match(V.Vec.items(V.Vec.field(m, "ies")), ies)))))

def container(+name: String, +m: V.Vec, +p: F.Pdu, rewritten: Bool, r: A.Rd(List<&2, F.Ie>)) -> IO(Unit):
  match r:
    case Fail{e}:
      C.Check.report(name ++ ": its IE container decodes", False{})
    case Done{(+ies, A.Cur{rem, bits})}:
      +kind : Nat = U32.to_nat(F.Pdu.kind(p))
      +code : Nat = U32.to_nat(F.Pdu.code(p))
      do IO<Unit>:
        C.Check.report(name ++ ": re-encodes to its bytes, only zero padding after its IEs", Bool.and(rewritten, A.Tail.zero(bits)))
        known(name, tally(kind, code, ies, Tally{0n, 0n, 0n}))
        C.Check.report(name ++ ": passes its view", passes(W.View.check(kind, code, ies)))
        recorded(name, m, p, ies, V.Vec.get(m, "pdu"))

def ies_of(p: F.Pdu) -> A.Rd(List<&2, F.Ie>):
  F.Ies.read(A.Cur{7n, List.drop(&2, Bool, A.unpack(F.Pdu.value(p)), 1n)})

def decoded(+name: String, +m: V.Vec, +bytes: B.Bytes(), r: Result<&2, &2, B.Err, F.Pdu>) -> IO(Unit):
  match r:
    case Fail{e}:
      C.Check.report(name ++ ": decodes", False{})
    case Done{+p}:
      container(name, m, p, B.bytes_eq(F.Pdu.write(p), bytes), ies_of(p))

def message(+m: V.Vec) -> IO(Unit):
  +bytes : B.Bytes() = V.Vec.bytes(V.Vec.field(m, "hex"))
  decoded(V.Vec.text(V.Vec.field(m, "message")), m, bytes, F.Pdu.read(bytes))

def fails(bs: List<&2, U32>) -> Bool:
  Result.is_fail(&2, &2, B.Err, F.Pdu, F.Pdu.read(bs))

def from_rd(r: A.Rd(List<&2, F.Ie>)) -> List<&2, F.Ie>:
  match r:
    case Fail{e}:
      []
    case Done{(ies, c)}:
      ies

def from_pdu(r: Result<&2, &2, B.Err, F.Pdu>) -> List<&2, F.Ie>:
  match r:
    case Fail{e}:
      []
    case Done{p}:
      from_rd(ies_of(p))

def pick(+m: V.Vec, rest: List<&2, F.Ie>, hit: Bool) -> List<&2, F.Ie>:
  match hit:
    case True{}:
      from_pdu(F.Pdu.read(V.Vec.bytes(V.Vec.field(m, "hex"))))
    case False{}:
      rest

# The IEs of the first message of the vectors with this name.
def first_ies(+name: String, msgs: List<&2, V.Vec>) -> List<&2, F.Ie>:
  match msgs:
    case Nil{}:
      []
    case +m <> rest:
      pick(m, first_ies(name, rest), String.eq(V.Vec.text(V.Vec.field(m, "message")), name))

def ran_ue_id(r: Result<&2, &2, B.Err, W.InitialUEMessage.View>) -> Bool:
  match r:
    case Fail{e}:
      False{}
    case Done{v}:
      match v:
        case W.InitialUEMessage.View{ran_ue_ngap_id, nas_pdu, userlocationinformation, rrcestablishmentcause, fiveg_s_tmsi, amfsetid, allowednssai, selectedplmnidentity, iabnodeindication, cemodebsupport_indicator, npn_accessinformation}:
          Bool.and(B.bytes_eq(ran_ue_ngap_id, [1]), U32.is_eq(A.Enum.index(rrcestablishmentcause), G.RRCEstablishmentCause.mo_Signalling()))

# Whether the view of the message with this PDU kind and procedure code accepts the IEs.
def accepts(kind: Nat, code: Nat, ies: List<&2, F.Ie>) -> Bool:
  passes(W.View.check(kind, code, ies))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.of("NGAP", N.Ngap.vectors())
    C.Check.each(~message, msgs)
    C.Check.report("a PDU with the extension bit set is Unsupported", fails([128, 21, 0, 1, 0]))
    C.Check.report("a PDU short of its message is Short", fails([0, 21, 0, 62, 0, 0]))
    C.Check.report("a PDU with a non-zero byte after its message is rejected", fails([0, 21, 0, 1, 0, 1]))
    C.Check.report("an empty message is a PDU", Bool.not(fails([0, 21, 0, 1, 0])))
    C.Check.report("a RAN-UE-NGAP-ID with a leading zero octet does not roundtrip", Bool.not(G.Ie.roundtrips(G.RAN_UE_NGAP_ID(), G.RAN_UE_NGAP_ID.read, v => G.RAN_UE_NGAP_ID.valid(v), v => G.RAN_UE_NGAP_ID.write(v, 0n, []), [64, 0, 1])))
    C.Check.report("a PLMN identity of four octets does not roundtrip", Bool.not(G.Ie.roundtrips(G.PLMNIdentity(), G.PLMNIdentity.read, v => G.PLMNIdentity.valid(v), v => G.PLMNIdentity.write(v, 0n, []), [0, 241, 16, 0])))
    C.Check.report("a PDU session type ipv4 roundtrips", G.Ie.roundtrips(G.PDUSessionType(), G.PDUSessionType.read, v => G.PDUSessionType.valid(v), v => G.PDUSessionType.write(v, 0n, []), [0]))
    +ies : List<&2, F.Ie> = first_ies("InitialUEMessage", msgs)
    C.Check.report("the InitialUEMessage view carries RAN-UE-NGAP-ID 1 and cause mo-Signalling", ran_ue_id(W.InitialUEMessage.view(ies)))
    C.Check.report("an unknown IE with criticality reject is rejected", Bool.not(accepts(0n, 15n, F.Ie{60000, 0, [0]} <> ies)))
    C.Check.report("an unknown IE with criticality ignore is skipped", accepts(0n, 15n, F.Ie{60000, 1, [0]} <> ies))
    C.Check.report("a known IE with a malformed value is rejected", Bool.not(accepts(0n, 15n, F.Ie{85, 0, [64, 0, 1]} <> H.without(85, ies))))
    C.Check.report("a HandoverRequired with an unknown IE with criticality reject is rejected", Bool.not(accepts(0n, 12n, F.Ie{60000, 0, [0]} <> first_ies("HandoverRequired", msgs))))
    C.Check.report("a HandoverRequestAcknowledge with an unknown IE with criticality ignore passes", accepts(1n, 13n, F.Ie{60000, 1, [0]} <> first_ies("HandoverRequestAcknowledge", msgs)))
