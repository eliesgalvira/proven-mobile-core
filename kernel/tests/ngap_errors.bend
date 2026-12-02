import Base
import ../bytes.bend as B
import ../aper.bend as Ap
import ../ngap/frame.bend as Fr
import ../ngap/gen/types.bend as G
import ../frame.bend as F
import ../state.bend as S
import ../step.bend as K
import ../amf/ngap.bend as N
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./lib/amf.bend as A
import ./lib/pfcp.bend as Pc
import ./lib/handover.bend as H
import ./vectors/capture-handover.bend as Capture

# The order of TS 38.413 §10 in a received NGAP message: what does not read is
# an abstract syntax error whatever the state, what reads is then held against
# it; a request whose procedure has a failure message gets that message when
# the request gives what it must hold, Error Indication otherwise.

def cause(c: G.Cause) -> B.Bytes():
  Ap.pack(G.Cause.write(c, 0n, []))

def abstract() -> G.Cause:
  N.Ngap.protocol(G.CauseProtocol.abstract_syntax_error_reject())

def state_cause() -> G.Cause:
  N.Ngap.protocol(G.CauseProtocol.message_not_compatible_with_receiver_state())

# The one message the step sends, to association a, is the PDU kind and code;
# the state is unchanged and no timer starts.
def answers(+st: S.State, +a: U32, +o: N.Step(), +kind: U32, +code: U32) -> Bool:
  Bool.and(H.unchanged(st, o), Bool.and(Nat.is_eq(List.length(&2, F.Action, A.sends(K.Kernel.frames(o))), 1n), Bool.and(Nat.is_eq(A.timer_starts(K.Kernel.frames(o)), 0n), H.is_pdu(H.sent_on(a, K.Kernel.frames(o)), kind, code))))

# With its cause as an IE, as Error Indication and most failures give it.
def answered(+st: S.State, +a: U32, +o: N.Step(), +kind: U32, +code: U32, c: G.Cause) -> Bool:
  Bool.and(answers(st, a, o, kind, code), B.bytes_eq(H.ie(15, H.sent_on(a, K.Kernel.frames(o))), cause(c)))

# Path Switch Request Failure, releasing session 1 with the cause.
def switch_failed(+st: S.State, +a: U32, +o: N.Step(), c: G.Cause) -> Bool:
  Bool.and(answers(st, a, o, 2, 25), B.bytes_eq(H.ie(69, H.sent_on(a, K.Kernel.frames(o))), Ap.pack(G.PDUSessionResourceReleasedListPSFail.write(N.Ngap.released_fail([1], c), 0n, []))))

# The step sends nothing at all and changes nothing.
def silent(+st: S.State, +o: N.Step()) -> Bool:
  Bool.and(H.unchanged(st, o), Nat.is_eq(List.length(&2, F.Action, A.sends(K.Kernel.frames(o))), 0n))

# The PDU with its first IE twice.
def doubled(ies: List<&2, Fr.Ie>) -> List<&2, Fr.Ie>:
  match ies:
    case Nil{}:
      []
    case ie <> more:
      +i : Fr.Ie = ie
      i <> i <> more

# The PDU with n more IEs that no release defines, each to be ignored.
def more_ies(n: Nat, ies: List<&2, Fr.Ie>) -> List<&2, Fr.Ie>:
  match n:
    case 0n:
      ies
    case 1n++p:
      Fr.Ie{U32.add(1000, U32.from_nat(p)), Fr.Criticality.ignore(), [0]} <> more_ies(p, ies)

def flooded(+n: Nat, +pdu: B.Bytes()) -> B.Bytes():
  H.rebuilt(pdu, ies => more_ies(n, ies), Fr.Pdu.read(pdu))

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +st : S.State = H.after(H.active(msgs), F.NgapAssocUp{3})
    +psr : B.Bytes() = H.hex(msgs, 51n)
    C.Check.report("a Path Switch Request from a gNB without NG Setup: Path Switch Request Failure, message not compatible with receiver state", switch_failed(st, 3, H.step(st, H.on(3, psr)), state_cause()))
    C.Check.report("one with no UE security capabilities, from it: Path Switch Request Failure, abstract syntax error, its syntax judged before the state", switch_failed(st, 3, H.step(st, H.on(3, H.without_ie(119, psr))), abstract()))
    C.Check.report("the same from a gNB with NG Setup", switch_failed(st, 2, H.step(st, H.on(2, H.without_ie(119, psr))), abstract()))
    C.Check.report("one with no source AMF-UE-NGAP-ID, which the failure must hold: Error Indication, abstract syntax error", answered(st, 2, H.step(st, H.on(2, H.without_ie(100, psr))), 0, 9, abstract()))
    +req : B.Bytes() = H.hex(msgs, 59n)
    +o_ps : N.Step() = H.step(H.active(msgs), H.on(2, psr))
    +st2 : S.State = H.after(H.after(K.Kernel.state(o_ps), Pc.pfcp_event(Pc.with_seq(H.hex(msgs, 53n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o_ps)))))), F.NgapAssocUp{3})
    C.Check.report("Handover Required with no target ID from the UE's owner: Handover Preparation Failure, abstract syntax error, no guard started", answered(st2, 2, H.step(st2, H.on(2, H.without_ie(105, req))), 2, 12, abstract()))
    C.Check.report("the same from a gNB that does not own the UE: Error Indication, abstract syntax error", answered(st2, 1, H.step(st2, H.on(1, H.without_ie(105, req))), 0, 9, abstract()))
    C.Check.report("Handover Required from a gNB without NG Setup, whose UE IDs name no UE of its own (§10.6): Error Indication", answered(st2, 3, H.step(st2, H.on(3, req)), 0, 9, state_cause()))
    +ul : B.Bytes() = H.hex(msgs, 16n)
    C.Check.report("Uplink NAS Transport from a gNB without NG Setup: Error Indication, message not compatible with receiver state", answered(st, 3, H.step(st, H.on(3, ul)), 0, 9, state_cause()))
    C.Check.report("one with no NAS-PDU: Error Indication, abstract syntax error", answered(st, 3, H.step(st, H.on(3, H.without_ie(38, ul))), 0, 9, abstract()))
    C.Check.report("NG Setup Request with no supported TA list: NG Setup Failure, abstract syntax error, nothing re-initialised", answered(st, 1, H.step(st, H.on(1, H.without_ie(102, H.hex(msgs, 8n)))), 2, 21, abstract()))
    C.Check.report("a Path Switch Request with 200 IEs no release defines beside its own: the UE switched, as without them", A.phase_is(K.Kernel.state(H.step(st, H.on(2, flooded(200n, psr)))), "switching"))
    C.Check.report("one with 40000 from a gNB without NG Setup: Error Indication, abstract syntax error, its IEs never compared one with another", answered(st, 3, H.step(st, H.on(3, flooded(40000n, psr))), 0, 9, abstract()))
    C.Check.report("one with an IE twice: Error Indication, abstract syntax error", answered(st, 2, H.step(st, H.on(2, H.rebuilt(psr, doubled, Fr.Pdu.read(psr)))), 0, 9, abstract()))
    C.Check.report("Handover Required with an IE twice from the UE's owner: Error Indication, abstract syntax error", answered(st2, 2, H.step(st2, H.on(2, H.rebuilt(req, doubled, Fr.Pdu.read(req)))), 0, 9, abstract()))
    C.Check.report("Handover Required with no target ID from a gNB without NG Setup: Error Indication, abstract syntax error", answered(st2, 3, H.step(st2, H.on(3, H.without_ie(105, req))), 0, 9, abstract()))
    +ind : B.Bytes() = H.sent_on(1, K.Kernel.frames(H.step(st, H.on(1, [1, 2, 3]))))
    C.Check.report("Error Indication, ours sent back to us: nothing sent (§10.5), or two nodes would go on for ever", Bool.and(H.is_pdu(ind, 0, 9), silent(st, H.step(st, H.on(1, ind)))))
    C.Check.report("the same from a gNB without NG Setup: nothing sent", silent(st, H.step(st, H.on(3, ind))))
    C.Check.report("Error Indication whose IEs do not decode: nothing sent", silent(st, H.step(st, H.on(1, Fr.Pdu.write(Fr.Pdu{0, 9, 1, [255, 255, 255]})))))
