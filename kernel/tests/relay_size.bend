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
import ./vectors/hand-ngap-handover.bend as Hand

# The edge takes an Actions frame of at most 262144 octets and exits on a
# longer one, so what the kernel relays from one gNB to another must fit in
# one, whatever the gNB sends: the three relays of the N2 handover and the causes
# passed on, at the largest message an NgapData event holds, 262101
# octets.

def octets(+bs: B.Bytes()) -> Nat:
  List.length(&2, U32, bs)

def fill(n: Nat) -> B.Bytes():
  match n:
    case 0n:
      []
    case 1n+p:
      65 <> fill(p)

def body(+o: N.Step()) -> Nat:
  octets(F.Actions.write(F.Actions.make(K.Kernel.frames(o)), []))

# What is filled in a PDU: an IE that is an octet string, a RAN status whose
# DRB status is an extension this release does not know, or such a cause.
type Big is Data:
  Box{id: U32, pdu: B.Bytes()}
  Status{pdu: B.Bytes()}
  Cause{pdu: B.Bytes()}

def Big.make(b: Big, n: Nat) -> B.Bytes():
  match b:
    case Box{id, pdu}:
      H.with_ie(id, Ap.Open.write(fill(n), 0n, []), pdu)
    case Status{pdu}:
      H.with_ie(G.Id.RANStatusTransfer_TransparentContainer(), G.RANStatusTransfer_TransparentContainer.write(G.RANStatusTransfer_TransparentContainer{[G.DRBsSubjectToStatusTransferItem{Ap.IRoot{1}, G.DRBStatusUL_choice_Extensions{Fr.Ie{1, 1, fill(n)}}, G.DRBStatusDL_choice_Extensions{Fr.Ie{1, 1, [0]}}, None{}}], None{}}, 0n, []), pdu)
    case Cause{pdu}:
      H.with_ie(15, G.Cause.write(G.Cause_choice_Extensions{Fr.Ie{1, 1, fill(n)}}, 0n, []), pdu)

# Filled to 262101 octets: those around the filling are as many for any filling
# from 245760 octets on.
def Big.largest(+b: Big) -> B.Bytes():
  Big.make(b, Nat.sub(262101n, Nat.sub(octets(Big.make(b, 250000n)), 250000n)))

def sized(+name: String, +st: S.State, +a: U32, +big: Big, good: N.Step() -> Bool) -> IO(Unit):
  +pdu : B.Bytes() = Big.largest(big)
  +o : N.Step() = H.step(st, H.on(a, pdu))
  C.Check.report(name ++ ": " ++ Nat.show(octets(pdu)) ++ " octets in, an Actions frame of " ++ Nat.show(body(o)) ++ " out", Bool.and(Nat.is_eq(octets(pdu), 262101n), Bool.and(Nat.is_le(body(o), 262144n), good(o))))

def ours(+pdu: B.Bytes()) -> B.Bytes():
  H.with_ie(10, G.AMF_UE_NGAP_ID.write([1], 0n, []), pdu)

def main() -> IO(Unit):
  do IO<Unit>:
    +msgs : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Capture.data(), "messages"))
    +hands : List<&2, V.Vec> = V.Vec.items(V.Vec.field(Hand.data(), "messages"))
    +o_ps : N.Step() = H.step(H.active(msgs), H.on(2, H.hex(msgs, 51n)))
    +st : S.State = H.after(K.Kernel.state(o_ps), Pc.pfcp_event(Pc.with_seq(H.hex(msgs, 53n), Pc.pfcp_seq(Pc.first_pfcp(K.Kernel.frames(o_ps))))))
    +req : B.Bytes() = H.hex(msgs, 59n)
    sized("Handover Required with the largest container", st, 2, Box{101, req}, +o => Bool.and(H.is_pdu(H.sent_on(2, K.Kernel.frames(o)), 2, 12), H.unchanged(st, o)))
    sized("with the largest cause", st, 2, Cause{req}, +o => True{})
    +st1 : S.State = H.after(st, H.on(2, req))
    +ack : B.Bytes() = ours(H.hex(msgs, 61n))
    sized("Handover Request Acknowledge with the largest container", st1, 1, Box{106, ack}, +o => A.phase_is(K.Kernel.state(o), "handover"))
    sized("Handover Failure with the largest cause", st1, 1, Cause{H.hand("HandoverFailure", hands)}, +o => Bool.and(H.is_pdu(H.sent_on(2, K.Kernel.frames(o)), 2, 12), A.phase_is(K.Kernel.state(o), "registered")))
    sized("UE Context Release Request with the largest cause, its UE in handover", st1, 2, Cause{A.release_request(H.ran_of(A.ue1(st)))}, +o => Bool.and(H.is_pdu(H.sent_on(2, K.Kernel.frames(o)), 0, 41), H.is_pdu(H.sent_on(1, K.Kernel.frames(o)), 0, 41)))
    +st2 : S.State = H.after(st1, H.on(1, H.hand("HandoverRequestAcknowledge", hands)))
    sized("Uplink RAN Status Transfer with the largest container", st2, 2, Status{H.hand("UplinkRANStatusTransfer", hands)}, +o => H.unchanged(st2, o))
