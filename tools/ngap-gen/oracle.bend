import Base
import ../../kernel/bytes.bend as B
import ../../kernel/aper.bend as Ap
import ../../kernel/ngap/frame.bend as F
import ../../kernel/ngap/gen/show.bend as S
import ../../kernel/tests/lib/vec.bend as V
import ../../kernel/tests/lib/ngap_vectors.bend as N
import ../../kernel/ngap/gen/types.bend as G
import ../../kernel/amf/ngap.bend as Ng
import ../../kernel/amf/handover.bend as Ho
import ../../kernel/state.bend as St
import ../../kernel/tests/lib/amf.bend as A

# Prints one line per NGAP message of the vectors, in order: the message
# name, then the normal form of our decoding (PDU kind/code/criticality and
# the message value), for tools/ngap-gen/oracle.py to compare with pycrate.
# Then the same for messages no vector holds, built by the kernel and the
# tests, each name followed by the message in hex.

def message(r: Maybe<&2, String>) -> String:
  match r:
    case None{}:
      "?"
    case Some{s}:
      s

def pdu(r: Result<&2, &2, B.Err, F.Pdu>) -> String:
  match r:
    case Fail{e}:
      "!"
    case Done{p}:
      match p:
        case F.Pdu{+kind, +code, crit, value}:
          S.Dec(kind) ++ "/" ++ S.Dec(code) ++ "/" ++ S.Dec(crit) ++ "/" ++ message(S.Message.show(U32.to_nat(kind), U32.to_nat(code), value))

def one(+m: V.Vec, protocol: String) -> IO(Unit):
  match protocol:
    case "NGAP":
      IO.print(V.Vec.text(V.Vec.field(m, "message")) ++ ": " ++ pdu(F.Pdu.read(V.Vec.bytes(V.Vec.field(m, "hex")))))
    case _:
      IO.pure(Unit, Unit{})

def run(msgs: List<&2, V.Vec>) -> IO(Unit):
  match msgs:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case +m <> rest:
      do IO<Unit>:
        one(m, V.Vec.text(V.Vec.field(m, "protocol")))
        run(rest)

def built(name: String, +bytes: B.Bytes()) -> IO(Unit):
  IO.print(name ++ " " ++ S.Hex.bytes(bytes) ++ ": " ++ pdu(F.Pdu.read(bytes)))

# A Handover Command for an acknowledgement that admitted session 1 and failed
# two: session 2 with radio-resources-not-available, session 3 with a transfer
# that does not read.
def command() -> B.Bytes():
  Ho.Ho.command(1, [1], [St.Tunnel{1, 3, [10, 33, 0, 30]}], Ho.Ho.refused(Some{[G.PDUSessionResourceFailedToSetupItemHOAck{2, [0, 176], None{}}, G.PDUSessionResourceFailedToSetupItemHOAck{3, [255], None{}}]}), [0, 0, 17])

# n bits, set and clear by turns.
def bitmap(n: Nat, +b: Bool) -> Ap.Bits():
  match n:
    case 0n:
      []
    case 1n+p:
      b <> bitmap(p, Bool.not(b))

# An Uplink RAN Status Transfer whose DRB has a UL PDCP SN18 receive status of
# n bits, a BIT STRING (SIZE(1..131072)): 16383 bits go under one length, and
# 16384 and 131072, the longest, in fragments (X.691 §11.9.3.8).
def status(n: Nat) -> B.Bytes():
  Ng.Ngap.pdu(F.Pdu.initiating(), G.Proc.UplinkRANStatusTransfer(), F.Criticality.ignore(), List.append(&2, F.Ie, Ho.Ho.ids(1, [1], F.Criticality.reject()), [Ng.Ngap.ie(G.Id.RANStatusTransfer_TransparentContainer(), F.Criticality.reject(), G.RANStatusTransfer_TransparentContainer.write(G.RANStatusTransfer_TransparentContainer{[G.DRBsSubjectToStatusTransferItem{Ap.IRoot{1}, G.DRBStatusUL_dRBStatusUL18{G.DRBStatusUL18{G.COUNTValueForPDCP_SN18{[1], 2, None{}}, Some{bitmap(n, True{})}, None{}}}, G.DRBStatusDL_dRBStatusDL18{G.DRBStatusDL18{G.COUNTValueForPDCP_SN18{[3], 4, None{}}, None{}}}, None{}}], None{}}, 0n, []))]))

def main() -> IO(Unit):
  do IO<Unit>:
    run(N.Ngap.vectors())
    built("PDUSessionResourceReleaseCommand", Ng.Ngap.pdu_release(1, [1], 1, [126, 0, 104, 1, 0, 5, 46, 1, 0, 211, 26, 18, 1], Ng.Ngap.misc(G.CauseMisc.unspecified())))
    built("PDUSessionResourceReleaseResponse", A.pdu_release_response([1], [1], 1))
    built("HandoverCommand", command())
    built("UplinkRANStatusTransfer", status(16383n))
    built("UplinkRANStatusTransfer", status(16384n))
    built("UplinkRANStatusTransfer", status(131072n))
