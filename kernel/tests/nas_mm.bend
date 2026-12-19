import Base
import ../bytes.bend as B
import ../nas/mm.bend as M
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./vectors/capture-vectors.bend as Capture

# Every plain 5GMM message of the capture decodes with the message type its
# name says; nas.mm.suffix and nas.mm.decode_valid make what decodes valid and
# its bytes' encoding. Then malformed messages fail.

def code_of_name(name: String) -> U32:
  match name:
    case "Registration request":
      65
    case "Registration accept":
      66
    case "Registration complete":
      67
    case "Authentication request":
      86
    case "Authentication response":
      87
    case "Security mode command":
      93
    case "Security mode complete":
      94
    case "Configuration update command":
      84
    case "UL NAS transport":
      103
    case "DL NAS transport":
      104
    case _:
      0

def check(+name: String, r: Result<&2, &2, B.Err, M.Mm>) -> IO(Unit):
  match r:
    case Fail{e}:
      C.Check.report(name ++ " decodes", False{})
    case Done{m}:
      C.Check.report(name ++ " decodes with message type " ++ U32.show(code_of_name(name)), U32.is_eq(M.Mm.Type.code(M.Mm.mt(m)), code_of_name(name)))

def message(+m: V.Vec) -> IO(Unit):
  check(V.Vec.text(V.Vec.field(m, "message")), M.Mm.read(V.Vec.bytes(V.Vec.field(m, "plaintext_hex"))))

def main() -> IO(Unit):
  do IO<Unit>:
    C.Check.each(~message, V.Vec.of("NAS-5GMM", V.Vec.items(V.Vec.field(Capture.data(), "messages"))))
    C.Check.report("a truncated Registration accept is rejected", Result.is_fail(&2, &2, B.Err, M.Mm, M.Mm.read([126, 0, 66, 1, 1, 119, 0, 11, 242, 0])))
    C.Check.report("a protected header is not a plain message", Result.is_fail(&2, &2, B.Err, M.Mm, M.Mm.read([126, 2, 0, 0, 0, 0, 1, 126, 0, 67])))
    C.Check.report("an unknown message type is Unsupported", Result.is_fail(&2, &2, B.Err, M.Mm, M.Mm.read([126, 0, 1])))
