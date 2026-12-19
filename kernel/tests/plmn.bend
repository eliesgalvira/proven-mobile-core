import Base
import ../bytes.bend as B
import ../plmn.bend as P
import ./lib/check.bend as C

# The captured PLMN 00 f1 10 (MCC 001, MNC 01) and a three-digit MNC, written;
# plmn.roundtrip reads each back.

def main() -> IO(Unit):
  do IO<Unit>:
    C.Check.report("mcc and mnc digits", Bool.and(C.Check.bytes_eq(P.Plmn.mcc(P.Plmn{0, 0, 1, 0, 1, 15}), [0, 0, 1]), C.Check.bytes_eq(P.Plmn.mnc(P.Plmn{0, 0, 1, 0, 1, 15}), [0, 1])))
    C.Check.report("write 00 f1 10", C.Check.bytes_eq(P.Plmn.write(P.Plmn{0, 0, 1, 0, 1, 15}, [9]), [0, 241, 16, 9]))
    C.Check.report("write 274 012, a three-digit MNC", C.Check.bytes_eq(P.Plmn.write(P.Plmn{2, 7, 4, 0, 1, 2}, []), [114, 36, 16]))
    C.Check.report("three-digit mnc digits", C.Check.bytes_eq(P.Plmn.mnc(P.Plmn{2, 7, 4, 0, 1, 2}), [0, 1, 2]))
    C.Check.report("a non-digit is Invalid", Result.is_fail(&2, &2, B.Err, B.ReadValue(P.Plmn), P.Plmn.read([170, 241, 16])))
    C.Check.report("two bytes are Short", Result.is_fail(&2, &2, B.Err, B.ReadValue(P.Plmn), P.Plmn.read([0, 241])))
