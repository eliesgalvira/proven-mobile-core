import Base
import ../crypto/aes.bend as A
import ./lib/check.bend as C
import ./lib/vec.bend as V
import ./vectors/spec-fips197.bend as Fips197

# FIPS 197 Appendix B and C.1: AES-128 block encryption.

def case_(+c: V.Vec) -> IO(Unit):
  C.Check.report("FIPS 197 " ++ V.Vec.text(V.Vec.field(c, "section")), C.Check.bytes_eq(A.aes128(V.Vec.bytes(V.Vec.field(c, "key")), V.Vec.bytes(V.Vec.field(c, "plaintext"))), V.Vec.bytes(V.Vec.field(c, "ciphertext"))))

def main() -> IO(Unit):
  C.Check.each(~case_, V.Vec.items(V.Vec.field(Fips197.data(), "cases")))
