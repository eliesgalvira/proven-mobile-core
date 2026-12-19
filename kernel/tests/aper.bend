import Base
import ../bytes.bend as B
import ../aper.bend as A
import ./lib/check.bend as C

# X.691 encodings laid out by hand: the lengths, numbers, octets, strings and
# open types NGAP uses, what each primitive refuses, and values in fragments.
# The aper.*.roundtrip laws read back whatever a primitive writes, so what is
# checked here is the encoding itself.

def bits(bs: List<&2, U32>) -> A.Cur:
  A.Cur{0n, A.unpack(bs)}

def at(rem: Nat, bs: List<&2, Bool>) -> A.Cur:
  A.Cur{rem, bs}

def bits_eq(xs: List<&2, Bool>, ys: List<&2, Bool>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case Nil{} y <> yt:
      False{}
    case x <> xt Nil{}:
      False{}
    case x <> xt y <> yt:
      Bool.and(Bool.not(Bool.xor(x, y)), bits_eq(xt, yt))

def ends(+rem: Nat, +rest: List<&2, Bool>, c: A.Cur) -> Bool:
  match c:
    case A.Cur{r, bs}:
      Bool.and(Nat.is_eq(r, rem), bits_eq(bs, rest))

def u32_is(+v: U32, +rem: Nat, +rest: List<&2, Bool>, r: A.Rd(U32)) -> Bool:
  match r:
    case Fail{e}:
      False{}
    case Done{(x, c)}:
      Bool.and(U32.is_eq(x, v), ends(rem, rest, c))

def nat_is(+v: Nat, +rem: Nat, +rest: List<&2, Bool>, r: A.Rd(Nat)) -> Bool:
  match r:
    case Fail{e}:
      False{}
    case Done{(x, c)}:
      Bool.and(Nat.is_eq(x, v), ends(rem, rest, c))

def bytes_is(+v: List<&2, U32>, +rem: Nat, +rest: List<&2, Bool>, r: A.Rd(List<&2, U32>)) -> Bool:
  match r:
    case Fail{e}:
      False{}
    case Done{(x, c)}:
      Bool.and(B.bytes_eq(x, v), ends(rem, rest, c))

def bits_is(+v: List<&2, Bool>, +rem: Nat, +rest: List<&2, Bool>, r: A.Rd(List<&2, Bool>)) -> Bool:
  match r:
    case Fail{e}:
      False{}
    case Done{(x, c)}:
      Bool.and(bits_eq(x, v), ends(rem, rest, c))

def fails_u32(r: A.Rd(U32)) -> Bool:
  Result.is_fail(&2, &2, B.Err, Sigma<&2, &2, U32, _ => A.Cur>, r)

def fails_nat(r: A.Rd(Nat)) -> Bool:
  Result.is_fail(&2, &2, B.Err, Sigma<&2, &2, Nat, _ => A.Cur>, r)

def fails_bytes(r: A.Rd(List<&2, U32>)) -> Bool:
  Result.is_fail(&2, &2, B.Err, Sigma<&2, &2, List<&2, U32>, _ => A.Cur>, r)

def fails_unit(r: A.Rd(Unit)) -> Bool:
  Result.is_fail(&2, &2, B.Err, Sigma<&2, &2, Unit, _ => A.Cur>, r)

def fails_enum(r: A.Rd(A.Enum)) -> Bool:
  Result.is_fail(&2, &2, B.Err, Sigma<&2, &2, A.Enum, _ => A.Cur>, r)

def primitives() -> IO(Unit):
  do IO<Unit>:
    C.Check.report("a bit-field value above its range is Invalid", fails_u32(A.Int.read(3n, 4, at(0n, A.Int.write(3n, 5, 0n, [])))))
    C.Check.report("aligned octet writes five zero bits then 0x15", bits_eq(A.AInt.write(8n, 21, 5n, []), [False{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{}, False{}, True{}, False{}, True{}]))
    C.Check.report("two aligned octets 0x1234", u32_is(4660, 0n, [], A.AInt.read(16n, 65535, bits([18, 52]))))
    C.Check.report("non-zero padding is Invalid", fails_unit(A.Align.read(at(3n, [False{}, True{}, False{}, True{}]))))
    C.Check.report("length 5 is one octet", nat_is(5n, 0n, [], A.Len.read(bits([5]))))
    C.Check.report("length 258 is 0x81 0x02", nat_is(258n, 0n, [], A.Len.read(bits([129, 2]))))
    C.Check.report("length 5 written back", B.bytes_eq(A.pack(A.Len.write(5n, 0n, [])), [5]))
    C.Check.report("length 258 written back", B.bytes_eq(A.pack(A.Len.write(258n, 0n, [])), [129, 2]))
    C.Check.report("length 16383 is the largest unfragmented", nat_is(16383n, 0n, [], A.Len.read(bits([191, 255]))))
    C.Check.report("a fragment's header is no length of its own", fails_nat(A.Len.read(bits([193, 0, 0]))))
    C.Check.report("a two-octet length below 128 is Invalid", fails_nat(A.Len.read(bits([128, 5]))))
    C.Check.report("a small number of 64 or more is Unsupported", fails_u32(A.Small.read(at(0n, [True{}, False{}, False{}, False{}, False{}, False{}, False{}, False{}, True{}]))))
    C.Check.report("AMF-UE-NGAP-ID 1 is one octet after a 3-bit count", bytes_is([1], 0n, [], A.Big.read(3n, 4n, bits([0, 1]))))
    C.Check.report("AMF-UE-NGAP-ID 1 written back", B.bytes_eq(A.pack(A.Big.write(3n, [1], 0n, [])), [0, 1]))
    C.Check.report("a 40-bit value takes five octets", bytes_is([255, 1, 2, 3, 4], 0n, [], A.Big.read(3n, 4n, bits([128, 255, 1, 2, 3, 4]))))
    C.Check.report("a leading zero octet is not canonical", fails_bytes(A.Big.read(3n, 4n, bits([32, 0, 1]))))
    C.Check.report("six octets exceed AMF-UE-NGAP-ID", fails_bytes(A.Big.read(3n, 4n, bits([160, 1, 2, 3, 4, 5, 6]))))
    C.Check.report("a size above its bound is Invalid", fails_nat(A.Size.read(False{}, 4n, 22n, 10n, at(0n, [True{}, True{}, False{}, False{}]))))
    C.Check.report("a size writes its offset", bits_eq(A.Size.write(False{}, 4n, 22n, 32n, 0n, []), [True{}, False{}, True{}, False{}]))
    C.Check.report("too few bits for an octet is Short", fails_bytes(A.Octets.read(2n, at(0n, A.unpack([171])))))
    C.Check.report("an open type cuts its octets", bytes_is([1, 2, 3], 0n, A.unpack([9]), A.Open.read(bits([3, 1, 2, 3, 9]))))
    C.Check.report("an open type short of its length is Short", fails_bytes(A.Open.read(bits([4, 1, 2, 3]))))
    C.Check.report("an open type written back", B.bytes_eq(A.pack(A.Open.write([1, 2, 3], 0n, [])), [3, 1, 2, 3]))
    C.Check.report("a control character is not printable", fails_bytes(A.Str.read(False{}, 8n, 1n, 149n, at(1n, A.Str.write(False{}, 8n, 1n, [65, 7], 1n, [])))))
    C.Check.report("an enum index above the root is Invalid", fails_enum(A.Enum.read(2n, 2, False{}, at(0n, [True{}, True{}]))))

# Lengths from 16K on go in fragments (X.691 §11.9.3.8): an octet 0xC0 + m, m
# the largest of 1 to 4 that fits, then m x 16K items, then the rest with its
# own length, 0 where nothing is left. The streams are laid out by hand.
def octs(n: Nat, +v: U32) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+p:
      v <> octs(p, v)

def cat(xss: List<&2, List<&2, U32>>) -> List<&2, U32>:
  match xss:
    case Nil{}:
      []
    case xs <> more:
      List.append(&2, U32, xs, cat(more))

# The stream reads as the bit string of these octets and is what writes it.
def bitmap(+content: List<&2, U32>, +stream: List<&2, U32>) -> Bool:
  +v : List<&2, Bool> = A.unpack(content)
  Bool.and(bits_is(v, 0n, [], A.WBitStr.read(1n, 131071n, bits(stream))), B.bytes_eq(A.pack(A.UBitStr.write(v, 0n, [])), stream))

def opened(+content: List<&2, U32>, +stream: List<&2, U32>) -> Bool:
  Bool.and(bytes_is(content, 0n, [], A.Open.read(bits(stream))), B.bytes_eq(A.pack(A.Open.write(content, 0n, [])), stream))

def fails_bits(r: A.Rd(List<&2, Bool>)) -> Bool:
  Result.is_fail(&2, &2, B.Err, Sigma<&2, &2, List<&2, Bool>, _ => A.Cur>, r)

def fragments() -> IO(Unit):
  do IO<Unit>:
    +k2 : List<&2, U32> = octs(2048n, 165)
    +k8 : List<&2, U32> = octs(8192n, 90)
    +most : List<&2, Bool> = List.take(&2, Bool, A.unpack(k2), 16383n)
    C.Check.report("16383 bits: one length 0xBFFF, no fragment", Bool.and(bits_is(most, 1n, [True{}], A.WBitStr.read(1n, 131071n, at(0n, A.unpack(cat([[191, 255], k2]))))), B.bytes_eq(A.pack(A.UBitStr.write(most, 0n, [True{}])), cat([[191, 255], k2]))))
    C.Check.report("16384 bits: a fragment of 16K, then length 0", bitmap(k2, cat([[193], k2, [0]])))
    C.Check.report("16392 bits: a fragment of 16K, then length 8", bitmap(cat([k2, [7]]), cat([[193], k2, [8, 7]])))
    C.Check.report("32768 and 49160 bits: one fragment of 32K and 48K", Bool.and(bitmap(cat([k2, k2]), cat([[194], k2, k2, [0]])), bitmap(cat([k2, k2, k2, [9]]), cat([[195], k2, k2, k2, [8, 9]]))))
    C.Check.report("131072 bits, the longest UL PDCP SN18 receive status: two fragments of 64K, then length 0", bitmap(cat([k8, k8]), cat([[196], k8, [196], k8, [0]])))
    C.Check.report("131073 bits: longer than that bitmap may be", fails_bits(A.WBitStr.read(1n, 131071n, bits(cat([[196], k8, [196], k8, [1, 128]])))))
    C.Check.report("a fragment cut short fails", fails_bits(A.UBitStr.read(bits(cat([[194], k2])))))
    C.Check.report("two fragments of 16K where one of 32K fits are Invalid", fails_bits(A.UBitStr.read(bits(cat([[193], k2, [193], k2, [0]])))))
    C.Check.report("a fragment of none or of 80K is Invalid", Bool.and(fails_bits(A.UBitStr.read(bits(cat([[192], k2, [0]])))), fails_bits(A.UBitStr.read(bits(cat([[197], k8, k2, [0]]))))))

def opens() -> IO(Unit):
  do IO<Unit>:
    +k16 : List<&2, U32> = octs(16384n, 3)
    +cut : List<&2, U32> = octs(16383n, 3)
    C.Check.report("an open type of 16383 octets: one length 0xBFFF", opened(cut, cat([[191, 255], cut])))
    C.Check.report("one of 16384 octets: a fragment of 16K, then length 0", opened(k16, cat([[193], k16, [0]])))
    C.Check.report("one of 65541 octets: a fragment of 64K, then length 5", opened(cat([k16, k16, k16, k16, octs(5n, 4)]), cat([[196], k16, k16, k16, k16, [5, 4, 4, 4, 4, 4]])))

def main() -> IO(Unit):
  do IO<Unit>:
    primitives()
    fragments()
    opens()
