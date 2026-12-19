import Base
import ../../bytes.bend as B
import ./vec.bend as V

# Test harness: scripts/test-kernel.nu reads the PASS, FAIL and SKIP lines.

def Check.bytes_eq(xs: List<&2, U32>, ys: List<&2, U32>) -> Bool:
  B.bytes_eq(xs, ys)

def Check.report(name: String, ok: Bool) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("PASS " ++ name)
    case False{}:
      IO.print("FAIL " ++ name)

def Check.skip(reason: String) -> IO(Unit):
  IO.print("SKIP " ++ reason)

def Check.fails(-A: Data, r: B.Res(A)) -> Bool:
  Result.is_fail(&2, &2, B.Err, A, r)

def Check.all(~run: @+c:V.Vec -> IO(Unit), cases: List<&2, V.Vec>) -> IO(Unit):
  match cases:
    case Nil{}:
      IO.pure(Unit, Unit{})
    case +c <> more:
      IO.bind(Unit, Unit, run(c), u => Check.all(~run, more))

# The checks of every case of a vector file, and a FAIL when it has none: a
# file that lost its cases fails the test that reads it.
def Check.each(~run: @+c:V.Vec -> IO(Unit), cases: List<&2, V.Vec>) -> IO(Unit):
  match cases:
    case Nil{}:
      Check.report("the vectors hold a case", False{})
    case c <> more:
      Check.all(~run, c <> more)
