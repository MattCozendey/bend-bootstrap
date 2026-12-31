# Leaves of equal work, in one shape for each form of a fork. Each leaf also makes garbage that only it sees.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G

type Got is Data:
  Got{mix: U32, leaves: U32}

type Two is Data:
  Two{a: Got, b: Got}

# stands above one, so that both books of ../../../Pair/tests/gate.ts have their defs in the same order
def two() -> U32:
  2

# what a leaf counts as. ../../../Pair/tests/gate.ts makes a second book, where it is 2
def one() -> U32:
  1

def fill(n: Nat, +s: U32) -> List<&2, U32>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{s, fill(p, G.next(s))}

def fold(xs: List<&2, U32>, acc: U32) -> U32:
  match xs:
    case Nil{}:
      acc
    case Con{x, rest}:
      fold(rest, U32.add(U32.mul(acc, 31), x))

def leaf(n: Nat, i: U32) -> Got:
  Got{fold(fill(n, i), 0), one()}

def join(a: Got, b: Got) -> Got:
  match a b:
    case Got{x, m} Got{y, k}:
      Got{G.mix(x, y), U32.add(m, k)}

def join.pair(p: Got & Got) -> Got:
  match p:
    case (a, b):
      join(a, b)

def join.two(t: Two) -> Got:
  match t:
    case Two{a, b}:
      join(a, b)

# the parallel let, with 2^d leaves
def even(+d: Nat, +n: Nat, +i: U32) -> Got:
  match d:
    case 0n:
      leaf(n, i)
    case 1n+p:
      a b = even(p, n, U32.shl(i)) even(p, n, U32.inc(U32.shl(i)))
      join(a, b)

# one leaf on the left of each fork, with d + 1 leaves
def chain(+d: Nat, +n: Nat, +i: U32) -> Got:
  match d:
    case 0n:
      leaf(n, i)
    case 1n++p:
      a b = leaf(n, U32.add(i, U32.inc(U32.from_nat(p)))) chain(p, n, i)
      join(a, b)

def pair(+d: Nat, +n: Nat, +i: U32) -> Got:
  match d:
    case 0n:
      leaf(n, i)
    case 1n+p:
      join.pair((pair(p, n, U32.shl(i)), pair(p, n, U32.inc(U32.shl(i)))))

def constructor(+d: Nat, +n: Nat, +i: U32) -> Got:
  match d:
    case 0n:
      leaf(n, i)
    case 1n+p:
      join.two(Two{constructor(p, n, U32.shl(i)), constructor(p, n, U32.inc(U32.shl(i)))})

def argument(+d: Nat, +n: Nat, +i: U32) -> Got:
  match d:
    case 0n:
      leaf(n, i)
    case 1n+p:
      join(argument(p, n, U32.shl(i)), argument(p, n, U32.inc(U32.shl(i))))

# four calls in one let, with 4^d leaves
def four(+d: Nat, +n: Nat, +i: U32) -> Got:
  match d:
    case 0n:
      leaf(n, i)
    case 1n+p:
      +j = U32.shln(i, 2n)
      a b c e = four(p, n, j) four(p, n, U32.add(j, 1)) four(p, n, U32.add(j, two())) four(p, n, U32.add(j, 3))
      join(join(a, b), join(c, e))

def shape(s: Nat, d: Nat, n: Nat, i: U32) -> Got:
  match s:
    case 0n:
      even(d, n, i)
    case 1n:
      chain(d, n, i)
    case 2n:
      pair(d, n, i)
    case 3n:
      constructor(d, n, i)
    case 4n:
      argument(d, n, i)
    case _:
      four(d, n, i)

def show(g: Got) -> List<&2, Word(8n)>:
  match g:
    case Got{x, m}:
      List.append(&2, Word(8n), S.u32_bytes(x), S.u32_bytes(m))

# the shape, d, n and the seed
def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{s, Con{d, Con{n, Con{i, _}}}}:
      show(shape(U32.to_nat(s), U32.to_nat(d), U32.to_nat(n), i))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
