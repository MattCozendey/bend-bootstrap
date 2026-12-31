# The first array comes from work beside the program, which has none itself and waits.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G
import ./keep.bend as K

type Kept is Type:
  Kept{a: Array<U32>, n: U32}

def spin(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      spin(p, G.next(x))

def element(r: Array<U32> & U32) -> U32:
  (_, x) = r
  x

# arrays of 2^12 numbers, a changed one, and a tree beside them
def churn(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      churn(p, G.mix(element(Array.get(U32, Array.new(U32, 14n, x), x)), K.fold(K.build(7n, x))))

def late(d: Nat, +n: Nat, +m: Nat, +i: U32) -> U32:
  match d:
    case 0n:
      churn(m, spin(n, i))
    case 1n++p:
      a b = late(p, n, m, U32.shl(i)) late(p, n, m, U32.inc(U32.shl(i)))
      G.mix(a, b)

def plain(d: Nat, +n: Nat, +i: U32) -> U32:
  match d:
    case 0n:
      K.fold(K.build(5n, spin(n, i)))
    case 1n++p:
      a b = plain(p, n, U32.shl(i)) plain(p, n, U32.inc(U32.shl(i)))
      G.mix(a, b)

def make(n: Nat, +i: U32) -> Kept:
  Kept{Array.new(U32, 14n, spin(n, i)), i}

def join(k: Kept, l: Kept) -> Kept:
  match k l:
    case Kept{a, n} Kept{b, m}:
      Kept{b, G.mix(G.mix(n, m), element(Array.get(U32, a, 5)))}

# the arrays go up as values
def up(d: Nat, +n: Nat, +i: U32) -> Kept:
  match d:
    case 0n:
      make(n, i)
    case 1n++p:
      a b = up(p, n, U32.shl(i)) up(p, n, U32.inc(U32.shl(i)))
      join(a, b)

def read(k: Kept) -> U32:
  match k:
    case Kept{a, n}:
      G.mix(n, element(Array.get(U32, a, 3)))

def run(w: Nat, +d: Nat, +n: Nat, +m: Nat, +s: Nat, +i: U32) -> U32:
  match w:
    case 0n:
      a b = plain(0n, s, i) late(d, n, m, U32.inc(i))
      G.mix(a, b)
    case 1n:
      a b = late(d, n, m, U32.inc(i)) plain(0n, s, i)
      G.mix(a, b)
    case 2n:
      a b = plain(d, s, i) late(d, n, m, U32.inc(i))
      G.mix(a, b)
    case 3n:
      a b = plain(d, s, i) up(d, n, U32.inc(i))
      G.mix(a, read(b))
    case _:
      a b = up(d, n, U32.inc(i)) plain(d, s, i)
      G.mix(read(a), b)

# the shape, the depth, steps before an array, how many arrays, the steps of the program itself, the seed
def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{w, Con{d, Con{n, Con{m, Con{s, Con{i, _}}}}}}:
      S.u32_bytes(run(U32.to_nat(w), U32.to_nat(d), U32.to_nat(n), U32.to_nat(m), U32.to_nat(s), i))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
