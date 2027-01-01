# Arrays beside shared work: one lane keeps what another one made, while new arrays make the first one free old ones.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G
import ./keep.bend as K

type Kept is Type:
  Kept{a: Array<U32>, n: U32}

type Held is Data:
  Held{t: K.Tree, n: U32}

# they pass on what they get, and do not look at it. The steps keep them calls of their own
def give(n: Nat, a: Array<U32>, x: U32) -> Kept:
  match n:
    case 0n:
      Kept{a, x}
    case 1n+p:
      give(p, a, G.next(x))

def hand(n: Nat, t: K.Tree, x: U32) -> Held:
  match n:
    case 0n:
      Held{t, x}
    case 1n+p:
      hand(p, t, G.next(x))

# work without memory
def spin(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      spin(p, G.next(x))

def element(r: Array<U32> & U32) -> U32:
  (_, x) = r
  x

# each round makes an array of 2^16 numbers, reads one, and makes a tree that fills much of the nursery
def churn(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      churn(p, G.mix(element(Array.get(U32, Array.new(U32, 16n, x), x)), K.fold(K.build(12n, x))))

def read(+x: U32, k: Kept) -> U32:
  match k:
    case Kept{a, n}:
      G.mix(G.mix(x, n), element(Array.get(U32, a, x)))

def look(+x: U32, k: Held) -> U32:
  match k:
    case Held{t, n}:
      G.mix(G.mix(x, n), K.fold(t))

# the array is there before the call that keeps it is shared; it is read after others were freed
def kept(a: Array<U32>, n: Nat, m: Nat, s: Nat, +i: U32) -> U32:
  x k = spin(n, i) give(s, a, i)
  read(churn(m, x), k)

# the call is shared first, and the first array comes while its result waits
def held(t: K.Tree, n: Nat, m: Nat, s: Nat, +i: U32) -> U32:
  x k = churn(m, spin(n, i)) hand(s, t, i)
  look(x, k)

def run(is_kept: Bool, n: Nat, m: Nat, s: Nat, +i: U32) -> U32:
  match is_kept:
    case True{}:
      kept(Array.new(U32, 12n, i), n, m, s, i)
    case False{}:
      held(K.build(8n, i), n, m, s, i)

# which of the two (0: kept), how long the first work is, how many arrays, how
# long the second work is, and the seed
def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{w, Con{n, Con{m, Con{s, Con{i, _}}}}}:
      S.u32_bytes(run(U32.is_eq(w, 0), U32.to_nat(n), U32.to_nat(m), U32.to_nat(s), i))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
