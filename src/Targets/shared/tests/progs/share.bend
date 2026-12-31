# One value that calls get again and again.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G

type Tree is Data:
  Leaf{v: U32}
  Node{l: Tree, r: Tree}

# both sides are one value, so n of them hold 2^n paths
type Twin is Data:
  End{}
  Twin{k: U32, l: Twin, r: Twin}

def build(+d: Nat, +i: U32) -> Tree:
  match d:
    case 0n:
      Leaf{i}
    case 1n+p:
      Node{build(p, U32.shl(i)), build(p, U32.inc(U32.shl(i)))}

# n steps that make no value
def stir(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      stir(p, G.next(x))

# the leaf that the bits of i lead to, the low one first: 0 is left. b: whether the bit for this node is 0
def look.go(t: Tree, b: Bool, +i: U32) -> U32:
  match t b:
    case Leaf{v} _:
      v
    case Node{l, _} True{}:
      look.go(l, U32.is_even(i), U32.shr(i))
    case Node{_, r} False{}:
      look.go(r, U32.is_even(i), U32.shr(i))

def look(n: Nat, t: Tree, +i: U32) -> U32:
  stir(n, look.go(t, U32.is_even(i), U32.shr(i)))

def write(t: Tree, b: Bool, +i: U32, v: U32) -> Tree:
  match t b:
    case Leaf{_} _:
      Leaf{v}
    case Node{l, r} True{}:
      Node{write(l, U32.is_even(i), U32.shr(i), v), r}
    case Node{l, r} False{}:
      Node{l, write(r, U32.is_even(i), U32.shr(i), v)}

def fold(t: Tree) -> U32:
  match t:
    case Leaf{v}:
      v
    case Node{l, r}:
      G.mix(fold(l), fold(r))

# each round reads two leaves in two calls, and writes one. The result has all leaves
def rounds(r: Nat, +n: Nat, +t: Tree, +s: U32) -> U32:
  match r:
    case 0n:
      fold(t)
    case 1n+p:
      +i = G.next(s)
      +j = G.next(i)
      +k = G.next(j)
      a b = look(n, t, U32.shrn(i, 16n)) look(n, t, U32.shrn(j, 16n))
      rounds(p, n, write(t, U32.is_even(U32.shrn(k, 16n)), U32.shrn(k, 17n), U32.add(a, b)), k)

def grow(n: Nat, +s: U32, +t: Twin) -> Twin:
  match n:
    case 0n:
      t
    case 1n+p:
      grow(p, G.next(s), Twin{s, t, t})

# the numbers on the path of the bits of i, the low one first, with its turns
def path(t: Twin, b: Bool, +i: U32, acc: U32) -> U32:
  match t b:
    case End{} _:
      acc
    case Twin{k, l, _} True{}:
      path(l, U32.is_even(i), U32.shr(i), G.mix(acc, k))
    case Twin{k, _, r} False{}:
      path(r, U32.is_even(i), U32.shr(i), U32.inc(G.mix(acc, k)))

def walk(n: Nat, t: Twin, +i: U32) -> U32:
  stir(n, path(t, U32.is_even(i), U32.shr(i), 0))

# both calls get the value
def given(+n: Nat, +t: Twin, +s: U32) -> U32:
  a b = walk(n, t, s) walk(n, t, G.next(s))
  G.mix(a, b)

# the right call makes the value
def taken(n: Nat, +d: Nat, +s: U32) -> U32:
  a t = stir(n, s) grow(d, s, End{})
  G.mix(a, walk(0n, t, s))

def mode(m: Nat, +d: Nat, r: Nat, n: Nat, +s: U32) -> U32:
  match m:
    case 0n:
      rounds(r, n, build(d, s), s)
    case 1n:
      given(n, grow(d, s, End{}), s)
    case _:
      taken(n, d, s)

# the mode, the depth, the rounds, the steps for each call and the seed
def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{m, Con{d, Con{r, Con{n, Con{s, _}}}}}:
      S.u32_bytes(mode(U32.to_nat(m), U32.to_nat(d), U32.to_nat(r), U32.to_nat(n), s))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
