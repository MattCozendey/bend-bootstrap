# Much data that survives. Each round makes the whole tree again, turned around, so that each cell of the last tree
# comes from one of each round before.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G

# a leaf has 8 numbers, so that a round makes much memory in few steps
type Tree is Data:
  Leaf{a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32}
  Node{l: Tree, r: Tree}

def leaf(+a: U32) -> Tree:
  +b = G.next(a)
  +c = G.next(b)
  +d = G.next(c)
  +e = G.next(d)
  +f = G.next(e)
  +g = G.next(f)
  Leaf{a, b, c, d, e, f, g, G.next(g)}

def build(+d: Nat, +i: U32) -> Tree:
  match d:
    case 0n:
      leaf(i)
    case 1n+p:
      a b = build(p, U32.shl(i)) build(p, U32.inc(U32.shl(i)))
      Node{a, b}

def turn(t: Tree) -> Tree:
  match t:
    case Leaf{a, b, c, d, e, f, g, h}:
      Leaf{b, c, d, e, f, g, h, U32.inc(a)}
    case Node{l, r}:
      a b = turn(r) turn(l)
      Node{a, b}

def rounds(n: Nat, t: Tree) -> Tree:
  match n:
    case 0n:
      t
    case 1n+p:
      rounds(p, turn(t))

def fold(t: Tree) -> U32:
  match t:
    case Leaf{a, b, c, d, e, f, g, h}:
      G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(a, b), c), d), e), f), g), h)
    case Node{l, r}:
      a b = fold(l) fold(r)
      G.mix(a, b)

# the depth, the rounds and the seed
def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{d, Con{n, Con{i, _}}}:
      S.u32_bytes(fold(rounds(U32.to_nat(n), build(U32.to_nat(d), i))))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
