import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G

type Rows is Data:
  End{}
  Row{a: U32, b: U32, c: U32, d: U32, e: U32, f: U32, g: U32, h: U32, i: U32, j: U32, k: U32, l: U32, rest: Rows}

def spin(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      spin(p, G.next(x))

def fold(r: Rows, acc: U32) -> U32:
  match r:
    case End{}:
      acc
    case Row{a, b, c, d, e, f, g, h, i, j, k, l, rest}:
      fold(rest, G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(G.mix(acc, a), b), c), d), e), f), g), h), i), j), k), l))

def one(+x: U32, r: Rows) -> Rows:
  Row{x, x, x, x, x, x, x, x, x, x, x, x, r}

def grow(n: Nat, +x: U32, r: Rows) -> Rows:
  match n:
    case 0n:
      r
    case 1n+p:
      grow(p, G.next(x), one(x, r))

# forks one in the other, and the memory grows under the last one
def nest(k: Nat, +w: Nat, +n: Nat, +x: U32, r: Rows) -> U32:
  match k:
    case 0n:
      fold(grow(n, x, r), 0)
    case 1n+p:
      a b = nest(p, w, n, spin(w, x), r) spin(w, x)
      G.mix(a, b)

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{k, Con{w, Con{m, Con{n, Con{x, _}}}}}:
      S.u32_bytes(nest(U32.to_nat(k), U32.to_nat(w), U32.to_nat(n), x, grow(U32.to_nat(m), x, End{})))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
