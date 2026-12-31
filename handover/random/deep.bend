import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G

def spin(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      spin(p, G.next(x))

# a fork at each level; the first child goes down. Under each second child are m forks more
def side(m: Nat, +w: Nat, +x: U32) -> U32:
  match m:
    case 0n:
      spin(w, x)
    case 1n+p:
      a b = spin(w, x) side(p, w, U32.inc(x))
      G.mix(a, b)

def deep(d: Nat, +m: Nat, +w: Nat, +x: U32) -> U32:
  match d:
    case 0n:
      spin(w, x)
    case 1n+p:
      a b = deep(p, m, w, G.next(x)) side(m, w, x)
      G.mix(a, b)

def rounds(r: Nat, +d: Nat, +m: Nat, +w: Nat, +x: U32) -> U32:
  match r:
    case 0n:
      x
    case 1n+p:
      rounds(p, d, m, w, deep(d, m, w, x))

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{r, Con{d, Con{m, Con{w, Con{x, _}}}}}:
      S.u32_bytes(rounds(U32.to_nat(r), U32.to_nat(d), U32.to_nat(m), U32.to_nat(w), x))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
