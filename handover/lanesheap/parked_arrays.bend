# The program itself makes no array. It calls some short work beside a long call, which another lane takes; so the first lane parks. The long call has forks that make big arrays, and the first lane may take them.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G

def spin(n: Nat, x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      spin(p, G.next(x))

def element(r: Array<U32> & U32) -> U32:
  (_, x) = r
  x

# some work, then an array of 2^d numbers
def arr(+d: Nat, n: Nat, +x: U32) -> U32:
  element(Array.get(U32, Array.new(U32, d, x), spin(n, U32.and(x, 0))))

def many(k: Nat, +d: Nat, +a: Nat, +b: Nat, +c: Nat, +x: U32) -> U32:
  match k:
    case 0n:
      u v = spin(b, x) spin(c, x)
      G.mix(u, v)
    case 1n+p:
      u v = many(p, d, a, b, c, U32.inc(x)) arr(d, a, x)
      G.mix(u, v)

def whole(+k: Nat, +d: Nat, +a: Nat, +b: Nat, +c: Nat, +x: U32) -> U32:
  u v = spin(b, x) many(k, d, a, b, c, x)
  G.mix(u, v)

# m times, one after the other
def again(m: Nat, +k: Nat, +d: Nat, +a: Nat, +b: Nat, +c: Nat, +x: U32) -> U32:
  match m:
    case 0n:
      x
    case 1n+p:
      again(p, k, d, a, b, c, whole(k, d, a, b, c, x))

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{m, Con{k, Con{d, Con{a, Con{b, Con{c, _}}}}}}:
      S.u32_bytes(again(U32.to_nat(m), U32.to_nat(k), U32.to_nat(d), U32.to_nat(a), U32.to_nat(b), U32.to_nat(c), 5))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
