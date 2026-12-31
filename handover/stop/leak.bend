# The first lane gets a short call and offers a long one. Who takes that offers d calls that make an array of more than one page. The first lane, whose own place is parked, takes them, and each of
# these asked for 128 pages of arrays before the lane gave up (lanesheap). Input: d n i, and k: the program's own arrays of 2^14 values at the end. Scratch: put it in src/Targets/shared/tests/progs to compile it
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G
import ./work.bend as W
import ./arrays.bend as A

def got(g: W.Got) -> U32:
  match g:
    case W.Got{m, _}:
      m

def fills(n: Nat, a: Array<U32>, +x: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      fills(p, Array.set(U32, a, x, x), G.next(x))

def large(+x: U32) -> U32:
  A.element(Array.get(U32, fills(30n, Array.new(U32, 14n, x), x), x))

# d calls with an array are beside the long work at the end
def comb(d: Nat, +n: Nat, +i: U32) -> U32:
  match d:
    case 0n:
      got(W.leaf(n, i))
    case 1n+p:
      +q = p
      a b = comb(q, n, U32.inc(i)) large(i)
      G.mix(a, b)

def short(+n: Nat, +i: U32) -> U32:
  got(W.leaf(n, i))

def tree(+d: Nat, +n: Nat, +i: U32) -> U32:
  a b = short(U32.to_nat(1500), i) comb(d, n, i)
  G.mix(a, b)

def keep(k: Nat, x: U32) -> U32:
  match k:
    case 0n:
      x
    case 1n+p:
      keep(p, large(x))

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{d, Con{n, Con{i, Con{k, _}}}}:
      S.u32_bytes(keep(U32.to_nat(k), tree(U32.to_nat(d), U32.to_nat(n), i)))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
