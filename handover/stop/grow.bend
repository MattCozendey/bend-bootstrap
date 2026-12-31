# The first lane keeps much new data in one long dispatch, with forks in between (the case of spirv, need_case.bend): each round makes m cells that stay, then two calls beside each other.
# Input: k rounds, m, d n of the calls, and how many rounds of grow come first. Scratch: put it in src/Targets/shared/tests/progs to compile it
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G
import ./work.bend as W

def got(g: W.Got) -> U32:
  match g:
    case W.Got{m, _}:
      m

def long(+d: Nat, +n: Nat, +i: U32) -> U32:
  got(W.even(d, n, i))

# n more cells before xs, one after the other
def more(n: Nat, +s: U32, xs: List<&2, U32>) -> List<&2, U32>:
  match n:
    case 0n:
      xs
    case 1n+p:
      more(p, G.next(s), Con{s, xs})

def grow(k: Nat, +m: Nat, +d: Nat, +n: Nat, +i: U32, xs: List<&2, U32>) -> U32:
  match k:
    case 0n:
      W.fold(xs, i)
    case 1n+p:
      +j = G.mix(long(d, n, i), long(d, n, U32.inc(i)))
      grow(p, m, d, n, j, more(m, j, xs))

# the forks stay on the stack while the cells come
def under(k: Nat, +m: Nat, +d: Nat, +n: Nat, +i: U32, xs: List<&2, U32>) -> U32:
  match k:
    case 0n:
      W.fold(xs, i)
    case 1n+p:
      G.mix(under(p, m, d, n, U32.inc(i), more(m, i, xs)), long(d, n, i))

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{k, Con{m, Con{d, Con{n, Con{g, _}}}}}:
      +kn = U32.to_nat(k)
      +mn = U32.to_nat(m)
      +dn = U32.to_nat(d)
      +nn = U32.to_nat(n)
      S.u32_bytes(U32.add(grow(U32.to_nat(g), mn, dn, nn, 7, Nil{}), under(kn, mn, dn, nn, 9, Nil{})))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
