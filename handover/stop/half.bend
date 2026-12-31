# A frame whose block has a call beside on one branch only, and uses its value on the other one (lanesflow, lanes_flags.bend). Input: c d n i.
# Scratch: put it in src/Targets/shared/tests/progs to compile it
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

def join(n: Nat, a: U32, b: U32) -> U32:
  match n:
    case 0n:
      G.mix(a, b)
    case 1n+p:
      join(p, G.next(a), b)

def half(c: Bool, +d: Nat, +n: Nat, +x: U32) -> U32:
  match c:
    case True{}:
      join(d, long(d, n, 5), x)
    case False{}:
      U32.add(x, x)

# many of them, each one waits for a long call
def many(k: Nat, +c: Bool, +d: Nat, +n: Nat, +i: U32) -> U32:
  match k:
    case 0n:
      i
    case 1n+p:
      many(p, c, d, n, half(c, d, n, long(d, n, i)))

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{c, Con{d, Con{n, Con{i, _}}}}:
      S.u32_bytes(many(6n, U32.is_eq(c, 1), U32.to_nat(d), U32.to_nat(n), i))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
