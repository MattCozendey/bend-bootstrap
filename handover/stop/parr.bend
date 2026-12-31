# The first lane parks after a call gave it a box with an array. The cell of the box is shown then, and lives while churn makes many arrays that nobody keeps: so the
# room of the first one is given away if a sweep does not see the word in the box. Input: d1 n1 d2 n2 m i.
# Scratch: put it in src/Targets/shared/tests/progs to compile it
import Base
import ../../../../Compiler/bench/shared.bend as S
import ./shared.bend as G
import ./work.bend as W
import ./arrays.bend as A

def got(g: W.Got) -> U32:
  match g:
    case W.Got{m, _}:
      m

type Box is Type:
  Box{a: Array<U32>}

def fills(n: Nat, a: Array<U32>, +x: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      fills(p, Array.set(U32, a, x, x), G.next(x))

def make(+x: U32) -> Box:
  Box{fills(3000n, Array.new(U32, 12n, x), x)}

def churn(n: Nat, +x: U32) -> U32:
  match n:
    case 0n:
      x
    case 1n+p:
      churn(p, G.mix(x, A.element(Array.get(U32, fills(20n, Array.new(U32, 12n, x), x), x))))

def sum(n: Nat, r: Array<U32> & U32, +x: U32, s: U32) -> U32:
  match n:
    case 0n:
      G.mix(s, A.element(r))
    case 1n+p:
      (a, y) = r
      sum(p, Array.get(U32, a, x), G.next(x), G.mix(s, y))

def last(b: Box, u: U32) -> U32:
  match b:
    case Box{a}:
      sum(3000n, Array.get(U32, a, 7), 7, u)

# it calls itself, so that nobody puts its code in place of the call: then W.even is the call beside, and not churn
def join(n: Nat, m: Nat, b: Box, u: U32) -> U32:
  match n:
    case 0n:
      last(b, churn(m, u))
    case 1n+p:
      join(p, m, b, G.next(u))

def first(+d: Nat, +n: Nat, +i: U32) -> Box:
  make(got(W.even(d, n, i)))

def second(+d: Nat, +n: Nat, +i: U32) -> U32:
  got(W.even(d, n, i))

def both(+d: Nat, +n: Nat, +e: Nat, +k: Nat, +m: Nat, +i: U32) -> U32:
  b u = first(d, n, i) second(e, k, i)
  join(d, m, b, u)

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{d, Con{n, Con{e, Con{k, Con{m, Con{i, _}}}}}}:
      S.u32_bytes(both(U32.to_nat(d), U32.to_nat(n), U32.to_nat(e), U32.to_nat(k), U32.to_nat(m), i))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
