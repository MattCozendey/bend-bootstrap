# The program that goes back to a checkpoint while there are arrays: calls beside each other, then arrays, then a long list that lives. Input: 5 400 5000 150000 7.
# Scratch: put it in src/Targets/shared/tests/progs to compile it. One lane needs 145 pages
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

# the array lives over a long list, whose cells all live at once
def after(big: Nat, a: Array<U32>, +x: U32) -> U32:
  G.mix(W.fold(W.fill(big, x), x), A.element(Array.get(U32, a, x)))

def late(m: Nat, big: Nat, +x: U32) -> U32:
  after(big, fills(m, Array.new(U32, 12n, x), x), x)

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{d, Con{n, Con{m, Con{big, Con{i, _}}}}}:
      S.u32_bytes(late(U32.to_nat(m), U32.to_nat(big), got(W.even(U32.to_nat(d), U32.to_nat(n), i))))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
