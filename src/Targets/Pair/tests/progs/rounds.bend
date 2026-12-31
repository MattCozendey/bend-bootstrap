# Rounds of two independent calls. After each round the user gets the mix of both, and the next round depends on the response.
# The input: how many rounds, and then the depth, the size and the seed of the calls (work.bend). split.bend is the same
# program for a pair.
import Base
import ../../../../Compiler/bench/shared.bend as S
import ../../../shared/tests/progs/shared.bend as G
import ../../../shared/tests/progs/work.bend as W

# What a turn of a session stops at: a request and how it goes on, or a list of bytes, which is the result. gate.ts takes
# "Live." from the labels of the constructors
type Live is Type:
  Live.Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  Live.Con{b: Word(8n), r: List<&2, Word(8n)>}
  Live.Nil{}

def end(bs: List<&2, Word(8n)>) -> Live:
  match bs:
    case Nil{}:
      Live.Nil{}
    case Con{b, r}:
      Live.Con{b, r}

def mix(g: W.Got) -> U32:
  match g:
    case W.Got{x, _}:
      x

# the number that a response starts with
def first(xs: List<&2, U32>) -> U32:
  match xs:
    case Con{x, _}:
      x
    case Nil{}:
      0

def rounds(k: Nat, +d: Nat, +n: Nat, +s: U32, +sum: W.Got) -> Live:
  match k:
    case 0n:
      end(W.show(sum))
    case 1n+p:
      +got = W.join(W.even(d, n, s), W.even(d, n, G.next(s)))
      Live.Do{S.u32_bytes(mix(got)), r => rounds(p, d, n, G.next(G.mix(s, first(G.numbers(r)))), W.join(sum, got))}

def start(xs: List<&2, U32>) -> Live:
  match xs:
    case Con{k, Con{d, Con{n, Con{s, Nil{}}}}}:
      rounds(U32.to_nat(k), U32.to_nat(d), U32.to_nat(n), s, W.Got{0, 0})
    case _:
      Live.Nil{}

def main(i: List<&2, Word(8n)>) -> Live:
  start(G.numbers(i))
