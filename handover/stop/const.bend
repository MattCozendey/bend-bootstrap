# Large constants around forks: the low 13 bits of 10112, 18304, 26496 and 8192 * k + 1920 are those of the header of a frame. Words.flags of 385d4080 changed such a constant when it
# came after a jump to the frame of a fork (simspirv). Input: c d n i. Scratch: put it in src/Targets/shared/tests/progs to compile it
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

# a constant or a call, before a call beside
def pick(c: Bool, +d: Nat, +n: Nat) -> U32:
  match c:
    case True{}:
      10112
    case False{}:
      long(d, n, 18304)

def first(+c: U32, +d: Nat, +n: Nat, +i: U32) -> U32:
  G.mix(pick(U32.is_eq(c, 0), d, n), long(d, n, U32.xor(i, 26496)))

# the same with more values in the frame, and more constants
def pick.two(c: Bool, e: Bool, +d: Nat, +n: Nat) -> U32:
  match c e:
    case True{} True{}:
      34688
    case True{} False{}:
      42880
    case False{} _:
      U32.add(long(d, n, 51072), 59264)

def second(+c: U32, +d: Nat, +n: Nat, +k: U32) -> U32:
  U32.add(G.mix(U32.add(pick.two(U32.is_lt(c, 2), U32.is_eq(c, 1), d, n), k), long(d, n, 67456)), U32.xor(k, 75648))

# a constant as the first argument of the call beside, and behind it
def third(d: Nat, +n: Nat, +i: U32) -> U32:
  match d:
    case 0n:
      G.mix(83840, got(W.leaf(n, i)))
    case 1n+p:
      +q = p
      a b = third(q, n, 10112) third(q, n, U32.add(i, 18304))
      G.mix(U32.add(a, 92032), b)

def many(k: Nat, +c: U32, +d: Nat, +n: Nat, +i: U32) -> U32:
  match k:
    case 0n:
      i
    case 1n+p:
      many(p, U32.mod(U32.inc(c), 3), d, n, U32.add(first(c, d, n, i), U32.add(second(c, d, n, 100224), third(d, n, i))))

def start(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Con{c, Con{d, Con{n, Con{i, _}}}}:
      S.u32_bytes(many(6n, c, U32.to_nat(d), U32.to_nat(n), i))
    case _:
      Nil{}

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  start(G.numbers(i))
