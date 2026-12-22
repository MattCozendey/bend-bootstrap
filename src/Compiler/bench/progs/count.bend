# a count to the value of each byte, one by one: a Nat that goes down and a U32 that goes up
import Base
import ../shared.bend as S

def count(n: Nat, sum: U32) -> U32:
  match n:
    case 0n:
      sum
    case 1n+p:
      count(p, U32.inc(sum))

def total(xs: List<&2, Word(8n)>, sum: U32) -> U32:
  match xs:
    case Nil{}:
      sum
    case Con{x, rest}:
      total(rest, count(Word.to_nat(8n, x), sum))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  S.u32_bytes(total(i, 0))
