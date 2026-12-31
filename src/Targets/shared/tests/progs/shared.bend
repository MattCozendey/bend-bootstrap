# what the programs of the gates share
import Base
import ../../../../Shared/shared.bend as Sd

def number(a: Word(8n), b: Word(8n), c: Word(8n), d: Word(8n)) -> U32:
  U32.or(Sd.Byte.to_u32(a), U32.shln(U32.or(Sd.Byte.to_u32(b), U32.shln(U32.or(Sd.Byte.to_u32(c),
    U32.shln(Sd.Byte.to_u32(d), 8n)), 8n)), 8n))

# the numbers of an input, each of 4 bytes, the low one first
def numbers(i: List<&2, Word(8n)>) -> List<&2, U32>:
  match i:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Con{number(a, b, c, d), numbers(rest)}
    case _:
      Nil{}

# two results as one, which depends on their order
def mix(a: U32, b: U32) -> U32:
  U32.add(U32.mul(a, 2654435761), b)

def next(x: U32) -> U32:
  U32.add(U32.mul(x, 1664525), 1)
