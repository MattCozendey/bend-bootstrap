# The demo of fast defs (src/Theory/fast.bend): a sum with a proven closed form
import Base
import ../../src/Shared/shared.bend as Sd

# 2 × (0 + 1 + .. + n), one step for each number
# the same in closed form: n × (n + 1)
def twice.closed(+n: Nat) -> Nat:
  Nat.mul(n, 1n+n)

# the 4 bytes of x, the low one first
# 2 × (0 + 1 + .. + n), swapped for its closed form
def twice(+n: Nat) -> Nat:
  twice.closed(n)

def u32_bytes(+x: U32) -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n))]

# the number of the first two bytes, the high one first
def number(i: List<&2, Word(8n)>) -> Nat:
  match i:
    case Con{h, Con{l, _}}:
      Nat.add(Nat.mul(Word.to_nat(8n, h), 256n), Word.to_nat(8n, l))
    case _:
      0n

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  u32_bytes(U32.from_nat(twice(number(i))))
