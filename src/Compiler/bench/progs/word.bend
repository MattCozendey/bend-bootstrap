# a hash of the bytes: a tail loop of U32 xor, multiply, shift and add
import Base
import ../../../Shared/shared.bend as Sd
import ../shared.bend as S

def mix(+h: U32) -> U32:
  ((h .^. (h >> 15n)) + 2654435769 : U32)

def hash(xs: List<&2, Word(8n)>, h: U32) -> U32:
  match xs:
    case Nil{}:
      h
    case Con{x, rest}:
      hash(rest, mix(((h .^. Sd.Byte.to_u32(x)) * 16777619 : U32)))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  S.u32_bytes(hash(i, 2166136261))
