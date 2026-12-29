# a loop over the bytes on two floats: each operation of F32 that WebAssembly has, and the conversions
import Base
import ../../../Shared/shared.bend as Sd
import ../shared.bend as S

def near(x: F32, +y: F32) -> F32:
  F32.max(F32.sub(F32.ceil(x), y), F32.min(F32.floor(y), F32.abs(F32.neg(y))))

def step(+a: F32, +b: F32) -> F32:
  F32.div(F32.add(F32.sqrt(F32.add(F32.mul(a, a), b)), near(a, b)), F32.add(b, 1.5))

def fold(xs: List<&2, Word(8n)>, a: F32, b: F32) -> F32:
  match xs:
    case Nil{}:
      F32.add(a, b)
    case Con{x, rest}:
      fold(rest, step(b, U32.to_f32(Sd.Byte.to_u32(x))), F32.trunc(F32.mul(a, 16.0)))

def end(+x: F32) -> U32:
  U32.xor(F32.bits(x), F32.to_u32(x))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  S.u32_bytes(end(fold(i, 0.5, 1.0)))
