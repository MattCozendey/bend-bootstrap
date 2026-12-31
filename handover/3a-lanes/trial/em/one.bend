import Base
import ../../../src/Shared/wire.bend as Wi
import ../../../src/Targets/Spirv/Machine/impl.bend as Ma

def bytes(xs: List<&2, U32>) -> List<&2, Word(8n)>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{x, rest}:
      Wi.Put.u32(x, bytes(rest))

def main(i: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  bytes(Ma.Machine.words())
