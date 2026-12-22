# what the programs of the benchmark share
import Base
import ../../Shared/shared.bend as Sd

# the 4 bytes of x, the low one first
def u32_bytes(+x: U32) -> List<&2, Word(8n)>:
  [Sd.Byte.from_u32(x), Sd.Byte.from_u32(U32.shrn(x, 8n)), Sd.Byte.from_u32(U32.shrn(x, 16n)), Sd.Byte.from_u32(U32.shrn(x, 24n))]
