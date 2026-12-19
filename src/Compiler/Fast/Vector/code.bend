import Base
import ../../../Wasm/impl.bend as Wa

# The backend receives a resolved operation and a checked slot. Reads include
# iteration. Writes include append at index length after reserving capacity.
# Stack, top first: index, byte base. A store takes its payload from local 0.
type Access is Data:
  Access.read{}
  Access.write{}

def address(base: U32, i: U32) -> U32:
  U32.add(base, U32.shln(i, 2n))

def finish(op: Access, k: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  match op:
    case Access.read{}:
      Wa.Wasm.Instr.load{0} <> k
    case Access.write{}:
      Wa.Wasm.Instr.local_get{0} <> Wa.Wasm.Instr.store{0} <> k

def emit(op: Access, k: List<&2, Wa.Wasm.Instr>) -> List<&2, Wa.Wasm.Instr>:
  Wa.Wasm.Instr.const{2} <> Wa.Wasm.Instr.op{Wa.Wasm.Op.shl{}} <>
    Wa.Wasm.Instr.op{Wa.Wasm.Op.add{}} <> finish(op, k)
