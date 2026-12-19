import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../../Shared/shared.bend as Sd
import ../Nil/emit.bend as E

# Lower four adjacent constant bytes to one unaligned store. The tail
# uses individual bytes so the destination requires exactly 154 bytes.
def write(xs: List<&2, Word(8n)>, +j: Nat) -> List<&2, W.Wasm.Instr>:
  match xs:
    case Nil{}: []
    case Con{a, Con{b, Con{c, Con{d, tail}}}}:
      W.Wasm.Instr.local_get{0} <> W.Wasm.Instr.const{Y.V4(a, b, c, d)} <>
        W.Wasm.Instr.store{U32.from_nat(j)} <> write(tail, 4n+j)
    case Con{x, tail}:
      W.Wasm.Instr.local_get{0} <> W.Wasm.Instr.const{Sd.Byte.to_u32(x)} <>
        W.Wasm.Instr.store8{U32.from_nat(j)} <> write(tail, 1n+j)

def finish() -> List<&2, W.Wasm.Instr>:
  [W.Wasm.Instr.const{0}, W.Wasm.Instr.local_get{0}, W.Wasm.Instr.store{0},
   W.Wasm.Instr.const{0}, W.Wasm.Instr.const{154}, W.Wasm.Instr.store{4},
   W.Wasm.Instr.const{0}, W.Wasm.Instr.br{1}]

def code() -> List<&2, W.Wasm.Instr>:
  List.append(&2, W.Wasm.Instr, write(E.bytes(), 0n), finish())
