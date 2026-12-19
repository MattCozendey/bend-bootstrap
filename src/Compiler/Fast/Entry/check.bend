import Base
import ../../../Wasm/impl.bend as W

# Each check inspects one little-endian word relative to local 0. The
# mask is resolved during emission, leaving exact words at five ops.
type Check is Data:
  Check{at: U32, mask: U32, value: U32}

def compare(value: U32, tail: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  W.Wasm.Instr.const{value} <> W.Wasm.Instr.op{W.Wasm.Op.ne{}} <> W.Wasm.Instr.br_if{0} <> tail

def masked(all: Bool, mask: U32, tail: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  match all:
    case True{}: tail
    case False{}:
      W.Wasm.Instr.const{mask} <> W.Wasm.Instr.op{W.Wasm.Op.and{}} <> tail

def guard(at: U32, +mask: U32, value: U32, tail: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  W.Wasm.Instr.local_get{0} <> W.Wasm.Instr.load{at} <>
    masked(U32.is_eq(mask, 4294967295), mask, compare(value, tail))

def body(tests: List<&2, Check>, hit: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  match tests:
    case Nil{}: hit
    case Con{Check{at, mask, value}, more}: guard(at, mask, value, body(more, hit))

# local 1 carries the input byte length. A failed check leaves this
# empty-result block immediately and resumes the untouched continuation.
def code(len: U32, tests: List<&2, Check>, hit: List<&2, W.Wasm.Instr>, rest: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  W.Wasm.Instr.block{W.Wasm.Blocktype.empty{},
    W.Wasm.Instr.local_get{1} <> compare(len, body(tests, hit))} <> rest
