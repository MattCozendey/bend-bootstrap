import Base
import ../../../Wasm/impl.bend as Wa
import ../Vector/code.bend as C
import ../Vector/impl.bend as V

# A column borrows [base,end) in a caller-owned memory. IDs are stable
# word offsets relative to base, so relocation does not change them.
type Slots is Data:
  Slots{base: U32, len: U32, cap: U32, mem: Wa.Wasm.Bytes}

type Added is Data:
  Added{id: U32, slots: Slots}

def capacity(base: U32, end: U32) -> U32:
  U32.shrn(U32.sub(end, base), 2n)

def open_if(ok: Bool, +base: U32, end: U32, mem: Wa.Wasm.Bytes) -> Maybe<Slots>:
  match ok:
    case True{}:
      Some{Slots{base, 0, capacity(base, end), mem}}
    case False{}:
      None{}

def Slots.open(+base: U32, +end: U32, mem: Wa.Wasm.Bytes) -> Maybe<Slots>:
  open_if(U32.is_le(base, end), base, end, mem)

def read(hit: Bool, base: U32, mem: Wa.Wasm.Bytes, id: U32) -> Maybe<&2, U32>:
  match hit:
    case False{}:
      None{}
    case True{}:
      Some{V.Vec.peek(Wa.Wasm.read32(mem, C.address(base, id)))}

def Slots.get(s: Slots, +id: U32) -> Maybe<&2, U32>:
  match s:
    case Slots{base, len, _, mem}:
      read(U32.is_lt(id, len), base, mem, id)

def add(room: Bool, +base: U32, +len: U32, cap: U32, mem: Wa.Wasm.Bytes, v: U32) -> Maybe<Added>:
  match room:
    case False{}:
      None{}
    case True{}:
      Some{Added{len, Slots{base, U32.inc(len), cap, Wa.Wasm.write32(mem, C.address(base, len), v)}}}

def Slots.append(s: Slots, v: U32) -> Maybe<Added>:
  match s:
    case Slots{base, +len, +cap, mem}:
      add(U32.is_lt(len, cap), base, len, cap, mem, v)
