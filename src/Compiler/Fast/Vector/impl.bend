import Base
import ../../../Wasm/impl.bend as Wa

# A vector borrows a contiguous span of linear memory. The caller owns the
# reservation and publishes the new length after a successful push. Natural
# numbers here describe the span without silently wrapping a Wasm address.
def Vec.pos(i: Nat, a: Nat) -> Nat:
  match i:
    case 0n:
      a
    case 1n+j:
      Vec.pos(j, 4n+a)

def Vec.peek(r: Wa.Wasm.Peek<U32>) -> U32:
  match r:
    case Wa.Wasm.Peek{x, _}:
      x

def Vec.load(m: Wa.Wasm.Bytes, a: Nat) -> U32:
  Vec.peek(Wa.Wasm.read32(m, U32.from_nat(a)))

def Vec.read(m: Wa.Wasm.Bytes, a: Nat, i: Nat) -> U32:
  Vec.load(m, Vec.pos(i, a))

def Vec.get.if(hit: Bool, m: Wa.Wasm.Bytes, at: Nat) -> Maybe<&2, U32>:
  match hit:
    case False{}:
      None{}
    case True{}:
      Some{Vec.load(m, at)}

def Vec.get(m: Wa.Wasm.Bytes, a: Nat, n: Nat, +i: Nat) -> Maybe<&2, U32>:
  Vec.get.if(Nat.is_le(1n+i, n), m, Vec.pos(i, a))

def Vec.write(m: Wa.Wasm.Bytes, a: Nat, i: Nat, v: U32) -> Wa.Wasm.Bytes:
  Wa.Wasm.write32(m, U32.from_nat(Vec.pos(i, a)), v)

def Vec.set.if(hit: Bool, m: Wa.Wasm.Bytes, at: Nat, v: U32) -> Wa.Wasm.Bytes:
  match hit:
    case False{}:
      m
    case True{}:
      Wa.Wasm.write32(m, U32.from_nat(at), v)

def Vec.set(m: Wa.Wasm.Bytes, a: Nat, n: Nat, +i: Nat, v: U32) -> Wa.Wasm.Bytes:
  Vec.set.if(Nat.is_le(1n+i, n), m, Vec.pos(i, a), v)

# No free slot means no write. The owner can reserve a larger span and retry.
def Vec.push.if(room: Bool, m: Wa.Wasm.Bytes, a: Nat, n: Nat, v: U32) -> Maybe<&2, Wa.Wasm.Bytes>:
  match room:
    case False{}:
      None{}
    case True{}:
      Some{Vec.write(m, a, n, v)}

def Vec.push(m: Wa.Wasm.Bytes, a: Nat, +n: Nat, cap: Nat, v: U32) -> Maybe<&2, Wa.Wasm.Bytes>:
  Vec.push.if(Nat.is_le(1n+n, cap), m, a, n, v)

def Vec.fold(~f: U32 -> U32 -> U32, n: Nat, +m: Wa.Wasm.Bytes, +a: Nat, acc: U32) -> U32:
  match n:
    case 0n:
      acc
    case 1n+k:
      Vec.fold(~f, k, m, 4n+a, f(acc, Vec.load(m, a)))

# Growth into a new reservation. Read the original snapshot throughout.
# The destination belongs to the caller and has space for all n live words.
def Vec.move(+n: Nat, +src: Nat, +dst: Nat, +m: Wa.Wasm.Bytes) -> Wa.Wasm.Bytes:
  match n:
    case 0n:
      m
    case 1n+k:
      Vec.write(Vec.move(k, src, dst, m), dst, k, Vec.read(m, src, k))

# After a full push, move the live prefix and append the pending word
# in the larger reservation. The caller can then release the previous span.
def Vec.grow(+n: Nat, +src: Nat, +dst: Nat, +m: Wa.Wasm.Bytes, v: U32) -> Wa.Wasm.Bytes:
  Vec.write(Vec.move(n, src, dst, m), dst, n, v)
