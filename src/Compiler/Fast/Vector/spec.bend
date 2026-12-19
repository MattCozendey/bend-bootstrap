import Base
import ../../../Wasm/impl.bend as Wa
import ../../Cir/simulation_memory_bytes.bend as Y
import ./impl.bend as V

# The list observed in n consecutive little-endian words at byte a.
def words(n: Nat, +a: Nat, +m: Wa.Wasm.Bytes) -> List<&2, U32>:
  match n:
    case 0n:
      []
    case 1n+k:
      Y.V32(m, U32.from_nat(a)) <> words(k, 4n+a, m)

# A read returns None exactly outside the logical length.
law get_as_list:
  for +n: Nat
  for +a: Nat
  for +m: Wa.Wasm.Bytes
  for +i: Nat
  {V.Vec.get(m, a, n, i) == List.get(&2, U32, words(n, a, m), i) : Maybe<&2, U32>}

# Replacement preserves the rest of the span. An out-of-range set is a no-op.
law set_as_list:
  for +n: Nat
  for +a: Nat
  for +m: Wa.Wasm.Bytes
  for +i: Nat
  for +v: U32
  for +end: U32
  for +fits: {Nat.is_le(Nat.add(Nat.double(Nat.double(n)), a), U32.to_nat(end)) == True{} : Bool}
  {words(n, a, V.Vec.set(m, a, n, i, v)) == List.set(&2, U32, words(n, a, m), i, v) : List<&2, U32>}

def after(n: Nat, a: Nat, r: Maybe<&2, Wa.Wasm.Bytes>) -> Maybe<&2, List<&2, U32>>:
  match r:
    case None{}:
      None{}
    case Some{+m}:
      Some{words(n, a, m)}

def appended(room: Bool, xs: List<&2, U32>, v: U32) -> Maybe<&2, List<&2, U32>>:
  match room:
    case False{}:
      None{}
    case True{}:
      Some{List.append(&2, U32, xs, [v])}

# A push within capacity extends the logical list. A full span refuses the push.
law push_as_list:
  for +n: Nat
  for +a: Nat
  for +m: Wa.Wasm.Bytes
  for +cap: Nat
  for +v: U32
  for +end: U32
  for +fits: {Nat.is_le(Nat.add(Nat.double(Nat.double(cap)), a), U32.to_nat(end)) == True{} : Bool}
  {after(1n+n, a, V.Vec.push(m, a, n, cap, v)) ==
    appended(Nat.is_le(1n+n, cap), words(n, a, m), v) : Maybe<&2, List<&2, U32>>}

# Growth preserves the old sequence in order and appends exactly one element.
law grow_as_list:
  for +n: Nat
  for +src: Nat
  for +dst: Nat
  for +m: Wa.Wasm.Bytes
  for +v: U32
  for +end: U32
  for +fits: {Nat.is_le(Nat.add(Nat.double(Nat.double(1n+n)), dst), U32.to_nat(end)) == True{} : Bool}
  {words(1n+n, dst, V.Vec.grow(n, src, dst, m, v)) ==
    List.append(&2, U32, words(n, src, m), [v]) : List<&2, U32>}
