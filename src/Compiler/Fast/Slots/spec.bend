import Base
import ../../../Wasm/impl.bend as Wa
import ../Vector/spec.bend as V
import ./impl.bend as S

type Published is Data:
  Published{id: U32, values: List<&2, U32>}

def values(len: U32, base: U32, mem: Wa.Wasm.Bytes) -> List<&2, U32>:
  V.words(U32.to_nat(len), U32.to_nat(base), mem)

def observe(r: Maybe<S.Added>) -> Maybe<Published>:
  match r:
    case None{}:
      None{}
    case Some{S.Added{id, S.Slots{base, len, _, mem}}}:
      Some{Published{id, values(len, base, mem)}}

def expected(room: Bool, id: U32, xs: List<&2, U32>, v: U32) -> Maybe<Published>:
  match room:
    case False{}:
      None{}
    case True{}:
      Some{Published{id, List.append(&2, U32, xs, [v])}}

law append_stable:
  for +base: U32
  for +end: U32
  for +len: U32
  for +mem: Wa.Wasm.Bytes
  for +v: U32
  for +ordered: {U32.is_le(base, end) == True{} : Bool}
  {observe(S.Slots.append(S.Slots{base, len, S.capacity(base, end), mem}, v)) ==
    expected(U32.is_lt(len, S.capacity(base, end)), len, values(len, base, mem), v) : Maybe<Published>}

law get_by_id:
  for +base: U32
  for +end: U32
  for +len: U32
  for +mem: Wa.Wasm.Bytes
  for +id: U32
  for +ordered: {U32.is_le(base, end) == True{} : Bool}
  for +fits: {U32.is_le(len, S.capacity(base, end)) == True{} : Bool}
  {S.Slots.get(S.Slots{base, len, S.capacity(base, end), mem}, id) ==
    List.get(&2, U32, values(len, base, mem), U32.to_nat(id)) : Maybe<&2, U32>}
