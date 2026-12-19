import Base
import ../../../Wasm/impl.bend as W
import ./install.bend as L
import ./check.bend as T

def size(+small: Bool, +n: U32, +ts: List<&2, T.Check>, +body: List<&2, W.Wasm.Instr>,
  -goal: List<&2, W.Wasm.Instr> -> Data, skip: goal(body),
  hit: {small == False{} : Bool} -> goal(L.sized(small, n, ts, body))) ->
  goal(L.sized(small, n, ts, body)):
  match small:
    case True{}: skip
    case False{}: hit({==})

def select(+ok: Bool, +len: Maybe<&2, U32>, plan: Maybe<List<&2, T.Check>>, +body: List<&2, W.Wasm.Instr>,
  -goal: List<&2, W.Wasm.Instr> -> Data, +skip: goal(body),
  hit: @+n: U32 -> @+ts: List<&2, T.Check> -> {ok == True{} : Bool} ->
    {len == Some{n} : Maybe<&2, U32>} -> {plan == Some{ts} : Maybe<List<&2, T.Check>>} ->
    {U32.is_lt(n, 154) == False{} : Bool} -> goal(L.select(ok, len, plan, body))) ->
  goal(L.select(ok, len, plan, body)):
  match ok len plan:
    case True{} Some{+n} Some{+ts}:
      size(U32.is_lt(n, 154), n, ts, body, goal, skip, hit(n, ts, {==}, {==}, {==}))
    case False{} _ _: skip
    case True{} None{} _: skip
    case True{} Some{_} None{}: skip

def branch(+b: Bool, -goal: Data, yes: @+h: {b == True{} : Bool} -> goal, no: {b == False{} : Bool} -> goal) -> goal:
  match b:
    case True{}: yes({==})
    case False{}: no({==})
