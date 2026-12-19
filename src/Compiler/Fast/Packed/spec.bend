import Base
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as Steps
import ./impl.bend as P

law cold_read:
  for +ds: List<&2, B.Def>
  for +k: List<&2, Word(8n)>
  {P.one(ds, k) == E.Book.get(ds, k) : Maybe<B.Def>}

# After length filtering even a full hash collision needs exact bytes.
law spelling:
  for +k: List<&2, Word(8n)>
  for +m: W.Wasm.Bytes
  for +a: U32
  {P.exact(k, m, a, True{}) ==
    S.Name.is_eq(k, W.Wasm.read.bytes(List.length(&2, Word(8n), k), m, a)) : Bool}

def next(empty: Bool, +old: U32, below: U32, e: P.Edit) -> U32:
  match empty e:
    case _ P.Edit.push{v}:
      v
    case True{} _:
      old
    case False{} P.Edit.replace{v}:
      v
    case False{} P.Edit.pop{}:
      below

def after(rows: P.Rows, +id: U32, e: P.Edit) -> U32:
  match rows:
    case P.Rows{m, s, _, v, _}:
      +old = P.load(m, id)
      next(U32.is_eq(old, 0), old, P.load(v, P.load(s, id)), e)

# Slot zero in history is the sentinel. A successful pop reveals the
# previous row, or zero when there was no shadow.
law edit_read:
  for +m: W.Wasm.Bytes
  for +s: W.Wasm.Bytes
  for +n: U32
  for +v: W.Wasm.Bytes
  for +p: W.Wasm.Bytes
  for +id: U32
  for +e: P.Edit
  for +out: P.Rows
  for +zero: {P.load(v, 0) == 0 : U32}
  for +ok: {P.Rows.apply(P.Rows{m, s, n, v, p}, id, e) == Some{out} : Maybe<P.Rows>}
  {P.Rows.read(out, id) == after(P.Rows{m, s, n, v, p}, id, e) : U32}

law edit_other:
  for +r: P.Rows
  for +id: U32
  for +q: U32
  for +e: P.Edit
  for +out: P.Rows
  for +apart: Y.Disj4(q, id)
  for +ok: {P.Rows.apply(r, id, e) == Some{out} : Maybe<P.Rows>}
  {P.Rows.read(out, q) == P.Rows.read(r, q) : U32}

law native_read:
  for +ts: List<&2, W.Wasm.Type>
  for +fs: List<&2, W.Wasm.Func>
  for +base: U32
  for +id: U32
  for +k: List<&2, W.Wasm.Instr>
  for +ls: List<&2, W.Wasm.Label>
  for +r: Nat
  for +stk: List<&2, U32>
  for +loc: List<&2, U32>
  for +cs: List<&2, W.Wasm.Frame>
  for +pg: U32
  for +lim: U32
  for +gs: List<&2, Bool>
  for +m: W.Wasm.Bytes
  for +fits: {W.Wasm.inside(pg, id, base, 4) == True{} : Bool}
  {Steps.msteps(1n, ts, fs, Q.Cfg(P.read_code(base, k), ls, r, id <> stk, loc, cs,
    W.Wasm.Memory{pg, lim, gs, m})) ==
    Q.Cfg(k, ls, r, P.load(m, U32.add(id, base)) <> stk, loc, cs,
      W.Wasm.Memory{pg, lim, gs, m}) : Steps.MStep}

law native_write:
  for +ts: List<&2, W.Wasm.Type>
  for +fs: List<&2, W.Wasm.Func>
  for +base: U32
  for +id: U32
  for +row: U32
  for +k: List<&2, W.Wasm.Instr>
  for +ls: List<&2, W.Wasm.Label>
  for +r: Nat
  for +stk: List<&2, U32>
  for +loc: List<&2, U32>
  for +cs: List<&2, W.Wasm.Frame>
  for +pg: U32
  for +lim: U32
  for +gs: List<&2, Bool>
  for +m: W.Wasm.Bytes
  for +fits: {W.Wasm.inside(pg, id, base, 4) == True{} : Bool}
  {Steps.msteps(1n, ts, fs, Q.Cfg(P.write_code(base, k), ls, r, row <> id <> stk, loc, cs,
    W.Wasm.Memory{pg, lim, gs, m})) ==
    Q.Cfg(k, ls, r, stk, loc, cs,
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write32(m, U32.add(id, base), row)}) : Steps.MStep}
