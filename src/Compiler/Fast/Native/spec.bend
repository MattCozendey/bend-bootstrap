import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as Steps
import ../Packed/impl.bend as P
import ./impl.bend as N

law resolve:
  for +ts: List<&2, W.Wasm.Type>
  for +fs: List<&2, W.Wasm.Func>
  for +ids: U32
  for +rows: U32
  for +at: U32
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
  for +input: {W.Wasm.inside(pg, at, ids, 4) == True{} : Bool}
  for +fits: {W.Wasm.inside(pg, P.load(m, U32.add(at, ids)), rows, 4) == True{} : Bool}
  {Steps.msteps(2n, ts, fs, Q.Cfg(N.resolve(ids, rows, k), ls, r, at <> stk, loc, cs,
    W.Wasm.Memory{pg, lim, gs, m})) ==
    Q.Cfg(k, ls, r, P.load(m, U32.add(P.load(m, U32.add(at, ids)), rows)) <> stk, loc, cs,
      W.Wasm.Memory{pg, lim, gs, m}) : Steps.MStep}

law replace:
  for +ts: List<&2, W.Wasm.Type>
  for +fs: List<&2, W.Wasm.Func>
  for +ids: U32
  for +rows: U32
  for +at: U32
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
  for +input: {W.Wasm.inside(pg, at, ids, 4) == True{} : Bool}
  for +fits: {W.Wasm.inside(pg, P.load(m, U32.add(at, ids)), rows, 4) == True{} : Bool}
  {Steps.msteps(3n, ts, fs, Q.Cfg(N.replace(ids, rows, k), ls, r, at <> stk, row <> loc, cs,
    W.Wasm.Memory{pg, lim, gs, m})) ==
    Q.Cfg(k, ls, r, stk, row <> loc, cs,
      W.Wasm.Memory{pg, lim, gs, W.Wasm.write32(m, U32.add(P.load(m, U32.add(at, ids)), rows), row)}) : Steps.MStep}

# An edit through one prepared reference must be visible through any
# other reference to the same definition, without patching either site.
law alias_read:
  for +ts: List<&2, W.Wasm.Type>
  for +fs: List<&2, W.Wasm.Func>
  for +ids: U32
  for +rows: U32
  for +at: U32
  for +other: U32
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
  for +input: {W.Wasm.inside(pg, at, ids, 4) == True{} : Bool}
  for +query: {W.Wasm.inside(pg, other, ids, 4) == True{} : Bool}
  for +fits: {W.Wasm.inside(pg, P.load(m, U32.add(at, ids)), rows, 4) == True{} : Bool}
  for +same: {P.load(m, U32.add(other, ids)) == P.load(m, U32.add(at, ids)) : U32}
  for +apart: Y.Disj4(U32.add(other, ids), U32.add(P.load(m, U32.add(at, ids)), rows))
  {Steps.msteps(5n, ts, fs, Q.Cfg(N.replace(ids, rows, N.resolve(ids, rows, k)), ls, r,
    at <> other <> stk, row <> loc, cs, W.Wasm.Memory{pg, lim, gs, m})) ==
    Q.Cfg(k, ls, r, row <> stk, row <> loc, cs, W.Wasm.Memory{pg, lim, gs,
      W.Wasm.write32(m, U32.add(P.load(m, U32.add(at, ids)), rows), row)}) : Steps.MStep}
