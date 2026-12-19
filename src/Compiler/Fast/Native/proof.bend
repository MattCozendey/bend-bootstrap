import Base
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as Steps
import ../Packed/impl.bend as P
import ./impl.bend as N

import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ./spec.bend as L

def L.resolve(ts, fs, ids, rows, at, k, ls, r, stk, loc, cs, pg, lim, gs, m, input, fits):
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
  +id = P.load(m, U32.add(at, ids))
  +next = P.read_code(rows, k)
  Steps.steps.then(1n, 1n, ts, fs,
    Q.Cfg(N.resolve(ids, rows, k), ls, r, at <> stk, loc, cs, mem),
    Q.Cfg(next, ls, r, id <> stk, loc, cs, mem),
    Q.Cfg(k, ls, r, P.load(m, U32.add(id, rows)) <> stk, loc, cs, mem),
    A.native_read(ts, fs, ids, at, next, ls, r, stk, loc, cs, pg, lim, gs, m, input),
    A.native_read(ts, fs, rows, id, k, ls, r, stk, loc, cs, pg, lim, gs, m, fits))

def L.replace(ts, fs, ids, rows, at, row, k, ls, r, stk, loc, cs, pg, lim, gs, m, input, fits):
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, m}
  +id = P.load(m, U32.add(at, ids))
  +vars : List<&2, U32> = row <> loc
  +next : List<&2, W.Wasm.Instr> = N.get(0) <> P.write_code(rows, k)
  Steps.steps.then(1n, 2n, ts, fs,
    Q.Cfg(N.replace(ids, rows, k), ls, r, at <> stk, vars, cs, mem),
    Q.Cfg(next, ls, r, id <> stk, vars, cs, mem),
    Q.Cfg(k, ls, r, stk, vars, cs, W.Wasm.Memory{pg, lim, gs, W.Wasm.write32(m, U32.add(id, rows), row)}),
    A.native_read(ts, fs, ids, at, next, ls, r, stk, vars, cs, pg, lim, gs, m, input),
    A.native_write(ts, fs, rows, id, row, k, ls, r, stk, vars, cs, pg, lim, gs, m, fits))

def L.alias_read(ts, fs, ids, rows, at, other, row, k, ls, r, stk, loc, cs, pg, lim, gs, m, input, query, fits, same, apart):
  +id = P.load(m, U32.add(at, ids))
  +q = U32.add(other, ids)
  +a = U32.add(id, rows)
  +w = W.Wasm.write32(m, a, row)
  +mem : W.Wasm.Memory = W.Wasm.Memory{pg, lim, gs, w}
  +vars : List<&2, U32> = row <> loc
  +next = N.resolve(ids, rows, k)
  +alias = Equal.trans(U32, P.load(w, q), Y.V32(w, q), id, AP.value(w, q),
    Equal.trans(U32, Y.V32(w, q), Y.V32(m, q), id, Y.V32.out32(m, a, row, q, apart),
      Equal.trans(U32, Y.V32(m, q), P.load(m, q), id,
        Equal.sym(U32, P.load(m, q), Y.V32(m, q), AP.value(m, q)), same)))
  +inside = Equal.trans(Bool, W.Wasm.inside(pg, P.load(w, q), rows, 4), W.Wasm.inside(pg, id, rows, 4), True{},
    Equal.cong(U32, Bool, x => W.Wasm.inside(pg, x, rows, 4), P.load(w, q), id, alias), fits)
  +seen = Equal.trans(U32, P.load(w, U32.add(P.load(w, q), rows)), P.load(w, a), row,
    Equal.cong(U32, U32, x => P.load(w, U32.add(x, rows)), P.load(w, q), id, alias),
    Equal.trans(U32, P.load(w, a), Y.V32(w, a), row, AP.value(w, a), Y.V32.same(m, a, row)))
  +mid = Q.Cfg(next, ls, r, other <> stk, vars, cs, mem)
  +end = Q.Cfg(k, ls, r, row <> stk, vars, cs, mem)
  +answer = P.load(w, U32.add(P.load(w, q), rows))
  Steps.steps.then(3n, 2n, ts, fs,
    Q.Cfg(N.replace(ids, rows, next), ls, r, at <> other <> stk, vars, cs, W.Wasm.Memory{pg, lim, gs, m}),
    mid, end,
    L.replace(ts, fs, ids, rows, at, row, next, ls, r, other <> stk, loc, cs, pg, lim, gs, m, input, fits),
    Equal.trans(Steps.MStep, Steps.msteps(2n, ts, fs, mid), Q.Cfg(k, ls, r, answer <> stk, vars, cs, mem), end,
      L.resolve(ts, fs, ids, rows, other, k, ls, r, stk, vars, cs, pg, lim, gs, w, query, inside),
      Equal.cong(U32, Steps.MStep, x => Q.Cfg(k, ls, r, x <> stk, vars, cs, mem), answer, row, seen)))
