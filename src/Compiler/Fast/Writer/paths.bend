import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ./spec.bend as L

# Native writer paths. The caller supplies in-bounds accesses and the
# branch conditions. The result fixes every byte, including allocation
# metadata, and connects actual Wasm execution to a batch of word stores.
def execute(n: Nat, d: U32, id: U32, row: U32, +pg: U32, m: W.Wasm.Bytes) -> S.MStep:
  S.msteps(n, [], [], Q.Cfg(N.edit(d), [], 1n, [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}))

def done(+pg: U32, id: U32, m: W.Wasm.Bytes, stores: List<&2, L.Store>) -> S.MStep:
  S.MStep.done{[id], W.Wasm.Memory{pg, pg, [], L.flush(m, stores)}}

def eqz(x: U32) -> U32:
  Bool.to_u32(U32.is_zero(x))

def invalid(+d: U32, +id: U32, m: W.Wasm.Bytes) -> U32:
  U32.or(U32.or(eqz(id), U32.and(id, 3)), Bool.to_u32(U32.is_gt(id, P.load(m, U32.add(0, d)))))

def bind_r0(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(id, N.col(d, 4)))

def bind_stores(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  [L.Store{U32.add(id, N.col(d, 4)), row}]

law bind:
  for +d: U32
  for +id: U32
  for +row: U32
  for +pg: U32
  for +m: W.Wasm.Bytes
  for +h0: {W.Wasm.inside(pg, 0, d, 4) == True{} : Bool}
  for +h1: {U32.is_zero(eqz(invalid(d, id, m))) == False{} : Bool}
  for +h2: {U32.is_zero(eqz(row)) == True{} : Bool}
  for +h3: {W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool}
  for +h4: {U32.is_zero(eqz(bind_r0(d, id, row, m))) == False{} : Bool}
  {execute(31n, d, id, row, pg, m) == done(pg, id, m, bind_stores(d, id, row, m)) : S.MStep}

def clear_r0(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(id, N.col(d, 5)))

def clear_stores(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  [L.Store{U32.add(id, N.col(d, 4)), row}]

law clear:
  for +d: U32
  for +id: U32
  for +row: U32
  for +pg: U32
  for +m: W.Wasm.Bytes
  for +h0: {W.Wasm.inside(pg, 0, d, 4) == True{} : Bool}
  for +h1: {U32.is_zero(eqz(invalid(d, id, m))) == False{} : Bool}
  for +h2: {U32.is_zero(eqz(row)) == False{} : Bool}
  for +h3: {W.Wasm.inside(pg, id, N.col(d, 5), 4) == True{} : Bool}
  for +h4: {U32.is_zero(eqz(clear_r0(d, id, row, m))) == False{} : Bool}
  for +h5: {W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool}
  {execute(31n, d, id, row, pg, m) == done(pg, id, m, clear_stores(d, id, row, m)) : S.MStep}

def reveal_r0(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(id, N.col(d, 5)))

def reveal_r1(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(reveal_r0(d, id, row, m), N.col(d, 6)))

def reveal_r2(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(reveal_r0(d, id, row, m), N.col(d, 7)))

def reveal_r3(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), reveal_r2(d, id, row, m)}]), U32.add(0, N.col(d, 3)))

def reveal_stores(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  [L.Store{U32.add(id, N.col(d, 4)), reveal_r1(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), reveal_r0(d, id, row, m)}, L.Store{U32.add(reveal_r0(d, id, row, m), N.col(d, 7)), reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), reveal_r2(d, id, row, m)}]

law reveal:
  for +d: U32
  for +id: U32
  for +row: U32
  for +pg: U32
  for +m: W.Wasm.Bytes
  for +h0: {W.Wasm.inside(pg, 0, d, 4) == True{} : Bool}
  for +h1: {U32.is_zero(eqz(invalid(d, id, m))) == False{} : Bool}
  for +h2: {U32.is_zero(eqz(row)) == False{} : Bool}
  for +h3: {W.Wasm.inside(pg, id, N.col(d, 5), 4) == True{} : Bool}
  for +h4: {U32.is_zero(eqz(reveal_r0(d, id, row, m))) == True{} : Bool}
  for +h5: {W.Wasm.inside(pg, reveal_r0(d, id, row, m), N.col(d, 6), 4) == True{} : Bool}
  for +h6: {W.Wasm.inside(pg, reveal_r0(d, id, row, m), N.col(d, 7), 4) == True{} : Bool}
  for +h7: {W.Wasm.inside(pg, 0, N.col(d, 3), 4) == True{} : Bool}
  for +h8: {W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool}
  {execute(46n, d, id, row, pg, m) == done(pg, id, m, reveal_stores(d, id, row, m)) : S.MStep}

def reuse_r0(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(id, N.col(d, 4)))

def reuse_r1(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(0, N.col(d, 3)))

def reuse_r2(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(reuse_r1(d, id, row, m), N.col(d, 7)))

def reuse_r3(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(L.flush(m, [L.Store{U32.add(reuse_r1(d, id, row, m), N.col(d, 6)), reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), reuse_r2(d, id, row, m)}]), U32.add(id, N.col(d, 5)))

def reuse_stores(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  [L.Store{U32.add(id, N.col(d, 4)), row}, L.Store{U32.add(id, N.col(d, 5)), reuse_r1(d, id, row, m)}, L.Store{U32.add(reuse_r1(d, id, row, m), N.col(d, 7)), reuse_r3(d, id, row, m)}, L.Store{U32.add(reuse_r1(d, id, row, m), N.col(d, 6)), reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), reuse_r2(d, id, row, m)}]

law reuse:
  for +d: U32
  for +id: U32
  for +row: U32
  for +pg: U32
  for +m: W.Wasm.Bytes
  for +h0: {W.Wasm.inside(pg, 0, d, 4) == True{} : Bool}
  for +h1: {U32.is_zero(eqz(invalid(d, id, m))) == False{} : Bool}
  for +h2: {U32.is_zero(eqz(row)) == True{} : Bool}
  for +h3: {W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool}
  for +h4: {U32.is_zero(eqz(reuse_r0(d, id, row, m))) == True{} : Bool}
  for +h5: {W.Wasm.inside(pg, 0, N.col(d, 3), 4) == True{} : Bool}
  for +h6: {U32.is_zero(eqz(reuse_r1(d, id, row, m))) == True{} : Bool}
  for +h7: {W.Wasm.inside(pg, reuse_r1(d, id, row, m), N.col(d, 7), 4) == True{} : Bool}
  for +h8: {W.Wasm.inside(pg, reuse_r1(d, id, row, m), N.col(d, 6), 4) == True{} : Bool}
  for +h9: {W.Wasm.inside(pg, id, N.col(d, 5), 4) == True{} : Bool}
  {execute(54n, d, id, row, pg, m) == done(pg, id, m, reuse_stores(d, id, row, m)) : S.MStep}

def grow_r0(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(id, N.col(d, 4)))

def grow_r1(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(0, N.col(d, 3)))

def grow_r2(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(0, N.col(d, 2)))

def grow_new(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  U32.add(grow_r2(d, id, row, m), 4)

def grow_r4(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(L.flush(m, [L.Store{U32.add(grow_new(d, id, row, m), N.col(d, 6)), grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), grow_new(d, id, row, m)}]), U32.add(id, N.col(d, 5)))

def grow_stores(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  [L.Store{U32.add(id, N.col(d, 4)), row}, L.Store{U32.add(id, N.col(d, 5)), grow_new(d, id, row, m)}, L.Store{U32.add(grow_new(d, id, row, m), N.col(d, 7)), grow_r4(d, id, row, m)}, L.Store{U32.add(grow_new(d, id, row, m), N.col(d, 6)), grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), grow_new(d, id, row, m)}]

law grow:
  for +d: U32
  for +id: U32
  for +row: U32
  for +pg: U32
  for +m: W.Wasm.Bytes
  for +h0: {W.Wasm.inside(pg, 0, d, 4) == True{} : Bool}
  for +h1: {U32.is_zero(eqz(invalid(d, id, m))) == False{} : Bool}
  for +h2: {U32.is_zero(eqz(row)) == True{} : Bool}
  for +h3: {W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool}
  for +h4: {U32.is_zero(eqz(grow_r0(d, id, row, m))) == True{} : Bool}
  for +h5: {W.Wasm.inside(pg, 0, N.col(d, 3), 4) == True{} : Bool}
  for +h6: {U32.is_zero(eqz(grow_r1(d, id, row, m))) == False{} : Bool}
  for +h7: {W.Wasm.inside(pg, 0, N.col(d, 2), 4) == True{} : Bool}
  for +h8: {U32.is_zero(Bool.to_u32(U32.is_lt(grow_new(d, id, row, m), d))) == False{} : Bool}
  for +h9: {W.Wasm.inside(pg, grow_new(d, id, row, m), N.col(d, 6), 4) == True{} : Bool}
  for +h10: {W.Wasm.inside(pg, id, N.col(d, 5), 4) == True{} : Bool}
  for +h11: {W.Wasm.inside(pg, grow_new(d, id, row, m), N.col(d, 7), 4) == True{} : Bool}
  {execute(62n, d, id, row, pg, m) == done(pg, id, m, grow_stores(d, id, row, m)) : S.MStep}

def full_r0(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(id, N.col(d, 4)))

def full_r1(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(0, N.col(d, 3)))

def full_r2(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(0, N.col(d, 2)))

def full_new(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> U32:
  U32.add(full_r2(d, id, row, m), 4)

def full_stores(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  []

law full:
  for +d: U32
  for +id: U32
  for +row: U32
  for +pg: U32
  for +m: W.Wasm.Bytes
  for +h0: {W.Wasm.inside(pg, 0, d, 4) == True{} : Bool}
  for +h1: {U32.is_zero(eqz(invalid(d, id, m))) == False{} : Bool}
  for +h2: {U32.is_zero(eqz(row)) == True{} : Bool}
  for +h3: {W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool}
  for +h4: {U32.is_zero(eqz(full_r0(d, id, row, m))) == True{} : Bool}
  for +h5: {W.Wasm.inside(pg, 0, N.col(d, 3), 4) == True{} : Bool}
  for +h6: {U32.is_zero(eqz(full_r1(d, id, row, m))) == False{} : Bool}
  for +h7: {W.Wasm.inside(pg, 0, N.col(d, 2), 4) == True{} : Bool}
  for +h8: {U32.is_zero(Bool.to_u32(U32.is_lt(full_new(d, id, row, m), d))) == True{} : Bool}
  {execute(44n, d, id, row, pg, m) == done(pg, 0, m, full_stores(d, id, row, m)) : S.MStep}

def reject_stores(+d: U32, +id: U32, +row: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  []

law reject:
  for +d: U32
  for +id: U32
  for +row: U32
  for +pg: U32
  for +m: W.Wasm.Bytes
  for +h0: {W.Wasm.inside(pg, 0, d, 4) == True{} : Bool}
  for +h1: {U32.is_zero(eqz(invalid(d, id, m))) == True{} : Bool}
  {execute(18n, d, id, row, pg, m) == done(pg, 0, m, reject_stores(d, id, row, m)) : S.MStep}

