import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../Writer/spec.bend as L
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ../Writer/paths.bend as X

import ./spec.bend as T

# The standalone writer theorems end in MStep.done. A build resumes
# inside its caller instead, with a nonempty frame stack and real tables.
def suspended(+d: U32, at: U32, a: U32, id: U32) -> List<&2, W.Wasm.Frame>:
  [W.Wasm.Frame{T.skip(11n, T.bind(d)), T.inner(d), 1n, [], [at, a, id]}]

def bind_ok(+d: U32, +id: U32, +row: U32, +pg: U32, +m: W.Wasm.Bytes) -> Data:
  S.P2({W.Wasm.inside(pg, 0, d, 4) == True{} : Bool},
    S.P2({U32.is_zero(X.eqz(X.invalid(d, id, m))) == False{} : Bool},
    S.P2({U32.is_zero(X.eqz(row)) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool},
    {U32.is_zero(X.eqz(X.bind_r0(d, id, row, m))) == False{} : Bool}))))

def bind(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +id: U32, +m: W.Wasm.Bytes,
  h: bind_ok(d, id, T.row(at), pg, m)) ->
  {T.steps(d, full, 31n, T.edit(d, pg, at, a, id, m)) ==
    T.edited(d, pg, at, a, id, id, L.flush(m, X.bind_stores(d, id, T.row(at), m))) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, h4)))) = h
  +row = T.row(at)
  +ts = T.types()
  +fs = T.funcs(d, full)
  +cs = suspended(d, at, a, id)
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(1n, u1))))
  +finish = T.edited(d, pg, at, a, id, id, L.flush(m, X.bind_stores(d, id, row, m)))
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(d, T.skip(9n, T.body(T.skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(9n, T.body(T.skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, d, 0, T.skip(9n, T.body(T.skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, pg, pg, [], m, h0)) :
    {S.msteps(20n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(16n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(13n, T.body(T.skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), True{}, h2) :
    {S.msteps(11n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 4), T.skip(5n, u5)), [u4, u3, u0], 1n, id <> [], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(5n, u5), [u4, u3, u0], 1n, X.bind_r0(d, id, row, m) <> [], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, N.col(d, 4), id, T.skip(5n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(9n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.bind_r0(d, id, row, m))), False{}, h4) :
    {S.msteps(6n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 1, T.skip(8n, u5), [u4, u3, u0], 1n, [], [id, row, X.bind_r0(d, id, row, m), 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 4), T.skip(5n, u1)), [u0], 1n, row <> id <> [], [id, row, X.bind_r0(d, id, row, m), 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(5n, u1), [u0], 1n, [], [id, row, X.bind_r0(d, id, row, m), 0], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), row}])}),
    A.native_write(ts, fs, N.col(d, 4), id, row, T.skip(5n, u1), [u0], 1n, [], [id, row, X.bind_r0(d, id, row, m), 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

def grow_ok(+d: U32, +id: U32, +row: U32, +pg: U32, +m: W.Wasm.Bytes) -> Data:
  S.P2({W.Wasm.inside(pg, 0, d, 4) == True{} : Bool},
    S.P2({U32.is_zero(X.eqz(X.invalid(d, id, m))) == False{} : Bool},
    S.P2({U32.is_zero(X.eqz(row)) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool},
    S.P2({U32.is_zero(X.eqz(X.grow_r0(d, id, row, m))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, 0, N.col(d, 3), 4) == True{} : Bool},
    S.P2({U32.is_zero(X.eqz(X.grow_r1(d, id, row, m))) == False{} : Bool},
    S.P2({W.Wasm.inside(pg, 0, N.col(d, 2), 4) == True{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(X.grow_new(d, id, row, m), d))) == False{} : Bool},
    S.P2({W.Wasm.inside(pg, X.grow_new(d, id, row, m), N.col(d, 6), 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, id, N.col(d, 5), 4) == True{} : Bool},
    {W.Wasm.inside(pg, X.grow_new(d, id, row, m), N.col(d, 7), 4) == True{} : Bool})))))))))))

def grow(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +id: U32, +m: W.Wasm.Bytes,
  h: grow_ok(d, id, T.row(at), pg, m)) ->
  {T.steps(d, full, 62n, T.edit(d, pg, at, a, id, m)) ==
    T.edited(d, pg, at, a, id, id, L.flush(m, X.grow_stores(d, id, T.row(at), m))) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, (+h10, h11))))))))))) = h
  +row = T.row(at)
  +ts = T.types()
  +fs = T.funcs(d, full)
  +cs = suspended(d, at, a, id)
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(1n, u1))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(9n, u5), 0n}
  +u7 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(8n, u5))), 0n}
  +u8 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(8n, u5))))
  +u9 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(8n, u5))), 0n}
  +u10 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(8n, u5))))
  +finish = T.edited(d, pg, at, a, id, id, L.flush(m, X.grow_stores(d, id, row, m)))
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(d, T.skip(9n, T.body(T.skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(9n, T.body(T.skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, d, 0, T.skip(9n, T.body(T.skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, pg, pg, [], m, h0)) :
    {S.msteps(51n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(47n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(13n, T.body(T.skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), True{}, h2) :
    {S.msteps(42n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 4), T.skip(5n, u5)), [u4, u3, u0], 1n, id <> [], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(5n, u5), [u4, u3, u0], 1n, X.grow_r0(d, id, row, m) <> [], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, N.col(d, 4), id, T.skip(5n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(40n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.grow_r0(d, id, row, m))), True{}, h4) :
    {S.msteps(37n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 1, T.skip(8n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 3), T.skip(2n, u8)), [u7, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.grow_r0(d, id, row, m), 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(2n, u8), [u7, u6, u4, u3, u0], 1n, X.grow_r1(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, N.col(d, 3), 0, T.skip(2n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), 0], cs, pg, pg, [], m, h5)) :
    {S.msteps(33n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.grow_r1(d, id, row, m))), False{}, h6) :
    {S.msteps(30n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 2), T.skip(2n, u10)), [u9, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(2n, u10), [u9, u6, u4, u3, u0], 1n, X.grow_r2(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, N.col(d, 2), 0, T.skip(2n, u10), [u9, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], cs, pg, pg, [], m, h7)) :
    {S.msteps(27n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(X.grow_new(d, id, row, m), d))), False{}, h8) :
    {S.msteps(21n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(8n, u10), [u9, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 2), T.skip(5n, T.body(T.skip(8n, u5)))), [u6, u4, u3, u0], 1n, X.grow_new(d, id, row, m) <> 0 <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(5n, T.body(T.skip(8n, u5))), [u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 2), 0, X.grow_new(d, id, row, m), T.skip(5n, T.body(T.skip(8n, u5))), [u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, pg, pg, [], m, h7)) :
    {S.msteps(18n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 6), T.skip(12n, u5)), [u4, u3, u0], 1n, X.grow_r0(d, id, row, m) <> X.grow_new(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(T.skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 6), X.grow_new(d, id, row, m), X.grow_r0(d, id, row, m), T.skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h9)) :
    {S.msteps(14n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 5), T.skip(15n, u5)), [u4, u3, u0], 1n, id <> [X.grow_new(d, id, row, m)], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(T.skip(15n, u5), [u4, u3, u0], 1n, X.grow_r4(d, id, row, m) <> [X.grow_new(d, id, row, m)], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_read(ts, fs, N.col(d, 5), id, T.skip(15n, u5), [u4, u3, u0], 1n, [X.grow_new(d, id, row, m)], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h10)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 7), T.skip(16n, u5)), [u4, u3, u0], 1n, X.grow_r4(d, id, row, m) <> X.grow_new(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(T.skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 7), X.grow_new(d, id, row, m), X.grow_r4(d, id, row, m), T.skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h11)) :
    {S.msteps(10n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 5), T.skip(19n, u5)), [u4, u3, u0], 1n, X.grow_new(d, id, row, m) <> id <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(T.skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 5), id, X.grow_new(d, id, row, m), T.skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h10)) :
    {S.msteps(7n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 4), T.skip(5n, u1)), [u0], 1n, row <> id <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(T.skip(5n, u1), [u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), row}, L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 4), id, row, T.skip(5n, u1), [u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h3)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

def reuse_ok(+d: U32, +id: U32, +row: U32, +pg: U32, +m: W.Wasm.Bytes) -> Data:
  S.P2({W.Wasm.inside(pg, 0, d, 4) == True{} : Bool},
    S.P2({U32.is_zero(X.eqz(X.invalid(d, id, m))) == False{} : Bool},
    S.P2({U32.is_zero(X.eqz(row)) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool},
    S.P2({U32.is_zero(X.eqz(X.reuse_r0(d, id, row, m))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, 0, N.col(d, 3), 4) == True{} : Bool},
    S.P2({U32.is_zero(X.eqz(X.reuse_r1(d, id, row, m))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, X.reuse_r1(d, id, row, m), N.col(d, 7), 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, X.reuse_r1(d, id, row, m), N.col(d, 6), 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, id, N.col(d, 5), 4) == True{} : Bool}, Unit))))))))))

def reuse(+d: U32, +full: Bool, +pg: U32, +at: U32, +a: U32, +id: U32, +m: W.Wasm.Bytes,
  h: reuse_ok(d, id, T.row(at), pg, m)) ->
  {T.steps(d, full, 54n, T.edit(d, pg, at, a, id, m)) ==
    T.edited(d, pg, at, a, id, id, L.flush(m, X.reuse_stores(d, id, T.row(at), m))) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, (+h7, (+h8, (+h9, _)))))))))) = h
  +row = T.row(at)
  +ts = T.types()
  +fs = T.funcs(d, full)
  +cs = suspended(d, at, a, id)
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(1n, u1))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(9n, u5), 0n}
  +u7 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(8n, u5))), 0n}
  +u8 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(8n, u5))))
  +finish = T.edited(d, pg, at, a, id, id, L.flush(m, X.reuse_stores(d, id, row, m)))
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(d, T.skip(9n, T.body(T.skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(9n, T.body(T.skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, d, 0, T.skip(9n, T.body(T.skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], cs, pg, pg, [], m, h0)) :
    {S.msteps(43n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(39n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(13n, T.body(T.skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), True{}, h2) :
    {S.msteps(34n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 4), T.skip(5n, u5)), [u4, u3, u0], 1n, id <> [], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(5n, u5), [u4, u3, u0], 1n, X.reuse_r0(d, id, row, m) <> [], [id, row, 0, 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, N.col(d, 4), id, T.skip(5n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(32n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.reuse_r0(d, id, row, m))), True{}, h4) :
    {S.msteps(29n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 1, T.skip(8n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), 0], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 3), T.skip(2n, u8)), [u7, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.reuse_r0(d, id, row, m), 0], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(2n, u8), [u7, u6, u4, u3, u0], 1n, X.reuse_r1(d, id, row, m) <> [], [id, row, X.reuse_r0(d, id, row, m), 0], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, N.col(d, 3), 0, T.skip(2n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), 0], cs, pg, pg, [], m, h5)) :
    {S.msteps(25n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.reuse_r1(d, id, row, m))), True{}, h6) :
    {S.msteps(22n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 7), T.skip(8n, u8)), [u7, u6, u4, u3, u0], 1n, X.reuse_r1(d, id, row, m) <> [0], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(8n, u8), [u7, u6, u4, u3, u0], 1n, X.reuse_r2(d, id, row, m) <> [0], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], m}),
    A.native_read(ts, fs, N.col(d, 7), X.reuse_r1(d, id, row, m), T.skip(8n, u8), [u7, u6, u4, u3, u0], 1n, [0], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, pg, pg, [], m, h7)) :
    {S.msteps(19n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 3), T.skip(9n, u8)), [u7, u6, u4, u3, u0], 1n, X.reuse_r2(d, id, row, m) <> 0 <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(T.skip(9n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 3), 0, X.reuse_r2(d, id, row, m), T.skip(9n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, pg, pg, [], m, h5)) :
    {S.msteps(18n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 6), T.skip(12n, u5)), [u4, u3, u0], 1n, X.reuse_r0(d, id, row, m) <> X.reuse_r1(d, id, row, m) <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(T.skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 6), X.reuse_r1(d, id, row, m), X.reuse_r0(d, id, row, m), T.skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h8)) :
    {S.msteps(14n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(N.col(d, 5), T.skip(15n, u5)), [u4, u3, u0], 1n, id <> [X.reuse_r1(d, id, row, m)], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(T.skip(15n, u5), [u4, u3, u0], 1n, X.reuse_r3(d, id, row, m) <> [X.reuse_r1(d, id, row, m)], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_read(ts, fs, N.col(d, 5), id, T.skip(15n, u5), [u4, u3, u0], 1n, [X.reuse_r1(d, id, row, m)], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h9)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 7), T.skip(16n, u5)), [u4, u3, u0], 1n, X.reuse_r3(d, id, row, m) <> X.reuse_r1(d, id, row, m) <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(T.skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 7), X.reuse_r1(d, id, row, m), X.reuse_r3(d, id, row, m), T.skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h7)) :
    {S.msteps(10n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 5), T.skip(19n, u5)), [u4, u3, u0], 1n, X.reuse_r1(d, id, row, m) <> id <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(T.skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 5), id, X.reuse_r1(d, id, row, m), T.skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h9)) :
    {S.msteps(7n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 4), T.skip(5n, u1)), [u0], 1n, row <> id <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(T.skip(5n, u1), [u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), row}, L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write(ts, fs, N.col(d, 4), id, row, T.skip(5n, u1), [u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h3)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

