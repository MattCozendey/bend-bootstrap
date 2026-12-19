import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ./spec.bend as L
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ./paths.bend as X

def inner(xs: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  match xs:
    case Con{W.Wasm.Instr.block{_, code}, _}: code
    case _: []

def skip(n: Nat, code: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  List.drop(&2, W.Wasm.Instr, code, n)

def X.bind(d, id, row, pg, m, h0, h1, h2, h3, h4):
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = inner(skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(1n, u1))))
  +finish = X.done(pg, id, m, X.bind_stores(d, id, row, m))
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(d, skip(9n, inner(skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], d, 0, skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], pg, pg, [], m, h0)) :
    {S.msteps(20n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(16n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(13n, inner(skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), True{}, h2) :
    {S.msteps(11n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 4), skip(5n, u5)), [u4, u3, u0], 1n, id <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(5n, u5), [u4, u3, u0], 1n, X.bind_r0(d, id, row, m) <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 4), id, skip(5n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], [], pg, pg, [], m, h3)) :
    {S.msteps(9n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.bind_r0(d, id, row, m))), False{}, h4) :
    {S.msteps(6n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 1, skip(8n, u5), [u4, u3, u0], 1n, [], [id, row, X.bind_r0(d, id, row, m), 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 4), skip(5n, u1)), [u0], 1n, row <> id <> [], [id, row, X.bind_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(5n, u1), [u0], 1n, [], [id, row, X.bind_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), row}])}),
    A.native_write([], [], N.col(d, 4), id, row, skip(5n, u1), [u0], 1n, [], [id, row, X.bind_r0(d, id, row, m), 0], [], pg, pg, [], m, h3)) :
    {S.msteps(3n, [], [], _) == finish : S.MStep}
  {==}

def X.clear(d, id, row, pg, m, h0, h1, h2, h3, h4, h5):
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = inner(skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(1n, u1))))
  +finish = X.done(pg, id, m, X.clear_stores(d, id, row, m))
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(d, skip(9n, inner(skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], d, 0, skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], pg, pg, [], m, h0)) :
    {S.msteps(20n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(16n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(13n, inner(skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), False{}, h2) :
    {S.msteps(11n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 5), skip(3n, inner(skip(1n, u1)))), [u3, u0], 1n, id <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(3n, inner(skip(1n, u1))), [u3, u0], 1n, X.clear_r0(d, id, row, m) <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 5), id, skip(3n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, row, 0, 0], [], pg, pg, [], m, h3)) :
    {S.msteps(9n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.clear_r0(d, id, row, m))), False{}, h4) :
    {S.msteps(6n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(6n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, row, 0, X.clear_r0(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 4), skip(5n, u1)), [u0], 1n, row <> id <> [], [id, row, 0, X.clear_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(5n, u1), [u0], 1n, [], [id, row, 0, X.clear_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), row}])}),
    A.native_write([], [], N.col(d, 4), id, row, skip(5n, u1), [u0], 1n, [], [id, row, 0, X.clear_r0(d, id, row, m)], [], pg, pg, [], m, h5)) :
    {S.msteps(3n, [], [], _) == finish : S.MStep}
  {==}

def X.reveal(d, id, row, pg, m, h0, h1, h2, h3, h4, h5, h6, h7, h8):
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = inner(skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(1n, u1))))
  +finish = X.done(pg, id, m, X.reveal_stores(d, id, row, m))
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(d, skip(9n, inner(skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], d, 0, skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], pg, pg, [], m, h0)) :
    {S.msteps(35n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(31n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(13n, inner(skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), False{}, h2) :
    {S.msteps(26n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 5), skip(3n, inner(skip(1n, u1)))), [u3, u0], 1n, id <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(3n, inner(skip(1n, u1))), [u3, u0], 1n, X.reveal_r0(d, id, row, m) <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 5), id, skip(3n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, row, 0, 0], [], pg, pg, [], m, h3)) :
    {S.msteps(24n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.reveal_r0(d, id, row, m))), True{}, h4) :
    {S.msteps(21n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(6n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, row, 0, X.reveal_r0(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 6), skip(8n, inner(skip(1n, u1)))), [u3, u0], 1n, X.reveal_r0(d, id, row, m) <> [], [id, row, 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(8n, inner(skip(1n, u1))), [u3, u0], 1n, X.reveal_r1(d, id, row, m) <> [], [id, row, 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 6), X.reveal_r0(d, id, row, m), skip(8n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, row, 0, X.reveal_r0(d, id, row, m)], [], pg, pg, [], m, h5)) :
    {S.msteps(19n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 7), skip(12n, inner(skip(1n, u1)))), [u3, u0], 1n, X.reveal_r0(d, id, row, m) <> [id], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(12n, inner(skip(1n, u1))), [u3, u0], 1n, X.reveal_r2(d, id, row, m) <> [id], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 7), X.reveal_r0(d, id, row, m), skip(12n, inner(skip(1n, u1))), [u3, u0], 1n, [id], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], pg, pg, [], m, h6)) :
    {S.msteps(15n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 5), skip(13n, inner(skip(1n, u1)))), [u3, u0], 1n, X.reveal_r2(d, id, row, m) <> id <> [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(13n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 5), id, X.reveal_r2(d, id, row, m), skip(13n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], pg, pg, [], m, h3)) :
    {S.msteps(14n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 3), skip(16n, inner(skip(1n, u1)))), [u3, u0], 1n, 0 <> [X.reveal_r0(d, id, row, m)], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])})),
    Q.Cfg(skip(16n, inner(skip(1n, u1))), [u3, u0], 1n, X.reveal_r3(d, id, row, m) <> [X.reveal_r0(d, id, row, m)], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])}),
    A.native_read([], [], N.col(d, 3), 0, skip(16n, inner(skip(1n, u1))), [u3, u0], 1n, [X.reveal_r0(d, id, row, m)], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}]), h7)) :
    {S.msteps(11n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 7), skip(17n, inner(skip(1n, u1)))), [u3, u0], 1n, X.reveal_r3(d, id, row, m) <> X.reveal_r0(d, id, row, m) <> [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])})),
    Q.Cfg(skip(17n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reveal_r0(d, id, row, m), N.col(d, 7)), X.reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 7), X.reveal_r0(d, id, row, m), X.reveal_r3(d, id, row, m), skip(17n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}]), h6)) :
    {S.msteps(10n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 3), skip(20n, inner(skip(1n, u1)))), [u3, u0], 1n, X.reveal_r0(d, id, row, m) <> 0 <> [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reveal_r0(d, id, row, m), N.col(d, 7)), X.reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])})),
    Q.Cfg(skip(20n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reveal_r0(d, id, row, m)}, L.Store{U32.add(X.reveal_r0(d, id, row, m), N.col(d, 7)), X.reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 3), 0, X.reveal_r0(d, id, row, m), skip(20n, inner(skip(1n, u1))), [u3, u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(X.reveal_r0(d, id, row, m), N.col(d, 7)), X.reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}]), h7)) :
    {S.msteps(7n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 4), skip(5n, u1)), [u0], 1n, X.reveal_r1(d, id, row, m) <> id <> [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reveal_r0(d, id, row, m)}, L.Store{U32.add(X.reveal_r0(d, id, row, m), N.col(d, 7)), X.reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])})),
    Q.Cfg(skip(5n, u1), [u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), X.reveal_r1(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reveal_r0(d, id, row, m)}, L.Store{U32.add(X.reveal_r0(d, id, row, m), N.col(d, 7)), X.reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 4), id, X.reveal_r1(d, id, row, m), skip(5n, u1), [u0], 1n, [], [id, X.reveal_r1(d, id, row, m), 0, X.reveal_r0(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reveal_r0(d, id, row, m)}, L.Store{U32.add(X.reveal_r0(d, id, row, m), N.col(d, 7)), X.reveal_r3(d, id, row, m)}, L.Store{U32.add(id, N.col(d, 5)), X.reveal_r2(d, id, row, m)}]), h8)) :
    {S.msteps(3n, [], [], _) == finish : S.MStep}
  {==}

def X.reuse(d, id, row, pg, m, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9):
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = inner(skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(1n, u1))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(9n, u5), 0n}
  +u7 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(8n, u5))), 0n}
  +u8 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(8n, u5))))
  +finish = X.done(pg, id, m, X.reuse_stores(d, id, row, m))
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(d, skip(9n, inner(skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], d, 0, skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], pg, pg, [], m, h0)) :
    {S.msteps(43n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(39n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(13n, inner(skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), True{}, h2) :
    {S.msteps(34n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 4), skip(5n, u5)), [u4, u3, u0], 1n, id <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(5n, u5), [u4, u3, u0], 1n, X.reuse_r0(d, id, row, m) <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 4), id, skip(5n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], [], pg, pg, [], m, h3)) :
    {S.msteps(32n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.reuse_r0(d, id, row, m))), True{}, h4) :
    {S.msteps(29n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 1, skip(8n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 3), skip(2n, u8)), [u7, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.reuse_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(2n, u8), [u7, u6, u4, u3, u0], 1n, X.reuse_r1(d, id, row, m) <> [], [id, row, X.reuse_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 3), 0, skip(2n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), 0], [], pg, pg, [], m, h5)) :
    {S.msteps(25n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.reuse_r1(d, id, row, m))), True{}, h6) :
    {S.msteps(22n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(5n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 7), skip(8n, u8)), [u7, u6, u4, u3, u0], 1n, X.reuse_r1(d, id, row, m) <> [0], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(8n, u8), [u7, u6, u4, u3, u0], 1n, X.reuse_r2(d, id, row, m) <> [0], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 7), X.reuse_r1(d, id, row, m), skip(8n, u8), [u7, u6, u4, u3, u0], 1n, [0], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], pg, pg, [], m, h7)) :
    {S.msteps(19n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 3), skip(9n, u8)), [u7, u6, u4, u3, u0], 1n, X.reuse_r2(d, id, row, m) <> 0 <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 3), 0, X.reuse_r2(d, id, row, m), skip(9n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], pg, pg, [], m, h5)) :
    {S.msteps(18n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 6), skip(12n, u5)), [u4, u3, u0], 1n, X.reuse_r0(d, id, row, m) <> X.reuse_r1(d, id, row, m) <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 6), X.reuse_r1(d, id, row, m), X.reuse_r0(d, id, row, m), skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h8)) :
    {S.msteps(14n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 5), skip(15n, u5)), [u4, u3, u0], 1n, id <> [X.reuse_r1(d, id, row, m)], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(skip(15n, u5), [u4, u3, u0], 1n, X.reuse_r3(d, id, row, m) <> [X.reuse_r1(d, id, row, m)], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_read([], [], N.col(d, 5), id, skip(15n, u5), [u4, u3, u0], 1n, [X.reuse_r1(d, id, row, m)], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h9)) :
    {S.msteps(11n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 7), skip(16n, u5)), [u4, u3, u0], 1n, X.reuse_r3(d, id, row, m) <> X.reuse_r1(d, id, row, m) <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 7), X.reuse_r1(d, id, row, m), X.reuse_r3(d, id, row, m), skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h7)) :
    {S.msteps(10n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 5), skip(19n, u5)), [u4, u3, u0], 1n, X.reuse_r1(d, id, row, m) <> id <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 5), id, X.reuse_r1(d, id, row, m), skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h9)) :
    {S.msteps(7n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 4), skip(5n, u1)), [u0], 1n, row <> id <> [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])})),
    Q.Cfg(skip(5n, u1), [u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), row}, L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 4), id, row, skip(5n, u1), [u0], 1n, [], [id, row, X.reuse_r0(d, id, row, m), X.reuse_r1(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.reuse_r1(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 7)), X.reuse_r3(d, id, row, m)}, L.Store{U32.add(X.reuse_r1(d, id, row, m), N.col(d, 6)), X.reuse_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 3)), X.reuse_r2(d, id, row, m)}]), h3)) :
    {S.msteps(3n, [], [], _) == finish : S.MStep}
  {==}

def X.grow(d, id, row, pg, m, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11):
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = inner(skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(1n, u1))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(9n, u5), 0n}
  +u7 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(8n, u5))), 0n}
  +u8 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(8n, u5))))
  +u9 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, inner(skip(8n, u5))), 0n}
  +u10 : List<&2, W.Wasm.Instr> = inner(skip(1n, inner(skip(8n, u5))))
  +finish = X.done(pg, id, m, X.grow_stores(d, id, row, m))
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(d, skip(9n, inner(skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], d, 0, skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], pg, pg, [], m, h0)) :
    {S.msteps(51n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(47n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(13n, inner(skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), True{}, h2) :
    {S.msteps(42n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 4), skip(5n, u5)), [u4, u3, u0], 1n, id <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(5n, u5), [u4, u3, u0], 1n, X.grow_r0(d, id, row, m) <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 4), id, skip(5n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], [], pg, pg, [], m, h3)) :
    {S.msteps(40n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.grow_r0(d, id, row, m))), True{}, h4) :
    {S.msteps(37n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 1, skip(8n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 3), skip(2n, u8)), [u7, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.grow_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(2n, u8), [u7, u6, u4, u3, u0], 1n, X.grow_r1(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 3), 0, skip(2n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), 0], [], pg, pg, [], m, h5)) :
    {S.msteps(33n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.grow_r1(d, id, row, m))), False{}, h6) :
    {S.msteps(30n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(5n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 2), skip(2n, u10)), [u9, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(2n, u10), [u9, u6, u4, u3, u0], 1n, X.grow_r2(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 2), 0, skip(2n, u10), [u9, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_r1(d, id, row, m)], [], pg, pg, [], m, h7)) :
    {S.msteps(27n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(X.grow_new(d, id, row, m), d))), False{}, h8) :
    {S.msteps(21n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(8n, u10), [u9, u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 2), skip(5n, inner(skip(8n, u5)))), [u6, u4, u3, u0], 1n, X.grow_new(d, id, row, m) <> 0 <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(5n, inner(skip(8n, u5))), [u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 2), 0, X.grow_new(d, id, row, m), skip(5n, inner(skip(8n, u5))), [u6, u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], pg, pg, [], m, h7)) :
    {S.msteps(18n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 6), skip(12n, u5)), [u4, u3, u0], 1n, X.grow_r0(d, id, row, m) <> X.grow_new(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 6), X.grow_new(d, id, row, m), X.grow_r0(d, id, row, m), skip(12n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h9)) :
    {S.msteps(14n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 5), skip(15n, u5)), [u4, u3, u0], 1n, id <> [X.grow_new(d, id, row, m)], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(skip(15n, u5), [u4, u3, u0], 1n, X.grow_r4(d, id, row, m) <> [X.grow_new(d, id, row, m)], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_read([], [], N.col(d, 5), id, skip(15n, u5), [u4, u3, u0], 1n, [X.grow_new(d, id, row, m)], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h10)) :
    {S.msteps(11n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 7), skip(16n, u5)), [u4, u3, u0], 1n, X.grow_r4(d, id, row, m) <> X.grow_new(d, id, row, m) <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 7), X.grow_new(d, id, row, m), X.grow_r4(d, id, row, m), skip(16n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h11)) :
    {S.msteps(10n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 5), skip(19n, u5)), [u4, u3, u0], 1n, X.grow_new(d, id, row, m) <> id <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 5), id, X.grow_new(d, id, row, m), skip(19n, u5), [u4, u3, u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h10)) :
    {S.msteps(7n, [], [], _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.write_code(N.col(d, 4), skip(5n, u1)), [u0], 1n, row <> id <> [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])})),
    Q.Cfg(skip(5n, u1), [u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 4)), row}, L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}])}),
    A.native_write([], [], N.col(d, 4), id, row, skip(5n, u1), [u0], 1n, [], [id, row, X.grow_r0(d, id, row, m), X.grow_new(d, id, row, m)], [], pg, pg, [], L.flush(m, [L.Store{U32.add(id, N.col(d, 5)), X.grow_new(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 7)), X.grow_r4(d, id, row, m)}, L.Store{U32.add(X.grow_new(d, id, row, m), N.col(d, 6)), X.grow_r0(d, id, row, m)}, L.Store{U32.add(0, N.col(d, 2)), X.grow_new(d, id, row, m)}]), h3)) :
    {S.msteps(3n, [], [], _) == finish : S.MStep}
  {==}

def X.full(d, id, row, pg, m, h0, h1, h2, h3, h4, h5, h6, h7, h8):
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = inner(skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, u1), 0n}
  +u3 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, u1), 0n}
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(1n, u1))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(1n, u1))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(9n, u5), 0n}
  +u7 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, inner(skip(8n, u5))), 0n}
  +u8 : List<&2, W.Wasm.Instr> = inner(skip(0n, inner(skip(8n, u5))))
  +u9 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(2n, inner(skip(8n, u5))), 0n}
  +u10 : List<&2, W.Wasm.Instr> = inner(skip(1n, inner(skip(8n, u5))))
  +finish = X.done(pg, 0, m, X.full_stores(d, id, row, m))
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(d, skip(9n, inner(skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], d, 0, skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], pg, pg, [], m, h0)) :
    {S.msteps(33n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), False{}, h1) :
    {S.msteps(29n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(13n, inner(skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(row)), True{}, h2) :
    {S.msteps(24n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(3n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 4), skip(5n, u5)), [u4, u3, u0], 1n, id <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(5n, u5), [u4, u3, u0], 1n, X.full_r0(d, id, row, m) <> [], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 4), id, skip(5n, u5), [u4, u3, u0], 1n, [], [id, row, 0, 0], [], pg, pg, [], m, h3)) :
    {S.msteps(22n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.full_r0(d, id, row, m))), True{}, h4) :
    {S.msteps(19n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 1, skip(8n, u5), [u4, u3, u0], 1n, [], [id, row, X.full_r0(d, id, row, m), 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 3), skip(2n, u8)), [u7, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.full_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(2n, u8), [u7, u6, u4, u3, u0], 1n, X.full_r1(d, id, row, m) <> [], [id, row, X.full_r0(d, id, row, m), 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 3), 0, skip(2n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.full_r0(d, id, row, m), 0], [], pg, pg, [], m, h5)) :
    {S.msteps(15n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.full_r1(d, id, row, m))), False{}, h6) :
    {S.msteps(12n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(5n, u8), [u7, u6, u4, u3, u0], 1n, [], [id, row, X.full_r0(d, id, row, m), X.full_r1(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(N.col(d, 2), skip(2n, u10)), [u9, u6, u4, u3, u0], 1n, 0 <> [], [id, row, X.full_r0(d, id, row, m), X.full_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(2n, u10), [u9, u6, u4, u3, u0], 1n, X.full_r2(d, id, row, m) <> [], [id, row, X.full_r0(d, id, row, m), X.full_r1(d, id, row, m)], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], N.col(d, 2), 0, skip(2n, u10), [u9, u6, u4, u3, u0], 1n, [], [id, row, X.full_r0(d, id, row, m), X.full_r1(d, id, row, m)], [], pg, pg, [], m, h7)) :
    {S.msteps(9n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(X.full_new(d, id, row, m), d))), True{}, h8) :
    {S.msteps(3n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(8n, u10), [u9, u6, u4, u3, u0], 1n, [], [id, row, X.full_r0(d, id, row, m), X.full_new(d, id, row, m)], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  {==}

def X.reject(d, id, row, pg, m, h0, h1):
  +u0 : W.Wasm.Label = W.Wasm.Label{1n, None{}, skip(1n, N.edit(d)), 0n}
  +u1 : List<&2, W.Wasm.Instr> = inner(skip(0n, N.edit(d)))
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, skip(1n, u1), 0n}
  +finish = X.done(pg, 0, m, X.reject_stores(d, id, row, m))
  %Equal.sym(S.MStep, S.msteps(1n, [], [], Q.Cfg(P.read_code(d, skip(9n, inner(skip(0n, u1)))), [u2, u0], 1n, 0 <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m})),
    Q.Cfg(skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, P.load(m, U32.add(0, d)) <> [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], W.Wasm.Memory{pg, pg, [], m}),
    A.native_read([], [], d, 0, skip(9n, inner(skip(0n, u1))), [u2, u0], 1n, [id, U32.or(X.eqz(id), U32.and(id, 3))], [id, row, 0, 0], [], pg, pg, [], m, h0)) :
    {S.msteps(7n, [], [], _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(X.eqz(X.invalid(d, id, m))), True{}, h1) :
    {S.msteps(3n, [], [], S.mstep.of(W.Wasm.step.br_if.if(_, 0, skip(13n, inner(skip(0n, u1))), [u2, u0], 1n, [], [id, row, 0, 0], W.Wasm.Memory{pg, pg, [], m}), [])) == finish : S.MStep}
  {==}

