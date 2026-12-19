import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../Writer/spec.bend as L
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../../Shared/shared.bend as Sd

import ../Build/spec.bend as T

import ../Build/sample.bend as X
import ../Build/direct.bend as D
import ./state.bend as H
import ./route.bend as R

# Sampled hashes accept any source address and a read or writer context.
def long_v0(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n))

def long_v1(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  P.load(m, U32.add(long_v0(d, pg, m, a, n), 0))

def long_v2(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.shln(long_v1(d, pg, m, a, n), 8n)

def long_v3(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(long_v1(d, pg, m, a, n), long_v2(d, pg, m, a, n))

def long_v4(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 3n))

def long_v5(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  P.load(m, U32.add(long_v4(d, pg, m, a, n), 0))

def long_v6(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(long_v3(d, pg, m, a, n), long_v5(d, pg, m, a, n))

def long_v7(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.shln(long_v6(d, pg, m, a, n), 4n)

def long_v8(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(long_v6(d, pg, m, a, n), long_v7(d, pg, m, a, n))

def long_v9(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  P.load(m, U32.add(U32.sub(U32.add(a, n), 4), 0))

def long_v10(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(long_v8(d, pg, m, a, n), long_v9(d, pg, m, a, n))

def long_ok(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> Data:
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, long_v0(d, pg, m, a, n), 0, 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, long_v4(d, pg, m, a, n), 0, 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 4), 0, 4) == True{} : Bool},
    Unit))))

def long(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, h: long_ok(d, pg, m, a, n)) ->
  {R.run(c, 47n, R.enter(c, False{}, d, pg, m, a, n)) ==
    R.ready(c, False{}, d, pg, m, a, n, long_v10(d, pg, m, a, n), U32.sub(n, 4), U32.sub(U32.add(a, n), 4)) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, _)))) = h
  +ts = R.types(c)
  +fs = R.funcs(c)
  +cs = R.frames(c)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +finish = R.ready(c, False{}, d, pg, m, a, n, long_v10(d, pg, m, a, n), U32.sub(n, 4), U32.sub(U32.add(a, n), 4))
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), True{}, h0) :
    {S.msteps(36n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(18n, u3)), [u4, u2, u1], 1n, long_v0(d, pg, m, a, n) <> [], [a, n, R.flag(c), 0, 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(18n, u3), [u4, u2, u1], 1n, long_v1(d, pg, m, a, n) <> [], [a, n, R.flag(c), 0, 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, long_v0(d, pg, m, a, n), T.skip(18n, u3), [u4, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, pg, pg, [], m, h1)) :
    {S.msteps(22n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(29n, u3)), [u4, u2, u1], 1n, long_v4(d, pg, m, a, n) <> [long_v3(d, pg, m, a, n)], [a, n, R.flag(c), long_v1(d, pg, m, a, n), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(29n, u3), [u4, u2, u1], 1n, long_v5(d, pg, m, a, n) <> [long_v3(d, pg, m, a, n)], [a, n, R.flag(c), long_v1(d, pg, m, a, n), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, long_v4(d, pg, m, a, n), T.skip(29n, u3), [u4, u2, u1], 1n, [long_v3(d, pg, m, a, n)], [a, n, R.flag(c), long_v1(d, pg, m, a, n), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, pg, pg, [], m, h2)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(37n, u3)), [u4, u2, u1], 1n, U32.sub(U32.add(a, n), 4) <> [long_v8(d, pg, m, a, n)], [a, n, R.flag(c), long_v6(d, pg, m, a, n), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(37n, u3), [u4, u2, u1], 1n, long_v9(d, pg, m, a, n) <> [long_v8(d, pg, m, a, n)], [a, n, R.flag(c), long_v6(d, pg, m, a, n), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, U32.sub(U32.add(a, n), 4), T.skip(37n, u3), [u4, u2, u1], 1n, [long_v8(d, pg, m, a, n)], [a, n, R.flag(c), long_v6(d, pg, m, a, n), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

def medium_v0(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.shln(P.load(m, U32.add(a, 0)), 5n)

def medium_v1(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(P.load(m, U32.add(a, 0)), medium_v0(d, pg, m, a, n))

def medium_v2(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  P.load(m, U32.add(U32.sub(U32.add(a, n), 4), 0))

def medium_v3(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(medium_v1(d, pg, m, a, n), medium_v2(d, pg, m, a, n))

def medium_ok(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> Data:
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 0, 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 4), 0, 4) == True{} : Bool},
    Unit))))

def medium(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, h: medium_ok(d, pg, m, a, n)) ->
  {R.run(c, 30n, R.enter(c, False{}, d, pg, m, a, n)) ==
    R.ready(c, False{}, d, pg, m, a, n, medium_v3(d, pg, m, a, n), 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, _)))) = h
  +ts = R.types(c)
  +fs = R.funcs(c)
  +cs = R.frames(c)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +finish = R.ready(c, False{}, d, pg, m, a, n, medium_v3(d, pg, m, a, n), 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(19n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), True{}, h1) :
    {S.msteps(14n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(6n, u5)), [u6, u2, u1], 1n, a <> [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(6n, u5), [u6, u2, u1], 1n, P.load(m, U32.add(a, 0)) <> [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, a, T.skip(6n, u5), [u6, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h2)) :
    {S.msteps(12n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(15n, u5)), [u6, u2, u1], 1n, U32.sub(U32.add(a, n), 4) <> [medium_v1(d, pg, m, a, n)], [a, n, R.flag(c), P.load(m, U32.add(a, 0)), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(15n, u5), [u6, u2, u1], 1n, medium_v2(d, pg, m, a, n) <> [medium_v1(d, pg, m, a, n)], [a, n, R.flag(c), P.load(m, U32.add(a, 0)), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, U32.sub(U32.add(a, n), 4), T.skip(15n, u5), [u6, u2, u1], 1n, [medium_v1(d, pg, m, a, n)], [a, n, R.flag(c), P.load(m, U32.add(a, 0)), 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

def tiny_v0(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  Sd.Byte.to_u32(Y.R8(m, U32.add(a, 0)))

def tiny_v1(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.shln(tiny_v0(d, pg, m, a, n), 8n)

def tiny_v2(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  Sd.Byte.to_u32(Y.R8(m, U32.add(U32.sub(U32.add(a, n), 1), 0)))

def tiny_v3(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(tiny_v1(d, pg, m, a, n), tiny_v2(d, pg, m, a, n))

def tiny_v4(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(tiny_v3(d, pg, m, a, n), 0)

def tiny_ok(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> Data:
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == False{} : Bool},
    S.P2({U32.is_zero(T.eqz(n)) == True{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))) == False{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 0, 1) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 1), 0, 1) == True{} : Bool},
    Unit))))))

def tiny(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, h: tiny_ok(d, pg, m, a, n)) ->
  {R.run(c, 37n, R.enter(c, False{}, d, pg, m, a, n)) ==
    R.ready(c, False{}, d, pg, m, a, n, tiny_v4(d, pg, m, a, n), 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, (+h4, (+h5, _)))))) = h
  +ts = R.types(c)
  +fs = R.funcs(c)
  +cs = R.frames(c)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +u7 : List<&2, W.Wasm.Instr> = T.body(T.skip(5n, T.body(T.skip(4n, u0))))
  +u8 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(6n, T.body(T.skip(4n, u0))), 0n}
  +finish = R.ready(c, False{}, d, pg, m, a, n, tiny_v4(d, pg, m, a, n), 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(26n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), False{}, h1) :
    {S.msteps(21n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(T.eqz(n)), True{}, h2) :
    {S.msteps(18n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))), False{}, h3) :
    {S.msteps(13n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u7), [u8, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, a <> [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, tiny_v0(d, pg, m, a, n) <> [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    X.load8.step(ts, fs, 0, a, T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h4)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, U32.sub(U32.add(a, n), 1) <> [tiny_v1(d, pg, m, a, n)], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, tiny_v2(d, pg, m, a, n) <> [tiny_v1(d, pg, m, a, n)], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    X.load8.step(ts, fs, 0, U32.sub(U32.add(a, n), 1), T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [tiny_v1(d, pg, m, a, n)], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h5)) :
    {S.msteps(5n, ts, fs, _) == finish : S.MStep}
  {==}

def three_v0(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  Sd.Byte.to_u32(Y.R8(m, U32.add(a, 1)))

def three_v1(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.shln(three_v0(d, pg, m, a, n), 16n)

def three_v2(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  Sd.Byte.to_u32(Y.R8(m, U32.add(a, 0)))

def three_v3(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.shln(three_v2(d, pg, m, a, n), 8n)

def three_v4(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  Sd.Byte.to_u32(Y.R8(m, U32.add(U32.sub(U32.add(a, n), 1), 0)))

def three_v5(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(three_v3(d, pg, m, a, n), three_v4(d, pg, m, a, n))

def three_v6(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> U32:
  U32.add(three_v5(d, pg, m, a, n), three_v1(d, pg, m, a, n))

def three_ok(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> Data:
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == False{} : Bool},
    S.P2({U32.is_zero(T.eqz(n)) == True{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 1, 1) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 0, 1) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 1), 0, 1) == True{} : Bool},
    Unit)))))))

def three(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, h: three_ok(d, pg, m, a, n)) ->
  {R.run(c, 43n, R.enter(c, False{}, d, pg, m, a, n)) ==
    R.ready(c, False{}, d, pg, m, a, n, three_v6(d, pg, m, a, n), 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, _))))))) = h
  +ts = R.types(c)
  +fs = R.funcs(c)
  +cs = R.frames(c)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +u7 : List<&2, W.Wasm.Instr> = T.body(T.skip(5n, T.body(T.skip(4n, u0))))
  +u8 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(6n, T.body(T.skip(4n, u0))), 0n}
  +finish = R.ready(c, False{}, d, pg, m, a, n, three_v6(d, pg, m, a, n), 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(32n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), False{}, h1) :
    {S.msteps(27n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(T.eqz(n)), True{}, h2) :
    {S.msteps(24n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))), True{}, h3) :
    {S.msteps(19n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u7), [u8, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{1} <> T.skip(6n, u7), [u8, u2, u1], 1n, a <> [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(6n, u7), [u8, u2, u1], 1n, three_v0(d, pg, m, a, n) <> [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    X.load8.step(ts, fs, 1, a, T.skip(6n, u7), [u8, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h4)) :
    {S.msteps(17n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, a <> [], [a, n, R.flag(c), three_v1(d, pg, m, a, n), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, three_v2(d, pg, m, a, n) <> [], [a, n, R.flag(c), three_v1(d, pg, m, a, n), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    X.load8.step(ts, fs, 0, a, T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, R.flag(c), three_v1(d, pg, m, a, n), 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h5)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, U32.sub(U32.add(a, n), 1) <> [three_v3(d, pg, m, a, n)], [a, n, R.flag(c), three_v1(d, pg, m, a, n), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, three_v4(d, pg, m, a, n) <> [three_v3(d, pg, m, a, n)], [a, n, R.flag(c), three_v1(d, pg, m, a, n), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    X.load8.step(ts, fs, 0, U32.sub(U32.add(a, n), 1), T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [three_v3(d, pg, m, a, n)], [a, n, R.flag(c), three_v1(d, pg, m, a, n), 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h6)) :
    {S.msteps(5n, ts, fs, _) == finish : S.MStep}
  {==}

def empty_ok(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32) -> Data:
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == False{} : Bool},
    S.P2({U32.is_zero(T.eqz(n)) == False{} : Bool},
    Unit)))

def empty(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, h: empty_ok(d, pg, m, a, n)) ->
  {R.run(c, 19n, R.enter(c, False{}, d, pg, m, a, n)) ==
    R.ready(c, False{}, d, pg, m, a, n, 0, 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, _))) = h
  +ts = R.types(c)
  +fs = R.funcs(c)
  +cs = R.frames(c)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +finish = R.ready(c, False{}, d, pg, m, a, n, 0, 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(8n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), False{}, h1) :
    {S.msteps(3n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(T.eqz(n)), False{}, h2) :
    {S.msteps(0n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, R.flag(c), 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  {==}

def hash(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, w: D.HashPath) -> U32:
  match w:
    case D.wide{}: long_v10(d, pg, m, a, n)
    case D.pair{}: medium_v3(d, pg, m, a, n)
    case D.triple{}: three_v6(d, pg, m, a, n)
    case D.short{}: tiny_v4(d, pg, m, a, n)
    case D.zero{}: 0

def guards(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, w: D.HashPath) -> Data:
  match w:
    case D.wide{}: long_ok(d, pg, m, a, n)
    case D.pair{}: medium_ok(d, pg, m, a, n)
    case D.triple{}: three_ok(d, pg, m, a, n)
    case D.short{}: tiny_ok(d, pg, m, a, n)
    case D.zero{}: empty_ok(d, pg, m, a, n)

def x(n: U32, w: D.HashPath) -> U32:
  match w:
    case D.wide{}: U32.sub(n, 4)
    case D.pair{}: 0
    case D.triple{}: 0
    case D.short{}: 0
    case D.zero{}: 0

def y(a: U32, n: U32, w: D.HashPath) -> U32:
  match w:
    case D.wide{}: U32.sub(U32.add(a, n), 4)
    case D.pair{}: 0
    case D.triple{}: 0
    case D.short{}: 0
    case D.zero{}: 0


def hashed(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +w: D.HashPath) -> S.MStep:
  R.ready(c, False{}, d, pg, m, a, n, hash(d, pg, m, a, n, w), x(n, w), y(a, n, w))

def sample(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +w: D.HashPath, h: guards(d, pg, m, a, n, w)) ->
  {R.run(c, D.ticks(w), R.enter(c, False{}, d, pg, m, a, n)) ==
    hashed(c, d, pg, m, a, n, w) : S.MStep}:
  match w:
    case D.wide{}: long(c, d, pg, m, a, n, h)
    case D.pair{}: medium(c, d, pg, m, a, n, h)
    case D.triple{}: three(c, d, pg, m, a, n, h)
    case D.short{}: tiny(c, d, pg, m, a, n, h)
    case D.zero{}: empty(c, d, pg, m, a, n, h)


def bucket(+d: U32, pg: U32, m: W.Wasm.Bytes, a: U32, +n: U32, w: D.HashPath) -> U32:
  H.mix(d, hash(d, pg, m, a, n, w), n)

def route(+c: R.Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +w: D.HashPath,
  h: guards(d, pg, m, a, n, w), ok: {W.Wasm.inside(pg, bucket(d, pg, m, a, n, w), 0, 4) == True{} : Bool}) ->
  {R.run(c, Nat.add(D.ticks(w), 24n), R.enter(c, False{}, d, pg, m, a, n)) ==
    R.scan(c, False{}, d, pg, m, a, n, bucket(d, pg, m, a, n, w), x(n, w), y(a, n, w)) : S.MStep}:
  S.steps.then(D.ticks(w), 24n, R.types(c), R.funcs(c), R.enter(c, False{}, d, pg, m, a, n),
    hashed(c, d, pg, m, a, n, w), R.scan(c, False{}, d, pg, m, a, n, bucket(d, pg, m, a, n, w), x(n, w), y(a, n, w)),
    sample(c, d, pg, m, a, n, w, h), R.fold(c, False{}, d, pg, m, a, n, hash(d, pg, m, a, n, w), x(n, w), y(a, n, w), ok))

def read(+d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +w: D.HashPath,
  h: guards(d, pg, m, a, n, w), ok: {W.Wasm.inside(pg, bucket(d, pg, m, a, n, w), 0, 4) == True{} : Bool}) ->
  {S.msteps(Nat.add(D.ticks(w), 24n), [], [], H.enter(False{}, d, pg, m, a, n)) ==
    H.scan(False{}, d, pg, m, a, n, bucket(d, pg, m, a, n, w), H.head(m, bucket(d, pg, m, a, n, w)), x(n, w), y(a, n, w)) : S.MStep}:
  route(R.probe(), d, pg, m, a, n, w, h, ok)
