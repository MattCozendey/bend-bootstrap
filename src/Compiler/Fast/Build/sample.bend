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

import ./spec.bend as T

# Execute the sampled hash in the suspended build frame. Each path
# needs only load bounds and the actual length tests.
def load8.step(+ts: List<&2, W.Wasm.Type>, +fns: List<&2, W.Wasm.Func>, +o: U32, +x: U32, +k: List<&2, W.Wasm.Instr>,
  +ls: List<&2, W.Wasm.Label>, +res: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>, +callers: List<&2, W.Wasm.Frame>,
  +pg: U32, +lm: U32, +gs: List<&2, Bool>, +m: W.Wasm.Bytes,
  hin: {W.Wasm.inside(pg, x, o, 1) == True{} : Bool}) ->
  {S.msteps(1n, ts, fns, Q.Cfg(Con{W.Wasm.Instr.load8_u{o}, k}, ls, res, Con{x, stk}, loc, callers, W.Wasm.Memory{pg, lm, gs, m})) ==
    Q.Cfg(k, ls, res, Con{Sd.Byte.to_u32(Y.R8(m, U32.add(x, o))), stk}, loc, callers, W.Wasm.Memory{pg, lm, gs, m}) : S.MStep}:
  %Equal.sym(Bool, W.Wasm.inside(pg, x, o, 1), True{}, hin) :
    {S.mstep.of(W.Wasm.step.loaded(_, U32.is_eq(1, 4), U32.add(x, o), k, ls, res, stk, loc, W.Wasm.Memory{pg, lm, gs, m}), callers) ==
      Q.Cfg(k, ls, res, Con{Sd.Byte.to_u32(Y.R8(m, U32.add(x, o))), stk}, loc, callers, W.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  %Equal.sym(W.Wasm.Peek<Word(8n)>, W.Wasm.read8(m, U32.add(x, o)), W.Wasm.Peek{Y.R8(m, U32.add(x, o)), m}, Y.read8.eq(m, U32.add(x, o))) :
    {S.mstep.of(W.Wasm.step.peeked(W.Wasm.peek.value(_), pg, lm, gs, k, ls, res, stk, loc), callers) ==
      Q.Cfg(k, ls, res, Con{Sd.Byte.to_u32(Y.R8(m, U32.add(x, o))), stk}, loc, callers, W.Wasm.Memory{pg, lm, gs, m}) : S.MStep}
  {==}

def caller(+d: U32, at: U32, a: U32, prev: U32) -> List<&2, W.Wasm.Frame>:
  [W.Wasm.Frame{T.skip(12n, T.each(d)), T.labels(d), 1n, [], [at, a, prev]}]

def size(+d: U32, +at: U32, +m: W.Wasm.Bytes) -> U32:
  U32.sub(T.last(d, at, m), T.start(d, at, m))

def state(+d: U32, pg: U32, at: U32, prev: U32, +m: W.Wasm.Bytes,
  pos: Nat, +a: U32, +n: U32, hash: U32, head: U32, count: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(T.skip(pos, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [],
    [a, n, 1, hash, head, count, x, y, U32.add(a, n), 0], caller(d, at, a, prev), T.mem(pg, m))

def long_v0(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 2n))

def long_v1(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  P.load(m, U32.add(long_v0(d, pg, at, prev, m), 0))

def long_v2(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.shln(long_v1(d, pg, at, prev, m), 8n)

def long_v3(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(long_v1(d, pg, at, prev, m), long_v2(d, pg, at, prev, m))

def long_v4(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.sub(U32.sub(U32.add(a, n), 4), U32.shrn(U32.sub(n, 4), 3n))

def long_v5(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  P.load(m, U32.add(long_v4(d, pg, at, prev, m), 0))

def long_v6(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(long_v3(d, pg, at, prev, m), long_v5(d, pg, at, prev, m))

def long_v7(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.shln(long_v6(d, pg, at, prev, m), 4n)

def long_v8(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(long_v6(d, pg, at, prev, m), long_v7(d, pg, at, prev, m))

def long_v9(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  P.load(m, U32.add(U32.sub(U32.add(a, n), 4), 0))

def long_v10(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(long_v8(d, pg, at, prev, m), long_v9(d, pg, at, prev, m))

def long_ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, long_v0(d, pg, at, prev, m), 0, 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, long_v4(d, pg, at, prev, m), 0, 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 4), 0, 4) == True{} : Bool},
    Unit))))

def long(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, h: long_ok(d, pg, at, prev, m)) ->
  {T.steps(d, False{}, 47n, T.fetch(d, False{}, pg, at, prev, m)) ==
    state(d, pg, at, prev, m, 5n, T.start(d, at, m), size(d, at, m), long_v10(d, pg, at, prev, m), 0, 0, U32.sub(size(d, at, m), 4), U32.sub(U32.add(T.start(d, at, m), size(d, at, m)), 4)) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, _)))) = h
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  +ts = T.types()
  +fs = T.funcs(d, False{})
  +cs = caller(d, at, a, prev)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +finish = state(d, pg, at, prev, m, 5n, a, n, long_v10(d, pg, at, prev, m), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4))
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), True{}, h0) :
    {S.msteps(36n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(18n, u3)), [u4, u2, u1], 1n, long_v0(d, pg, at, prev, m) <> [], [a, n, 1, 0, 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(18n, u3), [u4, u2, u1], 1n, long_v1(d, pg, at, prev, m) <> [], [a, n, 1, 0, 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, long_v0(d, pg, at, prev, m), T.skip(18n, u3), [u4, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, pg, pg, [], m, h1)) :
    {S.msteps(22n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(29n, u3)), [u4, u2, u1], 1n, long_v4(d, pg, at, prev, m) <> [long_v3(d, pg, at, prev, m)], [a, n, 1, long_v1(d, pg, at, prev, m), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(29n, u3), [u4, u2, u1], 1n, long_v5(d, pg, at, prev, m) <> [long_v3(d, pg, at, prev, m)], [a, n, 1, long_v1(d, pg, at, prev, m), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, long_v4(d, pg, at, prev, m), T.skip(29n, u3), [u4, u2, u1], 1n, [long_v3(d, pg, at, prev, m)], [a, n, 1, long_v1(d, pg, at, prev, m), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, pg, pg, [], m, h2)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(37n, u3)), [u4, u2, u1], 1n, U32.sub(U32.add(a, n), 4) <> [long_v8(d, pg, at, prev, m)], [a, n, 1, long_v6(d, pg, at, prev, m), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(37n, u3), [u4, u2, u1], 1n, long_v9(d, pg, at, prev, m) <> [long_v8(d, pg, at, prev, m)], [a, n, 1, long_v6(d, pg, at, prev, m), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, U32.sub(U32.add(a, n), 4), T.skip(37n, u3), [u4, u2, u1], 1n, [long_v8(d, pg, at, prev, m)], [a, n, 1, long_v6(d, pg, at, prev, m), 0, 0, U32.sub(n, 4), U32.sub(U32.add(a, n), 4), U32.add(a, n), 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

def medium_v0(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.shln(P.load(m, U32.add(a, 0)), 5n)

def medium_v1(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(P.load(m, U32.add(a, 0)), medium_v0(d, pg, at, prev, m))

def medium_v2(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  P.load(m, U32.add(U32.sub(U32.add(a, n), 4), 0))

def medium_v3(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(medium_v1(d, pg, at, prev, m), medium_v2(d, pg, at, prev, m))

def medium_ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 0, 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 4), 0, 4) == True{} : Bool},
    Unit))))

def medium(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, h: medium_ok(d, pg, at, prev, m)) ->
  {T.steps(d, False{}, 30n, T.fetch(d, False{}, pg, at, prev, m)) ==
    state(d, pg, at, prev, m, 5n, T.start(d, at, m), size(d, at, m), medium_v3(d, pg, at, prev, m), 0, 0, 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, _)))) = h
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  +ts = T.types()
  +fs = T.funcs(d, False{})
  +cs = caller(d, at, a, prev)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +finish = state(d, pg, at, prev, m, 5n, a, n, medium_v3(d, pg, at, prev, m), 0, 0, 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(19n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), True{}, h1) :
    {S.msteps(14n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(6n, u5)), [u6, u2, u1], 1n, a <> [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(6n, u5), [u6, u2, u1], 1n, P.load(m, U32.add(a, 0)) <> [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, a, T.skip(6n, u5), [u6, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h2)) :
    {S.msteps(12n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(15n, u5)), [u6, u2, u1], 1n, U32.sub(U32.add(a, n), 4) <> [medium_v1(d, pg, at, prev, m)], [a, n, 1, P.load(m, U32.add(a, 0)), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(15n, u5), [u6, u2, u1], 1n, medium_v2(d, pg, at, prev, m) <> [medium_v1(d, pg, at, prev, m)], [a, n, 1, P.load(m, U32.add(a, 0)), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, U32.sub(U32.add(a, n), 4), T.skip(15n, u5), [u6, u2, u1], 1n, [medium_v1(d, pg, at, prev, m)], [a, n, 1, P.load(m, U32.add(a, 0)), 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h3)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

def tiny_v0(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  Sd.Byte.to_u32(Y.R8(m, U32.add(a, 0)))

def tiny_v1(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.shln(tiny_v0(d, pg, at, prev, m), 8n)

def tiny_v2(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  Sd.Byte.to_u32(Y.R8(m, U32.add(U32.sub(U32.add(a, n), 1), 0)))

def tiny_v3(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(tiny_v1(d, pg, at, prev, m), tiny_v2(d, pg, at, prev, m))

def tiny_v4(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(tiny_v3(d, pg, at, prev, m), 0)

def tiny_ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == False{} : Bool},
    S.P2({U32.is_zero(T.eqz(n)) == True{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))) == False{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 0, 1) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 1), 0, 1) == True{} : Bool},
    Unit))))))

def tiny(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, h: tiny_ok(d, pg, at, prev, m)) ->
  {T.steps(d, False{}, 37n, T.fetch(d, False{}, pg, at, prev, m)) ==
    state(d, pg, at, prev, m, 5n, T.start(d, at, m), size(d, at, m), tiny_v4(d, pg, at, prev, m), 0, 0, 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, (+h4, (+h5, _)))))) = h
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  +ts = T.types()
  +fs = T.funcs(d, False{})
  +cs = caller(d, at, a, prev)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +u7 : List<&2, W.Wasm.Instr> = T.body(T.skip(5n, T.body(T.skip(4n, u0))))
  +u8 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(6n, T.body(T.skip(4n, u0))), 0n}
  +finish = state(d, pg, at, prev, m, 5n, a, n, tiny_v4(d, pg, at, prev, m), 0, 0, 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(26n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), False{}, h1) :
    {S.msteps(21n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(T.eqz(n)), True{}, h2) :
    {S.msteps(18n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))), False{}, h3) :
    {S.msteps(13n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u7), [u8, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, a <> [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, tiny_v0(d, pg, at, prev, m) <> [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    load8.step(ts, fs, 0, a, T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h4)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, U32.sub(U32.add(a, n), 1) <> [tiny_v1(d, pg, at, prev, m)], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, tiny_v2(d, pg, at, prev, m) <> [tiny_v1(d, pg, at, prev, m)], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    load8.step(ts, fs, 0, U32.sub(U32.add(a, n), 1), T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [tiny_v1(d, pg, at, prev, m)], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h5)) :
    {S.msteps(5n, ts, fs, _) == finish : S.MStep}
  {==}

def three_v0(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  Sd.Byte.to_u32(Y.R8(m, U32.add(a, 1)))

def three_v1(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.shln(three_v0(d, pg, at, prev, m), 16n)

def three_v2(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  Sd.Byte.to_u32(Y.R8(m, U32.add(a, 0)))

def three_v3(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.shln(three_v2(d, pg, at, prev, m), 8n)

def three_v4(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  Sd.Byte.to_u32(Y.R8(m, U32.add(U32.sub(U32.add(a, n), 1), 0)))

def three_v5(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(three_v3(d, pg, at, prev, m), three_v4(d, pg, at, prev, m))

def three_v6(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> U32:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  U32.add(three_v5(d, pg, at, prev, m), three_v1(d, pg, at, prev, m))

def three_ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == False{} : Bool},
    S.P2({U32.is_zero(T.eqz(n)) == True{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 1, 1) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, a, 0, 1) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, U32.sub(U32.add(a, n), 1), 0, 1) == True{} : Bool},
    Unit)))))))

def three(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, h: three_ok(d, pg, at, prev, m)) ->
  {T.steps(d, False{}, 43n, T.fetch(d, False{}, pg, at, prev, m)) ==
    state(d, pg, at, prev, m, 5n, T.start(d, at, m), size(d, at, m), three_v6(d, pg, at, prev, m), 0, 0, 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, _))))))) = h
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  +ts = T.types()
  +fs = T.funcs(d, False{})
  +cs = caller(d, at, a, prev)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +u7 : List<&2, W.Wasm.Instr> = T.body(T.skip(5n, T.body(T.skip(4n, u0))))
  +u8 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(6n, T.body(T.skip(4n, u0))), 0n}
  +finish = state(d, pg, at, prev, m, 5n, a, n, three_v6(d, pg, at, prev, m), 0, 0, 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(32n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), False{}, h1) :
    {S.msteps(27n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(T.eqz(n)), True{}, h2) :
    {S.msteps(24n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_ne(n, 3))), True{}, h3) :
    {S.msteps(19n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u7), [u8, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{1} <> T.skip(6n, u7), [u8, u2, u1], 1n, a <> [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(6n, u7), [u8, u2, u1], 1n, three_v0(d, pg, at, prev, m) <> [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    load8.step(ts, fs, 1, a, T.skip(6n, u7), [u8, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h4)) :
    {S.msteps(17n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, a <> [], [a, n, 1, three_v1(d, pg, at, prev, m), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, three_v2(d, pg, at, prev, m) <> [], [a, n, 1, three_v1(d, pg, at, prev, m), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    load8.step(ts, fs, 0, a, T.skip(8n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, 1, three_v1(d, pg, at, prev, m), 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h5)) :
    {S.msteps(11n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(W.Wasm.Instr.load8_u{0} <> T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, U32.sub(U32.add(a, n), 1) <> [three_v3(d, pg, at, prev, m)], [a, n, 1, three_v1(d, pg, at, prev, m), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, three_v4(d, pg, at, prev, m) <> [three_v3(d, pg, at, prev, m)], [a, n, 1, three_v1(d, pg, at, prev, m), 0, 0, 0, 0, U32.add(a, n), 0], cs, T.mem(pg, m)),
    load8.step(ts, fs, 0, U32.sub(U32.add(a, n), 1), T.skip(14n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [three_v3(d, pg, at, prev, m)], [a, n, 1, three_v1(d, pg, at, prev, m), 0, 0, 0, 0, U32.add(a, n), 0], cs, pg, pg, [], m, h6)) :
    {S.msteps(5n, ts, fs, _) == finish : S.MStep}
  {==}

def empty_ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))) == False{} : Bool},
    S.P2({U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))) == False{} : Bool},
    S.P2({U32.is_zero(T.eqz(n)) == False{} : Bool},
    Unit)))

def empty(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, h: empty_ok(d, pg, at, prev, m)) ->
  {T.steps(d, False{}, 19n, T.fetch(d, False{}, pg, at, prev, m)) ==
    state(d, pg, at, prev, m, 5n, T.start(d, at, m), size(d, at, m), 0, 0, 0, 0, 0) : S.MStep}:
  (+h0, (+h1, (+h2, _))) = h
  +a = T.start(d, at, m)
  +n = size(d, at, m)
  +ts = T.types()
  +fs = T.funcs(d, False{})
  +cs = caller(d, at, a, prev)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, N.find(d)))
  +u1 : W.Wasm.Label = W.Wasm.Label{1n, None{}, T.skip(1n, N.find(d)), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(5n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(0n, T.body(T.skip(4n, u0))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(1n, T.body(T.skip(4n, u0))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(1n, T.body(T.skip(4n, u0))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(2n, T.body(T.skip(4n, u0))), 0n}
  +finish = state(d, pg, at, prev, m, 5n, a, n, 0, 0, 0, 0, 0)
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 8))), False{}, h0) :
    {S.msteps(8n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u3), [u4, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(Bool.to_u32(U32.is_lt(n, 4))), False{}, h1) :
    {S.msteps(3n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(4n, u5), [u6, u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(T.eqz(n)), False{}, h2) :
    {S.msteps(0n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(5n, T.body(T.skip(4n, u0))), [u2, u1], 1n, [], [a, n, 1, 0, 0, 0, 0, 0, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  {==}

def fold_v0(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32) -> U32:
  U32.add(U32.add(hash, n), U32.shrn(U32.add(hash, n), 11n))

def fold_v1(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32) -> U32:
  U32.shrn(fold_v0(d, pg, at, prev, m, a, n, hash, x, y), 13n)

def fold_v2(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32) -> U32:
  U32.add(fold_v0(d, pg, at, prev, m, a, n, hash, x, y), fold_v1(d, pg, at, prev, m, a, n, hash, x, y))

def fold_v3(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32) -> U32:
  U32.shln(fold_v2(d, pg, at, prev, m, a, n, hash, x, y), 2n)

def fold_v4(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32) -> U32:
  U32.and(fold_v3(d, pg, at, prev, m, a, n, hash, x, y), U32.sub(d, 4))

def fold_v5(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32) -> U32:
  P.load(m, U32.add(fold_v4(d, pg, at, prev, m, a, n, hash, x, y), 0))

def fold_ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32) -> Data:
  S.P2({W.Wasm.inside(pg, fold_v4(d, pg, at, prev, m, a, n, hash, x, y), 0, 4) == True{} : Bool},
    Unit)

def fold(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32, h: fold_ok(d, pg, at, prev, m, a, n, hash, x, y)) ->
  {T.steps(d, False{}, 22n, state(d, pg, at, prev, m, 5n, a, n, hash, 0, 0, x, y)) ==
    state(d, pg, at, prev, m, 27n, a, n, fold_v4(d, pg, at, prev, m, a, n, hash, x, y), fold_v5(d, pg, at, prev, m, a, n, hash, x, y), 32, x, y) : S.MStep}:
  (+h0, _) = h

  +ts = T.types()
  +fs = T.funcs(d, False{})
  +cs = caller(d, at, a, prev)
  +finish = state(d, pg, at, prev, m, 27n, a, n, fold_v4(d, pg, at, prev, m, a, n, hash, x, y), fold_v5(d, pg, at, prev, m, a, n, hash, x, y), 32, x, y)
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(24n, T.body(N.find(d)))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, fold_v4(d, pg, at, prev, m, a, n, hash, x, y) <> [], [a, n, 1, fold_v4(d, pg, at, prev, m, a, n, hash, x, y), 0, 0, x, y, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(24n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, fold_v5(d, pg, at, prev, m, a, n, hash, x, y) <> [], [a, n, 1, fold_v4(d, pg, at, prev, m, a, n, hash, x, y), 0, 0, x, y, U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, 0, fold_v4(d, pg, at, prev, m, a, n, hash, x, y), T.skip(24n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, fold_v4(d, pg, at, prev, m, a, n, hash, x, y), 0, 0, x, y, U32.add(a, n), 0], cs, pg, pg, [], m, h0)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

def allocate_v0(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32, +head: U32) -> U32:
  U32.add(P.load(m, U32.add(0, d)), 4)

def allocate_v1(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32, +head: U32) -> U32:
  Bool.to_u32(U32.is_lt(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), d))

def allocate_v2(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32, +head: U32) -> U32:
  P.load(L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]), U32.add(hash, 0))

def allocate_stores(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32, +head: U32) -> List<&2, L.Store>:
  [L.Store{U32.add(hash, 0), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 1)), allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head)}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]

def allocate_ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32, +head: U32) -> Data:
  S.P2({U32.is_zero(T.eqz(head)) == False{} : Bool},
    S.P2({W.Wasm.inside(pg, 0, d, 4) == True{} : Bool},
    S.P2({U32.is_zero(allocate_v1(d, pg, at, prev, m, a, n, hash, x, y, head)) == False{} : Bool},
    S.P2({W.Wasm.inside(pg, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2), 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3), 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, hash, 0, 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 1), 4) == True{} : Bool},
    Unit)))))))

def allocate(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +hash: U32, +x: U32, +y: U32, +head: U32, h: allocate_ok(d, pg, at, prev, m, a, n, hash, x, y, head)) ->
  {T.steps(d, False{}, 36n, state(d, pg, at, prev, m, 27n, a, n, hash, head, 32, x, y)) ==
    T.found(d, pg, at, a, prev, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), L.flush(m, allocate_stores(d, pg, at, prev, m, a, n, hash, x, y, head))) : S.MStep}:
  (+h0, (+h1, (+h2, (+h3, (+h4, (+h5, (+h6, _))))))) = h

  +ts = T.types()
  +fs = T.funcs(d, False{})
  +cs = caller(d, at, a, prev)
  +u0 : List<&2, W.Wasm.Instr> = T.body(T.skip(27n, T.body(N.find(d))))
  +u1 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(28n, T.body(N.find(d))), 0n}
  +u2 : W.Wasm.Label = W.Wasm.Label{0n, Some{T.body(T.skip(0n, u0))}, T.skip(1n, u0), 0n}
  +u3 : List<&2, W.Wasm.Instr> = T.body(T.skip(28n, T.body(N.find(d))))
  +u4 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(29n, T.body(N.find(d))), 0n}
  +u5 : List<&2, W.Wasm.Instr> = T.body(T.skip(29n, T.body(N.find(d))))
  +u6 : W.Wasm.Label = W.Wasm.Label{0n, None{}, T.skip(30n, T.body(N.find(d))), 0n}
  +finish = T.found(d, pg, at, a, prev, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), L.flush(m, allocate_stores(d, pg, at, prev, m, a, n, hash, x, y, head)))
  %Equal.sym(Bool, U32.is_zero(T.eqz(head)), False{}, h0) :
    {S.msteps(31n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 1, T.skip(3n, T.body(T.skip(0n, u0))), [u2, u1, W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, head, 32, x, y, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(d, T.skip(2n, u5)), [u6, W.Wasm.Label{1n, None{}, [], 0n}], 1n, 0 <> [], [a, n, 1, hash, head, 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(2n, u5), [u6, W.Wasm.Label{1n, None{}, [], 0n}], 1n, P.load(m, U32.add(0, d)) <> [], [a, n, 1, hash, head, 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, m)),
    A.native_read(ts, fs, d, 0, T.skip(2n, u5), [u6, W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, head, 32, x, y, U32.add(a, n), 0], cs, pg, pg, [], m, h1)) :
    {S.msteps(25n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(Bool, U32.is_zero(allocate_v1(d, pg, at, prev, m, a, n, hash, x, y, head)), False{}, h2) :
    {S.msteps(19n, ts, fs, S.mstep.of(W.Wasm.step.br_if.if(_, 0, T.skip(8n, u5), [u6, W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], T.mem(pg, m)), cs)) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(d, T.skip(33n, T.body(N.find(d)))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head) <> 0 <> [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, m))),
    Q.Cfg(T.skip(33n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]))),
    A.native_write(ts, fs, d, 0, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), T.skip(33n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, pg, pg, [], m, h1)) :
    {S.msteps(16n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 2), T.skip(36n, T.body(N.find(d)))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, a <> allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head) <> [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}])))),
    Q.Cfg(T.skip(36n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]))),
    A.native_write(ts, fs, N.col(d, 2), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), a, T.skip(36n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]), h3)) :
    {S.msteps(13n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 3), T.skip(39n, T.body(N.find(d)))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, n <> allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head) <> [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}])))),
    Q.Cfg(T.skip(39n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]))),
    A.native_write(ts, fs, N.col(d, 3), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), n, T.skip(39n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]), h4)) :
    {S.msteps(10n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.read_code(0, T.skip(42n, T.body(N.find(d)))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, hash <> [allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}])))),
    Q.Cfg(T.skip(42n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head) <> [allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]))),
    A.native_read(ts, fs, 0, hash, T.skip(42n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]), h5)) :
    {S.msteps(7n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(N.col(d, 1), T.skip(43n, T.body(N.find(d)))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head) <> allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head) <> [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}])))),
    Q.Cfg(T.skip(43n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 1)), allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head)}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]))),
    A.native_write(ts, fs, N.col(d, 1), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head), T.skip(43n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]), h6)) :
    {S.msteps(6n, ts, fs, _) == finish : S.MStep}
  %Equal.sym(S.MStep, S.msteps(1n, ts, fs, Q.Cfg(P.write_code(0, T.skip(46n, T.body(N.find(d)))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head) <> hash <> [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 1)), allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head)}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}])))),
    Q.Cfg(T.skip(46n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, T.mem(pg, L.flush(m, [L.Store{U32.add(hash, 0), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 1)), allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head)}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]))),
    A.native_write(ts, fs, 0, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), T.skip(46n, T.body(N.find(d))), [W.Wasm.Label{1n, None{}, [], 0n}], 1n, [], [a, n, 1, hash, allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), 32, x, y, U32.add(a, n), 0], cs, pg, pg, [], L.flush(m, [L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 1)), allocate_v2(d, pg, at, prev, m, a, n, hash, x, y, head)}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 3)), n}, L.Store{U32.add(allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head), N.col(d, 2)), a}, L.Store{U32.add(0, d), allocate_v0(d, pg, at, prev, m, a, n, hash, x, y, head)}]), h5)) :
    {S.msteps(3n, ts, fs, _) == finish : S.MStep}
  {==}

