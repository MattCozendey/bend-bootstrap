import Base
import ../Native/impl.bend as N
import ../../../Wasm/impl.bend as W
import ../Build/spec.bend as T
import ../Packed/impl.bend as P
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ./state.bend as H

# The hash executes identically in the private builder and in a probe.
# Both functions leave all suspended frames untouched.
type Context is Data:
  Context{types: List<&2, W.Wasm.Type>, funcs: List<&2, W.Wasm.Func>, frames: List<&2, W.Wasm.Frame>, flag: U32}

def types(c: Context) -> List<&2, W.Wasm.Type>:
  match c:
    case Context{t, _, _, _}: t

def funcs(c: Context) -> List<&2, W.Wasm.Func>:
  match c:
    case Context{_, f, _, _}: f

def frames(c: Context) -> List<&2, W.Wasm.Frame>:
  match c:
    case Context{_, _, cs, _}: cs

def flag(c: Context) -> U32:
  match c:
    case Context{_, _, _, i}: i

def probe() -> Context:
  Context{[], [], [], 0}

def run(+c: Context, n: Nat, st: S.MStep) -> S.MStep:
  S.msteps(n, types(c), funcs(c), st)

def enter(+c: Context, full: Bool, d: U32, pg: U32, m: W.Wasm.Bytes, a: U32, n: U32) -> S.MStep:
  Q.Cfg(N.lookup(full, d), [], 1n, [], [a, n, flag(c), 0, 0, 0, 0, 0, 0, 0], frames(c), T.mem(pg, m))

def ready(+c: Context, full: Bool, d: U32, pg: U32, m: W.Wasm.Bytes,
  +a: U32, +n: U32, hash: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(T.skip(5n, H.body(full, d)), H.outer(), 1n, [],
    [a, n, flag(c), hash, 0, 0, x, y, U32.add(a, n), 0], frames(c), T.mem(pg, m))

def scan(+c: Context, +full: Bool, +d: U32, pg: U32, +m: W.Wasm.Bytes,
  +a: U32, +n: U32, +b: U32, x: U32, y: U32) -> S.MStep:
  Q.Cfg(H.each(full, d), H.labels(full, d), 1n, [],
    [a, n, flag(c), b, H.head(m, b), 32, x, y, U32.add(a, n), 0], frames(c), T.mem(pg, m))

def sample(+c: Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +b: U32, +x: U32, +y: U32, ok: {W.Wasm.inside(pg, b, 0, 4) == True{} : Bool}) ->
  {run(c, 6n, Q.Cfg(T.skip(23n, H.body(False{}, d)), H.outer(), 1n, [b],
    [a, n, flag(c), b, 0, 0, x, y, U32.add(a, n), 0], frames(c), T.mem(pg, m))) ==
    scan(c, False{}, d, pg, m, a, n, b, x, y) : S.MStep}:
  +full : Bool = False{}
  +r = T.skip(24n, H.body(full, d))
  +l : List<&2, U32> = [a, n, flag(c), b, 0, 0, x, y, U32.add(a, n), 0]
  +e = Q.Cfg(r, H.outer(), 1n, [H.head(m, b)], l, frames(c), T.mem(pg, m))
  +f = scan(c, full, d, pg, m, a, n, b, x, y)
  %Equal.sym(S.MStep, run(c, 1n, Q.Cfg(P.read_code(0, r), H.outer(), 1n, [b], l, frames(c), T.mem(pg, m))), e,
    A.native_read(types(c), funcs(c), 0, b, r, H.outer(), 1n, [], l, frames(c), pg, pg, [], m, ok)) :
    {run(c, 5n, _) == f : S.MStep}
  {==}

def thorough(+c: Context, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +b: U32, +x: U32, +y: U32, ok: {W.Wasm.inside(pg, b, 0, 4) == True{} : Bool}) ->
  {run(c, 6n, Q.Cfg(T.skip(23n, H.body(True{}, d)), H.outer(), 1n, [b],
    [a, n, flag(c), b, 0, 0, x, y, U32.add(a, n), 0], frames(c), T.mem(pg, m))) ==
    scan(c, True{}, d, pg, m, a, n, b, x, y) : S.MStep}:
  +full : Bool = True{}
  +r = T.skip(24n, H.body(full, d))
  +l : List<&2, U32> = [a, n, flag(c), b, 0, 0, x, y, U32.add(a, n), 0]
  +e = Q.Cfg(r, H.outer(), 1n, [H.head(m, b)], l, frames(c), T.mem(pg, m))
  +f = scan(c, full, d, pg, m, a, n, b, x, y)
  %Equal.sym(S.MStep, run(c, 1n, Q.Cfg(P.read_code(0, r), H.outer(), 1n, [b], l, frames(c), T.mem(pg, m))), e,
    A.native_read(types(c), funcs(c), 0, b, r, H.outer(), 1n, [], l, frames(c), pg, pg, [], m, ok)) :
    {run(c, 5n, _) == f : S.MStep}
  {==}

def fold(+c: Context, +full: Bool, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32,
  +hash: U32, +x: U32, +y: U32, ok: {W.Wasm.inside(pg, H.mix(d, hash, n), 0, 4) == True{} : Bool}) ->
  {run(c, 24n, ready(c, full, d, pg, m, a, n, hash, x, y)) ==
    scan(c, full, d, pg, m, a, n, H.mix(d, hash, n), x, y) : S.MStep}:
  match full:
    case True{}: thorough(c, d, pg, m, a, n, H.mix(d, hash, n), x, y, ok)
    case False{}: sample(c, d, pg, m, a, n, H.mix(d, hash, n), x, y, ok)
