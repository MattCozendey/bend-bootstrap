import Base
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Writer/live.bend as V
import ../Writer/geometry.bend as G
import ../Build/columns.bend as C
import ../Build/direct.bend as D
import ../Build/sample.bend as H
import ../Build/spec.bend as T
import ../Build/result.bend as R
import ../Build/physical.bend as P
import ../Native/impl.bend as M
import ../Packed/impl.bend as K
import ../../../Wasm/impl.bend as W
import ../../need_big.bend as N
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_steps.bend as S
import ./build.bend as B
import ./epoch.bend as E
import ./updates.bend as U
import ./forest.bend as F
import ./bounds.bend as Q

# The physical find body addresses column zero and the first counter
# with literal offsets. Normalize just those two immediates.
def bytes(+d: U32, +zero: U32, +one: U32, +b: U32, a: U32, n: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  +p = U32.add(K.load(m, U32.add(0, one)), 4)
  +pre : List<&2, L.Store> = [L.Store{L.addr(d, 3, p), n}, L.Store{L.addr(d, 2, p), a}, L.Store{U32.add(0, one), p}]
  L.Store{U32.add(b, zero), p} <> L.Store{L.addr(d, 1, p), K.load(L.flush(m, pre), U32.add(b, zero))} <> pre

def names(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: D.HashPath, h: C.shape(d)) ->
  {D.names(d, pg, at, prev, m, w) ==
    U.install(d, D.bucket(d, pg, at, prev, m, w), T.start(d, at, m), H.size(d, at, m), m) : List<&2, L.Store>}:
  (_, (_, (zero, (unit, _)))) = h
  +b = D.bucket(d, pg, at, prev, m, w)
  +a = T.start(d, at, m)
  +n = H.size(d, at, m)
  +raw = D.names(d, pg, at, prev, m, w)
  %Equal.sym(U32, M.col(d, 0), 0, zero) : {raw == bytes(d, _, M.col(d, 1), b, a, n, m) : List<&2, L.Store>}
  %Equal.sym(U32, M.col(d, 1), d, unit) : {raw == bytes(d, 0, _, b, a, n, m) : List<&2, L.Store>}
  {==}

def step(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: D.HashPath,
  xs: List<&2, B.Action>) -> List<&2, B.Action>:
  +id = D.slot(d, m)
  B.Action.publish{id, at} <> B.Action.bind{id, T.row(at)} <>
    B.Action.install{D.bucket(d, pg, at, prev, m, w), T.start(d, at, m), H.size(d, at, m)} <> xs

def schedule(paths: List<&2, D.HashPath>, +d: U32, +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes,
  xs: List<&2, B.Action>) -> List<&2, B.Action>:
  match paths:
    case Nil{}: xs
    case Con{+w, rest}:
      +at = U32.sub(end, 4)
      schedule(rest, d, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, w), step(d, pg, at, prev, m, w, xs))

def one(+d: U32, +pg: U32, +at: U32, +prev: U32, +w: D.HashPath, +ws: List<&2, L.Store>, +xs: List<&2, B.Action>,
  +m: W.Wasm.Bytes, h: C.shape(d), eq: {m == B.run(d, ws, xs) : W.Wasm.Bytes}) ->
  {D.next(d, pg, at, prev, m, w) == B.run(d, ws, step(d, pg, at, prev, m, w, xs)) : W.Wasm.Bytes}:
  +id = D.slot(d, m)
  +b = D.bucket(d, pg, at, prev, m, w)
  +new = U.install(d, b, T.start(d, at, m), H.size(d, at, m), m)
  +s = B.run(d, ws, step(d, pg, at, prev, m, w, xs))
  %Equal.sym(List<&2, L.Store>, D.names(d, pg, at, prev, m, w), new, names(d, pg, at, prev, m, w, h)) :
    {L.flush(m, T.stores(d, at, id, _, D.rows(d, at, m))) == s : W.Wasm.Bytes}
  %Equal.sym(W.Wasm.Bytes, m, B.run(d, ws, xs), eq) :
    {L.flush(_, T.stores(d, at, id, U.install(d, b, T.start(d, at, m), H.size(d, at, m), _), D.rows(d, at, m))) == s : W.Wasm.Bytes}
  {==}

def exact(+paths: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  +ws: List<&2, L.Store>, +xs: List<&2, B.Action>, +h: C.shape(d), eq: {m == B.run(d, ws, xs) : W.Wasm.Bytes}) ->
  {P.finish(paths, d, pg, end, prev, m) == B.run(d, ws, schedule(paths, d, pg, end, prev, m, xs)) : W.Wasm.Bytes}:
  match paths:
    case Nil{}: eq
    case Con{+w, +rest}:
      +at = U32.sub(end, 4)
      exact(rest, d, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, w), ws, step(d, pg, at, prev, m, w, xs),
        h, one(d, pg, at, prev, w, ws, xs, m, h, eq))

def same(+d: U32, +m: W.Wasm.Bytes, +ws: List<&2, L.Store>, +xs: List<&2, B.Action>,
  h: C.shape(d), eq: {m == B.run(d, ws, xs) : W.Wasm.Bytes}) ->
  {D.slot(d, m) == U32.add(L.load(d, B.run(d, ws, xs), 1, 0), 4) : U32}:
  (_, (_, (_, (unit, _)))) = h
  %eq : {D.slot(d, m) == U32.add(L.load(d, _, 1, 0), 4) : U32}
  %Equal.sym(U32, M.col(d, 1), d, unit) : {D.slot(d, m) == U32.add(K.load(m, U32.add(0, _)), 4) : U32}
  {==}

def slot(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +d: U32, +m: W.Wasm.Bytes,
  +ws: List<&2, L.Store>, +xs: List<&2, B.Action>, +h: C.shape(d),
  +valid: B.valid(width, hw, d, ws, xs), +eq: {m == B.run(d, ws, xs) : W.Wasm.Bytes},
  +lt: {U32.is_lt(D.slot(d, m), d) == True{} : Bool}) -> A.valid(d, D.slot(d, m)):
  (+hd, (+cs, (_, (_, v0)))) = h
  +n = B.directory(xs)
  +r = B.history(xs)
  +a = B.run(d, ws, xs)
  +own = B.all(width, hw, d, ws, xs, 0, hd, cs, v0, v0, valid)
  +forest = V.fst(F.state(d, 1, 0, 1, a, n, 0),
    S.P2(F.state(d, 2, 5, 7, a, r, 0), {L.load(d, a, 3, 0) == 0 : U32}), own)
  +top = U.top(d, 1, 0, 1, a, n, 0, forest)
  +bump = Equal.trans(U32, D.slot(d, m), U32.add(L.load(d, a, 1, 0), 4), U32.add(F.high(n), 4),
    same(d, m, ws, xs, h, eq), Equal.cong(U32, U32, i => U32.add(i, 4), L.load(d, a, 1, 0), F.high(n), top))
  V.fst(A.valid(d, D.slot(d, m)), N.Le(1n+U32.to_nat(F.high(n)), U32.to_nat(D.slot(d, m))),
    U.fresh(d, D.slot(d, m), F.high(n), hd, U.previous(d, 1, 0, 1, a, n, 0, forest), bump, lt))

def legal(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>,
  +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +ws: List<&2, L.Store>, +xs: List<&2, B.Action>,
  +h: C.shape(d), +valid: B.valid(width, hw, d, ws, xs), +eq: {m == B.run(d, ws, xs) : W.Wasm.Bytes},
  +limit: Q.inclusive(d, end), guards: D.direct(paths, d, pg, end, prev, m)) ->
  B.valid(width, hw, d, ws, schedule(paths, d, pg, end, prev, m, xs)):
  match paths:
    case Nil{}: valid
    case Con{+w, +rest}:
      (nz, (ok, more)) = guards
      +at = U32.sub(end, 4)
      +va = Q.previous(d, end, limit, nz)
      +vb = Q.bucket(d, pg, at, prev, m, w, h)
      +lt = Q.capacity(d, pg, at, prev, m, w, ok)
      +id = D.slot(d, m)
      +vi = slot(width, hw, d, m, ws, xs, h, valid, eq, lt)
      +bound : {U32.is_lt(U32.add(L.load(d, B.run(d, ws, xs), 1, 0), 4), d) == True{} : Bool} = (%same(d, m, ws, xs, h, eq) : {U32.is_lt(_, d) == True{} : Bool}; lt)
      legal(width, hw, rest, d, pg, at, id, D.next(d, pg, at, prev, m, w), ws, step(d, pg, at, prev, m, w, xs),
        h, ((vi, va), (vi, ((vb, bound), valid))), one(d, pg, at, prev, w, ws, xs, m, h, eq), Q.next(d, at, va), more)

def result(r: W.Wasm.Call, +d: U32, pg: U32, +xs: List<&2, B.Action>, q: U32) -> Data:
  match r:
    case W.Wasm.Call.done{Con{s, Nil{}}, W.Wasm.Memory{p, _, _, m}, _}:
      S.P2({s == 1 : U32}, S.P2({p == pg : U32}, E.epoch(d, m, B.directory(xs), B.history(xs), q)))
    case _: Empty

def output(+r: W.Wasm.Call, +d: U32, +pg: U32, +m: W.Wasm.Bytes, +xs: List<&2, B.Action>, +q: U32, +cost: Nat,
  done: S.EX(j => S.P2({r == W.Wasm.Call.done{[1], T.mem(pg, m), j} : W.Wasm.Call}, N.Le(j, cost))),
  owned: E.epoch(d, m, B.directory(xs), B.history(xs), q)) -> result(r, d, pg, xs, q):
  (+j, (eq, _)) = done
  %Equal.sym(W.Wasm.Call, r, W.Wasm.Call.done{[1], T.mem(pg, m), j}, eq) : result(_, d, pg, xs, q)
  ({==}, ({==}, owned))

def start(ws: List<&2, L.Store>) -> W.Wasm.Bytes:
  L.flush(W.Wasm.Bytes.zero{}, ws)

# No intermediate memory, action list, handle, ownership, or per-round
# alignment premise. Derive them from the sampled fresh-bucket path.
def build(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>,
  +d: U32, +pg: U32, +end: U32, +ws: List<&2, L.Store>, +q: U32, +fuel: Nat,
  +h: C.shape(d), +staged: E.staged(width, hw, d, ws), limit: Q.inclusive(d, end), vq: A.valid(d, q),
  +guards: D.direct(paths, d, pg, end, 0, start(ws)),
  enough: N.Le(T.cost(D.rounds(paths, d, pg, end, 0, start(ws))), fuel)) ->
  result(R.execute(d, False{}, pg, end, start(ws), fuel), d, pg, schedule(paths, d, pg, end, 0, start(ws), []), q):
  (+hd, (+cs, (_, (_, v0)))) = h
  +m = start(ws)
  +xs = schedule(paths, d, pg, end, 0, m, [])
  +out = P.finish(paths, d, pg, end, 0, m)
  +valid = legal(width, hw, paths, d, pg, end, 0, m, ws, [], h, staged, {==}, limit, guards)
  +eq = exact(paths, d, pg, end, 0, m, ws, [], h, {==})
  output(R.execute(d, False{}, pg, end, m, fuel), d, pg, out, xs, q, T.cost(D.rounds(paths, d, pg, end, 0, m)),
    D.build(d, pg, end, m, paths, guards, fuel, enough),
    (%Equal.sym(W.Wasm.Bytes, out, B.run(d, ws, xs), eq) : E.epoch(d, _, B.directory(xs), B.history(xs), q)
     B.all(width, hw, d, ws, xs, q, hd, cs, v0, vq, valid)))
