import Base
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Writer/geometry.bend as G
import ../Build/columns.bend as C
import ../Build/direct.bend as D
import ../Build/spec.bend as T
import ../Build/sites.bend as U
import ../Build/result.bend as B
import ../Build/physical.bend as P
import ../Build/source.bend as H
import ../Retrieval/spec.bend as R
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as Book
import ../../../Eval/impl.bend as Eval
import ../../need_big.bend as N
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_steps.bend as S
import ./build.bend as O
import ./epoch.bend as E
import ./forest.bend as F
import ./bounds.bend as Q
import ./raw.bend as J

def walk(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>,
  +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +ws: List<&2, L.Store>, +xs: List<&2, O.Action>,
  +h: C.shape(d), +valid: O.valid(width, hw, d, ws, xs), +eq: {m == O.run(d, ws, xs) : W.Wasm.Bytes},
  +limit: Q.inclusive(d, end), guards: D.direct(paths, d, pg, end, prev, m)) ->
  H.offsets(paths, d, pg, end, prev, m):
  match paths:
    case Nil{}: Unit{}
    case Con{+w, +rest}:
      (nz, (ok, more)) = guards
      +at = U32.sub(end, 4)
      +va = Q.previous(d, end, limit, nz)
      +vb = Q.bucket(d, pg, at, prev, m, w, h)
      +lt = Q.capacity(d, pg, at, prev, m, w, ok)
      +id = D.slot(d, m)
      +vi = J.slot(width, hw, d, m, ws, xs, h, valid, eq, lt)
      +bound : {U32.is_lt(U32.add(L.load(d, O.run(d, ws, xs), 1, 0), 4), d) == True{} : Bool} = (%J.same(d, m, ws, xs, h, eq) : {U32.is_lt(_, d) == True{} : Bool}; lt)
      (va, (vi, (vb, walk(width, hw, rest, d, pg, at, id, D.next(d, pg, at, prev, m, w), ws, J.step(d, pg, at, prev, m, w, xs),
        h, ((vi, va), (vi, ((vb, bound), valid))), J.one(d, pg, at, prev, w, ws, xs, m, h, eq), Q.next(d, at, va), more))))

def offsets(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>,
  +d: U32, +pg: U32, +end: U32, +ws: List<&2, L.Store>,
  shape: C.shape(d), staged: E.staged(w, hw, d, ws), limit: Q.inclusive(d, end),
  guards: D.direct(paths, d, pg, end, 0, J.start(ws))) ->
  H.offsets(paths, d, pg, end, 0, J.start(ws)):
  walk(w, hw, paths, d, pg, end, 0, J.start(ws), ws, [], shape, staged, {==}, limit, guards)

# Only the source arena and spelling correspondence cross the boundary.
# All alignment, directory, site and row geometry comes from execution.
def arena(+im: R.Epoch, paths: List<&2, D.HashPath>, es: List<&2, R.Change<im>>,
  +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match paths es:
    case Nil{} Nil{}: Unit
    case Con{+w, rest} Con{R.Change.insert{+e}, more}:
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +key = R.name(R.body(im, e))
      S.P2({T.row(at) == L.index(im, e) : U32},
        S.P2({D.slot(d, m) == R.slot(im, key) : U32}, S.P2(R.issued(im, key),
          arena(im, rest, more, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, w)))))
    case _ _: Empty

def align(+im: R.Epoch, +paths: List<&2, D.HashPath>, +es: List<&2, R.Change<im>>,
  +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  source: arena(im, paths, es, pg, end, prev, m), off: H.offsets(paths, R.stride(im), pg, end, prev, m)) ->
  P.aligned(im, paths, es, pg, end, prev, m):
  match paths es:
    case Nil{} Nil{}: Unit{}
    case Con{+w, +rest} Con{R.Change.insert{+e}, +more}:
      (row, (slot, (issued, later))) = source
      (va, (vi, (vb, tail))) = off
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      ((va, (vi, vb)), (row, (slot, (issued, align(im, rest, more, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, w), later, tail)))))
    case Nil{} Con{_, _}: source
    case Con{_, _} Nil{}: source
    case Con{_, _} Con{R.Change.delete{_}, _}: source
    case Con{_, _} Con{R.Change.replace{_}, _}: source

def blank(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +d: U32, +ws: List<&2, L.Store>, +q: U32,
  h: C.shape(d), staged: E.staged(width, hw, d, ws), vq: A.valid(d, q)) ->
  {P.word(d, q, J.start(ws)) == 0 : U32}:
  (hd, (cs, _)) = h
  F.start(ws, L.addr(d, 4, q), E.clear(width, hw, d, 4, q, ws, hd, G.prefix(d, 10n, 8n, cs, Unit{}), {==}, vq, staged))

def lookup(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +d: U32, +pg: U32, +scratch: U32, +budget: Nat,
  +ds: List<&2, Book.Def>, +end: U32, +ws: List<&2, L.Store>, +paths: List<&2, D.HashPath>,
  +xs: List<&2, R.Entry<P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths)>>,
  +key: List<&2, Word(8n)>, +fuel: Nat, +shape: C.shape(d), +staged: E.staged(width, hw, d, ws),
  limit: Q.inclusive(d, end), +guards: D.direct(paths, d, pg, end, 0, J.start(ws)),
  enough: N.Le(T.cost(D.rounds(paths, d, pg, end, 0, J.start(ws))), fuel),
  ready: R.prepared(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), key),
  +valid: A.valid(d, R.slot(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), key)),
  source: arena(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), paths,
    L.seed(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs, []), pg, end, 0, J.start(ws))) ->
  B.result(B.execute(d, False{}, pg, end, J.start(ws), fuel), d, False{}, scratch, budget, ds, key,
    Eval.Book.get(R.book(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs), key)):
  +m = J.start(ws)
  +im = P.image(d, pg, scratch, budget, ds, end, m, paths)
  +off = offsets(width, hw, paths, d, pg, end, ws, shape, staged, limit, guards)
  P.lookup(d, pg, scratch, budget, ds, end, m, paths, xs, key, fuel, shape, guards, enough, ready, valid,
    blank(width, hw, d, ws, R.slot(im, key), shape, staged, valid),
    align(im, paths, L.seed(im, xs, []), pg, end, 0, m, source, off))

# Prepared-site retrieval has no query, probe or spelling premise.
def resolve(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>,
  +d: U32, +pg: U32, +end: U32, +ws: List<&2, L.Store>, +n: Nat,
  +shape: C.shape(d), staged: E.staged(width, hw, d, ws), limit: Q.inclusive(d, end),
  +guards: D.direct(paths, d, pg, end, 0, J.start(ws)), taken: H.present(paths, n),
  +fuel: Nat, enough: N.Le(T.cost(D.rounds(paths, d, pg, end, 0, J.start(ws))), fuel),
  +k: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>,
  +loc: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>) ->
  H.result(B.execute(d, False{}, pg, end, J.start(ws), fuel), d, U.offset(n, end), k, ls, r, stk, loc, cs):
  H.run(paths, d, pg, end, J.start(ws), n, shape,
    offsets(width, hw, paths, d, pg, end, ws, shape, staged, limit, guards),
    guards, taken, fuel, enough, k, ls, r, stk, loc, cs)
