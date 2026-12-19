import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Book
import ../../../Wasm/impl.bend as W
import ../../../Eval/impl.bend as Eval
import ../../Machine/routines/prims.bend as Pr
import ../../Cir/module_valid.bend as V
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../need_big.bend as N
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Retrieval/spec.bend as R
import ../Build/columns.bend as C
import ../Build/direct.bend as D
import ../Build/spec.bend as T
import ../Build/result.bend as B
import ../Build/physical.bend as P
import ../Lookup/raw.bend as U
import ../Lookup/proof.bend as H
import ./source.bend as O
import ./epoch.bend as E
import ./bounds.bend as Q
import ./raw.bend as J

import ../Build/source.bend as Sites
import ../Build/sample.bend as Sample
import ../Writer/proof.bend as Writer
import ../Writer/geometry.bend as Geometry
import ../Packed/impl.bend as Packed
import ../Native/impl.bend as Native
import ../../Cir/simulation_memory_bytes.bend as Y

import ./metadata.bend as M
import ./word.bend as X
import ./forest.bend as F

import ./resident.bend as I

# The mask obeys the same range and alignment rules for a read as
# it does during insertion, independently of the sampled word.

def home(+im: R.Epoch, +k: List<&2, Word(8n)>, shape: C.shape(R.stride(im))) -> A.valid(R.stride(im), U.home(im, k)):
  +v = Packed.load(H.temp(im, k), H.scratch(im))
  +a = U32.add(U32.add(U32.add(v, U32.shln(v, 5n)), v), 4)
  +b = U32.add(a, U32.shrn(a, 11n))
  Q.index(R.stride(im), U32.add(b, U32.shrn(b, 13n)), shape)

def zero(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +ws: List<&2, L.Store>, +q: U32,
  shape: C.shape(d), staged: E.staged(w, hw, d, ws), vq: A.valid(d, q)) ->
  I.installed(d, J.start(ws), q):
  (hd, (cols, (zero, _))) = shape
  Inl{(%zero : {Packed.load(J.start(ws), U32.add(q, _)) == 0 : U32}
    F.start(ws, L.addr(d, 0, q), E.clear(w, hw, d, 0, q, ws, hd, Geometry.prefix(d, 10n, 8n, cols, Unit{}), {==}, vq, staged)))}

def visible(+im: R.Epoch, +q: U32, h: I.installed(R.stride(im), R.bytes(im), q)) ->
  X.resident(im, M.bucket(R.bytes(im), q)):
  match h:
    case Inl{z}: Inl{z}
    case Inr{(_, (vi, (nz, (link, _))))}: Inr{(nz, (vi, link))}

# The source spans are checked against the arena. The caller does not
# supply final handles, directory cells, links, rows or a lookup result.
def input(+im: R.Epoch, paths: List<&2, D.HashPath>, es: List<&2, R.Change<im>>, +w: Nat,
  +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match paths es:
    case Nil{} Nil{}: Unit
    case Con{+p, rest} Con{R.Change.insert{+e}, more}:
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +k = R.name(R.body(im, e))
      S.P2({T.row(at) == L.index(im, e) : U32}, S.P2(X.readable(im, k, w),
        S.P2({U.home(im, k) == D.bucket(d, pg, at, prev, m, p) : U32},
          S.P2({W.Wasm.read.bytes(U32.to_nat(Sample.size(d, at, m)), R.bytes(im), T.start(d, at, m)) == k : List<&2, Word(8n)>},
            input(im, rest, more, w, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p))))))
    case _ _: Empty

def present(+im: R.Epoch, +k: List<&2, Word(8n)>, +id: U32, +b: U32, +a: U32, +n: U32, +w: Nat,
  read: X.readable(im, k, w), eq: {U.home(im, k) == b : U32},
  span: {W.Wasm.read.bytes(U32.to_nat(n), R.bytes(im), a) == k : List<&2, Word(8n)>},
  h: M.record(R.stride(im), R.bytes(im), b, id, a, n)) -> X.present(im, k, id, w):
  (first, (_, (nz, (_, (start, (size, _)))))) = h
  (read, ((%Equal.sym(U32, U.home(im, k), b, eq) : {M.bucket(R.bytes(im), _) == id : U32}; first),
    (nz, (%Equal.sym(U32, R.cell(im, 3, id), n, size) :
      {W.Wasm.read.bytes(U32.to_nat(_), R.bytes(im), R.cell(im, 2, id)) == k : List<&2, Word(8n)>}
      %Equal.sym(U32, R.cell(im, 2, id), a, start) :
        {W.Wasm.read.bytes(U32.to_nat(n), R.bytes(im), _) == k : List<&2, Word(8n)>}
      span))))

def derive(+im: R.Epoch, +paths: List<&2, D.HashPath>, +es: List<&2, R.Change<im>>, +w: Nat,
  +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +shape: C.shape(R.stride(im)),
  +eq: {R.bytes(im) == P.finish(paths, R.stride(im), pg, end, prev, m) : W.Wasm.Bytes},
  +off: Sites.offsets(paths, R.stride(im), pg, end, prev, m), +g: D.direct(paths, R.stride(im), pg, end, prev, m),
  h: input(im, paths, es, w, pg, end, prev, m)) -> X.source(im, paths, es, w, pg, end, prev, m):
  match paths es:
    case Nil{} Nil{}: Unit{}
    case Con{+p, +rest} Con{R.Change.insert{+e}, +more}:
      (va, (vi, (vb, tail))) = off
      (_, (ok, later)) = g
      (row, (read, (bucket, (span, entries)))) = h
      +d = R.stride(im)
      +at = U32.sub(end, 4)
      +id = D.slot(d, m)
      +b = D.bucket(d, pg, at, prev, m, p)
      +a = T.start(d, at, m)
      +n = Sample.size(d, at, m)
      +next = D.next(d, pg, at, prev, m, p)
      +out = P.finish(rest, d, pg, at, id, next)
      +made = I.insert(d, pg, at, prev, m, p, shape, (va, (vi, vb)), ok)
      +kept = I.persist(rest, d, pg, at, id, next, b, id, a, n, shape, vb, tail, later, made)
      (row, (present(im, R.name(R.body(im, e)), id, b, a, n, w, read, bucket, span,
        (%Equal.sym(W.Wasm.Bytes, R.bytes(im), out, eq) : M.record(d, _, b, id, a, n); kept)),
        derive(im, rest, more, w, pg, at, id, next, shape, eq, tail, later, entries)))
    case Nil{} Con{_, _}: h
    case Con{_, _} Nil{}: h
    case Con{_, _} Con{R.Change.delete{_}, _}: h
    case Con{_, _} Con{R.Change.replace{_}, _}: h

def lookup(+width: Nat, +hw: {width == Z.H.W(32n) : Nat}, +d: U32, +pg: U32, +scratch: U32, +budget: Nat,
  +ds: List<&2, Book.Def>, +end: U32, +ws: List<&2, L.Store>, +paths: List<&2, D.HashPath>,
  +xs: List<&2, R.Entry<P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths)>>,
  +key: List<&2, Word(8n)>, +fuel: Nat, +shape: C.shape(d), +staged: E.staged(width, hw, d, ws),
  +limit: Q.inclusive(d, end), +guards: D.direct(paths, d, pg, end, 0, J.start(ws)),
  enough: N.Le(T.cost(D.rounds(paths, d, pg, end, 0, J.start(ws))), fuel),
  query: X.readable(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), key, width),
  entries: input(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), paths,
    L.seed(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs, []), width, pg, end, 0, J.start(ws))) ->
  B.result(B.execute(d, False{}, pg, end, J.start(ws), fuel), d, False{}, scratch, budget, ds, key,
    Eval.Book.get(R.book(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs), key)):
  +m = J.start(ws)
  +im = P.image(d, pg, scratch, budget, ds, end, m, paths)
  +off = O.offsets(width, hw, paths, d, pg, end, ws, shape, staged, limit, guards)
  +q = U.home(im, key)
  +vq = home(im, key, shape)
  +resident = I.finish(paths, d, pg, end, 0, m, q, shape, vq, off, guards, zero(width, hw, d, ws, q, shape, staged, vq))
  X.lookup(width, hw, d, pg, scratch, budget, ds, end, ws, paths, xs, key, fuel, shape, staged, limit, guards,
    enough, query, visible(im, q, resident),
    derive(im, paths, L.seed(im, xs, []), width, pg, end, 0, m, shape, {==}, off, guards, entries))
