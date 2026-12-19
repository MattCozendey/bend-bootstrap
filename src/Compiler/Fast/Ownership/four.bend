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

import ./certified.bend as Proof
import ../Lookup/compare.bend as Bytes
import ../../Cir/simulation_start_memory.bend as Init
import ../../Cir/simulation_relation.bend as Relation
import ../../Cir/simulation_write_frame.bend as Frame

import ./staging.bend as Stage

def input(+im: R.Epoch, paths: List<&2, D.HashPath>, es: List<&2, R.Change<im>>, +w: Nat,
  +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match paths es:
    case Nil{} Nil{}: Unit
    case Con{+p, rest} Con{R.Change.insert{+e}, more}:
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +k = R.name(R.body(im, e))
      +a = T.start(d, at, m)
      S.P2({T.row(at) == L.index(im, e) : U32}, S.P2(X.readable(im, k, w),
        S.P2({p == D.pair{} : D.HashPath}, S.P2({Sample.size(d, at, m) == 4 : U32},
          S.P2(Stage.safe(w, d, a), S.P2({Bytes.octets(Packed.load(m, a)) == k : List<&2, Word(8n)>},
            input(im, rest, more, w, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p))))))))
    case _ _: Empty

def unchanged(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +paths: List<&2, D.HashPath>, +d: U32, +pg: U32,
  +end: U32, +prev: U32, +m: W.Wasm.Bytes, +a: U32, +n: U32, +k: List<&2, Word(8n)>, +shape: C.shape(d),
  off: Sites.offsets(paths, d, pg, end, prev, m), safe: Stage.safe(w, d, a), size: {n == 4 : U32},
  eq: {Bytes.octets(Packed.load(m, a)) == k : List<&2, Word(8n)>}) ->
  {W.Wasm.read.bytes(U32.to_nat(n), P.finish(paths, d, pg, end, prev, m), a) == k : List<&2, Word(8n)>}:
  +out = P.finish(paths, d, pg, end, prev, m)
  %Equal.sym(U32, n, 4, size) : {W.Wasm.read.bytes(U32.to_nat(_), out, a) == k : List<&2, Word(8n)>}
  %Equal.sym(List<&2, Word(8n)>, W.Wasm.read.bytes(4n, out, a), Relation.RB(4n, out, a), Frame.rb.read(4n, out, a)) :
    {_ == k : List<&2, Word(8n)>}
  %Bytes.load(out, a) : {_ == k : List<&2, Word(8n)>}
  %Equal.sym(U32, Packed.load(out, a), Packed.load(m, a), Stage.stable(w, hw, paths, d, pg, end, prev, m, a, shape, off, safe)) :
    {Bytes.octets(_) == k : List<&2, Word(8n)>}
  eq

def prove(+im: R.Epoch, +paths: List<&2, D.HashPath>, +es: List<&2, R.Change<im>>, +w: Nat,
  +hw: {w == Z.H.W(32n) : Nat}, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +shape: C.shape(R.stride(im)),
  +eq: {R.bytes(im) == P.finish(paths, R.stride(im), pg, end, prev, m) : W.Wasm.Bytes},
  +off: Sites.offsets(paths, R.stride(im), pg, end, prev, m),
  h: input(im, paths, es, w, pg, end, prev, m)) -> Proof.input(im, paths, es, w, pg, end, prev, m):
  match paths es:
    case Nil{} Nil{}: Unit{}
    case Con{+p, +rest} Con{R.Change.insert{+e}, +more}:
      (_, (_, (_, tail))) = off
      (row, (+read, (pair, (+size, (safe, (+span, entries)))))) = h
      +d = R.stride(im)
      +at = U32.sub(end, 4)
      +a = T.start(d, at, m)
      +n = Sample.size(d, at, m)
      +k = R.name(R.body(im, e))
      +out = P.finish(p <> rest, d, pg, end, prev, m)
      (row, (read,
        ((%Equal.sym(D.HashPath, p, D.pair{}, pair) : {U.home(im, k) == D.bucket(d, pg, at, prev, m, _) : U32}
          Stage.home(im, k, w, hw, m, a, n, read, span, size)),
          ((%Equal.sym(W.Wasm.Bytes, R.bytes(im), out, eq) :
             {W.Wasm.read.bytes(U32.to_nat(n), _, a) == k : List<&2, Word(8n)>}
            unchanged(w, hw, p <> rest, d, pg, end, prev, m, a, n, k, shape, off, safe, size, span)),
            prove(im, rest, more, w, hw, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p), shape, eq, tail, entries)))))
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
  Proof.lookup(width, hw, d, pg, scratch, budget, ds, end, ws, paths, xs, key, fuel, shape, staged, limit, guards,
    enough, query, prove(im, paths, L.seed(im, xs, []), width, hw, pg, end, 0, m, shape, {==}, off, entries))
