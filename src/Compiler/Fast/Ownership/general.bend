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
import ../Lookup/resident.bend as Singleton
import ../Lookup/ready.bend as Ready
import ../Lookup/probe.bend as Probe
import ../Hash/entry.bend as Hash
import ../Hash/state.bend as State
import ../Hash/sample.bend as Short

# Probe geometry and termination are independent of the value returned.
# The route is the sampled hash branch, selected by byte length.
def test(+p: D.HashPath, +im: R.Epoch, +k: List<&2, Word(8n)>, w: Nat) -> Data:
  S.P2(Ready.geometry(Hash.sampled{p}, im, k, w), {Singleton.pending(R.probe(im, k)) == False{} : Bool})

def address(p: D.HashPath, +im: R.Epoch, k: List<&2, Word(8n)>) -> U32:
  Probe.home(Hash.sampled{p}, im, k, Ready.pages(im))

def masked(+d: U32, +h: U32, +n: U32, shape: C.shape(d)) -> A.valid(d, State.mix(d, h, n)):
  +a = U32.add(h, n)
  +b = U32.add(a, U32.shrn(a, 11n))
  Q.index(d, U32.add(b, U32.shrn(b, 13n)), shape)

def bucket(+p: D.HashPath, +im: R.Epoch, +k: List<&2, Word(8n)>, h: C.shape(R.stride(im))) ->
  A.valid(R.stride(im), address(p, im, k)):
  +n = U32.from_nat(List.length(&2, Word(8n), k))
  +d = R.stride(im)
  masked(d, Short.hash(d, Ready.pages(im), H.temp(im, k), H.scratch(im), n, p), n, h)

def query(+p: D.HashPath, +im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +shape: C.shape(R.stride(im)), one: I.installed(R.stride(im), R.bytes(im), address(p, im, k)),
  h: test(p, im, k, w)) -> S.P2(R.prepared(im, k), A.valid(R.stride(im), R.slot(im, k))):
  (_, (_, (_, (_, v0)))) = shape
  (geometry, enough) = h
  +resident = Proof.visible(im, address(p, im, k), one)
  +ok = Singleton.singleton(Hash.sampled{p}, im, k, w, hw, geometry, enough, resident)
  +exact = U.fst({H.exact(32n, im, k, Ready.start(Hash.sampled{p}, im, k)) == Some{R.slot(im, k)} : Maybe<&2, U32>}, R.prepared(im, k), ok)
  (U.snd({H.exact(32n, im, k, Ready.start(Hash.sampled{p}, im, k)) == Some{R.slot(im, k)} : Maybe<&2, U32>}, R.prepared(im, k), ok),
    X.valid(30n, im, k, Ready.start(Hash.sampled{p}, im, k), R.slot(im, k), v0, resident, exact))

def entry(+p: D.HashPath, +im: R.Epoch, +k: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +id: U32, +b: U32, +a: U32, +n: U32, h: test(p, im, k, w),
  +eq: {address(p, im, k) == b : U32},
  span: {W.Wasm.read.bytes(U32.to_nat(n), R.bytes(im), a) == k : List<&2, Word(8n)>},
  row: M.record(R.stride(im), R.bytes(im), b, id, a, n)) ->
  S.P2({id == R.slot(im, k) : U32}, R.issued(im, k)):
  (geometry, enough) = h
  (+dir, (vi, (+nz, (link, (first, (size, _)))))) = row
  +same : {Ready.start(Hash.sampled{p}, im, k) == id : U32} = (%Equal.sym(U32, address(p, im, k), b, eq) : {M.bucket(R.bytes(im), _) == id : U32}; dir)
  +one : Singleton.resident(im, Ready.start(Hash.sampled{p}, im, k)) = (%Equal.sym(U32, Ready.start(Hash.sampled{p}, im, k), id, same) :
    Singleton.resident(im, _); Inr{(nz, (vi, link))})
  +ok = Singleton.singleton(Hash.sampled{p}, im, k, w, hw, geometry, enough, one)
  +exact = U.fst({H.exact(32n, im, k, Ready.start(Hash.sampled{p}, im, k)) == Some{R.slot(im, k)} : Maybe<&2, U32>}, R.prepared(im, k), ok)
  +sp : {R.spelling(im, id) == k : List<&2, Word(8n)>} =
    (%Equal.sym(U32, R.cell(im, 3, id), n, size) :
      {W.Wasm.read.bytes(U32.to_nat(_), R.bytes(im), R.cell(im, 2, id)) == k : List<&2, Word(8n)>}
      %Equal.sym(U32, R.cell(im, 2, id), a, first) :
        {W.Wasm.read.bytes(U32.to_nat(n), R.bytes(im), _) == k : List<&2, Word(8n)>}
      span)
  +v = R.slot(im, k)
  +e = Equal.trans(Maybe<&2, U32>, Some{id}, H.exact(32n, im, k, id), Some{v},
    Equal.sym(Maybe<&2, U32>, H.exact(32n, im, k, id), Some{id}, X.found(31n, im, k, id, nz, sp)),
    (%same : {H.exact(32n, im, k, _) == Some{v} : Maybe<&2, U32>}; exact))
  +hit = V.some.inj(U32, id, v, e)
  (hit, ((%hit : {U32.is_eq(_, 0) == False{} : Bool}; nz),
    (%hit : {R.spelling(im, _) == k : List<&2, Word(8n)>}; sp)))

def input(+im: R.Epoch, paths: List<&2, D.HashPath>, es: List<&2, R.Change<im>>, +w: Nat,
  +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match paths es:
    case Nil{} Nil{}: Unit
    case Con{+p, rest} Con{R.Change.insert{+e}, more}:
      +at = U32.sub(end, 4)
      +d = R.stride(im)
      +k = R.name(R.body(im, e))
      S.P2({T.row(at) == L.index(im, e) : U32}, S.P2(test(p, im, k, w),
        S.P2({address(p, im, k) == D.bucket(d, pg, at, prev, m, p) : U32},
          S.P2({W.Wasm.read.bytes(U32.to_nat(Sample.size(d, at, m)), R.bytes(im), T.start(d, at, m)) == k : List<&2, Word(8n)>},
            input(im, rest, more, w, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p))))))
    case _ _: Empty


def derive(+im: R.Epoch, +paths: List<&2, D.HashPath>, +es: List<&2, R.Change<im>>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes, +shape: C.shape(R.stride(im)),
  +eq: {R.bytes(im) == P.finish(paths, R.stride(im), pg, end, prev, m) : W.Wasm.Bytes},
  +off: Sites.offsets(paths, R.stride(im), pg, end, prev, m), +g: D.direct(paths, R.stride(im), pg, end, prev, m),
  h: input(im, paths, es, w, pg, end, prev, m)) -> O.arena(im, paths, es, pg, end, prev, m):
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
      +k = R.name(R.body(im, e))
      +cert = entry(p, im, k, w, hw, id, b, a, n, read, bucket, span,
        (%Equal.sym(W.Wasm.Bytes, R.bytes(im), out, eq) : M.record(d, _, b, id, a, n); kept))
      (row, (U.fst({id == R.slot(im, k) : U32}, R.issued(im, k), cert),
        (U.snd({id == R.slot(im, k) : U32}, R.issued(im, k), cert),
          derive(im, rest, more, w, hw, pg, at, id, next, shape, eq, tail, later, entries))))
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
  +path: D.HashPath, probe: test(path, P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), key, width),
  entries: input(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), paths,
    L.seed(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs, []), width, pg, end, 0, J.start(ws))) ->
  B.result(B.execute(d, False{}, pg, end, J.start(ws), fuel), d, False{}, scratch, budget, ds, key,
    Eval.Book.get(R.book(P.image(d, pg, scratch, budget, ds, end, J.start(ws), paths), xs), key)):
  +m = J.start(ws)
  +im = P.image(d, pg, scratch, budget, ds, end, m, paths)
  +off = O.offsets(width, hw, paths, d, pg, end, ws, shape, staged, limit, guards)
  +q = address(path, im, key)
  +vq = bucket(path, im, key, shape)
  +one = I.finish(paths, d, pg, end, 0, m, q, shape, vq, off, guards, Proof.zero(width, hw, d, ws, q, shape, staged, vq))
  +result = query(path, im, key, width, hw, shape, one, probe)
  +source = derive(im, paths, L.seed(im, xs, []), width, hw, pg, end, 0, m, shape, {==}, off, guards, entries)
  O.lookup(width, hw, d, pg, scratch, budget, ds, end, ws, paths, xs, key, fuel, shape, staged, limit, guards,
    enough, U.fst(R.prepared(im, key), A.valid(d, R.slot(im, key)), result),
    U.snd(R.prepared(im, key), A.valid(d, R.slot(im, key)), result), source)
