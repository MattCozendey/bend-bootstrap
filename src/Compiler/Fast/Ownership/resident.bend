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

def installed(+d: U32, +m: W.Wasm.Bytes, +q: U32) -> Data:
  +i = M.bucket(m, q)
  Either<&2, &2, {i == 0 : U32}, M.record(d, m, q, i, L.load(d, m, 2, i), L.load(d, m, 3, i))>

def positive(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, g: D.ok(d, pg, at, prev, m, p)) ->
  {U32.is_eq(D.slot(d, m), 0) == False{} : Bool}:
  (_, (_, (_, (_, nz)))) = g
  M.nonzero(U32.is_zero(D.slot(d, m)), nz)

def bound(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, g: D.ok(d, pg, at, prev, m, p)) ->
  {U32.is_zero(T.eqz(T.row(at))) == True{} : Bool}:
  (_, (_, (_, ((_, (_, (live, _))), _)))) = g
  live
def insert(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, +shape: C.shape(d),
  +off: P.offsets(d, pg, at, prev, m, p), +g: D.ok(d, pg, at, prev, m, p)) ->
  M.record(d, D.next(d, pg, at, prev, m, p), D.bucket(d, pg, at, prev, m, p), D.slot(d, m), T.start(d, at, m), Sample.size(d, at, m)):
  (+va, (+vi, last)) = off
  +id = D.slot(d, m)
  +b = D.bucket(d, pg, at, prev, m, p)
  +vb : A.valid(d, b) = last
  +a = T.start(d, at, m)
  +n = Sample.size(d, at, m)
  +old = M.prior(d, pg, at, prev, m, p)
  +out = D.next(d, pg, at, prev, m, p)
  +z = M.prior_zero(d, pg, at, prev, m, p, shape, off, g)
  +row = P.change(True{}, d, pg, at, prev, m, p, id, shape, vi, off, Y.U32.is_eq.refl(id))
  (M.head(d, at, m, b, id, a, n, old, shape, va, vi, vb), (vi, (positive(d, pg, at, prev, m, p, g),
    (Equal.trans(U32, L.load(d, out, 1, id), old, 0, M.next(d, at, m, b, id, a, n, old, shape, va, vi, vb), z),
      (M.start(d, at, m, b, id, a, n, old, shape, va, vi, vb),
        (M.length(d, at, m, b, id, a, n, old, shape, va, vi, vb),
          (%Equal.sym(U32, P.word(d, id, out), T.row(at), row) : {U32.is_zero(T.eqz(_)) == True{} : Bool}
            bound(d, pg, at, prev, m, p, g))))))))

def retain(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, +shape: C.shape(d),
  +off: P.offsets(d, pg, at, prev, m, p), +g: D.ok(d, pg, at, prev, m, p), +q: U32, +i: U32, +start: U32, +len: U32,
  +vq: A.valid(d, q), h: M.record(d, m, q, i, start, len)) ->
  M.record(d, D.next(d, pg, at, prev, m, p), q, i, start, len):
  (+va, (+vi, last)) = off
  (+first, (+valid, (+nz, (link, (a0, (n0, was)))))) = h
  +id = D.slot(d, m)
  +b = D.bucket(d, pg, at, prev, m, p)
  +vb : A.valid(d, b) = last
  +a = T.start(d, at, m)
  +n = Sample.size(d, at, m)
  +old = M.prior(d, pg, at, prev, m, p)
  +out = D.next(d, pg, at, prev, m, p)
  +ne = M.distinct(q, b, i, m, first, nz, M.empty(d, pg, at, prev, m, p, g))
  +live : {U32.is_zero(T.eqz(P.word(d, i, m))) == True{} : Bool} = was
  +away = M.other(d, pg, at, prev, m, p, i, shape, valid, off, g, live)
  +row = P.change(False{}, d, pg, at, prev, m, p, i, shape, valid, off, P.zero(i, id, away))
  (Equal.trans(U32, M.bucket(out, q), M.bucket(m, q), i,
    M.keep_head(d, at, m, b, id, a, n, old, shape, va, vi, vb, q, vq, ne), first), (valid, (nz,
    (Equal.trans(U32, L.load(d, out, 1, i), L.load(d, m, 1, i), 0,
      M.keep_next(d, at, m, b, id, a, n, old, shape, va, vi, vb, i, valid, nz, away), link),
      (Equal.trans(U32, L.load(d, out, 2, i), L.load(d, m, 2, i), start,
        M.keep_start(d, at, m, b, id, a, n, old, shape, va, vi, vb, i, valid, nz, away), a0),
        (Equal.trans(U32, L.load(d, out, 3, i), L.load(d, m, 3, i), len,
          M.keep_length(d, at, m, b, id, a, n, old, shape, va, vi, vb, i, valid, nz, away), n0),
          (%Equal.sym(U32, P.word(d, i, out), P.word(d, i, m), row) : {U32.is_zero(T.eqz(_)) == True{} : Bool}
            live)))))))


def hold(+d: U32, +m: W.Wasm.Bytes, +q: U32, +i: U32, +a: U32, +n: U32,
  h: M.record(d, m, q, i, a, n)) -> installed(d, m, q):
  (+eq, (vi, (nz, (link, (_, (_, live)))))) = h
  Inr{(%Equal.sym(U32, M.bucket(m, q), i, eq) :
    M.record(d, m, q, _, L.load(d, m, 2, _), L.load(d, m, 3, _))
    (eq, (vi, (nz, (link, ({==}, ({==}, live)))))))}

def pass(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, +shape: C.shape(d),
  +off: P.offsets(d, pg, at, prev, m, p), +g: D.ok(d, pg, at, prev, m, p), +q: U32, +vq: A.valid(d, q), h: installed(d, m, q),
  unchanged: {M.bucket(D.next(d, pg, at, prev, m, p), q) == M.bucket(m, q) : U32}) ->
  installed(d, D.next(d, pg, at, prev, m, p), q):
  match h:
    case Inl{z}: Inl{Equal.trans(U32, M.bucket(D.next(d, pg, at, prev, m, p), q), M.bucket(m, q), 0, unchanged, z)}
    case Inr{rec}:
      +i = M.bucket(m, q)
      +a = L.load(d, m, 2, i)
      +n = L.load(d, m, 3, i)
      hold(d, D.next(d, pg, at, prev, m, p), q, i, a, n, retain(d, pg, at, prev, m, p, shape, off, g, q, i, a, n, vq, rec))
def advance(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, +shape: C.shape(d),
  +off: P.offsets(d, pg, at, prev, m, p), +g: D.ok(d, pg, at, prev, m, p), +q: U32, +vq: A.valid(d, q), +h: installed(d, m, q)) ->
  installed(d, D.next(d, pg, at, prev, m, p), q):
  (+va, (+vi, last)) = off
  +id = D.slot(d, m)
  +b = D.bucket(d, pg, at, prev, m, p)
  +vb : A.valid(d, b) = last
  +a = T.start(d, at, m)
  +n = Sample.size(d, at, m)
  +old = M.prior(d, pg, at, prev, m, p)
  +out = D.next(d, pg, at, prev, m, p)
  F.split(U32.is_eq(q, b), installed(d, out, q),
    same =>
      %Equal.sym(U32, q, b, Y.U32.eq(q, b, same)) : installed(d, out, _)
      hold(d, out, b, id, a, n, insert(d, pg, at, prev, m, p, shape, off, g)),
    diff =>
      pass(d, pg, at, prev, m, p, shape, off, g, q, vq, h,
        M.keep_head(d, at, m, b, id, a, n, old, shape, va, vi, vb, q, vq, diff)))


def finish(+paths: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  +q: U32, +shape: C.shape(d), +vq: A.valid(d, q), off: Sites.offsets(paths, d, pg, end, prev, m),
  g: D.direct(paths, d, pg, end, prev, m), h: installed(d, m, q)) ->
  installed(d, P.finish(paths, d, pg, end, prev, m), q):
  match paths:
    case Nil{}: h
    case Con{+p, +rest}:
      (va, (vi, (vb, tail))) = off
      (_, (ok, later)) = g
      +at = U32.sub(end, 4)
      finish(rest, d, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p), q, shape, vq, tail, later,
        advance(d, pg, at, prev, m, p, shape, (va, (vi, vb)), ok, q, vq, h))

def persist(+paths: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  +q: U32, +i: U32, +a: U32, +n: U32, +shape: C.shape(d), +vq: A.valid(d, q),
  off: Sites.offsets(paths, d, pg, end, prev, m), g: D.direct(paths, d, pg, end, prev, m),
  h: M.record(d, m, q, i, a, n)) -> M.record(d, P.finish(paths, d, pg, end, prev, m), q, i, a, n):
  match paths:
    case Nil{}: h
    case Con{+p, +rest}:
      (va, (vi, (vb, tail))) = off
      (_, (ok, later)) = g
      +at = U32.sub(end, 4)
      persist(rest, d, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, p), q, i, a, n, shape, vq, tail, later,
        retain(d, pg, at, prev, m, p, shape, (va, (vi, vb)), ok, q, i, a, n, vq, h))
