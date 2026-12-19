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

# One successful fresh-bucket iteration, including counter, name span,
# previous link, visible row and prepared site. Most recent store first.
def stores(+d: U32, +b: U32, +id: U32, +at: U32, a: U32, n: U32, old: U32) -> List<&2, L.Store>:
  [L.Store{L.addr(d, 9, at), id}, L.Store{L.addr(d, 4, id), T.row(at)},
    L.Store{U32.add(b, 0), id}, L.Store{L.addr(d, 1, id), old},
    L.Store{L.addr(d, 3, id), n}, L.Store{L.addr(d, 2, id), a}, L.Store{U32.add(0, d), id}]

def bucket(m: W.Wasm.Bytes, b: U32) -> U32:
  Packed.load(m, U32.add(b, 0))

def record(+d: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, a: U32, n: U32) -> Data:
  S.P2({bucket(m, b) == id : U32}, S.P2(A.valid(d, id), S.P2({U32.is_eq(id, 0) == False{} : Bool},
    S.P2({L.load(d, m, 1, id) == 0 : U32}, S.P2({L.load(d, m, 2, id) == a : U32},
      S.P2({L.load(d, m, 3, id) == n : U32}, {U32.is_zero(T.eqz(P.word(d, id, m))) == True{} : Bool}))))))

def prior(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath) -> U32:
  +a = T.start(d, at, m)
  +n = Sample.size(d, at, m)
  +b = D.bucket(d, pg, at, prev, m, p)
  Sample.allocate_v2(d, pg, at, prev, m, a, n, b, D.x(n, p), D.y(a, n, p), bucket(m, b))

def nonzero(+b: Bool, h: {U32.is_zero(Bool.to_u32(b)) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool}, N.false_ne_true(h))

def empty(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath,
  g: D.ok(d, pg, at, prev, m, p)) -> {bucket(m, D.bucket(d, pg, at, prev, m, p)) == 0 : U32}:
  (_, ((_, (_, (z, _))), _)) = g
  +x = bucket(m, D.bucket(d, pg, at, prev, m, p))
  Y.U32.eq(x, 0, Q.taken(U32.is_zero(x), z))

def other(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, +i: U32,
  +shape: C.shape(d), vi: A.valid(d, i), h: P.offsets(d, pg, at, prev, m, p),
  g: D.ok(d, pg, at, prev, m, p), live: {U32.is_zero(T.eqz(P.word(d, i, m))) == True{} : Bool}) ->
  {U32.is_eq(i, D.slot(d, m)) == False{} : Bool}:
  (_, (vid, vb)) = h
  (_, (_, (_, ((_, (_, (_, (_, z)))), _)))) = g
  +id = D.slot(d, m)
  +b = D.bucket(d, pg, at, prev, m, p)
  +a = T.start(d, at, m)
  +n = Sample.size(d, at, m)
  P.zero(id, i, Sites.other(U32.is_eq(id, i), d, m, D.names(d, pg, at, prev, m, p), id, i, P.word(d, i, m),
    C.metadata(d, i, id, b, a, n, prior(d, pg, at, prev, m, p), shape, vi, vid, vb), z, live, {==}, {==}))

def distinct(+x: U32, +y: U32, +id: U32, +m: W.Wasm.Bytes, first: {bucket(m, x) == id : U32},
  nz: {U32.is_eq(id, 0) == False{} : Bool}, vacant: {bucket(m, y) == 0 : U32}) -> {U32.is_eq(x, y) == False{} : Bool}:
  Y.U32.ne(x, y, e => Y.ne.lit(id, 0, nz, Equal.trans(U32, id, bucket(m, x), 0,
    Equal.sym(U32, bucket(m, x), id, first), (%Equal.sym(U32, x, y, e) : {bucket(m, _) == 0 : U32}; vacant))))

def geo(+d: U32, +a: U32, +i: U32, +b: U32, +j: U32, h: C.shape(d), vi: A.valid(d, i), vj: A.valid(d, j),
  ha: {U32.is_lt(a, 8) == True{} : Bool}, hb: {U32.is_lt(b, 8) == True{} : Bool},
  ne: A.distinct(U32.is_eq(a, b), i, j)) -> Y.Disj4(L.addr(d, a, i), L.addr(d, b, j)):
  (hd, (cols, _)) = h
  Geometry.geometry(d, Z.H.W(32n), {==}, hd, Geometry.prefix(d, 10n, 8n, cols, Unit{}))(a, i, b, j, ha, hb, vi, vj, ne)

def site(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +a: U32, +i: U32, +at: U32,
  h: C.shape(d), vi: A.valid(d, i), va: A.valid(d, at), ha: {U32.is_lt(a, 8) == True{} : Bool}) ->
  Y.Disj4(L.addr(d, a, i), L.addr(d, 9, at)):
  (+hd, (+cols, _)) = h
  E.outside(w, hw, d, a, i, L.addr(d, 9, at), hd, Geometry.prefix(d, 10n, 8n, cols, Unit{}), ha, vi,
    E.site(w, hw, d, at, hd, cols, va))

def prior_zero(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +p: D.HashPath, +shape: C.shape(d),
  h: P.offsets(d, pg, at, prev, m, p), g: D.ok(d, pg, at, prev, m, p)) -> {prior(d, pg, at, prev, m, p) == 0 : U32}:
  (_, (_, (+zero, (+unit, v0)))) = shape
  (_, (+vid, last)) = h
  +id = D.slot(d, m)
  +b = D.bucket(d, pg, at, prev, m, p)
  +vb : A.valid(d, b) = last
  +pre : List<&2, L.Store> = [L.Store{L.addr(d, 3, id), Sample.size(d, at, m)},
    L.Store{L.addr(d, 2, id), T.start(d, at, m)}, L.Store{U32.add(0, d), id}]
  Equal.trans(U32, prior(d, pg, at, prev, m, p), bucket(m, b), 0,
    (%zero : {Packed.load(L.flush(m, pre), U32.add(b, _)) == Packed.load(m, U32.add(b, _)) : U32}
     Writer.untouched(pre, m, L.addr(d, 0, b), (geo(d, 0, b, 3, id, shape, vb, vid, {==}, {==}, Unit{}),
      (geo(d, 0, b, 2, id, shape, vb, vid, {==}, {==}, Unit{}),
      ((%unit : Y.Disj4(L.addr(d, 0, b), U32.add(0, _)); geo(d, 0, b, 1, 0, shape, vb, v0, {==}, {==}, Unit{})),
      Unit{}))))), empty(d, pg, at, prev, m, p, g))

def head(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b)) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), U32.add(b, 0)) == id : U32}:
  (_, (_, (+zero, _))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  Writer.reached(ws, m, U32.add(b, 0), id,
    Inr{((%zero : Y.Disj4(U32.add(b, _), L.addr(d, 9, at)); site(Z.H.W(32n), {==}, d, 0, b, at, shape, vb, vat, {==})), Inr{((%zero : Y.Disj4(U32.add(b, _), L.addr(d, 4, id)); geo(d, 0, b, 4, id, shape, vb, vid, {==}, {==}, Unit{})), Inl{({==}, {==})})})})

def keep_head(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b),
  +q: U32, +vq: A.valid(d, q), +diff: {U32.is_eq(q, b) == False{} : Bool}) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), U32.add(q, 0)) == Packed.load(m, U32.add(q, 0)) : U32}:
  (_, (_, (+zero, (+unit, v0)))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  %zero : {Packed.load(L.flush(m, ws), U32.add(q, _)) == Packed.load(m, U32.add(q, _)) : U32}
  Writer.untouched(ws, m, L.addr(d, 0, q),
    (site(Z.H.W(32n), {==}, d, 0, q, at, shape, vq, vat, {==}),
      (geo(d, 0, q, 4, id, shape, vq, vid, {==}, {==}, Unit{}),
      ((%zero : Y.Disj4(L.addr(d, 0, q), U32.add(b, _)); geo(d, 0, q, 0, b, shape, vq, vb, {==}, {==}, diff)),
      (geo(d, 0, q, 1, id, shape, vq, vid, {==}, {==}, Unit{}),
      (geo(d, 0, q, 3, id, shape, vq, vid, {==}, {==}, Unit{}),
      (geo(d, 0, q, 2, id, shape, vq, vid, {==}, {==}, Unit{}),
      ((%unit : Y.Disj4(L.addr(d, 0, q), U32.add(0, _)); geo(d, 0, q, 1, 0, shape, vq, v0, {==}, {==}, Unit{})),
      Unit{}))))))))

def next(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b)) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), L.addr(d, 1, id)) == old : U32}:
  (_, (_, (+zero, _))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  Writer.reached(ws, m, L.addr(d, 1, id), old,
    Inr{(site(Z.H.W(32n), {==}, d, 1, id, at, shape, vid, vat, {==}),
      Inr{(geo(d, 1, id, 4, id, shape, vid, vid, {==}, {==}, Unit{}),
      Inr{((%zero : Y.Disj4(L.addr(d, 1, id), U32.add(b, _)); geo(d, 1, id, 0, b, shape, vid, vb, {==}, {==}, Unit{})),
      Inl{({==}, {==})})})})})

def keep_next(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b),
  +i: U32, +vi: A.valid(d, i), +nz: {U32.is_eq(i, 0) == False{} : Bool},
  +away: {U32.is_eq(i, id) == False{} : Bool}) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), L.addr(d, 1, i)) == Packed.load(m, L.addr(d, 1, i)) : U32}:
  (_, (_, (+zero, (+unit, v0)))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  Writer.untouched(ws, m, L.addr(d, 1, i),
    (site(Z.H.W(32n), {==}, d, 1, i, at, shape, vi, vat, {==}),
      (geo(d, 1, i, 4, id, shape, vi, vid, {==}, {==}, Unit{}),
      ((%zero : Y.Disj4(L.addr(d, 1, i), U32.add(b, _)); geo(d, 1, i, 0, b, shape, vi, vb, {==}, {==}, Unit{})),
      (geo(d, 1, i, 1, id, shape, vi, vid, {==}, {==}, away),
      (geo(d, 1, i, 3, id, shape, vi, vid, {==}, {==}, Unit{}),
      (geo(d, 1, i, 2, id, shape, vi, vid, {==}, {==}, Unit{}),
      ((%unit : Y.Disj4(L.addr(d, 1, i), U32.add(0, _)); geo(d, 1, i, 1, 0, shape, vi, v0, {==}, {==}, nz)),
      Unit{}))))))))

def start(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b)) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), L.addr(d, 2, id)) == a : U32}:
  (_, (_, (+zero, _))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  Writer.reached(ws, m, L.addr(d, 2, id), a,
    Inr{(site(Z.H.W(32n), {==}, d, 2, id, at, shape, vid, vat, {==}),
      Inr{(geo(d, 2, id, 4, id, shape, vid, vid, {==}, {==}, Unit{}),
      Inr{((%zero : Y.Disj4(L.addr(d, 2, id), U32.add(b, _)); geo(d, 2, id, 0, b, shape, vid, vb, {==}, {==}, Unit{})),
      Inr{(geo(d, 2, id, 1, id, shape, vid, vid, {==}, {==}, Unit{}),
      Inr{(geo(d, 2, id, 3, id, shape, vid, vid, {==}, {==}, Unit{}),
      Inl{({==}, {==})})})})})})})

def keep_start(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b),
  +i: U32, +vi: A.valid(d, i), +nz: {U32.is_eq(i, 0) == False{} : Bool},
  +away: {U32.is_eq(i, id) == False{} : Bool}) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), L.addr(d, 2, i)) == Packed.load(m, L.addr(d, 2, i)) : U32}:
  (_, (_, (+zero, (+unit, v0)))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  Writer.untouched(ws, m, L.addr(d, 2, i),
    (site(Z.H.W(32n), {==}, d, 2, i, at, shape, vi, vat, {==}),
      (geo(d, 2, i, 4, id, shape, vi, vid, {==}, {==}, Unit{}),
      ((%zero : Y.Disj4(L.addr(d, 2, i), U32.add(b, _)); geo(d, 2, i, 0, b, shape, vi, vb, {==}, {==}, Unit{})),
      (geo(d, 2, i, 1, id, shape, vi, vid, {==}, {==}, Unit{}),
      (geo(d, 2, i, 3, id, shape, vi, vid, {==}, {==}, Unit{}),
      (geo(d, 2, i, 2, id, shape, vi, vid, {==}, {==}, away),
      ((%unit : Y.Disj4(L.addr(d, 2, i), U32.add(0, _)); geo(d, 2, i, 1, 0, shape, vi, v0, {==}, {==}, Unit{})),
      Unit{}))))))))

def length(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b)) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), L.addr(d, 3, id)) == n : U32}:
  (_, (_, (+zero, _))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  Writer.reached(ws, m, L.addr(d, 3, id), n,
    Inr{(site(Z.H.W(32n), {==}, d, 3, id, at, shape, vid, vat, {==}),
      Inr{(geo(d, 3, id, 4, id, shape, vid, vid, {==}, {==}, Unit{}),
      Inr{((%zero : Y.Disj4(L.addr(d, 3, id), U32.add(b, _)); geo(d, 3, id, 0, b, shape, vid, vb, {==}, {==}, Unit{})),
      Inr{(geo(d, 3, id, 1, id, shape, vid, vid, {==}, {==}, Unit{}),
      Inl{({==}, {==})})})})})})

def keep_length(+d: U32, +at: U32, +m: W.Wasm.Bytes, +b: U32, +id: U32, +a: U32, +n: U32, +old: U32,
  +shape: C.shape(d), +vat: A.valid(d, at), +vid: A.valid(d, id), +vb: A.valid(d, b),
  +i: U32, +vi: A.valid(d, i), +nz: {U32.is_eq(i, 0) == False{} : Bool},
  +away: {U32.is_eq(i, id) == False{} : Bool}) ->
  {Packed.load(L.flush(m, stores(d, b, id, at, a, n, old)), L.addr(d, 3, i)) == Packed.load(m, L.addr(d, 3, i)) : U32}:
  (_, (_, (+zero, (+unit, v0)))) = shape
  +ws = stores(d, b, id, at, a, n, old)
  Writer.untouched(ws, m, L.addr(d, 3, i),
    (site(Z.H.W(32n), {==}, d, 3, i, at, shape, vi, vat, {==}),
      (geo(d, 3, i, 4, id, shape, vi, vid, {==}, {==}, Unit{}),
      ((%zero : Y.Disj4(L.addr(d, 3, i), U32.add(b, _)); geo(d, 3, i, 0, b, shape, vi, vb, {==}, {==}, Unit{})),
      (geo(d, 3, i, 1, id, shape, vi, vid, {==}, {==}, Unit{}),
      (geo(d, 3, i, 3, id, shape, vi, vid, {==}, {==}, away),
      (geo(d, 3, i, 2, id, shape, vi, vid, {==}, {==}, Unit{}),
      ((%unit : Y.Disj4(L.addr(d, 3, i), U32.add(0, _)); geo(d, 3, i, 1, 0, shape, vi, v0, {==}, {==}, Unit{})),
      Unit{}))))))))
