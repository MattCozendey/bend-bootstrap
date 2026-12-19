import Base
import ./allocator.bend as A
import ./spec.bend as L
import ./paths.bend as X
import ./proof.bend as J
import ../Packed/impl.bend as P
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S

# The free list has no dedicated arena. Its links occupy column 7
# of released records. Only the head is stored in the header.
def head(xs: List<&2, U32>) -> U32:
  match xs:
    case Nil{}: 0
    case Con{i, _}: i

def away(xs: List<&2, U32>, +p: U32) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{i, tail}: S.P2({U32.is_eq(i, p) == False{} : Bool}, away(tail, p))

def trail(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+i, +tail}:
      S.P2(A.valid(d, i), S.P2({U32.is_eq(i, 0) == False{} : Bool},
        S.P2(away(tail, i), S.P2({L.load(d, m, 7, i) == head(tail) : U32}, trail(tail, d, m)))))

def pool(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes) -> Data:
  S.P2({L.load(d, m, 3, 0) == head(xs) : U32}, trail(xs, d, m))

def keep(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes, +stores: List<&2, L.Store>, +p: U32,
  links: trail(xs, d, m), h: away(xs, p),
  facts: A.copies(List.length(&2, U32, xs), A.avoids(d, stores, p))) ->
  trail(xs, d, L.flush(m, stores)):
  match xs:
    case Nil{}: Unit{}
    case Con{+i, +tail}:
      (+vi, (nz, (unique, (next, rest)))) = links
      (ne, others) = h
      (one, more) = facts
      +disj = J.second(L.disjoint(stores, L.addr(d, 6, i)), L.disjoint(stores, L.addr(d, 7, i)), one(i, vi, ne))
      +w = L.flush(m, stores)
      +eq = J.untouched(stores, m, L.addr(d, 7, i), disj)
      (vi, (nz, (unique, (Equal.trans(U32, L.load(d, w, 7, i), L.load(d, m, 7, i), head(tail), eq, next),
        keep(tail, d, m, stores, p, rest, others, more)))))

def take(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes, +id: U32, +row: U32,
  +vid: A.valid(d, id), +v0: A.valid(d, 0), facts: A.static(d),
  old: pool(L.load(d, m, 3, 0) <> xs, d, m)) ->
  pool(xs, d, L.flush(m, X.reuse_stores(d, id, row, m))):
  ((g0, (g1, (g2, (g3, _)))), more) = facts
  (_, (+vp, (_, (fresh, (next, links))))) = old
  +p = L.load(d, m, 3, 0)
  +stores = X.reuse_stores(d, id, row, m)
  +n = List.length(&2, U32, xs)
  (J.reached(stores, m, L.addr(d, 3, 0), head(xs),
      Inr{(g0(3, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      Inr{(g1(3, 0, 5, id, {==}, {==}, v0, vid, Unit{}),
      Inr{(g2(3, 0, 7, p, {==}, {==}, v0, vp, Unit{}),
      Inr{(g3(3, 0, 6, p, {==}, {==}, v0, vp, Unit{}),
      Inl{({==}, next)})})})})}),
    keep(xs, d, m, stores, p, links, fresh, A.reuse_frame(n, d, m, id, row, vid, vp, v0, more(n))))

def recycle(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes, +id: U32,
  +vid: A.valid(d, id), +v0: A.valid(d, 0), +vp: A.valid(d, L.load(d, m, 5, id)),
  nz: {U32.is_eq(L.load(d, m, 5, id), 0) == False{} : Bool},
  facts: A.static(d), old: pool(xs, d, m), +fresh: away(xs, L.load(d, m, 5, id))) ->
  pool(L.load(d, m, 5, id) <> xs, d, L.flush(m, X.reveal_stores(d, id, 0, m))):
  ((g0, (g1, (g2, (g3, _)))), more) = facts
  (prev, links) = old
  +p = L.load(d, m, 5, id)
  +stores = X.reveal_stores(d, id, 0, m)
  +n = List.length(&2, U32, xs)
  +read = J.out(m, L.addr(d, 5, id), X.reveal_r2(d, id, 0, m), L.addr(d, 3, 0),
    g3(3, 0, 5, id, {==}, {==}, v0, vid, Unit{}))
  +next = Equal.trans(U32, X.reveal_r3(d, id, 0, m), L.load(d, m, 3, 0), head(xs), read, prev)
  (J.reached(stores, m, L.addr(d, 3, 0), p, Inr{(g0(3, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      Inl{({==}, {==})})}),
    (vp, (nz, (fresh, (J.reached(stores, m, L.addr(d, 7, p), head(xs),
      Inr{(g1(7, p, 4, id, {==}, {==}, vp, vid, Unit{}),
      Inr{(g2(7, p, 3, 0, {==}, {==}, vp, v0, Unit{}),
      Inl{({==}, next)})})}),
      keep(xs, d, m, stores, p, links, fresh, A.reveal_frame(n, d, m, id, 0, vid, vp, v0, more(n))))))))

def grow(+d: U32, +m: W.Wasm.Bytes, +id: U32, +row: U32, +vid: A.valid(d, id), +v0: A.valid(d, 0),
  +vp: A.valid(d, X.grow_new(d, id, row, m)), facts: A.static(d), old: pool([], d, m)) ->
  S.P2(pool([], d, L.flush(m, X.grow_stores(d, id, row, m))),
    {L.load(d, L.flush(m, X.grow_stores(d, id, row, m)), 2, 0) == X.grow_new(d, id, row, m) : U32}):
  ((g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, (g8, _))))))))), _) = facts
  (empty, _) = old
  +p = X.grow_new(d, id, row, m)
  +stores = X.grow_stores(d, id, row, m)
  +w = L.flush(m, stores)
  +same = J.untouched(stores, m, L.addr(d, 3, 0),
      (g0(3, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      (g1(3, 0, 5, id, {==}, {==}, v0, vid, Unit{}),
      (g2(3, 0, 7, p, {==}, {==}, v0, vp, Unit{}),
      (g3(3, 0, 6, p, {==}, {==}, v0, vp, Unit{}),
      (g4(3, 0, 2, 0, {==}, {==}, v0, v0, Unit{}),
      Unit{}))))))
  ((Equal.trans(U32, L.load(d, w, 3, 0), L.load(d, m, 3, 0), 0, same, empty), Unit{}),
    J.reached(stores, m, L.addr(d, 2, 0), p,
      Inr{(g5(2, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      Inr{(g6(2, 0, 5, id, {==}, {==}, v0, vid, Unit{}),
      Inr{(g7(2, 0, 7, p, {==}, {==}, v0, vp, Unit{}),
      Inr{(g8(2, 0, 6, p, {==}, {==}, v0, vp, Unit{}),
      Inl{({==}, {==})})})})})}))

def nonzero(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes, links: trail(xs, d, m)) -> away(xs, 0):
  match xs:
    case Nil{}: Unit{}
    case Con{i, +tail}:
      (_, (nz, (_, (_, rest)))) = links
      (nz, nonzero(tail, d, m, rest))

def single(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes, +id: U32, +row: U32, +vid: A.valid(d, id),
  +v0: A.valid(d, 0), facts: A.static(d), old: pool(xs, d, m)) ->
  pool(xs, d, L.flush(m, X.bind_stores(d, id, row, m))):
  ((g0, _), more) = facts
  (first, +links) = old
  +stores = X.bind_stores(d, id, row, m)
  +n = List.length(&2, U32, xs)
  (J.reached(stores, m, L.addr(d, 3, 0), head(xs),
      Inr{(g0(3, 0, 4, id, {==}, {==}, v0, vid, Unit{}), first)}),
    keep(xs, d, m, stores, 0, links, nonzero(xs, d, m, links), A.single_frame(n, d, m, id, row, vid, more(n))))

