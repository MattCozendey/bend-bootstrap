import Base
import ./allocator.bend as A
import ./pool.bend as F
import ./spec.bend as L
import ./paths.bend as X
import ./proof.bend as J
import ./live.bend as V
import ../Retrieval/spec.bend as R
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S

def valid(+xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +id: U32) -> Data:
  S.P2(F.pool(xs, d, m), V.live(xs, n, d, m, L.root(d, m, id)))

# Reuse pops the free head, saves the current binding there and links it
# into the live chain. The same word in column 7 now has a new owner.
def reused(+xs: List<&2, U32>, +n: Nat, +im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +x: R.Entry<im>,
  +vid: A.valid(R.stride(im), id), +v0: A.valid(R.stride(im), 0), facts: A.static(R.stride(im)),
  old: valid(L.load(R.stride(im), m, 3, 0) <> xs, n, R.stride(im), m, id),
  layout: L.layout(True{}, im, m, X.reuse_stores(R.stride(im), id, L.index(im, x), m), id,
    L.root(R.stride(im), m, id), L.load(R.stride(im), m, 3, 0), R.Change.insert{x})) ->
  valid(xs, 1n+n, R.stride(im), L.flush(m, X.reuse_stores(R.stride(im), id, L.index(im, x), m)), id):
  (+pool, live) = old
  (root, (saved, keep)) = layout
  +d = R.stride(im)
  +p = L.load(d, m, 3, 0)
  +links = J.second({p == F.head(p <> xs) : U32}, F.trail(p <> xs, d, m), pool)
  +vp = V.fst(A.valid(d, p), S.P2({U32.is_eq(p, 0) == False{} : Bool}, S.P2(F.away(xs, p),
    S.P2({L.load(d, m, 7, p) == F.head(xs) : U32}, F.trail(xs, d, m)))), links)
  +more = J.second(A.valid(d, p), S.P2({U32.is_eq(p, 0) == False{} : Bool}, S.P2(F.away(xs, p),
    S.P2({L.load(d, m, 7, p) == F.head(xs) : U32}, F.trail(xs, d, m)))), links)
  +nz = V.fst({U32.is_eq(p, 0) == False{} : Bool}, S.P2(F.away(xs, p),
    S.P2({L.load(d, m, 7, p) == F.head(xs) : U32}, F.trail(xs, d, m))), more)
  +fresh = V.fst(F.away(xs, p), S.P2({L.load(d, m, 7, p) == F.head(xs) : U32}, F.trail(xs, d, m)),
    J.second({U32.is_eq(p, 0) == False{} : Bool}, S.P2(F.away(xs, p),
      S.P2({L.load(d, m, 7, p) == F.head(xs) : U32}, F.trail(xs, d, m))), more))
  +row = L.index(im, x)
  +c = L.root(d, m, id)
  +stores = X.reuse_stores(d, id, row, m)
  +w = L.flush(m, stores)
  +after : R.Cursor = R.Cursor{row, p}
  +eq = J.pointed(d, m, stores, 4, id, after, root)
  +below = J.saved(U32.is_eq(p, 0), d, m, stores, p, c, saved)
  +frame = J.separated(n, d, m, stores, c, keep(n))
  (F.take(xs, d, m, id, row, vid, v0, facts, pool),
    (%Equal.sym(R.Cursor, L.root(d, w, id), after, eq) : V.live(xs, 1n+n, d, w, _)
      V.acquire(xs, n, d, m, w, c, after, vp, nz, fresh, below, frame, live)))

def released(+xs: List<&2, U32>, +n: Nat, +im: R.Epoch, +m: W.Wasm.Bytes, +id: U32, +key: List<&2, Word(8n)>,
  +vid: A.valid(R.stride(im), id), +v0: A.valid(R.stride(im), 0), +vp: A.valid(R.stride(im), L.load(R.stride(im), m, 5, id)),
  +nz: {U32.is_eq(L.load(R.stride(im), m, 5, id), 0) == False{} : Bool},
  facts: A.static(R.stride(im)), old: valid(xs, 1n+n, R.stride(im), m, id),
  layout: L.layout(True{}, im, m, X.reveal_stores(R.stride(im), id, 0, m), id,
    L.root(R.stride(im), m, id), L.load(R.stride(im), m, 5, id), R.Change.delete{key})) ->
  valid(L.load(R.stride(im), m, 5, id) <> xs, n, R.stride(im), L.flush(m, X.reveal_stores(R.stride(im), id, 0, m)), id):
  (pool, live) = old
  (root, keep) = layout
  +d = R.stride(im)
  +c = L.root(d, m, id)
  +p = L.link(c)
  +stores = X.reveal_stores(d, id, 0, m)
  +w = L.flush(m, stores)
  +after = L.below(d, m, c)
  +eq = J.pointed(d, m, stores, 4, id, after, root)
  +frame = J.separated(n, d, m, stores, after, keep(n))
  +out = V.release(xs, n, d, m, w, c, nz, frame, live)
  +fresh = V.fst(F.away(xs, p), V.live(p <> xs, n, d, w, after), out)
  (F.recycle(xs, d, m, id, vid, v0, vp, nz, facts, pool, fresh),
    (%Equal.sym(R.Cursor, L.root(d, w, id), after, eq) : V.live(p <> xs, n, d, w, _)
      J.second(F.away(xs, p), V.live(p <> xs, n, d, w, after), out)))
