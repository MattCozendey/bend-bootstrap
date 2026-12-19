import Base
import ../../Machine/routines/prims.bend as U
import ../Writer/allocator.bend as A
import ../Writer/spec.bend as L
import ../Writer/proof.bend as J
import ../Writer/live.bend as V
import ../Writer/geometry.bend as G
import ../Retrieval/spec.bend as R
import ../Packed/impl.bend as P
import ../../../Wasm/impl.bend as W
import ../../need_big.bend as N
import ../../Cir/simulation_steps.bend as S
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_memory_bytes.bend as Y

import ./forest.bend as F
import ../Writer/paths.bend as X

import ./updates.bend as D
import ../../Cir/simulation_start_memory.bend as B
import ../Native/impl.bend as M

# A single query offset can be an arbitrary bucket or handle. Both
# forests share this memory. A build never deletes and cannot take a
# recycled link. Slot zero of column three must therefore stay clear.
def epoch(+d: U32, +m: W.Wasm.Bytes, names: List<&2, U32>, rows: List<&2, U32>, +q: U32) -> Data:
  S.P2(F.state(d, 1, 0, 1, m, names, q), S.P2(F.state(d, 2, 5, 7, m, rows, q),
    {L.load(d, m, 3, 0) == 0 : U32}))

def past(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +at: U32) -> Data:
  S.P2(N.Le(G.base(d, 8n), U32.to_nat(at)), N.Le(4n+U32.to_nat(at), w))

def staged(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, ws: List<&2, L.Store>) -> Data:
  match ws:
    case Nil{}: Unit
    case Con{L.Store{a, _}, rest}: S.P2(past(w, hw, d, a), staged(w, hw, d, rest))

def site(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +at: U32, +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 10n), +va: A.valid(d, at)) ->
  past(w, hw, d, L.addr(d, 9, at)):
  +b = G.base(d, 9n)
  +x = U32.to_nat(at)
  +y = U32.to_nat(d)
  +r = N.le_trans(1n+Nat.add(y, b), 1n+G.base(d, 10n), w,
    G.before(d, 10n, 9n, w, hw, cs, Unit{}), Z.u32.w(G.start(d, 10n), w, hw))
  +lt = G.before(d, 9n, 8n, w, hw, G.prefix(d, 10n, 9n, cs, Unit{}), Unit{})
  ((%Equal.sym(Nat, U32.to_nat(L.addr(d, 9, at)), Nat.add(x, b), G.placed(d, 9, at, w, hw, r, va)) :
    N.Le(G.base(d, 8n), _)
    N.le_trans(G.base(d, 8n), b, Nat.add(x, b),
      N.le_trans(G.base(d, 8n), Nat.add(y, G.base(d, 8n)), b, N.le_add_l(y, G.base(d, 8n)), lt), N.le_add_l(x, b))),
    G.bounded(d, 9, at, w, hw, hd, r, va))

def outside(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +a: U32, +i: U32, +at: U32, +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n),
  +ha: {U32.is_lt(a, 8) == True{} : Bool}, +vi: A.valid(d, i), h: past(w, hw, d, at)) ->
  Y.Disj4(L.addr(d, a, i), at):
  (lo, hi) = h
  +t = U32.to_nat(d)
  +b = U32.to_nat(M.col(d, a))
  +r = G.range(d, a, w, hw, cs, ha)
  +e : Nat = 4n+U32.to_nat(L.addr(d, a, i))
  +lt = G.before(d, 8n, U32.to_nat(a), w, hw, cs, Z.lt.of(a, 8, ha))
  B.disj4.of(L.addr(d, a, i), at, w, hw, G.bounded(d, a, i, w, hw, hd, r, vi), hi,
    Inr{N.le_trans(e, G.base(d, 8n), U32.to_nat(at), N.le_trans(e, Nat.add(t, b), G.base(d, 8n),
      G.end(d, a, i, w, hw, hd, r, vi), (%G.convert(d, a) : N.Le(Nat.add(t, _), G.base(d, 8n)); lt)), lo)})

def clear(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +a: U32, +i: U32, +ws: List<&2, L.Store>, +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n),
  +ha: {U32.is_lt(a, 8) == True{} : Bool}, +vi: A.valid(d, i), h: staged(w, hw, d, ws)) ->
  L.disjoint(ws, L.addr(d, a, i)):
  match ws:
    case Nil{}: Unit{}
    case Con{L.Store{+at, _}, +rest}:
      (one, tail) = h
      (outside(w, hw, d, a, i, at, hd, cs, ha, vi, one), clear(w, hw, d, a, i, rest, hd, cs, ha, vi, tail))

def initial(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +ws: List<&2, L.Store>, +q: U32, +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n),
  +v0: A.valid(d, 0), +vq: A.valid(d, q), +h: staged(w, hw, d, ws)) ->
  epoch(d, L.flush(W.Wasm.Bytes.zero{}, ws), [], [], q):
  (F.initial(d, 1, 0, 1, ws, q, v0, clear(w, hw, d, 1, 0, ws, hd, cs, {==}, v0, h), clear(w, hw, d, 0, q, ws, hd, cs, {==}, vq, h)),
    (F.initial(d, 2, 5, 7, ws, q, v0, clear(w, hw, d, 2, 0, ws, hd, cs, {==}, v0, h), clear(w, hw, d, 5, q, ws, hd, cs, {==}, vq, h)),
      F.start(ws, L.addr(d, 3, 0), clear(w, hw, d, 3, 0, ws, hd, cs, {==}, v0, h))))

def empty(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +im: R.Epoch, +ws: List<&2, L.Store>, +key: List<&2, Word(8n)>,
  +hd: {U32.and(R.stride(im), 3) == 0 : U32}, +cs: G.columns(R.stride(im), 8n),
  +vq: A.valid(R.stride(im), R.slot(im, key)), +h: staged(w, hw, R.stride(im), ws)) ->
  {L.focus(im, L.flush(W.Wasm.Bytes.zero{}, ws), key) == R.Cursor{0, 0} : R.Cursor}:
  +d = R.stride(im)
  +q = R.slot(im, key)
  F.empty(im, ws, key, clear(w, hw, d, 4, q, ws, hd, cs, {==}, vq, h), clear(w, hw, d, 5, q, ws, hd, cs, {==}, vq, h))

def free(+d: U32, +m: W.Wasm.Bytes, +ws: List<&2, L.Store>,
  h: {L.load(d, m, 3, 0) == 0 : U32}, keep: L.disjoint(ws, L.addr(d, 3, 0))) ->
  {L.load(d, L.flush(m, ws), 3, 0) == 0 : U32}:
  +a = L.addr(d, 3, 0)
  Equal.trans(U32, P.load(L.flush(m, ws), a), P.load(m, a), 0, J.untouched(ws, m, a, keep), h)

def install_rows(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +start: U32, +len: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id), +vp: A.valid(d, U32.add(L.load(d, m, 1, 0), 4)),
  h: F.trail(d, 7, m, xs)) -> F.frame(d, 7, D.install(d, id, start, len, m), xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (_, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      +p = U32.add(L.load(d, m, 1, 0), 4)
      ((G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 0, id, {==}, {==}, vk, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 1, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 3, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 2, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 1, 0, {==}, {==}, vk, v0, Unit{}),
      Unit{}))))),
        install_rows(d, m, rest, id, start, len, hd, cs, v0, vid, vp, tail))

def install(+d: U32, +m: W.Wasm.Bytes, +names: List<&2, U32>, +rows: List<&2, U32>, +id: U32, +start: U32, +len: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), h: epoch(d, m, names, rows, q),
  hi: F.state(d, 1, 0, 1, m, names, id), +ok: {U32.is_lt(U32.add(L.load(d, m, 1, 0), 4), d) == True{} : Bool}) ->
  epoch(d, L.flush(m, D.install(d, id, start, len, m)), id <> names, rows, q):
  (+ns, (+rs, z)) = h
  +ws : List<&2, L.Store> = D.install(d, id, start, len, m)
  +p = U32.add(L.load(d, m, 1, 0), 4)
  +ep = Equal.cong(U32, U32, u => U32.add(u, 4), L.load(d, m, 1, 0), F.high(names), D.top(d, 1, 0, 1, m, names, q, ns))
  +step = D.fresh(d, p, F.high(names), hd, D.previous(d, 1, 0, 1, m, names, q, ns), ep, ok)
  +vp = V.fst(A.valid(d, p), N.Le(1n+U32.to_nat(F.high(names)), U32.to_nat(p)), step)
  +lt = J.second(A.valid(d, p), N.Le(1n+U32.to_nat(F.high(names)), U32.to_nat(p)), step)
  +nz = U.pr.u32_ne_sym(0, p, F.strict(0, p, N.le_trans(1n, 1n+U32.to_nat(F.high(names)), U32.to_nat(p),
    N.le_zero(U32.to_nat(F.high(names))), lt)))
  (D.name(d, m, names, id, start, len, hd, cs, v0, vid, q, vq, ns, hi, ok),
    (F.skip(d, 2, 5, 7, m, rows, q, ws, rs,
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 0, id, {==}, {==}, v0, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 1, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 3, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 2, p, {==}, {==}, v0, vp, U.pr.u32_ne_sym(p, 0, nz)),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 1, 0, {==}, {==}, v0, v0, Unit{}),
      Unit{}))))),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 0, id, {==}, {==}, vq, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 1, p, {==}, {==}, vq, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 3, p, {==}, {==}, vq, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 2, p, {==}, {==}, vq, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 1, 0, {==}, {==}, vq, v0, Unit{}),
      Unit{}))))),
      install_rows(d, m, rows, id, start, len, hd, cs, v0, vid, vp, D.links(d, 2, 5, 7, m, rows, q, rs))),
      free(d, m, ws, z, (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 0, id, {==}, {==}, v0, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 1, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 3, p, {==}, {==}, v0, vp, U.pr.u32_ne_sym(p, 0, nz)),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 2, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 1, 0, {==}, {==}, v0, v0, Unit{}),
      Unit{}))))))))

def grow_names(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id), +vp: A.valid(d, X.grow_new(d, id, row, m)),
  h: F.trail(d, 1, m, xs)) -> F.frame(d, 1, X.grow_stores(d, id, row, m), xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (_, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      +p = X.grow_new(d, id, row, m)
      ((G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 4, id, {==}, {==}, vk, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 5, id, {==}, {==}, vk, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 7, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 6, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 2, 0, {==}, {==}, vk, v0, Unit{}),
      Unit{}))))),
        grow_names(d, m, rest, id, row, hd, cs, v0, vid, vp, tail))

def grow(+d: U32, +m: W.Wasm.Bytes, +names: List<&2, U32>, +rows: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), h: epoch(d, m, names, rows, q),
  hi: F.state(d, 2, 5, 7, m, rows, id), +ok: {U32.is_lt(X.grow_new(d, id, row, m), d) == True{} : Bool}) ->
  epoch(d, L.flush(m, X.grow_stores(d, id, row, m)), names, id <> rows, q):
  (+ns, (+rs, z)) = h
  +ws : List<&2, L.Store> = X.grow_stores(d, id, row, m)
  +p = X.grow_new(d, id, row, m)
  +ep = Equal.cong(U32, U32, u => U32.add(u, 4), L.load(d, m, 2, 0), F.high(rows), D.top(d, 2, 5, 7, m, rows, q, rs))
  +step = D.fresh(d, p, F.high(rows), hd, D.previous(d, 2, 5, 7, m, rows, q, rs), ep, ok)
  +vp = V.fst(A.valid(d, p), N.Le(1n+U32.to_nat(F.high(rows)), U32.to_nat(p)), step)
  (F.skip(d, 1, 0, 1, m, names, q, ws, ns,
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 5, id, {==}, {==}, v0, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 7, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 6, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 2, 0, {==}, {==}, v0, v0, Unit{}),
      Unit{}))))),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 4, id, {==}, {==}, vq, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 5, id, {==}, {==}, vq, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 7, p, {==}, {==}, vq, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 6, p, {==}, {==}, vq, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 2, 0, {==}, {==}, vq, v0, Unit{}),
      Unit{}))))),
      grow_names(d, m, names, id, row, hd, cs, v0, vid, vp, D.links(d, 1, 0, 1, m, names, q, ns))),
    (D.history(d, m, rows, id, row, hd, cs, v0, vid, q, vq, rs, hi, ok),
      free(d, m, ws, z, (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 5, id, {==}, {==}, v0, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 7, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 6, p, {==}, {==}, v0, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 2, 0, {==}, {==}, v0, v0, Unit{}),
      Unit{}))))))))

def bind_names(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  h: F.trail(d, 1, m, xs)) -> F.frame(d, 1, X.bind_stores(d, id, row, m), xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (_, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      ((G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 4, id, {==}, {==}, vk, vid, Unit{}),
      Unit{}),
        bind_names(d, m, rest, id, row, hd, cs, v0, vid, tail))

def bind_rows(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  h: F.trail(d, 7, m, xs)) -> F.frame(d, 7, X.bind_stores(d, id, row, m), xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (_, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      ((G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 4, id, {==}, {==}, vk, vid, Unit{}),
      Unit{}),
        bind_rows(d, m, rest, id, row, hd, cs, v0, vid, tail))

def bind(+d: U32, +m: W.Wasm.Bytes, +names: List<&2, U32>, +rows: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), h: epoch(d, m, names, rows, q)) ->
  epoch(d, L.flush(m, X.bind_stores(d, id, row, m)), names, rows, q):
  (+ns, (+rs, z)) = h
  +ws : List<&2, L.Store> = X.bind_stores(d, id, row, m)
  (F.skip(d, 1, 0, 1, m, names, q, ws, ns,
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 4, id, {==}, {==}, vq, vid, Unit{}),
      Unit{}),
      bind_names(d, m, names, id, row, hd, cs, v0, vid, D.links(d, 1, 0, 1, m, names, q, ns))),
    (F.skip(d, 2, 5, 7, m, rows, q, ws, rs,
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 4, id, {==}, {==}, vq, vid, Unit{}),
      Unit{}),
      bind_rows(d, m, rows, id, row, hd, cs, v0, vid, D.links(d, 2, 5, 7, m, rows, q, rs))),
      free(d, m, ws, z, (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(3, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      Unit{}))))

def publish_names(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +at: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id), +far: past(w, hw, d, L.addr(d, 9, at)),
  h: F.trail(d, 1, m, xs)) -> F.frame(d, 1, [L.Store{L.addr(d, 9, at), id}], xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (_, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      ((outside(w, hw, d, 1, k, L.addr(d, 9, at), hd, cs, {==}, vk, far),
      Unit{}),
        publish_names(w, hw, d, m, rest, id, at, hd, cs, v0, vid, far, tail))

def publish_rows(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +at: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id), +far: past(w, hw, d, L.addr(d, 9, at)),
  h: F.trail(d, 7, m, xs)) -> F.frame(d, 7, [L.Store{L.addr(d, 9, at), id}], xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (_, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      ((outside(w, hw, d, 7, k, L.addr(d, 9, at), hd, cs, {==}, vk, far),
      Unit{}),
        publish_rows(w, hw, d, m, rest, id, at, hd, cs, v0, vid, far, tail))

def publish(+w: Nat, +hw: {w == Z.H.W(32n) : Nat}, +d: U32, +m: W.Wasm.Bytes, +names: List<&2, U32>, +rows: List<&2, U32>, +id: U32, +at: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), h: epoch(d, m, names, rows, q), +va: A.valid(d, at), +full: G.columns(d, 10n)) ->
  epoch(d, L.flush(m, [L.Store{L.addr(d, 9, at), id}]), names, rows, q):
  (+ns, (+rs, z)) = h
  +ws : List<&2, L.Store> = [L.Store{L.addr(d, 9, at), id}]
  +far = site(w, hw, d, at, hd, full, va)
  (F.skip(d, 1, 0, 1, m, names, q, ws, ns,
      (outside(w, hw, d, 1, 0, L.addr(d, 9, at), hd, cs, {==}, v0, far),
      Unit{}),
      (outside(w, hw, d, 0, q, L.addr(d, 9, at), hd, cs, {==}, vq, far),
      Unit{}),
      publish_names(w, hw, d, m, names, id, at, hd, cs, v0, vid, far, D.links(d, 1, 0, 1, m, names, q, ns))),
    (F.skip(d, 2, 5, 7, m, rows, q, ws, rs,
      (outside(w, hw, d, 2, 0, L.addr(d, 9, at), hd, cs, {==}, v0, far),
      Unit{}),
      (outside(w, hw, d, 5, q, L.addr(d, 9, at), hd, cs, {==}, vq, far),
      Unit{}),
      publish_rows(w, hw, d, m, rows, id, at, hd, cs, v0, vid, far, D.links(d, 2, 5, 7, m, rows, q, rs))),
      free(d, m, ws, z, (outside(w, hw, d, 3, 0, L.addr(d, 9, at), hd, cs, {==}, v0, far),
      Unit{}))))
