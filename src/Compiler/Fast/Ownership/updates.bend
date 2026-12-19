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

# Directory metadata shares the first slot of the three name columns.
# Model loads at the exact point where they occur, including the read
# of the previous bucket after the spelling start and length are stored.
def prefix(+d: U32, +p: U32, start: U32, len: U32) -> List<&2, L.Store>:
  [L.Store{L.addr(d, 3, p), len}, L.Store{L.addr(d, 2, p), start}, L.Store{L.addr(d, 1, 0), p}]

def install(+d: U32, +id: U32, +start: U32, +len: U32, +m: W.Wasm.Bytes) -> List<&2, L.Store>:
  +p = U32.add(L.load(d, m, 1, 0), 4)
  +xs = prefix(d, p, start, len)
  L.Store{L.addr(d, 0, id), p} <> L.Store{L.addr(d, 1, p), L.load(d, L.flush(m, xs), 0, id)} <> xs

def top(+d: U32, +c: U32, +r: U32, +l: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +q: U32,
  h: F.state(d, c, r, l, m, xs, q)) -> {L.load(d, m, c, 0) == F.high(xs) : U32}:
  (_, (eq, _)) = h
  eq

def first(+d: U32, +c: U32, +r: U32, +l: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +q: U32,
  h: F.state(d, c, r, l, m, xs, q)) -> {L.load(d, m, r, q) == F.head(xs, q) : U32}:
  (_, (_, (eq, _))) = h
  eq

def previous(+d: U32, +c: U32, +r: U32, +l: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +q: U32,
  h: F.state(d, c, r, l, m, xs, q)) -> A.valid(d, F.high(xs)):
  (v, _) = h
  v

def links(+d: U32, +c: U32, +r: U32, +l: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +q: U32,
  h: F.state(d, c, r, l, m, xs, q)) -> F.trail(d, l, m, xs):
  (_, (_, (_, h0))) = h
  h0

def fresh(+d: U32, +p: U32, +old: U32, +hd: {U32.and(d, 3) == 0 : U32}, v: A.valid(d, old),
  +eq: {p == U32.add(old, 4) : U32}, ok: {U32.is_lt(p, d) == True{} : Bool}) ->
  S.P2(A.valid(d, p), N.Le(1n+U32.to_nat(old), U32.to_nat(p))):
  +i = U32.add(old, 4)
  +step = G.bump(Z.H.W(32n), {==}, d, old, hd, v, (%eq : {U32.is_lt(_, d) == True{} : Bool}; ok))
  +x = U32.to_nat(old)
  +inc = J.second(A.valid(d, i), {U32.to_nat(i) == 4n+x : Nat}, step)
  %Equal.sym(U32, p, i, eq) : S.P2(A.valid(d, _), N.Le(1n+x, U32.to_nat(_)))
  (V.fst(A.valid(d, i), {U32.to_nat(i) == 4n+x : Nat}, step),
    (%Equal.sym(Nat, U32.to_nat(i), 4n+x, inc) : N.Le(1n+x, _); N.le_add_l(3n, 1n+x)))

def unclaimed(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +q: U32, +p: U32,
  +h: F.state(d, 2, 5, 7, m, xs, q), +lt: N.Le(1n+U32.to_nat(F.high(xs)), U32.to_nat(p))) ->
  A.vacant(d, m, L.root(d, m, q), p):
  +n =>
    %Equal.sym(U32, L.load(d, m, 5, q), F.head(xs, q), first(d, 2, 5, 7, m, xs, q, h)) :
      A.excludes(n, d, m, R.Cursor{L.load(d, m, 4, q), _}, p)
    F.vacant(d, m, xs, q, L.load(d, m, 4, q), p, n, links(d, 2, 5, 7, m, xs, q, h), lt)

def name_frame(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +start: U32, +len: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +vp: A.valid(d, U32.add(L.load(d, m, 1, 0), 4)), +lt: N.Le(1n+U32.to_nat(F.high(xs)), U32.to_nat(U32.add(L.load(d, m, 1, 0), 4))),
  h: F.trail(d, 1, m, xs)) -> F.frame(d, 1, install(d, id, start, len, m), xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (+inc, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      +p = U32.add(L.load(d, m, 1, 0), 4)
      +kne = F.strict(k, p, lt)
      +knz = U.pr.u32_ne_sym(0, k, F.strict(0, k,
        (%Equal.sym(Nat, U32.to_nat(k), 4n+U32.to_nat(F.high(rest)), inc) : N.Le(1n, _); N.le_zero(3n+U32.to_nat(F.high(rest))))))
      ((G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 0, id, {==}, {==}, vk, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 1, p, {==}, {==}, vk, vp, kne),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 3, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 2, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, k, 1, 0, {==}, {==}, vk, v0, knz),
      Unit{}))))),
        name_frame(d, m, rest, id, start, len, hd, cs, v0, vid, vp, F.before(F.high(rest), k, p, inc, lt), tail))

def name_root(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +start: U32, +len: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), +h: F.state(d, 1, 0, 1, m, xs, q), +vp: A.valid(d, U32.add(L.load(d, m, 1, 0), 4)),
  +ep: {U32.add(L.load(d, m, 1, 0), 4) == F.high(id <> xs) : U32}) ->
  L.reaches(m, install(d, id, start, len, m), L.addr(d, 0, q), F.head(id <> xs, q)):
  +p = U32.add(L.load(d, m, 1, 0), 4)
  +ws = install(d, id, start, len, m)
  +a = L.addr(d, 0, q)
  +same = U32.is_eq(q, id)
  F.split(same, L.reaches(m, ws, a, F.head(id <> xs, q)),
    +hit =>
      %Equal.sym(Bool, same, True{}, hit) : L.reaches(m, ws, a, Bool.pick(U32, _, F.high(id <> xs), F.head(xs, q)))
      Inl{(Equal.cong(U32, U32, u => L.addr(d, 0, u), id, q, Equal.sym(U32, q, id, Y.U32.eq(q, id, hit))), ep)},
    +ne =>
      %Equal.sym(Bool, same, False{}, ne) : L.reaches(m, ws, a, Bool.pick(U32, _, F.high(id <> xs), F.head(xs, q)))
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 0, id, {==}, {==}, vq, vid, ne),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 1, p, {==}, {==}, vq, vp, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 3, p, {==}, {==}, vq, vp, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 2, p, {==}, {==}, vq, vp, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, q, 1, 0, {==}, {==}, vq, v0, Unit{}),
      first(d, 1, 0, 1, m, xs, q, h))})})})})})

def name(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +start: U32, +len: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), +h: F.state(d, 1, 0, 1, m, xs, q), hi: F.state(d, 1, 0, 1, m, xs, id),
  +ok: {U32.is_lt(U32.add(L.load(d, m, 1, 0), 4), d) == True{} : Bool}) ->
  F.state(d, 1, 0, 1, L.flush(m, install(d, id, start, len, m)), id <> xs, q):
  +p = U32.add(L.load(d, m, 1, 0), 4)
  +ws = install(d, id, start, len, m)
  +ep = Equal.cong(U32, U32, u => U32.add(u, 4), L.load(d, m, 1, 0), F.high(xs), top(d, 1, 0, 1, m, xs, q, h))
  +step = fresh(d, p, F.high(xs), hd, previous(d, 1, 0, 1, m, xs, q, h), ep, ok)
  +vp = V.fst(A.valid(d, p), N.Le(1n+U32.to_nat(F.high(xs)), U32.to_nat(p)), step)
  +lt = J.second(A.valid(d, p), N.Le(1n+U32.to_nat(F.high(xs)), U32.to_nat(p)), step)
  +nz = U.pr.u32_ne_sym(0, p, F.strict(0, p, N.le_trans(1n, 1n+U32.to_nat(F.high(xs)), U32.to_nat(p),
    N.le_zero(U32.to_nat(F.high(xs))), lt)))
  +old = prefix(d, p, start, len)
  +eq = Equal.trans(U32, L.load(d, L.flush(m, old), 0, id), L.load(d, m, 0, id), F.head(xs, id),
    J.untouched(old, m, L.addr(d, 0, id),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, id, 3, p, {==}, {==}, vid, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, id, 2, p, {==}, {==}, vid, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(0, id, 1, 0, {==}, {==}, vid, v0, Unit{}),
      Unit{})))), first(d, 1, 0, 1, m, xs, id, hi))
  F.advance(d, 1, 0, 1, m, xs, q, id, ws, Z.H.W(32n), {==}, hd, h, (%ep : {U32.is_lt(_, d) == True{} : Bool}; ok),
    Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 0, id, {==}, {==}, v0, vid, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 1, p, {==}, {==}, v0, vp, U.pr.u32_ne_sym(p, 0, nz)),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 3, p, {==}, {==}, v0, vp, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, 0, 2, p, {==}, {==}, v0, vp, Unit{}),
      Inl{({==}, ep)})})})})},
    name_root(d, m, xs, id, start, len, hd, cs, v0, vid, q, vq, h, vp, ep),
    (%ep : L.reaches(m, ws, L.addr(d, 1, _), F.head(xs, id))
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(1, p, 0, id, {==}, {==}, vp, vid, Unit{}),
      Inl{({==}, eq)})}),
    name_frame(d, m, xs, id, start, len, hd, cs, v0, vid, vp, lt, links(d, 1, 0, 1, m, xs, q, h)))

def history_frame(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +vp: A.valid(d, U32.add(L.load(d, m, 2, 0), 4)), +lt: N.Le(1n+U32.to_nat(F.high(xs)), U32.to_nat(U32.add(L.load(d, m, 2, 0), 4))),
  h: F.trail(d, 7, m, xs)) -> F.frame(d, 7, X.grow_stores(d, id, row, m), xs):
  match xs:
    case Nil{}: Unit{}
    case Con{_, +rest}:
      (+vk, (+inc, (_, tail))) = h
      +k = U32.add(F.high(rest), 4)
      +p = U32.add(L.load(d, m, 2, 0), 4)
      +kne = F.strict(k, p, lt)
      +knz = U.pr.u32_ne_sym(0, k, F.strict(0, k,
        (%Equal.sym(Nat, U32.to_nat(k), 4n+U32.to_nat(F.high(rest)), inc) : N.Le(1n, _); N.le_zero(3n+U32.to_nat(F.high(rest))))))
      ((G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 4, id, {==}, {==}, vk, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 5, id, {==}, {==}, vk, vid, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 7, p, {==}, {==}, vk, vp, kne),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 6, p, {==}, {==}, vk, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, k, 2, 0, {==}, {==}, vk, v0, Unit{}),
      Unit{}))))),
        history_frame(d, m, rest, id, row, hd, cs, v0, vid, vp, F.before(F.high(rest), k, p, inc, lt), tail))

def history_root(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), +h: F.state(d, 2, 5, 7, m, xs, q), +vp: A.valid(d, U32.add(L.load(d, m, 2, 0), 4)),
  +ep: {U32.add(L.load(d, m, 2, 0), 4) == F.high(id <> xs) : U32}) ->
  L.reaches(m, X.grow_stores(d, id, row, m), L.addr(d, 5, q), F.head(id <> xs, q)):
  +p = U32.add(L.load(d, m, 2, 0), 4)
  +ws = X.grow_stores(d, id, row, m)
  +a = L.addr(d, 5, q)
  +same = U32.is_eq(q, id)
  F.split(same, L.reaches(m, ws, a, F.head(id <> xs, q)),
    +hit =>
      %Equal.sym(Bool, same, True{}, hit) : L.reaches(m, ws, a, Bool.pick(U32, _, F.high(id <> xs), F.head(xs, q)))
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 4, id, {==}, {==}, vq, vid, Unit{}),
      Inl{(Equal.cong(U32, U32, u => L.addr(d, 5, u), id, q, Equal.sym(U32, q, id, Y.U32.eq(q, id, hit))), ep)})},
    +ne =>
      %Equal.sym(Bool, same, False{}, ne) : L.reaches(m, ws, a, Bool.pick(U32, _, F.high(id <> xs), F.head(xs, q)))
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 4, id, {==}, {==}, vq, vid, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 5, id, {==}, {==}, vq, vid, ne),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 7, p, {==}, {==}, vq, vp, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 6, p, {==}, {==}, vq, vp, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, q, 2, 0, {==}, {==}, vq, v0, Unit{}),
      first(d, 2, 5, 7, m, xs, q, h))})})})})})

def history(+d: U32, +m: W.Wasm.Bytes, +xs: List<&2, U32>, +id: U32, +row: U32,
  +hd: {U32.and(d, 3) == 0 : U32}, +cs: G.columns(d, 8n), +v0: A.valid(d, 0), +vid: A.valid(d, id),
  +q: U32, +vq: A.valid(d, q), +h: F.state(d, 2, 5, 7, m, xs, q), hi: F.state(d, 2, 5, 7, m, xs, id),
  +ok: {U32.is_lt(U32.add(L.load(d, m, 2, 0), 4), d) == True{} : Bool}) ->
  F.state(d, 2, 5, 7, L.flush(m, X.grow_stores(d, id, row, m)), id <> xs, q):
  +p = U32.add(L.load(d, m, 2, 0), 4)
  +ws = X.grow_stores(d, id, row, m)
  +ep = Equal.cong(U32, U32, u => U32.add(u, 4), L.load(d, m, 2, 0), F.high(xs), top(d, 2, 5, 7, m, xs, q, h))
  +step = fresh(d, p, F.high(xs), hd, previous(d, 2, 5, 7, m, xs, q, h), ep, ok)
  +vp = V.fst(A.valid(d, p), N.Le(1n+U32.to_nat(F.high(xs)), U32.to_nat(p)), step)
  +lt = J.second(A.valid(d, p), N.Le(1n+U32.to_nat(F.high(xs)), U32.to_nat(p)), step)
  +nz = U.pr.u32_ne_sym(0, p, F.strict(0, p, N.le_trans(1n, 1n+U32.to_nat(F.high(xs)), U32.to_nat(p),
    N.le_zero(U32.to_nat(F.high(xs))), lt)))
  +old : List<&2, L.Store> = [L.Store{L.addr(d, 6, p), X.grow_r0(d, id, row, m)}, L.Store{L.addr(d, 2, 0), p}]
  +eq = Equal.trans(U32, L.load(d, L.flush(m, old), 5, id), L.load(d, m, 5, id), F.head(xs, id),
    J.untouched(old, m, L.addr(d, 5, id),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, id, 6, p, {==}, {==}, vid, vp, Unit{}),
      (G.geometry(d, Z.H.W(32n), {==}, hd, cs)(5, id, 2, 0, {==}, {==}, vid, v0, Unit{}),
      Unit{}))), first(d, 2, 5, 7, m, xs, id, hi))
  F.advance(d, 2, 5, 7, m, xs, q, id, ws, Z.H.W(32n), {==}, hd, h, (%ep : {U32.is_lt(_, d) == True{} : Bool}; ok),
    Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 4, id, {==}, {==}, v0, vid, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 5, id, {==}, {==}, v0, vid, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 7, p, {==}, {==}, v0, vp, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(2, 0, 6, p, {==}, {==}, v0, vp, Unit{}),
      Inl{({==}, ep)})})})})},
    history_root(d, m, xs, id, row, hd, cs, v0, vid, q, vq, h, vp, ep),
    (%ep : L.reaches(m, ws, L.addr(d, 7, _), F.head(xs, id))
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, p, 4, id, {==}, {==}, vp, vid, Unit{}),
      Inr{(G.geometry(d, Z.H.W(32n), {==}, hd, cs)(7, p, 5, id, {==}, {==}, vp, vid, Unit{}),
      Inl{({==}, eq)})})}),
    history_frame(d, m, xs, id, row, hd, cs, v0, vid, vp, lt, links(d, 2, 5, 7, m, xs, q, h)))
