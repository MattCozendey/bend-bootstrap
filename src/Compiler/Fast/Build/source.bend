import Base
import ../../../Wasm/impl.bend as W
import ../Writer/spec.bend as L
import ../Writer/proof.bend as J
import ../Writer/geometry.bend as G
import ../Writer/allocator.bend as A
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_start_memory.bend as B
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_alloc_emit.bend as F
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../Machine/image/impl.bend as I
import ../../need_big.bend as K
import ./direct.bend as D
import ./spec.bend as T
import ./physical.bend as H
import ./sample.bend as M
import ./sites.bend as U
import ./sites_proof.bend as UP
import ./columns.bend as C
import ./result.bend as R

# Each native build round needs only three aligned offsets inside its
# respective column. No name, final handle, arena or row evidence.
def offsets(xs: List<&2, D.HashPath>, +d: U32, +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match xs:
    case Nil{}: Unit
    case Con{+w, rest}:
      +at = U32.sub(end, 4)
      S.P2(A.valid(d, at), S.P2(A.valid(d, D.slot(d, m)), S.P2(A.valid(d, D.bucket(d, pg, at, prev, m, w)), offsets(rest, d, pg, at, D.slot(d, m), D.next(d, pg, at, prev, m, w)))))

def range(+d: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat}, shape: C.shape(d)) ->
  K.Le(1n+Nat.add(U32.to_nat(d), G.base(d, 9n)), w):
  (_, (edges, _)) = shape
  K.le_trans(1n+Nat.add(U32.to_nat(d), G.base(d, 9n)), 1n+G.base(d, 10n), w,
    G.before(d, 10n, 9n, w, hw, edges, Unit{}), Z.u32.w(G.start(d, 10n), w, hw))

def before(+d: U32, +i: U32, +j: U32, +a: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +shape: C.shape(d), +vi: A.valid(d, i), +vj: A.valid(d, j), +ha: {U32.is_lt(a, 8) == True{} : Bool},
  lt: K.Le(1n+U32.to_nat(a), 9n)) -> Y.Disj4(L.addr(d, 9, i), L.addr(d, a, j)):
  (+hd, (+edges, _)) = shape
  +r = G.range(d, a, w, hw, G.prefix(d, 10n, 8n, edges, Unit{}), ha)
  +s = range(d, w, hw, shape)
  +x = U32.to_nat(L.addr(d, a, j))
  +y = G.base(d, 9n)
  +t = Nat.add(U32.to_nat(d), U32.to_nat(N.col(d, a)))
  +u = Nat.add(U32.to_nat(i), y)
  +eq = G.placed(d, 9, i, w, hw, s, vi)
  +sep = K.le_rw_l(Nat.add(U32.to_nat(d), G.base(d, U32.to_nat(a))), t, y,
    Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(d), z), G.base(d, U32.to_nat(a)), U32.to_nat(N.col(d, a)), G.convert(d, a)),
    G.before(d, 9n, U32.to_nat(a), w, hw, G.prefix(d, 10n, 9n, edges, Unit{}), lt))
  +bound = K.le_trans(4n+x, t, u, G.end(d, a, j, w, hw, hd, r, vj),
    K.le_trans(t, y, u, sep, K.le_add_l(U32.to_nat(i), y)))
  B.disj4.of(L.addr(d, 9, i), L.addr(d, a, j), w, hw,
    G.bounded(d, 9, i, w, hw, hd, s, vi), G.bounded(d, a, j, w, hw, hd, r, vj),
    Inl{K.le_rw_r(4n+x, u, U32.to_nat(L.addr(d, 9, i)), Equal.sym(Nat, U32.to_nat(L.addr(d, 9, i)), u, eq), bound)})

def earlier(+d: U32, +i: U32, +j: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +shape: C.shape(d), +vi: A.valid(d, i), +vj: A.valid(d, j), lt: K.Le(4n+U32.to_nat(j), U32.to_nat(i))) ->
  Y.Disj4(L.addr(d, 9, i), L.addr(d, 9, j)):
  (+hd, _) = shape
  +b = G.base(d, 9n)
  +r = range(d, w, hw, shape)
  +x = U32.to_nat(L.addr(d, 9, i))
  +y = U32.to_nat(L.addr(d, 9, j))
  +a = K.le_rw_r(4n+Nat.add(U32.to_nat(j), b), Nat.add(U32.to_nat(i), b), x,
    Equal.sym(Nat, x, Nat.add(U32.to_nat(i), b), G.placed(d, 9, i, w, hw, r, vi)),
    Z.le.add_r(4n+U32.to_nat(j), U32.to_nat(i), b, lt))
  B.disj4.of(L.addr(d, 9, i), L.addr(d, 9, j), w, hw, G.bounded(d, 9, i, w, hw, hd, r, vi),
    G.bounded(d, 9, j, w, hw, hd, r, vj),
    Inl{(%Equal.sym(Nat, y, Nat.add(U32.to_nat(j), b), G.placed(d, 9, j, w, hw, r, vj)) : K.Le(4n+_, x); a)})

def offset(+d: U32, +end: U32, +i: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  shape: C.shape(d), vj: A.valid(d, U32.sub(end, 4)), le: K.Le(U32.to_nat(end), U32.to_nat(i))) ->
  K.Le(4n+U32.to_nat(U32.sub(end, 4)), U32.to_nat(i)):
  (hd, _) = shape
  +j = U32.sub(end, 4)
  +bound = K.le_trans(5n+U32.to_nat(j), 1n+U32.to_nat(d), w, G.fits(d, j, hd, vj), Z.u32.w(d, w, hw))
  +same = Equal.trans(Nat, U32.to_nat(end), U32.to_nat(U32.add(4, j)), 4n+U32.to_nat(j),
    Equal.cong(U32, Nat, z => U32.to_nat(z), end, U32.add(4, j), Equal.sym(U32, U32.add(4, j), end, F.U32.addsub(4, end))),
    Z.u32.add_ex(4, j, w, hw, bound))
  K.le_rw_l(U32.to_nat(end), 4n+U32.to_nat(j), U32.to_nat(i), same, le)

def other(test: Bool, +d: U32, +m: W.Wasm.Bytes, +ws: List<&2, L.Store>, +id: U32, +q: U32, +row: U32,
  clean: L.disjoint(ws, L.addr(d, 4, q)),
  empty: {U32.is_zero(T.eqz(H.word(d, id, L.flush(m, ws)))) == False{} : Bool},
  live: {U32.is_zero(T.eqz(row)) == True{} : Bool},
  current: {H.word(d, q, m) == row : U32},
  same: {U32.is_eq(id, q) == test : Bool}) -> {test == False{} : Bool}:
  match test:
    case False{}: {==}
    case True{}:
      +v = H.word(d, id, L.flush(m, ws))
      +eq = Equal.trans(U32, v, H.word(d, q, L.flush(m, ws)), row,
        Equal.cong(U32, U32, j => H.word(d, j, L.flush(m, ws)), id, q, I.img.u32.eq_ok(id, q, same)),
        Equal.trans(U32, H.word(d, q, L.flush(m, ws)), H.word(d, q, m), row,
          J.untouched(ws, m, L.addr(d, 4, q), clean), current))
      Equal.trans(Bool, True{}, U32.is_zero(T.eqz(row)), False{},
        Equal.sym(Bool, U32.is_zero(T.eqz(row)), True{}, live),
        (%eq : {U32.is_zero(T.eqz(_)) == False{} : Bool}; empty))

def clear(+d: U32, +i: U32, +j: U32, +id: U32, +bucket: U32, a: U32, n: U32, prior: U32, +shape: C.shape(d),
  +vi: A.valid(d, i), +vj: A.valid(d, j), +vd: A.valid(d, id), vb: A.valid(d, bucket),
  lt: K.Le(4n+U32.to_nat(j), U32.to_nat(i))) ->
  L.disjoint([L.Store{L.addr(d, 9, j), id}, L.Store{L.addr(d, 4, id), T.row(j)},
    L.Store{U32.add(bucket, 0), id}, L.Store{L.addr(d, 1, id), prior},
    L.Store{L.addr(d, 3, id), n}, L.Store{L.addr(d, 2, id), a}, L.Store{U32.add(0, d), id}], L.addr(d, 9, i)):
  (_, (_, (zero, (one, valid)))) = shape
  +p = L.addr(d, 9, i)
  +w = Z.H.W(32n)
  (earlier(d, i, j, w, {==}, shape, vi, vj, lt),
    (before(d, i, id, 4, w, {==}, shape, vi, vd, {==}, Unit{}),
      ((%zero : Y.Disj4(p, U32.add(bucket, _)); before(d, i, bucket, 0, w, {==}, shape, vi, vb, {==}, Unit{})),
        (before(d, i, id, 1, w, {==}, shape, vi, vd, {==}, Unit{}),
          (before(d, i, id, 3, w, {==}, shape, vi, vd, {==}, Unit{}),
            (before(d, i, id, 2, w, {==}, shape, vi, vd, {==}, Unit{}),
              ((%one : Y.Disj4(p, U32.add(0, _)); before(d, i, 0, 1, w, {==}, shape, vi, valid, {==}, Unit{})), Unit{})))))))

def prepend(-A0: Data, -B0: Data, -C0: Data, a: A0, tail: S.P2(B0, C0)) -> S.P2(S.P2(A0, B0), C0):
  (b, c) = tail
  ((a, b), c)

def pair(-A0: Data, -B0: Data, -C0: Data, b: B0, tail: S.P2(A0, C0)) -> S.P2(A0, S.P2(B0, C0)):
  (a, c) = tail
  (a, (b, c))

def persist(+xs: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  +i: U32, +q: U32, +shape: C.shape(d), +vi: A.valid(d, i), +vq: A.valid(d, q),
  +live: {U32.is_zero(T.eqz(T.row(i))) == True{} : Bool}, +current: {H.word(d, q, m) == T.row(i) : U32},
  off: offsets(xs, d, pg, end, prev, m), guards: D.direct(xs, d, pg, end, prev, m),
  le: K.Le(U32.to_nat(end), U32.to_nat(i))) ->
  S.P2(U.clear(T.batches(D.rounds(xs, d, pg, end, prev, m), d, end), L.addr(d, 9, i)),
    {H.word(d, q, H.finish(xs, d, pg, end, prev, m)) == T.row(i) : U32}):
  match xs:
    case Nil{}: (Unit{}, current)
    case Con{+w, +rest}:
      (+vj, (+vd, (+vb, more))) = off
      (_, ((_, (_, (_, ((_, (_, (_, (_, empty)))), _)))), later)) = guards
      +j = U32.sub(end, 4)
      +id = D.slot(d, m)
      +next = D.next(d, pg, j, prev, m, w)
      +ws = D.names(d, pg, j, prev, m, w)
      +b = D.bucket(d, pg, j, prev, m, w)
      +a = T.start(d, j, m)
      +n = M.size(d, j, m)
      +old = M.allocate_v2(d, pg, j, prev, m, a, n, b, D.x(n, w), D.y(a, n, w), P.load(m, U32.add(b, 0)))
      +ne = other(U32.is_eq(id, q), d, m, ws, id, q, T.row(i),
        C.metadata(d, q, id, b, a, n, old, shape, vq, vd, vb), empty, live, current, {==})
      +same = Equal.trans(U32, H.word(d, q, next), H.word(d, q, m), T.row(i),
        H.change(False{}, d, pg, j, prev, m, w, q, shape, vq, (vj, (vd, vb)), ne), current)
      +lt = offset(d, end, i, Z.H.W(32n), {==}, shape, vj, le)
      +lt1 = K.weaken(3n+U32.to_nat(j), U32.to_nat(i), lt)
      +lt2 = K.weaken(2n+U32.to_nat(j), U32.to_nat(i), lt1)
      +lt3 = K.weaken(1n+U32.to_nat(j), U32.to_nat(i), lt2)
      +lt4 = K.weaken(U32.to_nat(j), U32.to_nat(i), lt3)
      prepend(L.disjoint(T.stores(d, j, id, ws, D.rows(d, j, m)), L.addr(d, 9, i)),
        U.clear(T.batches(D.rounds(rest, d, pg, j, id, next), d, j), L.addr(d, 9, i)),
        {H.word(d, q, H.finish(rest, d, pg, j, id, next)) == T.row(i) : U32},
        clear(d, i, j, id, b, a, n, old, shape, vi, vj, vd, vb, lt),
        persist(rest, d, pg, j, id, next, i, q, shape, vi, vq, live, same, more, later, lt4))

def present(xs: List<&2, D.HashPath>, n: Nat) -> Data:
  match xs n:
    case Nil{} _: Empty
    case Con{_, _} 0n: Unit
    case Con{_, rest} 1n+k: present(rest, k)

def site(+xs: List<&2, T.Round>, +d: U32, +pg: U32, +end: U32, +m: W.Wasm.Bytes, +n: Nat) -> Data:
  S.P2(U.safe(xs, n, d, end), S.P2({W.Wasm.inside(pg, U.handle(n, xs), N.col(d, 4), 4) == True{} : Bool},
    {H.word(d, U.handle(n, xs), U.image(xs, d, end, m)) == T.row(U.offset(n, end)) : U32}))

def prepare(+xs: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  +n: Nat, +shape: C.shape(d), off: offsets(xs, d, pg, end, prev, m), guards: D.direct(xs, d, pg, end, prev, m),
  taken: present(xs, n)) -> site(D.rounds(xs, d, pg, end, prev, m), d, pg, end, m, n):
  match xs n:
    case Nil{} +k:
      Empty.absurd(site([], d, pg, end, m, k), taken)
    case Con{+w, +rest} 0n:
      (+vj, (+vd, (+vb, more))) = off
      (_, ((_, (_, (_, ((_, (_, (live, (fits, _)))), _)))), later)) = guards
      +i = U32.sub(end, 4)
      +id = D.slot(d, m)
      +next = D.next(d, pg, i, prev, m, w)
      +same = H.change(True{}, d, pg, i, prev, m, w, id, shape, vd, (vj, (vd, vb)), I.img.u32.eq_refl(id))
      pair(U.clear(T.batches(D.rounds(rest, d, pg, i, id, next), d, i), L.addr(d, 9, i)),
        {W.Wasm.inside(pg, id, N.col(d, 4), 4) == True{} : Bool},
        {H.word(d, id, H.finish(rest, d, pg, i, id, next)) == T.row(i) : U32}, fits,
        persist(rest, d, pg, i, id, next, i, id, shape, vj, vd, live, same, more, later, K.le_refl(U32.to_nat(i))))
    case Con{+w, +rest} 1n++k:
      (_, (_, (_, more))) = off
      (_, (_, later)) = guards
      +i = U32.sub(end, 4)
      prepare(rest, d, pg, i, D.slot(d, m), D.next(d, pg, i, prev, m, w), k, shape, more, later, taken)

def resolve(+xs: List<&2, T.Round>, +d: U32, +pg: U32, +end: U32, +m: W.Wasm.Bytes, +n: Nat,
  calls: T.valid(d, False{}, pg, end, 0, m, xs), h: site(xs, d, pg, end, m, n),
  +k: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>) ->
  {T.steps(d, False{}, 2n, Q.Cfg(N.resolve(N.col(d, 9), N.col(d, 4), k), ls, r, U.offset(n, end) <> stk,
    loc, cs, T.mem(pg, U.image(xs, d, end, m)))) ==
    Q.Cfg(k, ls, r, T.row(U.offset(n, end)) <> stk, loc, cs, T.mem(pg, U.image(xs, d, end, m))) : S.MStep}:
  (+ok, (fits, row)) = h
  +at = U.offset(n, end)
  +mem = T.mem(pg, U.image(xs, d, end, m))
  %row : {T.steps(d, False{}, 2n, Q.Cfg(N.resolve(N.col(d, 9), N.col(d, 4), k), ls, r, at <> stk, loc, cs, mem)) ==
    Q.Cfg(k, ls, r, _ <> stk, loc, cs, mem) : S.MStep}
  U.resolve(xs, n, d, False{}, pg, end, m, ok, calls, fits, k, ls, r, stk, loc, cs)

# The two instructions run against the memory actually returned by
# build, at the byte offset of the source site in the prepared stream.
def result(call: W.Wasm.Call, +d: U32, +at: U32, +k: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>,
  +r: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>) -> Data:
  match call:
    case W.Wasm.Call.done{Con{s, Nil{}}, +mem, _}:
      S.P2({s == 1 : U32}, {T.steps(d, False{}, 2n, Q.Cfg(N.resolve(N.col(d, 9), N.col(d, 4), k), ls, r,
        at <> stk, loc, cs, mem)) == Q.Cfg(k, ls, r, T.row(at) <> stk, loc, cs, mem) : S.MStep})
    case _: Empty

def finish(+call: W.Wasm.Call, +xs: List<&2, T.Round>, +d: U32, +pg: U32, +end: U32, +m: W.Wasm.Bytes, +n: Nat,
  calls: T.valid(d, False{}, pg, end, 0, m, xs), h: site(xs, d, pg, end, m, n),
  done: S.EX(j => S.P2({call == W.Wasm.Call.done{[1], T.mem(pg, U.image(xs, d, end, m)), j} : W.Wasm.Call}, K.Le(j, T.cost(xs)))),
  +k: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>) ->
  result(call, d, U.offset(n, end), k, ls, r, stk, loc, cs):
  (+j, (eq, _)) = done
  %Equal.sym(W.Wasm.Call, call, W.Wasm.Call.done{[1], T.mem(pg, U.image(xs, d, end, m)), j}, eq) :
    result(_, d, U.offset(n, end), k, ls, r, stk, loc, cs)
  ({==}, resolve(xs, d, pg, end, m, n, calls, h, k, ls, r, stk, loc, cs))

def run(+xs: List<&2, D.HashPath>, +d: U32, +pg: U32, +end: U32, +m: W.Wasm.Bytes, +n: Nat, +shape: C.shape(d),
  off: offsets(xs, d, pg, end, 0, m), +guards: D.direct(xs, d, pg, end, 0, m), taken: present(xs, n),
  +fuel: Nat, enough: K.Le(T.cost(D.rounds(xs, d, pg, end, 0, m)), fuel),
  +k: List<&2, W.Wasm.Instr>, +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>, +cs: List<&2, W.Wasm.Frame>) ->
  result(R.execute(d, False{}, pg, end, m, fuel), d, U.offset(n, end), k, ls, r, stk, loc, cs):
  finish(R.execute(d, False{}, pg, end, m, fuel), D.rounds(xs, d, pg, end, 0, m), d, pg, end, m, n,
    D.valid(xs, d, pg, end, 0, m, guards), prepare(xs, d, pg, end, 0, m, n, shape, off, guards, taken),
    D.build(d, pg, end, m, xs, guards, fuel, enough), k, ls, r, stk, loc, cs)
