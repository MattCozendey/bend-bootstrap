import Base
import ./proof.bend as J
import ./allocator.bend as A
import ./pool.bend as F
import ./spec.bend as L
import ../Retrieval/spec.bend as R
import ../../../Wasm/impl.bend as W
import ../../Cir/simulation_steps.bend as S
import ../../Machine/routines/prims.bend as U

# At every finite depth the live chain excludes all free slots, and
# every live link excludes itself from the rest of the chain.
def apart(xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor) -> Data:
  match xs:
    case Nil{}: A.excludes(n, d, m, c, 0)
    case Con{p, rest}: S.P2(A.excludes(n, d, m, c, p), apart(rest, n, d, m, c))

def simple(n: Nat, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor) -> Data:
  match n:
    case 0n: Unit
    case 1n+k:
      S.P2(A.excludes(k, d, m, L.below(d, m, c), L.link(c)), simple(k, d, m, L.below(d, m, c)))

def live(+xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor) -> Data:
  S.P2(apart(xs, n, d, m, c), simple(n, d, m, c))

def fst(-X: Data, -Y: Data, pair: S.P2(X, Y)) -> X:
  (x, _) = pair
  x

def empty(n: Nat, +d: U32, +m: W.Wasm.Bytes, +p: U32) -> A.excludes(n, d, m, R.Cursor{0, 0}, p):
  match n:
    case 0n: Unit{}
    case 1n++k: (Unit{}, empty(k, d, m, p))

def initial(+n: Nat, +d: U32, +m: W.Wasm.Bytes) -> live([], n, d, m, R.Cursor{0, 0}):
  match n:
    case 0n: (Unit{}, Unit{})
    case 1n++k:
      +c : R.Cursor = R.Cursor{0, 0}
      (empty(1n+k, d, m, 0), (empty(k, d, m, 0),
        J.second(apart([], k, d, m, c), simple(k, d, m, c), initial(k, d, m))))

def transfer(n: Nat, +d: U32, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor, +p: U32,
  f: L.frame(n, d, m, w, c), h: A.excludes(n, d, m, c, p)) -> A.excludes(n, d, w, c, p):
  match n:
    case 0n: Unit{}
    case 1n++k:
      (eq, rest) = f
      (here, tail) = h
      (here, (%Equal.sym(R.Cursor, L.below(d, w, c), L.below(d, m, c), eq) :
        A.excludes(k, d, w, _, p); transfer(k, d, m, w, L.below(d, m, c), p, rest, tail)))

def move(xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor,
  +f: L.frame(n, d, m, w, c), h: apart(xs, n, d, m, c)) -> apart(xs, n, d, w, c):
  match xs:
    case Nil{}: transfer(n, d, m, w, c, 0, f, h)
    case Con{p, rest}:
      (here, tail) = h
      (transfer(n, d, m, w, c, p, f, here), move(rest, n, d, m, w, c, f, tail))

def carry(+n: Nat, +d: U32, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor,
  f: L.frame(n, d, m, w, c), h: simple(n, d, m, c)) -> simple(n, d, w, c):
  match n:
    case 0n: Unit{}
    case 1n++k:
      (eq, +rest) = f
      (here, tail) = h
      +b = L.below(d, m, c)
      %Equal.sym(R.Cursor, L.below(d, w, c), b, eq) :
        S.P2(A.excludes(k, d, w, _, L.link(c)), simple(k, d, w, _))
      (transfer(k, d, m, w, b, L.link(c), rest, here), carry(k, d, m, w, b, rest, tail))

def extend(+xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor,
  +v: A.valid(d, L.link(c)), +nz: {U32.is_eq(L.link(c), 0) == False{} : Bool},
  a: F.away(xs, L.link(c)), h: apart(xs, n, d, m, L.below(d, m, c))) ->
  apart(xs, 1n+n, d, m, c):
  match xs:
    case Nil{}:
      (%Equal.sym(Bool, U32.is_eq(L.link(c), 0), False{}, nz) : A.free(_, d, L.link(c), 0); (v, nz), h)
    case Con{+p, +rest}:
      (ne, other) = a
      (here, tail) = h
      (((%Equal.sym(Bool, U32.is_eq(L.link(c), 0), False{}, nz) : A.free(_, d, L.link(c), p)
         (v, U.pr.u32_ne_sym(p, L.link(c), ne))), here), extend(rest, n, d, m, c, v, nz, other, tail))

def drop(+xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor,
  +nz: {U32.is_eq(L.link(c), 0) == False{} : Bool}, h: apart(xs, 1n+n, d, m, c)) ->
  S.P2(F.away(xs, L.link(c)), apart(xs, n, d, m, L.below(d, m, c))):
  match xs:
    case Nil{}:
      (_, tail) = h
      (Unit{}, tail)
    case Con{+p, +rest}:
      ((here, same), tail) = h
      +b = L.below(d, m, c)
      +i = L.link(c)
      +ne = J.second(A.valid(d, i), {U32.is_eq(i, p) == False{} : Bool},
        (%nz : A.free(_, d, i, p); here))
      +more = drop(rest, n, d, m, c, nz, tail)
      ((U.pr.u32_ne_sym(i, p, ne), fst(F.away(rest, i), apart(rest, n, d, m, b), more)),
        (same, J.second(F.away(rest, i), apart(rest, n, d, m, b), more)))

def acquire(+xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes,
  +c: R.Cursor, +next: R.Cursor, +v: A.valid(d, L.link(next)), +nz: {U32.is_eq(L.link(next), 0) == False{} : Bool},
  a: F.away(xs, L.link(next)), +eq: {L.below(d, w, next) == c : R.Cursor},
  +f: L.frame(n, d, m, w, c), h: live(L.link(next) <> xs, n, d, m, c)) -> live(xs, 1n+n, d, w, next):
  ((free, rest), chain) = h
  +b = L.below(d, w, next)
  +p = L.link(next)
  (extend(xs, n, d, w, next, v, nz, a, (%Equal.sym(R.Cursor, b, c, eq) :
    apart(xs, n, d, w, _); move(xs, n, d, m, w, c, f, rest))),
    (%Equal.sym(R.Cursor, b, c, eq) : S.P2(A.excludes(n, d, w, _, p), simple(n, d, w, _))
      (transfer(n, d, m, w, c, p, f, free), carry(n, d, m, w, c, f, chain))))

def release(+xs: List<&2, U32>, +n: Nat, +d: U32, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes,
  +c: R.Cursor, +nz: {U32.is_eq(L.link(c), 0) == False{} : Bool},
  +f: L.frame(n, d, m, w, L.below(d, m, c)), h: live(xs, 1n+n, d, m, c)) ->
  S.P2(F.away(xs, L.link(c)), live(L.link(c) <> xs, n, d, w, L.below(d, m, c))):
  (disjoint, (free, chain)) = h
  +p = L.link(c)
  +b = L.below(d, m, c)
  +more = drop(xs, n, d, m, c, nz, disjoint)
  (fst(F.away(xs, p), apart(xs, n, d, m, b), more),
    ((transfer(n, d, m, w, b, p, f, free),
      move(xs, n, d, m, w, b, f, J.second(F.away(xs, p), apart(xs, n, d, m, b), more))),
      carry(n, d, m, w, b, f, chain)))

def candidate(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor, +p: U32,
  h: @+n: Nat -> live(p <> xs, n, d, m, c)) -> A.vacant(d, m, c, p):
  +n =>
    fst(A.excludes(n, d, m, c, p), apart(xs, n, d, m, c),
      fst(apart(p <> xs, n, d, m, c), simple(n, d, m, c), h(n)))

def popped(+xs: List<&2, U32>, +d: U32, +m: W.Wasm.Bytes, +c: R.Cursor,
  h: @+n: Nat -> live(xs, n, d, m, c)) -> A.vacant(d, m, L.below(d, m, c), L.link(c)):
  +n =>
    +b = L.below(d, m, c)
    fst(A.excludes(n, d, m, b, L.link(c)), simple(n, d, m, b),
      J.second(apart(xs, 1n+n, d, m, c), simple(1n+n, d, m, c), h(1n+n)))
