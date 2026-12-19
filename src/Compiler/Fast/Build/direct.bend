import Base
import ../Packed/impl.bend as P
import ../../../Wasm/impl.bend as W
import ../Writer/spec.bend as L
import ../Writer/paths.bend as X
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as B
import ./spec.bend as T
import ./proof.bend as TP
import ./sample.bend as H
import ./insert.bend as I
import ./result.bend as G

# Proof-only branch choices. No caller-supplied return values, step
# counts, writes, callee traces or final memory enter the certificate.
type HashPath is Data:
  wide{}
  pair{}
  triple{}
  short{}
  zero{}

def ticks(w: HashPath) -> Nat:
  match w:
    case wide{}: 47n
    case pair{}: 30n
    case triple{}: 43n
    case short{}: 37n
    case zero{}: 19n

def hash(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, w: HashPath) -> U32:
  match w:
    case wide{}: H.long_v10(d, pg, at, prev, m)
    case pair{}: H.medium_v3(d, pg, at, prev, m)
    case triple{}: H.three_v6(d, pg, at, prev, m)
    case short{}: H.tiny_v4(d, pg, at, prev, m)
    case zero{}: 0

def guards(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, w: HashPath) -> Data:
  match w:
    case wide{}: H.long_ok(d, pg, at, prev, m)
    case pair{}: H.medium_ok(d, pg, at, prev, m)
    case triple{}: H.three_ok(d, pg, at, prev, m)
    case short{}: H.tiny_ok(d, pg, at, prev, m)
    case zero{}: H.empty_ok(d, pg, at, prev, m)

def x(n: U32, w: HashPath) -> U32:
  match w:
    case wide{}: U32.sub(n, 4)
    case pair{}: 0
    case triple{}: 0
    case short{}: 0
    case zero{}: 0

def y(a: U32, n: U32, w: HashPath) -> U32:
  match w:
    case wide{}: U32.sub(U32.add(a, n), 4)
    case pair{}: 0
    case triple{}: 0
    case short{}: 0
    case zero{}: 0


def hashed(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath) -> S.MStep:
  +a = T.start(d, at, m)
  +n = H.size(d, at, m)
  H.state(d, pg, at, prev, m, 5n, a, n, hash(d, pg, at, prev, m, w), 0, 0, x(n, w), y(a, n, w))

def sample(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath, h: guards(d, pg, at, prev, m, w)) ->
  {T.steps(d, False{}, ticks(w), T.fetch(d, False{}, pg, at, prev, m)) ==
    hashed(d, pg, at, prev, m, w) : S.MStep}:
  match w:
    case wide{}: H.long(d, pg, at, prev, m, h)
    case pair{}: H.medium(d, pg, at, prev, m, h)
    case triple{}: H.three(d, pg, at, prev, m, h)
    case short{}: H.tiny(d, pg, at, prev, m, h)
    case zero{}: H.empty(d, pg, at, prev, m, h)

def slot(+d: U32, +m: W.Wasm.Bytes) -> U32:
  U32.add(P.load(m, U32.add(0, d)), 4)

def bucket(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath) -> U32:
  +a = T.start(d, at, m)
  +n = H.size(d, at, m)
  H.fold_v4(d, pg, at, prev, m, a, n, hash(d, pg, at, prev, m, w), x(n, w), y(a, n, w))

def names(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath) -> List<&2, L.Store>:
  +a = T.start(d, at, m)
  +n = H.size(d, at, m)
  +b = bucket(d, pg, at, prev, m, w)
  H.allocate_stores(d, pg, at, prev, m, a, n, b, x(n, w), y(a, n, w), P.load(m, U32.add(b, 0)))

def fresh(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath) -> Data:
  +a = T.start(d, at, m)
  +n = H.size(d, at, m)
  +b = bucket(d, pg, at, prev, m, w)
  S.P2(guards(d, pg, at, prev, m, w),
    S.P2(H.fold_ok(d, pg, at, prev, m, a, n, hash(d, pg, at, prev, m, w), x(n, w), y(a, n, w)),
      H.allocate_ok(d, pg, at, prev, m, a, n, b, x(n, w), y(a, n, w), P.load(m, U32.add(b, 0)))))

def fetch(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath, h: fresh(d, pg, at, prev, m, w)) ->
  {T.steps(d, False{}, Nat.add(ticks(w), 58n), T.fetch(d, False{}, pg, at, prev, m)) ==
    T.found(d, pg, at, T.start(d, at, m), prev, slot(d, m), L.flush(m, names(d, pg, at, prev, m, w))) : S.MStep}:
  (test, (fold, new)) = h
  +a = T.start(d, at, m)
  +n = H.size(d, at, m)
  +b = bucket(d, pg, at, prev, m, w)
  +head = P.load(m, U32.add(b, 0))
  +ts = T.types()
  +fs = T.funcs(d, False{})
  +done = T.found(d, pg, at, a, prev, slot(d, m), L.flush(m, names(d, pg, at, prev, m, w)))
  S.steps.then(ticks(w), 58n, ts, fs, T.fetch(d, False{}, pg, at, prev, m), hashed(d, pg, at, prev, m, w), done,
    sample(d, pg, at, prev, m, w, test),
    S.steps.then(22n, 36n, ts, fs, hashed(d, pg, at, prev, m, w),
      H.state(d, pg, at, prev, m, 27n, a, n, b, head, 32, x(n, w), y(a, n, w)), done,
      H.fold(d, pg, at, prev, m, a, n, hash(d, pg, at, prev, m, w), x(n, w), y(a, n, w), fold),
      H.allocate(d, pg, at, prev, m, a, n, b, x(n, w), y(a, n, w), head, new)))

def rows(+d: U32, at: U32, m: W.Wasm.Bytes) -> List<&2, L.Store>:
  [L.Store{L.addr(d, 4, slot(d, m)), T.row(at)}]

def ok(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath) -> Data:
  +id = slot(d, m)
  S.P2(T.bounds(d, pg, at),
    S.P2(fresh(d, pg, at, prev, m, w),
      S.P2({T.accepted_id(id) == True{} : Bool},
        S.P2(I.bind_ok(d, id, T.row(at), pg, L.flush(m, names(d, pg, at, prev, m, w))),
          {U32.is_zero(T.eqz(id)) == True{} : Bool}))))

def calls(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath, h: ok(d, pg, at, prev, m, w)) ->
  T.calls(d, False{}, pg, at, prev, m, slot(d, m), Nat.add(ticks(w), 58n), 31n, names(d, pg, at, prev, m, w), rows(d, at, m)):
  (bounds, (get, (accepted, (edit, nz)))) = h
  (bounds, (fetch(d, pg, at, prev, m, w, get), (accepted,
    (I.bind(d, False{}, pg, at, T.start(d, at, m), slot(d, m), L.flush(m, names(d, pg, at, prev, m, w)), edit), nz))))

def next(+d: U32, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes, +w: HashPath) -> W.Wasm.Bytes:
  L.flush(m, T.stores(d, at, slot(d, m), names(d, pg, at, prev, m, w), rows(d, at, m)))

def rounds(windows: List<&2, HashPath>, +d: U32, +pg: U32, end: U32, +prev: U32, +m: W.Wasm.Bytes) -> List<&2, T.Round>:
  match windows:
    case Nil{}: []
    case Con{+w, rest}:
      +at = U32.sub(end, 4)
      T.Round{slot(d, m), 0, Nat.add(ticks(w), 58n), 31n, names(d, pg, at, prev, m, w), rows(d, at, m)} <>
        rounds(rest, d, pg, at, slot(d, m), next(d, pg, at, prev, m, w))

def direct(windows: List<&2, HashPath>, +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes) -> Data:
  match windows:
    case Nil{}: {U32.is_zero(end) == True{} : Bool}
    case Con{+w, rest}:
      +at = U32.sub(end, 4)
      S.P2({U32.is_zero(end) == False{} : Bool},
        S.P2(ok(d, pg, at, prev, m, w), direct(rest, d, pg, at, slot(d, m), next(d, pg, at, prev, m, w))))

def valid(+windows: List<&2, HashPath>, +d: U32, +pg: U32, +end: U32, +prev: U32, +m: W.Wasm.Bytes,
  h: direct(windows, d, pg, end, prev, m)) ->
  T.valid(d, False{}, pg, end, prev, m, rounds(windows, d, pg, end, prev, m)):
  match windows:
    case Nil{}: h
    case Con{+w, +rest}:
      (nz, (one, more)) = h
      +at = U32.sub(end, 4)
      (nz, (calls(d, pg, at, prev, m, w, one), valid(rest, d, pg, at, slot(d, m), next(d, pg, at, prev, m, w), more)))

def build(+d: U32, +pg: U32, +end: U32, +m: W.Wasm.Bytes, +windows: List<&2, HashPath>,
  h: direct(windows, d, pg, end, 0, m), +fuel: Nat, enough: B.Le(T.cost(rounds(windows, d, pg, end, 0, m)), fuel)) ->
  S.EX(j => S.P2({G.execute(d, False{}, pg, end, m, fuel) ==
    W.Wasm.Call.done{[1], T.mem(pg, T.apply(T.batches(rounds(windows, d, pg, end, 0, m), d, end), m)), j} : W.Wasm.Call},
    B.Le(j, T.cost(rounds(windows, d, pg, end, 0, m))))):
  T.build(d, False{}, pg, end, m, rounds(windows, d, pg, end, 0, m),
    valid(windows, d, pg, end, 0, m, h), fuel, enough)
