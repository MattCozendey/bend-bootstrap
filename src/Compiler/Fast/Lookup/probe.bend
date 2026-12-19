import Base
import ../../Cir/module_valid.bend as V
import ./compare.bend as C
import ./mismatch.bend as D
import ../../Cir/module_round_trip.bend as M
import ../../Machine/shared.bend as K
import ../../../Wasm/impl.bend as W
import ../../../Book/impl.bend as B
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../Cir/simulation_numbers.bend as Z
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../../need_big.bend as J
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../Packed/spec.bend as A
import ../Packed/proof.bend as AP
import ../Build/spec.bend as T
import ../Retrieval/spec.bend as R
import ./proof.bend as L
import ./raw.bend as U
import ../../Machine/image/impl.bend as I
import ../../../Shared/shared.bend as H
import ./limit.bend as O
import ./machine.bend as G
import ./scan.bend as X
import ./fuel.bend as F
import ../Hash/entry.bend as A0
import ../Hash/state.bend as H0

def home(route: A0.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, pg: U32) -> U32:
  A0.bucket(route, R.stride(im), pg, L.temp(im, key), L.scratch(im), X.length(key))

def directory(route: A0.Route, +im: R.Epoch, key: List<&2, Word(8n)>, pg: U32) -> U32:
  H0.head(R.bytes(im), home(route, im, key, pg))

# Layout certifies read bounds, loop lengths and scratch separation.
# No invocation, comparison result, or expected handle appears here.
def layout(+route: A0.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32) -> Data:
  S.P2(A0.layout(route, R.stride(im), pg, L.temp(im, key), L.scratch(im), X.length(key)),
    S.P2(U.sealed(im, U32.add(home(route, im, key, pg), 0)),
      X.chain(32n, im, key, pg, directory(route, im, key, pg))))

def enter(+route: A0.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, pg: U32) -> S.MStep:
  H0.enter(A0.full(route), R.stride(im), pg, L.temp(im, key), L.scratch(im), X.length(key))

def compose(+k: Nat, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +id: U32, +st: S.MStep, +to: S.MStep,
  first: G.reaches(st, to), h: X.result(k, im, key, pg, id, to)) ->
  X.result(k, im, key, pg, id, st):
  (+out, (path, second)) = h
  (out, (path, G.join(st, to, T.done(pg, out, L.temp(im, key)), first, second)))

def execute(+route: A0.Route, +im: R.Epoch, +key: List<&2, Word(8n)>, +pg: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(im, key, w), h: layout(route, im, key, pg)) ->
  X.result(32n, im, key, pg, directory(route, im, key, pg), enter(route, im, key, pg)):
  (read, (safe, chain)) = h
  +s = L.scratch(im)
  +d = R.stride(im)
  +len = X.length(key)
  +m = L.temp(im, key)
  +b = home(route, im, key, pg)
  +id = directory(route, im, key, pg)
  +p = A0.x(route, s, len)
  +q = A0.y(route, s, len)
  +st = enter(route, im, key, pg)
  +to = H0.scan(False{}, d, pg, m, s, len, b, id, p, q)
  compose(32n, im, key, pg, id, st, to,
    (%U.intact(im, key, w, hw, fit, U32.add(b, 0), safe) :
      G.reaches(st, H0.scan(False{}, d, pg, m, s, len, b, _, p, q))
     A0.run(route, d, pg, m, s, len, read)),
    X.follow(32n, im, key, pg, b, id, p, q, 0, w, hw, fit, Unit{}, chain))

def accepted(+im: R.Epoch, +key: List<&2, Word(8n)>, start: U32) -> Data:
  S.P2({L.exact(32n, im, key, start) == Some{R.slot(im, key)} : Maybe<&2, U32>}, R.prepared(im, key))

def refused(+im: R.Epoch, +key: List<&2, Word(8n)>, start: U32) -> Data:
  S.P2({L.exact(32n, im, key, start) == None{} : Maybe<&2, U32>},
    {R.outcome(R.probe(im, key)) == None{} : Maybe<&2, U32>})

def verdict(+im: R.Epoch, +key: List<&2, Word(8n)>, +start: U32) -> Data:
  S.OR({R.probe(im, key) == W.Wasm.Call.not_done{} : W.Wasm.Call},
    S.OR(refused(im, key, start), accepted(im, key, start)))

def prepared(+im: R.Epoch, +key: List<&2, Word(8n)>, +start: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(im, key, w), +id: U32, +mem: W.Wasm.Memory, +steps: Nat,
  call: {R.probe(im, key) == W.Wasm.Call.done{[id], mem, steps} : W.Wasm.Call},
  issued: {U32.is_eq(id, 4294967295) == False{} : Bool},
  h: L.path(32n, im, key, start, id)) -> accepted(im, key, start):
  +out = R.outcome(R.probe(im, key))
  +r = R.slot(im, key)
  +done : {out == Some{id} : Maybe<&2, U32>} =
    (%Equal.sym(W.Wasm.Call, R.probe(im, key), W.Wasm.Call.done{[id], mem, steps}, call) :
       {R.outcome(_) == Some{id} : Maybe<&2, U32>}
     %Equal.sym(Bool, U32.is_eq(id, 4294967295), False{}, issued) :
       {R.accept(_, id) == Some{id} : Maybe<&2, U32>}
     {==})
  +same = Equal.cong(Maybe<&2, U32>, U32, answer => R.handle(answer), out, Some{id}, done)
  +to = Equal.sym(U32, r, id, same)
  L.finish({L.exact(32n, im, key, start) == Some{r} : Maybe<&2, U32>},
    {out == Some{r} : Maybe<&2, U32>}, R.identity(im, key),
    L.walk(32n, im, key, start, w, hw, fit, (%to : L.path(32n, im, key, start, _); h)),
    (%to : {out == Some{_} : Maybe<&2, U32>}; done))


def complete(+im: R.Epoch, +key: List<&2, Word(8n)>, +start: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(im, key, w), +id: U32, +mem: W.Wasm.Memory, +j: Nat,
  call: {R.probe(im, key) == W.Wasm.Call.done{[id], mem, j} : W.Wasm.Call},
  h: O.path(32n, im, key, start, id)) ->
  S.OR(refused(im, key, start), accepted(im, key, start)):
  match h:
    case Inl{p}:
      (refusal, exhausted) = p
      Inl{(exhausted,
        (%Equal.sym(W.Wasm.Call, R.probe(im, key), W.Wasm.Call.done{[id], mem, j}, call) :
           {R.outcome(_) == None{} : Maybe<&2, U32>}
         %Equal.sym(U32, id, 4294967295, refusal) :
           {R.accept(U32.is_eq(_, 4294967295), id) == None{} : Maybe<&2, U32>}
         {==}))}
    case Inr{p}:
      (ok, trace) = p
      Inr{prepared(im, key, start, w, hw, fit, id, mem, j, call, ok, trace)}

def classify(+im: R.Epoch, +key: List<&2, Word(8n)>, +start: U32, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(im, key, w), +id: U32, +mem: W.Wasm.Memory,
  path: O.path(32n, im, key, start, id), ans: F.answer(R.probe(im, key), id, mem)) -> verdict(im, key, start):
  match ans:
    case Inl{pending}: Inl{pending}
    case Inr{p}:
      (+j, call) = p
      Inr{complete(im, key, start, w, hw, fit, id, mem, j, call, path)}

def conclude(+route: A0.Route, +d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  fit: L.room(R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, w), +start: U32,
  h: X.result(32n, R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, pg, start,
    enter(route, R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, pg))) ->
  verdict(R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, start):
  (+out, (path, (+ticks, done))) = h
  +v = T.mem(pg, W.Wasm.write.bytes(key, s, m))
  +fs : List<&2, W.Wasm.Frame> = [W.Wasm.Frame{N.lookup(A0.full(route), d), [], 1n, [],
      [s, X.length(key), 0, 0, 0, 0, 0, 0, 0, 0]}]
  classify(R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, start, w, hw, fit, out, v, path,
    F.dich(ticks, fuel, fs, v, out, v, done))

# Sampled and thorough probes, every key length, including empty keys,
# 32nd-candidate hits, refusal, and insufficient evaluation fuel.
def lookup(+route: A0.Route, +d: U32, +pg: U32, +s: U32, +fuel: Nat, +m: W.Wasm.Bytes, +arena: List<&2, B.Def>,
  +key: List<&2, Word(8n)>, +w: Nat, +hw: {w == Z.H.W(32n) : Nat},
  +fit: L.room(R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, w),
  h: layout(route, R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, pg)) ->
  verdict(R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key,
    directory(route, R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, pg)):
  conclude(route, d, pg, s, fuel, m, arena, key, w, hw, fit,
    directory(route, R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, pg),
    execute(route, R.Epoch{d, A0.full(route), pg, s, fuel, m, arena}, key, pg, w, hw, fit, h))


