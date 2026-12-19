import Base
import ../../../Wasm/impl.bend as W
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as S
import ../Writer/spec.bend as L
import ../../need_big.bend as B

# Proof-only views into the emitted build body. The two call checkpoints
# use the actual signature table and the caller's suspended frame.
def types() -> List<&2, W.Wasm.Type>:
  [W.Wasm.Type{1n, 1n}, W.Wasm.Type{2n, 1n}, W.Wasm.Type{3n, 1n}]

def funcs(+d: U32, full: Bool) -> List<&2, W.Wasm.Func>:
  [W.Wasm.Func{2, 7n, N.lookup(full, d)}, W.Wasm.Func{1, 2n, N.edit(d)},
    W.Wasm.Func{0, 2n, N.build(d)}, W.Wasm.Func{0, 1n, N.read_batch(d)},
    W.Wasm.Func{1, 0n, N.replace_batch(d)}]

def mem(+pg: U32, m: W.Wasm.Bytes) -> W.Wasm.Memory:
  W.Wasm.Memory{pg, pg, [], m}

def steps(d: U32, full: Bool, n: Nat, c: S.MStep) -> S.MStep:
  S.msteps(n, types(), funcs(d, full), c)

def body(code: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  match code:
    case Con{W.Wasm.Instr.block{_, xs}, _}: xs
    case Con{W.Wasm.Instr.loop{_, xs}, _}: xs
    case _: []

def skip(n: Nat, xs: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  List.drop(&2, W.Wasm.Instr, xs, n)

def each(d: U32) -> List<&2, W.Wasm.Instr>:
  body(skip(3n, body(body(N.build(d)))))

def bind(d: U32) -> List<&2, W.Wasm.Instr>:
  body(skip(13n, each(d)))

def outer(d: U32) -> List<&2, W.Wasm.Label>:
  [W.Wasm.Label{0n, None{}, skip(1n, body(N.build(d))), 0n}, W.Wasm.Label{1n, None{}, [], 0n}]

def labels(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, Some{each(d)}, [], 0n} <> outer(d)

def inner(+d: U32) -> List<&2, W.Wasm.Label>:
  W.Wasm.Label{0n, None{}, skip(14n, each(d)), 0n} <> labels(d)

def enter(d: U32, pg: U32, end: U32, m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(N.build(d), [], 1n, [], [end, 0, 0], [], mem(pg, m))

def loop(+d: U32, pg: U32, end: U32, old: U32, prev: U32, m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(each(d), labels(d), 1n, [], [end, old, prev], [], mem(pg, m))

def done(pg: U32, ok: U32, m: W.Wasm.Bytes) -> S.MStep:
  S.MStep.done{[ok], mem(pg, m)}

def start(d: U32, at: U32, m: W.Wasm.Bytes) -> U32:
  L.load(d, m, 8, at)

def last(d: U32, at: U32, m: W.Wasm.Bytes) -> U32:
  P.load(m, U32.add(at, U32.add(N.col(d, 8), 4)))

def row(at: U32) -> U32:
  U32.add(U32.shrn(at, 2n), 1)

def fetch(+d: U32, full: Bool, pg: U32, +at: U32, prev: U32, +m: W.Wasm.Bytes) -> S.MStep:
  +a = start(d, at, m)
  Q.Cfg(N.lookup(full, d), [], 1n, [], [a, U32.sub(last(d, at, m), a), 1, 0, 0, 0, 0, 0, 0, 0],
    [W.Wasm.Frame{skip(12n, each(d)), labels(d), 1n, [], [at, a, prev]}], mem(pg, m))

def found(+d: U32, pg: U32, at: U32, a: U32, prev: U32, id: U32, m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(skip(12n, each(d)), labels(d), 1n, [id], [at, a, prev], [], mem(pg, m))

def edit(+d: U32, pg: U32, +at: U32, a: U32, +id: U32, m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(N.edit(d), [], 1n, [], [id, row(at), 0, 0],
    [W.Wasm.Frame{skip(11n, bind(d)), inner(d), 1n, [], [at, a, id]}], mem(pg, m))

def edited(+d: U32, pg: U32, at: U32, a: U32, id: U32, result: U32, m: W.Wasm.Bytes) -> S.MStep:
  Q.Cfg(skip(11n, bind(d)), inner(d), 1n, [result], [at, a, id], [], mem(pg, m))

def publish(d: U32, at: U32, id: U32, m: W.Wasm.Bytes) -> W.Wasm.Bytes:
  W.Wasm.write32(m, L.addr(d, 9, at), id)

def eqz(x: U32) -> U32:
  Bool.to_u32(U32.is_zero(x))

def accepted_id(id: U32) -> Bool:
  U32.is_zero(Bool.to_u32(U32.is_eq(id, 4294967295)))

# A round records only subcall work and its stores. No control-flow
# steps or prepared-handle writes are supplied by the witness.
type Round is Data:
  Round{id: U32, saved: U32, lookup: Nat, edit: Nat, names: List<&2, L.Store>, rows: List<&2, L.Store>}

def stores(d: U32, at: U32, id: U32, names: List<&2, L.Store>, rows: List<&2, L.Store>) -> List<&2, L.Store>:
  L.Store{L.addr(d, 9, at), id} <> List.append(&2, L.Store, rows, names)

def batches(xs: List<&2, Round>, +d: U32, end: U32) -> List<&2, L.Batch>:
  match xs:
    case Nil{}: []
    case Con{Round{id, saved, _, _, names, rows}, rest}:
      +at = U32.sub(end, 4)
      L.Batch{saved, stores(d, at, id, names, rows)} <> batches(rest, d, at)

def apply(xs: List<&2, L.Batch>, m: W.Wasm.Bytes) -> W.Wasm.Bytes:
  match xs:
    case Nil{}: m
    case Con{L.Batch{_, ws}, rest}: apply(rest, L.flush(m, ws))

def finished(xs: List<&2, Round>) -> Bool:
  match xs:
    case Nil{}: True{}
    case Con{_, _}: False{}

def resume(stop: Bool, +d: U32, pg: U32, end: U32, old: U32, prev: U32, m: W.Wasm.Bytes) -> S.MStep:
  match stop:
    case False{}: loop(d, pg, end, old, prev, m)
    case True{}: Q.Cfg(skip(18n, bind(d)), inner(d), 1n, [], [end, old, prev], [], mem(pg, m))

def work(xs: List<&2, Round>) -> Nat:
  match xs:
    case Nil{}: 3n
    case Con{Round{_, _, k, q, _, _}, rest}: 12n+Nat.add(k, 13n+Nat.add(q, 7n+work(rest)))

def cost(+xs: List<&2, Round>) -> Nat:
  match xs:
    case Nil{}: 8n
    case Con{r, rest}: 6n+work(r <> rest)

def bounds(+d: U32, +pg: U32, +at: U32) -> Data:
  S.P2({W.Wasm.inside(pg, at, N.col(d, 8), 4) == True{} : Bool},
    S.P2({W.Wasm.inside(pg, at, U32.add(N.col(d, 8), 4), 4) == True{} : Bool},
      {W.Wasm.inside(pg, at, N.col(d, 9), 4) == True{} : Bool}))

def calls(+d: U32, +full: Bool, +pg: U32, +at: U32, +prev: U32, +m: W.Wasm.Bytes,
  +id: U32, k: Nat, q: Nat, names: List<&2, L.Store>, rows: List<&2, L.Store>) -> Data:
  +a = start(d, at, m)
  +u = L.flush(m, names)
  S.P2(bounds(d, pg, at),
    S.P2({steps(d, full, k, fetch(d, full, pg, at, prev, m)) == found(d, pg, at, a, prev, id, u) : S.MStep},
      S.P2({accepted_id(id) == True{} : Bool},
        S.P2({steps(d, full, q, edit(d, pg, at, a, id, u)) == edited(d, pg, at, a, id, id, L.flush(u, rows)) : S.MStep},
          {U32.is_zero(eqz(id)) == True{} : Bool}))))

def valid(+d: U32, +full: Bool, +pg: U32, +end: U32, prev: U32, +m: W.Wasm.Bytes, xs: List<&2, Round>) -> Data:
  match xs:
    case Nil{}: {U32.is_zero(end) == True{} : Bool}
    case Con{Round{+id, _, k, q, +names, +rows}, rest}:
      +at = U32.sub(end, 4)
      S.P2({U32.is_zero(end) == False{} : Bool},
        S.P2(calls(d, full, pg, at, prev, m, id, k, q, names, rows),
          valid(d, full, pg, at, id, L.flush(m, stores(d, at, id, names, rows)), rest)))

# Each successful lookup and edit determines one reverse-order build
# iteration. The generated Wasm publishes the resolved handle at the
# corresponding source site, giving the exact final writer image.
law build:
  for +d: U32
  for +full: Bool
  for +pg: U32
  for +end: U32
  for +m: W.Wasm.Bytes
  for +xs: List<&2, Round>
  for h: valid(d, full, pg, end, 0, m, xs)
  for +fuel: Nat
  for enough: B.Le(cost(xs), fuel)
  S.EX(j => S.P2({W.Wasm.call(fuel, types(), funcs(d, full), 1n, W.Wasm.Func{0, 2n, N.build(d)},
    [end], mem(pg, m)) == W.Wasm.Call.done{[1], mem(pg, apply(batches(xs, d, end), m)), j} : W.Wasm.Call},
    B.Le(j, cost(xs))))
