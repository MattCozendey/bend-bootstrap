import Base
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_memory_bytes.bend as Y
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../Index/impl.bend as I
import ../Index/spec.bend as IS
import ../State/impl.bend as St
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../Retrieval/spec.bend as R
import ../../Cir/simulation_steps.bend as Steps

# A cut is the native memory between two writer operations. Only four
# columns are relevant. Addresses and history links are byte offsets.
def load(d: U32, m: W.Wasm.Bytes, col: U32, id: U32) -> U32:
  P.load(m, U32.add(id, N.col(d, col)))

def root(+d: U32, +m: W.Wasm.Bytes, +id: U32) -> R.Cursor:
  R.Cursor{load(d, m, 4, id), load(d, m, 5, id)}

def link(c: R.Cursor) -> U32:
  match c:
    case R.Cursor{_, p}: p

def at(end: Bool, +d: U32, +m: W.Wasm.Bytes, +p: U32) -> R.Cursor:
  match end:
    case True{}: R.Cursor{0, 0}
    case False{}: R.Cursor{load(d, m, 6, p), load(d, m, 7, p)}

def below(d: U32, m: W.Wasm.Bytes, +c: R.Cursor) -> R.Cursor:
  at(U32.is_eq(link(c), 0), d, m, link(c))

# Write separation is required only along links that survive this operation.
# A pop can recycle the old link immediately. Unreachable cells are arbitrary.
def frame(n: Nat, +d: U32, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor) -> Data:
  match n:
    case 0n: Unit
    case 1n+i:
      Steps.P2({below(d, w, c) == below(d, m, c) : R.Cursor},
        frame(i, d, m, w, below(d, m, c)))

def preserve(+d: U32, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes, +c: R.Cursor) -> Type:
  @+n: Nat -> frame(n, d, m, w, c)

def index(+im: R.Epoch, e: R.Entry<im>) -> U32:
  match e:
    case R.Entry{i, _, _}: i

def overwrite(empty: Bool, c: R.Cursor, i: U32) -> R.Cursor:
  match empty:
    case True{}: c
    case False{}: R.Cursor{i, link(c)}

def delta(hit: Bool, +im: R.Epoch, +m: W.Wasm.Bytes, +w: W.Wasm.Bytes,
  +c: R.Cursor, +next: R.Cursor, e: R.Change<im>) -> Type:
  match hit e:
    case False{} _:
      {next == c : R.Cursor} & preserve(R.stride(im), m, w, c)
    case True{} R.Change.insert{x}:
      {R.row(next) == index(im, x) : U32} &
      ({below(R.stride(im), w, next) == c : R.Cursor} & preserve(R.stride(im), m, w, c))
    case True{} R.Change.replace{x}:
      {next == overwrite(U32.is_eq(R.row(c), 0), c, index(im, x)) : R.Cursor} &
      preserve(R.stride(im), m, w, c)
    case True{} R.Change.delete{_}:
      {next == below(R.stride(im), m, c) : R.Cursor} &
      preserve(R.stride(im), m, w, below(R.stride(im), m, c))

def focus(+im: R.Epoch, m: W.Wasm.Bytes, key: List<&2, Word(8n)>) -> R.Cursor:
  root(R.stride(im), m, R.slot(im, key))

# A never-interned edit has no address. For that no-op only, separate
# absent names logically. All issued edits dispatch on word offsets.
def routed(+im: R.Epoch, +name: List<&2, Word(8n)>, +key: List<&2, Word(8n)>) -> Bool:
  Bool.pick(Bool, U32.is_eq(R.slot(im, name), 0), S.Name.is_eq(name, key),
    U32.is_eq(R.slot(im, name), R.slot(im, key)))

# Stores are listed most recent first, including allocation metadata
# and directory updates. Identify the last writer of each relevant word
# by its address. No premise about a post-state lookup is needed.
type Store is Data:
  Store{address: U32, value: U32}

type Batch is Data:
  Batch{saved: U32, stores: List<&2, Store>}

def flush(m: W.Wasm.Bytes, stores: List<&2, Store>) -> W.Wasm.Bytes:
  match stores:
    case Nil{}: m
    case Con{Store{a, v}, rest}: W.Wasm.write32(flush(m, rest), a, v)

def reaches(+m: W.Wasm.Bytes, stores: List<&2, Store>, +a: U32, +v: U32) -> Data:
  match stores:
    case Nil{}: {P.load(m, a) == v : U32}
    case Con{Store{+p, x}, rest}:
      Either<&2, &2, Steps.P2({p == a : U32}, {x == v : U32}),
        Steps.P2(Y.Disj4(a, p), reaches(m, rest, a, v))>

def addr(d: U32, column: U32, i: U32) -> U32:
  U32.add(i, N.col(d, column))

def points(+d: U32, +m: W.Wasm.Bytes, +stores: List<&2, Store>, +col: U32, +i: U32, +c: R.Cursor) -> Data:
  Steps.P2(reaches(m, stores, addr(d, col, i), R.row(c)),
    reaches(m, stores, addr(d, U32.inc(col), i), link(c)))

def saved(end: Bool, d: U32, m: W.Wasm.Bytes, stores: List<&2, Store>, p: U32, c: R.Cursor) -> Data:
  match end:
    case True{}: {R.Cursor{0, 0} == c : R.Cursor}
    case False{}: points(d, m, stores, 6, p, c)

def disjoint(stores: List<&2, Store>, +a: U32) -> Data:
  match stores:
    case Nil{}: Unit
    case Con{Store{p, _}, rest}: Steps.P2(Y.Disj4(a, p), disjoint(rest, a))

def outside(end: Bool, +d: U32, +stores: List<&2, Store>, +p: U32) -> Data:
  match end:
    case True{}: Unit
    case False{}: Steps.P2(disjoint(stores, addr(d, 6, p)), disjoint(stores, addr(d, 7, p)))

def separate(n: Nat, +d: U32, +m: W.Wasm.Bytes, +stores: List<&2, Store>, +c: R.Cursor) -> Data:
  match n:
    case 0n: Unit
    case 1n+i:
      Steps.P2(outside(U32.is_eq(link(c), 0), d, stores, link(c)),
        separate(i, d, m, stores, below(d, m, c)))

def safe(+d: U32, +m: W.Wasm.Bytes, +stores: List<&2, Store>, +c: R.Cursor) -> Type:
  @+n: Nat -> separate(n, d, m, stores, c)

def layout(hit: Bool, +im: R.Epoch, +m: W.Wasm.Bytes, +stores: List<&2, Store>,
  +id: U32, +c: R.Cursor, +p: U32, e: R.Change<im>) -> Type:
  match hit e:
    case False{} _:
      points(R.stride(im), m, stores, 4, id, c) & safe(R.stride(im), m, stores, c)
    case True{} R.Change.insert{x}:
      points(R.stride(im), m, stores, 4, id, R.Cursor{index(im, x), p}) &
      (saved(U32.is_eq(p, 0), R.stride(im), m, stores, p, c) & safe(R.stride(im), m, stores, c))
    case True{} R.Change.replace{x}:
      points(R.stride(im), m, stores, 4, id, overwrite(U32.is_eq(R.row(c), 0), c, index(im, x))) &
      safe(R.stride(im), m, stores, c)
    case True{} R.Change.delete{_}:
      points(R.stride(im), m, stores, 4, id, below(R.stride(im), m, c)) &
      safe(R.stride(im), m, stores, below(R.stride(im), m, c))

# The trace is proof data. It does not retain snapshots in the compiler.
# One event covers one logical edit, including a no-op on a missing key.
def trace(+im: R.Epoch, +key: List<&2, Word(8n)>, +m: W.Wasm.Bytes, es: List<&2, R.Change<im>>,
  cuts: List<&2, Batch>) -> Type:
  match es cuts:
    case Nil{} Nil{}: {m == R.bytes(im) : W.Wasm.Bytes}
    case Con{+e, rest} Con{Batch{+p, +stores}, more}:
      R.prepared(im, I.target(R.edit(im, e))) &
        (layout(routed(im, I.target(R.edit(im, e)), key), im, m, stores,
          R.slot(im, key), focus(im, m, key), p, e) & trace(im, key, flush(m, stores), rest, more))
    case _ _: Empty

def seed(+im: R.Epoch, xs: List<&2, R.Entry<im>>, acc: List<&2, R.Change<im>>) -> List<&2, R.Change<im>>:
  match xs:
    case Nil{}: acc
    case Con{e, rest}: seed(im, rest, R.Change.insert{e} <> acc)

# No audit of the resulting image appears in this contract.
law read_from_writes:
  for +im: R.Epoch
  for +xs: List<&2, R.Entry<im>>
  for +edits: List<&2, R.Change<im>>
  for +key: List<&2, Word(8n)>
  for +start: W.Wasm.Bytes
  for +cuts: List<&2, Batch>
  for +ready: R.prepared(im, key)
  for +empty: {focus(im, start, key) == R.Cursor{0, 0} : R.Cursor}
  for writes: trace(im, key, start, seed(im, xs, edits), cuts)
  {R.decode(im, R.cell(im, 4, R.slot(im, key))) ==
    E.Book.get(IS.edited(R.edits(im, edits), R.book(im, xs)), key) : Maybe<B.Def>}

law prepared_from_writes:
  for +im: R.Epoch
  for +xs: List<&2, R.Entry<im>>
  for +edits: List<&2, R.Change<im>>
  for +key: List<&2, Word(8n)>
  for +start: W.Wasm.Bytes
  for +cuts: List<&2, Batch>
  for +ready: R.prepared(im, key)
  for +empty: {focus(im, start, key) == R.Cursor{0, 0} : R.Cursor}
  for writes: trace(im, key, start, seed(im, xs, edits), cuts)
  for +ts: List<&2, W.Wasm.Type>
  for +fs: List<&2, W.Wasm.Func>
  for +at: U32
  for +k: List<&2, W.Wasm.Instr>
  for +ls: List<&2, W.Wasm.Label>
  for +r: Nat
  for +stk: List<&2, U32>
  for +loc: List<&2, U32>
  for +cs: List<&2, W.Wasm.Frame>
  for +pg: U32
  for +lim: U32
  for +gs: List<&2, Bool>
  for +site: {R.cell(im, 9, at) == R.slot(im, key) : U32}
  for +input: {W.Wasm.inside(pg, at, N.col(R.stride(im), 9), 4) == True{} : Bool}
  for +fits: {W.Wasm.inside(pg, R.slot(im, key), N.col(R.stride(im), 4), 4) == True{} : Bool}
  R.answer(im, E.Book.get(IS.edited(R.edits(im, edits), R.book(im, xs)), key), k, ls, r, stk, loc, cs,
    W.Wasm.Memory{pg, lim, gs, R.bytes(im)},
    Steps.msteps(2n, ts, fs, Q.Cfg(N.resolve(N.col(R.stride(im), 9), N.col(R.stride(im), 4), k),
      ls, r, at <> stk, loc, cs, W.Wasm.Memory{pg, lim, gs, R.bytes(im)})))

