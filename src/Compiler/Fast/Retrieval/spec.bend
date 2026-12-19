import Base
import ../../../Book/impl.bend as B
import ../../../Eval/impl.bend as E
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W
import ../Index/spec.bend as I
import ../State/impl.bend as St
import ../State/spec.bend as Ref
import ../../Cir/simulation_memory_bytes.bend as Y
import ../Native/impl.bend as N
import ../Packed/impl.bend as P
import ../../Cir/simulation_relation.bend as Q
import ../../Cir/simulation_steps.bend as Steps

# Proof view of a frozen writer epoch. Scratch belongs to the probe, outside
# the live spans. The arena is the caller's immutable one-based row map.
type Epoch is Data:
  Epoch{stride: U32, full: Bool, pages: U32, scratch: U32, fuel: Nat,
    bytes: W.Wasm.Bytes, arena: List<&2, B.Def>}

def stride(im: Epoch) -> U32:
  match im:
    case Epoch{d, _, _, _, _, _, _}: d

def bytes(im: Epoch) -> W.Wasm.Bytes:
  match im:
    case Epoch{_, _, _, _, _, m, _}: m

def cell(+im: Epoch, column: U32, offset: U32) -> U32:
  P.load(bytes(im), U32.add(offset, N.col(stride(im), column)))

def unpack(r: Maybe<&2, B.Def>) -> Maybe<B.Def>:
  match r:
    case None{}: None{}
    case Some{d}: Some{d}

def at(arena: List<&2, B.Def>, n: Nat) -> Maybe<B.Def>:
  match n:
    case 0n: None{}
    case 1n+i: unpack(List.get(&2, B.Def, arena, i))

def decode(im: Epoch, row: U32) -> Maybe<B.Def>:
  match im:
    case Epoch{_, _, _, _, _, _, arena}:
      at(arena, U32.to_nat(row))

# Execute the emitted lookup, with insertion disabled. A trap, exhausted
# fuel or a full chain cannot be used as evidence of absence.
def probe(im: Epoch, +k: List<&2, Word(8n)>) -> W.Wasm.Call:
  match im:
    case Epoch{+d, full, +pg, +scratch, fuel, m, _}:
      W.Wasm.call(fuel, [], [], 1n, W.Wasm.Func{2, 7n, N.lookup(full, d)},
        [scratch, U32.from_nat(List.length(&2, Word(8n), k)), 0],
        W.Wasm.Memory{pg, pg, [], W.Wasm.write.bytes(k, scratch, m)})

def accept(declined: Bool, id: U32) -> Maybe<&2, U32>:
  match declined:
    case True{}: None{}
    case False{}: Some{id}

def outcome(r: W.Wasm.Call) -> Maybe<&2, U32>:
  match r:
    case W.Wasm.Call.done{Con{+id, Nil{}}, _, _}:
      accept(U32.is_eq(id, 4294967295), id)
    case _: None{}

def handle(r: Maybe<&2, U32>) -> U32:
  match r:
    case None{}: 0
    case Some{id}: id

def slot(im: Epoch, key: List<&2, Word(8n)>) -> U32:
  handle(outcome(probe(im, key)))

def spelling(+im: Epoch, +id: U32) -> List<&2, Word(8n)>:
  W.Wasm.read.bytes(U32.to_nat(cell(im, 3, id)), bytes(im), cell(im, 2, id))

def issued(+im: Epoch, +key: List<&2, Word(8n)>) -> Data:
  Steps.P2({U32.is_eq(slot(im, key), 0) == False{} : Bool},
    {spelling(im, slot(im, key)) == key : List<&2, Word(8n)>})

# A zero result has no spelling. For a positive result the bytes at the
# issued handle witness identity independently of the bucket hash.
def identity(+im: Epoch, +key: List<&2, Word(8n)>) -> Data:
  Either<&2, &2, {slot(im, key) == 0 : U32}, {spelling(im, slot(im, key)) == key : List<&2, Word(8n)>}>

def prepared(+im: Epoch, +key: List<&2, Word(8n)>) -> Data:
  Steps.P2({outcome(probe(im, key)) == Some{slot(im, key)} : Maybe<&2, U32>}, identity(im, key))

type Cursor is Data:
  Cursor{row: U32, link: U32}

def row(c: Cursor) -> U32:
  match c:
    case Cursor{v, _}: v

def follow(end: Bool, +im: Epoch, +p: U32) -> Cursor:
  match end:
    case True{}: Cursor{0, 0}
    case False{}: Cursor{cell(im, 6, p), cell(im, 7, p)}

def below(im: Epoch, c: Cursor) -> Cursor:
  match c:
    case Cursor{_, +p}:
      follow(U32.is_eq(p, 0), im, p)

# Logical cursors consume a shadow record on the first occurrence of
# each ID, then one per duplicate. This log exists only in the proof.
def advance(same: Bool, im: Epoch, c: Cursor) -> Cursor:
  match same:
    case False{}: c
    case True{}: below(im, c)

def cursor(+im: Epoch, used: List<&2, U32>, +id: U32) -> Cursor:
  match used:
    case Nil{}: Cursor{cell(im, 4, id), cell(im, 5, id)}
    case Con{h, rest}:
      advance(U32.is_eq(h, id), im, cursor(im, rest, id))

def read(+im: Epoch, used: List<&2, U32>, id: U32) -> Maybe<B.Def>:
  decode(im, row(cursor(im, used, id)))

# The published order and edit log carry immutable arena references.
# Membership refers only to the body arena, never to a binding or a lookup.
type Entry<+im: Epoch> is Data:
  Entry{index: U32, defn: B.Def, stored: {decode(im, index) == Some{defn} : Maybe<B.Def>}}

type Change<+im: Epoch> is Data:
  Change.insert{e: Entry<im>}
  Change.replace{e: Entry<im>}
  Change.delete{k: List<&2, Word(8n)>}

def body(+im: Epoch, e: Entry<im>) -> B.Def:
  match e:
    case Entry{_, d, _}: d

def name(d: B.Def) -> List<&2, Word(8n)>:
  match d:
    case B.Def{k, _, _, _}: k

def book(+im: Epoch, es: List<&2, Entry<im>>) -> List<&2, B.Def>:
  match es:
    case Nil{}: []
    case Con{e, rest}: body(im, e) <> book(im, rest)

def edit(+im: Epoch, e: Change<im>) -> St.Edit:
  match e:
    case Change.insert{v}: St.Edit.insert{body(im, v)}
    case Change.replace{v}: St.Edit.replace{body(im, v)}
    case Change.delete{k}: St.Edit.delete{k}

def edits(+im: Epoch, es: List<&2, Change<im>>) -> List<&2, St.Edit>:
  match es:
    case Nil{}: []
    case Con{e, rest}: edit(im, e) <> edits(im, rest)

def patch(+im: Epoch, xs: List<&2, Entry<im>>, +k: List<&2, Word(8n)>, +items: List<&2, Entry<im>>) -> List<&2, Entry<im>>:
  match xs:
    case Nil{}: []
    case Con{+e, +rest}:
      Bool.pick(List<&2, Entry<im>>, S.Name.is_eq(name(body(im, e)), k),
        List.append(&2, Entry<im>, items, rest), e <> patch(im, rest, k, items))

def change(+im: Epoch, xs: List<&2, Entry<im>>, e: Change<im>) -> List<&2, Entry<im>>:
  match e:
    case Change.insert{v}: v <> xs
    case Change.replace{+v}: patch(im, xs, name(body(im, v)), [v])
    case Change.delete{k}: patch(im, xs, k, [])

def apply(+im: Epoch, es: List<&2, Change<im>>, xs: List<&2, Entry<im>>) -> List<&2, Entry<im>>:
  match es:
    case Nil{}: xs
    case Con{e, rest}: apply(im, rest, change(im, xs, e))

# Proof-side audit of an untrusted native image. A handle is justified by
# exact bytes and the raw row sequence at that handle, including shadows.
# The queried handle is consulted only when checking for surplus rows.
def audit(+im: Epoch, xs: List<&2, Entry<im>>, +used: List<&2, U32>, target: U32) -> Bool:
  match xs:
    case Nil{}: U32.is_eq(row(cursor(im, used, target)), 0)
    case Con{Entry{index, d, _}, rest}:
      +k = name(d)
      +id = slot(im, k)
      Bool.and(Bool.and(Bool.not(U32.is_eq(id, 0)), S.Name.is_eq(spelling(im, id), k)),
        Bool.and(U32.is_eq(row(cursor(im, used, id)), index), audit(im, rest, id <> used, target)))

def confirm(+im: Epoch, k: List<&2, Word(8n)>, r: Maybe<&2, U32>) -> Bool:
  match r:
    case None{}: False{}
    case Some{+id}: U32.is_eq(id, 0) || S.Name.is_eq(spelling(im, id), k)

def certified(+im: Epoch, xs: List<&2, Entry<im>>, changes: List<&2, Change<im>>, +key: List<&2, Word(8n)>) -> Bool:
  confirm(im, key, outcome(probe(im, key))) && audit(im, apply(im, changes, xs), [], slot(im, key))

# Physical partition of an ordered snapshot. Consume every occurrence
# exactly in shadow order. No queried name or Eval operation occurs here.
def partition(+im: Epoch, +target: U32, +used: List<&2, U32>, ds: List<&2, B.Def>) -> Type:
  match ds:
    case Nil{}:
      {row(cursor(im, used, target)) == 0 : U32}
    case Con{B.Def{+k, T, v, o}, rest}:
      issued(im, k) & ({read(im, used, slot(im, k)) == Some{B.Def{k, T, v, o}} : Maybe<B.Def>} &
        partition(im, target, slot(im, k) <> used, rest))

law lookup_after_edits:
  for +im: Epoch
  for +xs: List<&2, Entry<im>>
  for +changes: List<&2, Change<im>>
  for +key: List<&2, Word(8n)>
  for +ok: {certified(im, xs, changes, key) == True{} : Bool}
  {decode(im, cell(im, 4, slot(im, key))) == E.Book.get(I.edited(edits(im, changes), book(im, xs)), key) : Maybe<B.Def>}

# The two instructions return an arena index whose decoded value is
# the reference answer, with the rest of the machine state unchanged.
def answer(+im: Epoch, expected: Maybe<B.Def>, +k: List<&2, W.Wasm.Instr>,
  +ls: List<&2, W.Wasm.Label>, +r: Nat, +stk: List<&2, U32>, +loc: List<&2, U32>,
  +cs: List<&2, W.Wasm.Frame>, +mem: W.Wasm.Memory, st: Steps.MStep) -> Data:
  Sigma<&2, &2, U32, v => Steps.P2({decode(im, v) == expected : Maybe<B.Def>},
    {st == Q.Cfg(k, ls, r, v <> stk, loc, cs, mem) : Steps.MStep})>

law prepared_after_edits:
  for +im: Epoch
  for +xs: List<&2, Entry<im>>
  for +changes: List<&2, Change<im>>
  for +key: List<&2, Word(8n)>
  for +ok: {certified(im, xs, changes, key) == True{} : Bool}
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
  for +site: {cell(im, 9, at) == slot(im, key) : U32}
  for +input: {W.Wasm.inside(pg, at, N.col(stride(im), 9), 4) == True{} : Bool}
  for +fits: {W.Wasm.inside(pg, slot(im, key), N.col(stride(im), 4), 4) == True{} : Bool}
  answer(im, E.Book.get(I.edited(edits(im, changes), book(im, xs)), key), k, ls, r, stk, loc, cs,
    W.Wasm.Memory{pg, lim, gs, bytes(im)},
    Steps.msteps(2n, ts, fs, Q.Cfg(N.resolve(N.col(stride(im), 9), N.col(stride(im), 4), k),
      ls, r, at <> stk, loc, cs, W.Wasm.Memory{pg, lim, gs, bytes(im)})))

# Replace an existing body and consume it through any other prepared site.
# Only the input epoch needs a certificate. The output is the actual memory
# produced by the emitted store, with no rescan or rebinding of use sites.
law replace_live:
  for +im: Epoch
  for +xs: List<&2, Entry<im>>
  for +changes: List<&2, Change<im>>
  for +key: List<&2, Word(8n)>
  for +ok: {certified(im, xs, changes, key) == True{} : Bool}
  for +old: B.Def
  for +live: {decode(im, cell(im, 4, slot(im, key))) == Some{old} : Maybe<B.Def>}
  for +value: U32
  for +t: B.Term
  for +v: B.Term
  for +o: Bool
  for +stored: {decode(im, value) == Some{B.Def{key, t, v, o}} : Maybe<B.Def>}
  for +ts: List<&2, W.Wasm.Type>
  for +fs: List<&2, W.Wasm.Func>
  for +at: U32
  for +other: U32
  for +k: List<&2, W.Wasm.Instr>
  for +ls: List<&2, W.Wasm.Label>
  for +r: Nat
  for +stk: List<&2, U32>
  for +loc: List<&2, U32>
  for +cs: List<&2, W.Wasm.Frame>
  for +pg: U32
  for +lim: U32
  for +gs: List<&2, Bool>
  for +site: {cell(im, 9, at) == slot(im, key) : U32}
  for +alias: {cell(im, 9, other) == cell(im, 9, at) : U32}
  for +input: {W.Wasm.inside(pg, at, N.col(stride(im), 9), 4) == True{} : Bool}
  for +query: {W.Wasm.inside(pg, other, N.col(stride(im), 9), 4) == True{} : Bool}
  for +fits: {W.Wasm.inside(pg, cell(im, 9, at), N.col(stride(im), 4), 4) == True{} : Bool}
  for +apart: Y.Disj4(U32.add(other, N.col(stride(im), 9)), U32.add(cell(im, 9, at), N.col(stride(im), 4)))
  answer(im, E.Book.get(Ref.Book.apply(I.edited(edits(im, changes), book(im, xs)),
    St.Edit.replace{B.Def{key, t, v, o}}), key), k, ls, r, stk, value <> loc, cs,
    W.Wasm.Memory{pg, lim, gs, W.Wasm.write32(bytes(im), U32.add(cell(im, 9, at), N.col(stride(im), 4)), value)},
    Steps.msteps(5n, ts, fs, Q.Cfg(N.replace(N.col(stride(im), 9), N.col(stride(im), 4),
      N.resolve(N.col(stride(im), 9), N.col(stride(im), 4), k)), ls, r, at <> other <> stk, value <> loc, cs,
      W.Wasm.Memory{pg, lim, gs, bytes(im)})))
