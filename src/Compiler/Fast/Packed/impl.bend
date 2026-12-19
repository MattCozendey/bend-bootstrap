import Base
import ../../../Book/impl.bend as B
import ../../../Shared/shared.bend as S
import ../../../Wasm/impl.bend as W

# A handle is the byte offset of a word in each column. Offset zero and
# row zero denote absence. Row numbers refer to the caller's immutable arena.
def word(r: W.Wasm.Peek<U32>) -> U32:
  match r:
    case W.Wasm.Peek{v, _}:
      v

def load(m: W.Wasm.Bytes, at: U32) -> U32:
  word(W.Wasm.read32(m, at))

def byte(r: W.Wasm.Peek<Word(8n)>) -> Word(8n):
  match r:
    case W.Wasm.Peek{b, _}:
      b

# Offsets are cumulative. The previous end is the start of this name.
type Arena is Data:
  Arena{used: U32, bytes: W.Wasm.Bytes, ends: W.Wasm.Bytes}

type Links is Data:
  Links{mask: U32, heads: W.Wasm.Bytes, next: W.Wasm.Bytes}

type Names is Data:
  Names{last: U32, hashes: W.Wasm.Bytes, arena: Arena, links: Links}

type Token is Data:
  Token{hash: U32, len: U32}

def mix(+x: U32) -> U32:
  +a = U32.xor(x, U32.shln(x, 13n))
  +b = U32.xor(a, U32.shrn(a, 17n))
  U32.xor(b, U32.shln(b, 5n))

def guard(ok: Bool, more: Unit -> Token) -> Token:
  match ok:
    case False{}:
      Token{0, 1073741824}
    case True{}:
      more(Unit{})

def fold(+h: U32, x: U32) -> U32:
  U32.xor(U32.add(U32.shln(h, 5n), h), x)

def fingerprint(k: List<&2, Word(8n)>, +h: U32, +len: U32) -> Token:
  match k:
    case Nil{}:
      Token{mix(U32.add(h, len)), len}
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      +lo = U32.or(S.Byte.to_u32(a), U32.shln(S.Byte.to_u32(b), 8n))
      +hi = U32.or(S.Byte.to_u32(c), U32.shln(S.Byte.to_u32(d), 8n))
      +x = U32.or(lo, U32.shln(hi, 16n))
      guard(U32.is_le(len, 1073741819), u => fingerprint(rest, fold(h, x), U32.add(len, 4)))
    case Con{b, rest}:
      fingerprint(rest, fold(h, S.Byte.to_u32(b)), U32.inc(len))

def exact(xs: List<&2, Word(8n)>, +m: W.Wasm.Bytes, +at: U32, ok: Bool) -> Bool:
  match xs ok:
    case _ False{}:
      False{}
    case Nil{} True{}:
      True{}
    case Con{x, rest} True{}:
      exact(rest, m, U32.inc(at), S.Byte.is_eq(x, byte(W.Wasm.read8(m, at))))

def compare(size: Bool, k: List<&2, Word(8n)>, m: W.Wasm.Bytes, start: U32) -> Bool:
  match size:
    case False{}:
      False{}
    case True{}:
      exact(k, m, start, True{})

def check(hit: Bool, arena: Arena, +id: U32, k: List<&2, Word(8n)>, len: U32) -> Bool:
  match hit arena:
    case False{} _:
      False{}
    case True{} Arena{_, bytes, +ends}:
      +start = load(ends, U32.sub(id, 4))
      compare(U32.is_eq(U32.sub(load(ends, id), start), len), k, bytes, start)

def choose(hit: Bool, id: U32, more: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match hit:
    case True{}:
      Some{id}
    case False{}:
      more(Unit{})

# None means decline, never a miss. At the probe bound the caller can
# keep the old snapshot and switch strategies without publishing a false miss.
def seek(fuel: Nat, +id: U32, stop: Bool, +hashes: W.Wasm.Bytes, +arena: Arena, +next: W.Wasm.Bytes,
  +k: List<&2, Word(8n)>, +h: U32, +len: U32) -> Maybe<&2, U32>:
  match fuel stop:
    case 0n _:
      None{}
    case 1n+_ True{}:
      Some{0}
    case 1n+n False{}:
      +hit = check(U32.is_eq(load(hashes, id), h), arena, id, k, len)
      +more = load(next, id)
      choose(hit, id, u => seek(n, more, U32.is_eq(more, 0), hashes, arena, next, k, h, len))

def bucket(h: U32, mask: U32) -> U32:
  U32.shln(U32.and(h, mask), 2n)

def probe_if(ok: Bool, names: Names, k: List<&2, Word(8n)>, t: Token) -> Maybe<&2, U32>:
  match ok names t:
    case False{} _ _:
      None{}
    case True{} Names{_, hashes, arena, Links{mask, heads, next}} Token{+h, len}:
      +id = load(heads, bucket(h, mask))
      seek(32n, id, U32.is_eq(id, 0), hashes, arena, next, k, h, len)

def probe(names: Names, k: List<&2, Word(8n)>, t: Token) -> Maybe<&2, U32>:
  match t:
    case Token{h, +len}:
      probe_if(U32.is_lt(len, 1073741824), names, k, Token{h, len})

def Names.find(names: Names, +k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  probe(names, k, fingerprint(k, 0, 0))

def link(links: Links, h: U32, +id: U32) -> Links:
  match links:
    case Links{+mask, +heads, next}:
      +b = bucket(h, mask)
      Links{mask, W.Wasm.write32(heads, b, id), W.Wasm.write32(next, id, load(heads, b))}

def rebuild(n: Nat, +id: U32, +hashes: W.Wasm.Bytes, links: Links) -> Links:
  match n:
    case 0n:
      links
    case 1n+m:
      rebuild(m, U32.add(id, 4), hashes, link(links, load(hashes, id), id))

def resize(grow: Bool, last: U32, hashes: W.Wasm.Bytes, links: Links) -> Links:
  match grow links:
    case False{} prev:
      prev
    case True{} Links{mask, _, _}:
      rebuild(U32.to_nat(U32.shrn(last, 2n)), 4, hashes,
        Links{U32.inc(U32.shl(mask)), W.Wasm.Bytes.zero{}, W.Wasm.Bytes.zero{}})

type Intern is Data:
  Intern{id: U32, names: Names}

def fresh(room: Bool, +last: U32, +hashes: W.Wasm.Bytes, bytes: W.Wasm.Bytes, ends: W.Wasm.Bytes,
  +used: U32, +end: U32, +mask: U32, heads: W.Wasm.Bytes, next: W.Wasm.Bytes,
  k: List<&2, Word(8n)>, +h: U32) -> Maybe<Intern>:
  match room:
    case False{}:
      None{}
    case True{}:
      +id = U32.add(last, 4)
      +a : Arena = Arena{end, W.Wasm.write.bytes(k, used, bytes), W.Wasm.write32(ends, id, end)}
      +dir = resize(U32.is_lt(mask, U32.shrn(last, 2n)), last, hashes, Links{mask, heads, next})
      Some{Intern{id, Names{id, W.Wasm.write32(hashes, id, h), a, link(dir, h, id)}}}

def intern(missing: Bool, id: U32, names: Names, k: List<&2, Word(8n)>, t: Token) -> Maybe<Intern>:
  match missing names t:
    case False{} ns _:
      Some{Intern{id, ns}}
    case True{} Names{+last, hashes, Arena{+used, bytes, ends}, Links{mask, heads, next}} Token{h, len}:
      +end = U32.add(used, len)
      fresh(U32.is_le(used, end) && U32.is_lt(last, 1073741820), last, hashes, bytes, ends, used, end,
        mask, heads, next, k, h)

# The top row is hot. Only shadowing pushes allocate a history record.
type Rows is Data:
  Rows{visible: W.Wasm.Bytes, stack: W.Wasm.Bytes, last: U32, saved: W.Wasm.Bytes, prev: W.Wasm.Bytes}

type Edit is Data:
  Edit.push{row: U32}
  Edit.replace{row: U32}
  Edit.pop{}

def publish(rows: Rows, id: U32, row: U32) -> Rows:
  match rows:
    case Rows{m, s, n, v, p}:
      Rows{W.Wasm.write32(m, id, row), s, n, v, p}

def Rows.read(rows: Rows, id: U32) -> U32:
  match rows:
    case Rows{m, _, _, _, _}:
      load(m, id)

# prev[0] links the unused history slots of this version. Recycling
# writes only the new root. Readers of an older root keep its links.
def recycle(+p: W.Wasm.Bytes, +i: U32) -> W.Wasm.Bytes:
  W.Wasm.write32(W.Wasm.write32(p, i, load(p, 0)), 0, i)

def slot(+p: W.Wasm.Bytes, n: U32) -> U32:
  +free = load(p, 0)
  Bool.pick(U32, U32.is_eq(free, 0), U32.add(n, 4), free)

def unlink(fresh: Bool, +p: W.Wasm.Bytes, i: U32) -> W.Wasm.Bytes:
  match fresh:
    case True{}:
      p
    case False{}:
      W.Wasm.write32(p, 0, load(p, i))

def room(n: U32, p: W.Wasm.Bytes) -> Bool:
  U32.is_lt(n, 1073741820) || U32.is_ne(load(p, 0), 0)

def save(room: Bool, rows: Rows, +id: U32, row: U32, old: U32) -> Maybe<Rows>:
  match room rows:
    case False{} _:
      None{}
    case True{} Rows{m, +s, +n, v, +p}:
      +i = slot(p, n)
      Some{publish(Rows{m, W.Wasm.write32(s, id, i), U32.max(n, i), W.Wasm.write32(v, i, old),
        W.Wasm.write32(unlink(U32.is_lt(n, i), p, i), i, load(s, id))}, id, row)}

def pop(empty: Bool, m: W.Wasm.Bytes, s: W.Wasm.Bytes, n: U32, +v: W.Wasm.Bytes, +p: W.Wasm.Bytes,
  +id: U32, +i: U32) -> Rows:
  match empty:
    case True{}:
      publish(Rows{m, s, n, v, p}, id, 0)
    case False{}:
      publish(Rows{m, W.Wasm.write32(s, id, load(p, i)), n, v, recycle(p, i)}, id, load(v, i))

def update(empty: Bool, rows: Rows, +id: U32, e: Edit, old: U32) -> Maybe<Rows>:
  match empty rows e:
    case True{} r Edit.push{row}:
      Some{publish(r, id, row)}
    case True{} r _:
      Some{r}
    case False{} Rows{m, s, +n, v, +p} Edit.push{row}:
      save(room(n, p), Rows{m, s, n, v, p}, id, row, old)
    case False{} r Edit.replace{row}:
      Some{publish(r, id, row)}
    case False{} Rows{m, +s, n, v, p} Edit.pop{}:
      +i = load(s, id)
      Some{pop(U32.is_eq(i, 0), m, s, n, v, p, id, i)}

def Rows.apply(+rows: Rows, +id: U32, e: Edit) -> Maybe<Rows>:
  +old = Rows.read(rows, id)
  update(U32.is_eq(old, 0), rows, id, e, old)

type Store is Data:
  Store{names: Names, rows: Rows}

def width(n: Nat, +mask: U32, +count: U32, done: Bool) -> U32:
  match n done:
    case 1n+k False{}:
      +next = U32.inc(U32.shl(mask))
      width(k, next, count, U32.is_le(count, next))
    case _ _:
      mask

def reserve(+count: U32) -> Store:
  +z : W.Wasm.Bytes = W.Wasm.Bytes.zero{}
  Store{Names{0, z, Arena{0, z, z}, Links{width(25n, 7, count, U32.is_le(count, 7)), z, z}}, Rows{z, z, 0, z, z}}

def Store.read(s: Store, id: U32) -> U32:
  match s:
    case Store{_, r}:
      Rows.read(r, id)

def Store.find(s: Store, k: List<&2, Word(8n)>) -> Maybe<&2, U32>:
  match s:
    case Store{ns, _}:
      Names.find(ns, k)

def finish(names: Names, r: Maybe<Rows>) -> Maybe<Store>:
  match r:
    case None{}:
      None{}
    case Some{rows}:
      Some{Store{names, rows}}

def install(r: Maybe<Intern>, rows: Rows, value: U32) -> Maybe<Store>:
  match r:
    case None{}:
      None{}
    case Some{Intern{id, names}}:
      finish(names, Rows.apply(rows, id, Edit.push{value}))

def existing(missing: Bool, names: Names, rows: Rows, id: U32, e: Edit) -> Maybe<Store>:
  match missing:
    case True{}:
      Some{Store{names, rows}}
    case False{}:
      finish(names, Rows.apply(rows, id, e))

def edit(r: Maybe<&2, U32>, names: Names, rows: Rows, k: List<&2, Word(8n)>, t: Token, e: Edit) -> Maybe<Store>:
  match r e:
    case None{} _:
      None{}
    case Some{+id} Edit.push{row}:
      install(intern(U32.is_eq(id, 0), id, names, k, t), rows, row)
    case Some{+id} other:
      existing(U32.is_eq(id, 0), names, rows, id, other)

def valid(e: Edit) -> Bool:
  match e:
    case Edit.push{row}:
      U32.is_ne(row, 0)
    case Edit.replace{row}:
      U32.is_ne(row, 0)
    case Edit.pop{}:
      True{}

def apply_if(ok: Bool, s: Store, +k: List<&2, Word(8n)>, e: Edit) -> Maybe<Store>:
  match ok s:
    case False{} _:
      None{}
    case True{} Store{+ns, rows}:
      +t = fingerprint(k, 0, 0)
      edit(probe(ns, k, t), ns, rows, k, t, e)

def Store.apply(s: Store, k: List<&2, Word(8n)>, +e: Edit) -> Maybe<Store>:
  apply_if(valid(e), s, k, e)

# Number rows in source order, then push back to front. There is only
# one hash and one spelling probe per source definition.
def drain(ds: List<&2, B.Def>, +row: U32, r: Maybe<Store>) -> Maybe<Store>:
  match ds r:
    case _ None{}:
      None{}
    case Nil{} Some{s}:
      Some{s}
    case Con{B.Def{k, _, _, _}, rest} Some{s}:
      drain(rest, U32.sub(row, 1), Store.apply(s, k, Edit.push{row}))

def stage(ds: List<&2, B.Def>, acc: List<&2, B.Def>, +row: U32) -> Maybe<Store>:
  match ds:
    case Nil{}:
      drain(acc, row, Some{reserve(row)})
    case Con{d, rest}:
      stage(rest, d <> acc, U32.inc(row))

def Store.from(ds: List<&2, B.Def>) -> Maybe<Store>:
  stage(ds, [], 0)

# A request with one distinct name needs no dictionary. Return the actual
# definition, including a reusable negative answer. Stop on the first mismatch.
def equal(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, ok: Bool) -> Bool:
  match a b ok:
    case Nil{} Nil{} True{}:
      True{}
    case Con{x, xs} Con{y, ys} True{}:
      equal(xs, ys, S.Byte.is_eq(x, y))
    case _ _ _:
      False{}

def take(hit: Bool, d: B.Def, more: Unit -> Maybe<B.Def>) -> Maybe<B.Def>:
  match hit:
    case True{}:
      Some{d}
    case False{}:
      more(Unit{})

def one(ds: List<&2, B.Def>, +k: List<&2, Word(8n)>) -> Maybe<B.Def>:
  match ds:
    case Nil{}:
      None{}
    case Con{B.Def{+key, t, v, o}, rest}:
      take(equal(key, k, True{}), B.Def{key, t, v, o}, u => one(rest, k))

type View is Data:
  View.cold{ds: List<&2, B.Def>}
  View.single{ds: List<&2, B.Def>, key: List<&2, Word(8n)>, hit: Maybe<&2, B.Def>}
  View.indexed{store: Store}

type Answer is Data:
  Answer.direct{hit: Maybe<&2, B.Def>, view: View}
  Answer.row{id: U32, row: U32, view: View}

def remember(+ds: List<&2, B.Def>, +key: List<&2, Word(8n)>, hit: Maybe<B.Def>) -> Maybe<Answer>:
  match hit:
    case None{}:
      Some{Answer.direct{None{}, View.single{ds, key, None{}}}}
    case Some{+d}:
      Some{Answer.direct{Some{d}, View.single{ds, key, Some{d}}}}

# An indexed miss gets a stable handle too, so a later insertion
# becomes visible through the same handle. Store.find stays read-only.
def bound(r: Maybe<Intern>, +rows: Rows) -> Maybe<Answer>:
  match r:
    case None{}:
      None{}
    case Some{Intern{+id, ns}}:
      Some{Answer.row{id, Rows.read(rows, id), View.indexed{Store{ns, rows}}}}

def bind(r: Maybe<&2, U32>, names: Names, rows: Rows, k: List<&2, Word(8n)>, t: Token) -> Maybe<Answer>:
  match r:
    case None{}:
      None{}
    case Some{+id}:
      bound(intern(U32.is_eq(id, 0), id, names, k, t), rows)

def indexed(s: Store, +k: List<&2, Word(8n)>) -> Maybe<Answer>:
  match s:
    case Store{+ns, rows}:
      +t = fingerprint(k, 0, 0)
      bind(probe(ns, k, t), ns, rows, k, t)

def promote(r: Maybe<Store>, k: List<&2, Word(8n)>) -> Maybe<Answer>:
  match r:
    case None{}:
      None{}
    case Some{+s}:
      indexed(s, k)

def reuse(same: Bool, ds: List<&2, B.Def>, key: List<&2, Word(8n)>, +hit: Maybe<&2, B.Def>,
  k: List<&2, Word(8n)>) -> Maybe<Answer>:
  match same:
    case True{}:
      Some{Answer.direct{hit, View.single{ds, key, hit}}}
    case False{}:
      promote(Store.from(ds), k)

def View.ask(view: View, +k: List<&2, Word(8n)>) -> Maybe<Answer>:
  match view:
    case View.cold{+ds}:
      remember(ds, k, one(ds, k))
    case View.single{ds, +key, hit}:
      reuse(equal(key, k, True{}), ds, key, hit, k)
    case View.indexed{+s}:
      indexed(s, k)

def advance(r: Maybe<Store>, k: List<&2, Word(8n)>, e: Edit) -> Maybe<Store>:
  match r:
    case None{}:
      None{}
    case Some{s}:
      Store.apply(s, k, e)

def View.apply(v: View, k: List<&2, Word(8n)>, e: Edit) -> Maybe<Store>:
  match v:
    case View.cold{ds}:
      advance(Store.from(ds), k, e)
    case View.single{ds, _, _}:
      advance(Store.from(ds), k, e)
    case View.indexed{s}:
      Store.apply(s, k, e)

# Use the ID only within the lineage that issued it. Validate once at
# the write boundary. Hot reads take a previously checked byte offset.
def set(ok: Bool, ns: Names, rows: Rows, id: U32, e: Edit) -> Maybe<Store>:
  match ok:
    case False{}:
      None{}
    case True{}:
      finish(ns, Rows.apply(rows, id, e))

def Store.change(s: Store, +id: U32, +e: Edit) -> Maybe<Store>:
  match s:
    case Store{Names{+last, hashes, arena, links}, rows}:
      set(valid(e) && U32.is_ne(id, 0) && U32.is_eq(U32.and(id, 3), 0) && U32.is_le(id, last),
        Names{last, hashes, arena, links}, rows, id, e)

# The active column is addressed directly. The linker supplies a static
# byte base and the caller places the checked byte offset on the stack.
def read_code(base: U32, k: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  W.Wasm.Instr.load{base} <> k

def write_code(base: U32, k: List<&2, W.Wasm.Instr>) -> List<&2, W.Wasm.Instr>:
  W.Wasm.Instr.store{base} <> k
