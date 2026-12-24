import Base
import ../../Shared/shared.bend as Sd
import ../../Book/impl.bend as Bk
import ./array.bend as Ar
import ./impl.bend as St

# Store interning, empty store, and rollback past the mark
# ========================================================
#
# Parts 1, 2 and 4 of the store operations:
#   Store.empty       the valid empty store (for Law.Keeps)
#   Store.intern_*    bottom-up, one-pass, stack-safe interning of names, label lists,
#                     terms (4 x U32) and defs with hash finders and array growth
#   Store.drop_temp   O(temp) rollback of all rows past Store.mark, unlinking finders
#
# Designed for flat memory: O(1) amortized lookups/inserts, at most 32 host stack frames
# for loops over up to 2^31 rows or deeply nested terms, and zero large unary Nat literals.

# Linear binary-splitting loop (O(log n) <= 32 stack frames, native U32, early exit on Inr)
# ----------------------------------------------------------------------------------------

def Loop.bit(~S: Type, ~step: S -> Either<&1, &1, S, S>, b: Bool, s: S) -> Either<&1, &1, S, S>:
  match b:
    case True{}:
      step(s)
    case False{}:
      Inl{s}

def Loop.u32.go(
  ~S: Type,
  ~step: S -> Either<&1, &1, S, S>,
  +d: Nat,
  +n: U32,
  z: Bool,
  st: Either<&1, &1, S, S>
) -> Either<&1, &1, S, S>:
  match d z st:
    case _ _ Inr{done}:
      Inr{done}
    case _ True{} Inl{s}:
      Inl{s}
    case 0n False{} Inl{s}:
      Inl{s}
    case 1n+p False{} Inl{s}:
      +h = U32.shr(n)
      +hz = U32.is_zero(h)
      Loop.u32.go(
        ~S,
        ~step,
        p,
        h,
        hz,
        Loop.u32.go(
          ~S,
          ~step,
          p,
          h,
          hz,
          Loop.bit(~S, ~step, U32.is_eq(U32.and(n, 1), 1), s)
        )
      )

def Loop.pow2(
  ~S: Type,
  ~step: S -> Either<&1, &1, S, S>,
  +d: Nat,
  st: Either<&1, &1, S, S>
) -> Either<&1, &1, S, S>:
  match d st:
    case _ Inr{done}:
      Inr{done}
    case 0n Inl{s}:
      step(s)
    case 1n+p Inl{s}:
      Loop.pow2(~S, ~step, p, Loop.pow2(~S, ~step, p, Inl{s}))

def Loop.unwrap(-S: Type, r: Either<&1, &1, S, S>) -> S:
  match r:
    case Inl{s}:
      s
    case Inr{s}:
      s

# run step up to n times (stopping early on Inr), in at most 32 stack frames
def Loop.u32(~S: Type, ~step: S -> Either<&1, &1, S, S>, +n: U32, s: S) -> S:
  Loop.unwrap(S, Loop.u32.go(~S, ~step, 32n, n, U32.is_zero(n), Inl{s}))

# run step with deepening bounds (1, 16, 256, 65536, 2^31): shallow runs pay 0..4 frames,
# huge runs stay within 31 frames; returns Inr{done} when finished or Inl{s} if exhausted
def Loop.deep(~S: Type, ~step: S -> Either<&1, &1, S, S>, s: S) -> Either<&1, &1, S, S>:
  Loop.pow2(
    ~S,
    ~step,
    31n,
    Loop.pow2(
      ~S,
      ~step,
      16n,
      Loop.pow2(
        ~S,
        ~step,
        8n,
        Loop.pow2(~S, ~step, 4n, Loop.pow2(~S, ~step, 0n, Inl{s}))
      )
    )
  )

# Row equality (verified on hash match)
# -------------------------------------

def Name.eq.rest(same: Bool, rest: Unit -> Bool) -> Bool:
  match same:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

# short-circuiting tail-recursive byte-list equality
def Name.is_eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>) -> Bool:
  match a b:
    case Nil{} Nil{}:
      True{}
    case Con{x, xs} Con{y, ys}:
      Name.eq.rest(Sd.Byte.is_eq(x, y), u => Name.is_eq(xs, ys))
    case _ _:
      False{}

def Bool.is_eq(a: Bool, b: Bool) -> Bool:
  match a b:
    case False{} False{}:
      True{}
    case True{} True{}:
      True{}
    case _ _:
      False{}

def LabelRow.is_eq(x: St.LabelRow, y: St.LabelRow) -> Bool:
  match x y:
    case St.LabelRow{l1, t1} St.LabelRow{l2, t2}:
      U32.is_eq(l1, l2) && U32.is_eq(t1, t2)

def TermRow.is_eq(x: St.TermRow, y: St.TermRow) -> Bool:
  match x y:
    case St.TermRow{h1, a1, b1, c1} St.TermRow{h2, a2, b2, c2}:
      U32.is_eq(h1, h2) && U32.is_eq(a1, a2) && U32.is_eq(b1, b2) && U32.is_eq(c1, c2)

def DefRow.is_eq(x: St.DefRow, y: St.DefRow) -> Bool:
  match x y:
    case St.DefRow{n1, t1, b1, o1} St.DefRow{n2, t2, b2, o2}:
      U32.is_eq(n1, n2) && U32.is_eq(t1, t2) && U32.is_eq(b1, b2) && Bool.is_eq(o1, o2)

# TermRow head packing and loose-variable arithmetic
# --------------------------------------------------

def Quan.code(q: Bk.Quan) -> U32:
  match q:
    case Bk.Quan.Q0{}:
      0
    case Bk.Quan.Q1{}:
      1
    case Bk.Quan.Q2{}:
      2

def Head.pack(kind: U32, quan: U32, loose: U32) -> U32:
  U32.or(kind, U32.or(U32.shln(quan, 5n), U32.shln(loose, 7n)))

def U32.sub1.if(zero: Bool, x: U32) -> U32:
  match zero:
    case True{}:
      0
    case False{}:
      U32.sub(x, 1)

def U32.sub1(+x: U32) -> U32:
  U32.sub1.if(U32.is_zero(x), x)

def U32.sub2(x: U32) -> U32:
  U32.sub1(U32.sub1(x))

def Loose.bind(bind: Bool, l: U32) -> U32:
  match bind:
    case True{}:
      U32.sub1(l)
    case False{}:
      l

def Loose.bind2(bind2: Bool, l: U32) -> U32:
  match bind2:
    case True{}:
      U32.sub2(l)
    case False{}:
      l

# convert a de Bruijn index to U32 if < 33554431 (25-bit loose field), else None
def Nat.to_var.if(ok: Bool, next: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match ok:
    case True{}:
      next(Unit{})
    case False{}:
      None{}

def Nat.to_var.go(n: Nat, +u: U32) -> Maybe<&2, U32>:
  match n:
    case 0n:
      Some{u}
    case 1n+p:
      Nat.to_var.if(U32.is_lt(u, 33554430), x => Nat.to_var.go(p, U32.inc(u)))

def Nat.to_var(n: Nat) -> Maybe<&2, U32>:
  Nat.to_var.go(n, 0)

# Empty store
# -----------

def Finder.empty() -> St.Finder:
  St.Finder{Ar.Arr.new(~U32, 5n, 0), 31, Ar.Arr.new(~U32, 4n, 0)}

# the valid empty store (initial capacity 16 rows / 32 buckets per finder, 0 books)
def Store.empty() -> St.Store:
  St.Store{
    Ar.Arr.new(~List<&2, Word(8n)>, 4n, Nil{}),
    0,
    Finder.empty(),
    Ar.Arr.new(~St.LabelRow, 4n, St.LabelRow{0, 0}),
    0,
    Finder.empty(),
    Ar.Arr.new(~St.TermRow, 4n, St.TermRow{0, 0, 0, 0}),
    0,
    Finder.empty(),
    Ar.Arr.new(~U32, 4n, 0),
    Ar.Arr.new(~St.DefRow, 4n, St.DefRow{0, 0, 0, False{}}),
    0,
    Finder.empty(),
    Ar.Arr.new(~Maybe<&2, St.Book>, 4n, None{}),
    0,
    Ar.Arr.new(~Maybe<&2, St.Answer>, 4n, None{}),
    0,
    St.Mark{0, 0, 0, 0}
  }

# Generic hash-consed table (shared by names, label lists, terms, defs)
# ---------------------------------------------------------------------

type Table<-R: Data> is Type:
  Table{rows: Ar.Arr<R>, count: U32, find: St.Finder}

type FindState<-R: Data> is Type:
  FindState{rows: Ar.Arr<R>, next: Ar.Arr<U32>, cur: U32, target: R, found: Maybe<&2, U32>}

type RehashState<-R: Data> is Type:
  RehashState{
    rows: Ar.Arr<R>,
    buckets: Ar.Arr<U32>,
    mask: U32,
    next: Ar.Arr<U32>,
    id: U32
  }

type DropState<-R: Data> is Type:
  DropState{
    rows: Ar.Arr<R>,
    buckets: Ar.Arr<U32>,
    mask: U32,
    next: Ar.Arr<U32>,
    count: U32
  }

type TableOut<-R: Data> is Type:
  TableOut{table: Table<R>, id: Maybe<&2, U32>}

# grow an array by doubling if count == cap (caller ensures cap < Arr.MAX)
def Arr.ensure.if(~T: Data, full: Bool, a: Ar.Arr<T>, cap: U32, fill: T) -> Ar.Arr<T>:
  match full:
    case True{}:
      Ar.Arr.grow(~T, a, U32.log2(cap), fill)
    case False{}:
      a

def Arr.ensure.sized(~T: Data, count: U32, fill: T, r: Ar.Arr<T> & U32) -> Ar.Arr<T>:
  (a, +cap) = r
  Arr.ensure.if(~T, U32.is_eq(count, cap), a, cap, fill)

def Arr.ensure(~T: Data, a: Ar.Arr<T>, count: U32, fill: T) -> Ar.Arr<T>:
  Arr.ensure.sized(~T, count, fill, Ar.Arr.size(~T, a))

# bucket chain walk (stopping on first equal row or 0)
def Find.step.next(
  -R: Data,
  rows: Ar.Arr<R>,
  target: R,
  rn: Ar.Arr<U32> & U32
) -> Either<&1, &1, FindState<R>, FindState<R>>:
  (next, nxt) = rn
  Inl{FindState{rows, next, nxt, target, None{}}}

def Find.step.cmp(
  -R: Data,
  same: Bool,
  rows: Ar.Arr<R>,
  next: Ar.Arr<U32>,
  +id: U32,
  target: R
) -> Either<&1, &1, FindState<R>, FindState<R>>:
  match same:
    case True{}:
      Inr{FindState{rows, next, 0, target, Some{id}}}
    case False{}:
      Find.step.next(R, rows, target, Ar.Arr.get(~U32, next, id))

def Find.step.got(
  ~R: Data,
  ~eq: R -> R -> Bool,
  next: Ar.Arr<U32>,
  id: U32,
  +target: R,
  rr: Ar.Arr<R> & R
) -> Either<&1, &1, FindState<R>, FindState<R>>:
  (rows, existing) = rr
  Find.step.cmp(R, eq(existing, target), rows, next, id, target)

def Find.step.zero(
  ~R: Data,
  ~eq: R -> R -> Bool,
  zero: Bool,
  rows: Ar.Arr<R>,
  next: Ar.Arr<U32>,
  cur: U32,
  target: R
) -> Either<&1, &1, FindState<R>, FindState<R>>:
  match zero:
    case True{}:
      Inr{FindState{rows, next, 0, target, None{}}}
    case False{}:
      +id = U32.sub(cur, 1)
      Find.step.got(~R, ~eq, next, id, target, Ar.Arr.get(~R, rows, id))

def Find.step(~R: Data, ~eq: R -> R -> Bool, s: FindState<R>) -> Either<&1, &1, FindState<R>, FindState<R>>:
  match s:
    case FindState{rows, next, +cur, target, _}:
      Find.step.zero(~R, ~eq, U32.is_zero(cur), rows, next, cur, target)

def Table.lookup.done(
  -R: Data,
  count: U32,
  buckets: Ar.Arr<U32>,
  mask: U32,
  s: FindState<R>
) -> TableOut<R>:
  match s:
    case FindState{rows, next, _, _, found}:
      TableOut{Table{rows, count, St.Finder{buckets, mask, next}}, found}

def Table.lookup.empty(
  ~R: Data,
  ~eq: R -> R -> Bool,
  empty: Bool,
  rows: Ar.Arr<R>,
  count: U32,
  buckets: Ar.Arr<U32>,
  mask: U32,
  next: Ar.Arr<U32>,
  head: U32,
  target: R
) -> TableOut<R>:
  match empty:
    case True{}:
      TableOut{Table{rows, count, St.Finder{buckets, mask, next}}, None{}}
    case False{}:
      Table.lookup.done(
        R,
        count,
        buckets,
        mask,
        Loop.unwrap(
          FindState<R>,
          Loop.deep(~FindState<R>, ~s => Find.step(~R, ~eq, s), FindState{rows, next, head, target, None{}})
        )
      )

def Table.lookup.head(
  ~R: Data,
  ~eq: R -> R -> Bool,
  rows: Ar.Arr<R>,
  count: U32,
  mask: U32,
  next: Ar.Arr<U32>,
  target: R,
  rb: Ar.Arr<U32> & U32
) -> TableOut<R>:
  (buckets, +head) = rb
  Table.lookup.empty(~R, ~eq, U32.is_zero(head), rows, count, buckets, mask, next, head, target)

# look up target in table using its hash h (O(1) expected, checks eq on match)
def Table.lookup(
  ~R: Data,
  ~eq: R -> R -> Bool,
  t: Table<R>,
  target: R,
  h: U32
) -> TableOut<R>:
  match t:
    case Table{rows, count, St.Finder{buckets, +mask, next}}:
      Table.lookup.head(~R, ~eq, rows, count, mask, next, target, Ar.Arr.get(~U32, buckets, U32.and(h, mask)))

# rehash into doubled buckets in ascending id order (preserves prev < id chain invariant)
def Rehash.step.swapped(
  -R: Data,
  rows: Ar.Arr<R>,
  mask: U32,
  next: Ar.Arr<U32>,
  +id: U32,
  rb: Ar.Arr<U32> & U32
) -> Either<&1, &1, RehashState<R>, RehashState<R>>:
  (buckets, old_head) = rb
  Inl{RehashState{rows, buckets, mask, Ar.Arr.set(~U32, next, id, old_head), U32.inc(id)}}

def Rehash.step.got(
  ~R: Data,
  ~hash: R -> U32,
  buckets: Ar.Arr<U32>,
  +mask: U32,
  next: Ar.Arr<U32>,
  +id: U32,
  rr: Ar.Arr<R> & R
) -> Either<&1, &1, RehashState<R>, RehashState<R>>:
  (rows, r) = rr
  Rehash.step.swapped(R, rows, mask, next, id, Ar.Arr.swap(~U32, buckets, U32.and(hash(r), mask), U32.inc(id)))

def Rehash.step(
  ~R: Data,
  ~hash: R -> U32,
  s: RehashState<R>
) -> Either<&1, &1, RehashState<R>, RehashState<R>>:
  match s:
    case RehashState{rows, buckets, mask, next, +id}:
      Rehash.step.got(~R, ~hash, buckets, mask, next, id, Ar.Arr.get(~R, rows, id))

def Rehash.finish(-R: Data, count: U32, s: RehashState<R>) -> Table<R>:
  match s:
    case RehashState{rows, buckets, mask, next, _}:
      Table{rows, count, St.Finder{buckets, mask, next}}

def Table.rehash.if(
  ~R: Data,
  ~hash: R -> U32,
  grow: Bool,
  rows: Ar.Arr<R>,
  +count: U32,
  buckets: Ar.Arr<U32>,
  +bcap: U32,
  mask: U32,
  next: Ar.Arr<U32>
) -> Table<R>:
  match grow:
    case False{}:
      Table{rows, count, St.Finder{buckets, mask, next}}
    case True{}:
      +new_bcap = U32.shl(bcap)
      +new_mask = U32.sub(new_bcap, 1)
      Rehash.finish(
        R,
        count,
        Loop.u32(
          ~RehashState<R>,
          ~s => Rehash.step(~R, ~hash, s),
          count,
          RehashState{rows, Ar.Arr.new(~U32, 1n+U32.log2(bcap), 0), new_mask, next, 0}
        )
      )

def Table.maybe_rehash.sized(
  ~R: Data,
  ~hash: R -> U32,
  rows: Ar.Arr<R>,
  +count: U32,
  mask: U32,
  next: Ar.Arr<U32>,
  rb: Ar.Arr<U32> & U32
) -> Table<R>:
  (buckets, +bcap) = rb
  Table.rehash.if(
    ~R,
    ~hash,
    U32.is_lt(bcap, Ar.Arr.MAX()) && U32.is_ge(count, U32.shr(bcap)),
    rows,
    count,
    buckets,
    bcap,
    mask,
    next
  )

def Table.maybe_rehash(~R: Data, ~hash: R -> U32, t: Table<R>) -> Table<R>:
  match t:
    case Table{rows, count, St.Finder{buckets, mask, next}}:
      Table.maybe_rehash.sized(~R, ~hash, rows, count, mask, next, Ar.Arr.size(~U32, buckets))

# insert a new row (caller checked it is absent and count < Arr.MAX)
def Table.push.swapped(
  ~R: Data,
  ~hash: R -> U32,
  rows: Ar.Arr<R>,
  +id: U32,
  mask: U32,
  next: Ar.Arr<U32>,
  rb: Ar.Arr<U32> & U32
) -> TableOut<R>:
  (buckets, old_head) = rb
  TableOut{
    Table.maybe_rehash(
      ~R,
      ~hash,
      Table{rows, U32.inc(id), St.Finder{buckets, mask, Ar.Arr.set(~U32, next, id, old_head)}}
    ),
    Some{id}
  }

def Table.push.room(
  ~R: Data,
  ~hash: R -> U32,
  has_room: Bool,
  rows: Ar.Arr<R>,
  +count: U32,
  buckets: Ar.Arr<U32>,
  +mask: U32,
  next: Ar.Arr<U32>,
  row: R,
  h: U32,
  fill: R
) -> TableOut<R>:
  match has_room:
    case False{}:
      TableOut{Table{rows, count, St.Finder{buckets, mask, next}}, None{}}
    case True{}:
      rows2 = Ar.Arr.set(~R, Arr.ensure(~R, rows, count, fill), count, row)
      next2 = Arr.ensure(~U32, next, count, 0)
      Table.push.swapped(
        ~R,
        ~hash,
        rows2,
        count,
        mask,
        next2,
        Ar.Arr.swap(~U32, buckets, U32.and(h, mask), U32.inc(count))
      )

def Table.intern.after(
  ~R: Data,
  ~hash: R -> U32,
  row: R,
  h: U32,
  fill: R,
  out: TableOut<R>
) -> TableOut<R>:
  match out:
    case TableOut{t, Some{id}}:
      TableOut{t, Some{id}}
    case TableOut{Table{rows, +count, St.Finder{buckets, mask, next}}, None{}}:
      Table.push.room(
        ~R,
        ~hash,
        U32.is_lt(count, Ar.Arr.MAX()),
        rows,
        count,
        buckets,
        mask,
        next,
        row,
        h,
        fill
      )

# intern row into table: returns existing id or inserts new row (None if at Arr.MAX)
def Table.intern(
  ~R: Data,
  ~eq: R -> R -> Bool,
  ~hash: R -> U32,
  t: Table<R>,
  +row: R,
  fill: R
) -> TableOut<R>:
  +h = hash(row)
  Table.intern.after(~R, ~hash, row, h, fill, Table.lookup(~R, ~eq, t, row, h))

# pop rows count - 1 down to mark from finder buckets in O(count - mark)
def Drop.step.nxt(
  ~R: Data,
  ~hash: R -> U32,
  rows: Ar.Arr<R>,
  buckets: Ar.Arr<U32>,
  +mask: U32,
  id: U32,
  r: R,
  rn: Ar.Arr<U32> & U32
) -> Either<&1, &1, DropState<R>, DropState<R>>:
  (next, nxt) = rn
  Inl{DropState{rows, Ar.Arr.set(~U32, buckets, U32.and(hash(r), mask), nxt), mask, next, id}}

def Drop.step.row(
  ~R: Data,
  ~hash: R -> U32,
  buckets: Ar.Arr<U32>,
  mask: U32,
  next: Ar.Arr<U32>,
  +id: U32,
  rr: Ar.Arr<R> & R
) -> Either<&1, &1, DropState<R>, DropState<R>>:
  (rows, r) = rr
  Drop.step.nxt(~R, ~hash, rows, buckets, mask, id, r, Ar.Arr.get(~U32, next, id))

def Drop.step(
  ~R: Data,
  ~hash: R -> U32,
  s: DropState<R>
) -> Either<&1, &1, DropState<R>, DropState<R>>:
  match s:
    case DropState{rows, buckets, mask, next, count}:
      +id = U32.sub(count, 1)
      Drop.step.row(~R, ~hash, buckets, mask, next, id, Ar.Arr.get(~R, rows, id))

def Drop.finish(-R: Data, s: DropState<R>) -> Table<R>:
  match s:
    case DropState{rows, buckets, mask, next, count}:
      Table{rows, count, St.Finder{buckets, mask, next}}

def Table.drop.if(
  ~R: Data,
  ~hash: R -> U32,
  has_temp: Bool,
  rows: Ar.Arr<R>,
  +count: U32,
  buckets: Ar.Arr<U32>,
  mask: U32,
  next: Ar.Arr<U32>,
  mark: U32
) -> Table<R>:
  match has_temp:
    case False{}:
      Table{rows, count, St.Finder{buckets, mask, next}}
    case True{}:
      Drop.finish(
        R,
        Loop.u32(
          ~DropState<R>,
          ~s => Drop.step(~R, ~hash, s),
          U32.sub(count, mark),
          DropState{rows, buckets, mask, next, count}
        )
      )

def Table.drop(~R: Data, ~hash: R -> U32, t: Table<R>, +mark: U32) -> Table<R>:
  match t:
    case Table{rows, +count, St.Finder{buckets, mask, next}}:
      Table.drop.if(~R, ~hash, U32.is_lt(mark, count), rows, count, buckets, mask, next, mark)

# Store-level interning: names, label lists, terms, defs
# ------------------------------------------------------

type IdOut is Type:
  IdOut{store: St.Store, id: Maybe<&2, U32>}

type TermOut is Type:
  TermOut.ok{store: St.Store, id: U32, loose: U32}
  TermOut.none{store: St.Store}

# intern a name (bytes) into st
def Store.intern_name.put(
  label_rows: Ar.Arr<St.LabelRow>,
  label_count: U32,
  label_find: St.Finder,
  term_rows: Ar.Arr<St.TermRow>,
  term_count: U32,
  term_find: St.Finder,
  node_types: Ar.Arr<U32>,
  def_rows: Ar.Arr<St.DefRow>,
  def_count: U32,
  def_find: St.Finder,
  books: Ar.Arr<Maybe<&2, St.Book>>,
  book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark,
  out: TableOut<List<&2, Word(8n)>>
) -> IdOut:
  match out:
    case TableOut{Table{name_bytes, name_count, name_find}, id}:
      IdOut{
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        id
      }

def Store.intern_name(st: St.Store, k: List<&2, Word(8n)>) -> IdOut:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    }:
      Store.intern_name.put(
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        mark,
        Table.intern(
          ~List<&2, Word(8n)>,
          ~Name.is_eq,
          ~St.Hash.name,
          Table{name_bytes, name_count, name_find},
          k,
          Nil{}
        )
      )

# look up a name without inserting it
def Store.find_name(st: St.Store, k: List<&2, Word(8n)>) -> IdOut:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    }:
      +k2 = k
      Store.intern_name.put(
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        mark,
        Table.lookup(
          ~List<&2, Word(8n)>,
          ~Name.is_eq,
          Table{name_bytes, name_count, name_find},
          k2,
          St.Hash.name(k2)
        )
      )

# intern one LabelRow cons cell; returns 1 + row_id on success (0 is Nil)
def Store.intern_label_row.id(id: Maybe<&2, U32>) -> Maybe<&2, U32>:
  match id:
    case None{}:
      None{}
    case Some{r}:
      Some{U32.inc(r)}

def Store.intern_label_row.put(
  name_bytes: Ar.Arr<List<&2, Word(8n)>>,
  name_count: U32,
  name_find: St.Finder,
  term_rows: Ar.Arr<St.TermRow>,
  term_count: U32,
  term_find: St.Finder,
  node_types: Ar.Arr<U32>,
  def_rows: Ar.Arr<St.DefRow>,
  def_count: U32,
  def_find: St.Finder,
  books: Ar.Arr<Maybe<&2, St.Book>>,
  book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark,
  out: TableOut<St.LabelRow>
) -> IdOut:
  match out:
    case TableOut{Table{label_rows, label_count, label_find}, id}:
      IdOut{
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        Store.intern_label_row.id(id)
      }

def Store.intern_label_row(st: St.Store, row: St.LabelRow) -> IdOut:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    }:
      Store.intern_label_row.put(
        name_bytes,
        name_count,
        name_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        mark,
        Table.intern(
          ~St.LabelRow,
          ~LabelRow.is_eq,
          ~St.Hash.label,
          Table{label_rows, label_count, label_find},
          row,
          St.LabelRow{0, 0}
        )
      )

# intern a list of label names bottom-up (tail-recursive via reversed list; 0 = Nil)
def Store.intern_labels.row(cont: St.Store -> U32 -> IdOut, out: IdOut) -> IdOut:
  match out:
    case IdOut{st, None{}}:
      IdOut{st, None{}}
    case IdOut{st, Some{lid}}:
      cont(st, lid)

def Store.intern_labels.named(tail: U32, cont: St.Store -> U32 -> IdOut, out: IdOut) -> IdOut:
  match out:
    case IdOut{st, None{}}:
      IdOut{st, None{}}
    case IdOut{st, Some{nid}}:
      Store.intern_labels.row(cont, Store.intern_label_row(st, St.LabelRow{nid, tail}))

def Store.intern_labels.go(rev: List<&2, List<&2, Word(8n)>>, st: St.Store, acc: U32) -> IdOut:
  match rev:
    case Nil{}:
      IdOut{st, Some{acc}}
    case Con{k, rest}:
      Store.intern_labels.named(acc, s => lid => Store.intern_labels.go(rest, s, lid), Store.intern_name(st, k))

def Store.intern_labels(st: St.Store, ks: List<&2, List<&2, Word(8n)>>) -> IdOut:
  Store.intern_labels.go(List.reverse(&2, List<&2, Word(8n)>, ks), st, 0)

def Arr.ensure_if_grew(~T: Data, grew: Bool, a: Ar.Arr<T>, old_count: U32, fill: T) -> Ar.Arr<T>:
  match grew:
    case True{}:
      Arr.ensure(~T, a, old_count, fill)
    case False{}:
      a

# intern one TermRow (keeps node_types capacity >= term_count, growing only when a row is added)
def Store.intern_term_row.put(
  name_bytes: Ar.Arr<List<&2, Word(8n)>>,
  name_count: U32,
  name_find: St.Finder,
  label_rows: Ar.Arr<St.LabelRow>,
  label_count: U32,
  label_find: St.Finder,
  node_types: Ar.Arr<U32>,
  def_rows: Ar.Arr<St.DefRow>,
  def_count: U32,
  def_find: St.Finder,
  books: Ar.Arr<Maybe<&2, St.Book>>,
  book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark,
  +old_count: U32,
  out: TableOut<St.TermRow>
) -> IdOut:
  match out:
    case TableOut{Table{term_rows, +term_count, term_find}, id}:
      node_types2 = Arr.ensure_if_grew(~U32, U32.is_gt(term_count, old_count), node_types, old_count, 0)
      IdOut{
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types2,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        id
      }

def Store.intern_term_row(st: St.Store, row: St.TermRow) -> IdOut:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      +term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    }:
      Store.intern_term_row.put(
        name_bytes,
        name_count,
        name_find,
        label_rows,
        label_count,
        label_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        mark,
        term_count,
        Table.intern(
          ~St.TermRow,
          ~TermRow.is_eq,
          ~St.Hash.term,
          Table{term_rows, term_count, term_find},
          row,
          St.TermRow{0, 0, 0, 0}
        )
      )

# intern one DefRow
def Store.intern_def_row.put(
  name_bytes: Ar.Arr<List<&2, Word(8n)>>,
  name_count: U32,
  name_find: St.Finder,
  label_rows: Ar.Arr<St.LabelRow>,
  label_count: U32,
  label_find: St.Finder,
  term_rows: Ar.Arr<St.TermRow>,
  term_count: U32,
  term_find: St.Finder,
  node_types: Ar.Arr<U32>,
  books: Ar.Arr<Maybe<&2, St.Book>>,
  book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark,
  out: TableOut<St.DefRow>
) -> IdOut:
  match out:
    case TableOut{Table{def_rows, def_count, def_find}, id}:
      IdOut{
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        id
      }

def Store.intern_def_row(st: St.Store, row: St.DefRow) -> IdOut:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    }:
      Store.intern_def_row.put(
        name_bytes,
        name_count,
        name_find,
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        books,
        book_count,
        answers,
        answer_count,
        mark,
        Table.intern(
          ~St.DefRow,
          ~DefRow.is_eq,
          ~St.Hash.def,
          Table{def_rows, def_count, def_find},
          row,
          St.DefRow{0, 0, 0, False{}}
        )
      )

# Bottom-up one-pass term interning (explicit frame stack, O(1) host stack)
# -------------------------------------------------------------------------

type TermFrame is Data:
  TermFrame.un{kind: U32, quan: U32, bind: Bool}
  TermFrame.bin1{kind: U32, quan: U32, bind: Bool, second: Bk.Term}
  TermFrame.bin2{kind: U32, quan: U32, bind: Bool, a: U32, la: U32}
  TermFrame.mat1{nid: U32, m: Bk.Term}
  TermFrame.mat2{nid: U32, h: U32, lh: U32}
  TermFrame.tri1{kind: U32, bind2: Bool, second: Bk.Term, third: Bk.Term}
  TermFrame.tri2{kind: U32, bind2: Bool, a: U32, la: U32, third: Bk.Term}
  TermFrame.tri3{kind: U32, bind2: Bool, a: U32, la: U32, b: U32, lb: U32}

type TermMode is Data:
  TermMode.eval{t: Bk.Term}
  TermMode.ret{id: U32, loose: U32}
  TermMode.fail{}

type TermState is Type:
  TermState{store: St.Store, mode: TermMode, stack: List<&2, TermFrame>}

def Term.emit(
  loose: U32,
  stack: List<&2, TermFrame>,
  out: IdOut
) -> Either<&1, &1, TermState, TermState>:
  match out:
    case IdOut{st, None{}}:
      Inr{TermState{st, TermMode.fail{}, Nil{}}}
    case IdOut{st, Some{id}}:
      Inl{TermState{st, TermMode.ret{id, loose}, stack}}

def Term.eval.var(
  st: St.Store,
  stack: List<&2, TermFrame>,
  u: Maybe<&2, U32>
) -> Either<&1, &1, TermState, TermState>:
  match u:
    case None{}:
      Inr{TermState{st, TermMode.fail{}, Nil{}}}
    case Some{+a}:
      +l = U32.inc(a)
      Term.emit(l, stack, Store.intern_term_row(st, St.TermRow{Head.pack(0, 0, l), a, 0, 0}))

def Term.eval.named(
  kind: U32,
  stack: List<&2, TermFrame>,
  out: IdOut
) -> Either<&1, &1, TermState, TermState>:
  match out:
    case IdOut{st, None{}}:
      Inr{TermState{st, TermMode.fail{}, Nil{}}}
    case IdOut{st, Some{nid}}:
      Term.emit(0, stack, Store.intern_term_row(st, St.TermRow{Head.pack(kind, 0, 0), nid, 0, 0}))

def Term.eval.mat(
  h: Bk.Term,
  m: Bk.Term,
  stack: List<&2, TermFrame>,
  out: IdOut
) -> Either<&1, &1, TermState, TermState>:
  match out:
    case IdOut{st, None{}}:
      Inr{TermState{st, TermMode.fail{}, Nil{}}}
    case IdOut{st, Some{nid}}:
      Inl{TermState{st, TermMode.eval{h}, Con{TermFrame.mat1{nid, m}, stack}}}

def Term.step.eval(
  st: St.Store,
  t: Bk.Term,
  stack: List<&2, TermFrame>
) -> Either<&1, &1, TermState, TermState>:
  match t:
    case Bk.Term.Var{i}:
      Term.eval.var(st, stack, Nat.to_var(i))
    case Bk.Term.Ref{k}:
      Term.eval.named(1, stack, Store.intern_name(st, k))
    case Bk.Term.Ann{x, T}:
      Inl{TermState{st, TermMode.eval{x}, Con{TermFrame.bin1{2, 0, False{}, T}, stack}}}
    case Bk.Term.Let{q, v, f}:
      Inl{TermState{st, TermMode.eval{v}, Con{TermFrame.bin1{3, Quan.code(q), True{}, f}, stack}}}
    case Bk.Term.Typ{q}:
      Inl{TermState{st, TermMode.eval{q}, Con{TermFrame.un{4, 0, False{}}, stack}}}
    case Bk.Term.Min{a, b}:
      Inl{TermState{st, TermMode.eval{a}, Con{TermFrame.bin1{5, 0, False{}, b}, stack}}}
    case Bk.Term.All{q, A, B}:
      Inl{TermState{st, TermMode.eval{A}, Con{TermFrame.bin1{6, Quan.code(q), True{}, B}, stack}}}
    case Bk.Term.Lam{q, f}:
      Inl{TermState{st, TermMode.eval{f}, Con{TermFrame.un{7, Quan.code(q), True{}}, stack}}}
    case Bk.Term.App{q, f, x}:
      Inl{TermState{st, TermMode.eval{f}, Con{TermFrame.bin1{8, Quan.code(q), False{}, x}, stack}}}
    case Bk.Term.Sig{q, A, B}:
      Inl{TermState{st, TermMode.eval{A}, Con{TermFrame.bin1{9, Quan.code(q), True{}, B}, stack}}}
    case Bk.Term.Tup{q, a, b}:
      Inl{TermState{st, TermMode.eval{a}, Con{TermFrame.bin1{10, Quan.code(q), False{}, b}, stack}}}
    case Bk.Term.Prj{h}:
      Inl{TermState{st, TermMode.eval{h}, Con{TermFrame.un{11, 0, False{}}, stack}}}
    case Bk.Term.Enu{ks}:
      Term.eval.named(12, stack, Store.intern_labels(st, ks))
    case Bk.Term.Lab{k}:
      Term.eval.named(13, stack, Store.intern_name(st, k))
    case Bk.Term.Mat{k, h, m}:
      Term.eval.mat(h, m, stack, Store.intern_name(st, k))
    case Bk.Term.Efq{}:
      Term.emit(0, stack, Store.intern_term_row(st, St.TermRow{Head.pack(15, 0, 0), 0, 0, 0}))
    case Bk.Term.Eql{a, b, T}:
      Inl{TermState{st, TermMode.eval{a}, Con{TermFrame.tri1{16, False{}, b, T}, stack}}}
    case Bk.Term.Rfl{}:
      Term.emit(0, stack, Store.intern_term_row(st, St.TermRow{Head.pack(17, 0, 0), 0, 0, 0}))
    case Bk.Term.Rwt{e, P, f}:
      Inl{TermState{st, TermMode.eval{e}, Con{TermFrame.tri1{18, True{}, P, f}, stack}}}

def Term.step.ret(
  st: St.Store,
  id: U32,
  loose: U32,
  stack: List<&2, TermFrame>
) -> Either<&1, &1, TermState, TermState>:
  match stack:
    case Nil{}:
      Inr{TermState{st, TermMode.ret{id, loose}, Nil{}}}
    case Con{TermFrame.un{kind, quan, bind}, rest}:
      +l = Loose.bind(bind, loose)
      Term.emit(l, rest, Store.intern_term_row(st, St.TermRow{Head.pack(kind, quan, l), id, 0, 0}))
    case Con{TermFrame.bin1{kind, quan, bind, second}, rest}:
      Inl{TermState{st, TermMode.eval{second}, Con{TermFrame.bin2{kind, quan, bind, id, loose}, rest}}}
    case Con{TermFrame.bin2{kind, quan, bind, a, la}, rest}:
      +l = U32.max(la, Loose.bind(bind, loose))
      Term.emit(l, rest, Store.intern_term_row(st, St.TermRow{Head.pack(kind, quan, l), a, id, 0}))
    case Con{TermFrame.mat1{nid, m}, rest}:
      Inl{TermState{st, TermMode.eval{m}, Con{TermFrame.mat2{nid, id, loose}, rest}}}
    case Con{TermFrame.mat2{nid, h, lh}, rest}:
      +l = U32.max(lh, loose)
      Term.emit(l, rest, Store.intern_term_row(st, St.TermRow{Head.pack(14, 0, l), nid, h, id}))
    case Con{TermFrame.tri1{kind, bind2, second, third}, rest}:
      Inl{TermState{st, TermMode.eval{second}, Con{TermFrame.tri2{kind, bind2, id, loose, third}, rest}}}
    case Con{TermFrame.tri2{kind, bind2, a, la, third}, rest}:
      Inl{TermState{st, TermMode.eval{third}, Con{TermFrame.tri3{kind, bind2, a, la, id, loose}, rest}}}
    case Con{TermFrame.tri3{kind, bind2, a, la, b, lb}, rest}:
      +l = U32.max(la, U32.max(Loose.bind2(bind2, lb), loose))
      Term.emit(l, rest, Store.intern_term_row(st, St.TermRow{Head.pack(kind, 0, l), a, b, id}))

def Term.step(s: TermState) -> Either<&1, &1, TermState, TermState>:
  match s:
    case TermState{st, TermMode.eval{t}, stack}:
      Term.step.eval(st, t, stack)
    case TermState{st, TermMode.ret{id, loose}, stack}:
      Term.step.ret(st, id, loose, stack)
    case TermState{st, TermMode.fail{}, _}:
      Inr{TermState{st, TermMode.fail{}, Nil{}}}

def Store.intern_term.done(r: Either<&1, &1, TermState, TermState>) -> TermOut:
  match r:
    case Inr{TermState{st, TermMode.ret{id, loose}, _}}:
      TermOut.ok{st, id, loose}
    case Inr{TermState{st, _, _}}:
      TermOut.none{st}
    case Inl{TermState{st, _, _}}:
      TermOut.none{st}

# intern a kernel term bottom-up in one pass; returns (term_id, loose) or none if it does not fit
def Store.intern_term(st: St.Store, t: Bk.Term) -> TermOut:
  Store.intern_term.done(
    Loop.deep(~TermState, ~Term.step, TermState{st, TermMode.eval{t}, Nil{}})
  )

# intern a kernel def (name, type, body, opaque) in one pass
def Store.intern_def.body(nid: U32, tid: U32, o: Bool, out: TermOut) -> IdOut:
  match out:
    case TermOut.none{st}:
      IdOut{st, None{}}
    case TermOut.ok{st, bid, _}:
      Store.intern_def_row(st, St.DefRow{nid, tid, bid, o})

def Store.intern_def.ty(nid: U32, v: Bk.Term, o: Bool, out: TermOut) -> IdOut:
  match out:
    case TermOut.none{st}:
      IdOut{st, None{}}
    case TermOut.ok{st, tid, _}:
      Store.intern_def.body(nid, tid, o, Store.intern_term(st, v))

def Store.intern_def.named(T: Bk.Term, v: Bk.Term, o: Bool, out: IdOut) -> IdOut:
  match out:
    case IdOut{st, None{}}:
      IdOut{st, None{}}
    case IdOut{st, Some{nid}}:
      Store.intern_def.ty(nid, v, o, Store.intern_term(st, T))

def Store.intern_def(st: St.Store, d: Bk.Def) -> IdOut:
  match d:
    case Bk.Def{k, T, v, o}:
      Store.intern_def.named(T, v, o, Store.intern_name(st, k))

# Rollback of temporary rows past a mark (O(temp) time, O(log temp) stack)
# -------------------------------------------------------------------------

type TermDropState is Type:
  TermDropState{
    rows: Ar.Arr<St.TermRow>,
    buckets: Ar.Arr<U32>,
    mask: U32,
    next: Ar.Arr<U32>,
    node_types: Ar.Arr<U32>,
    count: U32
  }

def TermDrop.step.nxt(
  rows: Ar.Arr<St.TermRow>,
  buckets: Ar.Arr<U32>,
  +mask: U32,
  node_types: Ar.Arr<U32>,
  +id: U32,
  r: St.TermRow,
  rn: Ar.Arr<U32> & U32
) -> Either<&1, &1, TermDropState, TermDropState>:
  (next, nxt) = rn
  Inl{
    TermDropState{
      rows,
      Ar.Arr.set(~U32, buckets, U32.and(St.Hash.term(r), mask), nxt),
      mask,
      next,
      Ar.Arr.set(~U32, node_types, id, 0),
      id
    }
  }

def TermDrop.step.row(
  buckets: Ar.Arr<U32>,
  mask: U32,
  next: Ar.Arr<U32>,
  node_types: Ar.Arr<U32>,
  +id: U32,
  rr: Ar.Arr<St.TermRow> & St.TermRow
) -> Either<&1, &1, TermDropState, TermDropState>:
  (rows, r) = rr
  TermDrop.step.nxt(rows, buckets, mask, node_types, id, r, Ar.Arr.get(~U32, next, id))

def TermDrop.step(s: TermDropState) -> Either<&1, &1, TermDropState, TermDropState>:
  match s:
    case TermDropState{rows, buckets, mask, next, node_types, count}:
      +id = U32.sub(count, 1)
      TermDrop.step.row(buckets, mask, next, node_types, id, Ar.Arr.get(~St.TermRow, rows, id))

def TermTable.drop.if(
  has_temp: Bool,
  rows: Ar.Arr<St.TermRow>,
  +count: U32,
  buckets: Ar.Arr<U32>,
  mask: U32,
  next: Ar.Arr<U32>,
  node_types: Ar.Arr<U32>,
  mark: U32
) -> TermDropState:
  match has_temp:
    case False{}:
      TermDropState{rows, buckets, mask, next, node_types, count}
    case True{}:
      Loop.u32(
        ~TermDropState,
        ~TermDrop.step,
        U32.sub(count, mark),
        TermDropState{rows, buckets, mask, next, node_types, count}
      )

def Store.drop_to.join(
  nt: Table<List<&2, Word(8n)>>,
  lt: Table<St.LabelRow>,
  tt: TermDropState,
  dt: Table<St.DefRow>,
  books: Ar.Arr<Maybe<&2, St.Book>>,
  book_count: U32,
  answers: Ar.Arr<Maybe<&2, St.Answer>>,
  answer_count: U32,
  mark: St.Mark
) -> St.Store:
  match nt lt tt dt:
    case Table{name_bytes, name_count, name_find} Table{label_rows, label_count, label_find} TermDropState{
      term_rows,
      tb,
      tm,
      tn,
      node_types,
      term_count
    } Table{def_rows, def_count, def_find}:
      St.Store{
        name_bytes,
        name_count,
        name_find,
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        St.Finder{tb, tm, tn},
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        mark
      }

# drop all rows past target mark, unlinking finders and clearing temp node_types
def Store.drop_to(st: St.Store, target: St.Mark) -> St.Store:
  match st target:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      +term_count,
      St.Finder{tb, tm, tn},
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      mark
    } St.Mark{mn, ml, +mt, md}:
      Store.drop_to.join(
        Table.drop(~List<&2, Word(8n)>, ~St.Hash.name, Table{name_bytes, name_count, name_find}, mn),
        Table.drop(~St.LabelRow, ~St.Hash.label, Table{label_rows, label_count, label_find}, ml),
        TermTable.drop.if(U32.is_lt(mt, term_count), term_rows, term_count, tb, tm, tn, node_types, mt),
        Table.drop(~St.DefRow, ~St.Hash.def, Table{def_rows, def_count, def_find}, md),
        books,
        book_count,
        answers,
        answer_count,
        mark
      )

# set st.mark to the current counts (call at the start of a question)
def Store.mark_now(st: St.Store) -> St.Store:
  match st:
    case St.Store{
      name_bytes,
      +name_count,
      name_find,
      label_rows,
      +label_count,
      label_find,
      term_rows,
      +term_count,
      term_find,
      node_types,
      def_rows,
      +def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      _
    }:
      St.Store{
        name_bytes,
        name_count,
        name_find,
        label_rows,
        label_count,
        label_find,
        term_rows,
        term_count,
        term_find,
        node_types,
        def_rows,
        def_count,
        def_find,
        books,
        book_count,
        answers,
        answer_count,
        St.Mark{name_count, label_count, term_count, def_count}
      }

# drop all temporary rows allocated past st.mark
def Store.drop_temp(st: St.Store) -> St.Store:
  match st:
    case St.Store{
      name_bytes,
      name_count,
      name_find,
      label_rows,
      label_count,
      label_find,
      term_rows,
      term_count,
      term_find,
      node_types,
      def_rows,
      def_count,
      def_find,
      books,
      book_count,
      answers,
      answer_count,
      +mark
    }:
      Store.drop_to(
        St.Store{
          name_bytes,
          name_count,
          name_find,
          label_rows,
          label_count,
          label_find,
          term_rows,
          term_count,
          term_find,
          node_types,
          def_rows,
          def_count,
          def_find,
          books,
          book_count,
          answers,
          answer_count,
          mark
        },
        mark
      )
