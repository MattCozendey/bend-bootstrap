import Base

# Store
# =====
#
# The terms of the solver, each one stored once under a number (TODO.md, "The shared store").
#
# The number of a term says more than its place, so that most questions on it read no memory:
#   bits 0..23   the place of its row; or, for a leaf, what it holds: the index of a variable, the
#                name of a def, the name of a label, the level of a free variable
#   bits 24..28  its kind
#   bits 29..30  how many of the indexes around it it needs, at most: 0, 1, 2, or 3 for more
#   bit  31      it was made while a def is checked
# The number 0 is no term: the end of a list, or that there is nothing. A run that has no step left still
# gives the number of a term, {==}: so each number that stands for a term does so at all times.
#
# A row has the parts of a term, and the row before it in its chain of the finder. The terms of the
# book come first and stay. After them come those that the check of one def makes; the next def
# writes over them. What a finder or a table of results has for another def has another stamp, so
# nothing is ever cleared.

# Types
# -----

# m: the quantity (bits 0..1), how many indexes the term needs (2..25), whether a ∀ or Σ names its
# variable (26), and the kind (27..31)
type Row is Data:
  Row{m: U32, a: U32, b: U32, c: U32, next: U32}

# the last row of a chain, in the check of the stamp g
type Head is Data:
  Head{g: U32, r: U32}

# the weak head r of the term t
type Weak is Data:
  Weak{g: U32, t: U32, r: U32}

# whether a and b convert: 1 or 0
type Same is Data:
  Same{g: U32, a: U32, b: U32, r: U32}

# a def, under its name. i: 1 and its place in the book, or 0 for no def. f: 1 when it is opaque,
# and twice the number of its fast rule (Eval, "Numbers")
type Def is Data:
  Def{i: U32, ty: U32, body: U32, f: U32}

# what most steps do not need
type World is Type:
  World{
    # the finder of the book, and its mask
    book: Array<Head>, book_mask: U32,
    defs: Array<Def>,
    same: Array<Same>,
    # when the type and the body of a name were read last; what each def read, one after the other
    seen: Array<U32>, log: Array<U32>, logged: U32,
    # how many defs were checked; the first row that is not of the book or of its arena; the next row of the arena;
    # the stamp of the facts of all defs (eval.bend, Facts); whether opaque defs unfold
    turn: U32, mark: U32, top: U32, era: U32, open: Bool}

# what only the making of a term and a few others change
type Stay is Type:
  Stay{
    # the finder, and its mask
    heads: Array<Head>, mask: U32,
    weak: Array<Weak>,
    # the next row
    n: U32,
    # the stamp; and bit 31 of each new number
    g: U32, new: U32,
    w: World}

# what a step reads most comes first: a read of a row or of the steps makes a new cell of three words
type St is Type:
  St{
    rows: Array<Row>,
    # the steps that are left. At 0 each run stops, and its result means nothing
    left: U32,
    o: Stay}

# the parts of a term
type View is Type:
  View{s: St, m: U32, a: U32, b: U32, c: U32}

type Hit is Type:
  Hit{rows: Array<Row>, i: U32}

# Kinds
# -----

# those that can have a step
def K.APP() -> U32:
  1

# a call whose head is a λ or a λ-match
def K.APL() -> U32:
  2

def K.REF() -> U32:
  3

# a variable with a value: its level and the value
def K.FLT() -> U32:
  4

def K.ANN() -> U32:
  5

def K.RWT() -> U32:
  7

def K.MIN() -> U32:
  8

# those that take an argument
def K.LAM() -> U32:
  9

def K.PRJ() -> U32:
  10

def K.MAT() -> U32:
  11

def K.EFQ() -> U32:
  12

def K.TUP() -> U32:
  13

# a successors of b
def K.SUC() -> U32:
  14

def K.LAB() -> U32:
  15

def K.FVR() -> U32:
  16

def K.ALL() -> U32:
  17

def K.SIG() -> U32:
  18

def K.TYP() -> U32:
  19

# its row is the one of its first label
def K.ENU() -> U32:
  20

def K.EQL() -> U32:
  21

def K.RFL() -> U32:
  22

def K.VAR() -> U32:
  23

# a label and the rest of a list
def K.KS() -> U32:
  24

# Numbers of terms
# ----------------

def Ref.kind(t: U32) -> U32:
  U32.and(U32.shrn(t, 24n), 31)

def Ref.at(t: U32) -> U32:
  U32.and(t, 16777215)

def Ref.is(t: U32, k: U32) -> Bool:
  U32.is_eq(Ref.kind(t), k)

# no index around it is in it
def Ref.is_closed(t: U32) -> Bool:
  U32.is_zero(U32.and(t, 1610612736))

def Ref.loose(t: U32) -> U32:
  U32.and(U32.shrn(t, 29n), 3)

def Ref.leaf(k: U32, x: U32) -> U32:
  U32.or(U32.shln(k, 24n), x)

def Ref.of(k: U32, i: U32, loose: U32, new: U32) -> U32:
  U32.or(U32.or(U32.shln(k, 24n), i), U32.or(U32.shln(U32.min(loose, 3), 29n), new))

# the nibble of the kind k in a table of the kinds 0 to 23: lo has those from 0, mid from 8, hi from 16;
# other past them. A match on it tests one unit for each number below it, and one on the kind as many as
# the kind is
def Kind.way.at(known: Bool, w: U32, k: U32, other: Nat) -> Nat:
  match known:
    case True{}:
      U32.to_nat(U32.and(U32.shrn(w, U32.to_nat(U32.shln(U32.and(k, 7), 2n))), 15))
    case False{}:
      other

def Kind.way(+k: U32, lo: U32, mid: U32, hi: U32, other: Nat) -> Nat:
  Kind.way.at(U32.is_lt(k, 24), Bool.pick(U32, U32.is_lt(k, 8), lo, Bool.pick(U32, U32.is_lt(k, 16), mid, hi)), k, other)

def Ref.can_step(t: U32) -> Bool:
  U32.is_lt(U32.sub(Ref.kind(t), 1), 8)

def Ref.takes(t: U32) -> Bool:
  U32.is_lt(U32.sub(Ref.kind(t), 9), 4)

def Ref.lab(name: U32) -> U32:
  Ref.leaf(15, name)

def Ref.ref(name: U32) -> U32:
  Ref.leaf(3, name)

# it has bit 31, so each term with a free variable in it has
def Ref.free(level: U32) -> U32:
  U32.or(Ref.leaf(16, level), 2147483648)

def Ref.var(+i: U32) -> U32:
  U32.or(Ref.leaf(23, i), U32.shln(U32.min(U32.inc(i), 3), 29n))

def Ref.is_free(+t: U32) -> Bool:
  Bool.or(Ref.is(t, K.FVR()), Ref.is(t, K.FLT()))

# a call that is a node of a case tree: of a λ or a λ-match on a variable x
def Ref.is_node(t: U32, +x: U32) -> Bool:
  Bool.and(Ref.is(t, K.APL()), Bool.or(Ref.is(x, K.VAR()), Ref.is_free(x)))

# the levels and the indexes that the number of a term has room for
def LEVELS() -> U32:
  16777200

# Names that the rules know: the parser gives them the first numbers
# -----------------------------------------------------------------

def Q0() -> U32:
  251658241

def Q1() -> U32:
  251658242

def Q2() -> U32:
  251658243

def Lab.unit() -> U32:
  251658244

def Lab.succ() -> U32:
  251658245

def Lab.zero() -> U32:
  251658246

# .U32, .WCon, .WNil, .False and .True
def Lab.u32() -> U32:
  251658256

def Lab.wcon() -> U32:
  251658257

def Lab.wnil() -> U32:
  251658258

def Lab.false() -> U32:
  251658259

def Lab.true() -> U32:
  251658260

# .Tuple
def Lab.tuple() -> U32:
  251658263

def EFQ() -> U32:
  201326592

def RFL() -> U32:
  369098752

# the enum with no label
def EMPTY() -> U32:
  335544320

# Terms that the book has first: rows 1 to 6 (Store.start)
# --------------------------------------------------------

# Type and Data
def T1() -> U32:
  318767105

def T2() -> U32:
  318767106

# <Q0, Q1, Q2>
def QS() -> U32:
  335544325

# zero
def ZERO() -> U32:
  218103814

# Quantities
# ----------

def Quan.of(m: U32) -> U32:
  U32.and(m, 3)

def Quan.live(q: U32) -> Bool:
  Bool.not(U32.is_zero(q))

# the quantity of a pair's first field, when the pair is used at q
def Quan.fld(+r: U32, q: U32) -> U32:
  Bool.pick(U32, U32.is_eq(r, 1), q, r)

# Rows
# ----

def Mask.loose(m: U32) -> U32:
  U32.and(U32.shrn(m, 2n), 16777215)

# the quantity, and whether the variable is named
def Mask.keep(m: U32) -> U32:
  U32.and(m, 67108867)

def Mask.named(m: U32) -> Bool:
  Bool.not(U32.is_zero(U32.and(m, 67108864)))

def St.left(s: St) -> St & U32:
  match s:
    case St{rows, +left, o}:
      (St{rows, left, o}, left)

# one step less. True when none is left
def St.tick(s: St) -> St & Bool:
  match s:
    case St{rows, +left, o}:
      +l = Bool.pick(U32, U32.is_zero(left), 0, U32.sub(left, 1))
      (St{rows, l, o}, U32.is_zero(l))

# no step is left
def St.halt(s: St) -> St:
  match s:
    case St{rows, _, o}:
      St{rows, 0, o}

def View.of(r: Array<Row> & Row, left: U32, o: Stay) -> View:
  (rows, x) = r
  Row{m, a, b, c, _} = x
  View{St{rows, left, o}, m, a, b, c}

# the parts of a term that has a row
def Row.view(s: St, t: U32) -> View:
  match s:
    case St{rows, left, o}:
      View.of(Array.get(Row, rows, Ref.at(t)), left, o)

# Making a term
# -------------

def Hash.of(m: U32, a: U32, b: U32, c: U32) -> U32:
  +x = U32.mul(U32.xor(a, U32.mul(m, 2654435769)), 2246822507)
  +y = U32.mul(U32.xor(U32.xor(x, U32.shrn(x, 15n)), b), 3266489909)
  +z = U32.mul(U32.xor(U32.xor(y, U32.shrn(y, 13n)), c), 668265263)
  U32.xor(z, U32.shrn(z, 16n))

def Row.is(m: U32, a: U32, b: U32, c: U32, m2: U32, a2: U32, b2: U32, c2: U32) -> Bool:
  U32.is_zero(U32.or(U32.or(U32.xor(m, m2), U32.xor(a, a2)), U32.or(U32.xor(b, b2), U32.xor(c, c2))))

# more steps than any walk has, whatever x is. A proof has a variable for x: with a literal alone, two equal
# calls would be compared number by number, 2^32 times
def Steps.of(x: U32) -> Nat:
  U32.to_nat(U32.or(x, 4294967295))

# the walk of a chain is at the term i. end: i is the result
type Walk is Type:
  Walk{rows: Array<Row>, i: U32, end: Bool}

def Walk.next(r: Array<Row> & Row, i: U32, m: U32, a: U32, b: U32, c: U32) -> Walk:
  (rows, x) = r
  Row{m2, a2, b2, c2, +next} = x
  +hit = Row.is(m, a, b, c, m2, a2, b2, c2)
  Walk{rows, Bool.pick(U32, hit, i, next), Bool.or(hit, U32.is_zero(next))}

# the term of the chain from i on that has these parts, or 0
def Chain.find(n: Nat, w: Walk, +m: U32, +a: U32, +b: U32, +c: U32) -> Hit:
  match n w:
    case 0n Walk{rows, _, _}:
      Hit{rows, 0}
    case 1n+_ Walk{rows, i, True{}}:
      Hit{rows, i}
    case 1n+p Walk{rows, +i, False{}}:
      Chain.find(p, Walk.next(Array.get(Row, rows, Ref.at(i)), i, m, a, b, c), m, a, b, c)

def Chain.from(rows: Array<Row>, +i: U32, m: U32, a: U32, b: U32, c: U32) -> Hit:
  Chain.find(Steps.of(i), Walk{rows, i, U32.is_zero(i)}, m, a, b, c)

def Head.ref(h: Head, g: U32) -> U32:
  match h:
    case Head{g2, r}:
      Bool.pick(U32, U32.is_eq(g, g2), r, 0)

# the mask of the finder of a small def, and of a large one: most defs make few terms, and then the
# finder lies in the cache
def Mask.small() -> U32:
  4095

def Mask.large() -> U32:
  1048575

def Finder.put(r: Array<Head> & Head, rows: Array<Row>, +i: U32, +g: U32, +h: U32, +m: U32, a: U32, b: U32, c: U32, new: U32) -> Array<Row> & Array<Head>:
  (heads, x) = r
  (Array.set(Row, rows, i, Row{m, a, b, c, Head.ref(x, g)}),
   Array.set(Head, heads, h, Head{g, Ref.of(U32.shrn(m, 27n), i, Mask.loose(m), new)}))

def Finder.put_row(r: Array<Row> & Row, heads: Array<Head>, i: U32, g: U32, new: U32) -> Array<Row> & Array<Head>:
  (rows, x) = r
  Row{+m, +a, +b, +c, _} = x
  +h = U32.and(Hash.of(U32.or(U32.shrn(m, 27n), U32.shln(Mask.keep(m), 5n)), a, b, c), Mask.large())
  Finder.put(Array.get(Head, heads, h), rows, i, g, h, m, a, b, c, new)

# puts the terms from i to n in a finder with a new stamp and the large mask; new: bit 31 when they are of a check
def Finder.fill(k: Nat, end: Bool, r: Array<Row> & Array<Head>, +i: U32, +n: U32, +g: U32, +new: U32) -> Array<Row> & Array<Head>:
  match k end r:
    case 0n _ r:
      r
    case 1n+_ True{} r:
      r
    case 1n+p False{} r:
      (rows, heads) = r
      +j = U32.inc(i)
      Finder.fill(p, U32.is_eq(j, n), Finder.put_row(Array.get(Row, rows, i), heads, i, g, new), j, n, g, new)

def Finder.grown(r: Array<Row> & Array<Head>, weak: Array<Weak>, n: U32, g: U32, new: U32, left: U32, w: World, t: U32) -> St & U32:
  (rows, heads) = r
  (St{rows, left, Stay{heads, Mask.large(), weak, n, g, new, w}}, t)

def World.mark(w: World) -> World & U32:
  match w:
    case World{book, book_mask, defs, same, seen, log, logged, turn, +mark, wtop, wera, open}:
      (World{book, book_mask, defs, same, seen, log, logged, turn, mark, wtop, wera, open}, mark)

# the stamp of a def is even: with the large finder it is the odd one after it. The weak heads and the
# comparisons that were kept are forgotten then, once for a def
def Finder.grow.at(mw: World & U32, rows: Array<Row>, heads: Array<Head>, weak: Array<Weak>, +n: U32, g: U32, +new: U32, left: U32, t: U32) -> St & U32:
  (w, mark) = mw
  +g2 = U32.inc(g)
  Finder.grown(Finder.fill(Steps.of(n), False{}, (rows, heads), mark, n, g2, new), weak, n, g2, new, left, w, t)

# t: the term that was just made
def Finder.grow(full: Bool, rows: Array<Row>, heads: Array<Head>, mask: U32, weak: Array<Weak>, n: U32, g: U32, new: U32, left: U32, w: World, t: U32) -> St & U32:
  match full:
    case False{}:
      (St{rows, left, Stay{heads, mask, weak, n, g, new, w}}, t)
    case True{}:
      Finder.grow.at(World.mark(w), rows, heads, weak, n, g, new, left, t)

# what the finder of the terms of this check has for a term: its number, or where its chain starts
type Found is Type:
  Found.hit{rows: Array<Row>, heads: Array<Head>, i: U32}
  Found.miss{rows: Array<Row>, heads: Array<Head>, first: U32}

# what the book has for a term
type Booked is Type:
  Booked.hit{w: World, rows: Array<Row>, i: U32}
  Booked.miss{w: World, rows: Array<Row>}

# Each function below has at most 16 arguments: a 17th one costs a closure on each call. tk: the number of the
# new term without its row
def Mk.new(
  f: Found, +mask: U32, weak: Array<Weak>, +n: U32, +g: U32, new: U32, left: U32, w: World,
  h: U32, m: U32, a: U32, b: U32, c: U32, tk: U32
) -> St & U32:
  match f:
    case Found.hit{rows, heads, i}:
      (St{rows, left, Stay{heads, mask, weak, n, g, new, w}}, i)
    case Found.miss{rows, heads, first}:
      +t = U32.or(tk, n)
      # a chain of the small finder has about two terms before it grows
      Finder.grow(
        Bool.and(U32.is_eq(mask, Mask.small()), U32.is_eq(U32.and(n, 8191), 8191)),
        Array.set(Row, rows, n, Row{m, a, b, c, first}),
        Array.set(Head, heads, h, Head{g, t}),
        mask, weak, U32.inc(n), g, new, left, w, t
      )

def Mk.look.if(none: Bool, rows: Array<Row>, heads: Array<Head>, i: U32, first: U32) -> Found:
  match none:
    case False{}:
      Found.hit{rows, heads, i}
    case True{}:
      Found.miss{rows, heads, first}

def Mk.look.hit(hit: Hit, heads: Array<Head>, first: U32) -> Found:
  Hit{rows, +i} = hit
  Mk.look.if(U32.is_zero(i), rows, heads, i, first)

def Mk.look.at(r: Array<Head> & Head, rows: Array<Row>, +g: U32, +m: U32, +a: U32, +b: U32, +c: U32) -> Found:
  (heads, x) = r
  +first = Head.ref(x, g)
  Mk.look.hit(Chain.from(rows, first, m, a, b, c), heads, first)

# the term in the finder of the terms that this check made
def Mk.look(rows: Array<Row>, heads: Array<Head>, h: U32, g: U32, m: U32, a: U32, b: U32, c: U32) -> Found:
  Mk.look.at(Array.get(Head, heads, h), rows, g, m, a, b, c)

# the term in the finder of the terms that this check made, or a new one
def Mk.near(
  rows: Array<Row>, heads: Array<Head>, +mask: U32, weak: Array<Weak>, n: U32, +g: U32, new: U32, left: U32, w: World,
  hash: U32, +m: U32, +a: U32, +b: U32, +c: U32, tk: U32
) -> St & U32:
  +h = U32.and(hash, mask)
  Mk.new(Mk.look(rows, heads, h, g, m, a, b, c), mask, weak, n, g, new, left, w, h, m, a, b, c, tk)

# The arena: rows after those of the book that stay for all defs of a session. A term whose parts are all of the
# book or of the arena goes there while there is room, with bit 31 clear, and into the finder of the book. So it,
# its weak head and what is known of it hold for the next defs too (eval.bend, Facts). A variable with a value
# does not go there: the type of its level is in the binders of one def

# the next row of the arena, or 0 when it is full
def World.top(w: World) -> World & U32:
  match w:
    case World{book, bm, defs, same, seen, log, logged, turn, +mark, +top, era, open}:
      (World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, Bool.pick(U32, U32.is_lt(top, mark), top, 0))

def World.put.at(
  r: Array<Head> & Head, bm: U32, defs: Array<Def>, same: Array<Same>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32,
  mark: U32, top: U32, era: U32, open: Bool, h: U32, t: U32
) -> World & U32:
  (book, x) = r
  (World{Array.set(Head, book, h, Head{1, t}), bm, defs, same, seen, log, logged, turn, mark, U32.inc(top), era, open}, Head.ref(x, 1))

# the term t, of the hash h, at the top of the arena and the head of its chain in the finder of the book. Its row
# has the term that was the head before it
def World.put(w: World, +hash: U32, t: U32) -> World & U32:
  match w:
    case World{book, +bm, defs, same, seen, log, logged, turn, mark, top, era, open}:
      +h = U32.and(hash, bm)
      World.put.at(Array.get(Head, book, h), bm, defs, same, seen, log, logged, turn, mark, top, era, open, h, t)

def Arena.made(r: World & U32, rows: Array<Row>, heads: Array<Head>, mask: U32, weak: Array<Weak>, n: U32, g: U32, left: U32, +i: U32, m: U32, a: U32, b: U32, c: U32, t: U32) -> St & U32:
  (w, first) = r
  (St{Array.set(Row, rows, i, Row{m, a, b, c, first}), left, Stay{heads, mask, weak, n, g, 2147483648, w}}, t)

# i: the next row of the arena, 0 when the term does not go there
def Arena.if(
  none: Bool, +i: U32, w: World, rows: Array<Row>, heads: Array<Head>, mask: U32, weak: Array<Weak>, n: U32, g: U32, left: U32,
  +hash: U32, m: U32, a: U32, b: U32, c: U32, +tk: U32
) -> St & U32:
  match none:
    case True{}:
      Mk.near(rows, heads, mask, weak, n, g, 2147483648, left, w, hash, m, a, b, c, tk)
    case False{}:
      +t = U32.or(U32.and(tk, 2147483647), i)
      Arena.made(World.put(w, hash, t), rows, heads, mask, weak, n, g, left, i, m, a, b, c, t)

def Arena.at(
  r: World & U32, rows: Array<Row>, heads: Array<Head>, mask: U32, weak: Array<Weak>, n: U32, g: U32, left: U32,
  hash: U32, m: U32, a: U32, b: U32, c: U32, +tk: U32
) -> St & U32:
  (w, +i) = r
  Arena.if(Bool.or(U32.is_zero(i), Ref.is(tk, K.FLT())), i, w, rows, heads, mask, weak, n, g, left, hash, m, a, b, c, tk)

# The book is only reached when all parts are of the book or the arena, and that is in the check of a def: new is bit 31
def Mk.booked(
  k: Booked, heads: Array<Head>, mask: U32, weak: Array<Weak>, n: U32, g: U32, new: U32, left: U32,
  hash: U32, m: U32, a: U32, b: U32, c: U32, tk: U32
) -> St & U32:
  match k:
    case Booked.hit{w, rows, i}:
      (St{rows, left, Stay{heads, mask, weak, n, g, new, w}}, i)
    case Booked.miss{w, rows}:
      Arena.at(World.top(w), rows, heads, mask, weak, n, g, left, hash, m, a, b, c, tk)

def Mk.book.if(none: Bool, w: World, rows: Array<Row>, i: U32) -> Booked:
  match none:
    case False{}:
      Booked.hit{w, rows, i}
    case True{}:
      Booked.miss{w, rows}

def Mk.book.hit(hit: Hit, w: World) -> Booked:
  Hit{rows, +i} = hit
  Mk.book.if(U32.is_zero(i), w, rows, i)

def World.def.at(r: Array<Def> & Def, book: Array<Head>, bm: U32, same: Array<Same>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, top: U32, era: U32, open: Bool) -> World & Def:
  (defs, x) = r
  (World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, x)

# the def under the name k
def World.def(w: World, +k: U32) -> World & Def:
  match w:
    case World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}:
      World.def.at(Array.get(Def, defs, k), book, bm, same, seen, log, logged, turn, mark, top, era, open)

def World.head.at(r: Array<Head> & Head, bm: U32, defs: Array<Def>, same: Array<Same>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, top: U32, era: U32, open: Bool) -> World & Head:
  (book, x) = r
  (World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, x)

# the head of the chain of the book for the hash h
def World.head(w: World, +h: U32) -> World & Head:
  match w:
    case World{book, +bm, defs, same, seen, log, logged, turn, mark, top, era, open}:
      World.head.at(Array.get(Head, book, U32.and(h, bm)), bm, defs, same, seen, log, logged, turn, mark, top, era, open)

def Mk.book_head(r: World & Head, rows: Array<Row>, +m: U32, +a: U32, +b: U32, +c: U32) -> Booked:
  (w, x) = r
  Mk.book.hit(Chain.from(rows, Head.ref(x, 1), m, a, b, c), w)

# the term in the book
def Mk.book(w: World, rows: Array<Row>, hash: U32, m: U32, a: U32, b: U32, c: U32) -> Booked:
  Mk.book_head(World.head(w, hash), rows, m, a, b, c)

# the term in the book, when all its parts are there
def Mk.far(
  w: World, rows: Array<Row>, heads: Array<Head>, mask: U32, weak: Array<Weak>, n: U32, g: U32, new: U32, left: U32,
  +hash: U32, +m: U32, +a: U32, +b: U32, +c: U32, tk: U32
) -> St & U32:
  Mk.booked(Mk.book(w, rows, hash, m, a, b, c), heads, mask, weak, n, g, new, left, hash, m, a, b, c, tk)

# way: 0 no step is left, 1 look in the book first, 2 do not
def Mk.go(
  way: Nat, rows: Array<Row>, heads: Array<Head>, mask: U32, weak: Array<Weak>, n: U32, g: U32, new: U32, left: U32, w: World,
  hash: U32, m: U32, a: U32, b: U32, c: U32, tk: U32
) -> St & U32:
  match way:
    case 0n:
      (St{rows, 0, Stay{heads, mask, weak, n, g, new, w}}, RFL())
    case 1n:
      Mk.far(w, rows, heads, mask, weak, n, g, new, left, hash, m, a, b, c, tk)
    case _:
      Mk.near(rows, heads, mask, weak, n, g, new, left, w, hash, m, a, b, c, tk)

def Mk.at(+hash: U32, s: St, +k: U32, +q: U32, +a: U32, +b: U32, +c: U32, +loose: U32) -> St & U32:
  match s:
    case St{rows, +left, Stay{heads, mask, weak, n, g, +new, w}}:
      +far = U32.is_gt(new, U32.and(U32.or(a, U32.or(b, c)), 2147483648))
      Mk.go(
        Bool.pick(Nat, U32.is_zero(left), 0n, Bool.pick(Nat, far, 1n, 2n)),
        rows, heads, mask, weak, n, g, new, U32.sub(left, 1), w,
        hash,
        U32.or(q, U32.or(U32.shln(loose, 2n), U32.shln(k, 27n))), a, b, c, Ref.of(k, 0, loose, new))

# the term of the kind k with these parts. q: its quantity, and the bit of its variable. new: bit 31
# of a number, so new - parts is 0 or more only when a part is of this check. The hash comes first, so
# that few values wait for it
def Mk(s: St, +k: U32, +q: U32, +a: U32, +b: U32, +c: U32, loose: U32) -> St & U32:
  Mk.at(Hash.of(U32.or(k, U32.shln(q, 5n)), a, b, c), s, k, q, a, b, c, loose)

# How many indexes a term needs
# -----------------------------

def Loose.row(v: View) -> St & U32:
  match v:
    case View{s, m, _, _, _}:
      (s, Mask.loose(m))

# way: 0 the number has it, 1 a variable, 2 its row has it
def Loose.go(way: Nat, s: St, +t: U32) -> St & U32:
  match way:
    case 0n:
      (s, Ref.loose(t))
    case 1n:
      (s, U32.inc(Ref.at(t)))
    case _:
      Loose.row(Row.view(s, t))

def Loose.of(s: St, +t: U32) -> St & U32:
  Loose.go(Bool.pick(Nat, U32.is_lt(Ref.loose(t), 3), 0n, Bool.pick(Nat, Ref.is(t, K.VAR()), 1n, 2n)), s, t)

# n - d, or 0
def U32.less(+n: U32, +d: U32) -> U32:
  Bool.pick(U32, U32.is_gt(n, d), U32.sub(n, d), 0)

def Loose.pair.b(a: U32, d: U32, r: St & U32) -> St & U32:
  (s, b) = r
  (s, U32.max(a, U32.less(b, d)))

def Loose.pair.a(b: U32, d: U32, r: St & U32) -> St & U32:
  (s, a) = r
  Loose.pair.b(a, d, Loose.of(s, b))

def Loose.pair.if(closed: Bool, s: St, a: U32, b: U32, d: U32) -> St & U32:
  match closed:
    case True{}:
      (s, 0)
    case False{}:
      Loose.pair.a(b, d, Loose.of(s, a))

# of a, and of b under d binders
def Loose.pair(s: St, +a: U32, +b: U32, d: U32) -> St & U32:
  Loose.pair.if(Ref.is_closed(U32.or(a, b)), s, a, b, d)

# Terms by their shapes
# ---------------------

def Mk.two.at(r: St & U32, k: U32, q: U32, a: U32, b: U32) -> St & U32:
  (s, loose) = r
  Mk(s, k, q, a, b, 0, loose)

# a term of two parts, the second one under d binders
def Mk.two(s: St, k: U32, q: U32, +a: U32, +b: U32, d: U32) -> St & U32:
  Mk.two.at(Loose.pair(s, a, b, d), k, q, a, b)

def Mk.one.at(r: St & U32, k: U32, q: U32, a: U32, d: U32) -> St & U32:
  (s, loose) = r
  Mk(s, k, q, a, 0, 0, U32.less(loose, d))

# a term of one part, under d binders
def Mk.one(s: St, k: U32, q: U32, +a: U32, d: U32) -> St & U32:
  Mk.one.at(Loose.of(s, a), k, q, a, d)

def Mk.app(s: St, q: U32, +f: U32, x: U32) -> St & U32:
  Mk.two(s, Bool.pick(U32, Bool.or(Ref.takes(f), Ref.is(f, K.APL())), 2, 1), q, f, x, 0)

def Mk.three.c(ab: U32, k: U32, a: U32, b: U32, c: U32, r: St & U32) -> St & U32:
  (s, l) = r
  Mk(s, k, 0, a, b, c, U32.max(ab, l))

def Mk.three.ab(r: St & U32, k: U32, a: U32, b: U32, +c: U32) -> St & U32:
  (s, ab) = r
  Mk.three.c(ab, k, a, b, c, Loose.of(s, c))

# a term of three parts, the second one under d binders
def Mk.three(s: St, k: U32, +a: U32, +b: U32, c: U32, d: U32) -> St & U32:
  Mk.three.ab(Loose.pair(s, a, b, d), k, a, b, c)

def Mk.mat.at(r: St & U32, k: U32, h: U32, m: U32) -> St & U32:
  (s, loose) = r
  Mk(s, 11, 0, k, h, m, loose)

# the λ-match on the label of the name k
def Mk.mat(s: St, k: U32, +h: U32, +m: U32) -> St & U32:
  Mk.mat.at(Loose.pair(s, h, m, 0), k, h, m)

def Mk.suc.at(r: St & U32, n: U32, x: U32) -> St & U32:
  (s, loose) = r
  Mk(s, 14, 0, n, x, 0, loose)

def Mk.suc.join(fits: Bool, s: St, n: U32, +x: U32, k: U32, y: U32) -> St & U32:
  match fits:
    case True{}:
      Mk.suc.at((s, 0), U32.add(n, k), y)
    case False{}:
      Mk.suc.at(Loose.of(s, x), n, x)

def Mk.suc.view(v: View, +n: U32, x: U32) -> St & U32:
  match v:
    case View{s, _, +k, +y, _}:
      Mk.suc.join(Bool.and(Ref.is_closed(y), U32.is_lt(U32.or(n, k), 536870912)), s, n, x, k, y)

# way: 0 no successor, 1 of a run, 2 of another term
def Mk.suc.go(way: Nat, s: St, n: U32, +x: U32) -> St & U32:
  match way:
    case 0n:
      (s, x)
    case 1n:
      Mk.suc.view(Row.view(s, x), n, x)
    case _:
      Mk.suc.at(Loose.of(s, x), n, x)

# n successors of x: one row for a run
def Mk.suc(s: St, +n: U32, +x: U32) -> St & U32:
  Mk.suc.go(Bool.pick(Nat, U32.is_zero(n), 0n, Bool.pick(Nat, Ref.is(x, K.SUC()), 1n, 2n)), s, n, x)

def Mk.tup.if(is_suc: Bool, s: St, x: U32, b: U32) -> St & U32:
  match is_suc:
    case True{}:
      Mk.suc(s, 1, x)
    case False{}:
      Mk.two(s, 13, 1, Lab.succ(), b, 0)

def Mk.tup.view(v: View, b: U32) -> St & U32:
  match v:
    case View{s, m, x, u, _}:
      Mk.tup.if(Bool.and(U32.is_eq(Quan.of(m), 1), U32.is_eq(u, Lab.unit())), s, x, b)

def Mk.tup.go(looks: Bool, s: St, q: U32, a: U32, +b: U32) -> St & U32:
  match looks:
    case True{}:
      Mk.tup.view(Row.view(s, b), b)
    case False{}:
      Mk.two(s, 13, q, a, b, 0)

# a pair. (.Succ, (x, ())) is a successor
def Mk.tup(s: St, +q: U32, +a: U32, +b: U32) -> St & U32:
  Mk.tup.go(Bool.and(Bool.and(U32.is_eq(a, Lab.succ()), U32.is_eq(q, 1)), Ref.is(b, K.TUP())), s, q, a, b)

# Pairs
# -----

# a pair in parts. q: 3 when the term is no pair
type Parts is Type:
  Parts{s: St, q: U32, a: U32, b: U32}

def Parts.suc.b(r: St & U32) -> Parts:
  (s, b) = r
  Parts{s, 1, Lab.succ(), b}

def Parts.suc.a(r: St & U32) -> Parts:
  (s, x) = r
  Parts.suc.b(Mk.two(s, 13, 1, x, Lab.unit(), 0))

def Parts.suc(v: View) -> Parts:
  match v:
    case View{s, _, n, x, _}:
      Parts.suc.a(Mk.suc(s, U32.sub(n, 1), x))

def Parts.tup(v: View) -> Parts:
  match v:
    case View{s, m, a, b, _}:
      Parts{s, Quan.of(m), a, b}

def Parts.go(way: Nat, s: St, x: U32) -> Parts:
  match way:
    case 0n:
      Parts.tup(Row.view(s, x))
    case 1n:
      Parts.suc(Row.view(s, x))
    case _:
      Parts{s, 3, 0, 0}

def Ref.is_pair(+x: U32) -> Bool:
  Bool.or(Ref.is(x, K.TUP()), Ref.is(x, K.SUC()))

def Parts.of(s: St, +x: U32) -> Parts:
  Parts.go(Bool.pick(Nat, Ref.is(x, K.TUP()), 0n, Bool.pick(Nat, Ref.is(x, K.SUC()), 1n, 2n)), s, x)

# Labels
# ------

# way: 0 look at ks, 1 k is there, 2 it is not
type Seek is Type:
  Seek{way: Nat, s: St, ks: U32}

def Seek.next(v: View, k: U32) -> Seek:
  match v:
    case View{s, _, j, +rest, _}:
      Seek{Bool.pick(Nat, U32.is_eq(j, k), 1n, Bool.pick(Nat, U32.is_zero(Ref.at(rest)), 2n, 0n)), s, rest}

def Labels.has.go(n: Nat, x: Seek, +k: U32) -> St & Bool:
  match n x:
    case 0n Seek{_, s, _}:
      (St.halt(s), False{})
    case 1n+p Seek{0n, s, ks}:
      Labels.has.go(p, Seek.next(Row.view(s, ks), k), k)
    case 1n+_ Seek{1n, s, _}:
      (s, True{})
    case 1n+_ Seek{_, s, _}:
      (s, False{})

# whether the enum ks has the label of the name k
def Labels.has(s: St, +ks: U32, k: U32) -> St & Bool:
  Labels.has.go(Steps.of(ks), Seek{Bool.pick(Nat, U32.is_zero(Ref.at(ks)), 2n, 0n), s, ks}, k)

# the enum whose labels are those of the list
def Labels.enum(ks: U32) -> U32:
  U32.or(U32.and(ks, 3774873599), 335544320)

def Labels.put(j: U32, r: St & U32) -> St & U32:
  (s, rest) = r
  Mk(s, 24, 0, j, rest, 0, 0)

# the list of the labels of the enum ks
def Labels.list(+ks: U32) -> U32:
  Bool.pick(U32, U32.is_zero(Ref.at(ks)), 0, U32.or(U32.and(ks, 3774873599), 402653184))

# way: 0 the first label j is not k, 1 it is, 2 there is no label
type Erase is Type:
  Erase{way: Nat, s: St, j: U32, rest: U32}

def Erase.at(v: View, none: Bool, k: U32) -> Erase:
  match v:
    case View{s, _, +j, rest, _}:
      Erase{Bool.pick(Nat, none, 2n, Bool.pick(Nat, U32.is_eq(j, k), 1n, 0n)), s, j, rest}

# a list without its first k
def Labels.erase.go(n: Nat, x: Erase, +k: U32) -> St & U32:
  match n x:
    case 0n Erase{_, s, _, _}:
      (St.halt(s), 0)
    case 1n+p Erase{0n, s, j, +rest}:
      Labels.put(j, Labels.erase.go(p, Erase.at(Row.view(s, rest), U32.is_zero(Ref.at(rest)), k), k))
    case 1n+_ Erase{1n, s, _, rest}:
      (s, rest)
    case 1n+_ Erase{_, s, _, _}:
      (s, 0)

def Labels.erase.enum(r: St & U32) -> St & U32:
  (s, ks) = r
  (s, Labels.enum(ks))

# the enum ks without its first label k
def Labels.erase(s: St, +ks: U32, +k: U32) -> St & U32:
  Labels.erase.enum(Labels.erase.go(Steps.of(ks), Erase.at(Row.view(s, ks), U32.is_zero(Ref.at(ks)), k), k))
