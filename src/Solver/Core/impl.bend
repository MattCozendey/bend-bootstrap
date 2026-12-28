import Base
import ../../Shared/shared.bend as Sd
import ./store.bend as S
import ./check.bend as Ch
import ./live.bend as L
import ./read.bend as R
import ./known.bend as Kn

# Core
# ====
#
# The book in the store, and the check of each def. The host sends commands. One is a letter and its
# bytes; a number has four bytes, the first one the highest:
#
#   I rows book names letters   a new book. The numbers say how many terms it may have with those that the
#                       check of one def makes, how many heads the finder has, how many names its defs and
#                       terms may have, and how many bytes all names, each end of a name once: each one is
#                       a power of two, and here its exponent
#   B tokens            more of the book, whole tokens (read.bend). The reply has how many defs were read
#   C from count        checks count defs from the index from on. The reply has the steps that all took,
#                       the most terms that there were, how many types and bodies of defs they read, and
#                       then a byte for each def
#   R                   what the last check of a def read: a number for each type and each body, in the order in
#                       which they were read first. The number is twice the index of the def, and 1 more when its
#                       body was unfolded; 2^32 - 1 says that no def has the name. Nothing changes
#
# The byte of a def: 1 its check holds, T its type is no type, V its body has not the type, L the live
# check does not hold, N an earlier def has its name, and ? the steps ran out or the bytes are no book.

# Types
# -----

# room: how many terms the store has place for. whole: the bytes are one book, and no more come. steps,
# most and reads: what the last C took
type Core is Type:
  Core{r: R.Reader, uses: Array<U32>, room: U32, known: Kn.Known, whole: Bool, steps: U32, most: U32, reads: U32}

type Reply is Type:
  Reply{r: List<&2, Word(8n)>, c: Core}

# A new store
# -----------

def Mk.next(r: S.St & U32, k: U32, q: U32, a: U32, b: U32) -> S.St & U32:
  (s, _) = r
  S.Mk(s, k, q, a, b, 0, 0)

# the rows 1 to 6 of store.bend
def St.first(s: S.St) -> S.St & U32:
  Mk.next(
    Mk.next(
      Mk.next(
        Mk.next(Mk.next(S.Mk(s, S.K.TYP(), 0, S.Q1(), 0, 0, 0), S.K.TYP(), 0, S.Q2(), 0), S.K.KS(), 0, 3, 0),
        S.K.KS(), 0, 2, S.Ref.leaf(24, 3)),
      S.K.KS(), 0, 1, S.Ref.leaf(24, 4)),
    S.K.TUP(), 1, S.Lab.zero(), S.Lab.unit())

# the places of a table for a store of 2^rows terms: as many, and at most 2^n. A chain or a cache is right at
# any size, and needs no mask of its own: an array wraps each place, and an entry names its term
def Places.near(rows: Nat, n: Nat) -> Nat:
  Nat.min(rows, n)

# n, whatever rows is: the proofs read the store of St.new with rows unknown, and a closed array of 2^n cells would be
# read whole there
def Places.fixed(rows: Nat, +n: Nat) -> Nat:
  Nat.min(Nat.max(rows, n), n)

# the store has 2^rows terms, 2^book heads and 2^names names. The finder of the book is the one that St
# has while the book is read. Each step makes one term at most, so the steps are the terms that fit
def St.new(+rows: Nat, +book: Nat, +names: Nat, left: U32) -> S.St:
  S.St{Array.new(S.Row, rows, S.Row{0, 0, 0, 0, 0}), left, S.Stay{Array.new(S.Head, book, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Weak, Places.fixed(rows, 21n), S.Weak{0, 0, 0}), 1, 1, 0, S.World{
      Array.new(S.Head, Places.near(rows, 20n), S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}),
      Array.new(S.Same, Places.fixed(rows, 20n), S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0),
      0, 0, 0, 0, 0, False{}}}}

def Names.new(+letters: Nat, names: Nat) -> R.Names:
  R.Names{
    Array.new(R.Letter, letters, R.Letter{0, 0, 0}), Array.new(U32, letters, 0), U32.sub(U32.shln(1, letters), 1), 1, U32.shln(1, letters),
    Array.new(U32, letters, 0), 1, U32.shln(1, names)}

def Core.start(r: Kn.Start, room: U32, rows: Nat) -> Core:
  match r:
    case Kn.Start{r, known}:
      # each of the binders around a term is a term too, so a small store needs few places
      Core{r, Array.new(U32, Places.near(rows, 18n), 0), room, known, False{}, 0, 0, 0}

def Reader.new(r: S.St & U32, ns: R.Names, names: Nat) -> R.Reader:
  (s, _) = r
  R.Reader{s, ns, Nil{}, Array.new(U32, names, 0), 0, False{}}

def Core.new(+rows: Nat, +book: Nat, +names: Nat, letters: Nat) -> Core:
  +room = U32.shln(1, rows)
  Core.start(
    Kn.Start.new(
      Reader.new(St.first(St.new(rows, book, names, U32.sub(room, 1))), Kn.Names.add(Kn.Known.names(), Names.new(letters, names)), names)),
    room, rows)

# The check of a def
# ------------------

# after the last text the finder that was filled is the one of the book, and the other one is for the
# terms of a check
# the arena (store.bend) has half of the rows that are not of the book, and at most 2^21
def Arena.size(+left: U32) -> U32:
  U32.min(U32.shrn(left, 1n), 2097152)

# n: the first row after the book. mark: the first one after the arena. No fact is kept until a check begins
def World.freeze(w: S.World, book: Array<S.Head>, n: U32, mark: U32) -> S.World & Array<S.Head>:
  match w:
    case S.World{near, bm, defs, same, seen, log, logged, turn, _, _, _, _}:
      (S.World{book, bm, defs, same, seen, log, logged, turn, mark, n, 1, True{}}, near)

def St.frozen(r: S.World & Array<S.Head>, rows: Array<S.Row>, weak: Array<S.Weak>, n: U32) -> S.St:
  (w, heads) = r
  S.St{rows, 0, S.Stay{heads, S.Mask.small(), weak, n, 2, 2147483648, w}}

def St.freeze.if(new: U32, zero: Bool, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, +n: U32, g: U32, +left: U32, w: S.World) -> S.St:
  match zero:
    case True{}:
      +mark = U32.add(n, Arena.size(left))
      St.frozen(World.freeze(w, heads, n, mark), rows, weak, mark)
    case False{}:
      S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}

def St.freeze(s: S.St) -> S.St:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, +new, w}}:
      St.freeze.if(new, U32.is_zero(new), rows, heads, mask, weak, n, g, left, w)

# the world for the check of the next def, and where its terms begin
def World.begin(w: S.World, open: Bool) -> S.World & U32:
  match w:
    case S.World{book, bm, defs, same, seen, log, _, turn, +mark, wtop, wera, _}:
      (S.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, wtop, wera, open}, mark)

# stamps: there is a new stamp
def St.begun(stamps: Bool, r: S.World & U32, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, left: U32) -> S.St:
  match stamps:
    case True{}:
      (w, mark) = r
      S.St{rows, left, S.Stay{heads, S.Mask.small(), weak, mark, U32.and(U32.add(g, 2), 4294967294), 2147483648, w}}
    case False{}:
      (w, _) = r
      S.St{rows, 0, S.Stay{heads, mask, weak, n, g, 2147483648, w}}

# the store for the check of the next def, with the steps left: a new even stamp forgets all, and when
# there is none, all stays and there is no step
def St.begin(s: S.St, open: Bool, left: U32) -> S.St:
  match s:
    case S.St{rows, _, S.Stay{heads, mask, weak, n, +g, _, w}}:
      St.begun(U32.is_lt(g, 4294967280), World.begin(w, open), rows, heads, mask, weak, n, g, left)

type Found is Type:
  Found{s: S.St, x: S.Def}

def Def.got(r: S.World & S.Def, rows: Array<S.Row>, left: U32, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32) -> Found:
  (w, x) = r
  Found{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, x}

def Def.of(s: S.St, k: U32) -> Found:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      Def.got(S.World.def(w, k), rows, left, heads, mask, weak, n, g, new)

# the byte of a def
type Mark is Type:
  Mark{s: S.St, uses: Array<U32>, b: U32}

def Live.mark(r: L.Lived) -> Mark:
  match r:
    case L.Lived{s, uses, ok}:
      Mark{s, uses, Bool.pick(U32, ok, 49, 76)}

def Body.mark(ok: Bool, s: S.St, uses: Array<U32>, self: U32, v: U32) -> Mark:
  match ok:
    case True{}:
      Live.mark(L.Live.of(s, uses, self, v))
    case False{}:
      Mark{s, uses, 86}

def Body.next(r: S.St & Bool, uses: Array<U32>, self: U32, v: U32) -> Mark:
  (s, ok) = r
  Body.mark(ok, s, uses, self, v)

def Type.mark(ok: Bool, s: S.St, uses: Array<U32>, self: U32, ty: U32, +v: U32) -> Mark:
  match ok:
    case True{}:
      Body.next(Ch.Check(s, v, ty), uses, self, v)
    case False{}:
      Mark{s, uses, 84}

def Type.next(r: S.St & Bool, uses: Array<U32>, self: U32, ty: U32, v: U32) -> Mark:
  (s, ok) = r
  Type.mark(ok, s, uses, self, ty, v)

# fresh: no def before it has its name
def Def.mark(fresh: Bool, s: S.St, uses: Array<U32>, self: U32, +ty: U32, v: U32) -> Mark:
  match fresh:
    case True{}:
      Type.next(Ch.Check(s, ty, S.T1()), uses, self, ty, v)
    case False{}:
      Mark{s, uses, 78}

# the def that has the number self as its place, with at most so many steps. No def has the place 0
def Def.check(r: Found, uses: Array<U32>, +self: U32, steps: U32) -> Mark:
  match r:
    case Found{s, S.Def{i, ty, v, f}}:
      Def.mark(Bool.and(U32.is_eq(i, self), Bool.not(U32.is_zero(self))), St.begin(s, U32.is_eq(U32.and(f, 1), 1), steps), uses, self, ty, v)

# n: the terms that there are. left: the steps. reads: how many reads the log has
type Used is Type:
  Used{s: S.St, n: U32, left: U32, reads: U32}

def St.used(s: S.St) -> Used:
  match s:
    case S.St{rows, +left, S.Stay{heads, mask, weak, +n, g, new, S.World{book, bm, defs, same, seen, log, +logged, turn, mark, wtop, wera, open}}}:
      Used{
        S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}}}, n, left, logged}

type Tell is Type:
  Tell{b: U32, c: Core}

def Core.tell(u: Used, b: U32, ns: R.Names, order: Array<U32>, count: U32, bad: Bool, uses: Array<U32>, room: U32, known: Kn.Known, +whole: Bool, steps: U32, most: U32, reads: U32, +all: U32) -> Tell:
  match u:
    case Used{s, n, +left, logged}:
      Tell{
        Bool.pick(U32, Bool.or(U32.is_zero(left), Bool.not(whole)), 63, b),
        Core{R.Reader{s, ns, Nil{}, order, count, bad}, uses, room, known, whole, U32.add(steps, U32.sub(all, left)), U32.max(most, n), U32.add(reads, logged)}}

def Core.marked(m: Mark, ns: R.Names, order: Array<U32>, count: U32, bad: Bool, room: U32, known: Kn.Known, whole: Bool, steps: U32, most: U32, reads: U32, all: U32) -> Tell:
  match m:
    case Mark{s, uses, b}:
      Core.tell(St.used(s), b, ns, order, count, bad, uses, room, known, whole, steps, most, reads, all)

# a def may take 2^23 steps, and no more than there is room for terms: each new term is one
def Core.limit(room: U32, n: U32) -> U32:
  U32.min(8388608, U32.sub(room, n))

# j: how many defs were read before this one
def Core.one.at(r: Array<U32> & U32, s: S.St, ns: R.Names, count: U32, bad: Bool, uses: Array<U32>, +room: U32, known: Kn.Known, whole: Bool, steps: U32, most: U32, reads: U32, j: U32, +mark: U32) -> Tell:
  (order, k) = r
  +all = Core.limit(room, mark)
  Core.marked(Def.check(Def.of(s, k), uses, U32.sub(R.DEFS(), j), all), ns, order, count, bad, room, known, whole, steps, most, reads, all)

def St.marked(r: S.World & U32, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32) -> S.St & U32:
  (w, mark) = r
  (S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, mark)

# the number of the first term that is not of the book
def St.mark(s: S.St) -> S.St & U32:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      St.marked(S.World.mark(w), rows, heads, mask, weak, n, g, new, left)

def Core.one.mark(r: S.St & U32, ns: R.Names, order: Array<U32>, +count: U32, bad: Bool, uses: Array<U32>, room: U32, known: Kn.Known, +whole: Bool, steps: U32, most: U32, reads: U32, +j: U32) -> Tell:
  (s, mark) = r
  Core.one.at(Array.get(U32, order, j), s, ns, count, bad, uses, room, known, whole, steps, most, reads, j, mark)

# the check of the def at the index i: the last def was read first
def Core.one(c: Core, i: U32) -> Tell:
  match c:
    case Core{R.Reader{s, ns, _, order, +count, bad}, uses, room, known, whole, steps, most, reads}:
      Core.one.mark(St.mark(s), ns, order, count, bad, uses, room, known, whole, steps, most, reads, U32.sub(U32.sub(count, 1), i))

# the core that a session begins with: it takes no book before the command I
def Core.first() -> Core:
  Core{
    R.Reader{
      S.St{Array.new(S.Row, 0n, S.Row{0, 0, 0, 0, 0}), 0, S.Stay{Array.new(S.Head, 0n, S.Head{0, 0}), 0, Array.new(S.Weak, 0n, S.Weak{0, 0, 0}), 1, 1, 0, S.World{
          Array.new(S.Head, 0n, S.Head{0, 0}), 0, Array.new(S.Def, 0n, S.Def{0, 0, 0, 0}), Array.new(S.Same, 0n, S.Same{0, 0, 0, 0}),
          Array.new(U32, 0n, 0), Array.new(U32, 0n, 0), 0, 0, 0, 0, 0, False{}}}},
      R.Names{Array.new(R.Letter, 0n, R.Letter{0, 0, 0}), Array.new(U32, 0n, 0), 0, 0, 0, Array.new(U32, 0n, 0), 0, 0},
      Nil{}, Array.new(U32, 0n, 0), 0, True{}},
    Array.new(U32, 0n, 0), 0, Kn.Known{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}, False{}, 0, 0, 0}

def Reply.put(t: Tell, r: List<&2, Word(8n)>) -> Reply:
  match t:
    case Tell{b, c}:
      Reply{Con{Sd.Byte.from_u32(b), r}, c}

# n defs from the place i on, the last one first
def Core.check(n: Nat, +i: U32, r: Reply) -> Reply:
  match n r:
    case 0n r:
      r
    case 1n++p Reply{bs, c}:
      Core.check(p, i, Reply.put(Core.one(c, U32.add(i, U32.from_nat(p))), bs))

# Commands
# --------

def Bytes.four(+x: U32, rest: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  Con{
    Sd.Byte.from_u32(U32.shrn(x, 24n)),
    Con{
      Sd.Byte.from_u32(U32.shrn(x, 16n)),
      Con{Sd.Byte.from_u32(U32.shrn(x, 8n)), Con{Sd.Byte.from_u32(x), rest}}}}

type Num is Type:
  Num{x: U32, rest: List<&2, Word(8n)>}

def Num.next(bs: List<&2, Word(8n)>) -> Num:
  match bs:
    case Con{a, Con{b, Con{c, Con{d, rest}}}}:
      Num{
        U32.or(
          U32.or(U32.shln(Sd.Byte.to_u32(a), 24n), U32.shln(Sd.Byte.to_u32(b), 16n)),
          U32.or(U32.shln(Sd.Byte.to_u32(c), 8n), Sd.Byte.to_u32(d))),
        rest}
    case _:
      Num{0, Nil{}}

def Core.read(r: R.Reader, uses: Array<U32>, room: U32, known: Kn.Known) -> Reply:
  match r:
    case R.Reader{s, ns, st, order, +count, +bad}:
      Reply{
        Con{Sd.Byte.from_u32(Bool.pick(U32, bad, 63, 79)), Bytes.four(count, Nil{})},
        Core{R.Reader{s, ns, st, order, count, bad}, uses, room, known, False{}, 0, 0, 0}}

# whether the check of the defs has begun
def Core.is_whole(c: Core) -> Core & Bool:
  match c:
    case Core{r, uses, room, known, +whole, steps, most, reads}:
      (Core{r, uses, room, known, whole, steps, most, reads}, whole)

# the steps for more of the book: as many as there is room for terms. A term that is there already takes a step
# too, and a book has each of its terms many times. When no step was left, none comes back
def St.refill(s: S.St, room: U32) -> S.St:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, +n, g, new, w}}:
      S.St{rows, Bool.pick(U32, U32.is_zero(left), 0, U32.sub(room, n)), S.Stay{heads, mask, weak, n, g, new, w}}

def Reader.refill(r: R.Reader, room: U32) -> R.Reader:
  match r:
    case R.Reader{s, ns, st, order, count, bad}:
      R.Reader{St.refill(s, room), ns, st, order, count, bad}

# more bytes of the book. None may come when a def was checked: then no answer is certain any more
def Core.text(c: Core, bs: List<&2, Word(8n)>) -> Reply:
  match c:
    case Core{r, uses, +room, known, False{}, _, _, _}:
      Core.read(R.Reader.bytes(bs, Reader.refill(r, room)), uses, room, known)
    case Core{R.Reader{s, ns, _, order, count, _}, uses, room, known, True{}, _, _, _}:
      Core.read(R.Reader.no(s, ns, order, count), uses, room, known)

# the stack has the defs, and nothing else
def Stack.is_whole(st: List<&2, U32>) -> Bool:
  match st:
    case Con{_, Nil{}}:
      True{}
    case _:
      False{}

def Names.fit(ns: R.Names) -> R.Names & Bool:
  match ns:
    case R.Names{rows, heads, mask, count, +room, dense, used, most}:
      (R.Names{rows, heads, mask, count, room, dense, used, most}, Bool.not(U32.is_zero(room)))

def St.known(s: S.St, k: Kn.Known) -> S.St:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, Kn.World.rules(w, k)}}

# no more bytes may come (bad): the stack is gone, and the rows after the mark are those of a check
def Core.frozen(r: S.St & U32, fit: R.Names & Bool, st: List<&2, U32>, order: Array<U32>, count: U32, bad: Bool, uses: Array<U32>, room: U32, +known: Kn.Known) -> Core:
  (s, left) = r
  (ns, fits) = fit
  Core{
    R.Reader{St.freeze(St.known(s, known)), ns, Nil{}, order, count, True{}}, uses, room, known,
    Bool.and(Bool.and(Bool.not(bad), fits), Bool.and(Bool.not(U32.is_zero(left)), Stack.is_whole(st))), 0, 0, 0}

def Core.freeze.if(whole: Bool, c: Core) -> Core:
  match whole c:
    case True{} Core{r, uses, room, known, whole, _, _, _}:
      Core{r, uses, room, known, whole, 0, 0, 0}
    case False{} Core{R.Reader{s, ns, st, order, count, bad}, uses, room, known, _, _, _, _}:
      Core.frozen(S.St.left(s), Names.fit(ns), st, order, count, bad, uses, room, known)

def Core.freeze.at(r: Core & Bool) -> Core:
  (c, whole) = r
  Core.freeze.if(whole, c)

def Core.freeze(c: Core) -> Core:
  Core.freeze.at(Core.is_whole(c))

def Reply.stats(r: List<&2, Word(8n)>, c: Core) -> Reply:
  match c:
    case Core{r2, uses, room, known, whole, +steps, +most, +reads}:
      Reply{Bytes.four(steps, Bytes.four(most, Bytes.four(reads, r))), Core{r2, uses, room, known, whole, steps, most, reads}}

def Reply.end(r: Reply) -> Reply:
  match r:
    case Reply{bs, c}:
      Reply.stats(bs, c)

def World.era.next(one: Bool, w: S.World) -> S.World:
  match one:
    case True{}:
      S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open} = w
      S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, U32.inc(era), open}
    case False{}:
      w

# A check of one def alone has a new era of facts (eval.bend, Facts): what R says that it read is all that it rests on.
# The defs of one check of many share the facts of their era
def Core.era(one: Bool, c: Core) -> Core:
  match c:
    case Core{R.Reader{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, ns, st, order, count, bad}, uses, room, known, whole, steps, most, reads}:
      Core{R.Reader{S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, World.era.next(one, w)}}, ns, st, order, count, bad}, uses, room, known, whole, steps, most, reads}

def Core.ask.count(c: Core, from: U32, r: Num) -> Reply:
  match r:
    case Num{+n, _}:
      Reply.end(Core.check(U32.to_nat(n), from, Reply{Nil{}, Core.era(U32.is_eq(n, 1), Core.freeze(c))}))

def Core.ask(c: Core, r: Num) -> Reply:
  match r:
    case Num{from, rest}:
      Core.ask.count(c, from, Num.next(rest))

# What the last check read
# ------------------------

type Reads is Type:
  Reads{log: Array<U32>, defs: Array<S.Def>, r: List<&2, Word(8n)>}

# Twice the index of the def, and 1 more when its body was read. 2 ^ 31 more when the check asked for the body, and the
# def is opaque. key: the number of a name, and whether its body was asked for. open: the check unfolded opaque defs too
def Read.of(+key: U32, x: S.Def, +count: U32, open: Bool) -> U32:
  match x:
    case S.Def{+i, _, _, f}:
      Bool.pick(U32, U32.is_zero(i), 4294967295,
        U32.or(
          U32.shln(U32.sub(U32.sub(count, 1), U32.sub(R.DEFS(), i)), 1n),
          Bool.pick(U32, Bool.or(open, U32.is_zero(U32.and(f, 1))), U32.and(key, 1), U32.shln(U32.and(key, 1), 31n))))

def Reads.def(r: Array<S.Def> & S.Def, log: Array<U32>, key: U32, count: U32, open: Bool, rest: List<&2, Word(8n)>) -> Reads:
  (defs, x) = r
  Reads{log, defs, Bytes.four(Read.of(key, x, count, open), rest)}

def Reads.key(r: Array<U32> & U32, defs: Array<S.Def>, count: U32, open: Bool, rest: List<&2, Word(8n)>) -> Reads:
  (log, +key) = r
  Reads.def(Array.get(S.Def, defs, U32.shrn(key, 1n)), log, key, count, open, rest)

# the first n reads before the bytes of r
def Reads.add(n: Nat, +count: U32, +open: Bool, r: Reads) -> Reads:
  match n r:
    case 0n r:
      r
    case 1n++p Reads{log, defs, rest}:
      Reads.add(p, count, open, Reads.key(Array.get(U32, log, U32.from_nat(p)), defs, count, open, rest))

def World.reads.end(r: Reads, book: Array<S.Head>, bm: U32, same: Array<S.Same>, seen: Array<U32>, logged: U32, turn: U32, mark: U32, top: U32, era: U32, open: Bool) -> S.World & List<&2, Word(8n)>:
  match r:
    case Reads{log, defs, bs}:
      (S.World{book, bm, defs, same, seen, log, logged, turn, mark, top, era, open}, bs)

# the reads of the last check, as the reply to R says them
def World.reads(w: S.World, +count: U32) -> S.World & List<&2, Word(8n)>:
  match w:
    case S.World{book, bm, defs, same, seen, log, +logged, turn, mark, top, era, +open}:
      World.reads.end(Reads.add(U32.to_nat(logged), count, open, Reads{log, defs, Nil{}}), book, bm, same, seen, logged, turn, mark, top, era, open)

def St.reads.end(r: S.World & List<&2, Word(8n)>, rows: Array<S.Row>, left: U32, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32) -> S.St & List<&2, Word(8n)>:
  (w, bs) = r
  (S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}, bs)

def St.reads(s: S.St, +count: U32) -> S.St & List<&2, Word(8n)>:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      St.reads.end(World.reads(w, count), rows, left, heads, mask, weak, n, g, new)

def Core.reads.end(
  r: S.St & List<&2, Word(8n)>, ns: R.Names, st: List<&2, U32>, order: Array<U32>, count: U32, bad: Bool,
  uses: Array<U32>, room: U32, known: Kn.Known, whole: Bool, steps: U32, most: U32, reads: U32
) -> Reply:
  (s, bs) = r
  Reply{bs, Core{R.Reader{s, ns, st, order, count, bad}, uses, room, known, whole, steps, most, reads}}

def Core.reads(c: Core) -> Reply:
  match c:
    case Core{R.Reader{s, ns, st, order, +count, bad}, uses, room, known, whole, steps, most, reads}:
      Core.reads.end(St.reads(s, count), ns, st, order, count, bad, uses, room, known, whole, steps, most, reads)

# at most 24
def Size.of(+x: U32) -> Nat:
  U32.to_nat(U32.min(x, 24))

def Core.sized.letters(rows: U32, book: U32, names: U32, r: Num, c: Core) -> Reply:
  match r c:
    case Num{letters, _} Core{_, _, _, _, _, _, _, _}:
      Reply{Con{Sd.Byte.from_u32(79), Nil{}}, Core.new(Size.of(rows), Size.of(book), Size.of(names), Size.of(letters))}

def Core.sized.names(rows: U32, book: U32, r: Num, c: Core) -> Reply:
  match r:
    case Num{names, rest}:
      Core.sized.letters(rows, book, names, Num.next(rest), c)

def Core.sized.book(rows: U32, r: Num, c: Core) -> Reply:
  match r:
    case Num{book, rest}:
      # not the size of the small finder, which grows
      Core.sized.names(rows, U32.max(book, 13), Num.next(rest), c)

def Core.sized(rows: Num, c: Core) -> Reply:
  match rows:
    case Num{r, rest}:
      Core.sized.book(r, Num.next(rest), c)

# way: the command
def Core.go(way: Nat, bs: List<&2, Word(8n)>, c: Core) -> Reply:
  match way:
    case 0n:
      Core.sized(Num.next(bs), c)
    case 1n:
      Core.text(c, bs)
    case 2n:
      Core.ask(c, Num.next(bs))
    case 3n:
      Core.reads(c)
    case _:
      Reply{Nil{}, c}

# the reply to a command
def Core.run(i: List<&2, Word(8n)>, c: Core) -> Reply:
  match i:
    case Nil{}:
      Reply{Nil{}, c}
    case Con{b, bs}:
      +x = Sd.Byte.to_u32(b)
      Core.go(
        Bool.pick(
          Nat, U32.is_eq(x, 73), 0n,
          Bool.pick(Nat, U32.is_eq(x, 66), 1n, Bool.pick(Nat, U32.is_eq(x, 67), 2n, Bool.pick(Nat, U32.is_eq(x, 82), 3n, 4n)))),
        bs, c)
