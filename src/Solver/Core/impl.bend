import Base
import ../../Shared/shared.bend as Sd
import ./store.bend as S
import ./eval.bend as E
import ./conv.bend as C
import ./check.bend as Ch
import ./live.bend as L
import ./parse.bend as P

# Core
# ====
#
# The book in the store, and the check of each def. The host sends commands. One is a letter and its
# bytes; a number has four bytes, the first one the highest:
#
#   I rows book names   a new book. The numbers say how many terms it may have with those that the check
#                       of one def makes, how many heads the finder has, and how many names: each one is a
#                       power of two, and here its exponent
#   T text              more defs of the book: whole ones, as `bend -o` writes them
#   C from count        checks count defs from the index from on. The reply has the steps that all took,
#                       the most terms that there were, how many types and bodies of defs they read, and
#                       then a byte for each def
#
# The byte of a def: 1 its check holds, T its type is no type, V its body has not the type, L the live
# check does not hold, N an earlier def has its name, and ? the steps ran out.

# Types
# -----

# order: the names of the defs. count: how many there are. room: how many terms the
# store has place for. steps, most and reads: what the last C took
type Core is Type:
  Core{ns: P.Names, s: S.St, uses: Array<U32>, order: Array<U32>, count: U32, room: U32, bad: Bool, steps: U32, most: U32, reads: U32}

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

def Named.names(r: P.Named) -> P.Names:
  match r:
    case P.Named{ns, _}:
      ns

def Known.bytes(w: P.Word3) -> P.Bytes:
  match w:
    case P.Word3{d, e, f}:
      P.Bytes{0, 0, 0, 0, d, e, f, 0}

# the names from the number i on that the rules know: n of them
def Names.known(n: Nat, i: Nat, ns: P.Names) -> P.Names:
  match n i:
    case 0n _:
      ns
    case 1n+p +i:
      Names.known(p, 1n+i, Named.names(P.Name.of(ns, Known.bytes(P.Known.of(i)))))

def Names.new(+d: Nat) -> P.Names:
  Names.known(
    12n, 1n,
    P.Names{
      Array.new(P.Bytes, d, P.Bytes{0, 0, 0, 0, 0, 0, 0, 0}), Array.new(U32, 18n, 0), 1, Array.new(U32, 19n, 0)})

# the finder of the book is the one that St has while the book is read
def St.new(rows: Nat, +book: Nat, +names: Nat) -> S.St:
  S.St{
    Array.new(S.Row, rows, S.Row{0, 0, 0, 0, 0}), Array.new(S.Head, book, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1),
    Array.new(S.Weak, 20n, S.Weak{0, 0, 0}), 1, 1, 0, 4294967295,
    S.World{
      Array.new(S.Head, 20n, S.Head{0, 0}), U32.sub(U32.shln(1, book), 1), Array.new(S.Def, names, S.Def{0, 0, 0, 0}),
      Array.new(S.Same, 16n, S.Same{0, 0, 0, 0}), Array.new(U32, 1n+names, 0), Array.new(U32, 1n+names, 0),
      0, 0, 0, False{}}}

def Core.start(r: S.St & U32, room: U32, +names: Nat) -> Core:
  (s, _) = r
  Core{Names.new(names), s, Array.new(U32, 18n, 0), Array.new(U32, names, 0), 0, room, False{}, 0, 0, 0}

def Core.new(+rows: Nat, +book: Nat, +names: Nat) -> Core:
  Core.start(St.first(St.new(rows, book, names)), U32.shln(1, rows), names)

# The defs of a text
# ------------------

# i: the place of the def that is next
type Defs is Type:
  Defs{p: P.Src, order: Array<U32>, i: U32, end: Bool}

type Head is Type:
  Head{p: P.Src, k: U32, opaque: Bool}

def Head.after(r: P.Got) -> Head:
  match r:
    case P.Got{p, k}:
      Head{p, k, True{}}

def Head.is(r: P.Is) -> Head:
  match r:
    # the def has the name opaque
    case P.Is{p, True{}}:
      Head{p, 12, False{}}
    case P.Is{p, False{}}:
      Head.after(P.Name.next(p))

def World.put(w: S.World, +k: U32, x: S.Def, first: Bool) -> S.World:
  match w first:
    case w False{}:
      w
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, open} True{}:
      S.World{book, bm, Array.set(S.Def, defs, k, x), same, seen, log, logged, turn, mark, open}

def Def.is_none(x: S.Def) -> Bool:
  match x:
    case S.Def{i, _, _, _}:
      U32.is_zero(i)

# the first def of a name is the one that calls find
def World.def.got(
  r: Array<S.Def> & S.Def, k: U32, x: S.Def,
  book: Array<S.Head>, bm: U32, same: Array<S.Same>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, open: Bool
) -> S.World:
  (defs, y) = r
  World.put(S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}, k, x, Def.is_none(y))

def World.def(w: S.World, +k: U32, x: S.Def) -> S.World:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}:
      World.def.got(Array.get(S.Def, defs, k), k, x, book, bm, same, seen, log, logged, turn, mark, open)

def St.def(s: S.St, k: U32, x: S.Def) -> S.St:
  match s:
    case S.St{rows, heads, mask, weak, n, g, new, left, w}:
      S.St{rows, heads, mask, weak, n, g, new, left, World.def(w, k, x)}

# twice the number of the fast rule of the name k, and 1 for an opaque def
def Def.flags(+k: U32, opaque: Bool) -> U32:
  U32.or(Bool.pick(U32, U32.is_lt(U32.sub(k, 7), 5), U32.shl(U32.sub(k, 6)), 0), Bool.pick(U32, opaque, 1, 0))

def Defs.put(p: P.Src, order: Array<U32>, +i: U32, +k: U32, opaque: Bool, ty: U32, v: U32) -> Defs:
  match p:
    case P.Src{s, bs, c, bad, ns}:
      Defs{
        P.Src{St.def(s, k, S.Def{U32.inc(i), ty, v, Def.flags(k, opaque)}), bs, c, bad, ns},
        Array.set(U32, order, i, k), U32.inc(i), False{}}

def Defs.body(r: P.Got, order: Array<U32>, i: U32, k: U32, opaque: Bool, ty: U32) -> Defs:
  match r:
    case P.Got{p, v}:
      Defs.put(p, order, i, k, opaque, ty, v)

def Defs.type(r: P.Got, order: Array<U32>, i: U32, k: U32, opaque: Bool) -> Defs:
  match r:
    case P.Got{p, ty}:
      Defs.body(P.Term.next(P.Src.eat(p, 61)), order, i, k, opaque, ty)

def Defs.head(h: Head, order: Array<U32>, i: U32) -> Defs:
  match h:
    case Head{p, k, opaque}:
      Defs.type(P.Term.next(P.Src.eat(p, 58)), order, i, k, opaque)

def Head.if(is_opaque: Bool, p: P.Src, k: U32) -> Head:
  match is_opaque:
    case True{}:
      Head.is(P.Is.look(p, 58))
    case False{}:
      Head{p, k, False{}}

def Head.of(r: P.Got) -> Head:
  match r:
    case P.Got{p, +k}:
      Head.if(U32.is_eq(k, 12), p, k)

def Defs.if(end: Bool, p: P.Src, order: Array<U32>, i: U32) -> Defs:
  match end:
    case True{}:
      Defs{p, order, i, True{}}
    case False{}:
      Defs.head(Head.of(P.Name.at(p)), order, i)

def Defs.next(p: P.Src, order: Array<U32>, i: U32) -> Defs:
  match p:
    case P.Src{s, bs, +c, bad, ns}:
      Defs.if(U32.is_zero(c), P.Src{s, bs, c, bad, ns}, order, i)

def Defs.go(n: Nat, d: Defs) -> Defs:
  match n d:
    case 0n d:
      d
    case 1n+_ Defs{p, order, i, True{}}:
      Defs{p, order, i, True{}}
    case 1n+n Defs{p, order, i, False{}}:
      Defs.go(n, Defs.next(P.Src.skip(p), order, i))

# The check of a def
# ------------------

# after the last text the finder that was filled is the one of the book, and the other one is for the
# terms of a check
def World.freeze(w: S.World, book: Array<S.Head>, mark: U32) -> S.World & Array<S.Head>:
  match w:
    case S.World{near, bm, defs, same, seen, log, logged, turn, _, open}:
      (S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}, near)

def St.frozen(r: S.World & Array<S.Head>, rows: Array<S.Row>, weak: Array<S.Weak>, n: U32) -> S.St:
  (w, heads) = r
  S.St{rows, heads, S.Mask.small(), weak, n, 2, 2147483648, 0, w}

def St.freeze.if(new: U32, zero: Bool, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, +n: U32, g: U32, left: U32, w: S.World) -> S.St:
  match zero:
    case True{}:
      St.frozen(World.freeze(w, heads, n), rows, weak, n)
    case False{}:
      S.St{rows, heads, mask, weak, n, g, new, left, w}

def St.freeze(s: S.St) -> S.St:
  match s:
    case S.St{rows, heads, mask, weak, n, g, +new, left, w}:
      St.freeze.if(new, U32.is_zero(new), rows, heads, mask, weak, n, g, left, w)

# the world for the check of the next def, and where its terms begin
def World.begin(w: S.World, open: Bool) -> S.World & U32:
  match w:
    case S.World{book, bm, defs, same, seen, log, _, turn, +mark, _}:
      (S.World{book, bm, defs, same, seen, log, 0, U32.inc(turn), mark, open}, mark)

def St.begun(r: S.World & U32, rows: Array<S.Row>, heads: Array<S.Head>, weak: Array<S.Weak>, g: U32, left: U32) -> S.St:
  (w, mark) = r
  S.St{rows, heads, S.Mask.small(), weak, mark, g, 2147483648, left, w}

# the store for the check of the next def, with the steps left: a new even stamp forgets all
def St.begin(s: S.St, open: Bool, left: U32) -> S.St:
  match s:
    case S.St{rows, heads, _, weak, _, g, _, _, w}:
      St.begun(World.begin(w, open), rows, heads, weak, U32.and(U32.add(g, 2), 4294967294), left)

type Found is Type:
  Found{s: S.St, x: S.Def}

def Def.got(
  r: Array<S.Def> & S.Def,
  book: Array<S.Head>, bm: U32, same: Array<S.Same>, seen: Array<U32>, log: Array<U32>, logged: U32, turn: U32, mark: U32, open: Bool,
  rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32
) -> Found:
  (defs, x) = r
  Found{
    S.St{rows, heads, mask, weak, n, g, new, left, S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}, x}

def Def.world(
  w: S.World, k: U32,
  rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32
) -> Found:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}:
      Def.got(
        Array.get(S.Def, defs, k), book, bm, same, seen, log, logged, turn, mark, open, rows, heads, mask, weak, n, g, new, left)

def Def.of(s: S.St, k: U32) -> Found:
  match s:
    case S.St{rows, heads, mask, weak, n, g, new, left, w}:
      Def.world(w, k, rows, heads, mask, weak, n, g, new, left)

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

# the def of the place self - 1, with at most so many steps
def Def.check(r: Found, uses: Array<U32>, +self: U32, steps: U32) -> Mark:
  match r:
    case Found{s, S.Def{i, ty, v, f}}:
      Def.mark(U32.is_eq(i, self), St.begin(s, U32.is_eq(U32.and(f, 1), 1), steps), uses, self, ty, v)

# n: the terms that there are. left: the steps. reads: how many reads the log has
type Used is Type:
  Used{s: S.St, n: U32, left: U32, reads: U32}

def St.used(s: S.St) -> Used:
  match s:
    case S.St{rows, heads, mask, weak, +n, g, new, +left, S.World{book, bm, defs, same, seen, log, +logged, turn, mark, open}}:
      Used{
        S.St{rows, heads, mask, weak, n, g, new, left, S.World{book, bm, defs, same, seen, log, logged, turn, mark, open}}, n, left, logged}

type Tell is Type:
  Tell{b: U32, c: Core}

def Core.tell(u: Used, b: U32, ns: P.Names, uses: Array<U32>, order: Array<U32>, count: U32, room: U32, bad: Bool, steps: U32, most: U32, reads: U32, +all: U32) -> Tell:
  match u:
    case Used{s, n, +left, logged}:
      Tell{
        Bool.pick(U32, U32.is_zero(left), 63, b),
        Core{ns, s, uses, order, count, room, bad, U32.add(steps, U32.sub(all, left)), U32.max(most, n), U32.add(reads, logged)}}

def Core.marked(m: Mark, ns: P.Names, order: Array<U32>, count: U32, room: U32, bad: Bool, steps: U32, most: U32, reads: U32, all: U32) -> Tell:
  match m:
    case Mark{s, uses, b}:
      Core.tell(St.used(s), b, ns, uses, order, count, room, bad, steps, most, reads, all)

# a def may take 2^23 steps, and no more than there is room for terms: each new term is one
def Core.limit(room: U32, n: U32) -> U32:
  U32.min(8388608, U32.sub(room, n))

def Core.one.at(r: Array<U32> & U32, ns: P.Names, s: S.St, uses: Array<U32>, count: U32, +room: U32, bad: Bool, steps: U32, most: U32, reads: U32, i: U32, +mark: U32) -> Tell:
  (order, k) = r
  +all = Core.limit(room, mark)
  Core.marked(Def.check(Def.of(s, k), uses, U32.inc(i), all), ns, order, count, room, bad, steps, most, reads, all)

def St.marked(r: S.World & U32, rows: Array<S.Row>, heads: Array<S.Head>, mask: U32, weak: Array<S.Weak>, n: U32, g: U32, new: U32, left: U32) -> S.St & U32:
  (w, mark) = r
  (S.St{rows, heads, mask, weak, n, g, new, left, w}, mark)

# the number of the first term that is not of the book
def St.mark(s: S.St) -> S.St & U32:
  match s:
    case S.St{rows, heads, mask, weak, n, g, new, left, w}:
      St.marked(S.World.mark(w), rows, heads, mask, weak, n, g, new, left)

def Core.one.mark(r: S.St & U32, ns: P.Names, uses: Array<U32>, order: Array<U32>, count: U32, room: U32, bad: Bool, steps: U32, most: U32, reads: U32, +i: U32) -> Tell:
  (s, mark) = r
  Core.one.at(Array.get(U32, order, i), ns, s, uses, count, room, bad, steps, most, reads, i, mark)

# the check of the def at the place i
def Core.one(c: Core, i: U32) -> Tell:
  match c:
    case Core{ns, s, uses, order, count, room, bad, steps, most, reads}:
      Core.one.mark(St.mark(s), ns, uses, order, count, room, bad, steps, most, reads, i)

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

def Core.read(d: Defs, uses: Array<U32>, room: U32, steps: U32, most: U32, reads: U32) -> Reply:
  match d:
    case Defs{P.Src{s, _, _, +bad, ns}, order, +i, _}:
      Reply{
        Con{Sd.Byte.from_u32(Bool.pick(U32, bad, 63, 79)), Bytes.four(i, Nil{})},
        Core{ns, s, uses, order, i, room, bad, steps, most, reads}}

def Core.text(c: Core, bs: List<&2, Word(8n)>) -> Reply:
  match c:
    case Core{ns, s, uses, order, count, room, bad, steps, most, reads}:
      Core.read(Defs.go(S.STEPS(), Defs{P.Src.new(s, bs, bad, ns), order, count, False{}}), uses, room, steps, most, reads)

def Core.freeze(c: Core) -> Core:
  match c:
    case Core{ns, s, uses, order, count, room, bad, _, _, _}:
      Core{ns, St.freeze(s), uses, order, count, room, bad, 0, 0, 0}

def Reply.stats(r: List<&2, Word(8n)>, c: Core) -> Reply:
  match c:
    case Core{ns, s, uses, order, count, room, bad, +steps, +most, +reads}:
      Reply{Bytes.four(steps, Bytes.four(most, Bytes.four(reads, r))), Core{ns, s, uses, order, count, room, bad, steps, most, reads}}

def Reply.end(r: Reply) -> Reply:
  match r:
    case Reply{bs, c}:
      Reply.stats(bs, c)

def Core.ask.count(c: Core, from: U32, r: Num) -> Reply:
  match r:
    case Num{n, _}:
      Reply.end(Core.check(U32.to_nat(n), from, Reply{Nil{}, Core.freeze(c)}))

def Core.ask(c: Core, r: Num) -> Reply:
  match r:
    case Num{from, rest}:
      Core.ask.count(c, from, Num.next(rest))

def Core.sized.names(rows: U32, book: U32, r: Num, c: Core) -> Reply:
  match r c:
    case Num{names, _} Core{_, _, _, _, _, _, _, _, _, _}:
      Reply{Con{Sd.Byte.from_u32(79), Nil{}}, Core.new(U32.to_nat(rows), U32.to_nat(book), U32.to_nat(names))}

def Core.sized.book(rows: U32, r: Num, c: Core) -> Reply:
  match r:
    case Num{book, rest}:
      Core.sized.names(rows, book, Num.next(rest), c)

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
        Bool.pick(Nat, U32.is_eq(x, 73), 0n, Bool.pick(Nat, U32.is_eq(x, 84), 1n, Bool.pick(Nat, U32.is_eq(x, 67), 2n, 3n))), bs, c)
