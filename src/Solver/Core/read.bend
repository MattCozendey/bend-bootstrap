import Base
import ../../Shared/shared.bend as Sd
import ./store.bend as S

# Read
# ====
#
# The book in the store, from the bytes that the compiler takes too (Bk.Book.read of ../../Book/impl.bend):
# tokens of two bytes, a tag and an argument, in postfix order. The stack holds numbers: of a quantity, a
# natural, a name, a list of labels, a flag or a term. A def is its four numbers there, until it is put
# before the defs that are read. So the last def of the book comes first, and its place is the highest.

# Types
# -----

# the name with the byte b before the name prev, and the row before it in its chain of the finder
type Letter is Data:
  Letter{b: U32, prev: U32, next: U32}

# Each name is once in the rows: 0 is the empty one. Those that a term or a def has are numbered again,
# from 1 on, so that the defs lie close
type Names is Type:
  Names{rows: Array<Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, dense: Array<U32>, used: U32, most: U32}

type Named is Type:
  Named{ns: Names, k: U32}

# order: the names of the defs that are read, count of them. bad: the bytes are no book that fits
type Reader is Type:
  Reader{s: S.St, ns: Names, st: List<&2, U32>, order: Array<U32>, count: U32, bad: Bool}

# Names
# -----

def Letter.hash(b: U32, prev: U32) -> U32:
  +x = U32.mul(U32.add(U32.mul(prev, 2654435769), b), 2246822507)
  U32.xor(x, U32.shrn(x, 15n))

type Seek is Type:
  Seek{rows: Array<Letter>, i: U32, end: Bool}

def Seek.at(r: Array<Letter> & Letter, i: U32, b: U32, prev: U32) -> Seek:
  (rows, x) = r
  Letter{b2, prev2, +next} = x
  +hit = U32.is_zero(U32.or(U32.xor(b, b2), U32.xor(prev, prev2)))
  Seek{rows, Bool.pick(U32, hit, i, next), Bool.or(hit, U32.is_zero(next))}

# the row of the chain from i on with these parts, or 0
def Seek.go(n: Nat, w: Seek, +b: U32, +prev: U32) -> Seek:
  match n w:
    case 0n Seek{rows, _, _}:
      Seek{rows, 0, True{}}
    case 1n+_ Seek{rows, i, True{}}:
      Seek{rows, i, True{}}
    case 1n+p Seek{rows, +i, False{}}:
      Seek.go(p, Seek.at(Array.get(Letter, rows, i), i, b, prev), b, prev)

# way: 0 the name is there, 1 it is new, 2 there is no room
def Name.put(way: Nat, i: U32, rows: Array<Letter>, heads: Array<U32>, mask: U32, +count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, h: U32, first: U32, b: U32, prev: U32) -> Named:
  match way:
    case 0n:
      Named{Names{rows, heads, mask, count, room, dense, used, most}, i}
    case 1n:
      Named{
        Names{Array.set(Letter, rows, count, Letter{b, prev, first}), Array.set(U32, heads, h, count), mask, U32.inc(count), room, dense, used, most},
        count}
    case _:
      Named{Names{rows, heads, mask, count, 0, dense, used, most}, 0}

def Name.found(w: Seek, heads: Array<U32>, mask: U32, +count: U32, +room: U32, dense: Array<U32>, used: U32, most: U32, h: U32, first: U32, b: U32, prev: U32) -> Named:
  match w:
    case Seek{rows, +i, _}:
      Name.put(
        Bool.pick(Nat, U32.is_zero(i), Bool.pick(Nat, U32.is_lt(count, room), 1n, 2n), 0n),
        i, rows, heads, mask, count, room, dense, used, most, h, first, b, prev)

def Name.first(r: Array<U32> & U32, rows: Array<Letter>, mask: U32, count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, h: U32, +b: U32, +prev: U32) -> Named:
  (heads, +first) = r
  Name.found(Seek.go(S.Steps.of(first), Seek{rows, first, U32.is_zero(first)}, b, prev), heads, mask, count, room, dense, used, most, h, first, b, prev)

# the name with the byte b before the name prev, by the finder
def Name.look(rows: Array<Letter>, heads: Array<U32>, +mask: U32, count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, +b: U32, +prev: U32) -> Named:
  +h = U32.and(Letter.hash(b, prev), mask)
  Name.first(Array.get(U32, heads, h), rows, mask, count, room, dense, used, most, h, b, prev)

def Name.guessed(hit: Bool, rows: Array<Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, b: U32, prev: U32, i: U32) -> Named:
  match hit:
    case True{}:
      Named{Names{rows, heads, mask, count, room, dense, used, most}, i}
    case False{}:
      Name.look(rows, heads, mask, count, room, dense, used, most, b, prev)

def Name.guess(r: Array<Letter> & Letter, heads: Array<U32>, mask: U32, +count: U32, room: U32, dense: Array<U32>, used: U32, most: U32, +b: U32, +prev: U32, +i: U32) -> Named:
  (rows, x) = r
  Letter{b2, prev2, _} = x
  Name.guessed(
    Bool.and(U32.is_lt(i, count), U32.is_zero(U32.or(U32.xor(b, b2), U32.xor(prev, prev2)))), rows, heads, mask, count, room, dense, used, most, b, prev, i)

# the name with the byte b before the name prev. Most often it is the row after prev, where the first
# such name went, and that row is close: the finder reads two places that are far from each other
def Name.byte(ns: Names, b: U32, +prev: U32) -> Named:
  match ns:
    case Names{rows, heads, mask, count, room, dense, used, most}:
      +i = U32.inc(prev)
      Name.guess(Array.get(Letter, rows, i), heads, mask, count, room, dense, used, most, b, prev, i)

# way: 0 the name k has a number, 1 it gets the next one, 2 there is no room
def Name.number(way: Nat, dense: Array<U32>, k: U32, x: U32, rows: Array<Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, +used: U32, most: U32) -> Named:
  match way:
    case 0n:
      Named{Names{rows, heads, mask, count, room, dense, used, most}, x}
    case 1n:
      Named{Names{rows, heads, mask, count, room, Array.set(U32, dense, k, used), U32.inc(used), most}, used}
    case _:
      Named{Names{rows, heads, mask, count, 0, dense, used, most}, 0}

def Name.numbered(r: Array<U32> & U32, k: U32, rows: Array<Letter>, heads: Array<U32>, mask: U32, count: U32, room: U32, +used: U32, +most: U32) -> Named:
  (dense, +x) = r
  Name.number(
    Bool.pick(Nat, U32.is_zero(x), Bool.pick(Nat, U32.is_lt(used, most), 1n, 2n), 0n), dense, k, x, rows, heads, mask, count, room, used, most)

# the number of the name k among those that terms and defs have
def Name.dense(ns: Names, +k: U32) -> Named:
  match ns:
    case Names{rows, heads, mask, count, room, dense, used, most}:
      Name.numbered(Array.get(U32, dense, k), k, rows, heads, mask, count, room, used, most)

# Terms
# -----

def Reader.no(s: S.St, ns: Names, order: Array<U32>, count: U32) -> Reader:
  Reader{s, ns, Nil{}, order, count, True{}}

def Reader.push(s: S.St, ns: Names, order: Array<U32>, count: U32, st: List<&2, U32>, x: U32) -> Reader:
  Reader{s, ns, Con{x, st}, order, count, False{}}

def Reader.made(r: S.St & U32, ns: Names, order: Array<U32>, count: U32, st: List<&2, U32>) -> Reader:
  (s, x) = r
  Reader.push(s, ns, order, count, st, x)

def Reader.named(r: Named, s: S.St, order: Array<U32>, count: U32, st: List<&2, U32>, k: U32) -> Reader:
  match r:
    case Named{ns, x}:
      Reader.push(s, ns, order, count, st, S.Ref.leaf(k, x))

# way: 0 a list of labels, 1 a λ-match
def Reader.with_name(way: Nat, r: Named, s: S.St, order: Array<U32>, count: U32, st: List<&2, U32>, a: U32, b: U32) -> Reader:
  match way r:
    case 0n Named{ns, x}:
      Reader.made(S.Mk(s, 24, 0, x, a, 0, 0), ns, order, count, st)
    case _ Named{ns, x}:
      Reader.made(S.Mk.mat(s, x, a, b), ns, order, count, st)

# the index i, which has less than 24 bits
def Reader.var(fits: Bool, s: S.St, ns: Names, order: Array<U32>, count: U32, st: List<&2, U32>, i: U32) -> Reader:
  match fits:
    case True{}:
      Reader.push(s, ns, order, count, st, S.Ref.var(i))
    case False{}:
      Reader.no(s, ns, order, count)

# the quantity, and whether the variable may be in the part b
def Bound.mask(+q: U32, b: U32) -> U32:
  Bool.pick(U32, S.Ref.is_closed(b), q, U32.or(q, 67108864))

# Defs
# ----

def DEFS() -> U32:
  16777215

def Def.put(w: S.World, +k: U32, x: S.Def) -> S.World:
  match w:
    case S.World{book, bm, defs, same, seen, log, logged, turn, mark, wtop, wera, open}:
      S.World{book, bm, Array.set(S.Def, defs, k, x), same, seen, log, logged, turn, mark, wtop, wera, open}

def Def.store(s: S.St, k: U32, x: S.Def) -> S.St:
  match s:
    case S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, w}}:
      S.St{rows, left, S.Stay{heads, mask, weak, n, g, new, Def.put(w, k, x)}}

# the def before those that are read. It is the first one of its name, so far
def Reader.def(r: Named, closed: Bool, s: S.St, order: Array<U32>, +count: U32, st: List<&2, U32>, o: U32, v: U32, ty: U32) -> Reader:
  match r closed:
    case Named{ns, +k} True{}:
      Reader.push(
        Def.store(s, k, S.Def{U32.sub(DEFS(), count), ty, v, o}), ns, Array.set(U32, order, count, k), U32.inc(count), st, 0)
    case Named{ns, _} False{}:
      Reader.no(s, ns, order, count)

# a def has no free variable, and its place is not 0
def Reader.closed(r: Named, closed: Bool, s: S.St, order: Array<U32>, +count: U32, st: List<&2, U32>, o: U32, v: U32, ty: U32) -> Reader:
  Reader.def(r, Bool.and(closed, U32.is_lt(count, DEFS())), s, order, count, st, o, v, ty)

def Stack.is_empty(st: List<&2, U32>) -> Bool:
  match st:
    case Nil{}:
      True{}
    case Con{_, _}:
      False{}

# the defs begin: nothing is before them
def Reader.defs(empty: Bool, s: S.St, ns: Names, order: Array<U32>, count: U32) -> Reader:
  match empty:
    case True{}:
      Reader{s, ns, [0], order, count, False{}}
    case False{}:
      Reader.no(s, ns, order, count)

# Tokens
# ------

# the token of the tag 16 + n
def Token.high(n: Nat, s: S.St, ns: Names, order: Array<U32>, count: U32, st: List<&2, U32>) -> Reader:
  match n st:
    # ann, let, typ, min
    case 0n Con{T, Con{x, rest}}:
      Reader.made(S.Mk.two(s, 5, 0, x, T, 0), ns, order, count, rest)
    case 1n Con{f, Con{v, Con{q, rest}}}:
      Reader.made(S.Mk.two(s, 6, q, v, f, 1), ns, order, count, rest)
    case 2n Con{q, rest}:
      Reader.made(S.Mk.one(s, 19, 0, q, 0), ns, order, count, rest)
    case 3n Con{b, Con{a, rest}}:
      Reader.made(S.Mk.two(s, 8, 0, a, b, 0), ns, order, count, rest)
    # all, lam, app, sig
    case 4n Con{+b, Con{a, Con{q, rest}}}:
      Reader.made(S.Mk.two(s, 17, Bound.mask(q, b), a, b, 1), ns, order, count, rest)
    case 5n Con{f, Con{q, rest}}:
      Reader.made(S.Mk.one(s, 9, q, f, 1), ns, order, count, rest)
    case 6n Con{x, Con{f, Con{q, rest}}}:
      Reader.made(S.Mk.app(s, q, f, x), ns, order, count, rest)
    case 7n Con{+b, Con{a, Con{q, rest}}}:
      Reader.made(S.Mk.two(s, 18, Bound.mask(q, b), a, b, 1), ns, order, count, rest)
    # tup, prj, enu, lab
    case 8n Con{b, Con{a, Con{q, rest}}}:
      Reader.made(S.Mk.tup(s, q, a, b), ns, order, count, rest)
    case 9n Con{h, rest}:
      Reader.made(S.Mk.one(s, 10, 0, h, 0), ns, order, count, rest)
    case 10n Con{ks, rest}:
      Reader.push(s, ns, order, count, rest, S.Labels.enum(ks))
    case 11n Con{k, rest}:
      Reader.named(Name.dense(ns, k), s, order, count, rest, 15)
    # mat, efq, eql, rfl, rwt
    case 12n Con{m, Con{h, Con{k, rest}}}:
      Reader.with_name(1n, Name.dense(ns, k), s, order, count, rest, h, m)
    case 13n rest:
      Reader.push(s, ns, order, count, rest, S.EFQ())
    case 14n Con{T, Con{b, Con{a, rest}}}:
      Reader.made(S.Mk.three(s, 21, a, b, T, 0), ns, order, count, rest)
    case 15n rest:
      Reader.push(s, ns, order, count, rest, S.RFL())
    case 16n Con{f, Con{P, Con{e, rest}}}:
      Reader.made(S.Mk.three(s, 7, e, P, f, 2), ns, order, count, rest)
    case _ _:
      Reader.no(s, ns, order, count)

def Token.name(r: Named, s: S.St, order: Array<U32>, count: U32, st: List<&2, U32>) -> Reader:
  match r:
    case Named{ns, k}:
      Reader.push(s, ns, order, count, st, k)

# the byte b before the name k. No name has a byte 0
def Token.byte.if(none: Bool, b: U32, s: S.St, ns: Names, order: Array<U32>, count: U32, st: List<&2, U32>, k: U32) -> Reader:
  match none:
    case True{}:
      Reader.no(s, ns, order, count)
    case False{}:
      Token.name(Name.byte(ns, b, k), s, order, count, st)

def Token.byte(+b: U32, s: S.St, ns: Names, order: Array<U32>, count: U32, st: List<&2, U32>, k: U32) -> Reader:
  Token.byte.if(U32.is_zero(b), b, s, ns, order, count, st, k)

# the token of the tag n, with its argument b
def Token.of(n: Nat, b: U32, s: S.St, ns: Names, order: Array<U32>, count: U32, st: List<&2, U32>) -> Reader:
  match n st:
    # quantities, naturals, and a name's end and byte
    case 0n st:
      Reader.push(s, ns, order, count, st, 0)
    case 1n st:
      Reader.push(s, ns, order, count, st, 1)
    case 2n st:
      Reader.push(s, ns, order, count, st, 2)
    case 3n st:
      Reader.push(s, ns, order, count, st, 0)
    case 4n Con{i, rest}:
      Reader.push(s, ns, order, count, rest, U32.min(U32.inc(i), S.LEVELS()))
    case 5n st:
      Reader.push(s, ns, order, count, st, 0)
    case 6n Con{k, rest}:
      Token.byte(b, s, ns, order, count, rest, k)
    # lists of names, and flags
    case 7n st:
      Reader.push(s, ns, order, count, st, 0)
    case 8n Con{k, Con{ks, rest}}:
      Reader.with_name(0n, Name.dense(ns, k), s, order, count, rest, ks, 0)
    case 9n st:
      Reader.push(s, ns, order, count, st, 0)
    case 10n st:
      Reader.push(s, ns, order, count, st, 1)
    # the defs, and a def before them. A def stays on the stack as its parts
    case 11n +st:
      Reader.defs(Stack.is_empty(st), s, ns, order, count)
    case 12n Con{o, Con{+v, Con{+ty, Con{k, Con{_, rest}}}}}:
      Reader.closed(Name.dense(ns, k), Bool.and(S.Ref.is_closed(ty), S.Ref.is_closed(v)), s, order, count, rest, o, v, ty)
    case 13n st:
      Reader{s, ns, st, order, count, False{}}
    case 14n Con{+i, rest}:
      Reader.var(U32.is_lt(i, S.LEVELS()), s, ns, order, count, rest, i)
    case 15n Con{k, rest}:
      Reader.named(Name.dense(ns, k), s, order, count, rest, 3)
    case 16n+m st:
      Token.high(m, s, ns, order, count, st)
    case _ _:
      Reader.no(s, ns, order, count)

def Reader.token(r: Reader, tag: Word(8n), b: Word(8n)) -> Reader:
  match r:
    case Reader{s, ns, _, order, count, True{}}:
      Reader{s, ns, Nil{}, order, count, True{}}
    case Reader{s, ns, st, order, count, False{}}:
      Token.of(Word.to_nat(8n, tag), Sd.Byte.to_u32(b), s, ns, order, count, st)

# the bytes of whole tokens
def Reader.bytes(bs: List<&2, Word(8n)>, r: Reader) -> Reader:
  match bs r:
    case Nil{} r:
      r
    case Con{_, Nil{}} Reader{s, ns, _, order, count, _}:
      Reader.no(s, ns, order, count)
    case Con{tag, Con{b, rest}} r:
      Reader.bytes(rest, Reader.token(r, tag, b))
