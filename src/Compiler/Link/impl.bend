import Base
import ../../Shared/shared.bend as Sd
import ../shared/bytes.bend as By
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Object/impl.bend as Ob
import ../Module/impl.bend as Md

# Linker
# ======
#
# The module of a program, from its objects. Each function has a number, and the code
# of the others has this number in it. So a number should stay when something else in
# the program changes, and it must be the same however the program came to be: it
# comes from a hash of the function's name. After the functions of the runtime come
# pages of numbers. The hash says in which page a function is, and where in the page it
# would like to be; the functions of a page take their places in a fixed order, each one
# the next place that is free. So one function more moves only a few others, all in its
# page. The functions that other homes can name come first in this order, so the other
# ones never move them. Some numbers stay free: there is a function that does nothing. A
# page more takes only the functions that go into it from the other ones.

# Functions
# ---------

# the function u of the home h, which is b. x: its hash, whose highest bit says that no
# other home can name it; a: the hash of the def's name; ds: the digits of u (Names); m: how
# many bytes its name has; w: how many its code is, with its size
type Func is Data:
  Func{x: U32, h: Nt.Home, u: Nat, a: U32, ds: List<&2, U32>, m: Nat, w: Nat, b: Ob.Body}

def Func.x(f: Func) -> U32:
  match f:
    case Func{x, _, _, _, _, _, _, _}:
      x

def Func.type(f: Func) -> U32:
  match f:
    case Func{_, _, _, _, _, _, _, Ob.Body{t, _, _}}:
      t

def Room.if(last: Bool, more: Unit -> Nat) -> Nat:
  match last:
    case True{}:
      1n
    case False{}:
      1n+more(Unit{})

# how many bytes the unsigned LEB128 of x has, when that is at most n
def Uleb.room.go(n: Nat, +x: U32) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      Room.if(U32.is_lt(x, 128), u => Uleb.room.go(p, U32.shrn(x, 7n)))

def Uleb.room(x: U32) -> Nat:
  Uleb.room.go(5n, x)

# how many bytes a list of n bytes is with its size
def Sized.room(+n: Nat) -> Nat:
  Nat.add(Uleb.room(U32.from_nat(n)), n)

def Body.room(b: Ob.Body) -> Nat:
  match b:
    case Ob.Body{_, size, _}:
      Sized.room(size)

def Hash.mix(+h: U32) -> U32:
  +a = U32.mul(U32.xor(h, U32.shrn(h, 16n)), 2246822507)
  +b = U32.mul(U32.xor(a, U32.shrn(a, 13n)), 3266489909)
  U32.xor(b, U32.shrn(b, 16n))

# the hash of the def's name
def Home.hash(h: Nt.Home) -> U32:
  match h:
    case Nt.Home.def{_, k}:
      Nm.Name.hash(k)
    case Nt.Home.rt{}:
      0

def Side.hash(h: Nt.Home) -> U32:
  match h:
    case Nt.Home.def{Nt.Side.value{}, _}:
      2654435769
    case Nt.Home.def{Nt.Side.tree{}, _}:
      1013904242
    case _:
      0

# whether only h itself can name its function u
def Home.hides(h: Nt.Home, u: Nat) -> Bool:
  match h u:
    case Nt.Home.def{Nt.Side.call{}, _} 1n+_:
      True{}
    case _ _:
      False{}

def Hash.class(hidden: Bool, x: U32) -> U32:
  match hidden:
    case True{}:
      U32.or(U32.shr(x), 2147483648)
    case False{}:
      U32.shr(x)

# a: Home.hash(h)
def Func.hash(+h: Nt.Home, a: U32, +u: Nat) -> U32:
  Hash.class(Home.hides(h, u), Hash.mix(U32.add(U32.add(a, Side.hash(h)), U32.mul(U32.from_nat(u), 2654435769))))

def Digits.next.if(nine: Bool, d: U32, rest: List<&2, U32>, more: Unit -> List<&2, U32>) -> List<&2, U32>:
  match nine:
    case True{}:
      Con{48, more(Unit{})}
    case False{}:
      Con{U32.inc(d), rest}

# the number after ds; a number is the list of its decimal digits in ASCII, the
# lowest one first
def Digits.next(ds: List<&2, U32>) -> List<&2, U32>:
  match ds:
    case Nil{}:
      [49]
    case Con{+d, +rest}:
      Digits.next.if(U32.is_eq(d, 57), d, rest, u => Digits.next(rest))

# how many bytes a name of h has besides the digits
def Home.length(h: Nt.Home) -> Nat:
  match h:
    case Nt.Home.def{_, k}:
      1n+List.length(&2, Word(8n), k)
    case Nt.Home.rt{}:
      4n

# the functions bs of the home h, from the one with the number u and the digits ds on;
# then r. a: Home.hash(h); m: Home.length(h)
def Bodies.funcs(bs: List<&2, Ob.Body>, +h: Nt.Home, +a: U32, +m: Nat, +u: Nat, +ds: List<&2, U32>, r: List<&2, Func>) -> List<&2, Func>:
  match bs:
    case Nil{}:
      r
    case Con{+b, rest}:
      Con{Func{Func.hash(h, a, u), h, u, a, ds, Nat.add(List.length(&2, U32, ds), m), Body.room(b), b}, Bodies.funcs(rest, h, a, m, 1n+u, Digits.next(ds), r)}

def Bodies.rev(bs: List<&2, Ob.Body>, r: List<&2, Ob.Body>) -> List<&2, Ob.Body>:
  match bs:
    case Nil{}:
      r
    case Con{b, rest}:
      Bodies.rev(rest, Con{b, r})

def Obj.bodies(o: Ob.Obj) -> List<&2, Ob.Body>:
  match o:
    case Ob.Obj{_, _, bs, _}:
      Bodies.rev(bs, Nil{})

# the functions of the home h, whose object is o; then r
def Home.funcs(+h: Nt.Home, o: Ob.Obj, r: List<&2, Func>) -> List<&2, Func>:
  Bodies.funcs(Obj.bodies(o), h, Home.hash(h), Home.length(h), 0n, [48], r)

# Orders
# ------

def Cmp.or(c: Cmp, d: Unit -> Cmp) -> Cmp:
  match c:
    case EQ{}:
      d(Unit{})
    case LT{}:
      LT{}
    case GT{}:
      GT{}

def Name.cmp(j: List<&2, Word(8n)>, k: List<&2, Word(8n)>) -> Cmp:
  match j k:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} Con{_, _}:
      LT{}
    case Con{_, _} Nil{}:
      GT{}
    case Con{a, r} Con{b, s}:
      Cmp.or(U32.cmp(Sd.Byte.to_u32(a), Sd.Byte.to_u32(b)), u => Name.cmp(r, s))

def Side.rank(s: Nt.Side) -> Nat:
  match s:
    case Nt.Side.call{}:
      0n
    case Nt.Side.value{}:
      1n
    case Nt.Side.tree{}:
      2n

def Home.cmp(h: Nt.Home, i: Nt.Home) -> Cmp:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      EQ{}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      LT{}
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      GT{}
    case Nt.Home.def{s, j} Nt.Home.def{t, k}:
      Cmp.or(Name.cmp(j, k), u => Nat.cmp(Side.rank(s), Side.rank(t)))

# two functions with the same place in this order have the same home and number there
def Func.cmp(f: Func, g: Func) -> Cmp:
  match f g:
    case Func{x, h, u, _, _, _, _, _} Func{y, i, v, _, _, _, _, _}:
      Cmp.or(U32.cmp(x, y), a => Cmp.or(Home.cmp(h, i), b => Nat.cmp(u, v)))

def Same.if(same: Bool, rest: Unit -> Bool) -> Bool:
  match same:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

def Home.same(h: Nt.Home, i: Nt.Home) -> Bool:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      True{}
    case Nt.Home.def{s, j} Nt.Home.def{t, k}:
      Same.if(Nt.Side.is_eq(s, t), u => Nm.Name.same(j, k))
    case _ _:
      False{}

# whether f and g have the same place in this order: the names come last, and need no order
def Func.same(f: Func, g: Func) -> Bool:
  match f g:
    case Func{x, h, u, _, _, _, _, _} Func{y, i, v, _, _, _, _, _}:
      Same.if(U32.is_eq(x, y), a => Same.if(Nat.is_eq(u, v), b => Home.same(h, i)))

# Sorted lists
# ------------
#
# Lists in the order of cmp, which have no two things that are equal in it.

def Sorted.set.if(-A: Data, c: Cmp, x: A, y: A, rest: List<&2, A>, more: Unit -> List<&2, A>) -> List<&2, A>:
  match c:
    case LT{}:
      Con{x, Con{y, rest}}
    case EQ{}:
      Con{x, rest}
    case GT{}:
      Con{y, more(Unit{})}

# xs with x, in place of the one that is equal to it
def Sorted.set(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      [x]
    case Con{+y, +rest}:
      Sorted.set.if(A, cmp(x, y), x, y, rest, u => Sorted.set(~A, ~cmp, rest, x))

def Sorted.cut.if(-A: Data, c: Cmp, y: A, rest: List<&2, A>, more: Unit -> List<&2, A>) -> List<&2, A>:
  match c:
    case LT{}:
      Con{y, rest}
    case EQ{}:
      rest
    case GT{}:
      Con{y, more(Unit{})}

# xs without the one that is equal to x
def Sorted.cut(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case Con{+y, +rest}:
      Sorted.cut.if(A, cmp(x, y), y, rest, u => Sorted.cut(~A, ~cmp, rest, x))

def Sorted.find.if(-A: Data, c: Cmp, y: A, more: Unit -> Maybe<&2, A>) -> Maybe<&2, A>:
  match c:
    case EQ{}:
      Some{y}
    case LT{}:
      None{}
    case GT{}:
      more(Unit{})

# the one of xs that is equal to x
def Sorted.find(~A: Data, ~cmp: A -> A -> Cmp, xs: List<&2, A>, +x: A) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{+y, +rest}:
      Sorted.find.if(A, cmp(x, y), y, u => Sorted.find(~A, ~cmp, rest, x))

# Forms
# -----

# how the numbers of n functions are laid out: a page has 2^w numbers, and there are b
type Form is Data:
  Form{w: Nat, b: U32}

# k numbers for 16 functions
def Form.pages(+n: U32, +w: Nat, k: U32) -> Form:
  Form{w, U32.shrn(U32.add(U32.mul(n, k), U32.sub(U32.shln(16, w), 1)), Nat.add(4n, w))}

def Form.pick(few: Bool, n: U32) -> Form:
  match few:
    case True{}:
      Form.pages(n, 5n, 28)
    case False{}:
      Form.pages(n, 7n, 19)

# An edit lays out again the pages of the functions that it changes, and a page more takes
# functions from the others. So pages are small, with many numbers free. For 2^21 functions
# and more these would take too many bytes: such a program has large pages and few free numbers
def Form.of(+n: U32) -> Form:
  Form.pick(U32.is_zero(U32.shrn(n, 21n)), n)

def Form.places(f: Form) -> Nat:
  match f:
    case Form{w, _}:
      w

def Form.count(f: Form) -> U32:
  match f:
    case Form{_, b}:
      b

# The page of a function
# ----------------------
#
# The pages from m to 2 m - 1, for a power m of 2, are a level. The hash asks for one of
# the numbers below 2 m. When this is a page of the level, the function is there; when it
# is below m, a lower level says the page; and when there is no such page yet, the hash
# asks again. So a page more takes the functions that ask for it before they find another
# one.

def Hash.ask(x: U32, +m: U32, i: U32) -> U32:
  U32.and(Hash.mix(U32.add(x, U32.add(U32.mul(m, 2654435769), U32.mul(i, 2246822519)))), U32.sub(U32.shl(m), 1))

def Page.ask.if(lower: Bool, there: Bool, q: U32, again: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match lower there:
    case True{} _:
      None{}
    case False{} True{}:
      Some{q}
    case False{} False{}:
      again(Unit{})

# the page of the level m that the hash x finds among b pages; None{}: a lower level says
# it. It asked i times before, and may ask n times
def Page.ask(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32) -> Maybe<&2, U32>:
  match n:
    case 0n:
      None{}
    case 1n+p:
      +q = Hash.ask(x, m, i)
      Page.ask.if(U32.is_lt(q, m), U32.is_lt(q, b), q, u => Page.ask(p, x, m, U32.inc(i), b))

def Page.or(q: Maybe<&2, U32>, lower: Unit -> U32) -> U32:
  match q:
    case Some{q0}:
      q0
    case None{}:
      lower(Unit{})

def Page.level(none: Bool, ask: Unit -> Maybe<&2, U32>) -> Maybe<&2, U32>:
  match none:
    case True{}:
      None{}
    case False{}:
      ask(Unit{})

# the page for the hash x among those below b and 2^d
def Page.find(d: Nat, +x: U32, +b: U32) -> U32:
  match d:
    case 0n:
      0
    case 1n++e:
      Page.or(Page.level(U32.is_le(b, U32.shln(1, e)), u => Page.ask(64n, x, U32.shln(1, e), 0, b)), u => Page.find(e, x, b))

# no page: larger than all of them
def Page.never() -> U32:
  4294967295

def Page.skip.if(stop: Bool, s: U32, again: Unit -> U32) -> U32:
  match stop:
    case True{}:
      s
    case False{}:
      again(Unit{})

# the first one of s and of the pages of the level m that the hash x asks for before it
# finds one below b
def Page.skip(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +s: U32) -> U32:
  match n:
    case 0n:
      s
    case 1n+p:
      +q = Hash.ask(x, m, i)
      Page.skip.if(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), s, u => Page.skip(p, x, m, U32.inc(i), b, U32.min(s, q)))

def Page.up(full: Bool, s: Unit -> U32) -> U32:
  match full:
    case True{}:
      Page.never()
    case False{}:
      s(Unit{})

def Page.first(none: Bool, s: U32, up: Unit -> U32) -> U32:
  match none:
    case True{}:
      up(Unit{})
    case False{}:
      s

# the first page from b on, in the n levels from 2^e on, that takes a function with the
# hash x away from the pages below b
def Page.next(n: Nat, +x: U32, +e: Nat, +b: U32) -> U32:
  match n:
    case 0n:
      Page.never()
    case 1n+p:
      +s = Page.up(U32.is_le(U32.shln(2, e), b), u => Page.skip(64n, x, U32.shln(1, e), 0, b, Page.never()))
      Page.first(U32.is_eq(s, Page.never()), s, u => Page.next(p, x, 1n+e, b))

def Hash.next(deep: Nat, x: U32, b: U32) -> U32:
  Page.next(deep, x, 0n, b)

# Places in a page
# ----------------

# the places of a page, or a half of them, and so on
type Cells is Data:
  # all of them are free
  Cells.free{}
  Cells.fn{f: Func}
  Cells.node{full: Bool, lo: Cells, hi: Cells}

def Cells.full(t: Cells) -> Bool:
  match t:
    case Cells.free{}:
      False{}
    case Cells.fn{_}:
      True{}
    case Cells.node{f, _, _}:
      f

def Cells.pair(+lo: Cells, +hi: Cells) -> Cells:
  Cells.node{Bool.and(Cells.full(lo), Cells.full(hi)), lo, hi}

def Cells.hi(lo: Cells, hi: Maybe<&2, Cells>) -> Maybe<&2, Cells>:
  match hi:
    case Some{t}:
      Some{Cells.pair(lo, t)}
    case None{}:
      None{}

def Cells.lo(lo: Maybe<&2, Cells>, old: Cells, hi: Cells, other: Unit -> Maybe<&2, Cells>) -> Maybe<&2, Cells>:
  match lo:
    case Some{t}:
      Some{Cells.pair(t, hi)}
    case None{}:
      Cells.hi(old, other(Unit{}))

def Cells.go(first: Bool, +lo: Cells, +hi: Cells, put: Unit -> Maybe<&2, Cells>, next: Unit -> Maybe<&2, Cells>, last: Unit -> Maybe<&2, Cells>) -> Maybe<&2, Cells>:
  match first:
    case True{}:
      Cells.lo(put(Unit{}), lo, hi, next)
    case False{}:
      Cells.hi(lo, last(Unit{}))

# whether the bit p of c is 0
def Bit.is_low(c: U32, p: Nat) -> Bool:
  U32.is_zero(U32.and(U32.shrn(c, p), 1))

# t, which has 2^n places, with f in the first free one from the place on that the n
# lowest bits of c say; None{}: there is none
def Cells.put(n: Nat, t: Cells, +c: U32, +f: Func) -> Maybe<&2, Cells>:
  match n t:
    case 0n Cells.free{}:
      Some{Cells.fn{f}}
    case 1n++p Cells.free{}:
      Cells.go(Bit.is_low(c, p), Cells.free{}, Cells.free{}, u => Cells.put(p, Cells.free{}, c, f), u => Cells.put(p, Cells.free{}, 0, f), u => Cells.put(p, Cells.free{}, c, f))
    case 1n++p Cells.node{False{}, +lo, +hi}:
      Cells.go(Bit.is_low(c, p), lo, hi, u => Cells.put(p, lo, c, f), u => Cells.put(p, hi, 0, f), u => Cells.put(p, hi, c, f))
    case _ _:
      None{}

# what is at a number
type Slot is Data:
  # a function that does nothing
  Slot.free{}
  Slot.fn{f: Func}

# the 2^n places of t, then r
def Cells.slots(n: Nat, t: Cells, r: List<&2, Slot>) -> List<&2, Slot>:
  match n t:
    case 0n Cells.fn{f}:
      Con{Slot.fn{f}, r}
    case 0n _:
      Con{Slot.free{}, r}
    case 1n++p Cells.node{_, lo, hi}:
      Cells.slots(p, lo, Cells.slots(p, hi, r))
    case 1n++p _:
      Cells.slots(p, Cells.free{}, Cells.slots(p, Cells.free{}, r))

# Pages
# -----

# fs: its functions in their order; ss: its numbers; os: the functions that found no
# place, the last one first
type Page is Data:
  Page{fs: List<&2, Func>, ss: List<&2, Slot>, os: List<&2, Func>}

def Page.put(c: Maybe<&2, Cells>, cs: Cells, os: List<&2, Func>, f: Func, next: Cells -> List<&2, Func> -> Page) -> Page:
  match c:
    case Some{t}:
      next(t, os)
    case None{}:
      next(cs, Con{f, os})

def Cells.or(c: Maybe<&2, Cells>, d: Unit -> Maybe<&2, Cells>) -> Maybe<&2, Cells>:
  match c:
    case Some{t}:
      Some{t}
    case None{}:
      d(Unit{})

# the page of the functions fs, when those before gs are in cs and os
def Page.lay(gs: List<&2, Func>, +w: Nat, fs: List<&2, Func>, +cs: Cells, os: List<&2, Func>) -> Page:
  match gs:
    case Nil{}:
      Page{fs, Cells.slots(w, cs, Nil{}), os}
    case Con{+g, rest}:
      Page.put(Cells.or(Cells.put(w, cs, Func.x(g), g), u => Cells.put(w, cs, 0, g)), cs, os, g, t => ps => Page.lay(rest, w, fs, t, ps))

# the page of the functions fs, which has 2^w numbers
def Page.of(+fs: List<&2, Func>, w: Nat) -> Page:
  Page.lay(fs, w, fs, Cells.free{}, Nil{})

def Page.funcs(p: Page) -> List<&2, Func>:
  match p:
    case Page{fs, _, _}:
      fs

def Page.slots(p: Page) -> List<&2, Slot>:
  match p:
    case Page{_, ss, _}:
      ss

def Page.over(p: Page) -> List<&2, Func>:
  match p:
    case Page{_, _, os}:
      os

# Sums
# ----

# of the functions at some numbers: how many bytes they are, how many bytes their types,
# the numbers and their full names are, and the largest type. For pages also the first page
# that takes one of their functions away, and how many found no place
type Sum is Data:
  Sum{size: Nat, types: Nat, entries: Nat, names: U32, top: U32, next: U32, over: Nat}

# Each function has the whole name of its def in its name. So the names of a program can
# take far more bytes than its book, also more than 2^32. They are counted up to 2^26 (Long)

def Long.if(fits: Bool, x: U32) -> U32:
  match fits:
    case True{}:
      U32.min(x, 67108864)
    case False{}:
      67108864

# n, or 2^26 when that is less
def Long.of(+n: Nat) -> U32:
  Long.if(Nt.Nat.fits(n), U32.from_nat(n))

# a + b, or 2^26 when that is less. Both are at most 2^26
def Long.add(a: U32, b: U32) -> U32:
  U32.min(U32.add(a, b), 67108864)

def Sum.zero() -> Sum:
  Sum{0n, 0n, 0n, 0, 0, Page.never(), 0n}

def Sum.add(a: Sum, b: Sum) -> Sum:
  match a b:
    case Sum{z, t, e, m, p, x, o} Sum{y, u, f, n, q, v, w}:
      Sum{Nat.add(z, y), Nat.add(t, u), Nat.add(e, f), Long.add(m, n), U32.max(p, q), U32.min(x, v), Nat.add(o, w)}

# how many bytes the functions ss are, each one with its size; a free number has 4
def Slots.size(ss: List<&2, Slot>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Slot.fn{Func{_, _, _, _, _, _, w, _}}, rest}:
      Nat.add(w, Slots.size(rest))
    case Con{Slot.free{}, rest}:
      Nat.add(4n, Slots.size(rest))

def Slots.types.size(ss: List<&2, Slot>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Slot.fn{f}, rest}:
      Nat.add(Uleb.room(Func.type(f)), Slots.types.size(rest))
    case Con{Slot.free{}, rest}:
      1n+Slots.types.size(rest)

# i: the first number
def Slots.entries.size(ss: List<&2, Slot>, +i: U32) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{_, rest}:
      Nat.add(Uleb.room(i), Slots.entries.size(rest, U32.inc(i)))

def Slots.names.size(ss: List<&2, Slot>, +i: U32) -> U32:
  match ss:
    case Nil{}:
      0
    case Con{Slot.fn{Func{_, _, _, _, _, m, _, _}}, rest}:
      Long.add(Long.of(Nat.add(Uleb.room(i), Sized.room(m))), Slots.names.size(rest, U32.inc(i)))
    case Con{Slot.free{}, rest}:
      Slots.names.size(rest, U32.inc(i))

def Slots.top(ss: List<&2, Slot>) -> U32:
  match ss:
    case Nil{}:
      0
    case Con{Slot.fn{f}, rest}:
      U32.max(Func.type(f), Slots.top(rest))
    case Con{Slot.free{}, rest}:
      Slots.top(rest)

def Slots.sum(+ss: List<&2, Slot>, +i: U32) -> Sum:
  Sum{Slots.size(ss), Slots.types.size(ss), Slots.entries.size(ss, i), Slots.names.size(ss, i), Slots.top(ss), Page.never(), 0n}

# the first page from b on that takes one of fs away
def Funcs.next(fs: List<&2, Func>, +b: U32, +deep: Nat) -> U32:
  match fs:
    case Nil{}:
      Page.never()
    case Con{f, rest}:
      U32.min(Hash.next(deep, Func.x(f), b), Funcs.next(rest, b, deep))

# the page a, whose first number is i
def Page.sum(p: Page, a: U32, +i: U32, deep: Nat) -> Sum:
  match p:
    case Page{fs, +ss, os}:
      Sum{Slots.size(ss), Slots.types.size(ss), Slots.entries.size(ss, i), Slots.names.size(ss, i), Slots.top(ss), Funcs.next(fs, U32.inc(a), deep), List.length(&2, Func, os)}

# All pages
# ---------

# a tree of the pages in their order, of which half are on each side. All pages of the form
# are there
type Pages is Data:
  Pages.none{}
  Pages.page{s: Sum, p: Page}
  Pages.node{s: Sum, lo: Pages, hi: Pages}

# how deep it is. The functions take it as a parameter, deep: a proof has a variable there,
# since Bend would go through a tree of 2^21 pages to compare two forms of it
def Pages.depth() -> Nat:
  21n

def Pages.sum(t: Pages) -> Sum:
  match t:
    case Pages.none{}:
      Sum.zero()
    case Pages.page{s, _}:
      s
    case Pages.node{s, _, _}:
      s

def Pages.pair(lo: Pages, hi: Pages) -> Pages:
  match lo hi:
    case Pages.none{} Pages.none{}:
      Pages.none{}
    case +l +h:
      Pages.node{Sum.add(Pages.sum(l), Pages.sum(h)), l, h}

def Pages.lo(t: Pages) -> Pages:
  match t:
    case Pages.node{_, lo, _}:
      lo
    case _:
      Pages.none{}

def Pages.hi(t: Pages) -> Pages:
  match t:
    case Pages.node{_, _, hi}:
      hi
    case _:
      Pages.none{}

# the functions of the page at t
def Pages.funcs(t: Pages) -> List<&2, Func>:
  match t:
    case Pages.page{_, p}:
      Page.funcs(p)
    case _:
      Nil{}

# how many pages a tree of the depth e has
def Pages.half(e: Nat) -> Nat:
  U32.to_nat(U32.shln(1, e))

# Changes
# -------

type Change is Data:
  # f is there now, in place of what it was
  Change.set{f: Func}
  Change.cut{f: Func}

# the changes of the pages, in a tree of the same form; those of a page, the last one first
type Changes is Data:
  Changes.none{}
  Changes.page{cs: List<&2, Change>}
  Changes.node{lo: Changes, hi: Changes}

def Changes.lo(t: Changes) -> Changes:
  match t:
    case Changes.node{lo, _}:
      lo
    case _:
      Changes.none{}

def Changes.hi(t: Changes) -> Changes:
  match t:
    case Changes.node{_, hi}:
      hi
    case _:
      Changes.none{}

def Changes.list(t: Changes) -> List<&2, Change>:
  match t:
    case Changes.page{cs}:
      cs
    case _:
      Nil{}

def Changes.go(low: Bool, +t: Changes, lo: Changes -> Changes, hi: Changes -> Changes) -> Changes:
  match low:
    case True{}:
      Changes.node{lo(Changes.lo(t)), Changes.hi(t)}
    case False{}:
      Changes.node{Changes.lo(t), hi(Changes.hi(t))}

# t with the change c of the page p after the others
def Changes.add(d: Nat, t: Changes, +p: Nat, +c: Change) -> Changes:
  match d:
    case 0n:
      Changes.page{Con{c, Changes.list(t)}}
    case 1n++e:
      +z = Pages.half(e)
      Changes.go(Nat.is_lt(p, z), t, a => Changes.add(e, a, p, c), a => Changes.add(e, a, Nat.sub(p, z), c))

# after t, the functions fs come into their pages, or go out of them, among b pages
def Changes.sets(fs: List<&2, Func>, +b: U32, +deep: Nat, t: Changes) -> Changes:
  match fs:
    case Nil{}:
      t
    case Con{+f, rest}:
      Changes.sets(rest, b, deep, Changes.add(deep, t, U32.to_nat(Page.find(deep, Func.x(f), b)), Change.set{f}))

def Changes.cuts(fs: List<&2, Func>, +b: U32, +deep: Nat, t: Changes) -> Changes:
  match fs:
    case Nil{}:
      t
    case Con{+f, rest}:
      Changes.cuts(rest, b, deep, Changes.add(deep, t, U32.to_nat(Page.find(deep, Func.x(f), b)), Change.cut{f}))

def Range.if(same: Bool, cs: Changes, go: Changes -> Changes) -> Changes:
  match same:
    case True{}:
      cs
    case False{}:
      go(cs)

# whether a tree of the depth d with o of its first pages is one with n of them
def Range.same(+o: Nat, +n: Nat, +z: Nat) -> Bool:
  Nat.is_eq(Nat.min(o, z), Nat.min(n, z))

# cs, with an empty list of changes for the pages that come when there were o of them and
# are now n, or that go
def Changes.range(d: Nat, +o: Nat, +n: Nat, cs: Changes) -> Changes:
  match d:
    case 0n:
      Range.if(Range.same(o, n, 1n), cs, t => Changes.page{Changes.list(t)})
    case 1n++e:
      +z = Pages.half(e)
      Range.if(Range.same(o, n, Nat.add(z, z)), cs, +t => Changes.node{Changes.range(e, o, n, Changes.lo(t)), Changes.range(e, Nat.sub(o, z), Nat.sub(n, z), Changes.hi(t))})

# fs after the changes cs
def Funcs.edit(cs: List<&2, Change>, fs: List<&2, Func>) -> List<&2, Func>:
  match cs:
    case Nil{}:
      fs
    case Con{Change.set{f}, rest}:
      Sorted.set(~Func, ~Func.cmp, Funcs.edit(rest, fs), f)
    case Con{Change.cut{f}, rest}:
      Sorted.cut(~Func, ~Func.cmp, Funcs.edit(rest, fs), f)

# where the numbers are: the pages of 2^w numbers come after the first r ones
type Layout is Data:
  Layout{r: U32, w: Nat}

# the first number of the page a
def Layout.at(y: Layout, a: U32) -> U32:
  match y:
    case Layout{r, w}:
      U32.add(r, U32.shln(a, w))

def Layout.places(y: Layout) -> Nat:
  match y:
    case Layout{_, w}:
      w

def Pages.made(+p: Page, +a: U32, y: Layout, deep: Nat) -> Pages:
  Pages.page{Page.sum(p, a, Layout.at(y, a), deep), p}

def Pages.leaf(n: Nat, fs: List<&2, Func>, a: U32, +y: Layout, deep: Nat) -> Pages:
  match n:
    case 0n:
      Pages.none{}
    case 1n+_:
      Pages.made(Page.of(fs, Layout.places(y)), a, y, deep)

# the first n pages of the tree t, whose depth is d, after the changes cs. a: the first one
def Pages.change(d: Nat, t: Pages, cs: Changes, +n: Nat, +a: U32, +y: Layout, +deep: Nat) -> Pages:
  match d t cs:
    case _ t0 Changes.none{}:
      t0
    case 0n t0 +c0:
      Pages.leaf(n, Funcs.edit(Changes.list(c0), Pages.funcs(t0)), a, y, deep)
    case 1n++e +t0 +c0:
      Pages.pair(Pages.change(e, Pages.lo(t0), Changes.lo(c0), n, a, y, deep), Pages.change(e, Pages.hi(t0), Changes.hi(c0), Nat.sub(n, Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep))

def Leaving.if(some: Bool, r: List<&2, Func>, more: List<&2, Func> -> List<&2, Func>) -> List<&2, Func>:
  match some:
    case True{}:
      more(r)
    case False{}:
      r

# those of the functions fs of the page before n that leave it when there are b pages,
# then r
def Funcs.leaving(fs: List<&2, Func>, +n: U32, +b: U32, +deep: Nat, r: List<&2, Func>) -> List<&2, Func>:
  match fs:
    case Nil{}:
      r
    case Con{+f, rest}:
      Leaving.if(U32.is_lt(Hash.next(deep, Func.x(f), n), b), Funcs.leaving(rest, n, b, deep, r), q => Con{f, q})

def Sum.next(s: Sum) -> U32:
  match s:
    case Sum{_, _, _, _, _, x, _}:
      x

def Sum.over(s: Sum) -> Nat:
  match s:
    case Sum{_, _, _, _, _, _, o}:
      o

# those of the tree t, whose depth is d and whose first page is a, then r
def Pages.leaving(d: Nat, t: Pages, +a: U32, +b: U32, +deep: Nat, r: List<&2, Func>) -> List<&2, Func>:
  match d t:
    case _ Pages.page{s, +p}:
      Leaving.if(U32.is_lt(Sum.next(s), b), r, q => Funcs.leaving(Page.funcs(p), U32.inc(a), b, deep, q))
    case 1n++e Pages.node{s, +lo, +hi}:
      Leaving.if(U32.is_lt(Sum.next(s), b), r, q => Pages.leaving(e, lo, a, b, deep, Pages.leaving(e, hi, U32.add(a, U32.shln(1, e)), b, deep, q)))
    case _ _:
      r

# the functions of the pages of the tree t after the first n, then r
def Pages.beyond(d: Nat, t: Pages, +n: Nat, r: List<&2, Func>) -> List<&2, Func>:
  match d t:
    case _ Pages.page{_, +p}:
      Leaving.if(Nat.is_eq(n, 0n), r, q => List.append(&2, Func, Page.funcs(p), q))
    case 1n++e Pages.node{_, +lo, +hi}:
      +z = Pages.half(e)
      Leaving.if(Nat.is_lt(n, Nat.add(z, z)), r, q => Pages.beyond(e, lo, n, Pages.beyond(e, hi, Nat.sub(n, z), q)))
    case _ _:
      r

# the functions that have another page when there were b pages and are now c: when there
# are more pages, the new ones take some; else the pages that are gone give theirs back
def Pages.moving(more: Bool, t: Pages, c: U32, +deep: Nat) -> List<&2, Func>:
  match more:
    case True{}:
      Pages.leaving(deep, t, 0, c, deep, Nil{})
    case False{}:
      Pages.beyond(deep, t, U32.to_nat(c), Nil{})

# the changes of t from b to c pages, when the functions cuts go, and then sets come
def Pages.changes(t: Pages, +b: U32, +c: U32, cuts: List<&2, Func>, sets: List<&2, Func>, +deep: Nat) -> Changes:
  +fs = Pages.moving(U32.is_lt(b, c), t, c, deep)
  Changes.range(deep, U32.to_nat(b), U32.to_nat(c), Changes.sets(sets, c, deep, Changes.cuts(cuts, c, deep, Changes.sets(fs, c, deep, Changes.cuts(fs, b, deep, Changes.none{})))))

# the functions of t that found no place in their page, then r
def Pages.over(t: Pages, r: List<&2, Func>) -> List<&2, Func>:
  match t:
    case Pages.none{}:
      r
    case Pages.page{_, p}:
      List.append(&2, Func, Page.over(p), r)
    case Pages.node{s, +lo, +hi}:
      Leaving.if(Bool.not(Nat.is_eq(Sum.over(s), 0n)), r, q => Pages.over(lo, Pages.over(hi, q)))

# Parts
# -----
#
# The numbers of a program come in parts: the runtime, each page, and the functions that
# found no place in their page.

# j: its place among the parts; i: its first number
type Part is Data:
  Part{j: U32, i: U32, ss: List<&2, Slot>}

def Part.sum(p: Part) -> Sum:
  match p:
    case Part{_, i, ss}:
      Slots.sum(ss, i)

def Part.size(p: Part) -> Nat:
  match p:
    case Part{_, _, ss}:
      List.length(&2, Slot, ss)

def Funcs.slots(fs: List<&2, Func>, r: List<&2, Slot>) -> List<&2, Slot>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Con{Slot.fn{f}, Funcs.slots(rest, r)}

def Slots.free(n: Nat, r: List<&2, Slot>) -> List<&2, Slot>:
  match n:
    case 0n:
      r
    case 1n+p:
      Con{Slot.free{}, Slots.free(p, r)}

# how many numbers stay free after the n functions of the runtime: these are a multiple of
# 16, so one more or less of the functions that start the program seldom moves all others
def Runtime.free(n: Nat) -> Nat:
  U32.to_nat(U32.and(U32.sub(0, U32.from_nat(n)), 15))

def Obj.count(o: Ob.Obj) -> Nat:
  match o:
    case Ob.Obj{_, _, bs, _}:
      List.length(&2, Ob.Body, bs)

def Runtime.end(rt: Ob.Obj) -> Nat:
  +n = Obj.count(rt)
  Nat.add(n, Runtime.free(n))

def Runtime.slots(+rt: Ob.Obj) -> List<&2, Slot>:
  Funcs.slots(Home.funcs(Nt.Home.rt{}, rt, Nil{}), Slots.free(Runtime.free(Obj.count(rt)), Nil{}))

# the parts of the pages t, then r
def Pages.parts(d: Nat, t: Pages, +a: U32, +y: Layout, r: List<&2, Part>) -> List<&2, Part>:
  match d t:
    case _ Pages.page{_, p}:
      Con{Part{U32.inc(a), Layout.at(y, a), Page.slots(p)}, r}
    case 1n++e Pages.node{_, lo, hi}:
      Pages.parts(e, lo, a, y, Pages.parts(e, hi, U32.add(a, U32.shln(1, e)), y, r))
    case _ _:
      r

# Numbers
# -------

def Fns.put.if(here: Bool, zero: Bool, n: U32, +t: Ob.Fns, go: Ob.Fns -> Ob.Fns) -> Ob.Fns:
  match here zero t:
    case True{} _ Ob.Fns.node{_, a, b}:
      Ob.Fns.node{n, a, b}
    case True{} _ Ob.Fns.none{}:
      Ob.Fns.node{n, Ob.Fns.none{}, Ob.Fns.none{}}
    case False{} True{} Ob.Fns.node{m, a, b}:
      Ob.Fns.node{m, go(a), b}
    case False{} True{} Ob.Fns.none{}:
      Ob.Fns.node{0, go(Ob.Fns.none{}), Ob.Fns.none{}}
    case False{} False{} Ob.Fns.node{m, a, b}:
      Ob.Fns.node{m, a, go(b)}
    case False{} False{} Ob.Fns.none{}:
      Ob.Fns.node{0, Ob.Fns.none{}, go(Ob.Fns.none{})}

# t with the number n at the way x (Ob.Fns.go); d: at most how long it is
def Fns.put(d: Nat, t: Ob.Fns, +x: U32, +n: U32) -> Ob.Fns:
  match d:
    case 0n:
      t
    case 1n++e:
      Fns.put.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), n, t, a => Fns.put(e, a, U32.shr(x), n))

# t with the number n for the function u
def Fns.set(t: Ob.Fns, u: Nat, n: U32) -> Ob.Fns:
  Fns.put(32n, t, U32.inc(U32.from_nat(u)), n)

# what is known of the homes of the defs
type Homes<-V: Data> is Data:
  Homes{cs: Nm.Trie<V>, vs: Nm.Trie<V>, ts: Nm.Trie<V>}

def Homes.none(-V: Data) -> Homes<V>:
  Homes{Nm.Trie.empty{}, Nm.Trie.empty{}, Nm.Trie.empty{}}

def Homes.side(-V: Data, s: Nt.Side, ms: Homes<V>) -> Nm.Trie<V>:
  match s ms:
    case Nt.Side.call{} Homes{cs, _, _}:
      cs
    case Nt.Side.value{} Homes{_, vs, _}:
      vs
    case Nt.Side.tree{} Homes{_, _, ts}:
      ts

def Homes.get(-V: Data, h: Nt.Home, ms: Homes<V>) -> Maybe<&2, V>:
  match h:
    case Nt.Home.def{s, k}:
      Nm.Trie.get(V, k, Homes.side(V, s, ms))
    case Nt.Home.rt{}:
      None{}

def Homes.set(-V: Data, h: Nt.Home, m: Maybe<&2, V>, ms: Homes<V>) -> Homes<V>:
  match h ms:
    case Nt.Home.def{Nt.Side.call{}, k} Homes{cs, vs, ts}:
      Homes{Nm.Trie.set(V, k, m, cs), vs, ts}
    case Nt.Home.def{Nt.Side.value{}, k} Homes{cs, vs, ts}:
      Homes{cs, Nm.Trie.set(V, k, m, vs), ts}
    case Nt.Home.def{Nt.Side.tree{}, k} Homes{cs, vs, ts}:
      Homes{cs, vs, Nm.Trie.set(V, k, m, ts)}
    case Nt.Home.rt{} ms0:
      ms0

# what the program has of a home: its object, and the numbers of its functions
type Member is Data:
  Member{o: Ob.Obj, ns: Ob.Fns}

def Member.fns(m: Maybe<&2, Member>) -> Ob.Fns:
  match m:
    case Some{Member{_, ns}}:
      ns
    case None{}:
      Ob.Fns.none{}

def Member.obj(m: Maybe<&2, Member>) -> Maybe<&2, Ob.Obj>:
  match m:
    case Some{Member{o, _}}:
      Some{o}
    case None{}:
      None{}

def Member.numbered(m: Maybe<&2, Member>, u: Nat, i: U32) -> Maybe<&2, Member>:
  match m:
    case Some{Member{o, ns}}:
      Some{Member{o, Fns.set(ns, u, i)}}
    case None{}:
      None{}

# the function f got the number i
type Put is Data:
  Put{f: Func, i: U32}

# t with the number i for the function u of the name k, whose hash is h (Nm.Trie.put)
def Trie.number(t: Nm.Trie<Member>, +b: U32, +h: U32, +k: List<&2, Word(8n)>, +u: Nat, +i: U32) -> Nm.Trie<Member>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.node{h, k, None{}, Nm.Trie.empty{}, Nm.Trie.empty{}}
    case Nm.Trie.node{+j, +l, +m, +lo, +hi}:
      Nm.Put.if(Member, Nm.Node.has(j, l, h, k), Nm.Bit.is_zero(b),
        x => Nm.Trie.node{j, l, Member.numbered(m, u, i), lo, hi},
        x => Nm.Trie.node{j, l, m, Trie.number(lo, U32.shr(b), h, k, u, i), hi},
        x => Nm.Trie.node{j, l, m, lo, Trie.number(hi, U32.shr(b), h, k, u, i)})

# a: Home.hash(h)
def Homes.number(h: Nt.Home, +a: U32, u: Nat, i: U32, ms: Homes<Member>) -> Homes<Member>:
  match h ms:
    case Nt.Home.def{Nt.Side.call{}, k} Homes{cs, vs, ts}:
      Homes{Trie.number(cs, a, a, k, u, i), vs, ts}
    case Nt.Home.def{Nt.Side.value{}, k} Homes{cs, vs, ts}:
      Homes{cs, Trie.number(vs, a, a, k, u, i), ts}
    case Nt.Home.def{Nt.Side.tree{}, k} Homes{cs, vs, ts}:
      Homes{cs, vs, Trie.number(ts, a, a, k, u, i)}
    case Nt.Home.rt{} ms0:
      ms0

def Members.number(p: Put, ms: Homes<Member>) -> Homes<Member>:
  match p:
    case Put{Func{_, h, u, a, _, _, _, _}, i}:
      Homes.number(h, a, u, i, ms)

def Members.numbers(ps: List<&2, Put>, ms: Homes<Member>) -> Homes<Member>:
  match ps:
    case Nil{}:
      ms
    case Con{p, rest}:
      Members.numbers(rest, Members.number(p, ms))

# a function that is gone has no number
def Members.zero(fs: List<&2, Func>, ms: Homes<Member>) -> Homes<Member>:
  match fs:
    case Nil{}:
      ms
    case Con{f, rest}:
      Members.zero(rest, Members.number(Put{f, 0}, ms))

# Labels
# ------
#
# A label gets its number from the lowest 24 bits of its hash. Of the labels that have
# these bits in common, only the least one does: the others get small numbers, in the
# order of their names. There is seldom one. The first 64 numbers are the runtime's, and
# 2^26 - 1 is none.

# a label, and how many objects use it
type Use is Data:
  Use{k: List<&2, Word(8n)>, c: Nat}

def Use.cmp(a: Use, b: Use) -> Cmp:
  match a b:
    case Use{j, _} Use{k, _}:
      Name.cmp(j, k)

# cs: for the bits of a hash, the labels that have them, in their order; os: all that are
# not the first there, in their order
type Labels is Data:
  Labels{cs: Nm.Trie<List<&2, Use>>, os: List<&2, List<&2, Word(8n)>>}

def Labels.none() -> Labels:
  Labels{Nm.Trie.empty{}, Nil{}}

def Labels.others(ls: Labels) -> List<&2, List<&2, Word(8n)>>:
  match ls:
    case Labels{_, os}:
      os

def Label.cell(h: U32) -> U32:
  U32.and(h, 8388607)

# the labels with the bits c
def Labels.at(ls: Labels, +c: U32) -> List<&2, Use>:
  match ls:
    case Labels{cs, _}:
      Maybe.default(&2, List<&2, Use>, Nm.Trie.find(List<&2, Use>, cs, c, c, Nil{}), Nil{})

def Uses.names(us: List<&2, Use>) -> List<&2, List<&2, Word(8n)>>:
  match us:
    case Nil{}:
      Nil{}
    case Con{Use{k, _}, rest}:
      Con{k, Uses.names(rest)}

# the names after the first one
def Uses.rest(us: List<&2, Use>) -> List<&2, List<&2, Word(8n)>>:
  match us:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      Uses.names(rest)

def Names.sets(js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      ks
    case Con{j, rest}:
      Sorted.set(~List<&2, Word(8n)>, ~Name.cmp, Names.sets(rest, ks), j)

def Names.cuts(js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      ks
    case Con{j, rest}:
      Sorted.cut(~List<&2, Word(8n)>, ~Name.cmp, Names.cuts(rest, ks), j)

# the labels with the bits c are now vs, and were us
def Labels.put(+c: U32, us: List<&2, Use>, +vs: List<&2, Use>, ls: Labels) -> Labels:
  match ls:
    case Labels{cs, os}:
      Labels{Nm.Trie.put(List<&2, Use>, cs, c, c, Nil{}, Some{vs}), Names.sets(Uses.rest(vs), Names.cuts(Uses.rest(us), os))}

def Use.more(u: Maybe<&2, Use>, k: List<&2, Word(8n)>) -> Use:
  match u:
    case Some{Use{_, c}}:
      Use{k, 1n+c}
    case None{}:
      Use{k, 1n}

# us, when one object more uses k
def Uses.more(+us: List<&2, Use>, +k: List<&2, Word(8n)>) -> List<&2, Use>:
  Sorted.set(~Use, ~Use.cmp, us, Use.more(Sorted.find(~Use, ~Use.cmp, us, Use{k, 0n}), k))

def Uses.less.if(u: Maybe<&2, Use>, us: List<&2, Use>, +k: List<&2, Word(8n)>) -> List<&2, Use>:
  match u:
    case Some{Use{_, 1n+(1n+c)}}:
      Sorted.set(~Use, ~Use.cmp, us, Use{k, 1n+c})
    case _:
      Sorted.cut(~Use, ~Use.cmp, us, Use{k, 0n})

# us, when one object less does
def Uses.less(+us: List<&2, Use>, +k: List<&2, Word(8n)>) -> List<&2, Use>:
  Uses.less.if(Sorted.find(~Use, ~Use.cmp, us, Use{k, 0n}), us, k)

def Label.more(+c: U32, k: List<&2, Word(8n)>, +ls: Labels) -> Labels:
  +us = Labels.at(ls, c)
  Labels.put(c, us, Uses.more(us, k), ls)

def Label.less(+c: U32, k: List<&2, Word(8n)>, +ls: Labels) -> Labels:
  +us = Labels.at(ls, c)
  Labels.put(c, us, Uses.less(us, k), ls)

# one object more has the labels of t
def Labels.more(t: Nm.Trie<Ob.Place>, ls: Labels) -> Labels:
  match t:
    case Nm.Trie.empty{}:
      ls
    case Nm.Trie.node{_, +k, _, lo, hi}:
      Labels.more(hi, Labels.more(lo, Label.more(Label.cell(Nm.Name.hash(k)), k, ls)))

# one object less does
def Labels.less(t: Nm.Trie<Ob.Place>, ls: Labels) -> Labels:
  match t:
    case Nm.Trie.empty{}:
      ls
    case Nm.Trie.node{_, +k, _, lo, hi}:
      Labels.less(hi, Labels.less(lo, Label.less(Label.cell(Nm.Name.hash(k)), k, ls)))

def Label.index.if(here: Bool, i: U32, more: Unit -> U32) -> U32:
  match here:
    case True{}:
      i
    case False{}:
      more(Unit{})

# the number of k: 2^24 and its place in ks, when the place of the first one is i; 0 when it is none
# of them
def Label.index(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>, +i: U32) -> U32:
  match ks:
    case Nil{}:
      0
    case Con{j, rest}:
      Label.index.if(Sd.Name.is_eq(j, k), U32.or(16777216, i), u => Label.index(rest, k, U32.inc(i)))

def Uses.is_first(us: List<&2, Use>, k: List<&2, Word(8n)>) -> Bool:
  match us:
    case Nil{}:
      False{}
    case Con{Use{j, _}, _}:
      Sd.Name.is_eq(j, k)

# the number of the label k, whose hash is h
def Label.number(h: U32, +k: List<&2, Word(8n)>, +ls: Labels) -> U32:
  +c = Label.cell(h)
  Label.index.if(Uses.is_first(Labels.at(ls, c), k), U32.or(8388608, c), u => Label.index(Labels.others(ls), k, 0))

def Obj.labels(o: Ob.Obj) -> Nm.Trie<Ob.Place>:
  match o:
    case Ob.Obj{_, _, _, Ob.Tables{ls, _, _, _}}:
      ls

# Rows
# ----

def Table.fns(t: Nm.Trie<Ob.Place>, +ms: Nm.Trie<Member>) -> Ob.Row<Ob.Fns>:
  match t:
    case Nm.Trie.empty{}:
      Ob.Row.none{}
    case Nm.Trie.node{+h, k, _, lo, hi}:
      Ob.Row.node{Member.fns(Nm.Trie.find(Member, ms, h, h, k)), Table.fns(lo, ms), Table.fns(hi, ms)}

def Table.kinds(t: Nm.Trie<Ob.Place>, +ls: Labels) -> Ob.Row<U32>:
  match t:
    case Nm.Trie.empty{}:
      Ob.Row.none{}
    case Nm.Trie.node{h, k, _, lo, hi}:
      Ob.Row.node{Label.number(h, k, ls), Table.kinds(lo, ls), Table.kinds(hi, ls)}

def Tables.rows(t: Ob.Tables, ms: Homes<Member>, ls: Labels) -> Ob.Rows:
  match t ms:
    case Ob.Tables{tl, tc, tv, tt} Homes{cs, vs, ts}:
      Ob.Rows{Table.kinds(tl, ls), Table.fns(tc, cs), Table.fns(tv, vs), Table.fns(tt, ts)}

def Obj.tables(o: Ob.Obj) -> Ob.Tables:
  match o:
    case Ob.Obj{_, _, _, t}:
      t

# Hidden functions
# ----------------

def Place.is_eq(p: Ob.Place, q: Ob.Place) -> Bool:
  match p q:
    case Ob.Place.here{} Ob.Place.here{}:
      True{}
    case Ob.Place.lo{a} Ob.Place.lo{b}:
      Place.is_eq(a, b)
    case Ob.Place.hi{a} Ob.Place.hi{b}:
      Place.is_eq(a, b)
    case _ _:
      False{}

# whether the function u of the side s of the def at p can be named by a home whose own
# def, for its calls, is at q
def Place.may(s: Nt.Side, u: Nat, p: Ob.Place, q: Maybe<&2, Ob.Place>) -> Bool:
  match s u q:
    case Nt.Side.call{} 1n+_ Some{r}:
      Place.is_eq(p, r)
    case Nt.Side.call{} 1n+_ None{}:
      False{}
    case _ _ _:
      True{}

def Parts.keep(ps: List<&2, Ob.Part>, +q: Maybe<&2, Ob.Place>) -> Bool:
  match ps:
    case Nil{}:
      True{}
    case Con{Ob.Part.fn{s, p, u}, +rest}:
      Bool.and(Place.may(s, u, p, q), Parts.keep(rest, q))
    case Con{Ob.Part.fn_low{s, p, u}, +rest}:
      Bool.and(Place.may(s, u, p, q), Parts.keep(rest, q))
    case Con{_, rest}:
      Parts.keep(rest, q)

def Bodies.keep(bs: List<&2, Ob.Body>, +q: Maybe<&2, Ob.Place>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{Ob.Body{_, _, ps}, rest}:
      Bool.and(Parts.keep(ps, q), Bodies.keep(rest, q))

# the way to the name k in t, whatever place t has for it; b: the bits of its hash h that
# are left
def Table.way(t: Nm.Trie<Ob.Place>, +b: U32, +h: U32, +k: List<&2, Word(8n)>) -> Maybe<&2, Ob.Place>:
  match t:
    case Nm.Trie.empty{}:
      None{}
    case Nm.Trie.node{i, j, _, lo, hi}:
      Nm.Find.if(Ob.Place, Nm.Node.has(i, j, h, k), Nm.Bit.is_zero(b), Some{Ob.Place.here{}},
        u => Maybe.map(&2, Ob.Place, Ob.Place, p => Ob.Place.lo{p}, Table.way(lo, U32.shr(b), h, k)),
        u => Maybe.map(&2, Ob.Place, Ob.Place, p => Ob.Place.hi{p}, Table.way(hi, U32.shr(b), h, k)))

def Home.place(h: Nt.Home, t: Ob.Tables) -> Maybe<&2, Ob.Place>:
  match h t:
    case Nt.Home.def{Nt.Side.call{}, +k} Ob.Tables{_, cs, _, _}:
      +h0 = Nm.Name.hash(k)
      Table.way(cs, h0, h0, k)
    case _ _:
      None{}

# whether the object o of h names hidden functions of h only. All objects do; but the
# linker does not rest on it
def Home.keeps(h: Nt.Home, o: Ob.Obj) -> Bool:
  match o:
    case Ob.Obj{_, _, bs, t}:
      Bodies.keep(bs, Home.place(h, t))

# Programs
# --------

# the home h has the object p now, and had o before
type Edit is Data:
  Edit{h: Nt.Home, o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>}

def Maybe.labels(o: Maybe<&2, Ob.Obj>) -> Nm.Trie<Ob.Place>:
  match o:
    case Some{p}:
      Obj.labels(p)
    case None{}:
      Nm.Trie.empty{}

def Edits.labels(es: List<&2, Edit>, ls: Labels) -> Labels:
  match es:
    case Nil{}:
      ls
    case Con{Edit{_, o, p}, rest}:
      Edits.labels(rest, Labels.less(Maybe.labels(o), Labels.more(Maybe.labels(p), ls)))

def Edit.member(p: Maybe<&2, Ob.Obj>, m: Maybe<&2, Member>) -> Maybe<&2, Member>:
  match p:
    case Some{q}:
      Some{Member{q, Member.fns(m)}}
    case None{}:
      None{}

def Edits.members(es: List<&2, Edit>, +ms: Homes<Member>) -> Homes<Member>:
  match es:
    case Nil{}:
      ms
    case Con{Edit{+h, _, p}, rest}:
      Edits.members(rest, Homes.set(Member, h, Edit.member(p, Homes.get(Member, h, ms)), ms))

def Maybe.count(o: Maybe<&2, Ob.Obj>) -> Nat:
  match o:
    case Some{p}:
      Obj.count(p)
    case None{}:
      0n

# how many functions there are after the edits es, when there were n
def Edits.count(es: List<&2, Edit>, n: Nat) -> Nat:
  match es:
    case Nil{}:
      n
    case Con{Edit{_, o, p}, rest}:
      Edits.count(rest, Nat.sub(Nat.add(n, Maybe.count(p)), Maybe.count(o)))

def Maybe.funcs(h: Nt.Home, o: Maybe<&2, Ob.Obj>, r: List<&2, Func>) -> List<&2, Func>:
  match o:
    case Some{p}:
      Home.funcs(h, p, r)
    case None{}:
      r

# whether the words of two Part.eight are the same
def Eight.is_eq(a1: U32, b1: U32, c1: U32, d1: U32, e1: U32, f1: U32, g1: U32, h1: U32, a2: U32, b2: U32, c2: U32, d2: U32, e2: U32, f2: U32, g2: U32, h2: U32) -> Bool:
  Bool.and(Bool.and(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2))),
    Bool.and(Bool.and(U32.is_eq(e1, e2), U32.is_eq(f1, f2)), Bool.and(U32.is_eq(g1, g2), U32.is_eq(h1, h2))))

def Half.is_eq(a1: U32, b1: U32, c1: U32, d1: U32, a2: U32, b2: U32, c2: U32, d2: U32) -> Bool:
  Bool.and(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), Bool.and(U32.is_eq(c1, c2), U32.is_eq(d1, d2)))

# whether two parts are the same, the places of their names too
def Part.is_eq(p: Ob.Part, q: Ob.Part) -> Bool:
  match p q:
    case Ob.Part.four{a} Ob.Part.four{b}:
      U32.is_eq(a, b)
    case Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1} Ob.Part.eight{a2, b2, c2, d2, e2, f2, g2, h2}:
      Eight.is_eq(a1, b1, c1, d1, e1, f1, g1, h1, a2, b2, c2, d2, e2, f2, g2, h2)
    case Ob.Part.half{a1, b1, c1, d1} Ob.Part.half{a2, b2, c2, d2}:
      Half.is_eq(a1, b1, c1, d1, a2, b2, c2, d2)
    case Ob.Part.pair{a1, b1} Ob.Part.pair{a2, b2}:
      Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2))
    case Ob.Part.byte{a} Ob.Part.byte{b}:
      U32.is_eq(a, b)
    case Ob.Part.two{a} Ob.Part.two{b}:
      U32.is_eq(a, b)
    case Ob.Part.three{a} Ob.Part.three{b}:
      U32.is_eq(a, b)
    case Ob.Part.fn{s, a, u} Ob.Part.fn{t, b, v}:
      Same.if(Place.is_eq(a, b), x => Same.if(Nt.Side.is_eq(s, t), y => Nat.is_eq(u, v)))
    case Ob.Part.fn_low{s, a, u} Ob.Part.fn_low{t, b, v}:
      Same.if(Place.is_eq(a, b), x => Same.if(Nt.Side.is_eq(s, t), y => Nat.is_eq(u, v)))
    case Ob.Part.kind{a} Ob.Part.kind{b}:
      Place.is_eq(a, b)
    case Ob.Part.kind_low{a} Ob.Part.kind_low{b}:
      Place.is_eq(a, b)
    case Ob.Part.ctor{a, f, l} Ob.Part.ctor{b, g, m}:
      Same.if(Place.is_eq(a, b), x => Same.if(U32.is_eq(f, g), y => U32.is_eq(l, m)))
    case _ _:
      False{}

def Parts.are_eq(ps: List<&2, Ob.Part>, qs: List<&2, Ob.Part>) -> Bool:
  match ps qs:
    case Con{Ob.Part.four{a}, r} Con{Ob.Part.four{b}, s}:
      Same.if(U32.is_eq(a, b), x => Parts.are_eq(r, s))
    case Con{p, r} Con{q, s}:
      Same.if(Part.is_eq(p, q), x => Parts.are_eq(r, s))
    case Nil{} Nil{}:
      True{}
    case _ _:
      False{}

def Body.is_eq(b: Ob.Body, c: Ob.Body) -> Bool:
  match b c:
    case Ob.Body{t, m, ps} Ob.Body{s, n, qs}:
      Same.if(Nat.is_eq(m, n), x => Same.if(U32.is_eq(t, s), y => Parts.are_eq(ps, qs)))

def Bodies.news.if(same: Bool, f: Unit -> Func, r: List<&2, Func>) -> List<&2, Func>:
  match same:
    case True{}:
      r
    case False{}:
      Con{f(Unit{}), r}

# the functions bs of the home h, from the number u on, but for those that cs has at the same number; then r
def Bodies.news(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +h: Nt.Home, +a: U32, +m: Nat, +u: Nat, +ds: List<&2, U32>, r: List<&2, Func>) -> List<&2, Func>:
  match bs cs:
    case Nil{} _:
      r
    case Con{+b, rest} Nil{}:
      Con{Func{Func.hash(h, a, u), h, u, a, ds, Nat.add(List.length(&2, U32, ds), m), Body.room(b), b}, Bodies.news(rest, Nil{}, h, a, m, 1n+u, Digits.next(ds), r)}
    case Con{+b, rest} Con{c, more}:
      Bodies.news.if(Body.is_eq(b, c), x => Func{Func.hash(h, a, u), h, u, a, ds, Nat.add(List.length(&2, U32, ds), m), Body.room(b), b}, Bodies.news(rest, more, h, a, m, 1n+u, Digits.next(ds), r))

def Maybe.news(+h: Nt.Home, o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, r: List<&2, Func>) -> List<&2, Func>:
  match o p:
    case _ None{}:
      r
    case Some{e} Some{q}:
      Bodies.news(Obj.bodies(q), Obj.bodies(e), h, Home.hash(h), Home.length(h), 0n, [48], r)
    case None{} Some{q}:
      Home.funcs(h, q, r)

# the functions of the homes of the edits that are not what they were: the pages have the others
def Edits.sets(es: List<&2, Edit>) -> List<&2, Func>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Edit{h, o, p}, rest}:
      Maybe.news(h, o, p, Edits.sets(rest))

def Funcs.from.if(before: Bool, f: Func, r: List<&2, Func>) -> List<&2, Func>:
  match before:
    case True{}:
      r
    case False{}:
      Con{f, r}

def Func.number(f: Func) -> Nat:
  match f:
    case Func{_, _, u, _, _, _, _, _}:
      u

# those of fs from the number n on
def Funcs.from(fs: List<&2, Func>, +n: Nat) -> List<&2, Func>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{+f, rest}:
      Funcs.from.if(Nat.is_lt(Func.number(f), n), f, Funcs.from(rest, n))

def Edits.cuts.if(none: Bool, h: Nt.Home, o: Maybe<&2, Ob.Obj>, n: Nat, r: List<&2, Func>) -> List<&2, Func>:
  match none:
    case True{}:
      r
    case False{}:
      List.append(&2, Func, Funcs.from(Maybe.funcs(h, o, Nil{}), n), r)

# the functions that they had, and have no more
def Edits.cuts(es: List<&2, Edit>) -> List<&2, Func>:
  match es:
    case Nil{}:
      Nil{}
    case Con{Edit{h, +o, p}, rest}:
      +n = Maybe.count(p)
      Edits.cuts.if(Nat.is_le(Maybe.count(o), n), h, o, n, Edits.cuts(rest))

# a program with its numbers
type Linked is Data:
  Linked{
    # the object of the runtime, with the functions that start the program and the exports
    rt: Ob.Obj,
    ms: Homes<Member>, ls: Labels,
    # how many functions the homes have, and their pages
    n: Nat, t: Pages}

def Linked.empty() -> Linked:
  Linked{Ob.Obj.empty(), Homes.none(Member), Labels.none(), 0n, Pages.none{}}

def Linked.runtime(l: Linked) -> Ob.Obj:
  match l:
    case Linked{rt, _, _, _, _}:
      rt

def Linked.members(l: Linked) -> Homes<Member>:
  match l:
    case Linked{_, ms, _, _, _}:
      ms

def Linked.labels(l: Linked) -> Labels:
  match l:
    case Linked{_, _, ls, _, _}:
      ls

def Linked.count(l: Linked) -> Nat:
  match l:
    case Linked{_, _, _, n, _}:
      n

def Linked.pages(l: Linked) -> Pages:
  match l:
    case Linked{_, _, _, _, t}:
      t

def Linked.form(l: Linked) -> Form:
  Form.of(U32.from_nat(Linked.count(l)))

# how many pages it has
def Linked.width(l: Linked) -> U32:
  Form.count(Linked.form(l))

def Linked.layout(+l: Linked) -> Layout:
  Layout{U32.from_nat(Runtime.end(Linked.runtime(l))), Form.places(Linked.form(l))}

# the part of the functions that found no place in their page
def Linked.over(+l: Linked) -> Part:
  +b = Linked.width(l)
  Part{U32.inc(b), Layout.at(Linked.layout(l), b), Funcs.slots(Pages.over(Linked.pages(l), Nil{}), Nil{})}

# Long names
# ----------

# whether the names of these functions can be full: they take fewer than 2^26 bytes, and an
# eighth of them is at most 2^17 more than their code. Else the names are short (Naming)
def Sum.is_full(s: Sum) -> Bool:
  match s:
    case Sum{size, _, _, +names, _, _, _}:
      Bool.and(U32.is_lt(names, 67108864), U32.is_le(U32.shrn(names, 3n), U32.add(131072, U32.from_nat(size))))

# of all functions but the runtime's
def Linked.defs(+l: Linked) -> Sum:
  Sum.add(Pages.sum(Linked.pages(l)), Part.sum(Linked.over(l)))

def Linked.is_full(+l: Linked) -> Bool:
  Sum.is_full(Linked.defs(l))

# Steps
# -----

def Slot.is_same(s: Slot, t: Slot) -> Bool:
  match s t:
    case Slot.free{} Slot.free{}:
      True{}
    case Slot.fn{+f} Slot.fn{+g}:
      Bool.and(Func.same(f, g), U32.is_eq(Func.type(f), Func.type(g)))
    case _ _:
      False{}

def Slot.put(same: Bool, t: Slot, i: U32, r: List<&2, Put>) -> List<&2, Put>:
  match same t:
    case False{} Slot.fn{f}:
      Con{Put{f, i}, r}
    case _ _:
      r

# the functions of ts that are not where they were, in ss, with their numbers; then r. i:
# the first number
def Slots.puts(ss: List<&2, Slot>, ts: List<&2, Slot>, +i: U32, r: List<&2, Put>) -> List<&2, Put>:
  match ss ts:
    case _ Nil{}:
      r
    case Nil{} Con{t, more}:
      Slot.put(False{}, t, i, Slots.puts(Nil{}, more, U32.inc(i), r))
    case Con{s, rest} Con{+t, more}:
      Slot.put(Slot.is_same(s, t), t, i, Slots.puts(rest, more, U32.inc(i), r))

# the numbers of the page at t, when there is one
def Pages.slots(t: Pages) -> Maybe<&2, List<&2, Slot>>:
  match t:
    case Pages.page{_, p}:
      Some{Page.slots(p)}
    case _:
      None{}

def Slots.or(ss: Maybe<&2, List<&2, Slot>>) -> List<&2, Slot>:
  match ss:
    case Some{ss0}:
      ss0
    case None{}:
      Nil{}

# those of the pages u, which were t before the changes cs, then r
def Pages.puts(d: Nat, t: Pages, u: Pages, cs: Changes, +a: U32, +y: Layout, r: List<&2, Put>) -> List<&2, Put>:
  match d cs:
    case _ Changes.none{}:
      r
    case 0n _:
      Slots.puts(Slots.or(Pages.slots(t)), Slots.or(Pages.slots(u)), Layout.at(y, a), r)
    case 1n++e +c0:
      +t0 = t
      +u0 = u
      Pages.puts(e, Pages.lo(t0), Pages.lo(u0), Changes.lo(c0), a, y, Pages.puts(e, Pages.hi(t0), Pages.hi(u0), Changes.hi(c0), U32.add(a, U32.shln(1, e)), y, r))

def Part.slots(p: Part) -> List<&2, Slot>:
  match p:
    case Part{_, _, ss}:
      ss

def Part.old.if(same: Bool, ss: List<&2, Slot>) -> Maybe<&2, List<&2, Slot>>:
  match same:
    case True{}:
      Some{ss}
    case False{}:
      None{}

# the numbers of the part p, when q has the same place among the parts and the same first
# number. A program without numbers has no parts
def Part.old(p: Part, q: Part) -> Maybe<&2, List<&2, Slot>>:
  match p q:
    case Part{j, +i, ss} Part{k, x, _}:
      Part.old.if(Bool.and(Bool.not(U32.is_zero(i)), Bool.and(U32.is_eq(j, k), U32.is_eq(i, x))), ss)

def Part.puts(p: Part, +q: Part, r: List<&2, Put>) -> List<&2, Put>:
  match q:
    case Part{_, i, ts}:
      Slots.puts(Slots.or(Part.old(p, q)), ts, i, r)

# the program l after the edits es, from o: ps: the functions with a new number; cs: the
# changes of the pages
type Step is Data:
  Step{o: Linked, l: Linked, es: List<&2, Edit>, ps: List<&2, Put>, cs: Changes}

def Step.linked(s: Step) -> Linked:
  match s:
    case Step{_, l, _, _, _}:
      l

# l, where the functions ps have their new numbers
def Linked.numbered(l: Linked, ps: List<&2, Put>) -> Linked:
  match l:
    case Linked{rt, ms, ls, n, t}:
      Linked{rt, Members.numbers(ps, ms), ls, n, t}

def Linked.puts(+o: Linked, +l: Linked, cs: Changes, deep: Nat) -> List<&2, Put>:
  Pages.puts(deep, Linked.pages(o), Linked.pages(l), cs, 0, Linked.layout(l), Part.puts(Linked.over(o), Linked.over(l), Nil{}))

def Step.of(+o: Linked, +l: Linked, es: List<&2, Edit>, +cs: Changes, deep: Nat) -> Step:
  +ps = Linked.puts(o, l, cs, deep)
  Step{o, Linked.numbered(l, ps), es, ps, cs}

# the pages t of the program l after the changes cs
def Linked.with(l: Linked, +t: Pages, +cs: Changes, +deep: Nat) -> Linked:
  match l:
    case Linked{+rt, ms, ls, +n, _}:
      +f = Form.of(U32.from_nat(n))
      Linked{rt, ms, ls, n, Pages.change(deep, t, cs, U32.to_nat(Form.count(f)), 0, Layout{U32.from_nat(Runtime.end(rt)), Form.places(f)}, deep)}

# o with the runtime rt after the edits es, but for the pages and the numbers
def Linked.edited(o: Linked, +rt: Ob.Obj, +es: List<&2, Edit>) -> Linked:
  match o:
    case Linked{old, ms, ls, n, t}:
      Linked{rt, Members.zero(Edits.cuts(es), Edits.members(es, ms)), Labels.less(Obj.labels(old), Labels.more(Obj.labels(rt), Edits.labels(es, ls))), Edits.count(es, n), t}

def Step.on(+o: Linked, +l: Linked, +es: List<&2, Edit>, +deep: Nat) -> Step:
  +cs = Pages.changes(Linked.pages(o), Linked.width(o), Linked.width(l), Edits.cuts(es), Edits.sets(es), deep)
  Step.of(o, Linked.with(l, Linked.pages(o), cs, deep), es, cs, deep)

def Layout.is_eq(y: Layout, z: Layout) -> Bool:
  match y z:
    case Layout{r, v} Layout{s, w}:
      Bool.and(U32.is_eq(r, s), Nat.is_eq(v, w))

# the homes of the names in t that are in ms, then r
def Trie.homes(+s: Nt.Side, t: Nm.Trie<Member>, +ms: Homes<Member>, r: List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, _, lo, hi}:
      Con{Nt.Home.def{s, k}, Trie.homes(s, lo, ms, Trie.homes(s, hi, ms, r))}

def Homes.all(+ms: Homes<Member>) -> List<&2, Nt.Home>:
  match ms:
    case Homes{+cs, +vs, +ts}:
      Trie.homes(Nt.Side.call{}, cs, Homes{cs, vs, ts}, Trie.homes(Nt.Side.value{}, vs, Homes{cs, vs, ts}, Trie.homes(Nt.Side.tree{}, ts, Homes{cs, vs, ts}, Nil{})))

def Homes.once.if(has: Bool, +h: Nt.Home, t: Homes<Unit>, next: Homes<Unit> -> List<&2, Nt.Home>) -> List<&2, Nt.Home>:
  match has:
    case True{}:
      next(t)
    case False{}:
      Con{h, next(Homes.set(Unit, h, Some{Unit{}}, t))}

# the homes hs but for those of t, each of them once
def Homes.once(hs: List<&2, Nt.Home>, +t: Homes<Unit>) -> List<&2, Nt.Home>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      Homes.once.if(Maybe.is_some(&2, Unit, Homes.get(Unit, h, t)), h, t, u => Homes.once(rest, u))

# the edits that make the homes hs of ms out of nothing
def Homes.edits(hs: List<&2, Nt.Home>, +ms: Homes<Member>) -> List<&2, Edit>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{+h, rest}:
      Con{Edit{h, None{}, Member.obj(Homes.get(Member, h, ms))}, Homes.edits(rest, ms)}

# the program m, from no program
def Step.whole(+m: Linked, +es: List<&2, Edit>, deep: Nat) -> Step:
  Step.on(Linked.empty(), Linked.edited(Linked.empty(), Linked.runtime(m), es), es, deep)

# the program m, which is made again
def Step.anew(+m: Linked, deep: Nat) -> Step:
  Step.whole(m, Homes.edits(Homes.once(Homes.all(Linked.members(m)), Homes.none(Unit)), Linked.members(m)), deep)

def Step.if(same: Bool, l: Linked, +m: Linked, es: List<&2, Edit>, deep: Nat) -> Step:
  match same:
    case True{}:
      Step.on(l, m, es, deep)
    case False{}:
      Step.anew(m, deep)

# whether the names of the other functions stay as they are. A short name is a number of
# another page, so with short names before or after the step all of them can change
def Step.keeps(s: Step) -> Bool:
  match s:
    case Step{+o, l, _, _, _}:
      Bool.or(Nat.is_eq(Linked.count(o), 0n), Bool.and(Linked.is_full(o), Linked.is_full(l)))

def Step.again(keeps: Bool, s: Step, deep: Nat) -> Step:
  match keeps:
    case True{}:
      s
    case False{}:
      Step.anew(Step.linked(s), deep)

# the program l with the runtime rt after the edits es. It is made again when the first
# number of the pages or their size is another one, and when the names are short
def Linked.step(+l: Linked, rt: Ob.Obj, +es: List<&2, Edit>) -> Step:
  +m = Linked.edited(l, rt, es)
  +s = Step.if(Bool.or(Nat.is_eq(Linked.count(l), 0n), Layout.is_eq(Linked.layout(l), Linked.layout(m))), l, m, es, Pages.depth())
  Step.again(Step.keeps(s), s, Pages.depth())

# Names
# -----
#
# The last section is the custom section "name", which engines and their tools read
# (WASM spec, appendix 7.4.1). It gives each function a name that says where it comes
# from: the function 3 of the calls of the def k is k:3, that of its value is k=3, that
# of its plain code is k~3, and one of the compiler's own is rt(3). A def can have any
# name, but the end of the name tells them apart.

# the number ds as one reads it, then r
def Digits.put(ds: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ds:
    case Nil{}:
      r
    case Con{d, rest}:
      Digits.put(rest, By.Put(d, r))

# :, = and ~
def Side.sign(s: Nt.Side) -> U32:
  match s:
    case Nt.Side.call{}:
      58
    case Nt.Side.value{}:
      61
    case Nt.Side.tree{}:
      126

# the name of the function ds of h, then r
def Home.name(h: Nt.Home, ds: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match h:
    case Nt.Home.def{s, k}:
      List.append(&2, Word(8n), k, By.Put(Side.sign(s), Digits.put(ds, r)))
    case Nt.Home.rt{}:
      By.Puts([114, 116, 40], Digits.put(ds, By.Put(41, r)))

# the numbers of the functions ss and their names, then r. i: the first number
def Slots.names(ss: List<&2, Slot>, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{Slot.fn{Func{_, h, _, _, ds, m, _, _}}, rest}:
      By.Uleb(i, By.Uleb.nat(m, Home.name(h, ds, Slots.names(rest, U32.inc(i), r))))
    case Con{Slot.free{}, rest}:
      Slots.names(rest, U32.inc(i), r)

# how a program names its functions
type Naming is Data:
  Naming.full{}
  # only the function 0 of a def's home has a full name. Each other one has the number of
  # that one in the module, in decimal digits: a full name of a def's function has a sign
  # in it, so it is not a number. The runtime's functions keep their names, which are
  # short. ms: the homes with their numbers
  Naming.short{ms: Homes<Member>}

def Naming.if(full: Bool, ms: Homes<Member>) -> Naming:
  match full:
    case True{}:
      Naming.full{}
    case False{}:
      Naming.short{ms}

def Linked.naming(+l: Linked) -> Naming:
  Naming.if(Linked.is_full(l), Linked.members(l))

def Digits.one(one: Bool) -> List<&2, U32>:
  match one:
    case True{}:
      [49]
    case False{}:
      Nil{}

# the digits of 2 * n, or of 2 * n + 1. ds: those of n
def Digits.twice(ds: List<&2, U32>, one: Bool) -> List<&2, U32>:
  match ds:
    case Nil{}:
      Digits.one(one)
    case Con{+d, rest}:
      +x = U32.add(U32.add(d, U32.sub(d, 48)), Bool.to_u32(one))
      +more = U32.is_lt(57, x)
      Con{Bool.pick(U32, more, U32.sub(x, 10), x), Digits.twice(rest, more)}

# the digits of the number that the n lowest bits of x are
def Bits.digits(n: Nat, +x: U32) -> List<&2, U32>:
  match n:
    case 0n:
      [48]
    case 1n+p:
      Digits.twice(Bits.digits(p, U32.shr(x)), Bool.not(Nm.Bit.is_zero(x)))

# the function u of the home h, which has a short name: the digits of its number; None{}: it
# has its full name. a: Home.hash(h)
def Short.digits(h: Nt.Home, u: Nat, +a: U32, ms: Homes<Member>) -> Maybe<&2, List<&2, U32>>:
  match h u:
    case Nt.Home.def{s, k} 1n+_:
      Some{Bits.digits(32n, Ob.Fns.at(Member.fns(Nm.Trie.find(Member, Homes.side(Member, s, ms), a, a, k)), 0n))}
    case _ _:
      None{}

# a name with its size, then r. ds, m: the digits of the function's own number and how many
# bytes the full name has
def Short.name(q: Maybe<&2, List<&2, U32>>, h: Nt.Home, ds: List<&2, U32>, m: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match q:
    case Some{+es}:
      By.Uleb.nat(List.length(&2, U32, es), Digits.put(es, r))
    case None{}:
      By.Uleb.nat(m, Home.name(h, ds, r))

def Short.size(q: Maybe<&2, List<&2, U32>>, m: Nat) -> Nat:
  match q:
    case Some{es}:
      Sized.room(List.length(&2, U32, es))
    case None{}:
      Sized.room(m)

# as Slots.names, with short names
def Slots.short(ss: List<&2, Slot>, +i: U32, +ms: Homes<Member>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{Slot.fn{Func{_, +h, u, a, ds, m, _, _}}, rest}:
      By.Uleb(i, Short.name(Short.digits(h, u, a, ms), h, ds, m, Slots.short(rest, U32.inc(i), ms, r)))
    case Con{Slot.free{}, rest}:
      Slots.short(rest, U32.inc(i), ms, r)

def Slots.short.size(ss: List<&2, Slot>, +i: U32, +ms: Homes<Member>) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Slot.fn{Func{_, h, u, a, _, m, _, _}}, rest}:
      Nat.add(Nat.add(Uleb.room(i), Short.size(Short.digits(h, u, a, ms), m)), Slots.short.size(rest, U32.inc(i), ms))
    case Con{Slot.free{}, rest}:
      Slots.short.size(rest, U32.inc(i), ms)

def Slots.named(ss: List<&2, Slot>, i: U32, n: Naming, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case Naming.full{}:
      Slots.names(ss, i, r)
    case Naming.short{ms}:
      Slots.short(ss, i, ms, r)

def Slots.types(ss: List<&2, Slot>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{Slot.fn{f}, rest}:
      By.Uleb(Func.type(f), Slots.types(rest, r))
    case Con{Slot.free{}, rest}:
      By.Uleb(0, Slots.types(rest, r))

# their numbers
def Slots.entries(ss: List<&2, Slot>, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{_, rest}:
      By.Uleb(i, Slots.entries(rest, U32.inc(i), r))

# Patches
# -------
#
# The host keeps the module as arrays of pieces, and gets only those that an edit
# changes. A piece has a kind k and an index i. The module is the pieces of these kinds,
# one kind after the other: A (all before the types), T (the types of the functions of a
# part), E (the tables), X (the entries of a part in the table), C (the head of the code),
# F (a function), H (the head of the names), M (the names of a part). N says how many
# functions there are, and P how many parts.

type Patch is Data:
  Patch.count{n: U32, p: U32}
  Patch.start{top: U32, n: Nat, tz: Nat}
  Patch.table{n: Nat, a: Nat, z: Nat}
  Patch.code{n: Nat, size: Nat}
  Patch.names{k: Nat, z: Nat}
  Patch.part{p: Part, n: Naming}
  Patch.fn{i: U32, b: Ob.Body, t: Ob.Rows}

def Put.number(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(x, By.Put(U32.shrn(x, 8n), By.Put(U32.shrn(x, 16n), By.Put(U32.shrn(x, 24n), r))))

type Piece is Data:
  Piece{k: U32, i: U32, bs: List<&2, Word(8n)>}

# the bytes of a piece: its kind, its index, how many bytes it has, and these; then r
def Piece.put(p: Piece, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Piece{k, i, +bs}:
      By.Put(k, Put.number(i, Put.number(U32.from_nat(List.length(&2, Word(8n), bs)), List.append(&2, Word(8n), bs, r))))

# all up to the types of the n functions, which take tz bytes. top: the largest type
def Head.start(top: U32, n: Nat, tz: Nat) -> List<&2, Word(8n)>:
  Md.Module.start(U32.to_nat(top), n, tz, Nil{})

# the sections after them, up to the entries of the table, which take z bytes. a: the
# number of alloc
def Head.table(n: Nat, +a: Nat, z: Nat) -> List<&2, Word(8n)>:
  Md.Module.table(n, a, 1n+a, z, Nil{})

def Head.code(n: Nat, size: Nat) -> List<&2, Word(8n)>:
  Md.Module.code(n, size, Nil{})

# what comes before the names of the k functions, which take z bytes
def Head.names(+k: Nat, z: Nat) -> List<&2, Word(8n)>:
  Md.Names.head(Nat.add(Uleb.room(U32.from_nat(k)), z), By.Uleb.nat(k, Nil{}))

# the pieces of a patch
def Patch.pieces(p: Patch) -> List<&2, Piece>:
  match p:
    case Patch.count{n, q}:
      [Piece{78, n, Nil{}}, Piece{80, q, Nil{}}]
    case Patch.start{top, n, tz}:
      [Piece{65, 0, Head.start(top, n, tz)}]
    case Patch.table{n, a, z}:
      [Piece{69, 0, Head.table(n, a, z)}]
    case Patch.code{n, size}:
      [Piece{67, 0, Head.code(n, size)}]
    case Patch.names{k, z}:
      [Piece{72, 0, Head.names(k, z)}]
    case Patch.part{Part{+j, +i, +ss}, n}:
      [Piece{84, j, Slots.types(ss, Nil{})}, Piece{88, j, Slots.entries(ss, i, Nil{})}, Piece{77, j, Slots.named(ss, i, n, Nil{})}]
    case Patch.fn{i, b, t}:
      [Piece{70, i, Ob.Body.bytes(b, t, Nil{})}]

def Pieces.put(ps: List<&2, Piece>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{p, rest}:
      Piece.put(p, Pieces.put(rest, r))

# the bytes of its pieces, then r. The code of a function is long, and its size is known:
# it goes out at once
def Patch.put(p: Patch, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Patch.fn{i, +b, t}:
      By.Put(70, Put.number(i, Put.number(U32.from_nat(Body.room(b)), Ob.Body.bytes(b, t, r))))
    case p0:
      Pieces.put(Patch.pieces(p0), r)

# about how many bytes it is
def Patch.room(p: Patch) -> Nat:
  match p:
    case Patch.fn{_, b, _}:
      Nat.add(9n, Body.room(b))
    case Patch.part{_, _}:
      U32.to_nat(4000)
    case _:
      U32.to_nat(400)

def Rows.none() -> Ob.Rows:
  Ob.Rows{Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}}

def Free.patch(i: U32) -> Patch:
  Patch.fn{i, Ob.Body.filler(), Rows.none()}

def Slot.free.if(same: Bool, t: Slot, i: U32, r: List<&2, Patch>) -> List<&2, Patch>:
  match same t:
    case False{} Slot.free{}:
      Con{Free.patch(i), r}
    case _ _:
      r

# the numbers of ts that are free, and were not in ss; then r
def Slots.frees(ss: List<&2, Slot>, ts: List<&2, Slot>, +i: U32, r: List<&2, Patch>) -> List<&2, Patch>:
  match ss ts:
    case _ Nil{}:
      r
    case Nil{} Con{t, more}:
      Slot.free.if(False{}, t, i, Slots.frees(Nil{}, more, U32.inc(i), r))
    case Con{s, rest} Con{+t, more}:
      Slot.free.if(Slot.is_same(s, t), t, i, Slots.frees(rest, more, U32.inc(i), r))

def Slots.are_same(ss: List<&2, Slot>, ts: List<&2, Slot>) -> Bool:
  match ss ts:
    case Nil{} Nil{}:
      True{}
    case Con{s, +rest} Con{t, +more}:
      Bool.and(Slot.is_same(s, t), Slots.are_same(rest, more))
    case _ _:
      False{}

def Part.patch.if(same: Bool, ss: List<&2, Slot>, q: Part, n: Naming, r: List<&2, Patch>) -> List<&2, Patch>:
  match same q:
    case True{} _:
      r
    case False{} Part{j, +i, +ts}:
      Con{Patch.part{Part{j, i, ts}, n}, Slots.frees(ss, ts, i, r)}

# what changes at the part q, whose numbers were ss, but for the functions; then r. None{}:
# the part is new. n: how the functions are named
def Part.patch(ss: Maybe<&2, List<&2, Slot>>, +q: Part, n: Naming, r: List<&2, Patch>) -> List<&2, Patch>:
  match ss:
    case Some{+ss0}:
      Part.patch.if(Slots.are_same(ss0, Part.slots(q)), ss0, q, n, r)
    case None{}:
      Part.patch.if(False{}, Nil{}, q, n, r)

# the same for a page, when it is there
def Page.patch(ts: Maybe<&2, List<&2, Slot>>, ss: Maybe<&2, List<&2, Slot>>, j: U32, i: U32, n: Naming, r: List<&2, Patch>) -> List<&2, Patch>:
  match ts:
    case Some{ts0}:
      Part.patch(ss, Part{j, i, ts0}, n, r)
    case None{}:
      r

# the same for the pages u, which were t before the changes cs
def Pages.patches(d: Nat, t: Pages, u: Pages, cs: Changes, +a: U32, +y: Layout, +n: Naming, r: List<&2, Patch>) -> List<&2, Patch>:
  match d cs:
    case _ Changes.none{}:
      r
    case 0n _:
      Page.patch(Pages.slots(u), Pages.slots(t), U32.inc(a), Layout.at(y, a), n, r)
    case 1n++e +c0:
      +t0 = t
      +u0 = u
      Pages.patches(e, Pages.lo(t0), Pages.lo(u0), Changes.lo(c0), a, y, n, Pages.patches(e, Pages.hi(t0), Pages.hi(u0), Changes.hi(c0), U32.add(a, U32.shln(1, e)), y, n, r))

# Functions that are not what they were
# -------------------------------------

# whether the parts ps with the numbers of t and the parts qs with those of u are the
# same bytes. When they are not cut in the same way, this says no
def Parts.same(ps: List<&2, Ob.Part>, qs: List<&2, Ob.Part>, +t: Ob.Rows, +u: Ob.Rows) -> Bool:
  match ps qs:
    case Nil{} Nil{}:
      True{}
    case Con{Ob.Part.four{a}, +ps2} Con{Ob.Part.four{b}, +qs2}:
      Same.if(U32.is_eq(a, b), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.eight{a1, b1, c1, d1, e1, f1, g1, h1}, +ps2} Con{Ob.Part.eight{a2, b2, c2, d2, e2, f2, g2, h2}, +qs2}:
      Same.if(Eight.is_eq(a1, b1, c1, d1, e1, f1, g1, h1, a2, b2, c2, d2, e2, f2, g2, h2), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.half{a1, b1, c1, d1}, +ps2} Con{Ob.Part.half{a2, b2, c2, d2}, +qs2}:
      Same.if(Half.is_eq(a1, b1, c1, d1, a2, b2, c2, d2), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.pair{a1, b1}, +ps2} Con{Ob.Part.pair{a2, b2}, +qs2}:
      Same.if(Bool.and(U32.is_eq(a1, a2), U32.is_eq(b1, b2)), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.byte{a}, +ps2} Con{Ob.Part.byte{b}, +qs2}:
      Same.if(U32.is_eq(a, b), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.two{a}, +ps2} Con{Ob.Part.two{b}, +qs2}:
      Same.if(U32.is_eq(a, b), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.three{a}, +ps2} Con{Ob.Part.three{b}, +qs2}:
      Same.if(U32.is_eq(a, b), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.fn{r, p, x}, +ps2} Con{Ob.Part.fn{s, q, y}, +qs2}:
      Same.if(U32.is_eq(Ob.Rows.fn(r, p, x, t), Ob.Rows.fn(s, q, y, u)), z => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.fn_low{r, p, x}, +ps2} Con{Ob.Part.fn_low{s, q, y}, +qs2}:
      Same.if(U32.is_eq(Ob.Rows.fn(r, p, x, t), Ob.Rows.fn(s, q, y, u)), z => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.kind{p}, +ps2} Con{Ob.Part.kind{q}, +qs2}:
      Same.if(U32.is_eq(Ob.Rows.kind(p, t), Ob.Rows.kind(q, u)), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.kind_low{p}, +ps2} Con{Ob.Part.kind_low{q}, +qs2}:
      Same.if(U32.is_eq(Ob.Rows.kind(p, t), Ob.Rows.kind(q, u)), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.ctor{p, f, a}, +ps2} Con{Ob.Part.ctor{q, g, b}, +qs2}:
      Same.if(Bool.and(U32.is_eq(Ob.Rows.kind(p, t), Ob.Rows.kind(q, u)), Bool.and(U32.is_eq(f, g), U32.is_eq(a, b))), y => Parts.same(ps2, qs2, t, u))
    case _ _:
      False{}

def Body.same(b: Ob.Body, c: Ob.Body, t: Ob.Rows, u: Ob.Rows) -> Bool:
  match b c:
    case Ob.Body{_, m, ps} Ob.Body{_, n, qs}:
      Same.if(Nat.is_eq(m, n), x => Parts.same(ps, qs, t, u))

# the numbers of the functions of a home: the runtime's are their own
type Numbers is Data:
  Numbers.of{ns: Ob.Fns}
  Numbers.all{}

def Numbers.at(ns: Numbers, u: Nat) -> U32:
  match ns:
    case Numbers.of{t}:
      Ob.Fns.at(t, u)
    case Numbers.all{}:
      U32.from_nat(u)

def Body.patch(same: Bool, i: U32, b: Ob.Body, t: Ob.Rows, r: List<&2, Patch>) -> List<&2, Patch>:
  match same:
    case True{}:
      r
    case False{}:
      Con{Patch.fn{i, b, t}, r}

# the functions bs of a home, from the number u on, but for those that are where they were
# and the same bytes. cs, ms, s: what the home had before
def Bodies.patches(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +u: Nat, +ns: Numbers, +ms: Numbers, +t: Ob.Rows, +s: Ob.Rows, r: List<&2, Patch>) -> List<&2, Patch>:
  match bs cs:
    case Nil{} _:
      r
    case Con{b, rest} Nil{}:
      Con{Patch.fn{Numbers.at(ns, u), b, t}, Bodies.patches(rest, Nil{}, 1n+u, ns, ms, t, s, r)}
    case Con{+b, rest} Con{c, more}:
      +i = Numbers.at(ns, u)
      Body.patch(Same.if(U32.is_eq(i, Numbers.at(ms, u)), x => Body.same(b, c, t, s)), i, b, t, Bodies.patches(rest, more, 1n+u, ns, ms, t, s, r))

# the numbers of the names in the tables of the object o, in the program l
def Linked.rows(o: Ob.Obj, l: Linked) -> Ob.Rows:
  match l:
    case Linked{_, ms, ls, _, _}:
      Tables.rows(Obj.tables(o), ms, ls)

# what the functions of a home are, and their numbers
type Code is Data:
  Code{bs: List<&2, Ob.Body>, ns: Numbers, t: Ob.Rows}

def Member.code(m: Maybe<&2, Member>, l: Linked) -> Code:
  match m:
    case Some{Member{+o, ns}}:
      Code{Obj.bodies(o), Numbers.of{ns}, Linked.rows(o, l)}
    case None{}:
      Code{Nil{}, Numbers.all{}, Rows.none()}

def Home.code(h: Nt.Home, +l: Linked) -> Code:
  match h:
    case Nt.Home.rt{}:
      +o = Linked.runtime(l)
      Code{Obj.bodies(o), Numbers.all{}, Linked.rows(o, l)}
    case Nt.Home.def{s, k}:
      Member.code(Homes.get(Member, Nt.Home.def{s, k}, Linked.members(l)), l)

def Code.patches(c: Code, d: Code, r: List<&2, Patch>) -> List<&2, Patch>:
  match c d:
    case Code{bs, ns, t} Code{cs, ms, s}:
      Bodies.patches(bs, cs, 0n, ns, ms, t, s, r)

# the functions of the homes hs in l that are not what they were in o, then r
def Homes.patches(hs: List<&2, Nt.Home>, +o: Linked, +l: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Code.patches(Home.code(h, l), Home.code(h, o), Homes.patches(rest, o, l, r))

# Programs as bytes
# -----------------

# the part of the runtime
def Linked.first(l: Linked) -> Part:
  Part{0, 0, Runtime.slots(Linked.runtime(l))}

# the parts after it
def Linked.tail(+l: Linked) -> List<&2, Part>:
  Pages.parts(Pages.depth(), Linked.pages(l), 0, Linked.layout(l), [Linked.over(l)])

def Linked.parts(+l: Linked) -> List<&2, Part>:
  Con{Linked.first(l), Linked.tail(l)}

def Parts.short.size(ps: List<&2, Part>, +ms: Homes<Member>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Part{_, i, ss}, rest}:
      Nat.add(Slots.short.size(ss, i, ms), Parts.short.size(rest, ms))

# how many bytes the names of all functions but the runtime's take, when their sum is s
def Sum.names(full: Bool, s: Sum, +l: Linked) -> Nat:
  match full s:
    case True{} Sum{_, _, _, names, _, _, _}:
      U32.to_nat(names)
    case False{} _:
      Parts.short.size(Linked.tail(l), Linked.members(l))

# s: the sum of all functions; z: how many bytes their names take in the module
type Total is Data:
  Total{s: Sum, z: Nat}

def Total.sum(t: Total) -> Sum:
  match t:
    case Total{s, _}:
      s

# the names of the runtime are the same in both cases
# ss: the numbers of the runtime
def Linked.total.of(+ss: List<&2, Slot>, +l: Linked) -> Total:
  +s = Linked.defs(l)
  Total{Sum.add(Slots.sum(ss, 0), s), Nat.add(Slots.short.size(ss, 0, Linked.members(l)), Sum.names(Sum.is_full(s), s, l))}

def Linked.total(+l: Linked) -> Total:
  Linked.total.of(Runtime.slots(Linked.runtime(l)), l)

def Linked.sum(ss: List<&2, Slot>, +l: Linked) -> Sum:
  Sum.add(Slots.sum(ss, 0), Linked.defs(l))

# how many numbers there are
def Linked.size(+l: Linked) -> Nat:
  +f = Linked.form(l)
  Nat.add(Runtime.end(Linked.runtime(l)), Nat.add(Nat.mul(U32.to_nat(Form.count(f)), Pages.half(Form.places(f))), Part.size(Linked.over(l))))

# how many functions there are at them
def Linked.funcs(+l: Linked) -> Nat:
  Nat.add(Obj.count(Linked.runtime(l)), Linked.count(l))

# the number of the export alloc, the last function of the runtime but three
def Linked.alloc(l: Linked) -> Nat:
  Nat.sub(Obj.count(Linked.runtime(l)), 4n)

# m: how many numbers there were; 0 for no program
def Start.is_same(s: Sum, t: Sum, +m: Nat, +n: Nat) -> Bool:
  match s t:
    case Sum{_, x, _, _, p, _, _} Sum{_, y, _, _, q, _, _}:
      Bool.and(Bool.and(Bool.not(Nat.is_eq(m, 0n)), Nat.is_eq(m, n)), Bool.and(Nat.is_eq(x, y), U32.is_eq(p, q)))

def Start.patch(same: Bool, s: Sum, n: Nat, r: List<&2, Patch>) -> List<&2, Patch>:
  match same s:
    case True{} _:
      r
    case False{} Sum{_, tz, _, _, top, _, _}:
      Con{Patch.start{top, n, tz}, r}

# the heads of a program of p parts and n numbers with the sums t and k functions; a: the
# number of alloc
def Heads.patches(t: Total, +n: Nat, p: U32, k: Nat, a: Nat, r: List<&2, Patch>) -> List<&2, Patch>:
  match t:
    case Total{Sum{size, _, es, _, _, _, _}, z}:
      Con{Patch.count{U32.from_nat(n), p}, Con{Patch.table{n, a, es}, Con{Patch.code{n, size}, Con{Patch.names{k, z}, r}}}}

def Slots.some(ss: List<&2, Slot>) -> Maybe<&2, List<&2, Slot>>:
  match ss:
    case Nil{}:
      None{}
    case Con{s, rest}:
      Some{Con{s, rest}}

# what the host needs to come from the program of the step before it to the one after it.
# hs: the homes that are not what they were, or that name a function or a label with
# another number
def Step.patches(s: Step, hs: List<&2, Nt.Home>) -> List<&2, Patch>:
  match s:
    case Step{+o, +l, _, _, cs}:
      # the numbers of the runtime in both programs
      +os = Runtime.slots(Linked.runtime(o))
      +ss = Runtime.slots(Linked.runtime(l))
      +t = Linked.total.of(ss, l)
      +z = Total.sum(t)
      +n = Linked.size(l)
      +q = Linked.over(l)
      +names = Linked.naming(l)
      Heads.patches(t, n, U32.inc(U32.inc(Linked.width(l))), Linked.funcs(l), Linked.alloc(l),
        Start.patch(Start.is_same(Linked.sum(os, o), z, Linked.size(o), n), z, n,
          Part.patch(Slots.some(os), Part{0, 0, ss}, names,
            Pages.patches(Pages.depth(), Linked.pages(o), Linked.pages(l), cs, 0, Linked.layout(l), names,
              Part.patch(Part.old(Linked.over(o), q), q, names, Homes.patches(Con{Nt.Home.rt{}, hs}, o, l, Nil{}))))))

# the section of the types has about n^2 / 2 bytes for functions that take up to n words
def Total.fits(t: Total) -> Bool:
  match t:
    case Total{Sum{size, _, _, _, top, _, _}, z}:
      Bool.and(U32.is_lt(top, 32768), Bool.and(Nt.Nat.fits(Nat.add(5n, size)), Nt.Nat.fits(Nat.add(32n, z))))

# n doubled k times
def Nat.twice(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+j:
      Nat.twice(j, Nat.double(n))

# whether the numbers of l fit into the format: fewer than 2^27 functions and numbers, 2^21
# pages and 2^24 labels that are not the first with their bits, and sections of fewer than
# 2^32 bytes. A comparison with one of these numbers would have a proof count up to it
def Linked.fits(+l: Linked) -> Bool:
  # with fewer than 2^27 functions Form.of does not overflow: so each one has a page
  Bool.and(Nt.Nat.fits(Nat.twice(5n, Linked.count(l))),
    Bool.and(Nt.Nat.fits(Nat.twice(5n, Linked.size(l))),
      Bool.and(Nt.Nat.fits(Nat.twice(11n, U32.to_nat(Linked.width(l)))),
        Bool.and(Nt.Nat.fits(Nat.twice(8n, List.length(&2, List<&2, Word(8n)>, Labels.others(Linked.labels(l))))), Total.fits(Linked.total(l))))))

# the numbers that the names of each home are, once for all of its functions
def Trie.rows(t: Nm.Trie<Member>, +l: Linked) -> Nm.Trie<Ob.Rows>:
  match t:
    case Nm.Trie.empty{}:
      Nm.Trie.empty{}
    case Nm.Trie.node{h, k, Some{Member{o, _}}, lo, hi}:
      Nm.Trie.node{h, k, Some{Linked.rows(o, l)}, Trie.rows(lo, l), Trie.rows(hi, l)}
    case Nm.Trie.node{h, k, None{}, lo, hi}:
      Nm.Trie.node{h, k, None{}, Trie.rows(lo, l), Trie.rows(hi, l)}

def Homes.rows(ms: Homes<Member>, +l: Linked) -> Homes<Ob.Rows>:
  match ms:
    case Homes{cs, vs, ts}:
      Homes{Trie.rows(cs, l), Trie.rows(vs, l), Trie.rows(ts, l)}

# the numbers for the home h, of ts, or t0 for the runtime. a: Home.hash(h)
def Homes.row(h: Nt.Home, +a: U32, ts: Homes<Ob.Rows>, t0: Ob.Rows) -> Ob.Rows:
  match h:
    case Nt.Home.def{s, k}:
      Maybe.default(&2, Ob.Rows, Nm.Trie.find(Ob.Rows, Homes.side(Ob.Rows, s, ts), a, a, k), t0)
    case Nt.Home.rt{}:
      t0

# the functions ss, then r. ts: the numbers for the homes; t0: for the runtime
def Slots.code(ss: List<&2, Slot>, +ts: Homes<Ob.Rows>, +t0: Ob.Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ss:
    case Nil{}:
      r
    case Con{Slot.fn{Func{_, h, _, a, _, _, _, b}}, rest}:
      Ob.Body.bytes(b, Homes.row(h, a, ts, t0), Slots.code(rest, ts, t0, r))
    case Con{Slot.free{}, rest}:
      Ob.Body.bytes(Ob.Body.filler(), Rows.none(), Slots.code(rest, ts, t0, r))

def Parts.types(ps: List<&2, Part>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Part{_, _, ss}, rest}:
      Slots.types(ss, Parts.types(rest, r))

def Parts.entries(ps: List<&2, Part>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Part{_, i, ss}, rest}:
      Slots.entries(ss, i, Parts.entries(rest, r))

def Parts.code(ps: List<&2, Part>, +ts: Homes<Ob.Rows>, +t0: Ob.Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Part{_, _, ss}, rest}:
      Slots.code(ss, ts, t0, Parts.code(rest, ts, t0, r))

def Parts.names(ps: List<&2, Part>, +n: Naming, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match ps:
    case Nil{}:
      r
    case Con{Part{_, i, ss}, rest}:
      Slots.named(ss, i, n, Parts.names(rest, n, r))

def Module.of(t: Total, +n: Nat, a: Nat, k: Nat, +ps: List<&2, Part>, names: Naming, ts: Homes<Ob.Rows>, t0: Ob.Rows) -> List<&2, Word(8n)>:
  match t:
    case Total{Sum{size, tz, es, _, top, _, _}, z}:
      List.append(&2, Word(8n), Head.start(top, n, tz), Parts.types(ps,
        List.append(&2, Word(8n), Head.table(n, a, es), Parts.entries(ps,
          List.append(&2, Word(8n), Head.code(n, size), Parts.code(ps, ts, t0,
            List.append(&2, Word(8n), Head.names(k, z), Parts.names(ps, names, Nil{}))))))))

# the module of the program l
def Linked.bytes(+l: Linked) -> List<&2, Word(8n)>:
  Module.of(Linked.total(l), Linked.size(l), Linked.alloc(l), Linked.funcs(l), Linked.parts(l), Linked.naming(l), Homes.rows(Linked.members(l), l), Linked.rows(Linked.runtime(l), l))

def Linked.module.if(fits: Bool, l: Linked) -> Maybe<&2, List<&2, Word(8n)>>:
  match fits:
    case True{}:
      Some{Linked.bytes(l)}
    case False{}:
      None{}

# the same; None{}: it is too large for a module
def Linked.module(+l: Linked) -> Maybe<&2, List<&2, Word(8n)>>:
  Linked.module.if(Linked.fits(l), l)

# the object of the runtime with the functions fs, which start the program, and the
# exports
def Runtime.with(rt: Ob.Obj, fs: List<&2, Nt.Fun>) -> Ob.Obj:
  Ob.Obj.add(Md.Export.load(), Ob.Obj.add(Md.Export.save(), Ob.Obj.add(Md.Export.run(), Ob.Obj.add(Md.Export.alloc(), Ob.Obj.funs(fs, rt)))))
