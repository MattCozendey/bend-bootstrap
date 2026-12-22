import Base
import ../../Shared/shared.bend as Sd
import ../shared/bytes.bend as By
import ../Names/impl.bend as Nm
import ../Native/impl.bend as Nt
import ../Runtime/impl.bend as Rt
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
# ones never move them. About one number in six stays free: there is a function that does
# nothing. A page more takes only the functions that go into it from the other ones.

# Functions
# ---------

# the function u of the home h, which is b. x: its hash, whose highest bit says that no
# other home can name it; ds: the digits of u (Names); z: how many bytes its name is, and
# w: how many its code is, each one with its size
type Func is Data:
  Func{x: U32, h: Nt.Home, u: Nat, ds: List<&2, U32>, z: Nat, w: Nat, b: Ob.Body}

# how many bytes the unsigned LEB128 of x has
def Uleb.room.if(small: Bool, more: Unit -> Nat) -> Nat:
  match small:
    case True{}:
      1n
    case False{}:
      1n+more(Unit{})

def Uleb.room(+x: U32) -> Nat:
  Uleb.room.if(U32.is_lt(x, 128), a => Uleb.room.if(U32.is_lt(x, 16384), b => Uleb.room.if(U32.is_lt(x, 2097152), c => Uleb.room.if(U32.is_lt(x, 268435456), d => 1n))))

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

def Home.hash(h: Nt.Home) -> U32:
  match h:
    case Nt.Home.def{Nt.Side.call{}, k}:
      Nm.Name.hash(k)
    case Nt.Home.def{Nt.Side.value{}, k}:
      U32.add(Nm.Name.hash(k), 2654435769)
    case Nt.Home.def{Nt.Side.tree{}, k}:
      U32.add(Nm.Name.hash(k), 1013904242)
    case Nt.Home.rt{}:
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

# a: the hash of the home h
def Func.hash(h: Nt.Home, a: U32, +u: Nat) -> U32:
  Hash.class(Home.hides(h, u), Hash.mix(U32.add(a, U32.mul(U32.from_nat(u), 2654435769))))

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

def Bodies.rev(bs: List<&2, Ob.Body>, r: List<&2, Ob.Body>) -> List<&2, Ob.Body>:
  match bs:
    case Nil{}:
      r
    case Con{b, rest}:
      Bodies.rev(rest, Con{b, r})

# m: how many bytes a name of h has besides the digits
def Bodies.funcs(bs: List<&2, Ob.Body>, +h: Nt.Home, +a: U32, +m: Nat, +u: Nat, +ds: List<&2, U32>, r: List<&2, Func>) -> List<&2, Func>:
  match bs:
    case Nil{}:
      r
    case Con{+b, rest}:
      Bodies.funcs(rest, h, a, m, 1n+u, Digits.next(ds), Con{Func{Func.hash(h, a, u), h, u, ds, Sized.room(Nat.add(List.length(&2, U32, ds), m)), Body.room(b), b}, r})

def Home.length(h: Nt.Home) -> Nat:
  match h:
    case Nt.Home.def{_, k}:
      1n+List.length(&2, Word(8n), k)
    case Nt.Home.rt{}:
      4n

def Obj.bodies(o: Ob.Obj) -> List<&2, Ob.Body>:
  match o:
    case Ob.Obj{_, _, bs, _}:
      Bodies.rev(bs, Nil{})

# the functions of the home h, whose object is o, the last one first; then r
def Home.funcs(+h: Nt.Home, o: Ob.Obj, r: List<&2, Func>) -> List<&2, Func>:
  Bodies.funcs(Obj.bodies(o), h, Home.hash(h), Home.length(h), 0n, [48], r)

# Their order
# -----------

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

def Side.rank(s: Nt.Side) -> U32:
  match s:
    case Nt.Side.call{}:
      0
    case Nt.Side.value{}:
      1
    case Nt.Side.tree{}:
      2

def Home.cmp(h: Nt.Home, i: Nt.Home) -> Cmp:
  match h i:
    case Nt.Home.rt{} Nt.Home.rt{}:
      EQ{}
    case Nt.Home.rt{} Nt.Home.def{_, _}:
      LT{}
    case Nt.Home.def{_, _} Nt.Home.rt{}:
      GT{}
    case Nt.Home.def{s, j} Nt.Home.def{t, k}:
      Cmp.or(Name.cmp(j, k), u => U32.cmp(Side.rank(s), Side.rank(t)))

def Func.cmp(f: Func, g: Func) -> Cmp:
  match f g:
    case Func{x, h, u, _, _, _, _} Func{y, i, v, _, _, _, _}:
      Cmp.or(U32.cmp(x, y), a => Cmp.or(Home.cmp(h, i), b => Nat.cmp(u, v)))

def Funcs.set.if(c: Cmp, f: Func, g: Func, +rest: List<&2, Func>, more: Unit -> List<&2, Func>) -> List<&2, Func>:
  match c:
    case LT{}:
      Con{f, Con{g, rest}}
    case EQ{}:
      Con{f, rest}
    case GT{}:
      Con{g, more(Unit{})}

# fs, which are in order, with f, in place of the same function when it is there
def Funcs.set(fs: List<&2, Func>, +f: Func) -> List<&2, Func>:
  match fs:
    case Nil{}:
      [f]
    case Con{+g, +rest}:
      Funcs.set.if(Func.cmp(f, g), f, g, rest, u => Funcs.set(rest, f))

def Funcs.cut.if(c: Cmp, g: Func, +rest: List<&2, Func>, more: Unit -> List<&2, Func>) -> List<&2, Func>:
  match c:
    case LT{}:
      Con{g, rest}
    case EQ{}:
      rest
    case GT{}:
      Con{g, more(Unit{})}

# fs without the function f
def Funcs.cut(fs: List<&2, Func>, +f: Func) -> List<&2, Func>:
  match fs:
    case Nil{}:
      Nil{}
    case Con{+g, +rest}:
      Funcs.cut.if(Func.cmp(f, g), g, rest, u => Funcs.cut(rest, f))

# Forms
# -----

# how the numbers are laid out for n functions
type Form is Data:
  Form{
    # a page has 2^w numbers
    w: Nat,
    # how many pages; m: the largest power of 2 below that; d: how deep their tree is
    b: U32, m: U32, d: Nat}

def Form.none() -> Form:
  Form{0n, 0, 0, 0n}

def Form.if(done: Bool, b: U32, m: U32, d: Nat, w: Nat, more: U32 -> Nat -> Form) -> Form:
  match done:
    case True{}:
      Form{w, b, m, d}
    case False{}:
      more(m, d)

def Form.level(k: Nat, +b: U32, +w: Nat, +m: U32, +d: Nat) -> Form:
  match k:
    case 0n:
      Form{w, b, m, d}
    case 1n+j:
      Form.if(U32.is_ge(U32.shl(m), b), b, m, d, w, n => e => Form.level(j, b, w, U32.shl(n), 1n+e))

def Form.one(few: Bool, w: Nat, +b: U32) -> Form:
  match few:
    case True{}:
      Form{w, b, 0, 0n}
    case False{}:
      Form.level(32n, b, w, 1, 1n)

# about 27 of 32 numbers are used
def Form.pages(+n: U32, +w: Nat) -> Form:
  +b = U32.shrn(U32.add(U32.mul(n, 19), U32.sub(U32.shln(16, w), 1)), Nat.add(4n, w))
  Form.one(U32.is_lt(b, 2), w, b)

def Form.pick(tiny: Bool, small: Bool, mid: Bool, n: U32) -> Form:
  match tiny small mid:
    case True{} _ _:
      Form.pages(n, 4n)
    case False{} True{} _:
      Form.pages(n, 5n)
    case False{} False{} True{}:
      Form.pages(n, 6n)
    case False{} False{} False{}:
      Form.pages(n, 7n)

# a program of few functions has small pages, so that few numbers stay free
def Form.of(+n: U32) -> Form:
  Form.pick(U32.is_lt(n, 217), U32.is_lt(n, 433), U32.is_lt(n, 865), n)

def Form.is_eq(f: Form, g: Form) -> Bool:
  match f g:
    case Form{w, b, _, _} Form{v, c, _, _}:
      Bool.and(U32.is_eq(b, c), Nat.is_eq(w, v))

# The page of a function
# ----------------------
#
# The pages from m on, for a power m of 2, are a level: the hash names one of the
# numbers below 2 m. When this is a page of the level, the function is there; when it is
# below m, a lower level says the page; and when there is no such page yet, it is asked
# again. So a page more takes the functions that ask for it before they find another one.

def Hash.ask(x: U32, +m: U32, i: U32) -> U32:
  U32.and(Hash.mix(U32.add(x, U32.add(U32.mul(m, 2654435769), U32.mul(i, 2246822519)))), U32.sub(U32.shl(m), 1))

def Page.find.if(lower: Bool, there: Bool, q: U32, down: Unit -> U32, again: Unit -> U32) -> U32:
  match lower there:
    case True{} _:
      down(Unit{})
    case False{} True{}:
      q
    case False{} False{}:
      again(Unit{})

def Page.zero(last: Bool, more: Unit -> U32) -> U32:
  match last:
    case True{}:
      0
    case False{}:
      more(Unit{})

# the page for the hash x among b ones; i: how often it was asked at the level m
def Page.find(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32) -> U32:
  match n:
    case 0n:
      0
    case 1n++p:
      +q = Hash.ask(x, m, i)
      Page.find.if(U32.is_lt(q, m), U32.is_lt(q, b), q, u => Page.zero(U32.is_eq(m, 1), v => Page.find(p, x, U32.shr(m), 0, b)), u => Page.find(p, x, m, U32.inc(i), b))

def Hash.page(x: U32, f: Form) -> U32:
  match f:
    case Form{_, b, +m, _}:
      Page.zero(U32.is_zero(m), u => Page.find(256n, x, m, 0, b))

# no page: larger than all of them
def Page.never() -> U32:
  4294967295

def Page.next.if(stop: Bool, found: Bool, last: Bool, best: U32, up: Unit -> U32, again: Unit -> U32) -> U32:
  match stop found last:
    case False{} _ _:
      again(Unit{})
    case True{} True{} _:
      best
    case True{} False{} True{}:
      Page.never()
    case True{} False{} False{}:
      up(Unit{})

# the first page from b on that takes a function with the hash x away from the pages
# before it. best: the smallest one so far
def Page.next(n: Nat, +x: U32, +m: U32, +i: U32, +b: U32, +best: U32) -> U32:
  match n:
    case 0n:
      best
    case 1n++p:
      +q = Hash.ask(x, m, i)
      Page.next.if(Bool.or(U32.is_lt(q, m), U32.is_lt(q, b)), Bool.not(U32.is_eq(best, Page.never())), U32.is_ge(m, 16777216), best,
        u => Page.next(p, x, U32.shl(m), 0, b, Page.never()), u => Page.next(p, x, m, U32.inc(i), b, U32.min(best, q)))

def Hash.next(x: U32, f: Form) -> U32:
  match f:
    case Form{_, b, m, _}:
      Page.next(256n, x, U32.max(m, 1), 0, b, Page.never())

def Func.x(f: Func) -> U32:
  match f:
    case Func{x, _, _, _, _, _, _}:
      x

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

def Cells.go(first: Bool, +lo: Cells, +hi: Cells, put: Cells -> Maybe<&2, Cells>, next: Unit -> Maybe<&2, Cells>, last: Unit -> Maybe<&2, Cells>) -> Maybe<&2, Cells>:
  match first:
    case True{}:
      Cells.lo(put(lo), lo, hi, next)
    case False{}:
      Cells.hi(lo, last(Unit{}))

def Bit.is_low(c: U32, p: Nat) -> Bool:
  U32.is_zero(U32.and(U32.shrn(c, p), 1))

# t, which has 2^n places, with f in the first free one from the place on that the n
# lowest bits of c say; None{}: there is none
def Cells.put(n: Nat, t: Cells, +c: U32, +f: Func) -> Maybe<&2, Cells>:
  match n t:
    case 0n Cells.free{}:
      Some{Cells.fn{f}}
    case 1n++p Cells.free{}:
      Cells.go(Bit.is_low(c, p), Cells.free{}, Cells.free{}, a => Cells.put(p, a, c, f), u => Cells.put(p, Cells.free{}, 0, f), u => Cells.put(p, Cells.free{}, c, f))
    case 1n++p Cells.node{False{}, +lo, +hi}:
      Cells.go(Bit.is_low(c, p), lo, hi, a => Cells.put(p, a, c, f), u => Cells.put(p, hi, 0, f), u => Cells.put(p, hi, c, f))
    case _ _:
      None{}

def Cells.or(c: Maybe<&2, Cells>, d: Unit -> Maybe<&2, Cells>) -> Maybe<&2, Cells>:
  match c:
    case Some{t}:
      Some{t}
    case None{}:
      d(Unit{})

# Pages
# -----

# fs: its functions in their order; cs: where they are; os: those that found no place,
# the last one first
type Page is Data:
  Page{fs: List<&2, Func>, cs: Cells, os: List<&2, Func>}

def Page.put(c: Maybe<&2, Cells>, cs: Cells, os: List<&2, Func>, f: Func, next: Cells -> List<&2, Func> -> Page) -> Page:
  match c:
    case Some{t}:
      next(t, os)
    case None{}:
      next(cs, Con{f, os})

def Page.lay(gs: List<&2, Func>, +w: Nat, +fs: List<&2, Func>, +cs: Cells, os: List<&2, Func>) -> Page:
  match gs:
    case Nil{}:
      Page{fs, cs, os}
    case Con{+g, rest}:
      Page.put(Cells.or(Cells.put(w, cs, Func.x(g), g), u => Cells.put(w, cs, 0, g)), cs, os, g, t => ps => Page.lay(rest, w, fs, t, ps))

# the page of the functions fs, which has 2^w places
def Page.of(+fs: List<&2, Func>, w: Nat) -> Page:
  Page.lay(fs, w, fs, Cells.free{}, Nil{})

# Sums
# ----

# of some functions and fillers: how many bytes they are, how many bytes their types
# and their names are, the largest type, the first page that takes one of them away, and
# how many found no place in their page
type Sum is Data:
  Sum{size: Nat, types: Nat, names: Nat, top: U32, next: U32, over: Nat}

def Sum.zero() -> Sum:
  Sum{0n, 0n, 0n, 0, 4294967295, 0n}

def Sum.add(a: Sum, b: Sum) -> Sum:
  match a b:
    case Sum{z, t, m, p, x, o} Sum{y, u, n, q, v, w}:
      Sum{Nat.add(z, y), Nat.add(t, u), Nat.add(m, n), U32.max(p, q), U32.min(x, v), Nat.add(o, w)}

# n fillers
def Sum.fillers(+n: Nat) -> Sum:
  Sum{Nat.add(Nat.add(n, n), Nat.add(n, n)), n, 0n, 0, 4294967295, 0n}

def Body.type(b: Ob.Body) -> U32:
  match b:
    case Ob.Body{t, _, _}:
      t

# the function f, whose number is i
def Func.sum(f: Func, i: U32) -> Sum:
  match f:
    case Func{_, _, _, _, z, w, b}:
      +t = Body.type(b)
      Sum{w, Uleb.room(t), Nat.add(Uleb.room(i), z), t, 4294967295, 0n}

# the w places of t, the first of which has the number i
def Cells.sum(t: Cells, +w: U32, +i: U32) -> Sum:
  match t:
    case Cells.free{}:
      Sum.fillers(U32.to_nat(w))
    case Cells.fn{f}:
      Func.sum(f, i)
    case Cells.node{_, lo, hi}:
      +v = U32.shr(w)
      Sum.add(Cells.sum(lo, v, i), Cells.sum(hi, v, U32.add(i, v)))

def Funcs.next(fs: List<&2, Func>, +f: Form, +r: U32) -> U32:
  match fs:
    case Nil{}:
      r
    case Con{g, rest}:
      Funcs.next(rest, f, U32.min(r, Hash.next(Func.x(g), f)))

def Sum.with(s: Sum, next: U32, over: Nat) -> Sum:
  match s:
    case Sum{z, t, m, p, _, _}:
      Sum{z, t, m, p, next, over}

def Form.width(f: Form) -> U32:
  match f:
    case Form{w, _, _, _}:
      U32.shln(1, w)

# the page p, whose first number is i
def Page.sum(p: Page, i: U32, +f: Form) -> Sum:
  match p:
    case Page{fs, cs, os}:
      Sum.with(Cells.sum(cs, Form.width(f), i), Funcs.next(fs, f, Page.never()), List.length(&2, Func, os))

# All pages
# ---------

# a tree by the bits of the page, the highest one first
type Pages is Data:
  Pages.none{}
  Pages.page{s: Sum, p: Page}
  Pages.node{s: Sum, lo: Pages, hi: Pages}

def Pages.sum(t: Pages) -> Sum:
  match t:
    case Pages.none{}:
      Sum.zero()
    case Pages.page{s, _}:
      s
    case Pages.node{s, _, _}:
      s

def Pages.pair(+lo: Pages, +hi: Pages) -> Pages:
  Pages.node{Sum.add(Pages.sum(lo), Pages.sum(hi)), lo, hi}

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

# t, as the first pages of a tree that is k deeper; and back
def Pages.raise(k: Nat, t: Pages) -> Pages:
  match k:
    case 0n:
      t
    case 1n+j:
      Pages.raise(j, Pages.pair(t, Pages.none{}))

def Pages.lower(k: Nat, t: Pages) -> Pages:
  match k:
    case 0n:
      t
    case 1n+j:
      Pages.lower(j, Pages.lo(t))

def Page.empty() -> Page:
  Page{Nil{}, Cells.free{}, Nil{}}

def Pages.fit.page(t: Pages, +w: U32) -> Pages:
  match t:
    case Pages.none{}:
      Pages.page{Sum.fillers(U32.to_nat(w)), Page.empty()}
    case t0:
      t0

def Pages.fit.if(none: Bool, same: Bool, t: Pages, other: Pages -> Pages) -> Pages:
  match none same:
    case True{} _:
      Pages.none{}
    case False{} True{}:
      t
    case False{} False{}:
      other(t)

# the 2^d pages of t from the page a on, but with those below b, and no others; new ones
# have no functions. old: those below it are there; w: how many places a page has
def Pages.fit(d: Nat, t: Pages, +a: U32, +old: U32, +b: U32, +w: U32) -> Pages:
  match d:
    case 0n:
      Pages.fit.if(U32.is_ge(a, b), False{}, t, u => Pages.fit.page(u, w))
    case 1n++e:
      Pages.fit.if(U32.is_ge(a, b), U32.is_le(U32.add(a, U32.shln(2, e)), U32.min(old, b)), t,
        +u => Pages.pair(Pages.fit(e, Pages.lo(u), a, old, b, w), Pages.fit(e, Pages.hi(u), U32.add(a, U32.shln(1, e)), old, b, w)))

# Changes
# -------

type Change is Data:
  # f is there now, in place of what it was
  Change.set{f: Func}
  Change.cut{f: Func}

# the changes of the pages, in a tree of the same form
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

# t with the change c of the page p before the others of this page
def Changes.add(d: Nat, +t: Changes, +p: U32, +c: Change) -> Changes:
  match d:
    case 0n:
      Changes.page{Con{c, Changes.list(t)}}
    case 1n++e:
      Changes.go(Bit.is_low(p, e), t, a => Changes.add(e, a, p, c), a => Changes.add(e, a, p, c))

# the functions fs come into their pages, or go out of them
def Changes.sets(fs: List<&2, Func>, +d: Nat, +f: Form, t: Changes) -> Changes:
  match fs:
    case Nil{}:
      t
    case Con{+g, rest}:
      Changes.sets(rest, d, f, Changes.add(d, t, Hash.page(Func.x(g), f), Change.set{g}))

def Changes.cuts(fs: List<&2, Func>, +d: Nat, +f: Form, t: Changes) -> Changes:
  match fs:
    case Nil{}:
      t
    case Con{+g, rest}:
      Changes.cuts(rest, d, f, Changes.add(d, t, Hash.page(Func.x(g), f), Change.cut{g}))

def Funcs.edit(cs: List<&2, Change>, fs: List<&2, Func>) -> List<&2, Func>:
  match cs:
    case Nil{}:
      fs
    case Con{Change.set{f}, rest}:
      Funcs.edit(rest, Funcs.set(fs, f))
    case Con{Change.cut{f}, rest}:
      Funcs.edit(rest, Funcs.cut(fs, f))

def Page.funcs(p: Page) -> List<&2, Func>:
  match p:
    case Page{fs, _, _}:
      fs

def Form.places(f: Form) -> Nat:
  match f:
    case Form{w, _, _, _}:
      w

def Form.count(f: Form) -> U32:
  match f:
    case Form{_, b, _, _}:
      b

def Form.depth(f: Form) -> Nat:
  match f:
    case Form{_, _, _, d}:
      d

def Page.made(+p: Page, i: U32, f: Form) -> Pages:
  Pages.page{Page.sum(p, i, f), p}

# the 2^d pages of t after the changes cs; a: the first one; r: the first number of all
# pages
def Pages.change(d: Nat, t: Pages, cs: Changes, +a: U32, +r: U32, +f: Form) -> Pages:
  match d t cs:
    case 0n Pages.page{_, p} Changes.page{xs}:
      Page.made(Page.of(Funcs.edit(xs, Page.funcs(p)), Form.places(f)), U32.add(r, U32.shln(a, Form.places(f))), f)
    case 1n++e Pages.node{_, lo, hi} Changes.node{cl, ch}:
      Pages.pair(Pages.change(e, lo, cl, a, r, f), Pages.change(e, hi, ch, U32.add(a, U32.shln(1, e)), r, f))
    case _ t0 _:
      t0

# the functions that the pages before b take away from t, then r
def Funcs.leaving.if(leaves: Bool, g: Func, r: List<&2, Func>) -> List<&2, Func>:
  match leaves:
    case True{}:
      Con{g, r}
    case False{}:
      r

def Funcs.leaving(fs: List<&2, Func>, +f: Form, +b: U32, r: List<&2, Func>) -> List<&2, Func>:
  match fs:
    case Nil{}:
      r
    case Con{+g, rest}:
      Funcs.leaving(rest, f, b, Funcs.leaving.if(U32.is_lt(Hash.next(Func.x(g), f), b), g, r))

def Pages.next(t: Pages) -> U32:
  match t:
    case Pages.none{}:
      Page.never()
    case Pages.page{Sum{_, _, _, _, x, _}, _}:
      x
    case Pages.node{Sum{_, _, _, _, x, _}, _, _}:
      x

def Pages.leaving.if(some: Bool, r: List<&2, Func>, more: List<&2, Func> -> List<&2, Func>) -> List<&2, Func>:
  match some:
    case True{}:
      more(r)
    case False{}:
      r

def Pages.leaving(t: Pages, +f: Form, +b: U32, r: List<&2, Func>) -> List<&2, Func>:
  match t:
    case Pages.none{}:
      r
    case Pages.page{Sum{_, _, _, _, x, _}, p}:
      Pages.leaving.if(U32.is_lt(x, b), r, q => Funcs.leaving(Page.funcs(p), f, b, q))
    case Pages.node{Sum{_, _, _, _, x, _}, +lo, +hi}:
      Pages.leaving.if(U32.is_lt(x, b), r, q => Pages.leaving(lo, f, b, Pages.leaving(hi, f, b, q)))

# the functions of the 2^d pages of t from the page a on that are in the page b or after
# it, then r
def Pages.beyond(d: Nat, t: Pages, +a: U32, +b: U32, r: List<&2, Func>) -> List<&2, Func>:
  match d t:
    case 0n Pages.page{_, p}:
      Pages.leaving.if(U32.is_ge(a, b), r, q => List.append(&2, Func, Page.funcs(p), q))
    case 1n++e Pages.node{_, +lo, +hi}:
      Pages.leaving.if(U32.is_lt(b, U32.add(a, U32.shln(2, e))), r, q => Pages.beyond(e, lo, a, b, Pages.beyond(e, hi, U32.add(a, U32.shln(1, e)), b, q)))
    case _ _:
      r

# What moves
# ----------

# the function f got the number i
type Put is Data:
  Put{f: Func, i: U32}

# the 16 numbers from 16 j on are cs now
type Block is Data:
  Block{j: U32, cs: Cells}

# c: how many places are not the same. ps: the functions with a new number; fs: the
# numbers that are free now; bs: the blocks with another function or type; over: whether
# a page has or had functions without a place
type Diff is Data:
  Diff{c: Nat, ps: List<&2, Put>, fs: List<&2, U32>, bs: List<&2, Block>, over: Bool}

def Diff.none() -> Diff:
  Diff{0n, Nil{}, Nil{}, Nil{}, False{}}

def Diff.count(d: Diff) -> Nat:
  match d:
    case Diff{c, _, _, _, _}:
      c

def Diff.put(f: Func, i: U32, d: Diff) -> Diff:
  match d:
    case Diff{c, ps, fs, bs, o}:
      Diff{1n+c, Con{Put{f, i}, ps}, fs, bs, o}

def Diff.free(i: U32, d: Diff) -> Diff:
  match d:
    case Diff{c, ps, fs, bs, o}:
      Diff{1n+c, ps, Con{i, fs}, bs, o}

def Diff.type(same: Bool, d: Diff) -> Diff:
  match same d:
    case True{} d0:
      d0
    case False{} Diff{c, ps, fs, bs, o}:
      Diff{1n+c, ps, fs, bs, o}

def Diff.block(same: Bool, i: U32, cs: Cells, d: Diff) -> Diff:
  match same d:
    case True{} d0:
      d0
    case False{} Diff{c, ps, fs, bs, o}:
      Diff{c, ps, fs, Con{Block{U32.shrn(i, 4n), cs}, bs}, o}

def Diff.over(more: Bool, d: Diff) -> Diff:
  match d:
    case Diff{c, ps, fs, bs, o}:
      Diff{c, ps, fs, bs, Bool.or(more, o)}

def Func.type(f: Func) -> U32:
  match f:
    case Func{_, _, _, _, _, _, b}:
      Body.type(b)

def Cells.diff.fn(c: Cmp, f: Func, +g: Func, i: U32, d: Diff) -> Diff:
  match c:
    case EQ{}:
      Diff.type(U32.is_eq(Func.type(f), Func.type(g)), d)
    case _:
      Diff.put(g, i, d)

# new: there was no such number before
def Cells.diff.one(new: Bool, t: Cells, u: Cells, i: U32, d: Diff) -> Diff:
  match new t u:
    case False{} Cells.fn{+f} Cells.fn{+g}:
      Cells.diff.fn(Func.cmp(f, g), f, g, i, d)
    case _ _ Cells.fn{g}:
      Diff.put(g, i, d)
    case False{} Cells.fn{_} _:
      Diff.free(i, d)
    case True{} _ _:
      Diff.free(i, d)
    case False{} _ _:
      d

def Cells.half.lo(t: Cells) -> Cells:
  match t:
    case Cells.node{_, lo, _}:
      lo
    case _:
      Cells.free{}

def Cells.half.hi(t: Cells) -> Cells:
  match t:
    case Cells.node{_, _, hi}:
      hi
    case _:
      Cells.free{}

def Diff.blocked(+e: Diff, c: Nat, i: U32, cs: Cells) -> Diff:
  Diff.block(Nat.is_eq(Diff.count(e), c), i, cs, e)

def Cells.diff.at(block: Bool, +i: U32, u: Cells, +d: Diff, go: Diff -> Diff) -> Diff:
  match block:
    case True{}:
      Diff.blocked(go(d), Diff.count(d), i, u)
    case False{}:
      go(d)

# d with what is not the same in the 2^n places t and u, the first of which has the
# number i
def Cells.diff(n: Nat, +new: Bool, +t: Cells, +u: Cells, +i: U32, d: Diff) -> Diff:
  match n:
    case 0n:
      Cells.diff.one(new, t, u, i, d)
    case 1n++p:
      Cells.diff.at(Nat.is_eq(p, 3n), i, u, d,
        e => Cells.diff(p, new, Cells.half.lo(t), Cells.half.lo(u), i, Cells.diff(p, new, Cells.half.hi(t), Cells.half.hi(u), U32.add(i, U32.shln(1, p)), e)))

def Page.has_over(p: Page) -> Bool:
  match p:
    case Page{_, _, Con{_, _}}:
      True{}
    case Page{_, _, Nil{}}:
      False{}

def Page.cells(p: Page) -> Cells:
  match p:
    case Page{_, cs, _}:
      cs

def Page.diff(t: Pages, +q: Page, w: Nat, i: U32, d: Diff) -> Diff:
  match t:
    case Pages.page{_, +p}:
      Diff.over(Bool.or(Page.has_over(p), Page.has_over(q)), Cells.diff(w, False{}, Page.cells(p), Page.cells(q), i, d))
    case _:
      Diff.over(Page.has_over(q), Cells.diff(w, True{}, Cells.free{}, Page.cells(q), i, d))

def Changes.is_none(c: Changes) -> Bool:
  match c:
    case Changes.none{}:
      True{}
    case _:
      False{}

def Pages.diff.if(same: Bool, d: Diff, more: Diff -> Diff) -> Diff:
  match same:
    case True{}:
      d
    case False{}:
      more(d)

# d with what is not the same in the 2^n pages t and u, the first of which is a. cs:
# the changes that made u; old: how many pages there were; r: the first number
def Pages.diff(n: Nat, t: Pages, +u: Pages, cs: Changes, +a: U32, +old: U32, +r: U32, +w: Nat, d: Diff) -> Diff:
  match n t u cs:
    case _ _ Pages.none{} _:
      d
    case 0n +t0 Pages.page{_, +q} c0:
      Pages.diff.if(Bool.and(Changes.is_none(c0), U32.is_lt(a, old)), d, e => Page.diff(t0, q, w, U32.add(r, U32.shln(a, w)), e))
    case 1n++p +t0 Pages.node{_, +lo, +hi} +c0:
      Pages.diff.if(Bool.and(Changes.is_none(c0), U32.is_le(U32.add(a, U32.shln(2, p)), old)), d,
        e => Pages.diff(p, Pages.lo(t0), lo, Changes.lo(c0), a, old, r, w, Pages.diff(p, Pages.hi(t0), hi, Changes.hi(c0), U32.add(a, U32.shln(1, p)), old, r, w, e)))
    case _ _ _ _:
      d

# the functions of t that found no place in their page, in the order of the pages; then r
def Pages.over(t: Pages, r: List<&2, Func>) -> List<&2, Func>:
  match t:
    case Pages.node{Sum{_, _, _, _, _, 1n+_}, lo, hi}:
      Pages.over(lo, Pages.over(hi, r))
    case Pages.page{_, Page{_, _, os}}:
      List.append(&2, Func, os, r)
    case _:
      r

# the pages t of the form f after some functions came and others went, with what is not
# the same. k: how many functions there are now
type Moved is Data:
  Moved{t: Pages, f: Form, d: Diff}

def Moved.done(+t: Pages, +u: Pages, +f: Form, +g: Form, +n: Nat, cs: Changes, r: U32) -> Moved:
  Moved{Pages.lower(Nat.sub(n, Form.depth(g)), u), g, Pages.diff(n, t, u, cs, 0, Form.count(f), r, Form.places(g), Diff.none())}

# t is n deep; cs: all changes
def Moved.change(+t: Pages, +f: Form, +g: Form, +n: Nat, +cs: Changes, +r: U32) -> Moved:
  Moved.done(t, Pages.change(n, Pages.fit(n, t, 0, Form.count(f), Form.count(g), Form.width(g)), cs, 0, r, g), f, g, n, cs, r)

# those that leave t for a page of g: when there are more pages, the new ones take some;
# else the pages that are gone give theirs back
def Moved.resize(more: Bool, +t: Pages, +f: Form, +g: Form, +n: Nat, +cs: Changes, r: U32) -> Moved:
  match more:
    case True{}:
      +fs = Pages.leaving(t, f, Form.count(g), Nil{})
      Moved.change(t, f, g, n, Changes.cuts(fs, n, f, Changes.sets(fs, n, g, cs)), r)
    case False{}:
      Moved.change(t, f, g, n, Changes.sets(Pages.beyond(n, t, 0, Form.count(g), Nil{}), n, g, cs), r)

def Moved.start(t: Pages, +f: Form, +g: Form, +n: Nat, sets: List<&2, Func>, cuts: List<&2, Func>, r: U32) -> Moved:
  Moved.resize(U32.is_lt(Form.count(f), Form.count(g)), Pages.raise(Nat.sub(n, Form.depth(f)), t), f, g, n, Changes.cuts(cuts, n, g, Changes.sets(sets, n, g, Changes.none{})), r)

# t, whose form is f, in the form g, with the functions sets, and without cuts. r: the
# first number of all pages
def Pages.move(t: Pages, +f: Form, +g: Form, sets: List<&2, Func>, cuts: List<&2, Func>, r: U32) -> Moved:
  Moved.start(t, f, g, Nat.max(Form.depth(f), Form.depth(g)), sets, cuts, r)

# Numbers
# -------

def Fns.put.if(here: Bool, zero: Bool, n: U32, +t: Ob.Fns, lo: Ob.Fns -> Ob.Fns, hi: Ob.Fns -> Ob.Fns) -> Ob.Fns:
  match here zero t:
    case True{} _ Ob.Fns.node{_, a, b}:
      Ob.Fns.node{n, a, b}
    case True{} _ Ob.Fns.none{}:
      Ob.Fns.node{n, Ob.Fns.none{}, Ob.Fns.none{}}
    case False{} True{} Ob.Fns.node{m, a, b}:
      Ob.Fns.node{m, lo(a), b}
    case False{} True{} Ob.Fns.none{}:
      Ob.Fns.node{0, lo(Ob.Fns.none{}), Ob.Fns.none{}}
    case False{} False{} Ob.Fns.node{m, a, b}:
      Ob.Fns.node{m, a, hi(b)}
    case False{} False{} Ob.Fns.none{}:
      Ob.Fns.node{0, Ob.Fns.none{}, hi(Ob.Fns.none{})}

# t with the number n at the way x (Ob.Fns.go); d: at most how long it is
def Fns.put(d: Nat, t: Ob.Fns, +x: U32, +n: U32) -> Ob.Fns:
  match d:
    case 0n:
      t
    case 1n++e:
      Fns.put.if(U32.is_eq(x, 1), Nm.Bit.is_zero(x), n, t, a => Fns.put(e, a, U32.shr(x), n), a => Fns.put(e, a, U32.shr(x), n))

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

def Member.numbered(m: Maybe<&2, Member>, u: Nat, i: U32) -> Maybe<&2, Member>:
  match m:
    case Some{Member{o, ns}}:
      Some{Member{o, Fns.set(ns, u, i)}}
    case None{}:
      None{}

def Members.number(p: Put, +ms: Homes<Member>) -> Homes<Member>:
  match p:
    case Put{Func{_, +h, u, _, _, _, _}, i}:
      Homes.set(Member, h, Member.numbered(Homes.get(Member, h, ms), u, i), ms)

def Members.numbers(ps: List<&2, Put>, ms: Homes<Member>) -> Homes<Member>:
  match ps:
    case Nil{}:
      ms
    case Con{p, rest}:
      Members.numbers(rest, Members.number(p, ms))

# Labels
# ------
#
# A label gets its number from the lowest 25 bits of its hash. Of the labels that have
# these bits in common, only the least one does: the others get the numbers after all of
# these, in the order of their names. There is seldom one.

# how many homes use a label, and its number
type Label is Data:
  Label{c: Nat, n: U32}

# cs: for the bits of a hash, the labels that have them, in their order; os: those that
# are not the least there; moved: whether a label got another number
type Labels is Data:
  Labels{ls: Nm.Trie<Label>, cs: Nm.Trie<List<&2, List<&2, Word(8n)>>>, os: List<&2, List<&2, Word(8n)>>, moved: Bool}

def Labels.none() -> Labels:
  Labels{Nm.Trie.empty{}, Nm.Trie.empty{}, Nil{}, False{}}

def Labels.trie(ls: Labels) -> Nm.Trie<Label>:
  match ls:
    case Labels{t, _, _, _}:
      t

def Labels.others(ls: Labels) -> List<&2, List<&2, Word(8n)>>:
  match ls:
    case Labels{_, _, os, _}:
      os

def Labels.moved(ls: Labels) -> Bool:
  match ls:
    case Labels{_, _, _, m}:
      m

# ls, as if no label had moved
def Labels.rest(ls: Labels) -> Labels:
  match ls:
    case Labels{t, cs, os, _}:
      Labels{t, cs, os, False{}}

def Names.set.if(c: Cmp, k: List<&2, Word(8n)>, j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, more: Unit -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match c:
    case LT{}:
      Con{k, Con{j, rest}}
    case EQ{}:
      Con{k, rest}
    case GT{}:
      Con{j, more(Unit{})}

# ks, which are in order, with k
def Names.set(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      [k]
    case Con{+j, +rest}:
      Names.set.if(Name.cmp(k, j), k, j, rest, u => Names.set(rest, k))

def Names.cut.if(c: Cmp, j: List<&2, Word(8n)>, +rest: List<&2, List<&2, Word(8n)>>, more: Unit -> List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match c:
    case LT{}:
      Con{j, rest}
    case EQ{}:
      rest
    case GT{}:
      Con{j, more(Unit{})}

# ks without k
def Names.cut(ks: List<&2, List<&2, Word(8n)>>, +k: List<&2, Word(8n)>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{+j, +rest}:
      Names.cut.if(Name.cmp(k, j), j, rest, u => Names.cut(rest, k))

def Label.cell(k: List<&2, Word(8n)>) -> U32:
  U32.and(Nm.Name.hash(k), 33554431)

# the bits c as a name
def Cell.key(+c: U32) -> List<&2, Word(8n)>:
  By.Put(c, By.Put(U32.shrn(c, 8n), By.Put(U32.shrn(c, 16n), By.Put(U32.shrn(c, 24n), Nil{}))))

def Label.numbered(l: Maybe<&2, Label>, n: U32) -> Maybe<&2, Label>:
  match l:
    case Some{Label{c, _}}:
      Some{Label{c, n}}
    case None{}:
      None{}

def Labels.number(+k: List<&2, Word(8n)>, n: U32, +t: Nm.Trie<Label>) -> Nm.Trie<Label>:
  Nm.Trie.set(Label, k, Label.numbered(Nm.Trie.get(Label, k, t), n), t)

# t, where the labels os have the numbers from n on
def Labels.count(os: List<&2, List<&2, Word(8n)>>, +n: U32, t: Nm.Trie<Label>) -> Nm.Trie<Label>:
  match os:
    case Nil{}:
      t
    case Con{k, rest}:
      Labels.count(rest, U32.inc(n), Labels.number(k, n, t))

def Names.tail(ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{_, rest}:
      rest

def Names.cuts(js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      ks
    case Con{j, rest}:
      Names.cuts(rest, Names.cut(ks, j))

def Names.sets(js: List<&2, List<&2, Word(8n)>>, ks: List<&2, List<&2, Word(8n)>>) -> List<&2, List<&2, Word(8n)>>:
  match js:
    case Nil{}:
      ks
    case Con{j, rest}:
      Names.sets(rest, Names.set(ks, j))

# the first of ks has the number that the bits c say
def Labels.first(ks: List<&2, List<&2, Word(8n)>>, c: U32, t: Nm.Trie<Label>) -> Nm.Trie<Label>:
  match ks:
    case Nil{}:
      t
    case Con{k, _}:
      Labels.number(k, U32.add(64, c), t)

def Names.maybe(ks: List<&2, List<&2, Word(8n)>>) -> Maybe<&2, List<&2, List<&2, Word(8n)>>>:
  match ks:
    case Nil{}:
      None{}
    case Con{k, rest}:
      Some{Con{k, rest}}

# the labels with the bits c are now ks, and not js
def Labels.cell(lone: Bool, +c: U32, js: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>, ls: Labels) -> Labels:
  match lone ls:
    case True{} Labels{t, cs, os, m}:
      Labels{Labels.first(ks, c, t), Nm.Trie.set(List<&2, List<&2, Word(8n)>>, Cell.key(c), Names.maybe(ks), cs), os, m}
    case False{} Labels{t, cs, os, _}:
      +ps = Names.sets(Names.tail(ks), Names.cuts(Names.tail(js), os))
      Labels{Labels.count(ps, 33554496, Labels.first(ks, c, t)), Nm.Trie.set(List<&2, List<&2, Word(8n)>>, Cell.key(c), Names.maybe(ks), cs), ps, True{}}

def Names.is_lone(ks: List<&2, List<&2, Word(8n)>>) -> Bool:
  match ks:
    case Con{_, Con{_, _}}:
      False{}
    case _:
      True{}

def Labels.at(+c: U32, ls: Labels) -> List<&2, List<&2, Word(8n)>>:
  match ls:
    case Labels{_, cs, _, _}:
      Maybe.default(&2, List<&2, List<&2, Word(8n)>>, Nm.Trie.get(List<&2, List<&2, Word(8n)>>, Cell.key(c), cs), Nil{})

def Labels.move(+c: U32, +js: List<&2, List<&2, Word(8n)>>, +ks: List<&2, List<&2, Word(8n)>>, ls: Labels) -> Labels:
  Labels.cell(Bool.and(Names.is_lone(js), Names.is_lone(ks)), c, js, ks, ls)

def Labels.set(k: List<&2, Word(8n)>, l: Maybe<&2, Label>, ls: Labels) -> Labels:
  match ls:
    case Labels{t, cs, os, m}:
      Labels{Nm.Trie.set(Label, k, l, t), cs, os, m}

# one home more uses the label k
def Label.more(l: Maybe<&2, Label>, +k: List<&2, Word(8n)>, +ls: Labels) -> Labels:
  match l:
    case Some{Label{c, n}}:
      Labels.set(k, Some{Label{1n+c, n}}, ls)
    case None{}:
      +c = Label.cell(k)
      +js = Labels.at(c, ls)
      Labels.move(c, js, Names.set(js, k), Labels.set(k, Some{Label{1n, 0}}, ls))

# one home less uses it
def Label.less(l: Maybe<&2, Label>, +k: List<&2, Word(8n)>, +ls: Labels) -> Labels:
  match l:
    case Some{Label{1n+(1n+c), n}}:
      Labels.set(k, Some{Label{1n+c, n}}, ls)
    case Some{Label{_, _}}:
      +c = Label.cell(k)
      +js = Labels.at(c, ls)
      Labels.move(c, js, Names.cut(js, k), Labels.set(k, None{}, ls))
    case None{}:
      ls

def Labels.find(+h: U32, k: List<&2, Word(8n)>, ls: Labels) -> Maybe<&2, Label>:
  Nm.Trie.find(Label, Labels.trie(ls), h, h, k)

def Labels.more(t: Nm.Trie<Ob.Place>, +ls: Labels) -> Labels:
  match t:
    case Nm.Trie.empty{}:
      ls
    case Nm.Trie.node{h, +k, _, lo, hi}:
      Labels.more(hi, Labels.more(lo, Label.more(Labels.find(h, k, ls), k, ls)))

def Labels.less(t: Nm.Trie<Ob.Place>, +ls: Labels) -> Labels:
  match t:
    case Nm.Trie.empty{}:
      ls
    case Nm.Trie.node{h, +k, _, lo, hi}:
      Labels.less(hi, Labels.less(lo, Label.less(Labels.find(h, k, ls), k, ls)))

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

def Label.at(l: Maybe<&2, Label>) -> U32:
  match l:
    case Some{Label{_, n}}:
      n
    case None{}:
      0

def Table.kinds(t: Nm.Trie<Ob.Place>, +ls: Nm.Trie<Label>) -> Ob.Row<U32>:
  match t:
    case Nm.Trie.empty{}:
      Ob.Row.none{}
    case Nm.Trie.node{+h, k, _, lo, hi}:
      Ob.Row.node{Label.at(Nm.Trie.find(Label, ls, h, h, k)), Table.kinds(lo, ls), Table.kinds(hi, ls)}

def Members.rows(t: Ob.Tables, ms: Homes<Member>, ls: Nm.Trie<Label>) -> Ob.Rows:
  match t ms:
    case Ob.Tables{tl, tc, tv, tt} Homes{cs, vs, ts}:
      Ob.Rows{Table.kinds(tl, ls), Table.fns(tc, cs), Table.fns(tv, vs), Table.fns(tt, ts)}

def Obj.tables(o: Ob.Obj) -> Ob.Tables:
  match o:
    case Ob.Obj{_, _, _, t}:
      t

def Obj.count(o: Ob.Obj) -> Nat:
  match o:
    case Ob.Obj{n, _, _, _}:
      n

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

def Home.place(h: Nt.Home, t: Ob.Tables) -> Maybe<&2, Ob.Place>:
  match h t:
    case Nt.Home.def{Nt.Side.call{}, k} Ob.Tables{_, cs, _, _}:
      Nm.Trie.get(Ob.Place, k, cs)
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
      Labels.less(Maybe.labels(o), Edits.labels(rest, Labels.more(Maybe.labels(p), ls)))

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

# the functions of the homes that the edits are about, now
def Edits.sets(es: List<&2, Edit>, r: List<&2, Func>) -> List<&2, Func>:
  match es:
    case Nil{}:
      r
    case Con{Edit{h, _, p}, rest}:
      Edits.sets(rest, Maybe.funcs(h, p, r))

def Funcs.from.if(there: Bool, f: Func, r: List<&2, Func>) -> List<&2, Func>:
  match there:
    case True{}:
      r
    case False{}:
      Con{f, r}

# those of fs from the place n on, then r
def Funcs.from(fs: List<&2, Func>, +n: Nat, r: List<&2, Func>) -> List<&2, Func>:
  match fs:
    case Nil{}:
      r
    case Con{Func{x, h, +u, ds, z, w, b}, rest}:
      Funcs.from(rest, n, Funcs.from.if(Nat.is_lt(u, n), Func{x, h, u, ds, z, w, b}, r))

def Edits.cuts.if(fewer: Bool, h: Nt.Home, o: Maybe<&2, Ob.Obj>, n: Nat, r: List<&2, Func>) -> List<&2, Func>:
  match fewer:
    case True{}:
      Funcs.from(Maybe.funcs(h, o, Nil{}), n, r)
    case False{}:
      r

# the functions that are no longer there
def Edits.cuts(es: List<&2, Edit>, r: List<&2, Func>) -> List<&2, Func>:
  match es:
    case Nil{}:
      r
    case Con{Edit{h, +o, p}, rest}:
      +n = Maybe.count(p)
      Edits.cuts(rest, Edits.cuts.if(Nat.is_lt(n, Maybe.count(o)), h, o, n, r))

def Member.funcs(m: Maybe<&2, Member>, h: Nt.Home, r: List<&2, Func>) -> List<&2, Func>:
  match m:
    case Some{Member{o, _}}:
      Home.funcs(h, o, r)
    case None{}:
      r

def Side.funcs(+s: Nt.Side, t: Nm.Trie<Member>, r: List<&2, Func>) -> List<&2, Func>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, m, lo, hi}:
      Side.funcs(s, lo, Side.funcs(s, hi, Member.funcs(m, Nt.Home.def{s, k}, r)))

def Members.funcs(ms: Homes<Member>) -> List<&2, Func>:
  match ms:
    case Homes{cs, vs, ts}:
      Side.funcs(Nt.Side.call{}, cs, Side.funcs(Nt.Side.value{}, vs, Side.funcs(Nt.Side.tree{}, ts, Nil{})))

# Linked programs
# ---------------

# a program with its numbers
type Linked is Data:
  Linked{
    # the object of the runtime, with the functions that start the program and the exports
    rt: Ob.Obj,
    ms: Homes<Member>, ls: Labels,
    # how many functions the homes have, their pages, and those that found no place there
    n: Nat, f: Form, t: Pages, os: List<&2, Func>}

def Linked.empty() -> Linked:
  Linked{Ob.Obj.empty(), Homes.none(Member), Labels.none(), 0n, Form.none(), Pages.none{}, Nil{}}

def Linked.runtime(l: Linked) -> Ob.Obj:
  match l:
    case Linked{rt, _, _, _, _, _, _}:
      rt

def Linked.members(l: Linked) -> Homes<Member>:
  match l:
    case Linked{_, ms, _, _, _, _, _}:
      ms

def Linked.labels(l: Linked) -> Labels:
  match l:
    case Linked{_, _, ls, _, _, _, _}:
      ls

def Linked.count(l: Linked) -> Nat:
  match l:
    case Linked{_, _, _, n, _, _, _}:
      n

def Linked.form(l: Linked) -> Form:
  match l:
    case Linked{_, _, _, _, f, _, _}:
      f

def Linked.pages(l: Linked) -> Pages:
  match l:
    case Linked{_, _, _, _, _, t, _}:
      t

def Linked.over(l: Linked) -> List<&2, Func>:
  match l:
    case Linked{_, _, _, _, _, _, os}:
      os

# n, or a few more: a multiple of 16
def Blocks.count(n: U32) -> U32:
  U32.shrn(U32.add(n, 15), 4n)

# the first number of the pages after the r functions of the runtime
def Runtime.end(r: Nat) -> U32:
  U32.shln(Blocks.count(U32.from_nat(r)), 4n)

# the first number after the pages
def Pages.end(r: U32, f: Form) -> U32:
  match f:
    case Form{w, b, _, _}:
      U32.add(r, U32.shln(b, w))

# how many numbers there are
def Linked.width(l: Linked) -> U32:
  match l:
    case Linked{rt, _, _, _, f, _, os}:
      U32.add(Pages.end(Runtime.end(Obj.count(rt)), f), U32.shln(Blocks.count(U32.from_nat(List.length(&2, Func, os))), 4n))

def Over.if(same: Bool, f: Func, i: U32, r: List<&2, Put>) -> List<&2, Put>:
  match same:
    case True{}:
      r
    case False{}:
      Con{Put{f, i}, r}

# the functions os get the numbers from i on. r has those whose number is another one
# than before
def Over.puts(os: List<&2, Func>, +i: U32, +ms: Homes<Member>, r: List<&2, Put>) -> List<&2, Put>:
  match os:
    case Nil{}:
      r
    case Con{Func{x, +h, +u, ds, z, w, b}, rest}:
      Over.puts(rest, U32.inc(i), ms, Over.if(U32.is_eq(Ob.Fns.at(Member.fns(Homes.get(Member, h, ms)), u), i), Func{x, h, u, ds, z, w, b}, i, r))

# the next program; ps: the functions with a new number, or with none; fs: the numbers that are free
# now; bs: the blocks that changed; over: the numbers after the pages did; all: all did
type Step is Data:
  Step{l: Linked, ps: List<&2, Put>, fs: List<&2, U32>, bs: List<&2, Block>, over: Bool, all: Bool}

def Step.over(+qs: List<&2, Put>, d: Diff, l: Linked, all: Bool) -> Step:
  match d l:
    case Diff{_, ps, fs, bs, o} Linked{rt, ms, ls, n, f, t, os}:
      Step{Linked{rt, Members.numbers(qs, ms), ls, n, f, t, os}, List.append(&2, Put, qs, ps), fs, bs, o, all}

def Step.if(over: Bool, +t: Pages, d: Diff, +rt: Ob.Obj, +ms: Homes<Member>, ls: Labels, n: Nat, +f: Form, os: List<&2, Func>, all: Bool) -> Step:
  match over:
    case True{}:
      +ps = Pages.over(t, Nil{})
      Step.over(Over.puts(ps, Pages.end(Runtime.end(Obj.count(rt)), f), ms, Nil{}), Diff.over(True{}, d), Linked{rt, ms, ls, n, f, t, ps}, all)
    case False{}:
      Step.over(Nil{}, d, Linked{rt, ms, ls, n, f, t, os}, all)

def Diff.has_over(d: Diff) -> Bool:
  match d:
    case Diff{_, _, _, _, o}:
      o

def Diff.puts(d: Diff) -> List<&2, Put>:
  match d:
    case Diff{_, ps, _, _, _}:
      ps

# g: the form before
def Step.moved(m: Moved, g: Form, rt: Ob.Obj, ms: Homes<Member>, ls: Labels, n: Nat, os: List<&2, Func>, +all: Bool) -> Step:
  match m:
    case Moved{t, +f, +d}:
      Step.if(Bool.or(all, Bool.or(Diff.has_over(d), Bool.not(Form.is_eq(f, g)))), t, d, rt, Members.numbers(Diff.puts(d), ms), ls, n, f, os, all)

# a function that is gone has no number
def Funcs.zero(fs: List<&2, Func>, ms: Homes<Member>) -> Homes<Member>:
  match fs:
    case Nil{}:
      ms
    case Con{f, rest}:
      Funcs.zero(rest, Members.number(Put{f, 0}, ms))

def Funcs.gone(fs: List<&2, Func>, r: List<&2, Put>) -> List<&2, Put>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Funcs.gone(rest, Con{Put{f, 0}, r})

def Step.gone(cuts: List<&2, Func>, s: Step) -> Step:
  match s:
    case Step{l, ps, fs, bs, over, all}:
      Step{l, Funcs.gone(cuts, ps), fs, bs, over, all}

def Step.pages(same: Bool, t: Pages, +g: Form, +f: Form, +es: List<&2, Edit>, rt: Ob.Obj, +ms: Homes<Member>, ls: Labels, n: Nat, os: List<&2, Func>, +r: U32) -> Step:
  match same:
    case True{}:
      +fs = Edits.cuts(es, Nil{})
      Step.gone(fs, Step.moved(Pages.move(t, g, f, Edits.sets(es, Nil{}), fs, r), g, rt, ms, ls, n, os, False{}))
    case False{}:
      Step.moved(Pages.move(Pages.none{}, Form{Form.places(f), 0, 0, 0n}, f, Members.funcs(ms), Nil{}, r), g, rt, ms, ls, n, os, True{})

def Step.count(l: Linked, +rt: Ob.Obj, +es: List<&2, Edit>, +n: Nat) -> Step:
  match l:
    case Linked{+old, ms, ls, _, +g, t, os}:
      +f = Form.of(U32.from_nat(n))
      +r = Runtime.end(Obj.count(rt))
      Step.pages(Bool.and(Nat.is_eq(Form.places(f), Form.places(g)), U32.is_eq(r, Runtime.end(Obj.count(old)))), t, g, f, es, rt, Funcs.zero(Edits.cuts(es, Nil{}), Edits.members(es, ms)), Labels.less(Obj.labels(old), Edits.labels(es, Labels.more(Obj.labels(rt), Labels.rest(ls)))), n, os, r)

# the program l with the runtime rt after the edits es
def Linked.step(+l: Linked, rt: Ob.Obj, +es: List<&2, Edit>) -> Step:
  Step.count(l, rt, es, Edits.count(es, Linked.count(l)))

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

# the bytes of k, the last one first, then r
def Bytes.back(k: List<&2, Word(8n)>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match k:
    case Nil{}:
      r
    case Con{b, rest}:
      Bytes.back(rest, Con{b, r})

# the name of the function ds of h with its size, then r
def Home.name(h: Nt.Home, +ds: List<&2, U32>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match h:
    case Nt.Home.def{s, +k}:
      By.Uleb.nat(1n+Nat.add(List.length(&2, U32, ds), List.length(&2, Word(8n), k)), Bytes.back(Bytes.back(k, Nil{}), By.Put(Side.sign(s), Digits.put(ds, r))))
    case Nt.Home.rt{}:
      By.Uleb.nat(Nat.add(4n, List.length(&2, U32, ds)), By.Puts([114, 116, 40], Digits.put(ds, By.Put(41, r))))

def Func.name(f: Func, i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match f:
    case Func{_, h, _, ds, _, _, _}:
      By.Uleb(i, Home.name(h, ds, r))

# those of the w places of t, the first of which has the number i
def Cells.names(t: Cells, +w: U32, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Cells.free{}:
      r
    case Cells.fn{f}:
      Func.name(f, i, r)
    case Cells.node{_, lo, hi}:
      +v = U32.shr(w)
      Cells.names(lo, v, i, Cells.names(hi, v, U32.add(i, v), r))

def Fillers.types(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Fillers.types(p, By.Put(0, r))

def Cells.types(t: Cells, +w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Cells.free{}:
      Fillers.types(U32.to_nat(w), r)
    case Cells.fn{f}:
      By.Uleb(Func.type(f), r)
    case Cells.node{_, lo, hi}:
      +v = U32.shr(w)
      Cells.types(lo, v, Cells.types(hi, v, r))

def Funcs.rev(fs: List<&2, Func>, r: List<&2, Func>) -> List<&2, Func>:
  match fs:
    case Nil{}:
      r
    case Con{f, rest}:
      Funcs.rev(rest, Con{f, r})

# Blocks
# ------

# the first functions of fs in 2^n places, and those after them
type Taken is Data:
  Taken{cs: Cells, fs: List<&2, Func>}

def Taken.hi(lo: Cells, r: Taken) -> Taken:
  match r:
    case Taken{hi, fs}:
      Taken{Cells.pair(lo, hi), fs}

def Taken.lo(r: Taken, more: List<&2, Func> -> Taken) -> Taken:
  match r:
    case Taken{lo, fs}:
      Taken.hi(lo, more(fs))

def Cells.take(n: Nat, fs: List<&2, Func>) -> Taken:
  match n fs:
    case _ Nil{}:
      Taken{Cells.free{}, Nil{}}
    case 0n Con{f, rest}:
      Taken{Cells.fn{f}, rest}
    case 1n++p Con{f, rest}:
      Taken.lo(Cells.take(p, Con{f, rest}), gs => Cells.take(p, gs))

def Blocks.next(r: Taken, j: U32, more: List<&2, Func> -> List<&2, Block>) -> List<&2, Block>:
  match r:
    case Taken{cs, fs}:
      Con{Block{j, cs}, more(fs)}

# the functions fs in n blocks, the first of which is j
def Funcs.blocks(n: Nat, fs: List<&2, Func>, +j: U32) -> List<&2, Block>:
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Blocks.next(Cells.take(4n, fs), j, gs => Funcs.blocks(p, gs, U32.inc(j)))

# their sum, but for next and over
def Blocks.sum(bs: List<&2, Block>, s: Sum) -> Sum:
  match bs:
    case Nil{}:
      s
    case Con{Block{j, cs}, rest}:
      Blocks.sum(rest, Sum.add(Cells.sum(cs, 16, U32.shln(j, 4n)), s))

# the functions of the runtime
def Runtime.blocks(+rt: Ob.Obj) -> List<&2, Block>:
  Funcs.blocks(U32.to_nat(Blocks.count(U32.from_nat(Obj.count(rt)))), Funcs.rev(Home.funcs(Nt.Home.rt{}, rt, Nil{}), Nil{}), 0)

# the functions os, which have the numbers from i on
def Over.blocks(+os: List<&2, Func>, i: U32) -> List<&2, Block>:
  Funcs.blocks(U32.to_nat(Blocks.count(U32.from_nat(List.length(&2, Func, os)))), os, U32.shrn(i, 4n))

def Linked.end(l: Linked) -> U32:
  match l:
    case Linked{rt, _, _, _, f, _, _}:
      Pages.end(Runtime.end(Obj.count(rt)), f)

def Linked.sum(+l: Linked) -> Sum:
  Blocks.sum(Runtime.blocks(Linked.runtime(l)), Blocks.sum(Over.blocks(Linked.over(l), Linked.end(l)), Pages.sum(Linked.pages(l))))

# Patches
# -------
#
# The host keeps the module as arrays of pieces, and gets only those that an edit
# changes. A piece has a kind k and an index i. The module is the pieces of these kinds,
# one kind after the other: A (all before the types), T (the types of the functions of a
# block), E (the tables), X (the table's entries of a block), C (the head of the code), F
# (a function), H (the head of the names), M (the names of a block). N says how many
# numbers there are.

type Patch is Data:
  Patch.count{n: U32}
  Patch.start{top: U32, n: U32, tz: Nat}
  Patch.tables{n: U32, alloc: U32}
  Patch.entries{j: U32}
  Patch.code{n: U32, size: Nat}
  Patch.names{n: Nat, z: Nat}
  Patch.fn{i: U32, b: Ob.Body, t: Ob.Rows}
  Patch.block{j: U32, cs: Cells}

def Put.number(+x: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  By.Put(x, By.Put(U32.shrn(x, 8n), By.Put(U32.shrn(x, 16n), By.Put(U32.shrn(x, 24n), r))))

type Piece is Data:
  Piece{k: U32, i: U32, bs: List<&2, Word(8n)>}

# the bytes of a piece: its kind, its index, how many bytes it has, and these; then r
def Piece.put(p: Piece, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match p:
    case Piece{k, i, +bs}:
      By.Put(k, Put.number(i, Put.number(U32.from_nat(List.length(&2, Word(8n), bs)), List.append(&2, Word(8n), bs, r))))

# how many bytes the LEB128 of all numbers below n are
def Counts.room(+n: U32) -> Nat:
  Nat.add(U32.to_nat(n), Nat.add(U32.to_nat(U32.sub(U32.max(n, 128), 128)), Nat.add(U32.to_nat(U32.sub(U32.max(n, 16384), 16384)), U32.to_nat(U32.sub(U32.max(n, 2097152), 2097152)))))

# the sections 4 to 9, up to the entries of the table, which take z bytes
def Tables.head(+n: U32, z: Nat, alloc: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  +a = alloc
  Md.Section(4, By.Puts([1, 112, 0], By.Uleb(n, Nil{})),
    Md.Section(5, By.Puts([1, 0], By.Uleb.nat(Rt.Start.pages(), Nil{})),
    Md.Section(6, Md.Globals.content(Md.Regs.start(Rt.Layout.main())),
    Md.Section(7, Md.Exports.content(U32.to_nat(a), 1n+U32.to_nat(a)),
    By.Put(9, By.Uleb.nat(Nat.add(5n, Nat.add(Uleb.room(n), z)), By.Puts([1, 0, 65, 0, 11], By.Uleb(n, r))))))))

# the numbers from i on, n of them
def Counts.from(n: Nat, +i: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      By.Uleb(i, Counts.from(p, U32.inc(i), r))

# the pieces of a patch
def Patch.pieces(p: Patch) -> List<&2, Piece>:
  match p:
    case Patch.count{n}:
      [Piece{78, n, Nil{}}]
    case Patch.start{top, n, tz}:
      [Piece{65, 0, Md.Module.start(U32.to_nat(top), U32.to_nat(n), tz, Nil{})}]
    case Patch.tables{+n, alloc}:
      [Piece{69, 0, Tables.head(n, Counts.room(n), alloc, Nil{})}]
    case Patch.entries{+j}:
      [Piece{88, j, Counts.from(16n, U32.shln(j, 4n), Nil{})}]
    case Patch.code{n, size}:
      [Piece{67, 0, Md.Module.code(U32.to_nat(n), size, Nil{})}]
    case Patch.names{+n, z}:
      [Piece{72, 0, Md.Names.head(Nat.add(Uleb.room(U32.from_nat(n)), z), By.Uleb.nat(n, Nil{}))}]
    case Patch.fn{i, b, t}:
      [Piece{70, i, Ob.Body.bytes(b, t, Nil{})}]
    case Patch.block{+j, +cs}:
      [Piece{84, j, Cells.types(cs, 16, Nil{})}, Piece{77, j, Cells.names(cs, 16, U32.shln(j, 4n), Nil{})}]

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
    case Patch.block{_, _}:
      U32.to_nat(600)
    case _:
      64n

def Free.patch(i: U32) -> Patch:
  Patch.fn{i, Ob.Body.filler(), Ob.Rows{Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}}}

def Frees.patches(fs: List<&2, U32>, r: List<&2, Patch>) -> List<&2, Patch>:
  match fs:
    case Nil{}:
      r
    case Con{i, rest}:
      Frees.patches(rest, Con{Free.patch(i), r})

# n fillers from the number i on
def Fillers.patches(n: Nat, +i: U32, r: List<&2, Patch>) -> List<&2, Patch>:
  match n:
    case 0n:
      r
    case 1n+p:
      Fillers.patches(p, U32.inc(i), Con{Free.patch(i), r})

def Entries.patches(n: Nat, +j: U32, r: List<&2, Patch>) -> List<&2, Patch>:
  match n:
    case 0n:
      r
    case 1n+p:
      Entries.patches(p, U32.inc(j), Con{Patch.entries{j}, r})

def Blocks.patches(bs: List<&2, Block>, r: List<&2, Patch>) -> List<&2, Patch>:
  match bs:
    case Nil{}:
      r
    case Con{Block{j, cs}, rest}:
      Blocks.patches(rest, Con{Patch.block{j, cs}, r})

# Functions that are not what they were
# -------------------------------------

def Parts.same.if(same: Bool, rest: Unit -> Bool) -> Bool:
  match same:
    case True{}:
      rest(Unit{})
    case False{}:
      False{}

# whether the parts ps with the numbers of t and the parts qs with those of u are the
# same bytes. When they are not cut in the same way, this says no
def Parts.same(ps: List<&2, Ob.Part>, qs: List<&2, Ob.Part>, +t: Ob.Rows, +u: Ob.Rows) -> Bool:
  match ps qs:
    case Nil{} Nil{}:
      True{}
    case Con{Ob.Part.byte{a}, +ps2} Con{Ob.Part.byte{b}, +qs2}:
      Parts.same.if(U32.is_eq(a, b), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.four{a}, +ps2} Con{Ob.Part.four{b}, +qs2}:
      Parts.same.if(U32.is_eq(a, b), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.fn{r, p, x}, +ps2} Con{Ob.Part.fn{s, q, y}, +qs2}:
      Parts.same.if(U32.is_eq(Ob.Rows.fn(r, p, x, t), Ob.Rows.fn(s, q, y, u)), z => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.fn_low{r, p, x}, +ps2} Con{Ob.Part.fn_low{s, q, y}, +qs2}:
      Parts.same.if(U32.is_eq(Ob.Rows.fn(r, p, x, t), Ob.Rows.fn(s, q, y, u)), z => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.kind{p}, +ps2} Con{Ob.Part.kind{q}, +qs2}:
      Parts.same.if(U32.is_eq(Ob.Rows.kind(p, t), Ob.Rows.kind(q, u)), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.kind_low{p}, +ps2} Con{Ob.Part.kind_low{q}, +qs2}:
      Parts.same.if(U32.is_eq(Ob.Rows.kind(p, t), Ob.Rows.kind(q, u)), y => Parts.same(ps2, qs2, t, u))
    case Con{Ob.Part.ctor{p, f, a}, +ps2} Con{Ob.Part.ctor{q, g, b}, +qs2}:
      Parts.same.if(Bool.and(U32.is_eq(Ob.Rows.kind(p, t), Ob.Rows.kind(q, u)), Bool.and(U32.is_eq(f, g), U32.is_eq(a, b))), y => Parts.same(ps2, qs2, t, u))
    case _ _:
      False{}

def Body.same(b: Ob.Body, c: Ob.Body, t: Ob.Rows, u: Ob.Rows) -> Bool:
  match b c:
    case Ob.Body{_, m, ps} Ob.Body{_, n, qs}:
      Parts.same.if(Nat.is_eq(m, n), x => Parts.same(ps, qs, t, u))

# the numbers of the functions of one home, the last one first: all from 0 to n - 1 for
# the runtime
type Numbers is Data:
  Numbers.of{ns: Ob.Fns}
  Numbers.all{}

def Numbers.at(ns: Numbers, u: Nat) -> U32:
  match ns:
    case Numbers.of{t}:
      Ob.Fns.at(t, u)
    case Numbers.all{}:
      U32.from_nat(u)

def Body.moved(same: Bool, i: U32, b: Ob.Body, t: Ob.Rows, r: List<&2, Patch>) -> List<&2, Patch>:
  match same:
    case True{}:
      r
    case False{}:
      Con{Patch.fn{i, b, t}, r}

# the functions bs of a home, the last one first, of which there are n, but for those that
# are where they were and the same bytes. cs, m, ms, u: what the home was
def Bodies.moved(bs: List<&2, Ob.Body>, n: Nat, cs: List<&2, Ob.Body>, m: Nat, +ns: Numbers, +ms: Numbers, +t: Ob.Rows, +u: Ob.Rows, r: List<&2, Patch>) -> List<&2, Patch>:
  match bs n cs m:
    case Con{+b, rest} 1n++p Con{c, more} 1n++q:
      Bodies.moved(rest, p, more, q, ns, ms, t, u, Body.moved(Parts.same.if(U32.is_eq(Numbers.at(ns, p), Numbers.at(ms, q)), x => Body.same(b, c, t, u)), Numbers.at(ns, p), b, t, r))
    case Con{b, rest} 1n++p Nil{} _:
      Bodies.moved(rest, p, Nil{}, 0n, ns, ms, t, u, Con{Patch.fn{Numbers.at(ns, p), b, t}, r})
    case Con{b, rest} 1n++p Con{_, _} 0n:
      Bodies.moved(rest, p, Nil{}, 0n, ns, ms, t, u, Con{Patch.fn{Numbers.at(ns, p), b, t}, r})
    case _ _ _ _:
      r

# bs without its first n functions
def Bodies.drop(n: Nat, bs: List<&2, Ob.Body>) -> List<&2, Ob.Body>:
  List.drop(&2, Ob.Body, bs, n)

def Obj.list(o: Ob.Obj) -> List<&2, Ob.Body>:
  match o:
    case Ob.Obj{_, _, bs, _}:
      bs

# the last functions of bs, of which there are n, that the home did not have when it had
# m; then those of the others that are not what they were
def Obj.moved(+o: Ob.Obj, +p: Ob.Obj, +ns: Numbers, ms: Numbers, +t: Ob.Rows, u: Ob.Rows, r: List<&2, Patch>) -> List<&2, Patch>:
  +n = Obj.count(o)
  +m = Obj.count(p)
  +k = Nat.min(n, m)
  Bodies.moved(List.take(&2, Ob.Body, Obj.list(o), Nat.sub(n, k)), n, Nil{}, 0n, ns, Numbers.all{}, t, t,
    Bodies.moved(Bodies.drop(Nat.sub(n, k), Obj.list(o)), k, Bodies.drop(Nat.sub(m, k), Obj.list(p)), k, ns, ms, t, u, r))

# those of a home that is another one than before, or names functions that moved
def Member.moved(m: Maybe<&2, Member>, was: Maybe<&2, Member>, +old: Linked, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match m was:
    case Some{Member{+o, ns}} Some{Member{+p, ms}}:
      Obj.moved(o, p, Numbers.of{ns}, Numbers.of{ms}, Members.rows(Obj.tables(o), Linked.members(new), Labels.trie(Linked.labels(new))), Members.rows(Obj.tables(p), Linked.members(old), Labels.trie(Linked.labels(old))), r)
    case Some{Member{+o, ns}} None{}:
      +t = Members.rows(Obj.tables(o), Linked.members(new), Labels.trie(Linked.labels(new)))
      Obj.moved(o, Ob.Obj.empty(), Numbers.of{ns}, Numbers.all{}, t, t, r)
    case None{} _:
      r

def Homes.moved(hs: List<&2, Nt.Home>, +old: Linked, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match hs:
    case Nil{}:
      r
    case Con{+h, rest}:
      Homes.moved(rest, old, new, Member.moved(Homes.get(Member, h, Linked.members(new)), Homes.get(Member, h, Linked.members(old)), old, new, r))

def Side.patches(t: Nm.Trie<Member>, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, _, m, lo, hi}:
      Side.patches(lo, new, Side.patches(hi, new, Member.moved(m, None{}, new, new, r)))

def Members.patches(ms: Homes<Member>, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match ms:
    case Homes{cs, vs, ts}:
      Side.patches(cs, new, Side.patches(vs, new, Side.patches(ts, new, r)))

def Linked.rows(o: Ob.Obj, l: Linked) -> Ob.Rows:
  match l:
    case Linked{_, ms, ls, _, _, _, _}:
      Members.rows(Obj.tables(o), ms, Labels.trie(ls))

# Steps
# -----

def Patches.if(same: Bool, p: Unit -> List<&2, Patch>, r: List<&2, Patch>) -> List<&2, Patch>:
  match same:
    case True{}:
      r
    case False{}:
      List.append(&2, Patch, p(Unit{}), r)

# what comes before the functions, and between them. m and n: how many numbers there were,
# and are; k: how many functions; a: the number of alloc, moved: which was another one
def Sum.patches(v: Sum, w: Sum, +m: U32, +n: U32, k: Nat, a: U32, moved: Bool, r: List<&2, Patch>) -> List<&2, Patch>:
  match v w:
    case Sum{_, t, _, p, _, _} Sum{size, +u, z, +q, _, _}:
      +same = U32.is_eq(m, n)
      Con{Patch.code{n, size}, Con{Patch.names{k, z},
        Patches.if(Bool.and(same, Bool.and(Nat.is_eq(t, u), U32.is_eq(p, q))), x => [Patch.start{q, n, u}],
          Patches.if(Bool.and(same, Bool.not(moved)), x => [Patch.count{n}, Patch.tables{n, a}], Entries.patches(U32.to_nat(U32.sub(U32.shrn(U32.max(m, n), 4n), U32.shrn(m, 4n))), U32.shrn(m, 4n), r)))}}

def Types.same(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>) -> Bool:
  match bs cs:
    case Nil{} Nil{}:
      True{}
    case Con{b, +r} Con{c, +s}:
      Parts.same.if(U32.is_eq(Body.type(b), Body.type(c)), x => Types.same(r, s))
    case _ _:
      False{}

# the runtime's functions, and the free numbers after them
def Runtime.patches(+o: Ob.Obj, +p: Ob.Obj, +old: Linked, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  +n = Obj.count(o)
  Patches.if(Types.same(Obj.list(o), Obj.list(p)), x => Blocks.patches(Runtime.blocks(o), Fillers.patches(Nat.sub(U32.to_nat(Runtime.end(n)), n), U32.from_nat(n), Nil{})),
    Obj.moved(o, p, Numbers.all{}, Numbers.all{}, Linked.rows(o, new), Linked.rows(p, old), r))

# the numbers after the pages, but for the functions
def Over.patches(+l: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  +os = Linked.over(l)
  +i = U32.add(Linked.end(l), U32.from_nat(List.length(&2, Func, os)))
  Blocks.patches(Over.blocks(os, Linked.end(l)), Fillers.patches(U32.to_nat(U32.sub(Linked.width(l), i)), i, r))

def Side.moved(+s: Nt.Side, t: Nm.Trie<Member>, +old: Linked, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match t:
    case Nm.Trie.empty{}:
      r
    case Nm.Trie.node{_, k, m, lo, hi}:
      Side.moved(s, lo, old, new, Side.moved(s, hi, old, new, Member.moved(m, Homes.get(Member, Nt.Home.def{s, k}, Linked.members(old)), old, new, r)))

def Members.moved(ms: Homes<Member>, +old: Linked, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match ms:
    case Homes{cs, vs, ts}:
      Side.moved(Nt.Side.call{}, cs, old, new, Side.moved(Nt.Side.value{}, vs, old, new, Side.moved(Nt.Side.tree{}, ts, old, new, r)))

# labels: whether one of them has another number, which any home may name
def Step.homes(all: Bool, labels: Bool, hs: List<&2, Nt.Home>, +old: Linked, +new: Linked, r: List<&2, Patch>) -> List<&2, Patch>:
  match all labels:
    case True{} _:
      Members.patches(Linked.members(new), new, r)
    case False{} True{}:
      Members.moved(Linked.members(new), old, new, r)
    case False{} False{}:
      Homes.moved(hs, old, new, r)

# what the host needs to come from the program old to that of s. hs: the homes that are
# not what they were, or may name a function that moved
def Step.patches(s: Step, +old: Linked, hs: List<&2, Nt.Home>) -> List<&2, Patch>:
  match s:
    case Step{+new, _, fs, bs, over, all}:
      +r = Obj.count(Linked.runtime(new))
      Sum.patches(Linked.sum(old), Linked.sum(new), Linked.width(old), Linked.width(new), Nat.add(r, Linked.count(new)), U32.from_nat(Nat.sub(r, 2n)), Bool.not(Nat.is_eq(r, Obj.count(Linked.runtime(old)))),
        Runtime.patches(Linked.runtime(new), Linked.runtime(old), old, new,
          Patches.if(Bool.not(over), x => Over.patches(new, Nil{}),
            Frees.patches(fs, Blocks.patches(bs, Step.homes(all, Labels.moved(Linked.labels(new)), hs, old, new, Nil{}))))))

def Sum.fits(s: Sum, n: U32) -> Bool:
  match s:
    case Sum{size, _, z, _, _, _}:
      Bool.and(U32.is_lt(n, 134217728), Bool.and(Nt.Nat.fits(Nat.add(5n, size)), Nt.Nat.fits(Nat.add(32n, z))))

# whether the numbers of l fit into the format
def Linked.fits(+l: Linked) -> Bool:
  Bool.and(Nat.is_lt(Nat.add(Obj.count(Linked.runtime(l)), Linked.count(l)), U32.to_nat(134217728)),
    Bool.and(Nat.is_lt(List.length(&2, List<&2, Word(8n)>, Labels.others(Linked.labels(l))), U32.to_nat(33554368)), Sum.fits(Linked.sum(l), Linked.width(l))))

# Modules
# -------

def Blocks.types(bs: List<&2, Block>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Block{_, cs}, rest}:
      Cells.types(cs, 16, Blocks.types(rest, r))

def Pages.types(t: Pages, +w: U32, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Pages.none{}:
      r
    case Pages.page{_, p}:
      Cells.types(Page.cells(p), w, r)
    case Pages.node{_, lo, hi}:
      Pages.types(lo, w, Pages.types(hi, w, r))

def Blocks.names(bs: List<&2, Block>, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Block{j, cs}, rest}:
      Cells.names(cs, 16, U32.shln(j, 4n), Blocks.names(rest, r))

# d: how deep t is; a: its first page; i: the first number of all pages
def Pages.names(d: Nat, t: Pages, +a: U32, +i: U32, +w: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match d t:
    case _ Pages.none{}:
      r
    case _ Pages.page{_, p}:
      Cells.names(Page.cells(p), U32.shln(1, w), U32.add(i, U32.shln(a, w)), r)
    case 1n++e Pages.node{_, lo, hi}:
      Pages.names(e, lo, a, i, w, Pages.names(e, hi, U32.add(a, U32.shln(1, e)), i, w, r))
    case 0n Pages.node{_, _, _}:
      r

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

def Rows.none() -> Ob.Rows:
  Ob.Rows{Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}, Ob.Row.none{}}

def Fillers.code(n: Nat, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match n:
    case 0n:
      r
    case 1n+p:
      Ob.Body.bytes(Ob.Body.filler(), Rows.none(), Fillers.code(p, r))

# the functions of the w places of t. ts: the numbers for the homes; t0: for the others
def Func.code(f: Func, ts: Homes<Ob.Rows>, t0: Ob.Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match f:
    case Func{_, h, _, _, _, _, b}:
      Ob.Body.bytes(b, Maybe.default(&2, Ob.Rows, Homes.get(Ob.Rows, h, ts), t0), r)

def Cells.code(t: Cells, +w: U32, +ts: Homes<Ob.Rows>, +t0: Ob.Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Cells.free{}:
      Fillers.code(U32.to_nat(w), r)
    case Cells.fn{f}:
      Func.code(f, ts, t0, r)
    case Cells.node{_, lo, hi}:
      +v = U32.shr(w)
      Cells.code(lo, v, ts, t0, Cells.code(hi, v, ts, t0, r))

def Blocks.code(bs: List<&2, Block>, +ts: Homes<Ob.Rows>, +t0: Ob.Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match bs:
    case Nil{}:
      r
    case Con{Block{_, cs}, rest}:
      Cells.code(cs, 16, ts, t0, Blocks.code(rest, ts, t0, r))

def Pages.code(t: Pages, +w: U32, +ts: Homes<Ob.Rows>, +t0: Ob.Rows, r: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match t:
    case Pages.none{}:
      r
    case Pages.page{_, p}:
      Cells.code(Page.cells(p), w, ts, t0, r)
    case Pages.node{_, lo, hi}:
      Pages.code(lo, w, ts, t0, Pages.code(hi, w, ts, t0, r))

def Module.of(s: Sum, +n: U32, +a: U32, +k: Nat, types: List<&2, Word(8n)> -> List<&2, Word(8n)>, code: List<&2, Word(8n)> -> List<&2, Word(8n)>, names: List<&2, Word(8n)> -> List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match s:
    case Sum{size, tz, z, top, _, _}:
      Md.Module.start(U32.to_nat(top), U32.to_nat(n), tz, types(
        Tables.head(n, Counts.room(n), a, Counts.from(U32.to_nat(n), 0,
          Md.Module.code(U32.to_nat(n), size, code(
            Md.Names.head(Nat.add(Uleb.room(U32.from_nat(k)), z), By.Uleb.nat(k, names(Nil{})))))))))

# the module of the program l
def Linked.bytes(+l: Linked) -> List<&2, Word(8n)>:
  +rt = Linked.runtime(l)
  +f = Linked.form(l)
  +t = Linked.pages(l)
  +w = Form.width(f)
  +i = Runtime.end(Obj.count(rt))
  +as = Runtime.blocks(rt)
  +zs = Over.blocks(Linked.over(l), Linked.end(l))
  +ts = Homes.rows(Linked.members(l), l)
  +t0 = Linked.rows(rt, l)
  Module.of(Linked.sum(l), Linked.width(l), U32.from_nat(Nat.sub(Obj.count(rt), 2n)), Nat.add(Obj.count(rt), Linked.count(l)),
    r => Blocks.types(as, Pages.types(t, w, Blocks.types(zs, r))),
    r => Blocks.code(as, ts, t0, Pages.code(t, w, ts, t0, Blocks.code(zs, ts, t0, r))),
    r => Blocks.names(as, Pages.names(Form.depth(f), t, 0, i, Form.places(f), Blocks.names(zs, r))))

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
  Ob.Obj.add(Md.Export.run(), Ob.Obj.add(Md.Export.alloc(), Ob.Obj.funs(fs, rt)))
