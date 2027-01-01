# Link: the tree of the pages
# ===========================
#
# A tree of the depth d has places for 2^d pages, half of them on each side. Leaf is the
# page at a place, Cell the changes there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../../../../Shared/proofs/nat.bend as T
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# Powers of two
# -------------

def Two(e: Nat) -> Nat:
  Q.times2(e, 1n)

def two.fits(+e: Nat, +h: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}) -> {N.fits(Nu.n32(), Two(e)) == True{} : Bool}:
  %K.le.sub(1n+e, Nu.n32(), h) : {N.fits(_, Two(e)) == True{} : Bool}
  N.fits.more(1n+e, Nat.sub(Nu.n32(), 1n+e), Two(e), (%K.add.comm(e, 1n) : {N.fits(_, Two(e)) == True{} : Bool}; Dou.fits.times2(e, 1n, 1n, {==}) : {N.fits(1n+e, Two(e)) == True{} : Bool}))

# FACT: a tree of the depth 1 + e has 2^e places on each side
def half.two(+e: Nat, +h: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}) -> {Lk.Pages.half(e) == Two(e) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.shln(1, e)), U32.to_nat(U32.from_nat(Two(e))), Two(e), Equal.cong(U32, Nat, u => U32.to_nat(u), U32.shln(1, e), U32.from_nat(Two(e)), Q.u32.shl(e, 1n)), U321.to.from(Two(e), two.fits(e, h)))

def two.step(+e: Nat) -> {Two(1n+e) == Nat.add(Two(e), Two(e)) : Nat}:
  Equal.trans(Nat, Two(1n+e), Nat.double(Two(e)), Nat.add(Two(e), Two(e)), Equal.sym(Nat, Nat.double(Two(e)), Two(1n+e), Q.times2.out(e, 1n)), Q.twice(Two(e)))

def le.pred(a: Nat, b: Nat, h: {Nat.is_le(1n+a, b) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match a b:
    case 0n _:
      K.le.of_zero(b)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      le.pred(p, q, h)

# Changes
# -------

def Changes() -> Data:
  List<&2, Lk.Change>

# the changes at the place p
def Cell(d: Nat, t: Lk.Changes, +p: Nat) -> Lk.Changes:
  match d:
    case 0n:
      t
    case 1n++e:
      +t0 = t
      Bool.pick(Lk.Changes, Nat.is_lt(p, Lk.Pages.half(e)), Cell(e, Lk.Changes.lo(t0), p), Cell(e, Lk.Changes.hi(t0), Nat.sub(p, Lk.Pages.half(e))))

def Ch(d: Nat, t: Lk.Changes, p: Nat) -> Changes():
  Lk.Changes.list(Cell(d, t, p))

def go.here(b: Bool, +t: Lk.Changes, -lo: Lk.Changes -> Lk.Changes, -hi: Lk.Changes -> Lk.Changes, -f: Lk.Changes -> Lk.Changes, -g: Lk.Changes -> Lk.Changes, +c: Lk.Change,
  l: {Lk.Changes.list(f(lo(Lk.Changes.lo(t)))) == Con{c, Lk.Changes.list(f(Lk.Changes.lo(t)))} : Changes()},
  h: {Lk.Changes.list(g(hi(Lk.Changes.hi(t)))) == Con{c, Lk.Changes.list(g(Lk.Changes.hi(t)))} : Changes()}) ->
  {Lk.Changes.list(Bool.pick(Lk.Changes, b, f(Lk.Changes.lo(Lk.Changes.go(b, t, lo, hi))), g(Lk.Changes.hi(Lk.Changes.go(b, t, lo, hi))))) == Con{c, Lk.Changes.list(Bool.pick(Lk.Changes, b, f(Lk.Changes.lo(t)), g(Lk.Changes.hi(t))))} : Changes()}:
  match b:
    case True{}:
      l
    case False{}:
      h

# FACT: the change c is at the place p, after the others
def add.here(d: Nat, +t: Lk.Changes, +p: Nat, +c: Lk.Change) -> {Ch(d, Lk.Changes.add(d, t, p, c), p) == Con{c, Ch(d, t, p)} : Changes()}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      go.here(Nat.is_lt(p, Lk.Pages.half(e)), t, a => Lk.Changes.add(e, a, p, c), a => Lk.Changes.add(e, a, Nat.sub(p, Lk.Pages.half(e)), c), a => Cell(e, a, p), a => Cell(e, a, Nat.sub(p, Lk.Pages.half(e))), c,
        add.here(e, Lk.Changes.lo(t), p, c), add.here(e, Lk.Changes.hi(t), Nat.sub(p, Lk.Pages.half(e)), c))

# b: whether p is on the first side; c: whether q is
def go.other(b: Bool, c: Bool, +t: Lk.Changes, -lo: Lk.Changes -> Lk.Changes, -hi: Lk.Changes -> Lk.Changes, -f: Lk.Changes -> Lk.Changes, -g: Lk.Changes -> Lk.Changes,
  l: {b == True{} : Bool} -> {c == True{} : Bool} -> {Lk.Changes.list(f(lo(Lk.Changes.lo(t)))) == Lk.Changes.list(f(Lk.Changes.lo(t))) : Changes()},
  h: {b == False{} : Bool} -> {c == False{} : Bool} -> {Lk.Changes.list(g(hi(Lk.Changes.hi(t)))) == Lk.Changes.list(g(Lk.Changes.hi(t))) : Changes()}) ->
  {Lk.Changes.list(Bool.pick(Lk.Changes, c, f(Lk.Changes.lo(Lk.Changes.go(b, t, lo, hi))), g(Lk.Changes.hi(Lk.Changes.go(b, t, lo, hi))))) == Lk.Changes.list(Bool.pick(Lk.Changes, c, f(Lk.Changes.lo(t)), g(Lk.Changes.hi(t)))) : Changes()}:
  match b c:
    case True{} True{}:
      l({==}, {==})
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h({==}, {==})

def ne.zero(-G: Type, +p: Nat, +q: Nat, h: {Nat.is_eq(p, q) == False{} : Bool}, hp: {Nat.is_lt(p, 1n) == True{} : Bool}, hq: {Nat.is_lt(q, 1n) == True{} : Bool}) -> G:
  K.ft(G, (%K.lt.one(q, hq) : {Nat.is_eq(0n, _) == False{} : Bool}; (%K.lt.one(p, hp) : {Nat.is_eq(_, q) == False{} : Bool}; h)))

# a place on the second side, from there
def rest.lt(+e: Nat, +p: Nat, +hd: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, b: {Nat.is_lt(p, Lk.Pages.half(e)) == False{} : Bool}, hp: {Nat.is_lt(p, Two(1n+e)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(p, Lk.Pages.half(e)), Two(e)) == True{} : Bool}:
  T.sub.lt(Lk.Pages.half(e), p, Two(e), K.lt.not(p, Lk.Pages.half(e), b),
    (%Equal.sym(Nat, Lk.Pages.half(e), Two(e), half.two(e, hd)) : {Nat.is_lt(p, Nat.add(_, Two(e))) == True{} : Bool};
     %two.step(e) : {Nat.is_lt(p, _) == True{} : Bool}; hp : {Nat.is_lt(p, Nat.add(Lk.Pages.half(e), Two(e))) == True{} : Bool}))

# FACT: a change at another place does not show
def add.other(d: Nat, +t: Lk.Changes, +p: Nat, +q: Nat, +c: Lk.Change, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +h: {Nat.is_eq(p, q) == False{} : Bool}, +hp: {Nat.is_lt(p, Two(d)) == True{} : Bool}, +hq: {Nat.is_lt(q, Two(d)) == True{} : Bool}) ->
  {Ch(d, Lk.Changes.add(d, t, p, c), q) == Ch(d, t, q) : Changes()}:
  match d:
    case 0n:
      ne.zero({Ch(0n, Lk.Changes.add(0n, t, p, c), q) == Ch(0n, t, q) : Changes()}, p, q, h, hp, hq)
    case 1n++e:
      +z = half.two(e, hd)
      +he = le.pred(e, Nu.n32(), hd)
      go.other(Nat.is_lt(p, Lk.Pages.half(e)), Nat.is_lt(q, Lk.Pages.half(e)), t, a => Lk.Changes.add(e, a, p, c), a => Lk.Changes.add(e, a, Nat.sub(p, Lk.Pages.half(e)), c), a => Cell(e, a, q), a => Cell(e, a, Nat.sub(q, Lk.Pages.half(e))),
        b1 => b2 => add.other(e, Lk.Changes.lo(t), p, q, c, he, h, (%z : {Nat.is_lt(p, _) == True{} : Bool}; b1), (%z : {Nat.is_lt(q, _) == True{} : Bool}; b2)),
        +b1 => +b2 => add.other(e, Lk.Changes.hi(t), Nat.sub(p, Lk.Pages.half(e)), Nat.sub(q, Lk.Pages.half(e)), c, he,
          (%Equal.sym(Bool, Nat.is_eq(Nat.sub(p, Lk.Pages.half(e)), Nat.sub(q, Lk.Pages.half(e))), Nat.is_eq(p, q), T.sub.eq(Lk.Pages.half(e), p, q, K.lt.not(p, Lk.Pages.half(e), b1), K.lt.not(q, Lk.Pages.half(e), b2))) : {_ == False{} : Bool}; h),
          rest.lt(e, p, hd, b1, hp), rest.lt(e, q, hd, b2, hq)))

# The pages that come or go get an empty list of changes
# ------------------------------------------------------

def range.zero(b: Bool, +cs: Lk.Changes) -> {Lk.Changes.list(Lk.Range.if(b, cs, t => Lk.Changes.page{Lk.Changes.list(t)})) == Lk.Changes.list(cs) : Changes()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.eq(b: Bool, -x: Lk.Changes, -y: Lk.Changes, -v: Lk.Changes, -w: Lk.Changes, l: {Lk.Changes.list(x) == Lk.Changes.list(v) : Changes()}, h: {Lk.Changes.list(y) == Lk.Changes.list(w) : Changes()}) ->
  {Lk.Changes.list(Bool.pick(Lk.Changes, b, x, y)) == Lk.Changes.list(Bool.pick(Lk.Changes, b, v, w)) : Changes()}:
  match b:
    case True{}:
      l
    case False{}:
      h

def range.succ(b: Bool, +e: Nat, +cs: Lk.Changes, +p: Nat, -lo: Lk.Changes -> Lk.Changes, -hi: Lk.Changes -> Lk.Changes,
  l: {Ch(e, lo(Lk.Changes.lo(cs)), p) == Ch(e, Lk.Changes.lo(cs), p) : Changes()},
  h: {Ch(e, hi(Lk.Changes.hi(cs)), Nat.sub(p, Lk.Pages.half(e))) == Ch(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e))) : Changes()}) ->
  {Ch(1n+e, Lk.Range.if(b, cs, +t => Lk.Changes.node{lo(Lk.Changes.lo(t)), hi(Lk.Changes.hi(t))}), p) == Ch(1n+e, cs, p) : Changes()}:
  match b:
    case True{}:
      {==}
    case False{}:
      pick.eq(Nat.is_lt(p, Lk.Pages.half(e)), Cell(e, lo(Lk.Changes.lo(cs)), p), Cell(e, hi(Lk.Changes.hi(cs)), Nat.sub(p, Lk.Pages.half(e))), Cell(e, Lk.Changes.lo(cs), p), Cell(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e))), l, h)

def range.ch(d: Nat, +o: Nat, +n: Nat, +cs: Lk.Changes, +p: Nat) -> {Ch(d, Lk.Changes.range(d, o, n, cs), p) == Ch(d, cs, p) : Changes()}:
  match d:
    case 0n:
      range.zero(Lk.Range.same(o, n, 1n), cs)
    case 1n++e:
      +z = Lk.Pages.half(e)
      range.succ(Lk.Range.same(o, n, Nat.add(z, z)), e, cs, p, t => Lk.Changes.range(e, o, n, t), t => Lk.Changes.range(e, Nat.sub(o, z), Nat.sub(n, z), t),
        range.ch(e, o, n, Lk.Changes.lo(cs), p), range.ch(e, Nat.sub(o, z), Nat.sub(n, z), Lk.Changes.hi(cs), Nat.sub(p, z)))

# The changed tree
# ----------------

# the page at the place p
def Leaf(d: Nat, t: Lk.Pages, +p: Nat) -> Lk.Pages:
  match d:
    case 0n:
      t
    case 1n++e:
      +t0 = t
      Bool.pick(Lk.Pages, Nat.is_lt(p, Lk.Pages.half(e)), Leaf(e, Lk.Pages.lo(t0), p), Leaf(e, Lk.Pages.hi(t0), Nat.sub(p, Lk.Pages.half(e))))

def Fns() -> Data:
  List<&2, Lk.Func>

def Fs(d: Nat, t: Lk.Pages, p: Nat) -> Fns():
  Lk.Pages.funcs(Leaf(d, t, p))

def pair.lo(l: Lk.Pages, h: Lk.Pages) -> {Lk.Pages.lo(Lk.Pages.pair(l, h)) == l : Lk.Pages}:
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      {==}
    case Lk.Pages.none{} Lk.Pages.page{_, _}:
      {==}
    case Lk.Pages.none{} Lk.Pages.node{_, _, _}:
      {==}
    case Lk.Pages.page{_, _} _:
      {==}
    case Lk.Pages.node{_, _, _} _:
      {==}

def pair.hi(l: Lk.Pages, h: Lk.Pages) -> {Lk.Pages.hi(Lk.Pages.pair(l, h)) == h : Lk.Pages}:
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      {==}
    case Lk.Pages.none{} Lk.Pages.page{_, _}:
      {==}
    case Lk.Pages.none{} Lk.Pages.node{_, _, _}:
      {==}
    case Lk.Pages.page{_, _} _:
      {==}
    case Lk.Pages.node{_, _, _} _:
      {==}

def put.funcs(c: Maybe<&2, Lk.Cells>, +cs: Lk.Cells, +os: Fns(), +f: Lk.Func, -next: Lk.Cells -> Fns() -> Lk.Page, -fs: Fns(), h: @+t: Lk.Cells -> @+ps: Fns() -> {Lk.Page.funcs(next(t, ps)) == fs : Fns()}) ->
  {Lk.Page.funcs(Lk.Page.put(c, cs, os, f, next)) == fs : Fns()}:
  match c:
    case Some{+t}:
      h(t, os)
    case None{}:
      h(cs, Con{f, os})

def lay.funcs(gs: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns()) -> {Lk.Page.funcs(Lk.Page.lay(gs, w, fs, cs, os)) == fs : Fns()}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      put.funcs(Lk.Cells.or(Lk.Cells.put(w, cs, Lk.Func.x(g), g), u => Lk.Cells.put(w, cs, 0, g)), cs, os, g, t => ps => Lk.Page.lay(rest, w, fs, t, ps), fs, +t => +ps => lay.funcs(rest, w, fs, t, ps))

# FACT: a page has the functions that it was made of
def of.funcs(+fs: Fns(), +w: Nat) -> {Lk.Page.funcs(Lk.Page.of(fs, w)) == fs : Fns()}:
  lay.funcs(fs, w, fs, Lk.Cells.free{}, Nil{})

def none.pick(b: Bool, -x: Lk.Changes, -y: Lk.Changes, l: {Lk.Changes.list(x) == Nil{} : Changes()}, h: {Lk.Changes.list(y) == Nil{} : Changes()}) -> {Lk.Changes.list(Bool.pick(Lk.Changes, b, x, y)) == Nil{} : Changes()}:
  match b:
    case True{}:
      l
    case False{}:
      h

# no change at all
def none.ch(d: Nat, +p: Nat) -> {Ch(d, Lk.Changes.none{}, p) == Nil{} : Changes()}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      none.pick(Nat.is_lt(p, Lk.Pages.half(e)), Cell(e, Lk.Changes.none{}, p), Cell(e, Lk.Changes.none{}, Nat.sub(p, Lk.Pages.half(e))), none.ch(e, p), none.ch(e, Nat.sub(p, Lk.Pages.half(e))))

def leaf.funcs(n: Nat, +fs: Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +p: Nat, h: {Nat.is_lt(p, n) == True{} : Bool}) -> {Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)) == fs : Fns()}:
  match n:
    case 0n:
      K.lt.zero({Lk.Pages.funcs(Lk.Pages.leaf(0n, fs, a, y, deep)) == fs : Fns()}, p, h)
    case 1n+_:
      of.funcs(fs, Lk.Layout.places(y))

def pair.leaf(b: Bool, +e: Nat, +l: Lk.Pages, +h: Lk.Pages, +p: Nat, -cs: Changes(), -ds: Changes(), -t: Lk.Pages, -u: Lk.Pages, x: {b == True{} : Bool} -> {Fs(e, l, p) == Lk.Funcs.edit(cs, Lk.Pages.funcs(t)) : Fns()},
  y: {b == False{} : Bool} -> {Fs(e, h, Nat.sub(p, Lk.Pages.half(e))) == Lk.Funcs.edit(ds, Lk.Pages.funcs(u)) : Fns()}) ->
  {Lk.Pages.funcs(Bool.pick(Lk.Pages, b, Leaf(e, Lk.Pages.lo(Lk.Pages.pair(l, h)), p), Leaf(e, Lk.Pages.hi(Lk.Pages.pair(l, h)), Nat.sub(p, Lk.Pages.half(e))))) ==
    Lk.Funcs.edit(Bool.pick(Changes(), b, cs, ds), Lk.Pages.funcs(Bool.pick(Lk.Pages, b, t, u))) : Fns()}:
  match b:
    case True{}:
      %Equal.sym(Lk.Pages, Lk.Pages.lo(Lk.Pages.pair(l, h)), l, pair.lo(l, h)) : {Lk.Pages.funcs(Leaf(e, _, p)) == Lk.Funcs.edit(cs, Lk.Pages.funcs(t)) : Fns()}
      x({==})
    case False{}:
      %Equal.sym(Lk.Pages, Lk.Pages.hi(Lk.Pages.pair(l, h)), h, pair.hi(l, h)) : {Lk.Pages.funcs(Leaf(e, _, Nat.sub(p, Lk.Pages.half(e)))) == Lk.Funcs.edit(ds, Lk.Pages.funcs(u)) : Fns()}
      y({==})

def list.pick(b: Bool, -x: Lk.Changes, -y: Lk.Changes) -> {Lk.Changes.list(Bool.pick(Lk.Changes, b, x, y)) == Bool.pick(Changes(), b, Lk.Changes.list(x), Lk.Changes.list(y)) : Changes()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# past the first half
def rest.in(+z: Nat, +p: Nat, +n: Nat, h: {Nat.is_lt(p, n) == True{} : Bool}, b: {Nat.is_lt(p, z) == False{} : Bool}) -> {Nat.is_lt(Nat.sub(p, z), Nat.sub(n, z)) == True{} : Bool}:
  +zp = K.lt.not(p, z, b)
  +pn = {h : {Nat.is_lt(p, n) == True{} : Bool}}
  %Equal.sym(Cmp, Nat.cmp(Nat.sub(p, z), Nat.sub(n, z)), Nat.cmp(p, n), T.cmp.sub(z, p, n, zp, K.le.trans(z, p, n, zp, K.lt.weak(p, n, pn)))) : {Cmp.is_lt(_) == True{} : Bool}
  pn

def change.node(+e: Nat, +t: Lk.Pages, +cs: Lk.Changes, +n: Nat, +a: U32, +y: Lk.Layout, +deep: Nat, +p: Nat, +h: {Nat.is_lt(p, n) == True{} : Bool},
  l: {Fs(e, Lk.Pages.change(e, Lk.Pages.lo(t), Lk.Changes.lo(cs), n, a, y, deep), p) == Lk.Funcs.edit(Ch(e, Lk.Changes.lo(cs), p), Fs(e, Lk.Pages.lo(t), p)) : Fns()},
  r: {Nat.is_lt(Nat.sub(p, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e))) == True{} : Bool} -> {Fs(e, Lk.Pages.change(e, Lk.Pages.hi(t), Lk.Changes.hi(cs), Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep), Nat.sub(p, Lk.Pages.half(e))) ==
    Lk.Funcs.edit(Ch(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e))), Fs(e, Lk.Pages.hi(t), Nat.sub(p, Lk.Pages.half(e)))) : Fns()}) ->
  {Fs(1n+e, Lk.Pages.pair(Lk.Pages.change(e, Lk.Pages.lo(t), Lk.Changes.lo(cs), n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), Lk.Changes.hi(cs), Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep)), p) ==
    Lk.Funcs.edit(Ch(1n+e, cs, p), Fs(1n+e, t, p)) : Fns()}:
  %Equal.sym(Changes(), Ch(1n+e, cs, p), Bool.pick(Changes(), Nat.is_lt(p, Lk.Pages.half(e)), Ch(e, Lk.Changes.lo(cs), p), Ch(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e)))),
    list.pick(Nat.is_lt(p, Lk.Pages.half(e)), Cell(e, Lk.Changes.lo(cs), p), Cell(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e))))) :
    {Fs(1n+e, Lk.Pages.pair(Lk.Pages.change(e, Lk.Pages.lo(t), Lk.Changes.lo(cs), n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), Lk.Changes.hi(cs), Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep)), p) == Lk.Funcs.edit(_, Fs(1n+e, t, p)) : Fns()}
  pair.leaf(Nat.is_lt(p, Lk.Pages.half(e)), e, Lk.Pages.change(e, Lk.Pages.lo(t), Lk.Changes.lo(cs), n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), Lk.Changes.hi(cs), Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep), p,
    Ch(e, Lk.Changes.lo(cs), p), Ch(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e))), Leaf(e, Lk.Pages.lo(t), p), Leaf(e, Lk.Pages.hi(t), Nat.sub(p, Lk.Pages.half(e))), b => l, b => r(rest.in(Lk.Pages.half(e), p, n, h, b)))

def change.none(d: Nat, -t: Lk.Pages, -n: Nat, -a: U32, -y: Lk.Layout, -deep: Nat, -p: Nat) -> {Fs(d, Lk.Pages.change(d, t, Lk.Changes.none{}, n, a, y, deep), p) == Fs(d, t, p) : Fns()}:
  match d:
    case 0n:
      {==}
    case 1n+_:
      {==}

# FACT: the page at the place p has its functions after its changes. n: how many pages
# there are then
def change.funcs(d: Nat, +t: Lk.Pages, cs: Lk.Changes, +n: Nat, +a: U32, +y: Lk.Layout, +deep: Nat, +p: Nat, +h: {Nat.is_lt(p, n) == True{} : Bool}) ->
  {Fs(d, Lk.Pages.change(d, t, cs, n, a, y, deep), p) == Lk.Funcs.edit(Ch(d, cs, p), Fs(d, t, p)) : Fns()}:
  match d cs:
    case +d0 Lk.Changes.none{}:
      %Equal.sym(Changes(), Ch(d0, Lk.Changes.none{}, p), Nil{}, none.ch(d0, p)) : {Fs(d0, Lk.Pages.change(d0, t, Lk.Changes.none{}, n, a, y, deep), p) == Lk.Funcs.edit(_, Fs(d0, t, p)) : Fns()}
      change.none(d0, t, n, a, y, deep, p)
    case 0n Lk.Changes.page{+xs}:
      leaf.funcs(n, Lk.Funcs.edit(xs, Lk.Pages.funcs(t)), a, y, deep, p, h)
    case 0n Lk.Changes.node{_, _}:
      leaf.funcs(n, Lk.Pages.funcs(t), a, y, deep, p, h)
    case 1n++e Lk.Changes.page{+xs}:
      change.node(e, t, Lk.Changes.page{xs}, n, a, y, deep, p, h, change.funcs(e, Lk.Pages.lo(t), Lk.Changes.none{}, n, a, y, deep, p, h),
        g => change.funcs(e, Lk.Pages.hi(t), Lk.Changes.none{}, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, Nat.sub(p, Lk.Pages.half(e)), g))
    case 1n++e Lk.Changes.node{+cl, +cr}:
      change.node(e, t, Lk.Changes.node{cl, cr}, n, a, y, deep, p, h, change.funcs(e, Lk.Pages.lo(t), cl, n, a, y, deep, p, h),
        g => change.funcs(e, Lk.Pages.hi(t), cr, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, Nat.sub(p, Lk.Pages.half(e)), g))

# The form of a tree
# ------------------

# the first number that comes 2^e after a
def two.after(+a: Nat, +e: Nat) -> {U32.add(U32.from_nat(a), U32.shln(1, e)) == U32.from_nat(Nat.add(a, Two(e))) : U32}:
  %Equal.sym(U32, U32.shln(1, e), U32.from_nat(Two(e)), Q.u32.shl(e, 1n)) : {U32.add(U32.from_nat(a), _) == U32.from_nat(Nat.add(a, Two(e))) : U32}
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(Nu.n32(), a)}, N.u32.from(a)) : {U32.add(_, U32.from_nat(Two(e))) == U32.from_nat(Nat.add(a, Two(e))) : U32}
  %Equal.sym(U32, U32.from_nat(Two(e)), U32{N.from(Nu.n32(), Two(e))}, N.u32.from(Two(e))) : {U32.add(U32{N.from(Nu.n32(), a)}, _) == U32.from_nat(Nat.add(a, Two(e))) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.add(a, Two(e))), U32{N.from(Nu.n32(), Nat.add(a, Two(e)))}, N.u32.from(Nat.add(a, Two(e)))) : {U32.add(U32{N.from(Nu.n32(), a)}, U32{N.from(Nu.n32(), Two(e))}) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.add(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), Two(e))), N.from(Nu.n32(), Nat.add(a, Two(e))), N.add(a, Two(e), Nu.n32()))

# t has n pages, or as many as it can, and each one is what its functions make. a: the
# first one
def Good(d: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +t: Lk.Pages) -> Data:
  match d:
    case 0n:
      {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}
    case 1n++e:
      K.P2({t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}, K.P2(Good(e, n, a, y, deep, Lk.Pages.lo(t)), Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, Lk.Pages.hi(t))))

def leaf.good(n: Nat, +fs: Fns(), +a: U32, +y: Lk.Layout, +deep: Nat) -> {Lk.Pages.leaf(n, fs, a, y, deep) == Lk.Pages.leaf(n, Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), a, y, deep) : Lk.Pages}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      %Equal.sym(Fns(), Lk.Page.funcs(Lk.Page.of(fs, Lk.Layout.places(y))), fs, of.funcs(fs, Lk.Layout.places(y))) :
        {Lk.Pages.made(Lk.Page.of(fs, Lk.Layout.places(y)), a, y, deep) == Lk.Pages.made(Lk.Page.of(_, Lk.Layout.places(y)), a, y, deep) : Lk.Pages}
      {==}

# a tree with as many pages is as good
def leaf.same(o: Nat, n: Nat, -t: Lk.Pages, -fs: Fns(), -a: U32, -y: Lk.Layout, -deep: Nat, h: {Nat.min(o, 1n) == Nat.min(n, 1n) : Nat}, g: {t == Lk.Pages.leaf(o, fs, a, y, deep) : Lk.Pages}) -> {t == Lk.Pages.leaf(n, fs, a, y, deep) : Lk.Pages}:
  match o n:
    case 0n 0n:
      g
    case 0n 1n+m:
      K.zero.succ({t == Lk.Pages.leaf(1n+m, fs, a, y, deep) : Lk.Pages}, Nat.min(m, 0n), h)
    case 1n+m 0n:
      K.zero.succ({t == Lk.Pages.leaf(0n, fs, a, y, deep) : Lk.Pages}, Nat.min(m, 0n), Equal.sym(Nat, 1n+Nat.min(m, 0n), 0n, h))
    case 1n+_ 1n+_:
      g

# as many of the first 2^d pages are there
def Many(d: Nat, -o: Nat, -n: Nat) -> Data:
  {Nat.min(o, Two(d)) == Nat.min(n, Two(d)) : Nat}

def many.lo(+e: Nat, +o: Nat, +n: Nat, h: Many(1n+e, o, n)) -> Many(e, o, n):
  T.min.down(Two(e), Two(e), o, n, (%two.step(e) : {Nat.min(o, _) == Nat.min(n, _) : Nat}; h))

def many.hi(+e: Nat, +o: Nat, +n: Nat, +hd: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, h: Many(1n+e, o, n)) -> Many(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e))):
  %Equal.sym(Nat, Lk.Pages.half(e), Two(e), half.two(e, hd)) : Many(e, Nat.sub(o, _), Nat.sub(n, _))
  T.min.rest(Two(e), Two(e), o, n, (%two.step(e) : {Nat.min(o, _) == Nat.min(n, _) : Nat}; h))

def good.same(d: Nat, +o: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +h: Many(d, o, n), g: Good(d, o, a, y, deep, t)) -> Good(d, n, a, y, deep, t):
  match d:
    case 0n:
      leaf.same(o, n, t, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, h, g)
    case 1n++e:
      (p, q) = g
      (l, r) = q
      (p, (good.same(e, o, n, a, y, deep, Lk.Pages.lo(t), le.pred(e, Nu.n32(), hd), many.lo(e, o, n, h), l),
        good.same(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, Lk.Pages.hi(t), le.pred(e, Nu.n32(), hd), many.hi(e, o, n, hd, h), r)))

# where there are no changes, no page comes or goes
def Cover(d: Nat, +o: Nat, +n: Nat, cs: Lk.Changes) -> Data:
  match d cs:
    case +d0 Lk.Changes.none{}:
      Many(d0, o, n)
    case 0n _:
      Unit
    case 1n++e +c0:
      K.P2(Cover(e, o, n, Lk.Changes.lo(c0)), Cover(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Lk.Changes.hi(c0)))

def cover.same(d: Nat, +o: Nat, +n: Nat, cs: Lk.Changes, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +h: Many(d, o, n)) -> Cover(d, o, n, cs):
  match d cs:
    case _ Lk.Changes.none{}:
      h
    case 0n Lk.Changes.page{_}:
      Unit{}
    case 0n Lk.Changes.node{_, _}:
      Unit{}
    case 1n++e Lk.Changes.page{_}:
      (cover.same(e, o, n, Lk.Changes.none{}, le.pred(e, Nu.n32(), hd), many.lo(e, o, n, h)), cover.same(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Lk.Changes.none{}, le.pred(e, Nu.n32(), hd), many.hi(e, o, n, hd, h)))
    case 1n++e Lk.Changes.node{+l, +r}:
      (cover.same(e, o, n, l, le.pred(e, Nu.n32(), hd), many.lo(e, o, n, h)), cover.same(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), r, le.pred(e, Nu.n32(), hd), many.hi(e, o, n, hd, h)))

def range.zero.cover(b: Bool, +o: Nat, +n: Nat, +cs: Lk.Changes, h: {Lk.Range.same(o, n, 1n) == b : Bool}) -> Cover(0n, o, n, Lk.Range.if(b, cs, t => Lk.Changes.page{Lk.Changes.list(t)})):
  match b:
    case True{}:
      cover.same(0n, o, n, cs, {==}, K.eq.nat(Nat.min(o, 1n), Nat.min(n, 1n), h))
    case False{}:
      Unit{}

def range.succ.cover(b: Bool, +e: Nat, +o: Nat, +n: Nat, +cs: Lk.Changes, +hd: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, h: {Lk.Range.same(o, n, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))) == b : Bool}, -lo: Lk.Changes -> Lk.Changes, -hi: Lk.Changes -> Lk.Changes,
  cl: Cover(e, o, n, lo(Lk.Changes.lo(cs))), cr: Cover(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), hi(Lk.Changes.hi(cs)))) -> Cover(1n+e, o, n, Lk.Range.if(b, cs, +t => Lk.Changes.node{lo(Lk.Changes.lo(t)), hi(Lk.Changes.hi(t))})):
  match b:
    case True{}:
      cover.same(1n+e, o, n, cs, hd, K.eq.nat(Nat.min(o, Two(1n+e)), Nat.min(n, Two(1n+e)),
        (%Equal.sym(Nat, Two(1n+e), Nat.add(Two(e), Two(e)), two.step(e)) : {Nat.is_eq(Nat.min(o, _), Nat.min(n, _)) == True{} : Bool};
         %half.two(e, hd) : {Nat.is_eq(Nat.min(o, Nat.add(_, _)), Nat.min(n, Nat.add(_, _))) == True{} : Bool}; h : {Nat.is_eq(Nat.min(o, Nat.add(Two(e), Two(e))), Nat.min(n, Nat.add(Two(e), Two(e)))) == True{} : Bool})))
    case False{}:
      (cl, cr)

# FACT: the pages that come or go have changes
def range.cover(d: Nat, +o: Nat, +n: Nat, +cs: Lk.Changes, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}) -> Cover(d, o, n, Lk.Changes.range(d, o, n, cs)):
  match d:
    case 0n:
      range.zero.cover(Lk.Range.same(o, n, 1n), o, n, cs, {==})
    case 1n++e:
      +z = Lk.Pages.half(e)
      range.succ.cover(Lk.Range.same(o, n, Nat.add(z, z)), e, o, n, cs, hd, {==}, t => Lk.Changes.range(e, o, n, t), t => Lk.Changes.range(e, Nat.sub(o, z), Nat.sub(n, z), t),
        range.cover(e, o, n, Lk.Changes.lo(cs), le.pred(e, Nu.n32(), hd)), range.cover(e, Nat.sub(o, z), Nat.sub(n, z), Lk.Changes.hi(cs), le.pred(e, Nu.n32(), hd)))

def pair.good(+e: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +l: Lk.Pages, +h: Lk.Pages, gl: Good(e, n, a, y, deep, l), gh: Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, h)) -> Good(1n+e, n, a, y, deep, Lk.Pages.pair(l, h)):
  +el = pair.lo(l, h)
  +eh = pair.hi(l, h)
  ((%Equal.sym(Lk.Pages, Lk.Pages.lo(Lk.Pages.pair(l, h)), l, el) : {Lk.Pages.pair(l, h) == Lk.Pages.pair(_, Lk.Pages.hi(Lk.Pages.pair(l, h))) : Lk.Pages};
    %Equal.sym(Lk.Pages, Lk.Pages.hi(Lk.Pages.pair(l, h)), h, eh) : {Lk.Pages.pair(l, h) == Lk.Pages.pair(l, _) : Lk.Pages}; {==}),
   ((%Equal.sym(Lk.Pages, Lk.Pages.lo(Lk.Pages.pair(l, h)), l, el) : Good(e, n, a, y, deep, _); gl),
    (%Equal.sym(Lk.Pages, Lk.Pages.hi(Lk.Pages.pair(l, h)), h, eh) : Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, _); gh)))

def change.good.node(+e: Nat, +t: Lk.Pages, +l: Lk.Changes, +r: Lk.Changes, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, gl: Good(e, n, a, y, deep, Lk.Pages.change(e, Lk.Pages.lo(t), l, n, U32.from_nat(a), y, deep)),
  gr: Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), U32.from_nat(Nat.add(a, Two(e))), y, deep))) ->
  Good(1n+e, n, a, y, deep, Lk.Pages.pair(Lk.Pages.change(e, Lk.Pages.lo(t), l, n, U32.from_nat(a), y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), U32.add(U32.from_nat(a), U32.shln(1, e)), y, deep))):
  %Equal.sym(U32, U32.add(U32.from_nat(a), U32.shln(1, e)), U32.from_nat(Nat.add(a, Two(e))), two.after(a, e)) :
    Good(1n+e, n, a, y, deep, Lk.Pages.pair(Lk.Pages.change(e, Lk.Pages.lo(t), l, n, U32.from_nat(a), y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), _, y, deep)))
  pair.good(e, n, a, y, deep, Lk.Pages.change(e, Lk.Pages.lo(t), l, n, U32.from_nat(a), y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), U32.from_nat(Nat.add(a, Two(e))), y, deep), gl, gr)

# FACT: a tree stays good. o: how many pages there were; n: how many there are now
def change.good(d: Nat, +t: Lk.Pages, cs: Lk.Changes, +o: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, g: Good(d, o, a, y, deep, t), c: Cover(d, o, n, cs)) -> Good(d, n, a, y, deep, Lk.Pages.change(d, t, cs, n, U32.from_nat(a), y, deep)):
  match d cs:
    case 0n Lk.Changes.none{}:
      good.same(0n, o, n, a, y, deep, t, hd, c, g)
    case 1n++e Lk.Changes.none{}:
      good.same(1n+e, o, n, a, y, deep, t, hd, c, g)
    case 0n Lk.Changes.page{+xs}:
      leaf.good(n, Lk.Funcs.edit(xs, Lk.Pages.funcs(t)), U32.from_nat(a), y, deep)
    case 0n Lk.Changes.node{_, _}:
      leaf.good(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep)
    case 1n++e Lk.Changes.page{+xs}:
      (_, q) = g
      (gl, gr) = q
      (cl, cr) = c
      change.good.node(e, t, Lk.Changes.none{}, Lk.Changes.none{}, n, a, y, deep,
        change.good(e, Lk.Pages.lo(t), Lk.Changes.none{}, o, n, a, y, deep, le.pred(e, Nu.n32(), hd), gl, cl),
        change.good(e, Lk.Pages.hi(t), Lk.Changes.none{}, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, le.pred(e, Nu.n32(), hd), gr, cr))
    case 1n++e Lk.Changes.node{+l, +r}:
      (_, q) = g
      (gl, gr) = q
      (cl, cr) = c
      change.good.node(e, t, l, r, n, a, y, deep,
        change.good(e, Lk.Pages.lo(t), l, o, n, a, y, deep, le.pred(e, Nu.n32(), hd), gl, cl),
        change.good(e, Lk.Pages.hi(t), r, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, le.pred(e, Nu.n32(), hd), gr, cr))
