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
import ../../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Powers of two
# -------------

def Two(e: Nat) -> Nat:
  Q.times2(e, 1n)

# FACT: a tree of the depth 1 + e has 2^e places on each side
def half.two(+e: Nat, +h: K.Yes(Nat.is_le(1n+e, 32n))) -> {Lk.Pages.half(e) == Two(e) : Nat}:
  %U321.to.from(Two(e), (%K.le.sub(1n+e, 32n, h) : K.Yes(N.fits(_, Two(e))); N.fits.more(1n+e, Nat.sub(32n, 1n+e), Two(e), (%K.add.comm(e, 1n) : K.Yes(N.fits(_, Two(e))); Dou.fits.times2(e, 1n, 1n, {==}) : K.Yes(N.fits(1n+e, Two(e))))))) : {U32.to_nat(U32.shln(1, e)) == _ : Nat}
  %Q.u32.shl(e, 1n) : {U32.to_nat(U32.shln(1, e)) == U32.to_nat(_) : Nat}
  {==}

def two.step(+e: Nat) -> {Two(1n+e) == Nat.add(Two(e), Two(e)) : Nat}:
  %Q.times2.out(e, 1n) : {_ == Nat.add(Two(e), Two(e)) : Nat}
  Q.twice(Two(e))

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
      Bool.pick(Lk.Changes, Te.is_lt.of2(p, e), Cell(e, Lk.Changes.lo(t0), p), Cell(e, Lk.Changes.hi(t0), Nat.sub(p, Lk.Pages.half(e))))

def Ch(d: Nat, t: Lk.Changes, p: Nat) -> Changes():
  Lk.Changes.list(Cell(d, t, p))

# FACT: the change c is at the place p, after the others
def add.here(d: Nat, +t: Lk.Changes, +p: Nat, +c: Lk.Change) -> {Ch(d, Lk.Changes.add(d, t, p, c), p) == Con{c, Ch(d, t, p)} : Changes()}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      By.bool(Te.is_lt.of2(p, e), b => (-t1 = Lk.Changes.go(b, t, a => Lk.Changes.add(e, a, p, c), a => Lk.Changes.add(e, a, Nat.sub(p, Lk.Pages.half(e)), c)); {Lk.Changes.list(Bool.pick(Lk.Changes, b, Cell(e, Lk.Changes.lo(t1), p), Cell(e, Lk.Changes.hi(t1), Nat.sub(p, Lk.Pages.half(e))))) == Con{c, Lk.Changes.list(Bool.pick(Lk.Changes, b, Cell(e, Lk.Changes.lo(t), p), Cell(e, Lk.Changes.hi(t), Nat.sub(p, Lk.Pages.half(e)))))} : Changes()}), add.here(e, Lk.Changes.lo(t), p, c), add.here(e, Lk.Changes.hi(t), Nat.sub(p, Lk.Pages.half(e)), c))

# b: whether p is on the first side; c: whether q is
def go.other(b: Bool, c: Bool, +t: Lk.Changes, -lo: Lk.Changes -> Lk.Changes, -hi: Lk.Changes -> Lk.Changes, -f: Lk.Changes -> Lk.Changes, -g: Lk.Changes -> Lk.Changes,
  l: K.Yes(b) -> K.Yes(c) -> {Lk.Changes.list(f(lo(Lk.Changes.lo(t)))) == Lk.Changes.list(f(Lk.Changes.lo(t))) : Changes()},
  h: K.No(b) -> K.No(c) -> {Lk.Changes.list(g(hi(Lk.Changes.hi(t)))) == Lk.Changes.list(g(Lk.Changes.hi(t))) : Changes()}) ->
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

# a place on the second side, from there
def rest.lt(+e: Nat, +p: Nat, +hd: K.Yes(Nat.is_le(1n+e, 32n)), b: K.No(Te.is_lt.of2(p, e)), hp: K.Yes(Nat.is_lt(p, Two(1n+e)))) -> K.Yes(Nat.is_lt(Nat.sub(p, Lk.Pages.half(e)), Two(e))):
  %T.cmp.add(Lk.Pages.half(e), Nat.sub(p, Lk.Pages.half(e)), Two(e)) : K.Yes(Cmp.is_lt(_))
  %Equal.sym(Nat, Nat.add(Lk.Pages.half(e), Nat.sub(p, Lk.Pages.half(e))), p, K.le.sub(Lk.Pages.half(e), p, K.lt.not(p, Lk.Pages.half(e), b))) : K.Yes(Nat.is_lt(_, Nat.add(Lk.Pages.half(e), Two(e))))
  (%Equal.sym(Nat, Lk.Pages.half(e), Two(e), half.two(e, hd)) : K.Yes(Nat.is_lt(p, Nat.add(_, Two(e))));
     %two.step(e) : K.Yes(Nat.is_lt(p, _)); hp : K.Yes(Nat.is_lt(p, Nat.add(Lk.Pages.half(e), Two(e)))))

# FACT: a change at another place does not show
def add.other(d: Nat, +t: Lk.Changes, +p: Nat, +q: Nat, +c: Lk.Change, +hd: K.Yes(Nat.is_le(d, 32n)), +h: K.No(Nat.is_eq(p, q)), +hp: K.Yes(Nat.is_lt(p, Two(d))), +hq: K.Yes(Nat.is_lt(q, Two(d)))) ->
  {Ch(d, Lk.Changes.add(d, t, p, c), q) == Ch(d, t, q) : Changes()}:
  match d:
    case 0n:
      K.ft({Ch(0n, Lk.Changes.add(0n, t, p, c), q) == Ch(0n, t, q) : Changes()}, (%K.lt.one(q, hq) : K.No(Nat.is_eq(0n, _)); (%K.lt.one(p, hp) : K.No(Nat.is_eq(_, q)); h)))
    case 1n++e:
      +z = half.two(e, hd)
      +he = K.le.pred(e, 32n, hd)
      go.other(Te.is_lt.of2(p, e), Te.is_lt.of2(q, e), t, a => Lk.Changes.add(e, a, p, c), a => Lk.Changes.add(e, a, Nat.sub(p, Lk.Pages.half(e)), c), a => Cell(e, a, q), a => Cell(e, a, Nat.sub(q, Lk.Pages.half(e))),
        b1 => b2 => add.other(e, Lk.Changes.lo(t), p, q, c, he, h, (%z : K.Yes(Nat.is_lt(p, _)); b1), (%z : K.Yes(Nat.is_lt(q, _)); b2)),
        +b1 => +b2 => add.other(e, Lk.Changes.hi(t), Nat.sub(p, Lk.Pages.half(e)), Nat.sub(q, Lk.Pages.half(e)), c, he,
          (%Equal.sym(Bool, Nat.is_eq(Nat.sub(p, Lk.Pages.half(e)), Nat.sub(q, Lk.Pages.half(e))), Nat.is_eq(p, q), (%T.cmp.sub(Lk.Pages.half(e), p, q, K.lt.not(p, Lk.Pages.half(e), b1), K.lt.not(q, Lk.Pages.half(e), b2)) : {Cmp.is_eq(Nat.cmp(Nat.sub(p, Lk.Pages.half(e)), Nat.sub(q, Lk.Pages.half(e)))) == Cmp.is_eq(_) : Bool}; {==})) : K.No(_); h),
          rest.lt(e, p, hd, b1, hp), rest.lt(e, q, hd, b2, hq)))

def range.ch(d: Nat, +o: Nat, +n: Nat, +cs: Lk.Changes, +p: Nat) -> {Ch(d, Lk.Changes.range(d, o, n, cs), p) == Ch(d, cs, p) : Changes()}:
  match d:
    case 0n:
      By.bool(Lk.Range.same(o, n, 1n), b => {Lk.Changes.list(Lk.Range.if(b, cs, t2 => Lk.Changes.page{Lk.Changes.list(t2)})) == Lk.Changes.list(cs) : Changes()}, {==}, {==})
    case 1n++e:
      +z = Lk.Pages.half(e)
      By.bool(Lk.Range.same(o, n, Nat.add(z, z)), b3 => {Ch(1n+e, Lk.Range.if(b3, cs, +t3 => Lk.Changes.node{Lk.Changes.range(e, o, n, Lk.Changes.lo(t3)), Lk.Changes.range(e, Nat.sub(o, z), Nat.sub(n, z), Lk.Changes.hi(t3))}), p) == Ch(1n+e, cs, p) : Changes()}, {==}, By.bool(Te.is_lt.of2(p, e), b2 => {Lk.Changes.list(Bool.pick(Lk.Changes, b2, Cell(e, Lk.Changes.range(e, o, n, Lk.Changes.lo(cs)), p), Cell(e, Lk.Changes.range(e, Nat.sub(o, z), Nat.sub(n, z), Lk.Changes.hi(cs)), Nat.sub(p, Lk.Pages.half(e))))) == Lk.Changes.list(Bool.pick(Lk.Changes, b2, Cell(e, Lk.Changes.lo(cs), p), Cell(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e))))) : Changes()}, range.ch(e, o, n, Lk.Changes.lo(cs), p), range.ch(e, Nat.sub(o, z), Nat.sub(n, z), Lk.Changes.hi(cs), Nat.sub(p, z))))

# The changed tree
# ----------------

# the page at the place p
def Leaf(d: Nat, t: Lk.Pages, +p: Nat) -> Lk.Pages:
  match d:
    case 0n:
      t
    case 1n++e:
      +t0 = t
      Bool.pick(Lk.Pages, Te.is_lt.of2(p, e), Leaf(e, Lk.Pages.lo(t0), p), Leaf(e, Lk.Pages.hi(t0), Nat.sub(p, Lk.Pages.half(e))))

def Leaf.hi(+e: Nat, t: Lk.Pages, q: Nat) -> Lk.Pages:
  Leaf(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e)))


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

def lay.funcs(gs: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns()) -> {Lk.Page.funcs(Lk.Page.lay(gs, w, fs, cs, os)) == fs : Fns()}:
  match gs:
    case Nil{}:
      {==}
    case Con{+g, +rest}:
      By.maybe(Lk.Cells, Lk.Cells.or(Lk.Cells.put(w, cs, Lk.Func.x(g), g), u => Lk.Cells.put(w, cs, 0, g)), c => {Lk.Page.funcs(Lk.Page.put(c, cs, os, g, t => ps => Lk.Page.lay(rest, w, fs, t, ps))) == fs : Fns()}, lay.funcs(rest, w, fs, cs, Con{g, os}), t2 => lay.funcs(rest, w, fs, t2, os))

# FACT: a page has the functions that it was made of
def of.funcs(+fs: Fns(), +w: Nat) -> {Lk.Page.funcs(Lk.Page.of(fs, w)) == fs : Fns()}:
  lay.funcs(fs, w, fs, Lk.Cells.free{}, Nil{})

# no change at all
def none.ch(d: Nat, +p: Nat) -> {Ch(d, Lk.Changes.none{}, p) == Nil{} : Changes()}:
  match d:
    case 0n:
      {==}
    case 1n++e:
      By.bool(Te.is_lt.of2(p, e), b => {Lk.Changes.list(Bool.pick(Lk.Changes, b, Cell(e, Lk.Changes.none{}, p), Cell(e, Lk.Changes.none{}, Nat.sub(p, Lk.Pages.half(e))))) == Nil{} : Changes()}, none.ch(e, p), none.ch(e, Nat.sub(p, Lk.Pages.half(e))))

def leaf.funcs(n: Nat, +fs: Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +p: Nat, h: K.Yes(Nat.is_lt(p, n))) -> {Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)) == fs : Fns()}:
  match n:
    case 0n:
      K.lt.zero({Lk.Pages.funcs(Lk.Pages.leaf(0n, fs, a, y, deep)) == fs : Fns()}, p, h)
    case 1n+_:
      of.funcs(fs, Lk.Layout.places(y))

def pair.leaf(b: Bool, +e: Nat, +l: Lk.Pages, +h: Lk.Pages, +p: Nat, -cs: Changes(), -ds: Changes(), -t: Lk.Pages, -u: Lk.Pages, +eb: {Te.is_lt.of2(p, e) == b : Bool},
  x: K.Yes(b) -> {Fs(e, l, p) == Lk.Funcs.edit(cs, Lk.Pages.funcs(t)) : Fns()},
  y: K.No(b) -> {Fs(e, h, Nat.sub(p, Lk.Pages.half(e))) == Lk.Funcs.edit(ds, Lk.Pages.funcs(u)) : Fns()}) ->
  {Lk.Pages.funcs(Bool.pick(Lk.Pages, b, Leaf(e, Lk.Pages.lo(Lk.Pages.pair(l, h)), p), Leaf(e, Lk.Pages.hi(Lk.Pages.pair(l, h)), Nat.sub(p, Lk.Pages.half(e))))) ==
    Lk.Funcs.edit(Bool.pick(Changes(), b, cs, ds), Lk.Pages.funcs(Bool.pick(Lk.Pages, b, t, u))) : Fns()}:
  match b:
    case True{}:
      %Equal.sym(Lk.Pages, Lk.Pages.lo(Lk.Pages.pair(l, h)), l, pair.lo(l, h)) : {Lk.Pages.funcs(Leaf(e, _, p)) == Lk.Funcs.edit(cs, Lk.Pages.funcs(t)) : Fns()}
      x({==})
    case False{}:
      %Equal.sym(Lk.Pages, Lk.Pages.hi(Lk.Pages.pair(l, h)), h, pair.hi(l, h)) : {Lk.Pages.funcs(Leaf(e, _, Nat.sub(p, Lk.Pages.half(e)))) == Lk.Funcs.edit(ds, Lk.Pages.funcs(u)) : Fns()}
      y({==})

def change.node(+e: Nat, +t: Lk.Pages, +cs: Lk.Changes, +n: Nat, +a: U32, +y: Lk.Layout, +deep: Nat, +p: Nat, +h: K.Yes(Nat.is_lt(p, n)),
  l: {Fs(e, Lk.Pages.change(e, Lk.Pages.lo(t), Lk.Changes.lo(cs), n, a, y, deep), p) == Lk.Funcs.edit(Ch(e, Lk.Changes.lo(cs), p), Fs(e, Lk.Pages.lo(t), p)) : Fns()},
  r: K.Yes(Nat.is_lt(Nat.sub(p, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)))) -> {Fs(e, Lk.Pages.change(e, Lk.Pages.hi(t), Lk.Changes.hi(cs), Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep), Nat.sub(p, Lk.Pages.half(e))) ==
    Lk.Funcs.edit(Ch(e, Lk.Changes.hi(cs), Nat.sub(p, Lk.Pages.half(e))), Fs(e, Lk.Pages.hi(t), Nat.sub(p, Lk.Pages.half(e)))) : Fns()}) ->
  {Fs(1n+e, Lk.Pages.pair(Lk.Pages.change(e, Lk.Pages.lo(t), Lk.Changes.lo(cs), n, a, y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), Lk.Changes.hi(cs), Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep)), p) ==
    Lk.Funcs.edit(Ch(1n+e, cs, p), Fs(1n+e, t, p)) : Fns()}:
  +t4 = Lk.Changes.hi(cs)
  +t3 = Lk.Changes.lo(cs)
  +t5 = Lk.Pages.change(e, Lk.Pages.lo(t), t3, n, a, y, deep)
  -t2 = Nat.sub(p, Lk.Pages.half(e))
  +t1 = Lk.Pages.change(e, Lk.Pages.hi(t), t4, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep)
  %Equal.sym(Changes(), Ch(1n+e, cs, p), Bool.pick(Changes(), Te.is_lt.of2(p, e), Ch(e, t3, p), Ch(e, t4, t2)),
    By.bool(Te.is_lt.of2(p, e), b2 => {Lk.Changes.list(Bool.pick(Lk.Changes, b2, Cell(e, t3, p), Cell(e, t4, t2))) == Bool.pick(Changes(), b2, Lk.Changes.list(Cell(e, t3, p)), Lk.Changes.list(Cell(e, t4, t2))) : Changes()}, {==}, {==})) :
    {Fs(1n+e, Lk.Pages.pair(t5, t1), p) == Lk.Funcs.edit(_, Fs(1n+e, t, p)) : Fns()}
  pair.leaf(Te.is_lt.of2(p, e), e, t5, t1, p,
    Ch(e, t3, p), Ch(e, t4, t2), Leaf(e, Lk.Pages.lo(t), p), Leaf.hi(e, t, p), {==},
    b => l, b => r((+zp = K.lt.not(p, Lk.Pages.half(e), b); +pn = {h : K.Yes(Nat.is_lt(p, n))}; %Equal.sym(Cmp, Nat.cmp(t2, Nat.sub(n, Lk.Pages.half(e))), Nat.cmp(p, n), T.cmp.sub(Lk.Pages.half(e), p, n, zp, K.le.trans(Lk.Pages.half(e), p, n, zp, K.lt.weak(p, n, pn)))) : K.Yes(Cmp.is_lt(_)); pn)))

# FACT: the page at the place p has its functions after its changes. n: how many pages
# there are then
def change.funcs(d: Nat, +t: Lk.Pages, cs: Lk.Changes, +n: Nat, +a: U32, +y: Lk.Layout, +deep: Nat, +p: Nat, +h: K.Yes(Nat.is_lt(p, n))) ->
  {Fs(d, Lk.Pages.change(d, t, cs, n, a, y, deep), p) == Lk.Funcs.edit(Ch(d, cs, p), Fs(d, t, p)) : Fns()}:
  match d cs:
    case +d0 Lk.Changes.none{}:
      %Equal.sym(Changes(), Ch(d0, cs, p), Nil{}, none.ch(d0, p)) : {Fs(d0, Lk.Pages.change(d0, t, cs, n, a, y, deep), p) == Lk.Funcs.edit(_, Fs(d0, t, p)) : Fns()}
      By.nat(d0, d2 => {Fs(d2, Lk.Pages.change(d2, t, Lk.Changes.none{}, n, a, y, deep), p) == Fs(d2, t, p) : Fns()}, {==}, _ => {==})
    case 0n Lk.Changes.page{+xs}:
      leaf.funcs(n, Lk.Funcs.edit(xs, Lk.Pages.funcs(t)), a, y, deep, p, h)
    case 0n Lk.Changes.node{_, _}:
      leaf.funcs(n, Lk.Pages.funcs(t), a, y, deep, p, h)
    case 1n++e Lk.Changes.page{+xs}:
      change.node(e, t, cs, n, a, y, deep, p, h, change.funcs(e, Lk.Pages.lo(t), Lk.Changes.none{}, n, a, y, deep, p, h),
        g => change.funcs(e, Lk.Pages.hi(t), Lk.Changes.none{}, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, Nat.sub(p, Lk.Pages.half(e)), g))
    case 1n++e Lk.Changes.node{+cl, +cr}:
      change.node(e, t, cs, n, a, y, deep, p, h, change.funcs(e, Lk.Pages.lo(t), cl, n, a, y, deep, p, h),
        g => change.funcs(e, Lk.Pages.hi(t), cr, Nat.sub(n, Lk.Pages.half(e)), U32.add(a, U32.shln(1, e)), y, deep, Nat.sub(p, Lk.Pages.half(e)), g))

# The form of a tree
# ------------------

# the first number that comes 2^e after a
def two.after(+a: Nat, +e: Nat) -> {U32.add(U32.from_nat(a), U32.shln(1, e)) == U32.from_nat(Nat.add(a, Two(e))) : U32}:
  -t1 = U32.from_nat(Nat.add(a, Two(e)))
  %Equal.sym(U32, U32.shln(1, e), U32.from_nat(Two(e)), Q.u32.shl(e, 1n)) : {U32.add(U32.from_nat(a), _) == t1 : U32}
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.add(_, U32.from_nat(Two(e))) == t1 : U32}
  %Equal.sym(U32, U32.from_nat(Two(e)), U32{N.from(32n, Two(e))}, N.u32.from(Two(e))) : {U32.add(U32{N.from(32n, a)}, _) == t1 : U32}
  %Equal.sym(U32, t1, U32{N.from(32n, Nat.add(a, Two(e)))}, N.u32.from(Nat.add(a, Two(e)))) : {U32.add(U32{N.from(32n, a)}, U32{N.from(32n, Two(e))}) == _ : U32}
  %N.add(a, Two(e), 32n) : {U32{Word.add(32n, N.from(32n, a), N.from(32n, Two(e)))} == U32{_} : U32}
  {==}

# t has n pages, or as many as it can, and each one is what its functions make. a: the
# first one
def Good(d: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +t: Lk.Pages) -> Data:
  match d:
    case 0n:
      {t == Te.leaf.funcs(n, t, a, y, deep) : Lk.Pages}
    case 1n++e:
      K.P2({t == Te.pair.lo(t) : Lk.Pages}, K.P2(Good(e, n, a, y, deep, Lk.Pages.lo(t)), Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, Lk.Pages.hi(t))))

def leaf.good(n: Nat, +fs: Fns(), +a: U32, +y: Lk.Layout, +deep: Nat) -> {Lk.Pages.leaf(n, fs, a, y, deep) == Lk.Pages.leaf(n, Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), a, y, deep) : Lk.Pages}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      %Equal.sym(Fns(), Lk.Page.funcs(Lk.Page.of(fs, Lk.Layout.places(y))), fs, of.funcs(fs, Lk.Layout.places(y))) :
        {Lk.Pages.made(Lk.Page.of(fs, Lk.Layout.places(y)), a, y, deep) == Lk.Pages.made(Lk.Page.of(_, Lk.Layout.places(y)), a, y, deep) : Lk.Pages}
      {==}

# as many of the first 2^d pages are there
def Many(d: Nat, -o: Nat, -n: Nat) -> Data:
  {Nat.min(o, Two(d)) == Nat.min(n, Two(d)) : Nat}

def many.lo(+e: Nat, +o: Nat, +n: Nat, h: Many(1n+e, o, n)) -> Many(e, o, n):
  T.min.down(Two(e), Two(e), o, n, (%two.step(e) : {Nat.min(o, _) == Nat.min(n, _) : Nat}; h))

def many.hi(+e: Nat, +o: Nat, +n: Nat, +hd: K.Yes(Nat.is_le(1n+e, 32n)), h: Many(1n+e, o, n)) -> Many(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e))):
  -t1 = Nat.min(o, Nat.add(Two(e), Two(e)))
  %Equal.sym(Nat, Lk.Pages.half(e), Two(e), half.two(e, hd)) : Many(e, Nat.sub(o, _), Nat.sub(n, _))
  %T.min.sub(Two(e), o, Two(e)) : {_ == Nat.min(Nat.sub(n, Two(e)), Two(e)) : Nat}
  %T.min.sub(Two(e), n, Two(e)) : {Nat.sub(t1, Two(e)) == _ : Nat}
  %{(%two.step(e) : {Nat.min(o, _) == Nat.min(n, _) : Nat}; h) : {t1 == Nat.min(n, Nat.add(Two(e), Two(e))) : Nat}} : {Nat.sub(t1, Two(e)) == Nat.sub(_, Two(e)) : Nat}
  {==}

def good.same(d: Nat, +o: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +hd: K.Yes(Nat.is_le(d, 32n)), +h: Many(d, o, n), g: Good(d, o, a, y, deep, t)) -> Good(d, n, a, y, deep, t):
  match d:
    case 0n:
      match o n:
        case 0n 0n:
          g
        case 0n 1n+m:
          K.zero.succ({t == Lk.Pages.leaf(1n+m, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}, Nat.min(m, 0n), h)
        case 1n+m 0n:
          K.zero.succ({t == Lk.Pages.leaf(0n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}, Nat.min(m, 0n), Equal.sym(Nat, 1n+Nat.min(m, 0n), 0n, h))
        case 1n+_ 1n+_:
          g
    case 1n++e:
      (p, q) = g
      (l, r) = q
      (p, (good.same(e, o, n, a, y, deep, Lk.Pages.lo(t), K.le.pred(e, 32n, hd), many.lo(e, o, n, h), l),
        good.same(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, Lk.Pages.hi(t), K.le.pred(e, 32n, hd), many.hi(e, o, n, hd, h), r)))

# where there are no changes, no page comes or goes
def Cover(d: Nat, +o: Nat, +n: Nat, cs: Lk.Changes) -> Data:
  match d cs:
    case +d0 Lk.Changes.none{}:
      Many(d0, o, n)
    case 0n _:
      Unit
    case 1n++e +c0:
      K.P2(Cover(e, o, n, Lk.Changes.lo(c0)), Cover(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Lk.Changes.hi(c0)))

def cover.same(d: Nat, +o: Nat, +n: Nat, cs: Lk.Changes, +hd: K.Yes(Nat.is_le(d, 32n)), +h: Many(d, o, n)) -> Cover(d, o, n, cs):
  match d cs:
    case _ Lk.Changes.none{}:
      h
    case 0n Lk.Changes.page{_}:
      Unit{}
    case 0n Lk.Changes.node{_, _}:
      Unit{}
    case 1n++e Lk.Changes.page{_}:
      (cover.same(e, o, n, Lk.Changes.none{}, K.le.pred(e, 32n, hd), many.lo(e, o, n, h)), cover.same(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Lk.Changes.none{}, K.le.pred(e, 32n, hd), many.hi(e, o, n, hd, h)))
    case 1n++e Lk.Changes.node{+l, +r}:
      (cover.same(e, o, n, l, K.le.pred(e, 32n, hd), many.lo(e, o, n, h)), cover.same(e, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), r, K.le.pred(e, 32n, hd), many.hi(e, o, n, hd, h)))

# FACT: the pages that come or go have changes
def range.cover(d: Nat, +o: Nat, +n: Nat, +cs: Lk.Changes, +hd: K.Yes(Nat.is_le(d, 32n))) -> Cover(d, o, n, Lk.Changes.range(d, o, n, cs)):
  match d:
    case 0n:
      By.bool.of(Lk.Range.same(o, n, 1n), b => Cover(0n, o, n, Lk.Range.if(b, cs, t2 => Lk.Changes.page{Lk.Changes.list(t2)})), h => cover.same(0n, o, n, cs, {==}, K.eq.nat(Nat.min(o, 1n), Nat.min(n, 1n), h)), h => Unit{})
    case 1n++e:
      -t1 = Nat.add(Two(e), Two(e))
      +z = Lk.Pages.half(e)
      By.bool(Lk.Range.same(o, n, Nat.add(z, z)), b2 => @h2: {Lk.Range.same(o, n, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))) == b2 : Bool} -> Cover(1n+e, o, n, Lk.Range.if(b2, cs, +t3 => Lk.Changes.node{Lk.Changes.range(e, o, n, Lk.Changes.lo(t3)), Lk.Changes.range(e, Nat.sub(o, z), Nat.sub(n, z), Lk.Changes.hi(t3))})), h2 => cover.same(1n+e, o, n, cs, hd, K.eq.nat(Nat.min(o, Two(1n+e)), Nat.min(n, Two(1n+e)), (%Equal.sym(Nat, Two(1n+e), t1, two.step(e)) : K.Yes(Nat.is_eq(Nat.min(o, _), Nat.min(n, _))); %half.two(e, hd) : K.Yes(Nat.is_eq(Nat.min(o, Nat.add(_, _)), Nat.min(n, Nat.add(_, _)))); h2 : K.Yes(Nat.is_eq(Nat.min(o, t1), Nat.min(n, t1)))))), h2 => (range.cover(e, o, n, Lk.Changes.lo(cs), K.le.pred(e, 32n, hd)), range.cover(e, Nat.sub(o, z), Nat.sub(n, z), Lk.Changes.hi(cs), K.le.pred(e, 32n, hd))))({==})

def pair.good(+e: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +l: Lk.Pages, +h: Lk.Pages, gl: Good(e, n, a, y, deep, l), gh: Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, h)) -> Good(1n+e, n, a, y, deep, Lk.Pages.pair(l, h)):
  -t1 = Lk.Pages.pair(l, h)
  +el = pair.lo(l, h)
  +eh = pair.hi(l, h)
  ((%Equal.sym(Lk.Pages, Lk.Pages.lo(t1), l, el) : {t1 == Lk.Pages.pair(_, Lk.Pages.hi(t1)) : Lk.Pages};
    %Equal.sym(Lk.Pages, Lk.Pages.hi(t1), h, eh) : {t1 == Lk.Pages.pair(l, _) : Lk.Pages}; {==}),
   ((%Equal.sym(Lk.Pages, Lk.Pages.lo(t1), l, el) : Good(e, n, a, y, deep, _); gl),
    (%Equal.sym(Lk.Pages, Lk.Pages.hi(t1), h, eh) : Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, _); gh)))

def change.good.node(+e: Nat, +t: Lk.Pages, +l: Lk.Changes, +r: Lk.Changes, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, gl: Good(e, n, a, y, deep, Lk.Pages.change(e, Lk.Pages.lo(t), l, n, U32.from_nat(a), y, deep)),
  gr: Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), U32.from_nat(Nat.add(a, Two(e))), y, deep))) ->
  Good(1n+e, n, a, y, deep, Lk.Pages.pair(Lk.Pages.change(e, Lk.Pages.lo(t), l, n, U32.from_nat(a), y, deep), Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), U32.add(U32.from_nat(a), U32.shln(1, e)), y, deep))):
  +t1 = Lk.Pages.change(e, Lk.Pages.lo(t), l, n, U32.from_nat(a), y, deep)
  %Equal.sym(U32, U32.add(U32.from_nat(a), U32.shln(1, e)), U32.from_nat(Nat.add(a, Two(e))), two.after(a, e)) :
    Good(1n+e, n, a, y, deep, Lk.Pages.pair(t1, Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), _, y, deep)))
  pair.good(e, n, a, y, deep, t1, Lk.Pages.change(e, Lk.Pages.hi(t), r, Nat.sub(n, Lk.Pages.half(e)), U32.from_nat(Nat.add(a, Two(e))), y, deep), gl, gr)

# FACT: a tree stays good. o: how many pages there were; n: how many there are now
def change.good(d: Nat, +t: Lk.Pages, cs: Lk.Changes, +o: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +hd: K.Yes(Nat.is_le(d, 32n)), g: Good(d, o, a, y, deep, t), c: Cover(d, o, n, cs)) -> Good(d, n, a, y, deep, Lk.Pages.change(d, t, cs, n, U32.from_nat(a), y, deep)):
  match d cs:
    case +v0 Lk.Changes.none{}:
      good.same(v0, o, n, a, y, deep, t, hd, c, g)
    case 0n Lk.Changes.page{+xs}:
      leaf.good(n, Lk.Funcs.edit(xs, Lk.Pages.funcs(t)), U32.from_nat(a), y, deep)
    case 0n Lk.Changes.node{_, _}:
      leaf.good(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep)
    case 1n++e Lk.Changes.page{_}:
      (_, q) = g
      (gl, gr) = q
      (cl, cr) = c
      change.good.node(e, t, Lk.Changes.none{}, Lk.Changes.none{}, n, a, y, deep,
        change.good(e, Lk.Pages.lo(t), Lk.Changes.none{}, o, n, a, y, deep, K.le.pred(e, 32n, hd), gl, cl),
        change.good(e, Lk.Pages.hi(t), Lk.Changes.none{}, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, K.le.pred(e, 32n, hd), gr, cr))
    case 1n++e Lk.Changes.node{+l, +r}:
      (_, q) = g
      (gl, gr) = q
      (cl, cr) = c
      change.good.node(e, t, l, r, n, a, y, deep,
        change.good(e, Lk.Pages.lo(t), l, o, n, a, y, deep, K.le.pred(e, 32n, hd), gl, cl),
        change.good(e, Lk.Pages.hi(t), r, Nat.sub(o, Lk.Pages.half(e)), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, Two(e)), y, deep, K.le.pred(e, 32n, hd), gr, cr))
