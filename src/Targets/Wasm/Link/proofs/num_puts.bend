# Link: the functions that get a number
# =====================================
#
# Each function that a step gives a number is a function of a home, with a number that fits
# (puts.fine). A function that is in no slot has no number, and the other way round.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_cells.bend as C
import ./num_mem.bend as Me
import ./num_rel.bend as Re
import ./num_where.bend as W
import ./num_old.bend as Ol
import ./num_moving.bend as V
import ./num_tiles.bend as Ti
import ./num_state.bend as St
import ../../../../Shared/proofs/nums.bend as Nu

# Functions with a number that fits
# ---------------------------------

def Fine(ss: Re.Slots()) -> Data:
  C.Slots.All(ss, f => Me.Fine(f))

# a function of the program
def fun.fine(+g: G.Reg(), +f: Lk.Func, +s: Ol.Small(g), o: F.Own(f), +e: {St.Fun(g, F.H(f), F.U(f)) == Some{f} : E.One()}) -> Me.Fine(f):
  +h = F.H(f)
  +u = F.U(f)
  +lt = Ol.of.lt(Nat.is_lt(u, Lk.Maybe.count(G.Get(g, h))), G.Get(g, h), h, u, {==}, (%Equal.sym(E.One(), St.Fun(g, h, u), Some{f}, e) : Ol.Is(_); {==}))
  (o, N.fits.le(Nu.n32(), u, St.Count(g), K.le.trans(u, Lk.Maybe.count(G.Get(g, h)), St.Count(g), K.lt.weak(u, Lk.Maybe.count(G.Get(g, h)), lt), Ol.count.le(g, h)), N.fits.more(Nu.n27(), 5n, St.Count(g), s)))

def its.fine(fs: F.Fns(), +deep: Nat, +g: G.Reg(), +b: U32, -p: Nat, +s: Ol.Small(g), h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> Ol.Fine(fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, hr) = h
      (o, h1) = hf
      (_, e) = h1
      (fun.fine(g, f, s, o, e), its.fine(rest, deep, g, b, p, s, hr))

# the slots and the functions without a place of a tree
def TreeF(d: Nat, +t: Lk.Pages) -> Data:
  match d:
    case 0n:
      K.P2(Fine(W.Its(t)), Ol.Fine(Ti.Plain(t)))
    case 1n++e:
      K.P2(TreeF(e, Lk.Pages.lo(t)), TreeF(e, Lk.Pages.hi(t)))

def page.fine(p: Lk.Page, -s: Lk.Sum, h: C.Page.All(p, f => Me.Fine(f))) -> K.P2(Fine(W.Its(Lk.Pages.page{s, p})), Ol.Fine(Ti.Plain(Lk.Pages.page{s, p}))):
  match p:
    case Lk.Page{_, _, _}:
      h

def leaf.fine(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, h: Ol.Fine(fs)) -> TreeF(0n, Lk.Pages.leaf(n, fs, a, y, deep)):
  match n:
    case 0n:
      (Unit{}, Unit{})
    case 1n+_:
      page.fine(Lk.Page.of(fs, Lk.Layout.places(y)), Lk.Page.sum(Lk.Page.of(fs, Lk.Layout.places(y)), a, Lk.Layout.at(y, a), deep), C.page.all(fs, Lk.Layout.places(y), f => Me.Fine(f), h))

# FACT: all functions of a tree of the program are such ones
def tree.fine(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +g: G.Reg(), +b: U32, +z: Nat, +s: Ol.Small(g), gd: R.Good(d, n, a, y, deep, t), so: St.Sound(d, deep, g, b, z, t)) -> TreeF(d, t):
  match d:
    case 0n:
      (_, al) = so
      +w = {gd : {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}}
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep), w) : TreeF(0n, _)
      leaf.fine(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, its.fine(Lk.Pages.funcs(t), deep, g, b, z, s, al))
    case 1n++e:
      (_, gs) = gd
      (gl, gh) = gs
      (sl, sh) = so
      (tree.fine(e, Lk.Pages.lo(t), n, a, y, deep, g, b, z, s, gl, sl), tree.fine(e, Lk.Pages.hi(t), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, g, b, Nat.add(z, R.Two(e)), s, gh, sh))

# The numbers of a step
# ---------------------

def put.fine(b: Bool, t: Lk.Slot, +i: U32, +r: W.Rest(), h: C.Slot.Holds(t, f => Me.Fine(f)), hr: Me.Fines(r)) -> Me.Fines(Lk.Slot.put(b, t, i, r)):
  match b t:
    case True{} _:
      hr
    case False{} Lk.Slot.free{}:
      hr
    case False{} Lk.Slot.fn{_}:
      (h, hr)

def slots.fine(ss: Re.Slots(), ts: Re.Slots(), +i: U32, +r: W.Rest(), h: Fine(ts), +hr: Me.Fines(r)) -> Me.Fines(Lk.Slots.puts(ss, ts, i, r)):
  match ss ts:
    case Nil{} Nil{}:
      hr
    case Con{_, _} Nil{}:
      hr
    case Nil{} Con{+t, +more}:
      (ht, hm) = h
      put.fine(False{}, t, i, Lk.Slots.puts(Nil{}, more, U32.inc(i), r), ht, slots.fine(Nil{}, more, U32.inc(i), r, hm, hr))
    case Con{+s, +rest} Con{+t, +more}:
      (ht, hm) = h
      put.fine(Lk.Slot.is_same(s, t), t, i, Lk.Slots.puts(rest, more, U32.inc(i), r), ht, slots.fine(rest, more, U32.inc(i), r, hm, hr))

def tree.puts(d: Nat, +t: Lk.Pages, +u: Lk.Pages, cs: Lk.Changes, +a: U32, +y: Lk.Layout, +r: W.Rest(), h: TreeF(d, u), +hr: Me.Fines(r)) -> Me.Fines(Lk.Pages.puts(d, t, u, cs, a, y, r)):
  match d cs:
    case 0n Lk.Changes.none{}:
      hr
    case 1n+_ Lk.Changes.none{}:
      hr
    case 0n Lk.Changes.page{_}:
      (hs, _) = h
      slots.fine(W.Its(t), W.Its(u), Lk.Layout.at(y, a), r, hs, hr)
    case 0n Lk.Changes.node{_, _}:
      (hs, _) = h
      slots.fine(W.Its(t), W.Its(u), Lk.Layout.at(y, a), r, hs, hr)
    case 1n++e Lk.Changes.page{_}:
      (hl, hh) = h
      tree.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), Lk.Changes.none{}, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), Lk.Changes.none{}, U32.add(a, U32.shln(1, e)), y, r), hl,
        tree.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), Lk.Changes.none{}, U32.add(a, U32.shln(1, e)), y, r, hh, hr))
    case 1n++e Lk.Changes.node{+l, +k}:
      (hl, hh) = h
      tree.puts(e, Lk.Pages.lo(t), Lk.Pages.lo(u), l, a, y, Lk.Pages.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), k, U32.add(a, U32.shln(1, e)), y, r), hl,
        tree.puts(e, Lk.Pages.hi(t), Lk.Pages.hi(u), k, U32.add(a, U32.shln(1, e)), y, r, hh, hr))

# Functions without a place
# -------------------------

def plain.fine(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +g: R.Good(d, n, a, y, deep, t), h: TreeF(d, t)) -> Ol.Fine(Ti.Plain(t)):
  match d:
    case 0n:
      (_, x) = h
      x
    case 1n++e:
      (hl, hh) = h
      %Equal.sym(F.Fns(), Ti.Plain(t), Ti.Then(Ti.Plain(Lk.Pages.lo(t)), Ti.Plain(Lk.Pages.hi(t))), Ti.plain.node(t, Ti.good.is(e, n, a, y, deep, t, g))) : Ol.Fine(_)
      V.append.all(Ti.Plain(Lk.Pages.lo(t)), Ti.Plain(Lk.Pages.hi(t)), f => Me.Fine(f), plain.fine(e, Lk.Pages.lo(t), n, a, y, deep, Ti.good.lo(e, n, a, y, deep, t, g), hl),
        plain.fine(e, Lk.Pages.hi(t), Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, Ti.good.hi(e, n, a, y, deep, t, g), hh))

def funcs.fine(fs: F.Fns(), h: Ol.Fine(fs)) -> Fine(Lk.Funcs.slots(fs, Nil{})):
  match fs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (hf, hr) = h
      (hf, funcs.fine(rest, hr))

def funcs.times(fs: F.Fns(), +z: Lk.Func) -> {C.Slots.times(Lk.Funcs.slots(fs, Nil{}), z) == C.Fns.times(fs, z) : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      Equal.cong(Nat, Nat, n => C.Hit(Cmp.is_eq(Lk.Func.cmp(z, f)), n), C.Slots.times(Lk.Funcs.slots(rest, Nil{}), z), C.Fns.times(rest, z), funcs.times(rest, z))

# the slots of the part of these functions
def Over(+t: Lk.Pages) -> Re.Slots():
  Lk.Funcs.slots(Lk.Pages.over(t, Nil{}), Nil{})

def then.nil(fs: F.Fns()) -> {Ti.Then(fs, Nil{}) == fs : F.Fns()}:
  K.app.nil(Lk.Func, fs)

def over.is(+deep: Nat, +t: Lk.Pages, +n: Nat, +y: Lk.Layout, +g: R.Good(deep, n, 0n, y, deep, t)) -> {Lk.Pages.over(t, Nil{}) == Ti.Plain(t) : F.Fns()}:
  Equal.trans(F.Fns(), Lk.Pages.over(t, Nil{}), Ti.Then(Ti.Plain(t), Nil{}), Ti.Plain(t), Ti.over(deep, n, 0n, y, deep, t, Nil{}, g), then.nil(Ti.Plain(t)))

def over.fine(+deep: Nat, +t: Lk.Pages, +n: Nat, +y: Lk.Layout, +g: R.Good(deep, n, 0n, y, deep, t), h: TreeF(deep, t)) -> Fine(Over(t)):
  funcs.fine(Lk.Pages.over(t, Nil{}), (%Equal.sym(F.Fns(), Lk.Pages.over(t, Nil{}), Ti.Plain(t), over.is(deep, t, n, y, g)) : Ol.Fine(_); plain.fine(deep, t, n, 0n, y, deep, g, h)))

# FACT: a function is as often in this part as it is without a place
def over.times(+deep: Nat, +t: Lk.Pages, +n: Nat, +y: Lk.Layout, +z: Lk.Func, +g: R.Good(deep, n, 0n, y, deep, t)) -> {C.Slots.times(Over(t), z) == C.Fns.times(Ti.Plain(t), z) : Nat}:
  Equal.trans(Nat, C.Slots.times(Over(t), z), C.Fns.times(Lk.Pages.over(t, Nil{}), z), C.Fns.times(Ti.Plain(t), z), funcs.times(Lk.Pages.over(t, Nil{}), z),
    Equal.cong(F.Fns(), Nat, fs => C.Fns.times(fs, z), Lk.Pages.over(t, Nil{}), Ti.Plain(t), over.is(deep, t, n, y, g)))

# Functions without a number
# --------------------------

def at.if(b: Bool, +i: U32, -r: Re.Where(), h: {St.Where.if(b, i, r) == None{} : Re.Where()}) -> K.P2({b == False{} : Bool}, {r == None{} : Re.Where()}):
  match b:
    case True{}:
      K.none.some(U32, K.P2({True{} == False{} : Bool}, {r == None{} : Re.Where()}), i, Equal.sym(Re.Where(), Some{i}, None{}, h))
    case False{}:
      ({==}, h)

def at.zero.if(+s: Lk.Slot, +rest: Re.Slots(), +i: U32, +z: Lk.Func, h: K.P2({St.Slot.is(s, z) == False{} : Bool}, {St.Slots.where(rest, U32.inc(i), z) == None{} : Re.Where()}), ih: {Re.At(rest, U32.inc(i), z) == None{} : Re.Where()} -> {C.Slots.times(rest, z) == 0n : Nat}) ->
  {C.Slots.times(Con{s, rest}, z) == 0n : Nat}:
  (a, b) = h
  %Equal.sym(Bool, St.Slot.is(s, z), False{}, a) : {C.Hit(_, C.Slots.times(rest, z)) == 0n : Nat}
  ih(b)

# a function without a number is in no slot
def at.zero(ss: Re.Slots(), +i: U32, +z: Lk.Func, h: {Re.At(ss, i, z) == None{} : Re.Where()}) -> {C.Slots.times(ss, z) == 0n : Nat}:
  match ss:
    case Nil{}:
      {==}
    case Con{+s, +rest}:
      at.zero.if(s, rest, i, z, at.if(St.Slot.is(s, z), i, St.Slots.where(rest, U32.inc(i), z), h), g => at.zero(rest, U32.inc(i), z, g))

def first.none(m: Re.Where(), -n: Re.Where(), h: {E.First(U32, m, n) == None{} : Re.Where()}) -> K.P2({m == None{} : Re.Where()}, {n == None{} : Re.Where()}):
  match m:
    case Some{+x}:
      K.none.some(U32, K.P2({Some{x} == None{} : Re.Where()}, {n == None{} : Re.Where()}), x, Equal.sym(Re.Where(), Some{x}, None{}, h))
    case None{}:
      ({==}, h)

def tat.zero.if(+e: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func, h: K.P2({W.TAt(e, Lk.Pages.lo(t), a, y, z) == None{} : Re.Where()}, {W.TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z) == None{} : Re.Where()}),
  il: {W.TAt(e, Lk.Pages.lo(t), a, y, z) == None{} : Re.Where()} -> {W.TTimes(e, Lk.Pages.lo(t), z) == 0n : Nat}, ih: {W.TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z) == None{} : Re.Where()} -> {W.TTimes(e, Lk.Pages.hi(t), z) == 0n : Nat}) ->
  {W.TTimes(1n+e, t, z) == 0n : Nat}:
  (a1, a2) = h
  %Equal.sym(Nat, W.TTimes(e, Lk.Pages.lo(t), z), 0n, il(a1)) : {Nat.add(_, W.TTimes(e, Lk.Pages.hi(t), z)) == 0n : Nat}
  ih(a2)

def tat.zero(d: Nat, +t: Lk.Pages, +a: U32, +y: Lk.Layout, +z: Lk.Func, h: {W.TAt(d, t, a, y, z) == None{} : Re.Where()}) -> {W.TTimes(d, t, z) == 0n : Nat}:
  match d:
    case 0n:
      at.zero(W.Its(t), Lk.Layout.at(y, a), z, h)
    case 1n++e:
      tat.zero.if(e, t, a, y, z, first.none(W.TAt(e, Lk.Pages.lo(t), a, y, z), W.TAt(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z), h),
        g => tat.zero(e, Lk.Pages.lo(t), a, y, z, g), g => tat.zero(e, Lk.Pages.hi(t), U32.add(a, U32.shln(1, e)), y, z, g))
