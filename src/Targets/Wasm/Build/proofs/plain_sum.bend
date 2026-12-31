# Build: a measure of all functions of a program
# ==============================================
#
# V gives each function a number. Each function of the homes is there once
# (../../Link/proofs/num_many.bend): so the sum of these numbers over all slots, and over the
# functions without a place, is at most their sum over the objects of the homes. These are
# templates: V is a def.

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../Link/impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../Link/numbers.bend as Nb
import ../../../shared/proofs/label_sorted.bend as S
import ../../Link/proofs/num_func.bend as F
import ../../../shared/proofs/registry.bend as G
import ../../Link/proofs/num_edit.bend as E
import ../../Link/proofs/num_state.bend as St
import ../../Link/proofs/num_tree.bend as R
import ../../Link/proofs/num_cells.bend as C
import ../../Link/proofs/num_hash.bend as Hs
import ../../Link/proofs/num_pages.bend as Pg
import ../../Link/proofs/num_slots.bend as L
import ../../Link/proofs/num_parts.bend as P
import ../../Link/proofs/num_tiles.bend as Ti
import ../../Link/proofs/num_many.bend as Mn
import ../../Link/proofs/num_whole.bend as W
import ../../../shared/parts.bend as Pt

def Fns() -> Data:
  List<&2, Lk.Func>

def Fs(~V: Lk.Func -> Nat, fs: Fns()) -> Nat:
  match fs:
    case Nil{}:
      0n
    case Con{f, rest}:
      Nat.add(V(f), Fs(~V, rest))

# of the functions at the numbers ss
def Ss(~V: Lk.Func -> Nat, ss: L.Ss()) -> Nat:
  match ss:
    case Nil{}:
      0n
    case Con{Lk.Slot.free{}, rest}:
      Ss(~V, rest)
    case Con{Lk.Slot.fn{f}, rest}:
      Nat.add(V(f), Ss(~V, rest))

def Ps(~V: Lk.Func -> Nat, ps: P.Ps()) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Lk.Part{_, _, ss}, rest}:
      Nat.add(Ss(~V, ss), Ps(~V, rest))

# of those of the home h with the object o
def Home(~V: Lk.Func -> Nat, +h: Nt.Home, o: Ob.Obj) -> Nat:
  Fs(~V, F.Fns.of(Lk.Obj.bodies(o), h, 0n, Nil{}))

def Homes(~V: Lk.Func -> Nat, ps: List<&2, Nb.Part>) -> Nat:
  match ps:
    case Nil{}:
      0n
    case Con{Pt.Part{h, o}, rest}:
      Nat.add(Home(~V, h, o), Homes(~V, rest))

# A page
# ------

def then.sum(~V: Lk.Func -> Nat, xs: Fns(), +ys: Fns()) -> {Nat.is_le(Fs(~V, Ti.Then(xs, ys)), Nat.add(Fs(~V, xs), Fs(~V, ys))) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.le.refl(Fs(~V, ys))
    case Con{+x, +rest}:
      Li.lin([Fs(~V, Ti.Then(rest, ys)), Fs(~V, rest), Fs(~V, ys), V(x)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (then.sum(~V, rest, ys), {==}))

def then.more(~V: Lk.Func -> Nat, xs: Fns(), +ys: Fns()) -> {Nat.is_le(Nat.add(Fs(~V, xs), Fs(~V, ys)), Fs(~V, Ti.Then(xs, ys))) == True{} : Bool}:
  match xs:
    case Nil{}:
      K.le.refl(Fs(~V, ys))
    case Con{+x, +rest}:
      Li.lin([Fs(~V, rest), Fs(~V, ys), Fs(~V, Ti.Then(rest, ys)), V(x)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (then.more(~V, rest, ys), {==}))

def slot.next(~V: Lk.Func -> Nat, x: Lk.Slot, +f: Lk.Func, +xr: L.Ss(), +yr: L.Ss(), h: {Nat.is_le(Ss(~V, yr), Nat.add(V(f), Ss(~V, xr))) == True{} : Bool}) -> {Nat.is_le(Ss(~V, Con{x, yr}), Nat.add(V(f), Ss(~V, Con{x, xr}))) == True{} : Bool}:
  match x:
    case Lk.Slot.free{}:
      h
    case Lk.Slot.fn{+g}:
      Li.lin([Ss(~V, yr), V(f), Ss(~V, xr), V(g)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, {==}, (h, {==}))

# f in a free slot
def into.sum(~V: Lk.Func -> Nat, xs: L.Ss(), ys: L.Ss(), +f: Lk.Func, h: C.Into(f, xs, ys)) -> {Nat.is_le(Ss(~V, ys), Nat.add(V(f), Ss(~V, xs))) == True{} : Bool}:
  match xs ys:
    case Nil{} _:
      Empty.absurd({Nat.is_le(Ss(~V, ys), Nat.add(V(f), 0n)) == True{} : Bool}, h)
    case Con{+x, +xr} Nil{}:
      Empty.absurd({Nat.is_le(0n, Nat.add(V(f), Ss(~V, Con{x, xr}))) == True{} : Bool}, h)
    case Con{+x, +xr} Con{+y, +yr}:
      match h:
        case Inl{v}:
          (e, i) = v
          %e : {Nat.is_le(Ss(~V, Con{_, yr}), Nat.add(V(f), Ss(~V, Con{x, xr}))) == True{} : Bool}
          slot.next(~V, x, f, xr, yr, into.sum(~V, xr, yr, f, i))
        case Inr{v}:
          (e, r) = v
          (g, q) = r
          %Equal.sym(Lk.Slot, x, Lk.Slot.free{}, e) : {Nat.is_le(Ss(~V, Con{y, yr}), Nat.add(V(f), Ss(~V, Con{_, xr}))) == True{} : Bool}
          %Equal.sym(Lk.Slot, y, Lk.Slot.fn{f}, g) : {Nat.is_le(Ss(~V, Con{_, yr}), Nat.add(V(f), Ss(~V, Con{Lk.Slot.free{}, xr}))) == True{} : Bool}
          %q : {Nat.is_le(Ss(~V, Con{Lk.Slot.fn{f}, _}), Nat.add(V(f), Ss(~V, Con{Lk.Slot.free{}, xr}))) == True{} : Bool}
          K.le.refl(Nat.add(V(f), Ss(~V, xr)))

def Page.sum(~V: Lk.Func -> Nat, g: Lk.Page) -> Nat:
  match g:
    case Lk.Page{_, ss, os}:
      Nat.add(Ss(~V, ss), Fs(~V, os))

def page.is(~V: Lk.Func -> Nat, g: Lk.Page) -> {Page.sum(~V, g) == Nat.add(Ss(~V, Lk.Page.slots(g)), Fs(~V, Lk.Page.over(g))) : Nat}:
  match g:
    case Lk.Page{_, _, _}:
      {==}

def lay.if(~V: Lk.Func -> Nat, +f: Lk.Func, +rest: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns(), +g: Lk.Page, h: C.Step(f, rest, w, fs, cs, os, g),
  ih: @+t: Lk.Cells -> @+ps: Fns() -> {Nat.is_le(Page.sum(~V, Lk.Page.lay(rest, w, fs, t, ps)), Nat.add(Ss(~V, Lk.Cells.slots(w, t, Nil{})), Nat.add(Fs(~V, ps), Fs(~V, rest)))) == True{} : Bool}) ->
  {Nat.is_le(Page.sum(~V, g), Nat.add(Ss(~V, Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fs(~V, os), Nat.add(V(f), Fs(~V, rest))))) == True{} : Bool}:
  match h:
    case Inl{u}:
      (+t, r) = u
      (i, e) = r
      +a = Ss(~V, Lk.Cells.slots(w, cs, Nil{}))
      +b = Fs(~V, os)
      +c = Fs(~V, rest)
      +x = Page.sum(~V, Lk.Page.lay(rest, w, fs, t, os))
      +y = Ss(~V, Lk.Cells.slots(w, t, Nil{}))
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, t, os), e) : {Nat.is_le(Page.sum(~V, _), Nat.add(a, Nat.add(b, Nat.add(V(f), c)))) == True{} : Bool}
      Li.lin([x, y, b, c, V(f), a], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{5n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{3n}}}}, {==}, (ih(t, os), (into.sum(~V, Lk.Cells.slots(w, cs, Nil{}), Lk.Cells.slots(w, t, Nil{}), f, i), {==})))
    case Inr{e}:
      +a = Ss(~V, Lk.Cells.slots(w, cs, Nil{}))
      +b = Fs(~V, os)
      +c = Fs(~V, rest)
      +x = Page.sum(~V, Lk.Page.lay(rest, w, fs, cs, Con{f, os}))
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, cs, Con{f, os}), e) : {Nat.is_le(Page.sum(~V, _), Nat.add(a, Nat.add(b, Nat.add(V(f), c)))) == True{} : Bool}
      Li.lin([x, a, V(f), b, c], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Ex.v{4n}}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{4n}}}}, {==}, (ih(cs, Con{f, os}), {==}))

def lay(~V: Lk.Func -> Nat, gs: Fns(), +w: Nat, +fs: Fns(), +cs: Lk.Cells, +os: Fns()) -> {Nat.is_le(Page.sum(~V, Lk.Page.lay(gs, w, fs, cs, os)), Nat.add(Ss(~V, Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fs(~V, os), Fs(~V, gs)))) == True{} : Bool}:
  match gs:
    case Nil{}:
      Li.lin([Ss(~V, Lk.Cells.slots(w, cs, Nil{})), Fs(~V, os)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}, {==}, {==})
    case Con{+f, +rest}:
      lay.if(~V, f, rest, w, fs, cs, os, Lk.Page.lay(Con{f, rest}, w, fs, cs, os), C.step(f, rest, w, fs, cs, os), t => ps => lay(~V, rest, w, fs, t, ps))

def free.sum(~V: Lk.Func -> Nat, n: Nat, +r: L.Ss()) -> {Nat.is_le(Ss(~V, Lk.Cells.slots(n, Lk.Cells.free{}, r)), Ss(~V, r)) == True{} : Bool}:
  match n:
    case 0n:
      K.le.refl(Ss(~V, r))
    case 1n++p:
      K.le.trans(Ss(~V, Lk.Cells.slots(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, r))), Ss(~V, Lk.Cells.slots(p, Lk.Cells.free{}, r)), Ss(~V, r), free.sum(~V, p, Lk.Cells.slots(p, Lk.Cells.free{}, r)), free.sum(~V, p, r))

# FACT: what is in a page, at its numbers or without a place, came from its list
def page(~V: Lk.Func -> Nat, +fs: Fns(), +w: Nat) -> {Nat.is_le(Nat.add(Ss(~V, Lk.Page.slots(Lk.Page.of(fs, w))), Fs(~V, Lk.Page.over(Lk.Page.of(fs, w)))), Fs(~V, fs)) == True{} : Bool}:
  +g = Lk.Page.of(fs, w)
  +x = Page.sum(~V, g)
  +z = Ss(~V, Lk.Cells.slots(w, Lk.Cells.free{}, Nil{}))
  %page.is(~V, g) : {Nat.is_le(_, Fs(~V, fs)) == True{} : Bool}
  Li.lin([x, z, Fs(~V, fs)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{2n}}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.k{0n}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (lay(~V, fs, w, fs, Lk.Cells.free{}, Nil{}), (free.sum(~V, w, Nil{}), {==})))

# A tree of pages
# ---------------

def leaf(~V: Lk.Func -> Nat, n: Nat, +fs: Fns(), +a: Nat, +y: Lk.Layout, +deep: Nat, +r: P.Ps()) ->
  {Nat.is_le(Nat.add(Ps(~V, P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), y, deep), a, y, r)), Fs(~V, Ti.Plain(Lk.Pages.leaf(n, fs, L.U(a), y, deep)))), Nat.add(Fs(~V, Lk.Pages.funcs(Lk.Pages.leaf(n, fs, L.U(a), y, deep))), Ps(~V, r))) == True{} : Bool}:
  match n:
    case 0n:
      Li.lin([Ps(~V, r)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.add{Li.Ex.k{0n}, Li.Ex.v{0n}}, {==}, {==})
    case 1n+_:
      +w = Lk.Layout.places(y)
      +g = Lk.Page.of(fs, w)
      +s = Ss(~V, Lk.Page.slots(g))
      +o = Fs(~V, Lk.Page.over(g))
      %Equal.sym(Fns(), Lk.Page.funcs(g), fs, R.of.funcs(fs, w)) : {Nat.is_le(Nat.add(Nat.add(s, Ps(~V, r)), o), Nat.add(Fs(~V, _), Ps(~V, r))) == True{} : Bool}
      Li.lin([s, o, Fs(~V, fs), Ps(~V, r)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}, {==}, (page(~V, fs, w), {==}))

def tree(~V: Lk.Func -> Nat, d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +g: R.Good(d, n, a, y, deep, t)) -> {Nat.is_le(Nat.add(Ps(~V, P.Of(d, t, a, y, r)), Fs(~V, Ti.Plain(t))), Nat.add(Fs(~V, Ti.Flat(d, t)), Ps(~V, r))) == True{} : Bool}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {Nat.is_le(Nat.add(Ps(~V, P.Of(0n, _, a, y, r)), Fs(~V, Ti.Plain(_))), Nat.add(Fs(~V, Lk.Pages.funcs(_)), Ps(~V, r))) == True{} : Bool}
      leaf(~V, n, Lk.Pages.funcs(t), a, y, deep, r)
    case 1n++e:
      +q = Ti.good.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +s = P.Of(e, hi, Nat.add(a, R.Two(e)), y, r)
      +x = Ps(~V, P.Of(e, lo, a, y, s))
      +z = Ps(~V, s)
      +u = Ps(~V, r)
      +pl = Fs(~V, Ti.Plain(lo))
      +ph = Fs(~V, Ti.Plain(hi))
      +fl = Fs(~V, Ti.Flat(e, lo))
      +fh = Fs(~V, Ti.Flat(e, hi))
      +p2 = Fs(~V, Ti.Then(Ti.Plain(lo), Ti.Plain(hi)))
      +f2 = Fs(~V, Ti.Then(Ti.Flat(e, lo), Ti.Flat(e, hi)))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, lo, a, y, s), P.node.parts(e, n, a, y, deep, t, r, q)) : {Nat.is_le(Nat.add(Ps(~V, _), Fs(~V, Ti.Plain(t))), Nat.add(Fs(~V, Ti.Flat(1n+e, t)), u)) == True{} : Bool}
      %Equal.sym(Fns(), Ti.Plain(t), Ti.Then(Ti.Plain(lo), Ti.Plain(hi)), Ti.plain.node(t, q)) : {Nat.is_le(Nat.add(x, Fs(~V, _)), Nat.add(Fs(~V, Ti.Flat(1n+e, t)), u)) == True{} : Bool}
      Li.lin([p2, pl, ph, fl, fh, f2, x, z, u], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{7n}}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{7n}, Li.Ex.v{2n}}, Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{8n}}}], Li.Ex.add{Li.Ex.v{6n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.v{8n}}, {==}, (then.sum(~V, Ti.Plain(lo), Ti.Plain(hi)), (then.more(~V, Ti.Flat(e, lo), Ti.Flat(e, hi)), (tree(~V, e, n, a, y, deep, lo, s, Ti.good.lo(e, n, a, y, deep, t, g)), (tree(~V, e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, hi, r, Ti.good.hi(e, n, a, y, deep, t, g)), {==})))))

def slots.sum(~V: Lk.Func -> Nat, fs: Fns(), +r: L.Ss()) -> {Nat.is_le(Ss(~V, Lk.Funcs.slots(fs, r)), Nat.add(Fs(~V, fs), Ss(~V, r))) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.le.refl(Ss(~V, r))
    case Con{+f, +rest}:
      Li.lin([Ss(~V, Lk.Funcs.slots(rest, r)), Fs(~V, rest), Ss(~V, r), V(f)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (slots.sum(~V, rest, r), {==}))

# Each function once
# ------------------

def func.or(m: E.One(), f: Lk.Func) -> Lk.Func:
  match m:
    case Some{g}:
      g
    case None{}:
      f

# two functions of the homes with one home and one number are the same
def now.same(-g: G.Reg(Ob.Obj), +x: Lk.Func, +y: Lk.Func, hx: Pg.Now(g, x), hy: Pg.Now(g, y), +e: {Lk.Func.cmp(x, y) == EQ{} : Cmp}) -> {x == y : Lk.Func}:
  Equal.cong(E.One(), Lk.Func, m => func.or(m, x), Some{x}, Some{y}, Equal.trans(E.One(), Some{x}, St.Fun(g, F.H(x), F.U(x)), Some{y}, Equal.sym(E.One(), St.Fun(g, F.H(x), F.U(x)), Some{x}, Pg.now.is(x, g, hx)),
    (%Equal.sym(Nt.Home, F.H(x), F.H(y), F.same.h(x, y, e)) : {St.Fun(g, _, F.U(x)) == Some{y} : E.One()};
      (%Equal.sym(Nat, F.U(x), F.U(y), F.same.u(x, y, e)) : {St.Fun(g, F.H(y), _) == Some{y} : E.One()}; Pg.now.is(y, g, hy)))))

# all of fs are functions of the homes
def Nows(-g: G.Reg(Ob.Obj), fs: Fns()) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{f, rest}:
      K.P2(Pg.Now(g, f), Nows(g, rest))

def nows.of(-g: G.Reg(Ob.Obj), fs: Fns(), h: S.All(Lk.Func, fs, z => Pg.Now(g, z))) -> Nows(g, fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (a, r) = h
      (a, nows.of(g, rest, r))

def nows.if(b: Bool, -g: G.Reg(Ob.Obj), +y: Lk.Func, +rest: Fns(), +more: Fns(), hy: Pg.Now(g, y), hr: Nows(g, rest), hm: Nows(g, more)) -> Nows(g, Mn.Rem.if(b, y, rest, u => more)):
  match b:
    case True{}:
      hr
    case False{}:
      (hy, hm)

def nows.rem(-g: G.Reg(Ob.Obj), fs: Fns(), +x: Lk.Func, h: Nows(g, fs)) -> Nows(g, Mn.Rem(fs, x)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (hy, +hr) = h
      nows.if(Mn.Is(x, y), g, y, rest, Mn.Rem(rest, x), hy, hr, nows.rem(g, rest, x, hr))

def rem.if(~V: Lk.Func -> Nat, b: Bool, -g: G.Reg(Ob.Obj), +x: Lk.Func, +y: Lk.Func, +rest: Fns(), +more: Fns(), +n: Nat, +k: Nat, eb: {Mn.Is(x, y) == b : Bool}, e: {C.Hit(b, n) == 1n+k : Nat}, hx: Pg.Now(g, x), hy: Pg.Now(g, y), ih: {n == 1n+k : Nat} -> {Nat.is_le(Nat.add(V(x), Fs(~V, more)), Fs(~V, rest)) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(V(x), Fs(~V, Mn.Rem.if(b, y, rest, u => more))), Nat.add(V(y), Fs(~V, rest))) == True{} : Bool}:
  match b:
    case True{}:
      %now.same(g, x, y, hx, hy, Wo.is_eq.cmp(Lk.Func.cmp(x, y), eb)) : {Nat.is_le(Nat.add(V(x), Fs(~V, rest)), Nat.add(V(_), Fs(~V, rest))) == True{} : Bool}
      K.le.refl(Nat.add(V(x), Fs(~V, rest)))
    case False{}:
      Li.lin([V(x), Fs(~V, more), Fs(~V, rest), V(y)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}, {==}, (ih(e), {==}))

# fs has x, and what is there without it
def rem(~V: Lk.Func -> Nat, fs: Fns(), -g: G.Reg(Ob.Obj), +x: Lk.Func, +k: Nat, e: {Mn.Of(fs, x) == 1n+k : Nat}, +hx: Pg.Now(g, x), a: Nows(g, fs)) -> {Nat.is_le(Nat.add(V(x), Fs(~V, Mn.Rem(fs, x))), Fs(~V, fs)) == True{} : Bool}:
  match fs:
    case Nil{}:
      Mn.zero.succ({Nat.is_le(Nat.add(V(x), 0n), 0n) == True{} : Bool}, k, e)
    case Con{+y, +rest}:
      (hy, +ar) = a
      rem.if(~V, Mn.Is(x, y), g, x, y, rest, Mn.Rem(rest, x), Mn.Of(rest, x), k, {==}, e, hx, hy, q => rem(~V, rest, g, x, k, q, hx, ar))

# xs has each of its functions as often as ys
def perm(~V: Lk.Func -> Nat, xs: Fns(), +ys: Fns(), -g: G.Reg(Ob.Obj), h: Mn.Same(xs, ys, xs), a: Nows(g, xs), +b: Nows(g, ys)) -> {Nat.is_le(Fs(~V, xs), Fs(~V, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Li.le.zero(Fs(~V, ys))
    case Con{+x, +rest}:
      (hx, hr) = h
      (+ax, ar) = a
      +e = {Equal.trans(Nat, Mn.Of(ys, x), Mn.Of(Con{x, rest}, x), 1n+Mn.Of(rest, x), Equal.sym(Nat, Mn.Of(Con{x, rest}, x), Mn.Of(ys, x), hx), Mn.self.of(x, rest)) : {Mn.Of(ys, x) == 1n+Mn.Of(rest, x) : Nat}}
      +zs = Mn.Rem(ys, x)
      Li.lin([Fs(~V, rest), Fs(~V, zs), V(x), Fs(~V, ys)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}, Li.Ex.v{3n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}, Li.Ex.v{3n}, {==}, (perm(~V, rest, zs, g, Mn.less.all(rest, x, rest, ys, Mn.Of(rest, x), e, hr), ar, nows.rem(g, ys, x, b)), (rem(~V, ys, g, x, Mn.Of(rest, x), e, ax, b), {==})))

# The objects
# -----------

def fns.sum(~V: Lk.Func -> Nat, bs: List<&2, Ob.Body>, +h: Nt.Home, +u: Nat, +r: Fns()) -> {Nat.is_le(Fs(~V, F.Fns.of(bs, h, u, r)), Nat.add(Fs(~V, F.Fns.of(bs, h, u, Nil{})), Fs(~V, r))) == True{} : Bool}:
  match bs:
    case Nil{}:
      K.le.refl(Fs(~V, r))
    case Con{+b, +rest}:
      Li.lin([Fs(~V, F.Fns.of(rest, h, 1n+u, r)), Fs(~V, F.Fns.of(rest, h, 1n+u, Nil{})), Fs(~V, r), V(F.Fn(h, u, b))], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Ex.v{2n}}, {==}, (fns.sum(~V, rest, h, 1n+u, r), {==}))

def funcs.sum(~V: Lk.Func -> Nat, gs: G.Reg(Ob.Obj)) -> {Nat.is_le(Fs(~V, Mn.Funcs(gs)), Homes(~V, gs)) == True{} : Bool}:
  match gs:
    case Nil{}:
      {==}
    case Con{Pt.Part{+h, +o}, +rest}:
      +r = Mn.Funcs(rest)
      %Equal.sym(Fns(), Lk.Maybe.funcs(h, Some{o}, r), F.Fns.of(Lk.Obj.bodies(o), h, 0n, r), Mn.funcs.is(h, o, r)) : {Nat.is_le(Fs(~V, _), Nat.add(Home(~V, h, o), Homes(~V, rest))) == True{} : Bool}
      Li.lin([Fs(~V, F.Fns.of(Lk.Obj.bodies(o), h, 0n, r)), Home(~V, h, o), Fs(~V, r), Homes(~V, rest)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{3n}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (fns.sum(~V, Lk.Obj.bodies(o), h, 0n, r), (funcs.sum(~V, rest), {==})))

def set.if(~V: Lk.Func -> Nat, c: Cmp, +h: Nt.Home, +o: Ob.Obj, +i: Nt.Home, +q: Ob.Obj, +rest: G.Reg(Ob.Obj), +more: G.Reg(Ob.Obj), ih: {Nat.is_le(Homes(~V, more), Nat.add(Home(~V, h, o), Homes(~V, rest))) == True{} : Bool}) ->
  {Nat.is_le(Homes(~V, Lb.Sorted.set.if(Nb.Part, c, Pt.Part{h, o}, Pt.Part{i, q}, rest, u => more)), Nat.add(Home(~V, h, o), Nat.add(Home(~V, i, q), Homes(~V, rest)))) == True{} : Bool}:
  match c:
    case LT{}:
      K.le.refl(Nat.add(Home(~V, h, o), Nat.add(Home(~V, i, q), Homes(~V, rest))))
    case EQ{}:
      Li.lin([Home(~V, h, o), Homes(~V, rest), Home(~V, i, q)], Nil{}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{1n}}}, {==}, {==})
    case GT{}:
      Li.lin([Homes(~V, more), Home(~V, h, o), Homes(~V, rest), Home(~V, i, q)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{2n}}}, {==}, (ih, {==}))

def set(~V: Lk.Func -> Nat, g: G.Reg(Ob.Obj), +h: Nt.Home, +o: Ob.Obj) -> {Nat.is_le(Homes(~V, G.Reg.set(Ob.Obj, g, h, o)), Nat.add(Home(~V, h, o), Homes(~V, g))) == True{} : Bool}:
  match g:
    case Nil{}:
      K.le.refl(Nat.add(Home(~V, h, o), 0n))
    case Con{Pt.Part{+i, +q}, +rest}:
      set.if(~V, G.cmp(Ob.Obj, Pt.Part{h, o}, Pt.Part{i, q}), h, o, i, q, rest, G.Reg.set(Ob.Obj, rest, h, o), set(~V, rest, h, o))

# the homes in their order
def reg(~V: Lk.Func -> Nat, ps: List<&2, Nb.Part>, +g: G.Reg(Ob.Obj)) -> {Nat.is_le(Homes(~V, G.Reg.edits(Ob.Obj, Nb.Parts.edits(ps), g)), Nat.add(Homes(~V, ps), Homes(~V, g))) == True{} : Bool}:
  match ps:
    case Nil{}:
      K.le.refl(Homes(~V, g))
    case Con{Pt.Part{+h, +o}, +rest}:
      +k = G.Reg.set(Ob.Obj, g, h, o)
      +x = Homes(~V, G.Reg.edits(Ob.Obj, Nb.Parts.edits(rest), k))
      Li.lin([x, Homes(~V, rest), Homes(~V, k), Home(~V, h, o), Homes(~V, g)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}], Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Ex.v{4n}}, {==}, (reg(~V, rest, k), (set(~V, g, h, o), {==})))

# The program
# -----------

def over(~V: Lk.Func -> Nat, +deep: Nat, +l: Lk.Linked, +g: W.Good(deep, l)) -> {Nat.is_le(Ps(~V, [Lk.Linked.over(l)]), Fs(~V, Ti.Plain(Lk.Linked.pages(l)))) == True{} : Bool}:
  +t = Ti.Plain(Lk.Linked.pages(l))
  +os = Lk.Pages.over(Lk.Linked.pages(l), Nil{})
  %K.app.nil(Lk.Func, t) : {Nat.is_le(Ps(~V, [Lk.Linked.over(l)]), Fs(~V, _)) == True{} : Bool}
  %Ti.over(deep, W.Wide(l), 0n, P.Lay(W.End(l), W.W(l)), deep, Lk.Linked.pages(l), Nil{}, g) : {Nat.is_le(Ps(~V, [Lk.Linked.over(l)]), Fs(~V, _)) == True{} : Bool}
  Li.lin([Ss(~V, Lk.Funcs.slots(os, Nil{})), Fs(~V, os)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.k{0n}}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.k{0n}}, Li.Ex.v{1n}, {==}, (slots.sum(~V, os, Nil{}), {==}))

def tail.of(~V: Lk.Func -> Nat, +deep: Nat, +g: G.Reg(Ob.Obj), +l: Lk.Linked, +gi: G.Is(Ob.Obj, g), +dp: Hs.Deep(deep), +good: W.Good(deep, l), +s: St.Sound(deep, deep, g, Lk.Linked.width(l), 0n, Lk.Linked.pages(l)), +w: St.Whole(g, deep, Lk.Linked.width(l), Lk.Linked.pages(l))) -> {Nat.is_le(Ps(~V, W.Tail(deep, l)), Homes(~V, g)) == True{} : Bool}:
  +t = Lk.Linked.pages(l)
  +o = {[Lk.Linked.over(l)] : P.Ps()}
  +b = Lk.Linked.width(l)
  Li.lin([Ps(~V, W.Tail(deep, l)), Fs(~V, Ti.Plain(t)), Fs(~V, Ti.Flat(deep, t)), Ps(~V, o), Fs(~V, Mn.Funcs(g)), Homes(~V, g)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.v{5n}}], Li.Ex.v{0n}, Li.Ex.v{5n}, {==}, (tree(~V, deep, W.Wide(l), 0n, P.Lay(W.End(l), W.W(l)), deep, t, o, good), (over(~V, deep, l, good), (perm(~V, Ti.Flat(deep, t), Mn.Funcs(g), g, Mn.once.all(Ti.Flat(deep, t), deep, g, b, t, gi, dp, s, w, Mn.flat.now(deep, deep, g, b, 0n, t, s)), nows.of(g, Ti.Flat(deep, t), Mn.flat.now(deep, deep, g, b, 0n, t, s)), nows.of(g, Mn.Funcs(g), Mn.all.now(g, gi))), (funcs.sum(~V, g), {==})))))

# FACT: a measure of all functions but the runtime's is at most that of the homes g
def tail(~V: Lk.Func -> Nat, +deep: Nat, +g: G.Reg(Ob.Obj), +l: Lk.Linked, +gi: G.Is(Ob.Obj, g), +dp: Hs.Deep(deep), p: St.Paged(deep, g, l)) -> {Nat.is_le(Ps(~V, W.Tail(deep, l)), Homes(~V, g)) == True{} : Bool}:
  (_, q) = p
  (good, r) = q
  (s, w) = r
  tail.of(~V, deep, g, l, gi, dp, good, s, w)

# FACT: and at most that of the parts ps that the program is made of
def parts(~V: Lk.Func -> Nat, +deep: Nat, +ps: List<&2, Nb.Part>, +l: Lk.Linked, +dp: Hs.Deep(deep), p: St.Paged(deep, St.Homes.of(ps), l)) -> {Nat.is_le(Ps(~V, W.Tail(deep, l)), Homes(~V, ps)) == True{} : Bool}:
  +g = St.Homes.of(ps)
  Li.lin([Ps(~V, W.Tail(deep, l)), Homes(~V, g), Homes(~V, ps)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.k{0n}}}], Li.Ex.v{0n}, Li.Ex.v{2n}, {==}, (tail(~V, deep, g, l, G.edits.is(Ob.Obj, Nb.Parts.edits(ps), Nil{}, Unit{}), dp, p), (reg(~V, ps, Nil{}), {==})))
