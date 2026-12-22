# Link: each function of a program has one place
# ==============================================
#
# The function u of the home h is in one slot of the pages, or it is without a place, once;
# and it is nowhere when the program does not have it (total).

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_nat.bend as T
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_moves.bend as M
import ./num_moving.bend as V
import ./num_cells.bend as C
import ./num_state.bend as St
import ./num_pages.bend as Pa
import ./num_same.bend as Sa
import ./num_tiles.bend as Ti
import ./num_where.bend as W

# Places
# ------

# whether the page p is one of the 2^d from a on
def Among(+d: Nat, +a: Nat, +p: Nat) -> Bool:
  Bool.and(Nat.is_le(a, p), Nat.is_lt(p, Nat.add(a, R.Two(d))))

def Pick(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      0n

def cmp.one(p: Nat, a: Nat) -> {Bool.and(Nat.is_le(a, p), Nat.is_lt(p, 1n+a)) == Nat.is_eq(p, a) : Bool}:
  match p a:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+0n 0n:
      {==}
    case 1n+(1n+_) 0n:
      {==}
    case 1n+q 1n+b:
      cmp.one(q, b)

def among.one(+a: Nat, +p: Nat) -> {Among(0n, a, p) == Nat.is_eq(p, a) : Bool}:
  %Equal.sym(Nat, Nat.add(a, 1n), 1n+a, Equal.trans(Nat, Nat.add(a, 1n), 1n+Nat.add(a, 0n), 1n+a, K.add.succ(a, 0n), Equal.cong(Nat, Nat, n => 1n+n, Nat.add(a, 0n), a, K.add.zero(a)))) : {Bool.and(Nat.is_le(a, p), Nat.is_lt(p, _)) == Nat.is_eq(p, a) : Bool}
  cmp.one(p, a)

def not.le(p: Nat, m: Nat, h: {Nat.is_lt(p, m) == True{} : Bool}) -> {Nat.is_le(m, p) == False{} : Bool}:
  match p m:
    case 0n 0n:
      K.ff({Nat.is_le(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n+q 0n:
      K.ff({Nat.is_le(0n, 1n+q) == False{} : Bool}, h)
    case 1n+q 1n+n:
      not.le(q, n, h)

# l: whether p is on the first side
def split.if(l: Bool, +a: Nat, +w: Nat, +p: Nat, +k: Nat, +el: {Nat.is_lt(p, Nat.add(a, w)) == l : Bool}) ->
  {Pick(Bool.and(Nat.is_le(a, p), Nat.is_lt(p, Nat.add(Nat.add(a, w), w))), k) == Nat.add(Pick(Bool.and(Nat.is_le(a, p), Nat.is_lt(p, Nat.add(a, w))), k), Pick(Bool.and(Nat.is_le(Nat.add(a, w), p), Nat.is_lt(p, Nat.add(Nat.add(a, w), w))), k)) : Nat}:
  match l:
    case True{}:
      +m = Nat.add(a, w)
      %Equal.sym(Bool, Nat.is_lt(p, Nat.add(m, w)), True{}, K.lt.le.lt(p, m, Nat.add(m, w), el, K.le.add(m, w))) :
        {Pick(Bool.and(Nat.is_le(a, p), _), k) == Nat.add(Pick(Bool.and(Nat.is_le(a, p), Nat.is_lt(p, m)), k), Pick(Bool.and(Nat.is_le(m, p), _), k)) : Nat}
      %Equal.sym(Bool, Nat.is_lt(p, m), True{}, el) : {Pick(Bool.and(Nat.is_le(a, p), True{}), k) == Nat.add(Pick(Bool.and(Nat.is_le(a, p), _), k), Pick(Bool.and(Nat.is_le(m, p), True{}), k)) : Nat}
      %Equal.sym(Bool, Nat.is_le(m, p), False{}, not.le(p, m, el)) : {Pick(Bool.and(Nat.is_le(a, p), True{}), k) == Nat.add(Pick(Bool.and(Nat.is_le(a, p), True{}), k), Pick(Bool.and(_, True{}), k)) : Nat}
      Equal.sym(Nat, Nat.add(Pick(Bool.and(Nat.is_le(a, p), True{}), k), 0n), Pick(Bool.and(Nat.is_le(a, p), True{}), k), K.add.zero(Pick(Bool.and(Nat.is_le(a, p), True{}), k)))
    case False{}:
      +m = Nat.add(a, w)
      +mp = K.lt.not(p, m, el)
      %Equal.sym(Bool, Nat.is_lt(p, m), False{}, el) : {Pick(Bool.and(Nat.is_le(a, p), Nat.is_lt(p, Nat.add(m, w))), k) == Nat.add(Pick(Bool.and(Nat.is_le(a, p), _), k), Pick(Bool.and(Nat.is_le(m, p), Nat.is_lt(p, Nat.add(m, w))), k)) : Nat}
      %Equal.sym(Bool, Nat.is_le(m, p), True{}, mp) : {Pick(Bool.and(Nat.is_le(a, p), Nat.is_lt(p, Nat.add(m, w))), k) == Nat.add(Pick(Bool.and(Nat.is_le(a, p), False{}), k), Pick(Bool.and(_, Nat.is_lt(p, Nat.add(m, w))), k)) : Nat}
      %Equal.sym(Bool, Nat.is_le(a, p), True{}, K.le.trans(a, m, p, K.le.add(a, w), mp)) : {Pick(Bool.and(_, Nat.is_lt(p, Nat.add(m, w))), k) == Nat.add(Pick(Bool.and(_, False{}), k), Pick(Bool.and(True{}, Nat.is_lt(p, Nat.add(m, w))), k)) : Nat}
      {==}

def among.split(+e: Nat, +a: Nat, +p: Nat, +k: Nat) -> {Pick(Among(1n+e, a, p), k) == Nat.add(Pick(Among(e, a, p), k), Pick(Among(e, Nat.add(a, R.Two(e)), p), k)) : Nat}:
  %Equal.sym(Nat, R.Two(1n+e), Nat.add(R.Two(e), R.Two(e)), R.two.step(e)) : {Pick(Bool.and(Nat.is_le(a, p), Nat.is_lt(p, Nat.add(a, _))), k) == Nat.add(Pick(Among(e, a, p), k), Pick(Among(e, Nat.add(a, R.Two(e)), p), k)) : Nat}
  %K.add.assoc(a, R.Two(e), R.Two(e)) : {Pick(Bool.and(Nat.is_le(a, p), Nat.is_lt(p, _)), k) == Nat.add(Pick(Among(e, a, p), k), Pick(Among(e, Nat.add(a, R.Two(e)), p), k)) : Nat}
  split.if(Nat.is_lt(p, Nat.add(a, R.Two(e))), a, R.Two(e), p, k, {==})

# One page
# --------

def Tot(d: Nat, +t: Lk.Pages, +z: Lk.Func) -> Nat:
  Nat.add(W.TTimes(d, t, z), C.Fns.times(Ti.Plain(t), z))

def leaf.tot(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func) -> {Tot(0n, Lk.Pages.leaf(n, fs, a, y, deep), z) == C.Fns.times(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), z) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      %Equal.sym(F.Fns(), Lk.Page.funcs(Lk.Page.of(fs, Lk.Layout.places(y))), fs, R.of.funcs(fs, Lk.Layout.places(y))) : {Nat.add(C.Slots.times(Lk.Page.slots(Lk.Page.of(fs, Lk.Layout.places(y))), z), C.Fns.times(Lk.Page.over(Lk.Page.of(fs, Lk.Layout.places(y))), z)) == C.Fns.times(_, z) : Nat}
      C.page.once(fs, Lk.Layout.places(y), z)

def one.same(b: Bool, -m: E.One()) -> {C.One(M.Same(Lk.Func, b, m, None{})) == Pick(b, C.One(m)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def then.times(xs: F.Fns(), +ys: F.Fns(), +z: Lk.Func) -> {C.Fns.times(Ti.Then(xs, ys), z) == Nat.add(C.Fns.times(xs, z), C.Fns.times(ys, z)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Nat, C.Fns.times(Ti.Then(rest, ys), z), Nat.add(C.Fns.times(rest, z), C.Fns.times(ys, z)), then.times(rest, ys, z)) : {C.Hit(Cmp.is_eq(Lk.Func.cmp(z, x)), _) == Nat.add(C.Hit(Cmp.is_eq(Lk.Func.cmp(z, x)), C.Fns.times(rest, z)), C.Fns.times(ys, z)) : Nat}
      Equal.sym(Nat, Nat.add(C.Hit(Cmp.is_eq(Lk.Func.cmp(z, x)), C.Fns.times(rest, z)), C.Fns.times(ys, z)), C.Hit(Cmp.is_eq(Lk.Func.cmp(z, x)), Nat.add(C.Fns.times(rest, z), C.Fns.times(ys, z))), C.hit.add(Cmp.is_eq(Lk.Func.cmp(z, x)), C.Fns.times(rest, z), C.Fns.times(ys, z)))

def four(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), K.add.assoc(a, b, Nat.add(c, d)),
    Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(c, d))), Nat.add(a, Nat.add(c, Nat.add(b, d))), Nat.add(Nat.add(a, c), Nat.add(b, d)), Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), K.add.swap(c, b, d)),
      Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), K.add.assoc(a, c, Nat.add(b, d)))))

# two sides of a tree
def node.tot(+e: Nat, +t: Lk.Pages, +z: Lk.Func, p: {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}) -> {Tot(1n+e, t, z) == Nat.add(Tot(e, Lk.Pages.lo(t), z), Tot(e, Lk.Pages.hi(t), z)) : Nat}:
  +l = Lk.Pages.lo(t)
  +h = Lk.Pages.hi(t)
  %Equal.sym(F.Fns(), Ti.Plain(t), Ti.Then(Ti.Plain(l), Ti.Plain(h)), Ti.plain.node(t, p)) : {Nat.add(Nat.add(W.TTimes(e, l, z), W.TTimes(e, h, z)), C.Fns.times(_, z)) == Nat.add(Tot(e, l, z), Tot(e, h, z)) : Nat}
  %Equal.sym(Nat, C.Fns.times(Ti.Then(Ti.Plain(l), Ti.Plain(h)), z), Nat.add(C.Fns.times(Ti.Plain(l), z), C.Fns.times(Ti.Plain(h), z)), then.times(Ti.Plain(l), Ti.Plain(h), z)) :
    {Nat.add(Nat.add(W.TTimes(e, l, z), W.TTimes(e, h, z)), _) == Nat.add(Tot(e, l, z), Tot(e, h, z)) : Nat}
  four(W.TTimes(e, l, z), W.TTimes(e, h, z), C.Fns.times(Ti.Plain(l), z), C.Fns.times(Ti.Plain(h), z))

# the page at the end of a way
def page.tot(+ws: List<&2, Bool>, +n: Nat, +a: Nat, +deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +e: {Pa.Whole.depth(ws, 0n) == deep : Nat}, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w),
  gd: R.Good(0n, n, a, y, deep, Pa.Down(ws, w))) -> {Tot(0n, Pa.Down(ws, w), F.Fn(h, u, c0)) == Pick(Among(0n, Pa.Place(ws, 0n, 0n), M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat}:
  +t = Pa.Down(ws, w)
  +z = F.Fn(h, u, c0)
  +p = Pa.Place(ws, 0n, 0n)
  +hp = Sa.way.lt(ws, deep, e)
  +f0 = {(%Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep), gd) : {Tot(0n, _, F.Fn(h, u, c0)) == C.Fns.times(Lk.Pages.funcs(_), F.Fn(h, u, c0)) : Nat};
          leaf.tot(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, F.Fn(h, u, c0))) : {Tot(0n, t, F.Fn(h, u, c0)) == C.Fns.times(Lk.Pages.funcs(t), F.Fn(h, u, c0)) : Nat}}
  Equal.trans(Nat, Tot(0n, t, F.Fn(h, u, c0)), C.Fns.times(Lk.Pages.funcs(t), F.Fn(h, u, c0)), Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))), f0,
    (%Equal.sym(F.Fns(), Lk.Pages.funcs(t), R.Fs(deep, w, p), Sa.way.funcs(ws, deep, w, e, dp)) : {C.Fns.times(_, F.Fn(h, u, c0)) == Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat};
     Equal.trans(Nat, C.Fns.times(R.Fs(deep, w, p), F.Fn(h, u, c0)), C.One(M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0))), Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))),
       C.sorted.times(R.Fs(deep, w, p), F.Fn(h, u, c0), Pa.page.sorted(deep, g, b, y, w, p, dp, hp, r)),
       (%Equal.sym(E.One(), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}), Pa.old.find(deep, g, b, w, p, h, u, c0, dp, hp, Pa.right.sound(deep, g, b, y, w, r), Pa.right.whole(deep, g, b, y, w, r))) :
          {C.One(_) == Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat};
        %Equal.sym(Bool, Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), Nat.is_eq(M.Pg(deep, b, F.Fn(h, u, c0)), p), among.one(p, M.Pg(deep, b, F.Fn(h, u, c0)))) :
          {C.One(M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{})) == Pick(_, C.One(St.Fun(g, h, u))) : Nat};
        one.same(M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u))))))

# All pages
# ---------

def tree.tot(d: Nat, +ws: List<&2, Bool>, +n: Nat, +a: Nat, +deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +e: {Pa.Whole.depth(ws, d) == deep : Nat}, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w),
  +gd: R.Good(d, n, a, y, deep, Pa.Down(ws, w))) -> {Tot(d, Pa.Down(ws, w), F.Fn(h, u, c0)) == Pick(Among(d, Pa.Place(ws, d, 0n), M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat}:
  match d:
    case 0n:
      page.tot(ws, n, a, deep, g, b, y, w, h, u, c0, e, dp, r, gd)
    case 1n++f:
      +t = Pa.Down(ws, w)
      +k = C.One(St.Fun(g, h, u))
      +q = M.Pg(deep, b, F.Fn(h, u, c0))
      +pl = Pa.Place(ws, 1n+f, 0n)
      +eh = {(%Equal.sym(Nat, Nat.add(R.Two(f), 0n), R.Two(f), K.add.zero(R.Two(f))) : {Pa.Place(ws, 1n+f, _) == Nat.add(Pa.Place(ws, 1n+f, 0n), R.Two(f)) : Nat}; Pa.place.add(ws, 1n+f, 0n, R.Two(f))) : {Pa.Place(Con{False{}, ws}, f, 0n) == Nat.add(pl, R.Two(f)) : Nat}}
      Equal.trans(Nat, Tot(1n+f, t, F.Fn(h, u, c0)), Nat.add(Tot(f, Lk.Pages.lo(t), F.Fn(h, u, c0)), Tot(f, Lk.Pages.hi(t), F.Fn(h, u, c0))), Pick(Among(1n+f, pl, q), k), node.tot(f, t, F.Fn(h, u, c0), V.node.is(f, n, a, y, deep, t, gd)),
        (%Equal.sym(Nat, Tot(f, Lk.Pages.lo(t), F.Fn(h, u, c0)), Pick(Among(f, pl, q), k), tree.tot(f, Con{True{}, ws}, n, a, deep, g, b, y, w, h, u, c0, e, dp, r, V.node.lo(f, n, a, y, deep, t, gd))) :
           {Nat.add(_, Tot(f, Lk.Pages.hi(t), F.Fn(h, u, c0))) == Pick(Among(1n+f, pl, q), k) : Nat};
         %Equal.sym(Nat, Tot(f, Lk.Pages.hi(t), F.Fn(h, u, c0)), Pick(Among(f, Pa.Place(Con{False{}, ws}, f, 0n), q), k),
           tree.tot(f, Con{False{}, ws}, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), deep, g, b, y, w, h, u, c0, e, dp, r, V.node.hi(f, n, a, y, deep, t, gd))) :
           {Nat.add(Pick(Among(f, pl, q), k), _) == Pick(Among(1n+f, pl, q), k) : Nat};
         %Equal.sym(Nat, Pa.Place(Con{False{}, ws}, f, 0n), Nat.add(pl, R.Two(f)), eh) : {Nat.add(Pick(Among(f, pl, q), k), Pick(Among(f, _, q), k)) == Pick(Among(1n+f, pl, q), k) : Nat};
         Equal.sym(Nat, Pick(Among(1n+f, pl, q), k), Nat.add(Pick(Among(f, pl, q), k), Pick(Among(f, Nat.add(pl, R.Two(f)), q), k)), among.split(f, pl, q, k))))

# FACT: a function of the program is there once, any other one is not there
def total(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w)) -> {Tot(deep, w, F.Fn(h, u, c0)) == C.One(St.Fun(g, h, u)) : Nat}:
  Equal.trans(Nat, Tot(deep, w, F.Fn(h, u, c0)), Pick(Among(deep, 0n, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))), C.One(St.Fun(g, h, u)),
    tree.tot(deep, Nil{}, U32.to_nat(b), 0n, deep, g, b, y, w, h, u, c0, {==}, dp, r, Pa.right.good(deep, g, b, y, w, r)),
    (%Equal.sym(Bool, Nat.is_le(0n, M.Pg(deep, b, F.Fn(h, u, c0))), True{}, K.le.of_zero(M.Pg(deep, b, F.Fn(h, u, c0)))) : {Pick(Bool.and(_, Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), R.Two(deep))), C.One(St.Fun(g, h, u))) == C.One(St.Fun(g, h, u)) : Nat};
     %Equal.sym(Bool, Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), R.Two(deep)), True{}, Hs.page.small(deep, F.X(h, u), b, dp)) : {Pick(Bool.and(True{}, _), C.One(St.Fun(g, h, u))) == C.One(St.Fun(g, h, u)) : Nat};
     {==}))
