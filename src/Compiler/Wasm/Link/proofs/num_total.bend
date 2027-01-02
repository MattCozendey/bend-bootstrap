# Link: each function of a program has one place
# ==============================================
#
# The function u of the home h is in one slot of the pages, or it is without a place, once;
# and it is nowhere when the program does not have it (total).

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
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
import ../../../../Shared/proofs/split.bend as By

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

# All pages
# ---------

def tree.tot(d: Nat, +ws: List<&2, Bool>, +n: Nat, +a: Nat, +deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +e: {Pa.Whole.depth(ws, d) == deep : Nat}, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w),
  +gd: R.Good(d, n, a, y, deep, Pa.Down(ws, w))) -> {Tot(d, Pa.Down(ws, w), F.Fn(h, u, c0)) == Pick(Among(d, Pa.Place(ws, d, 0n), M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat}:
  match d:
    case 0n:
      +t2 = Pa.Down(ws, w)
      +z = F.Fn(h, u, c0)
      +p = Pa.Place(ws, 0n, 0n)
      +hp = Sa.way.lt(ws, deep, e)
      +f0 = {(%Equal.sym(Lk.Pages, t2, Lk.Pages.leaf(n, Lk.Pages.funcs(t2), U32.from_nat(a), y, deep), gd) : {Tot(0n, _, F.Fn(h, u, c0)) == C.Fns.times(Lk.Pages.funcs(_), F.Fn(h, u, c0)) : Nat}; leaf.tot(n, Lk.Pages.funcs(t2), U32.from_nat(a), y, deep, F.Fn(h, u, c0))) : {Tot(0n, t2, F.Fn(h, u, c0)) == C.Fns.times(Lk.Pages.funcs(t2), F.Fn(h, u, c0)) : Nat}}
      Equal.trans(Nat, Tot(0n, t2, F.Fn(h, u, c0)), C.Fns.times(Lk.Pages.funcs(t2), F.Fn(h, u, c0)), Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))), f0, (%Equal.sym(F.Fns(), Lk.Pages.funcs(t2), R.Fs(deep, w, p), Sa.way.funcs(ws, deep, w, e, dp)) : {C.Fns.times(_, F.Fn(h, u, c0)) == Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat}; Equal.trans(Nat, C.Fns.times(R.Fs(deep, w, p), F.Fn(h, u, c0)), C.One(M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0))), Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))), C.sorted.times(R.Fs(deep, w, p), F.Fn(h, u, c0), Pa.page.sorted(deep, g, b, y, w, p, dp, hp, r)), (%Equal.sym(E.One(), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}), Pa.old.find(deep, g, b, w, p, h, u, c0, dp, hp, Pa.right.sound(deep, g, b, y, w, r), Pa.right.whole(deep, g, b, y, w, r))) : {C.One(_) == Pick(Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat}; %Equal.sym(Bool, Among(0n, p, M.Pg(deep, b, F.Fn(h, u, c0))), Nat.is_eq(M.Pg(deep, b, F.Fn(h, u, c0)), p), (%Equal.sym(Nat, Nat.add(p, 1n), 1n+p, Equal.trans(Nat, Nat.add(p, 1n), 1n+Nat.add(p, 0n), 1n+p, K.add.succ(p, 0n), Equal.cong(Nat, Nat, n2 => 1n+n2, Nat.add(p, 0n), p, K.add.zero(p)))) : {Bool.and(Nat.is_le(p, M.Pg(deep, b, F.Fn(h, u, c0))), Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), _)) == Nat.is_eq(M.Pg(deep, b, F.Fn(h, u, c0)), p) : Bool}; cmp.one(M.Pg(deep, b, F.Fn(h, u, c0)), p))) : {C.One(M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{})) == Pick(_, C.One(St.Fun(g, h, u))) : Nat}; By.bool(M.At(deep, b, p, F.Fn(h, u, c0)), b2 => {C.One(M.Same(Lk.Func, b2, St.Fun(g, h, u), None{})) == Pick(b2, C.One(St.Fun(g, h, u))) : Nat}, {==}, {==})))))
    case 1n++f:
      +t = Pa.Down(ws, w)
      +k = C.One(St.Fun(g, h, u))
      +q = M.Pg(deep, b, F.Fn(h, u, c0))
      +pl = Pa.Place(ws, 1n+f, 0n)
      +eh = {(%Equal.sym(Nat, Nat.add(R.Two(f), 0n), R.Two(f), K.add.zero(R.Two(f))) : {Pa.Place(ws, 1n+f, _) == Nat.add(Pa.Place(ws, 1n+f, 0n), R.Two(f)) : Nat}; Pa.place.add(ws, 1n+f, 0n, R.Two(f))) : {Pa.Place(Con{False{}, ws}, f, 0n) == Nat.add(pl, R.Two(f)) : Nat}}
      Equal.trans(Nat, Tot(1n+f, t, F.Fn(h, u, c0)), Nat.add(Tot(f, Lk.Pages.lo(t), F.Fn(h, u, c0)), Tot(f, Lk.Pages.hi(t), F.Fn(h, u, c0))), Pick(Among(1n+f, pl, q), k), (+l2 = Lk.Pages.lo(t); +h2 = Lk.Pages.hi(t); %Equal.sym(F.Fns(), Ti.Plain(t), Ti.Then(Ti.Plain(l2), Ti.Plain(h2)), Ti.plain.node(t, V.node.is(f, n, a, y, deep, t, gd))) : {Nat.add(Nat.add(W.TTimes(f, l2, F.Fn(h, u, c0)), W.TTimes(f, h2, F.Fn(h, u, c0))), C.Fns.times(_, F.Fn(h, u, c0))) == Nat.add(Tot(f, l2, F.Fn(h, u, c0)), Tot(f, h2, F.Fn(h, u, c0))) : Nat}; %Equal.sym(Nat, C.Fns.times(Ti.Then(Ti.Plain(l2), Ti.Plain(h2)), F.Fn(h, u, c0)), Nat.add(C.Fns.times(Ti.Plain(l2), F.Fn(h, u, c0)), C.Fns.times(Ti.Plain(h2), F.Fn(h, u, c0))), then.times(Ti.Plain(l2), Ti.Plain(h2), F.Fn(h, u, c0))) : {Nat.add(Nat.add(W.TTimes(f, l2, F.Fn(h, u, c0)), W.TTimes(f, h2, F.Fn(h, u, c0))), _) == Nat.add(Tot(f, l2, F.Fn(h, u, c0)), Tot(f, h2, F.Fn(h, u, c0))) : Nat}; four(W.TTimes(f, l2, F.Fn(h, u, c0)), W.TTimes(f, h2, F.Fn(h, u, c0)), C.Fns.times(Ti.Plain(l2), F.Fn(h, u, c0)), C.Fns.times(Ti.Plain(h2), F.Fn(h, u, c0)))),
        (%Equal.sym(Nat, Tot(f, Lk.Pages.lo(t), F.Fn(h, u, c0)), Pick(Among(f, pl, q), k), tree.tot(f, Con{True{}, ws}, n, a, deep, g, b, y, w, h, u, c0, e, dp, r, V.node.lo(f, n, a, y, deep, t, gd))) :
           {Nat.add(_, Tot(f, Lk.Pages.hi(t), F.Fn(h, u, c0))) == Pick(Among(1n+f, pl, q), k) : Nat};
         %Equal.sym(Nat, Tot(f, Lk.Pages.hi(t), F.Fn(h, u, c0)), Pick(Among(f, Pa.Place(Con{False{}, ws}, f, 0n), q), k),
           tree.tot(f, Con{False{}, ws}, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), deep, g, b, y, w, h, u, c0, e, dp, r, V.node.hi(f, n, a, y, deep, t, gd))) :
           {Nat.add(Pick(Among(f, pl, q), k), _) == Pick(Among(1n+f, pl, q), k) : Nat};
         %Equal.sym(Nat, Pa.Place(Con{False{}, ws}, f, 0n), Nat.add(pl, R.Two(f)), eh) : {Nat.add(Pick(Among(f, pl, q), k), Pick(Among(f, _, q), k)) == Pick(Among(1n+f, pl, q), k) : Nat};
         Equal.sym(Nat, Pick(Among(1n+f, pl, q), k), Nat.add(Pick(Among(f, pl, q), k), Pick(Among(f, Nat.add(pl, R.Two(f)), q), k)), (%Equal.sym(Nat, R.Two(1n+f), Nat.add(R.Two(f), R.Two(f)), R.two.step(f)) : {Pick(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, Nat.add(pl, _))), k) == Nat.add(Pick(Among(f, pl, q), k), Pick(Among(f, Nat.add(pl, R.Two(f)), q), k)) : Nat}; %K.add.assoc(pl, R.Two(f), R.Two(f)) : {Pick(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, _)), k) == Nat.add(Pick(Among(f, pl, q), k), Pick(Among(f, Nat.add(pl, R.Two(f)), q), k)) : Nat}; By.bool.of(Nat.is_lt(q, Nat.add(pl, R.Two(f))), l => {Pick(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, Nat.add(Nat.add(pl, R.Two(f)), R.Two(f)))), k) == Nat.add(Pick(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, Nat.add(pl, R.Two(f)))), k), Pick(Bool.and(Nat.is_le(Nat.add(pl, R.Two(f)), q), Nat.is_lt(q, Nat.add(Nat.add(pl, R.Two(f)), R.Two(f)))), k)) : Nat}, +el => (+m = Nat.add(pl, R.Two(f)); %Equal.sym(Bool, Nat.is_lt(q, Nat.add(m, R.Two(f))), True{}, K.lt.le.lt(q, m, Nat.add(m, R.Two(f)), el, K.le.add(m, R.Two(f)))) : {Pick(Bool.and(Nat.is_le(pl, q), _), k) == Nat.add(Pick(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, m)), k), Pick(Bool.and(Nat.is_le(m, q), _), k)) : Nat}; %Equal.sym(Bool, Nat.is_lt(q, m), True{}, el) : {Pick(Bool.and(Nat.is_le(pl, q), True{}), k) == Nat.add(Pick(Bool.and(Nat.is_le(pl, q), _), k), Pick(Bool.and(Nat.is_le(m, q), True{}), k)) : Nat}; %Equal.sym(Bool, Nat.is_le(m, q), False{}, not.le(q, m, el)) : {Pick(Bool.and(Nat.is_le(pl, q), True{}), k) == Nat.add(Pick(Bool.and(Nat.is_le(pl, q), True{}), k), Pick(Bool.and(_, True{}), k)) : Nat}; Equal.sym(Nat, Nat.add(Pick(Bool.and(Nat.is_le(pl, q), True{}), k), 0n), Pick(Bool.and(Nat.is_le(pl, q), True{}), k), K.add.zero(Pick(Bool.and(Nat.is_le(pl, q), True{}), k)))), +el => (+m = Nat.add(pl, R.Two(f)); +mp = K.lt.not(q, m, el); %Equal.sym(Bool, Nat.is_lt(q, m), False{}, el) : {Pick(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, Nat.add(m, R.Two(f)))), k) == Nat.add(Pick(Bool.and(Nat.is_le(pl, q), _), k), Pick(Bool.and(Nat.is_le(m, q), Nat.is_lt(q, Nat.add(m, R.Two(f)))), k)) : Nat}; %Equal.sym(Bool, Nat.is_le(m, q), True{}, mp) : {Pick(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, Nat.add(m, R.Two(f)))), k) == Nat.add(Pick(Bool.and(Nat.is_le(pl, q), False{}), k), Pick(Bool.and(_, Nat.is_lt(q, Nat.add(m, R.Two(f)))), k)) : Nat}; %Equal.sym(Bool, Nat.is_le(pl, q), True{}, K.le.trans(pl, m, q, K.le.add(pl, R.Two(f)), mp)) : {Pick(Bool.and(_, Nat.is_lt(q, Nat.add(m, R.Two(f)))), k) == Nat.add(Pick(Bool.and(_, False{}), k), Pick(Bool.and(True{}, Nat.is_lt(q, Nat.add(m, R.Two(f)))), k)) : Nat}; {==}))))))

# FACT: a function of the program is there once, any other one is not there
def total(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w)) -> {Tot(deep, w, F.Fn(h, u, c0)) == C.One(St.Fun(g, h, u)) : Nat}:
  Equal.trans(Nat, Tot(deep, w, F.Fn(h, u, c0)), Pick(Among(deep, 0n, M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))), C.One(St.Fun(g, h, u)),
    tree.tot(deep, Nil{}, U32.to_nat(b), 0n, deep, g, b, y, w, h, u, c0, {==}, dp, r, Pa.right.good(deep, g, b, y, w, r)),
    (%Equal.sym(Bool, Nat.is_le(0n, M.Pg(deep, b, F.Fn(h, u, c0))), True{}, K.le.of_zero(M.Pg(deep, b, F.Fn(h, u, c0)))) : {Pick(Bool.and(_, Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), R.Two(deep))), C.One(St.Fun(g, h, u))) == C.One(St.Fun(g, h, u)) : Nat};
     %Equal.sym(Bool, Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), R.Two(deep)), True{}, Hs.page.small(deep, F.X(h, u), b, dp)) : {Pick(Bool.and(True{}, _), C.One(St.Fun(g, h, u))) == C.One(St.Fun(g, h, u)) : Nat};
     {==}))
