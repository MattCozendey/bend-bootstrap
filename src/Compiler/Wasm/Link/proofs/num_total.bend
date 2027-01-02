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
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/lin.bend as L
import ./terms.bend as Te

# Places
# ------

# whether the page p is one of the 2^d from a on
def Among(+d: Nat, +a: Nat, +p: Nat) -> Bool:
  Bool.and(Nat.is_le(a, p), Nat.is_lt(p, Nat.add(a, R.Two(d))))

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

# One page
# --------

def Tot(d: Nat, +t: Lk.Pages, +z: Lk.Func) -> Nat:
  Nat.add(W.TTimes(d, t, z), C.Fns.times(Ti.Plain(t), z))

def leaf.tot(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func) -> {Tot(0n, Lk.Pages.leaf(n, fs, a, y, deep), z) == C.Fns.times(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), z) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      -t1 = Lk.Page.of(fs, Lk.Layout.places(y))
      %Equal.sym(F.Fns(), Lk.Page.funcs(t1), fs, R.of.funcs(fs, Lk.Layout.places(y))) : {Nat.add(C.Slots.times(Lk.Page.slots(t1), z), C.Fns.times(Lk.Page.over(t1), z)) == C.Fns.times(_, z) : Nat}
      C.page.once(fs, Lk.Layout.places(y), z)

def then.times(xs: F.Fns(), +ys: F.Fns(), +z: Lk.Func) -> {C.Fns.times(Ti.Then(xs, ys), z) == Nat.add(C.Fns.times(xs, z), C.Fns.times(ys, z)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      -t2 = Nat.add(C.Fns.times(rest, z), C.Fns.times(ys, z))
      -t1 = Nat.add(Sd.Nat.inc_if(Cmp.is_eq(Lk.Func.cmp(z, x)), C.Fns.times(rest, z)), C.Fns.times(ys, z))
      %Equal.sym(Nat, C.Fns.times(Ti.Then(rest, ys), z), t2, then.times(rest, ys, z)) : {Sd.Nat.inc_if(Cmp.is_eq(Lk.Func.cmp(z, x)), _) == t1 : Nat}
      Equal.sym(Nat, t1, Sd.Nat.inc_if(Cmp.is_eq(Lk.Func.cmp(z, x)), t2), C.hit.add(Cmp.is_eq(Lk.Func.cmp(z, x)), C.Fns.times(rest, z), C.Fns.times(ys, z)))

# All pages
# ---------

def tree.tot(d: Nat, +ws: List<&2, Bool>, +n: Nat, +a: Nat, +deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +e: {Pa.Whole.depth(ws, d) == deep : Nat}, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, b, y, w),
  +gd: R.Good(d, n, a, y, deep, Pa.Down(ws, w))) -> {Tot(d, Pa.Down(ws, w), F.Fn(h, u, c0)) == Sd.Nat.only_if(Among(d, Pa.Place(ws, d, 0n), M.Pg(deep, b, F.Fn(h, u, c0))), C.One(St.Fun(g, h, u))) : Nat}:
  match d:
    case 0n:
      -t4 = St.Fun(g, h, u)
      +t1 = F.Fn(h, u, c0)
      +t2 = Pa.Down(ws, w)
      +t6 = Lk.Pages.funcs(t2)
      +z = t1
      +p = Pa.Place(ws, 0n, 0n)
      -t7 = M.Same(Lk.Func, M.At(deep, b, p, t1), t4, None{})
      +t5 = R.Fs(deep, w, p)
      -t3 = Among(0n, p, M.Pg(deep, b, t1))
      +hp = Sa.way.lt(ws, deep, e)
      +f0 = {(%Equal.sym(Lk.Pages, t2, Te.leaf.funcs(n, t2, a, y, deep), gd) : {Tot(0n, _, t1) == C.Fns.times(Lk.Pages.funcs(_), t1) : Nat}; leaf.tot(n, t6, U32.from_nat(a), y, deep, t1)) : {Tot(0n, t2, t1) == C.Fns.times(t6, t1) : Nat}}
      Equal.trans(Nat, Tot(0n, t2, t1), C.Fns.times(t6, t1), Sd.Nat.only_if(t3, C.One(t4)), f0, (%Equal.sym(F.Fns(), t6, t5, Sa.way.funcs(ws, deep, w, e, dp)) : {C.Fns.times(_, t1) == Sd.Nat.only_if(t3, C.One(t4)) : Nat}; Equal.trans(Nat, C.Fns.times(t5, t1), C.One(M.Fs.find(t5, t1)), Sd.Nat.only_if(t3, C.One(t4)), C.sorted.times(t5, t1, Pa.page.sorted(deep, g, b, y, w, p, dp, hp, r)), (%Equal.sym(E.One(), M.Fs.find(t5, t1), t7, Pa.old.find(deep, g, b, w, p, h, u, c0, dp, hp, Pa.right.sound(deep, g, b, y, w, r), Pa.right.whole(deep, g, b, y, w, r))) : {C.One(_) == Sd.Nat.only_if(t3, C.One(t4)) : Nat}; %Equal.sym(Bool, t3, Nat.is_eq(M.Pg(deep, b, t1), p), (%Equal.sym(Nat, Nat.add(p, 1n), 1n+p, (%K.add.zero(p) : {Nat.add(p, 1n) == 1n+_ : Nat}; K.add.succ(p, 0n))) : {Bool.and(Nat.is_le(p, M.Pg(deep, b, t1)), Nat.is_lt(M.Pg(deep, b, t1), _)) == Nat.is_eq(M.Pg(deep, b, t1), p) : Bool}; cmp.one(M.Pg(deep, b, t1), p))) : {C.One(t7) == Sd.Nat.only_if(_, C.One(t4)) : Nat}; By.bool(M.At(deep, b, p, t1), b2 => {C.One(M.Same(Lk.Func, b2, t4, None{})) == Sd.Nat.only_if(b2, C.One(t4)) : Nat}, {==}, {==})))))
    case 1n++f:
      +t8 = F.Fn(h, u, c0)
      +t = Pa.Down(ws, w)
      +k = C.One(St.Fun(g, h, u))
      +q = M.Pg(deep, b, t8)
      +pl = Pa.Place(ws, 1n+f, 0n)
      -t14 = Among(f, pl, q)
      -t12 = Nat.is_lt(q, Nat.add(Nat.add(pl, R.Two(f)), R.Two(f)))
      -t11 = Among(1n+f, pl, q)
      -t9 = Nat.add(Sd.Nat.only_if(t14, k), Sd.Nat.only_if(Among(f, Nat.add(pl, R.Two(f)), q), k))
      +eh = {(%Equal.sym(Nat, Nat.add(R.Two(f), 0n), R.Two(f), K.add.zero(R.Two(f))) : {Pa.Place(ws, 1n+f, _) == Nat.add(Pa.Place(ws, 1n+f, 0n), R.Two(f)) : Nat}; Pa.place.add(ws, 1n+f, 0n, R.Two(f))) : {Pa.Place(Con{False{}, ws}, f, 0n) == Nat.add(pl, R.Two(f)) : Nat}}
      Equal.trans(Nat, Tot(1n+f, t, t8), Nat.add(Tot(f, Lk.Pages.lo(t), t8), Tot(f, Lk.Pages.hi(t), t8)), Sd.Nat.only_if(t11, k), (+l2 = Lk.Pages.lo(t); +h2 = Lk.Pages.hi(t); -t13 = Nat.add(W.TTimes(f, l2, t8), W.TTimes(f, h2, t8)); %Equal.sym(F.Fns(), Ti.Plain(t), Ti.Then(Ti.Plain(l2), Ti.Plain(h2)), Ti.plain.node(t, V.node.is(f, n, a, y, deep, t, gd))) : {Nat.add(t13, C.Fns.times(_, t8)) == Nat.add(Tot(f, l2, t8), Tot(f, h2, t8)) : Nat}; %Equal.sym(Nat, C.Fns.times(Ti.Then(Ti.Plain(l2), Ti.Plain(h2)), t8), Nat.add(C.Fns.times(Ti.Plain(l2), t8), C.Fns.times(Ti.Plain(h2), t8)), then.times(Ti.Plain(l2), Ti.Plain(h2), t8)) : {Nat.add(t13, _) == Nat.add(Tot(f, l2, t8), Tot(f, h2, t8)) : Nat}; L.four(W.TTimes(f, l2, t8), W.TTimes(f, h2, t8), C.Fns.times(Ti.Plain(l2), t8), C.Fns.times(Ti.Plain(h2), t8))),
        (%Equal.sym(Nat, Tot(f, Lk.Pages.lo(t), t8), Sd.Nat.only_if(t14, k), tree.tot(f, Con{True{}, ws}, n, a, deep, g, b, y, w, h, u, c0, e, dp, r, V.node.lo(f, n, a, y, deep, t, gd))) :
           {Nat.add(_, Tot(f, Lk.Pages.hi(t), t8)) == Sd.Nat.only_if(t11, k) : Nat};
         %Equal.sym(Nat, Tot(f, Lk.Pages.hi(t), t8), Sd.Nat.only_if(Among(f, Pa.Place(Con{False{}, ws}, f, 0n), q), k),
           tree.tot(f, Con{False{}, ws}, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), deep, g, b, y, w, h, u, c0, e, dp, r, V.node.hi(f, n, a, y, deep, t, gd))) :
           {Nat.add(Sd.Nat.only_if(t14, k), _) == Sd.Nat.only_if(t11, k) : Nat};
         %Equal.sym(Nat, Pa.Place(Con{False{}, ws}, f, 0n), Nat.add(pl, R.Two(f)), eh) : {Nat.add(Sd.Nat.only_if(t14, k), Sd.Nat.only_if(Among(f, _, q), k)) == Sd.Nat.only_if(t11, k) : Nat};
         Equal.sym(Nat, Sd.Nat.only_if(t11, k), t9, (%Equal.sym(Nat, R.Two(1n+f), Nat.add(R.Two(f), R.Two(f)), R.two.step(f)) : {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, Nat.add(pl, _))), k) == t9 : Nat}; %K.add.assoc(pl, R.Two(f), R.Two(f)) : {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, _)), k) == t9 : Nat}; By.bool.of(Nat.is_lt(q, Nat.add(pl, R.Two(f))), l => {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), t12), k) == Nat.add(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, Nat.add(pl, R.Two(f)))), k), Sd.Nat.only_if(Bool.and(Nat.is_le(Nat.add(pl, R.Two(f)), q), t12), k)) : Nat}, +el => (+m = Nat.add(pl, R.Two(f)); %Equal.sym(Bool, Nat.is_lt(q, Nat.add(m, R.Two(f))), True{}, K.lt.le.lt(q, m, Nat.add(m, R.Two(f)), el, K.le.add(m, R.Two(f)))) : {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), _), k) == Nat.add(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), Nat.is_lt(q, m)), k), Sd.Nat.only_if(Bool.and(Nat.is_le(m, q), _), k)) : Nat}; %Equal.sym(Bool, Nat.is_lt(q, m), True{}, el) : {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), True{}), k) == Nat.add(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), _), k), Sd.Nat.only_if(Bool.and(Nat.is_le(m, q), True{}), k)) : Nat}; %Equal.sym(Bool, Nat.is_le(m, q), False{}, K.lt.not.le(q, m, el)) : {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), True{}), k) == Nat.add(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), True{}), k), Sd.Nat.only_if(Bool.and(_, True{}), k)) : Nat}; Equal.sym(Nat, Nat.add(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), True{}), k), 0n), Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), True{}), k), K.add.zero(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), True{}), k)))), +el => (+m = Nat.add(pl, R.Two(f)); -t10 = Nat.is_lt(q, Nat.add(m, R.Two(f))); +mp = K.lt.not(q, m, el); %Equal.sym(Bool, Nat.is_lt(q, m), False{}, el) : {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), t10), k) == Nat.add(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), _), k), Sd.Nat.only_if(Bool.and(Nat.is_le(m, q), t10), k)) : Nat}; %Equal.sym(Bool, Nat.is_le(m, q), True{}, mp) : {Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), t10), k) == Nat.add(Sd.Nat.only_if(Bool.and(Nat.is_le(pl, q), False{}), k), Sd.Nat.only_if(Bool.and(_, t10), k)) : Nat}; %Equal.sym(Bool, Nat.is_le(pl, q), True{}, K.le.trans(pl, m, q, K.le.add(pl, R.Two(f)), mp)) : {Sd.Nat.only_if(Bool.and(_, t10), k) == Nat.add(Sd.Nat.only_if(Bool.and(_, False{}), k), Sd.Nat.only_if(Bool.and(True{}, t10), k)) : Nat}; {==}))))))
