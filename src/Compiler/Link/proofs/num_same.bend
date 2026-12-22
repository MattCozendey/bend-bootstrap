# Link: one tree for one program
# ==============================
#
# Two trees that are those of the same homes, with as many pages and the same layout, are
# equal, whatever the steps that made them.

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_moves.bend as M
import ./num_moving.bend as V
import ./num_state.bend as St
import ./num_pages.bend as Pa

def also.one(+f: Lk.Func, +deep: Nat, +g: G.Reg(), +c: U32, +w: Lk.Pages, +p: Nat, h: St.Its(deep, g, c, p, f), hw: St.Whole(g, deep, c, w)) -> S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, w, p), f):
  (_, h1) = h
  (pf, ff) = h1
  %pf : S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, w, _), f)
  Pa.each(g, F.H(f), F.U(f), f, x => Pa.In0(deep, c, w, x), Pa.whole.each(g, deep, c, w, hw), ff)

# the functions of a page are there in the other tree too
def also(fs: F.Fns(), +deep: Nat, +g: G.Reg(), +c: U32, +w: Lk.Pages, +p: Nat, h: S.All(Lk.Func, fs, f => St.Its(deep, g, c, p, f)), +hw: St.Whole(g, deep, c, w)) -> S.All(Lk.Func, fs, f => S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, w, p), f)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, hr) = h
      (also.one(f, deep, g, c, w, p, hf, hw), also(rest, deep, g, c, w, p, hr, hw))

def page.same(+deep: Nat, +g: G.Reg(), +c: U32, +y: Lk.Layout, +w: Lk.Pages, +v: Lk.Pages, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +r: Pa.Right(deep, g, c, y, w), +q: Pa.Right(deep, g, c, y, v)) -> {R.Fs(deep, w, p) == R.Fs(deep, v, p) : F.Fns()}:
  S.ext(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.trans, R.Fs(deep, w, p), R.Fs(deep, v, p), Pa.page.sorted(deep, g, c, y, w, p, dp, hp, r), Pa.page.sorted(deep, g, c, y, v, p, dp, hp, q),
    also(R.Fs(deep, w, p), deep, g, c, v, p, Pa.at.its(deep, g, c, p, R.Fs(deep, w, p), Pa.sound.at(deep, deep, g, c, 0n, w, p, M.few(deep, dp), hp, Pa.right.sound(deep, g, c, y, w, r))), Pa.right.whole(deep, g, c, y, v, q)),
    also(R.Fs(deep, v, p), deep, g, c, w, p, Pa.at.its(deep, g, c, p, R.Fs(deep, v, p), Pa.sound.at(deep, deep, g, c, 0n, v, p, M.few(deep, dp), hp, Pa.right.sound(deep, g, c, y, v, q))), Pa.right.whole(deep, g, c, y, w, r)))

# the functions of a page at the end of a way
def way.funcs(+ws: List<&2, Bool>, +deep: Nat, +w: Lk.Pages, +e: {Pa.Whole.depth(ws, 0n) == deep : Nat}, +dp: Hs.Deep(deep)) -> {Lk.Pages.funcs(Pa.Down(ws, w)) == R.Fs(deep, w, Pa.Place(ws, 0n, 0n)) : F.Fns()}:
  %e : {Lk.Pages.funcs(Pa.Down(ws, w)) == R.Fs(_, w, Pa.Place(ws, 0n, 0n)) : F.Fns()}
  Equal.sym(F.Fns(), R.Fs(Pa.Whole.depth(ws, 0n), w, Pa.Place(ws, 0n, 0n)), Lk.Pages.funcs(Pa.Down(ws, w)),
    Equal.cong(Lk.Pages, F.Fns(), t => Lk.Pages.funcs(t), R.Leaf(Pa.Whole.depth(ws, 0n), w, Pa.Place(ws, 0n, 0n)), Pa.Down(ws, w),
      Pa.way.leaf(ws, 0n, w, 0n, (%Equal.sym(Nat, Pa.Whole.depth(ws, 0n), deep, e) : {Nat.is_le(_, 32n) == True{} : Bool}; M.few(deep, dp)), {==})))

def way.lt(+ws: List<&2, Bool>, +deep: Nat, +e: {Pa.Whole.depth(ws, 0n) == deep : Nat}) -> {Nat.is_lt(Pa.Place(ws, 0n, 0n), R.Two(deep)) == True{} : Bool}:
  %e : {Nat.is_lt(Pa.Place(ws, 0n, 0n), R.Two(_)) == True{} : Bool}
  Pa.place.lt(ws, 0n, 0n, {==})

def node.same(+t: Lk.Pages, +u: Lk.Pages, et: {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}, eu: {u == Lk.Pages.pair(Lk.Pages.lo(u), Lk.Pages.hi(u)) : Lk.Pages}, l: {Lk.Pages.lo(t) == Lk.Pages.lo(u) : Lk.Pages}, h: {Lk.Pages.hi(t) == Lk.Pages.hi(u) : Lk.Pages}) -> {t == u : Lk.Pages}:
  Equal.trans(Lk.Pages, t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), u, et,
    Equal.trans(Lk.Pages, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), Lk.Pages.pair(Lk.Pages.lo(u), Lk.Pages.hi(u)), u,
      (%l : {Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) == Lk.Pages.pair(_, Lk.Pages.hi(u)) : Lk.Pages}; %h : {Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) == Lk.Pages.pair(Lk.Pages.lo(t), _) : Lk.Pages}; {==}),
      Equal.sym(Lk.Pages, u, Lk.Pages.pair(Lk.Pages.lo(u), Lk.Pages.hi(u)), eu)))

def tree.same(d: Nat, +ws: List<&2, Bool>, +n: Nat, +a: Nat, +deep: Nat, +g: G.Reg(), +c: U32, +y: Lk.Layout, +w: Lk.Pages, +v: Lk.Pages, +e: {Pa.Whole.depth(ws, d) == deep : Nat}, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, c, y, w), +q: Pa.Right(deep, g, c, y, v),
  +gw: R.Good(d, n, a, y, deep, Pa.Down(ws, w)), +gv: R.Good(d, n, a, y, deep, Pa.Down(ws, v))) -> {Pa.Down(ws, w) == Pa.Down(ws, v) : Lk.Pages}:
  match d:
    case 0n:
      +ew = {gw : {Pa.Down(ws, w) == Lk.Pages.leaf(n, Lk.Pages.funcs(Pa.Down(ws, w)), U32.from_nat(a), y, deep) : Lk.Pages}}
      +ev = {gv : {Pa.Down(ws, v) == Lk.Pages.leaf(n, Lk.Pages.funcs(Pa.Down(ws, v)), U32.from_nat(a), y, deep) : Lk.Pages}}
      +p = Pa.Place(ws, 0n, 0n)
      +fe = Equal.trans(F.Fns(), Lk.Pages.funcs(Pa.Down(ws, w)), R.Fs(deep, w, p), Lk.Pages.funcs(Pa.Down(ws, v)), way.funcs(ws, deep, w, e, dp),
              Equal.trans(F.Fns(), R.Fs(deep, w, p), R.Fs(deep, v, p), Lk.Pages.funcs(Pa.Down(ws, v)), page.same(deep, g, c, y, w, v, p, dp, way.lt(ws, deep, e), r, q),
                Equal.sym(F.Fns(), Lk.Pages.funcs(Pa.Down(ws, v)), R.Fs(deep, v, p), way.funcs(ws, deep, v, e, dp))))
      Equal.trans(Lk.Pages, Pa.Down(ws, w), Lk.Pages.leaf(n, Lk.Pages.funcs(Pa.Down(ws, w)), U32.from_nat(a), y, deep), Pa.Down(ws, v), ew,
        Equal.trans(Lk.Pages, Lk.Pages.leaf(n, Lk.Pages.funcs(Pa.Down(ws, w)), U32.from_nat(a), y, deep), Lk.Pages.leaf(n, Lk.Pages.funcs(Pa.Down(ws, v)), U32.from_nat(a), y, deep), Pa.Down(ws, v),
          Equal.cong(F.Fns(), Lk.Pages, fs => Lk.Pages.leaf(n, fs, U32.from_nat(a), y, deep), Lk.Pages.funcs(Pa.Down(ws, w)), Lk.Pages.funcs(Pa.Down(ws, v)), fe),
          Equal.sym(Lk.Pages, Pa.Down(ws, v), Lk.Pages.leaf(n, Lk.Pages.funcs(Pa.Down(ws, v)), U32.from_nat(a), y, deep), ev)))
    case 1n++f:
      node.same(Pa.Down(ws, w), Pa.Down(ws, v), V.node.is(f, n, a, y, deep, Pa.Down(ws, w), gw), V.node.is(f, n, a, y, deep, Pa.Down(ws, v), gv),
        tree.same(f, Con{True{}, ws}, n, a, deep, g, c, y, w, v, e, dp, r, q, V.node.lo(f, n, a, y, deep, Pa.Down(ws, w), gw), V.node.lo(f, n, a, y, deep, Pa.Down(ws, v), gv)),
        tree.same(f, Con{False{}, ws}, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), deep, g, c, y, w, v, e, dp, r, q, V.node.hi(f, n, a, y, deep, Pa.Down(ws, w), gw), V.node.hi(f, n, a, y, deep, Pa.Down(ws, v), gv)))

# FACT: a program has one tree of pages
def right.same(+deep: Nat, +g: G.Reg(), +c: U32, +y: Lk.Layout, +w: Lk.Pages, +v: Lk.Pages, +dp: Hs.Deep(deep), +r: Pa.Right(deep, g, c, y, w), +q: Pa.Right(deep, g, c, y, v)) -> {w == v : Lk.Pages}:
  tree.same(deep, Nil{}, U32.to_nat(c), 0n, deep, g, c, y, w, v, {==}, dp, r, q, Pa.right.good(deep, g, c, y, w, r), Pa.right.good(deep, g, c, y, v, q))
