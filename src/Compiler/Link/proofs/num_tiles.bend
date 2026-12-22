# Link: the pages of a tree as parts
# ==================================
#
# A good tree (num_tree) has the first n pages, and each one has 2^w numbers. As parts they
# follow each other without a gap. t: a tree of the depth d whose first page is a; r: the
# parts after it.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/access.bend as A
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_nat.bend as T
import ./num_sorted.bend as S
import ./num_tree.bend as R
import ./num_cells.bend as C
import ./num_slots.bend as L
import ./num_parts.bend as P
import ./num_long.bend as Lo

# The first n of 2^d
# ------------------

def min.split(z: Nat, n: Nat, +w: Nat) -> {Nat.min(n, Nat.add(z, w)) == Nat.add(Nat.min(n, z), Nat.min(Nat.sub(n, z), w)) : Nat}:
  match z n:
    case 0n +m:
      %Equal.sym(Nat, Nat.min(m, 0n), 0n, T.min.zero(m)) : {Nat.min(m, w) == Nat.add(_, Nat.min(Nat.sub(m, 0n), w)) : Nat}
      %Equal.sym(Nat, Nat.sub(m, 0n), m, K.sub.zero(m)) : {Nat.min(m, w) == Nat.min(_, w) : Nat}
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+y 1n+m:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(m, Nat.add(y, w)), Nat.add(Nat.min(m, y), Nat.min(Nat.sub(m, y), w)), min.split(y, m, w))

def min.ge(z: Nat, n: Nat, h: {Nat.is_le(z, n) == True{} : Bool}) -> {Nat.min(n, z) == z : Nat}:
  match z n:
    case 0n +m:
      T.min.zero(m)
    case 1n+y 0n:
      K.ff({0n == 1n+y : Nat}, h)
    case 1n+y 1n+m:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.min(m, y), y, min.ge(y, m, h))

def sub.no(z: Nat, n: Nat, h: {Nat.is_le(z, n) == False{} : Bool}) -> {Nat.sub(n, z) == 0n : Nat}:
  match z n:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      K.ft({Nat.sub(1n+m, 0n) == 0n : Nat}, h)
    case 1n+_ 0n:
      {==}
    case 1n+y 1n+m:
      sub.no(y, m, h)

# how many of the first n pages are in a tree of the depth d
def Num(d: Nat, n: Nat) -> Nat:
  Nat.min(n, R.Two(d))

def num.split(+e: Nat, +n: Nat) -> {Num(1n+e, n) == Nat.add(Num(e, n), Num(e, Nat.sub(n, R.Two(e)))) : Nat}:
  %Equal.sym(Nat, R.Two(1n+e), Nat.add(R.Two(e), R.Two(e)), R.two.step(e)) : {Nat.min(n, _) == Nat.add(Num(e, n), Num(e, Nat.sub(n, R.Two(e)))) : Nat}
  min.split(R.Two(e), n, R.Two(e))

# Empty trees
# -----------

def zero.parts(d: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), g: R.Good(d, 0n, a, y, deep, t)) -> {P.Of(d, t, a, y, r) == r : P.Ps()}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.none{}, g) : {P.Of(0n, _, a, y, r) == r : P.Ps()}
      {==}
    case 1n++e:
      (h, k) = g
      (gl, gh) = k
      Equal.trans(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, Lk.Pages.lo(t), a, y, P.Of(e, Lk.Pages.hi(t), Nat.add(a, R.Two(e)), y, r)), r, P.node.parts(e, 0n, a, y, deep, t, r, h),
        (%Equal.sym(P.Ps(), P.Of(e, Lk.Pages.hi(t), Nat.add(a, R.Two(e)), y, r), r, zero.parts(e, Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), r, gh)) : {P.Of(e, Lk.Pages.lo(t), a, y, _) == r : P.Ps()};
         zero.parts(e, a, y, deep, Lk.Pages.lo(t), r, gl)))

# One after the other
# -------------------

def chain.leaf(n: Nat, +fs: R.Fns(), +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +r: P.Ps(), h: P.Chain(r, P.At(r0, w, Nat.add(a, Num(0n, n))))) -> P.Chain(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), P.Lay(r0, w), deep), a, P.Lay(r0, w), r), P.At(r0, w, a)):
  match n:
    case 0n:
      (%K.add.zero(a) : P.Chain(r, P.At(r0, w, _)); h)
    case 1n++m:
      (P.lay.at(r0, w, a),
        (%Equal.sym(Nat, L.Len(Lk.Page.slots(Lk.Page.of(fs, w))), R.Two(w), C.page.len(fs, w)) : P.Chain(r, Nat.add(P.At(r0, w, a), _));
         (%P.at.more(r0, w, a, 1n) : P.Chain(r, _); (%T.min.zero(m) : P.Chain(r, P.At(r0, w, Nat.add(a, 1n+_))); h))))

def chain.no(+e: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +u: Lk.Pages, +r: P.Ps(), +z: {Nat.sub(n, R.Two(e)) == 0n : Nat}, g: R.Good(e, Nat.sub(n, R.Two(e)), Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, u), h: P.Chain(r, P.At(r0, w, Nat.add(a, Num(1n+e, n))))) ->
  P.Chain(P.Of(e, u, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), P.At(r0, w, Nat.add(a, Num(e, n)))):
  %Equal.sym(P.Ps(), P.Of(e, u, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), r, zero.parts(e, Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, u, r, (%z : R.Good(e, _, Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, u); g))) : P.Chain(_, P.At(r0, w, Nat.add(a, Num(e, n))))
  %K.add.zero(Num(e, n)) : P.Chain(r, P.At(r0, w, Nat.add(a, _)))
  %z : P.Chain(r, P.At(r0, w, Nat.add(a, Nat.add(Num(e, n), Num(e, _)))))
  %num.split(e, n) : P.Chain(r, P.At(r0, w, Nat.add(a, _)))
  h

def chain.if(b: Bool, +e: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +u: Lk.Pages, +r: P.Ps(), +eb: {Nat.is_le(R.Two(e), n) == b : Bool}, g: R.Good(e, Nat.sub(n, R.Two(e)), Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, u),
  h: P.Chain(r, P.At(r0, w, Nat.add(a, Num(1n+e, n)))), ih: P.Chain(r, P.At(r0, w, Nat.add(Nat.add(a, R.Two(e)), Num(e, Nat.sub(n, R.Two(e)))))) -> P.Chain(P.Of(e, u, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), P.At(r0, w, Nat.add(a, R.Two(e))))) ->
  P.Chain(P.Of(e, u, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), P.At(r0, w, Nat.add(a, Num(e, n)))):
  match b:
    case True{}:
      %Equal.sym(Nat, Num(e, n), R.Two(e), min.ge(R.Two(e), n, eb)) : P.Chain(P.Of(e, u, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), P.At(r0, w, Nat.add(a, _)))
      ih((%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(e)), Num(e, Nat.sub(n, R.Two(e)))), Nat.add(a, Nat.add(R.Two(e), Num(e, Nat.sub(n, R.Two(e))))), K.add.assoc(a, R.Two(e), Num(e, Nat.sub(n, R.Two(e))))) : P.Chain(r, P.At(r0, w, _));
        (%min.ge(R.Two(e), n, eb) : P.Chain(r, P.At(r0, w, Nat.add(a, Nat.add(_, Num(e, Nat.sub(n, R.Two(e)))))));
         (%num.split(e, n) : P.Chain(r, P.At(r0, w, Nat.add(a, _))); h))))
    case False{}:
      chain.no(e, n, a, r0, w, deep, u, r, sub.no(R.Two(e), n, eb), g, h)

# FACT: the pages follow each other without a gap
def chain(d: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +hd: {Nat.is_le(d, 32n) == True{} : Bool}, g: R.Good(d, n, a, P.Lay(r0, w), deep, t), h: P.Chain(r, P.At(r0, w, Nat.add(a, Num(d, n))))) ->
  P.Chain(P.Of(d, t, a, P.Lay(r0, w), r), P.At(r0, w, a)):
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), P.Lay(r0, w), deep), g) : P.Chain(P.Of(0n, _, a, P.Lay(r0, w), r), P.At(r0, w, a))
      chain.leaf(n, Lk.Pages.funcs(t), a, r0, w, deep, r, h)
    case 1n++e:
      (p, k) = g
      (gl, gh) = k
      +he = R.le.pred(e, 32n, hd)
      +hi = Lk.Pages.hi(t)
      +z = R.Two(e)
      +g2 = {(%R.half.two(e, hd) : R.Good(e, Nat.sub(n, _), Nat.add(a, z), P.Lay(r0, w), deep, hi); gh) : R.Good(e, Nat.sub(n, z), Nat.add(a, z), P.Lay(r0, w), deep, hi)}
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, P.Lay(r0, w), r), P.Of(e, Lk.Pages.lo(t), a, P.Lay(r0, w), P.Of(e, hi, Nat.add(a, z), P.Lay(r0, w), r)), P.node.parts(e, n, a, P.Lay(r0, w), deep, t, r, p)) : P.Chain(_, P.At(r0, w, a))
      chain(e, n, a, r0, w, deep, Lk.Pages.lo(t), P.Of(e, hi, Nat.add(a, z), P.Lay(r0, w), r), he, gl,
        chain.if(Nat.is_le(z, n), e, n, a, r0, w, deep, hi, r, {==}, g2, h, q => chain(e, Nat.sub(n, z), Nat.add(a, z), r0, w, deep, hi, r, he, g2, q)))

# How many numbers
# ----------------

def times2.zero(w: Nat) -> {Q.times2(w, 0n) == 0n : Nat}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      times2.zero(p)

def total.leaf(n: Nat, +fs: R.Fns(), +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +r: P.Ps()) -> {P.Total(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), P.Lay(r0, w), deep), a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(0n, n)), P.Total(r)) : Nat}:
  match n:
    case 0n:
      %Equal.sym(Nat, Q.times2(w, 0n), 0n, times2.zero(w)) : {P.Total(r) == Nat.add(_, P.Total(r)) : Nat}
      {==}
    case 1n++m:
      %Equal.sym(Nat, L.Len(Lk.Page.slots(Lk.Page.of(fs, w))), R.Two(w), C.page.len(fs, w)) : {Nat.add(_, P.Total(r)) == Nat.add(Q.times2(w, 1n+Nat.min(m, 0n)), P.Total(r)) : Nat}
      %Equal.sym(Nat, Nat.min(m, 0n), 0n, T.min.zero(m)) : {Nat.add(R.Two(w), P.Total(r)) == Nat.add(Q.times2(w, 1n+_), P.Total(r)) : Nat}
      {==}

# FACT: each page has 2^w numbers
def total(d: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +hd: {Nat.is_le(d, 32n) == True{} : Bool}, g: R.Good(d, n, a, P.Lay(r0, w), deep, t)) -> {P.Total(P.Of(d, t, a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(d, n)), P.Total(r)) : Nat}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), P.Lay(r0, w), deep), g) : {P.Total(P.Of(0n, _, a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(0n, n)), P.Total(r)) : Nat}
      total.leaf(n, Lk.Pages.funcs(t), a, r0, w, deep, r)
    case 1n++e:
      (p, k) = g
      (gl, gh) = k
      +he = R.le.pred(e, 32n, hd)
      +hi = Lk.Pages.hi(t)
      +z = R.Two(e)
      +s = P.Of(e, hi, Nat.add(a, z), P.Lay(r0, w), r)
      +x = Q.times2(w, Num(e, n))
      +y = Q.times2(w, Num(e, Nat.sub(n, z)))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, P.Lay(r0, w), r), P.Of(e, Lk.Pages.lo(t), a, P.Lay(r0, w), s), P.node.parts(e, n, a, P.Lay(r0, w), deep, t, r, p)) : {P.Total(_) == Nat.add(Q.times2(w, Num(1n+e, n)), P.Total(r)) : Nat}
      %Equal.sym(Nat, P.Total(P.Of(e, Lk.Pages.lo(t), a, P.Lay(r0, w), s)), Nat.add(x, P.Total(s)), total(e, n, a, r0, w, deep, Lk.Pages.lo(t), s, he, gl)) : {_ == Nat.add(Q.times2(w, Num(1n+e, n)), P.Total(r)) : Nat}
      %Equal.sym(Nat, P.Total(s), Nat.add(y, P.Total(r)), total(e, Nat.sub(n, z), Nat.add(a, z), r0, w, deep, hi, r, he, (%R.half.two(e, hd) : R.Good(e, Nat.sub(n, _), Nat.add(a, z), P.Lay(r0, w), deep, hi); gh))) :
        {Nat.add(x, _) == Nat.add(Q.times2(w, Num(1n+e, n)), P.Total(r)) : Nat}
      %Equal.sym(Nat, Num(1n+e, n), Nat.add(Num(e, n), Num(e, Nat.sub(n, z))), num.split(e, n)) : {Nat.add(x, Nat.add(y, P.Total(r))) == Nat.add(Q.times2(w, _), P.Total(r)) : Nat}
      %Equal.sym(Nat, Q.times2(w, Nat.add(Num(e, n), Num(e, Nat.sub(n, z)))), Nat.add(x, y), A.times2.add(w, Num(e, n), Num(e, Nat.sub(n, z)))) : {Nat.add(x, Nat.add(y, P.Total(r))) == Nat.add(_, P.Total(r)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(x, y), P.Total(r)), Nat.add(x, Nat.add(y, P.Total(r))), K.add.assoc(x, y, P.Total(r)))

# What holds of each function
# ---------------------------

# p holds of the functions of the tree t
def Pages.All(d: Nat, t: Lk.Pages, -p: Lk.Func -> Data) -> Data:
  match d:
    case 0n:
      S.All(Lk.Func, Lk.Pages.funcs(t), p)
    case 1n+e:
      +t0 = t
      K.P2(Pages.All(e, Lk.Pages.lo(t0), p), Pages.All(e, Lk.Pages.hi(t0), p))

def page.slots(g: Lk.Page, -p: Lk.Func -> Data, h: C.Page.All(g, p)) -> C.Slots.All(Lk.Page.slots(g), p):
  match g:
    case Lk.Page{_, _, _}:
      (a, _) = h
      a

def page.over(g: Lk.Page, -p: Lk.Func -> Data, h: C.Page.All(g, p)) -> S.All(Lk.Func, Lk.Page.over(g), p):
  match g:
    case Lk.Page{_, _, _}:
      (_, b) = h
      b

def each.leaf(n: Nat, +fs: R.Fns(), +a: Nat, +y: Lk.Layout, +deep: Nat, +r: P.Ps(), -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p), k: P.Each(r, ss => C.Slots.All(ss, p))) -> P.Each(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), y, deep), a, y, r), ss => C.Slots.All(ss, p)):
  match n:
    case 0n:
      k
    case 1n+_:
      (page.slots(Lk.Page.of(fs, Lk.Layout.places(y)), p, C.page.all(fs, Lk.Layout.places(y), p, h)), k)

# FACT: what holds of the functions of the tree holds at each number of its pages
def each(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), -p: Lk.Func -> Data, g: R.Good(d, n, a, y, deep, t), h: Pages.All(d, t, p), k: P.Each(r, ss => C.Slots.All(ss, p))) -> P.Each(P.Of(d, t, a, y, r), ss => C.Slots.All(ss, p)):
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : P.Each(P.Of(0n, _, a, y, r), ss => C.Slots.All(ss, p))
      each.leaf(n, Lk.Pages.funcs(t), a, y, deep, r, p, h, k)
    case 1n++e:
      (q, m) = g
      (gl, gh) = m
      (hl, hh) = h
      +hi = Lk.Pages.hi(t)
      +z = Nat.add(a, R.Two(e))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, Lk.Pages.lo(t), a, y, P.Of(e, hi, z, y, r)), P.node.parts(e, n, a, y, deep, t, r, q)) : P.Each(_, ss => C.Slots.All(ss, p))
      each(e, n, a, y, deep, Lk.Pages.lo(t), P.Of(e, hi, z, y, r), p, gl, hl, each(e, Nat.sub(n, Lk.Pages.half(e)), z, y, deep, hi, r, p, gh, hh, k))

# Sums
# ----

def page.sum(g: Lk.Page, -a: U32, +i: U32, -deep: Nat, x: Lk.Sum) -> {P.Plus(Lk.Slots.sum(Lk.Page.slots(g), i), x) == P.Plus(P.Core(Lk.Page.sum(g, a, i, deep)), x) : Lk.Sum}:
  match g x:
    case Lk.Page{_, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

def sum.leaf(n: Nat, +fs: R.Fns(), +a: Nat, +y: Lk.Layout, +deep: Nat, +r: P.Ps()) -> {P.Sum(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), y, deep), a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(Lk.Pages.leaf(n, fs, L.U(a), y, deep))), P.Sum(r)) : Lk.Sum}:
  match n:
    case 0n:
      Equal.sym(Lk.Sum, P.Plus(P.Zero(), P.Sum(r)), P.Sum(r), P.sum.zero(r))
    case 1n+_:
      page.sum(Lk.Page.of(fs, Lk.Layout.places(y)), L.U(a), Lk.Layout.at(y, L.U(a)), deep, P.Sum(r))

def pair.sum(l: Lk.Pages, h: Lk.Pages) -> {P.Core(Lk.Pages.sum(Lk.Pages.pair(l, h))) == P.Plus(P.Core(Lk.Pages.sum(l)), P.Core(Lk.Pages.sum(h))) : Lk.Sum}:
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      {==}
    case Lk.Pages.none{} Lk.Pages.page{+s, _}:
      P.core.add(Lk.Sum.zero(), s)
    case Lk.Pages.none{} Lk.Pages.node{+s, _, _}:
      P.core.add(Lk.Sum.zero(), s)
    case Lk.Pages.page{+s, _} Lk.Pages.none{}:
      P.core.add(s, Lk.Sum.zero())
    case Lk.Pages.page{+s, _} Lk.Pages.page{+u, _}:
      P.core.add(s, u)
    case Lk.Pages.page{+s, _} Lk.Pages.node{+u, _, _}:
      P.core.add(s, u)
    case Lk.Pages.node{+s, _, _} Lk.Pages.none{}:
      P.core.add(s, Lk.Sum.zero())
    case Lk.Pages.node{+s, _, _} Lk.Pages.page{+u, _}:
      P.core.add(s, u)
    case Lk.Pages.node{+s, _, _} Lk.Pages.node{+u, _, _}:
      P.core.add(s, u)

# FACT: the sum at the tree is that of its pages
def sum(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), g: R.Good(d, n, a, y, deep, t)) -> {P.Sum(P.Of(d, t, a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(t)), P.Sum(r)) : Lk.Sum}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {P.Sum(P.Of(0n, _, a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(_)), P.Sum(r)) : Lk.Sum}
      sum.leaf(n, Lk.Pages.funcs(t), a, y, deep, r)
    case 1n++e:
      (+q, m) = g
      (gl, gh) = m
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +z = Nat.add(a, R.Two(e))
      +s = P.Of(e, hi, z, y, r)
      +x = P.Core(Lk.Pages.sum(lo))
      +u = P.Core(Lk.Pages.sum(hi))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, lo, a, y, s), P.node.parts(e, n, a, y, deep, t, r, q)) : {P.Sum(_) == P.Plus(P.Core(Lk.Pages.sum(t)), P.Sum(r)) : Lk.Sum}
      %Equal.sym(Lk.Sum, P.Sum(P.Of(e, lo, a, y, s)), P.Plus(x, P.Sum(s)), sum(e, n, a, y, deep, lo, s, gl)) : {_ == P.Plus(P.Core(Lk.Pages.sum(t)), P.Sum(r)) : Lk.Sum}
      %Equal.sym(Lk.Sum, P.Sum(s), P.Plus(u, P.Sum(r)), sum(e, Nat.sub(n, Lk.Pages.half(e)), z, y, deep, hi, r, gh)) : {P.Plus(x, _) == P.Plus(P.Core(Lk.Pages.sum(t)), P.Sum(r)) : Lk.Sum}
      %Equal.sym(Lk.Sum, P.Core(Lk.Pages.sum(t)), P.Plus(x, u), Equal.trans(Lk.Sum, P.Core(Lk.Pages.sum(t)), P.Core(Lk.Pages.sum(Lk.Pages.pair(lo, hi))), P.Plus(x, u), Equal.cong(Lk.Pages, Lk.Sum, v => P.Core(Lk.Pages.sum(v)), t, Lk.Pages.pair(lo, hi), q), pair.sum(lo, hi))) :
        {P.Plus(x, P.Plus(u, P.Sum(r))) == P.Plus(_, P.Sum(r)) : Lk.Sum}
      Equal.sym(Lk.Sum, P.Plus(P.Plus(x, u), P.Sum(r)), P.Plus(x, P.Plus(u, P.Sum(r))), P.plus.assoc(x, u, P.Sum(r)))

# The functions without a place
# -----------------------------

def Fl(fs: R.Fns()) -> Nat:
  List.length(&2, Lk.Func, fs)

def Then(xs: R.Fns(), ys: R.Fns()) -> R.Fns():
  List.append(&2, Lk.Func, xs, ys)

def then.len(xs: R.Fns(), +ys: R.Fns()) -> {Fl(Then(xs, ys)) == Nat.add(Fl(xs), Fl(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, n => 1n+n, Fl(Then(rest, ys)), Nat.add(Fl(rest), Fl(ys)), then.len(rest, ys))

def then.assoc(xs: R.Fns(), +ys: R.Fns(), +zs: R.Fns()) -> {Then(Then(xs, ys), zs) == Then(xs, Then(ys, zs)) : R.Fns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(R.Fns(), R.Fns(), l => Con{x, l}, Then(Then(rest, ys), zs), Then(rest, Then(ys, zs)), then.assoc(rest, ys, zs))

# those of the tree t
def Plain(t: Lk.Pages) -> R.Fns():
  match t:
    case Lk.Pages.none{}:
      Nil{}
    case Lk.Pages.page{_, p}:
      Lk.Page.over(p)
    case Lk.Pages.node{_, lo, hi}:
      Then(Plain(lo), Plain(hi))

def add.over(a: Lk.Sum, b: Lk.Sum) -> {Lk.Sum.over(Lk.Sum.add(a, b)) == Nat.add(Lk.Sum.over(a), Lk.Sum.over(b)) : Nat}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

# t knows how many it has
def Knows(+t: Lk.Pages) -> Data:
  {Lk.Sum.over(Lk.Pages.sum(t)) == Fl(Plain(t)) : Nat}

def knows.two(+l: Lk.Pages, +h: Lk.Pages, el: Knows(l), eh: Knows(h)) -> {Lk.Sum.over(Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h))) == Fl(Then(Plain(l), Plain(h))) : Nat}:
  %Equal.sym(Nat, Fl(Then(Plain(l), Plain(h))), Nat.add(Fl(Plain(l)), Fl(Plain(h))), then.len(Plain(l), Plain(h))) : {Lk.Sum.over(Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h))) == _ : Nat}
  %el : {Lk.Sum.over(Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h))) == Nat.add(_, Fl(Plain(h))) : Nat}
  %eh : {Lk.Sum.over(Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h))) == Nat.add(Lk.Sum.over(Lk.Pages.sum(l)), _) : Nat}
  add.over(Lk.Pages.sum(l), Lk.Pages.sum(h))

def knows.page(+s: Lk.Sum, +p: Lk.Page, u: Lk.Pages, el: Knows(Lk.Pages.page{s, p}), eh: Knows(u)) -> Knows(Lk.Pages.pair(Lk.Pages.page{s, p}, u)):
  match u:
    case Lk.Pages.none{}:
      knows.two(Lk.Pages.page{s, p}, Lk.Pages.none{}, el, eh)
    case Lk.Pages.page{+v, +q}:
      knows.two(Lk.Pages.page{s, p}, Lk.Pages.page{v, q}, el, eh)
    case Lk.Pages.node{+v, +x, +y}:
      knows.two(Lk.Pages.page{s, p}, Lk.Pages.node{v, x, y}, el, eh)

def knows.node(+s: Lk.Sum, +a: Lk.Pages, +b: Lk.Pages, u: Lk.Pages, el: Knows(Lk.Pages.node{s, a, b}), eh: Knows(u)) -> Knows(Lk.Pages.pair(Lk.Pages.node{s, a, b}, u)):
  match u:
    case Lk.Pages.none{}:
      knows.two(Lk.Pages.node{s, a, b}, Lk.Pages.none{}, el, eh)
    case Lk.Pages.page{+v, +q}:
      knows.two(Lk.Pages.node{s, a, b}, Lk.Pages.page{v, q}, el, eh)
    case Lk.Pages.node{+v, +x, +y}:
      knows.two(Lk.Pages.node{s, a, b}, Lk.Pages.node{v, x, y}, el, eh)

def knows.pair(l: Lk.Pages, h: Lk.Pages, el: Knows(l), eh: Knows(h)) -> Knows(Lk.Pages.pair(l, h)):
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      {==}
    case Lk.Pages.none{} Lk.Pages.page{+s, +p}:
      knows.two(Lk.Pages.none{}, Lk.Pages.page{s, p}, el, eh)
    case Lk.Pages.none{} Lk.Pages.node{+s, +x, +y}:
      knows.two(Lk.Pages.none{}, Lk.Pages.node{s, x, y}, el, eh)
    case Lk.Pages.page{+s, +p} +u:
      knows.page(s, p, u, el, eh)
    case Lk.Pages.node{+s, +x, +y} +u:
      knows.node(s, x, y, u, el, eh)

def page.knows(g: Lk.Page, -a: U32, -i: U32, -deep: Nat) -> {Lk.Sum.over(Lk.Page.sum(g, a, i, deep)) == Fl(Lk.Page.over(g)) : Nat}:
  match g:
    case Lk.Page{_, _, _}:
      {==}

def knows.leaf(n: Nat, +fs: R.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat) -> Knows(Lk.Pages.leaf(n, fs, a, y, deep)):
  match n:
    case 0n:
      {==}
    case 1n+_:
      page.knows(Lk.Page.of(fs, Lk.Layout.places(y)), a, Lk.Layout.at(y, a), deep)

# FACT
def knows(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, g: R.Good(d, n, a, y, deep, t)) -> Knows(t):
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : Knows(_)
      knows.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep)
    case 1n++e:
      (q, m) = g
      (gl, gh) = m
      %Equal.sym(Lk.Pages, t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), q) : Knows(_)
      knows.pair(Lk.Pages.lo(t), Lk.Pages.hi(t), knows(e, n, a, y, deep, Lk.Pages.lo(t), gl), knows(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), gh))

# a pair of trees is a node, but for two that are none
def Two(+l: Lk.Pages, +h: Lk.Pages) -> Data:
  Either<&2, &2, K.P2({l == Lk.Pages.none{} : Lk.Pages}, {h == Lk.Pages.none{} : Lk.Pages}), {Lk.Pages.pair(l, h) == Lk.Pages.node{Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h)), l, h} : Lk.Pages}>

def two.is(l: Lk.Pages, h: Lk.Pages) -> Two(l, h):
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      Inl{({==}, {==})}
    case Lk.Pages.none{} Lk.Pages.page{_, _}:
      Inr{{==}}
    case Lk.Pages.none{} Lk.Pages.node{_, _, _}:
      Inr{{==}}
    case Lk.Pages.page{_, _} Lk.Pages.none{}:
      Inr{{==}}
    case Lk.Pages.page{_, _} Lk.Pages.page{_, _}:
      Inr{{==}}
    case Lk.Pages.page{_, _} Lk.Pages.node{_, _, _}:
      Inr{{==}}
    case Lk.Pages.node{_, _, _} Lk.Pages.none{}:
      Inr{{==}}
    case Lk.Pages.node{_, _, _} Lk.Pages.page{_, _}:
      Inr{{==}}
    case Lk.Pages.node{_, _, _} Lk.Pages.node{_, _, _}:
      Inr{{==}}

def plain.pair.if(+l: Lk.Pages, +h: Lk.Pages, c: Two(l, h)) -> {Plain(Lk.Pages.pair(l, h)) == Then(Plain(l), Plain(h)) : R.Fns()}:
  match c:
    case Inl{v}:
      (a, b) = v
      %Equal.sym(Lk.Pages, l, Lk.Pages.none{}, a) : {Plain(Lk.Pages.pair(_, h)) == Then(Plain(_), Plain(h)) : R.Fns()}
      %Equal.sym(Lk.Pages, h, Lk.Pages.none{}, b) : {Plain(Lk.Pages.pair(Lk.Pages.none{}, _)) == Then(Plain(Lk.Pages.none{}), Plain(_)) : R.Fns()}
      {==}
    case Inr{e}:
      Equal.cong(Lk.Pages, R.Fns(), u => Plain(u), Lk.Pages.pair(l, h), Lk.Pages.node{Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h)), l, h}, e)

def plain.pair(+l: Lk.Pages, +h: Lk.Pages) -> {Plain(Lk.Pages.pair(l, h)) == Then(Plain(l), Plain(h)) : R.Fns()}:
  plain.pair.if(l, h, two.is(l, h))

# FACT: the functions without a place in a good tree are those of its two sides
def plain.node(+t: Lk.Pages, q: {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}) -> {Plain(t) == Then(Plain(Lk.Pages.lo(t)), Plain(Lk.Pages.hi(t))) : R.Fns()}:
  Equal.trans(R.Fns(), Plain(t), Plain(Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t))), Then(Plain(Lk.Pages.lo(t)), Plain(Lk.Pages.hi(t))), Equal.cong(Lk.Pages, R.Fns(), u => Plain(u), t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), q),
    plain.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)))

def len.zero(xs: R.Fns(), h: {Fl(xs) == 0n : Nat}) -> {xs == Nil{} : R.Fns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.ff({Con{x, rest} == Nil{} : R.Fns()}, Equal.cong(Nat, Bool, n => Nat.is_eq(n, 0n), 1n+Fl(rest), 0n, h))

# b: whether the sum says that there are none
def over.if(b: Bool, +xs: R.Fns(), +r: R.Fns(), +k: Nat, -more: R.Fns() -> R.Fns(), eb: {Nat.is_eq(k, 0n) == b : Bool}, ek: {k == Fl(xs) : Nat}, em: {more(r) == Then(xs, r) : R.Fns()}) -> {Lk.Leaving.if(Bool.not(b), r, more) == Then(xs, r) : R.Fns()}:
  match b:
    case True{}:
      %Equal.sym(R.Fns(), xs, Nil{}, len.zero(xs, Equal.trans(Nat, Fl(xs), k, 0n, Equal.sym(Nat, k, Fl(xs), ek), K.eq.nat(k, 0n, eb)))) : {r == Then(_, r) : R.Fns()}
      {==}
    case False{}:
      em

def over.node(+l: Lk.Pages, +h: Lk.Pages, +r: R.Fns(), c: Two(l, h), k: Knows(Lk.Pages.pair(l, h)), il: {Lk.Pages.over(l, Lk.Pages.over(h, r)) == Then(Plain(l), Lk.Pages.over(h, r)) : R.Fns()}, ih: {Lk.Pages.over(h, r) == Then(Plain(h), r) : R.Fns()}) ->
  {Lk.Pages.over(Lk.Pages.pair(l, h), r) == Then(Then(Plain(l), Plain(h)), r) : R.Fns()}:
  match c:
    case Inl{v}:
      (a, b) = v
      %Equal.sym(Lk.Pages, l, Lk.Pages.none{}, a) : {Lk.Pages.over(Lk.Pages.pair(_, h), r) == Then(Then(Plain(_), Plain(h)), r) : R.Fns()}
      %Equal.sym(Lk.Pages, h, Lk.Pages.none{}, b) : {Lk.Pages.over(Lk.Pages.pair(Lk.Pages.none{}, _), r) == Then(Then(Plain(Lk.Pages.none{}), Plain(_)), r) : R.Fns()}
      {==}
    case Inr{+e}:
      +s = Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h))
      %Equal.sym(Lk.Pages, Lk.Pages.pair(l, h), Lk.Pages.node{s, l, h}, e) : {Lk.Pages.over(_, r) == Then(Then(Plain(l), Plain(h)), r) : R.Fns()}
      over.if(Nat.is_eq(Lk.Sum.over(s), 0n), Then(Plain(l), Plain(h)), r, Lk.Sum.over(s), q => Lk.Pages.over(l, Lk.Pages.over(h, q)), {==}, (%e : Knows(_); k),
        Equal.trans(R.Fns(), Lk.Pages.over(l, Lk.Pages.over(h, r)), Then(Plain(l), Lk.Pages.over(h, r)), Then(Then(Plain(l), Plain(h)), r), il,
          (%Equal.sym(R.Fns(), Lk.Pages.over(h, r), Then(Plain(h), r), ih) : {Then(Plain(l), _) == Then(Then(Plain(l), Plain(h)), r) : R.Fns()}; Equal.sym(R.Fns(), Then(Then(Plain(l), Plain(h)), r), Then(Plain(l), Then(Plain(h), r)), then.assoc(Plain(l), Plain(h), r)))))

def over.leaf(n: Nat, +fs: R.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +r: R.Fns()) -> {Lk.Pages.over(Lk.Pages.leaf(n, fs, a, y, deep), r) == Then(Plain(Lk.Pages.leaf(n, fs, a, y, deep)), r) : R.Fns()}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def good.lo(+e: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, g: R.Good(1n+e, n, a, y, deep, t)) -> R.Good(e, n, a, y, deep, Lk.Pages.lo(t)):
  (_, k) = g
  (l, _) = k
  l

def good.hi(+e: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, g: R.Good(1n+e, n, a, y, deep, t)) -> R.Good(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t)):
  (_, k) = g
  (_, h) = k
  h

def good.is(+e: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, g: R.Good(1n+e, n, a, y, deep, t)) -> {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}:
  (q, _) = g
  q

def over.side(+e: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: R.Fns(), +g: R.Good(1n+e, n, a, y, deep, t),
  il: {Lk.Pages.over(Lk.Pages.lo(t), Lk.Pages.over(Lk.Pages.hi(t), r)) == Then(Plain(Lk.Pages.lo(t)), Lk.Pages.over(Lk.Pages.hi(t), r)) : R.Fns()}, ih: {Lk.Pages.over(Lk.Pages.hi(t), r) == Then(Plain(Lk.Pages.hi(t)), r) : R.Fns()}) -> {Lk.Pages.over(t, r) == Then(Plain(t), r) : R.Fns()}:
  +q = good.is(e, n, a, y, deep, t, g)
  +lo = Lk.Pages.lo(t)
  +hi = Lk.Pages.hi(t)
  %Equal.sym(R.Fns(), Plain(t), Then(Plain(lo), Plain(hi)), plain.node(t, q)) : {Lk.Pages.over(t, r) == Then(_, r) : R.Fns()}
  Equal.trans(R.Fns(), Lk.Pages.over(t, r), Lk.Pages.over(Lk.Pages.pair(lo, hi), r), Then(Then(Plain(lo), Plain(hi)), r), Equal.cong(Lk.Pages, R.Fns(), u => Lk.Pages.over(u, r), t, Lk.Pages.pair(lo, hi), q),
    over.node(lo, hi, r, two.is(lo, hi), (%q : Knows(_); knows(1n+e, n, a, y, deep, t, g)), il, ih))

# FACT: the linker finds all functions without a place
def over(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: R.Fns(), +g: R.Good(d, n, a, y, deep, t)) -> {Lk.Pages.over(t, r) == Then(Plain(t), r) : R.Fns()}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {Lk.Pages.over(_, r) == Then(Plain(_), r) : R.Fns()}
      over.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep, r)
    case 1n++e:
      over.side(e, n, a, y, deep, t, r, g, over(e, n, a, y, deep, Lk.Pages.lo(t), Lk.Pages.over(Lk.Pages.hi(t), r), good.lo(e, n, a, y, deep, t, g)), over(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), r, good.hi(e, n, a, y, deep, t, g)))

# How many functions
# ------------------

def fill.next(x: Lk.Slot, +xr: L.Ss(), +yr: L.Ss(), h: {L.Fill(yr) == 1n+L.Fill(xr) : Nat}) -> {L.Fill(Con{x, yr}) == 1n+L.Fill(Con{x, xr}) : Nat}:
  match x:
    case Lk.Slot.free{}:
      h
    case Lk.Slot.fn{_}:
      Equal.cong(Nat, Nat, n => 1n+n, L.Fill(yr), 1n+L.Fill(xr), h)

def into.fill(xs: L.Ss(), ys: L.Ss(), -f: Lk.Func, h: C.Into(f, xs, ys)) -> {L.Fill(ys) == 1n+L.Fill(xs) : Nat}:
  match xs ys:
    case Nil{} _:
      Empty.absurd({L.Fill(ys) == 1n : Nat}, h)
    case Con{+x, +xr} Nil{}:
      Empty.absurd({0n == 1n+L.Fill(Con{x, xr}) : Nat}, h)
    case Con{+x, +xr} Con{+y, +yr}:
      match h:
        case Inl{v}:
          (e, i) = v
          %e : {L.Fill(Con{_, yr}) == 1n+L.Fill(Con{x, xr}) : Nat}
          fill.next(x, xr, yr, into.fill(xr, yr, f, i))
        case Inr{v}:
          (e, r) = v
          (g, q) = r
          %Equal.sym(Lk.Slot, x, Lk.Slot.free{}, e) : {L.Fill(Con{y, yr}) == 1n+L.Fill(Con{_, xr}) : Nat}
          %Equal.sym(Lk.Slot, y, Lk.Slot.fn{f}, g) : {L.Fill(Con{_, yr}) == 1n+L.Fill(Con{Lk.Slot.free{}, xr}) : Nat}
          %q : {L.Fill(Con{Lk.Slot.fn{f}, _}) == 1n+L.Fill(Con{Lk.Slot.free{}, xr}) : Nat}
          {==}

# the functions of a page that is being filled: at its numbers, without a place, or not yet
def page.filled(g: Lk.Page) -> Nat:
  match g:
    case Lk.Page{_, ss, os}:
      Nat.add(L.Fill(ss), Fl(os))

def fill.if(+f: Lk.Func, +rest: R.Fns(), +w: Nat, +fs: R.Fns(), +cs: Lk.Cells, +os: R.Fns(), +g: Lk.Page, h: C.Step(f, rest, w, fs, cs, os, g),
  ih: @+t: Lk.Cells -> @+ps: R.Fns() -> {page.filled(Lk.Page.lay(rest, w, fs, t, ps)) == Nat.add(L.Fill(Lk.Cells.slots(w, t, Nil{})), Nat.add(Fl(ps), Fl(rest))) : Nat}) ->
  {page.filled(g) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat}:
  match h:
    case Inl{v}:
      (+t, r) = v
      (i, e) = r
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, t, os), e) : {page.filled(_) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat}
      Equal.trans(Nat, page.filled(Lk.Page.lay(rest, w, fs, t, os)), Nat.add(L.Fill(Lk.Cells.slots(w, t, Nil{})), Nat.add(Fl(os), Fl(rest))), Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))), ih(t, os),
        (%Equal.sym(Nat, L.Fill(Lk.Cells.slots(w, t, Nil{})), 1n+L.Fill(Lk.Cells.slots(w, cs, Nil{})), into.fill(Lk.Cells.slots(w, cs, Nil{}), Lk.Cells.slots(w, t, Nil{}), f, i)) :
            {Nat.add(_, Nat.add(Fl(os), Fl(rest))) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat};
         C.sum.slot(True{}, L.Fill(Lk.Cells.slots(w, cs, Nil{})), Fl(os), Fl(rest))))
    case Inr{e}:
      %Equal.sym(Lk.Page, g, Lk.Page.lay(rest, w, fs, cs, Con{f, os}), e) : {page.filled(_) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat}
      Equal.trans(Nat, page.filled(Lk.Page.lay(rest, w, fs, cs, Con{f, os})), Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(1n+Fl(os), Fl(rest))), Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))), ih(cs, Con{f, os}),
        C.sum.over(True{}, L.Fill(Lk.Cells.slots(w, cs, Nil{})), Fl(os), Fl(rest)))

def lay.fill(gs: R.Fns(), +w: Nat, +fs: R.Fns(), +cs: Lk.Cells, +os: R.Fns()) -> {page.filled(Lk.Page.lay(gs, w, fs, cs, os)) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), Fl(gs))) : Nat}:
  match gs:
    case Nil{}:
      Equal.cong(Nat, Nat, n => Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), n), Fl(os), Nat.add(Fl(os), 0n), Equal.sym(Nat, Nat.add(Fl(os), 0n), Fl(os), K.add.zero(Fl(os))))
    case Con{+f, +rest}:
      fill.if(f, rest, w, fs, cs, os, Lk.Page.lay(Con{f, rest}, w, fs, cs, os), C.step(f, rest, w, fs, cs, os), t => ps => lay.fill(rest, w, fs, t, ps))

def free.fill(n: Nat, +r: L.Ss()) -> {L.Fill(Lk.Cells.slots(n, Lk.Cells.free{}, r)) == L.Fill(r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, L.Fill(Lk.Cells.slots(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, r))), L.Fill(Lk.Cells.slots(p, Lk.Cells.free{}, r)), L.Fill(r), free.fill(p, Lk.Cells.slots(p, Lk.Cells.free{}, r)), free.fill(p, r))

# FACT: a page has all functions that it was made of, at its numbers or without a place
def page.fill(+fs: R.Fns(), +w: Nat) -> {page.filled(Lk.Page.of(fs, w)) == Fl(fs) : Nat}:
  Equal.trans(Nat, page.filled(Lk.Page.lay(fs, w, fs, Lk.Cells.free{}, Nil{})), Nat.add(L.Fill(Lk.Cells.slots(w, Lk.Cells.free{}, Nil{})), Fl(fs)), Fl(fs), lay.fill(fs, w, fs, Lk.Cells.free{}, Nil{}),
    Equal.cong(Nat, Nat, n => Nat.add(n, Fl(fs)), L.Fill(Lk.Cells.slots(w, Lk.Cells.free{}, Nil{})), 0n, free.fill(w, Nil{})))

# all functions of the pages of the tree t
def Flat(d: Nat, t: Lk.Pages) -> R.Fns():
  match d:
    case 0n:
      Lk.Pages.funcs(t)
    case 1n++e:
      +t0 = t
      Then(Flat(e, Lk.Pages.lo(t0)), Flat(e, Lk.Pages.hi(t0)))

def filled.is(g: Lk.Page, +m: Nat) -> {Nat.add(Nat.add(L.Fill(Lk.Page.slots(g)), m), Fl(Lk.Page.over(g))) == Nat.add(page.filled(g), m) : Nat}:
  match g:
    case Lk.Page{_, +ss, +os}:
      +a = L.Fill(ss)
      +b = Fl(os)
      Equal.trans(Nat, Nat.add(Nat.add(a, m), b), Nat.add(a, Nat.add(m, b)), Nat.add(Nat.add(a, b), m), K.add.assoc(a, m, b),
        (%K.add.comm(b, m) : {Nat.add(a, _) == Nat.add(Nat.add(a, b), m) : Nat}; Equal.sym(Nat, Nat.add(Nat.add(a, b), m), Nat.add(a, Nat.add(b, m)), K.add.assoc(a, b, m))))

def fill.leaf(n: Nat, +fs: R.Fns(), +a: Nat, +y: Lk.Layout, +deep: Nat, +r: P.Ps()) ->
  {Nat.add(P.Fill(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), y, deep), a, y, r)), Fl(Plain(Lk.Pages.leaf(n, fs, L.U(a), y, deep)))) == Nat.add(Fl(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, L.U(a), y, deep))), P.Fill(r)) : Nat}:
  match n:
    case 0n:
      K.add.zero(P.Fill(r))
    case 1n+_:
      +g = Lk.Page.of(fs, Lk.Layout.places(y))
      %Equal.sym(R.Fns(), Lk.Page.funcs(g), fs, R.of.funcs(fs, Lk.Layout.places(y))) : {Nat.add(Nat.add(L.Fill(Lk.Page.slots(g)), P.Fill(r)), Fl(Lk.Page.over(g))) == Nat.add(Fl(_), P.Fill(r)) : Nat}
      %page.fill(fs, Lk.Layout.places(y)) : {Nat.add(Nat.add(L.Fill(Lk.Page.slots(g)), P.Fill(r)), Fl(Lk.Page.over(g))) == Nat.add(_, P.Fill(r)) : Nat}
      filled.is(g, P.Fill(r))

def fill.sum(+x: Nat, +p: Nat, +q: Nat, +f: Nat, +g: Nat, +s: Nat, +r: Nat, h: {Nat.add(x, p) == Nat.add(f, s) : Nat}, k: {Nat.add(s, q) == Nat.add(g, r) : Nat}) -> {Nat.add(x, Nat.add(p, q)) == Nat.add(Nat.add(f, g), r) : Nat}:
  Equal.trans(Nat, Nat.add(x, Nat.add(p, q)), Nat.add(Nat.add(x, p), q), Nat.add(Nat.add(f, g), r), Equal.sym(Nat, Nat.add(Nat.add(x, p), q), Nat.add(x, Nat.add(p, q)), K.add.assoc(x, p, q)),
    (%Equal.sym(Nat, Nat.add(x, p), Nat.add(f, s), h) : {Nat.add(_, q) == Nat.add(Nat.add(f, g), r) : Nat};
     Equal.trans(Nat, Nat.add(Nat.add(f, s), q), Nat.add(f, Nat.add(s, q)), Nat.add(Nat.add(f, g), r), K.add.assoc(f, s, q),
       (%Equal.sym(Nat, Nat.add(s, q), Nat.add(g, r), k) : {Nat.add(f, _) == Nat.add(Nat.add(f, g), r) : Nat}; Equal.sym(Nat, Nat.add(Nat.add(f, g), r), Nat.add(f, Nat.add(g, r)), K.add.assoc(f, g, r))))))

# FACT: how many functions the pages have
def fill(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +g: R.Good(d, n, a, y, deep, t)) -> {Nat.add(P.Fill(P.Of(d, t, a, y, r)), Fl(Plain(t))) == Nat.add(Fl(Flat(d, t)), P.Fill(r)) : Nat}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {Nat.add(P.Fill(P.Of(0n, _, a, y, r)), Fl(Plain(_))) == Nat.add(Fl(Lk.Pages.funcs(_)), P.Fill(r)) : Nat}
      fill.leaf(n, Lk.Pages.funcs(t), a, y, deep, r)
    case 1n++e:
      +q = good.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +s = P.Of(e, hi, Nat.add(a, R.Two(e)), y, r)
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, lo, a, y, s), P.node.parts(e, n, a, y, deep, t, r, q)) : {Nat.add(P.Fill(_), Fl(Plain(t))) == Nat.add(Fl(Flat(1n+e, t)), P.Fill(r)) : Nat}
      %Equal.sym(R.Fns(), Plain(t), Then(Plain(lo), Plain(hi)), plain.node(t, q)) : {Nat.add(P.Fill(P.Of(e, lo, a, y, s)), Fl(_)) == Nat.add(Fl(Flat(1n+e, t)), P.Fill(r)) : Nat}
      %Equal.sym(Nat, Fl(Then(Plain(lo), Plain(hi))), Nat.add(Fl(Plain(lo)), Fl(Plain(hi))), then.len(Plain(lo), Plain(hi))) : {Nat.add(P.Fill(P.Of(e, lo, a, y, s)), _) == Nat.add(Fl(Flat(1n+e, t)), P.Fill(r)) : Nat}
      %Equal.sym(Nat, Fl(Then(Flat(e, lo), Flat(e, hi))), Nat.add(Fl(Flat(e, lo)), Fl(Flat(e, hi))), then.len(Flat(e, lo), Flat(e, hi))) : {Nat.add(P.Fill(P.Of(e, lo, a, y, s)), Nat.add(Fl(Plain(lo)), Fl(Plain(hi)))) == Nat.add(_, P.Fill(r)) : Nat}
      fill.sum(P.Fill(P.Of(e, lo, a, y, s)), Fl(Plain(lo)), Fl(Plain(hi)), Fl(Flat(e, lo)), Fl(Flat(e, hi)), P.Fill(s), P.Fill(r), fill(e, n, a, y, deep, lo, s, good.lo(e, n, a, y, deep, t, g)),
        fill(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, hi, r, good.hi(e, n, a, y, deep, t, g)))

# Names
# -----

# how many bytes the names have, as the sum s says
def Long(s: Lk.Sum) -> U32:
  match s:
    case Lk.Sum{_, _, _, m, _, _, _}:
      m

def long.add(a: Lk.Sum, b: Lk.Sum) -> {Long(Lk.Sum.add(a, b)) == Lk.Long.add(Long(a), Long(b)) : U32}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

def exact.leaf(n: Nat, +fs: R.Fns(), +a: Nat, +y: Lk.Layout, +deep: Nat, +r: P.Ps()) ->
  {P.Exact(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), y, deep), a, y, r)) == Nat.add(P.Exact(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), y, deep), a, y, Nil{})), P.Exact(r)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      +x = L.Exact(Lk.Page.slots(Lk.Page.of(fs, Lk.Layout.places(y))), Lk.Layout.at(y, L.U(a)))
      %Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : {Nat.add(x, P.Exact(r)) == Nat.add(_, P.Exact(r)) : Nat}
      {==}

# FACT: the names of the pages, then those of the parts after them
def exact(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +g: R.Good(d, n, a, y, deep, t)) -> {P.Exact(P.Of(d, t, a, y, r)) == Nat.add(P.Exact(P.Of(d, t, a, y, Nil{})), P.Exact(r)) : Nat}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {P.Exact(P.Of(0n, _, a, y, r)) == Nat.add(P.Exact(P.Of(0n, _, a, y, Nil{})), P.Exact(r)) : Nat}
      exact.leaf(n, Lk.Pages.funcs(t), a, y, deep, r)
    case 1n++e:
      +q = good.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +z = Nat.add(a, R.Two(e))
      +gl = good.lo(e, n, a, y, deep, t, g)
      +gh = good.hi(e, n, a, y, deep, t, g)
      +m = Nat.sub(n, Lk.Pages.half(e))
      +u = P.Exact(P.Of(e, lo, a, y, Nil{}))
      +v = P.Exact(P.Of(e, hi, z, y, Nil{}))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, lo, a, y, P.Of(e, hi, z, y, r)), P.node.parts(e, n, a, y, deep, t, r, q)) : {P.Exact(_) == Nat.add(P.Exact(P.Of(1n+e, t, a, y, Nil{})), P.Exact(r)) : Nat}
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, Nil{}), P.Of(e, lo, a, y, P.Of(e, hi, z, y, Nil{})), P.node.parts(e, n, a, y, deep, t, Nil{}, q)) : {P.Exact(P.Of(e, lo, a, y, P.Of(e, hi, z, y, r))) == Nat.add(P.Exact(_), P.Exact(r)) : Nat}
      %Equal.sym(Nat, P.Exact(P.Of(e, lo, a, y, P.Of(e, hi, z, y, r))), Nat.add(u, P.Exact(P.Of(e, hi, z, y, r))), exact(e, n, a, y, deep, lo, P.Of(e, hi, z, y, r), gl)) : {_ == Nat.add(P.Exact(P.Of(e, lo, a, y, P.Of(e, hi, z, y, Nil{}))), P.Exact(r)) : Nat}
      %Equal.sym(Nat, P.Exact(P.Of(e, lo, a, y, P.Of(e, hi, z, y, Nil{}))), Nat.add(u, v), exact(e, n, a, y, deep, lo, P.Of(e, hi, z, y, Nil{}), gl)) : {Nat.add(u, P.Exact(P.Of(e, hi, z, y, r))) == Nat.add(_, P.Exact(r)) : Nat}
      %Equal.sym(Nat, P.Exact(P.Of(e, hi, z, y, r)), Nat.add(v, P.Exact(r)), exact(e, m, z, y, deep, hi, r, gh)) : {Nat.add(u, _) == Nat.add(Nat.add(u, v), P.Exact(r)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(u, v), P.Exact(r)), Nat.add(u, Nat.add(v, P.Exact(r))), K.add.assoc(u, v, P.Exact(r)))

def page.long(g: Lk.Page, -a: U32, +i: U32, -deep: Nat) -> {Long(Lk.Page.sum(g, a, i, deep)) == Lk.Long.of(L.Exact(Lk.Page.slots(g), i)) : U32}:
  match g:
    case Lk.Page{_, +ss, _}:
      L.names.long(ss, i)

def long.leaf(n: Nat, +fs: R.Fns(), +a: Nat, +y: Lk.Layout, +deep: Nat) -> {Long(Lk.Pages.sum(Lk.Pages.leaf(n, fs, L.U(a), y, deep))) == Lk.Long.of(P.Exact(P.Of(0n, Lk.Pages.leaf(n, fs, L.U(a), y, deep), a, y, Nil{}))) : U32}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      +x = L.Exact(Lk.Page.slots(Lk.Page.of(fs, Lk.Layout.places(y))), Lk.Layout.at(y, L.U(a)))
      %Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : {Long(Lk.Pages.sum(Lk.Pages.leaf(1n, fs, L.U(a), y, deep))) == Lk.Long.of(_) : U32}
      page.long(Lk.Page.of(fs, Lk.Layout.places(y)), L.U(a), Lk.Layout.at(y, L.U(a)), deep)

def long.pair(+l: Lk.Pages, +h: Lk.Pages, c: Two(l, h)) -> {Long(Lk.Pages.sum(Lk.Pages.pair(l, h))) == Lk.Long.add(Long(Lk.Pages.sum(l)), Long(Lk.Pages.sum(h))) : U32}:
  match c:
    case Inl{v}:
      (a, b) = v
      %Equal.sym(Lk.Pages, l, Lk.Pages.none{}, a) : {Long(Lk.Pages.sum(Lk.Pages.pair(_, h))) == Lk.Long.add(Long(Lk.Pages.sum(_)), Long(Lk.Pages.sum(h))) : U32}
      %Equal.sym(Lk.Pages, h, Lk.Pages.none{}, b) : {Long(Lk.Pages.sum(Lk.Pages.pair(Lk.Pages.none{}, _))) == Lk.Long.add(Long(Lk.Pages.sum(Lk.Pages.none{})), Long(Lk.Pages.sum(_))) : U32}
      {==}
    case Inr{e}:
      Equal.trans(U32, Long(Lk.Pages.sum(Lk.Pages.pair(l, h))), Long(Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h))), Lk.Long.add(Long(Lk.Pages.sum(l)), Long(Lk.Pages.sum(h))),
        Equal.cong(Lk.Pages, U32, u => Long(Lk.Pages.sum(u)), Lk.Pages.pair(l, h), Lk.Pages.node{Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h)), l, h}, e), long.add(Lk.Pages.sum(l), Lk.Pages.sum(h)))

# FACT: the sum at the tree has their size, up to 2^26
def long(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +g: R.Good(d, n, a, y, deep, t)) -> {Long(Lk.Pages.sum(t)) == Lk.Long.of(P.Exact(P.Of(d, t, a, y, Nil{}))) : U32}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {Long(Lk.Pages.sum(_)) == Lk.Long.of(P.Exact(P.Of(0n, _, a, y, Nil{}))) : U32}
      long.leaf(n, Lk.Pages.funcs(t), a, y, deep)
    case 1n++e:
      +q = good.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +z = Nat.add(a, R.Two(e))
      +gl = good.lo(e, n, a, y, deep, t, g)
      +u = P.Exact(P.Of(e, lo, a, y, Nil{}))
      +v = P.Exact(P.Of(e, hi, z, y, Nil{}))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, Nil{}), P.Of(e, lo, a, y, P.Of(e, hi, z, y, Nil{})), P.node.parts(e, n, a, y, deep, t, Nil{}, q)) : {Long(Lk.Pages.sum(t)) == Lk.Long.of(P.Exact(_)) : U32}
      %Equal.sym(Nat, P.Exact(P.Of(e, lo, a, y, P.Of(e, hi, z, y, Nil{}))), Nat.add(u, v), exact(e, n, a, y, deep, lo, P.Of(e, hi, z, y, Nil{}), gl)) : {Long(Lk.Pages.sum(t)) == Lk.Long.of(_) : U32}
      %Lo.add(u, v) : {Long(Lk.Pages.sum(t)) == _ : U32}
      %long(e, n, a, y, deep, lo, gl) : {Long(Lk.Pages.sum(t)) == Lk.Long.add(_, Lk.Long.of(v)) : U32}
      %long(e, Nat.sub(n, Lk.Pages.half(e)), z, y, deep, hi, good.hi(e, n, a, y, deep, t, g)) : {Long(Lk.Pages.sum(t)) == Lk.Long.add(Long(Lk.Pages.sum(lo)), _) : U32}
      Equal.trans(U32, Long(Lk.Pages.sum(t)), Long(Lk.Pages.sum(Lk.Pages.pair(lo, hi))), Lk.Long.add(Long(Lk.Pages.sum(lo)), Long(Lk.Pages.sum(hi))), Equal.cong(Lk.Pages, U32, x => Long(Lk.Pages.sum(x)), t, Lk.Pages.pair(lo, hi), q), long.pair(lo, hi, two.is(lo, hi)))
