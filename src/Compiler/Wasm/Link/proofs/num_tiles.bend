# Link: the pages of a tree as parts
# ==================================
#
# A good tree (num_tree) has the first n pages, and each one has 2^w numbers. As parts they
# follow each other without a gap. t: a tree of the depth d whose first page is a; r: the
# parts after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../shared/proofs/access.bend as A
import ../../Object/impl.bend as Ob
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../../Shared/proofs/nat.bend as T
import ./num_tree.bend as R
import ./num_cells.bend as C
import ./num_slots.bend as L
import ./num_parts.bend as P
import ./num_long.bend as Lo
import ../../../../Shared/proofs/split.bend as By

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

# FACT: the pages follow each other without a gap
def chain(d: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +hd: {Nat.is_le(d, 32n) == True{} : Bool}, g: R.Good(d, n, a, P.Lay(r0, w), deep, t), +h: P.Chain(r, P.At(r0, w, Nat.add(a, Num(d, n))))) ->
  P.Chain(P.Of(d, t, a, P.Lay(r0, w), r), P.At(r0, w, a)):
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), P.Lay(r0, w), deep), g) : P.Chain(P.Of(0n, _, a, P.Lay(r0, w), r), P.At(r0, w, a))
      By.nat(n, n2 => @h2: P.Chain(r, P.At(r0, w, Nat.add(a, Num(0n, n2)))) -> P.Chain(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), P.Lay(r0, w), deep), a, P.Lay(r0, w), r), P.At(r0, w, a)), h2 => (%K.add.zero(a) : P.Chain(r, P.At(r0, w, _)); h2), +m => h2 => (P.lay.at(r0, w, a), (%Equal.sym(Nat, L.Len(Lk.Page.slots(Lk.Page.of(Lk.Pages.funcs(t), w))), R.Two(w), C.page.len(Lk.Pages.funcs(t), w)) : P.Chain(r, Nat.add(P.At(r0, w, a), _)); (%P.at.more(r0, w, a, 1n) : P.Chain(r, _); (%T.min.zero(m) : P.Chain(r, P.At(r0, w, Nat.add(a, 1n+_))); h2)))))(h)
    case 1n++e:
      (p, k) = g
      (gl, gh) = k
      +he = R.le.pred(e, 32n, hd)
      +hi = Lk.Pages.hi(t)
      +z = R.Two(e)
      +g2 = {(%R.half.two(e, hd) : R.Good(e, Nat.sub(n, _), Nat.add(a, z), P.Lay(r0, w), deep, hi); gh) : R.Good(e, Nat.sub(n, z), Nat.add(a, z), P.Lay(r0, w), deep, hi)}
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, P.Lay(r0, w), r), P.Of(e, Lk.Pages.lo(t), a, P.Lay(r0, w), P.Of(e, hi, Nat.add(a, z), P.Lay(r0, w), r)), P.node.parts(e, n, a, P.Lay(r0, w), deep, t, r, p)) : P.Chain(_, P.At(r0, w, a))
      chain(e, n, a, r0, w, deep, Lk.Pages.lo(t), P.Of(e, hi, Nat.add(a, z), P.Lay(r0, w), r), he, gl,
        By.bool(Nat.is_le(z, n), b => @+eb: {Nat.is_le(R.Two(e), n) == b : Bool} -> P.Chain(P.Of(e, hi, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), P.At(r0, w, Nat.add(a, Num(e, n)))), +eb => (%Equal.sym(Nat, Num(e, n), R.Two(e), min.ge(R.Two(e), n, eb)) : P.Chain(P.Of(e, hi, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), P.At(r0, w, Nat.add(a, _))); chain(e, Nat.sub(n, z), Nat.add(a, z), r0, w, deep, hi, r, he, g2, (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(e)), Num(e, Nat.sub(n, R.Two(e)))), Nat.add(a, Nat.add(R.Two(e), Num(e, Nat.sub(n, R.Two(e))))), K.add.assoc(a, R.Two(e), Num(e, Nat.sub(n, R.Two(e))))) : P.Chain(r, P.At(r0, w, _)); (%min.ge(R.Two(e), n, eb) : P.Chain(r, P.At(r0, w, Nat.add(a, Nat.add(_, Num(e, Nat.sub(n, R.Two(e))))))); (%num.split(e, n) : P.Chain(r, P.At(r0, w, Nat.add(a, _))); h))))), +eb => (%Equal.sym(P.Ps(), P.Of(e, hi, Nat.add(a, R.Two(e)), P.Lay(r0, w), r), r, zero.parts(e, Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, hi, r, (%sub.no(R.Two(e), n, eb) : R.Good(e, _, Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, hi); g2))) : P.Chain(_, P.At(r0, w, Nat.add(a, Num(e, n)))); %K.add.zero(Num(e, n)) : P.Chain(r, P.At(r0, w, Nat.add(a, _))); %sub.no(R.Two(e), n, eb) : P.Chain(r, P.At(r0, w, Nat.add(a, Nat.add(Num(e, n), Num(e, _))))); %num.split(e, n) : P.Chain(r, P.At(r0, w, Nat.add(a, _))); h))({==}))

# How many numbers
# ----------------

def times2.zero(w: Nat) -> {Q.times2(w, 0n) == 0n : Nat}:
  match w:
    case 0n:
      {==}
    case 1n+p:
      times2.zero(p)

# FACT: each page has 2^w numbers
def total(d: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +hd: {Nat.is_le(d, 32n) == True{} : Bool}, g: R.Good(d, n, a, P.Lay(r0, w), deep, t)) -> {P.Total(P.Of(d, t, a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(d, n)), P.Total(r)) : Nat}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), P.Lay(r0, w), deep), g) : {P.Total(P.Of(0n, _, a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(0n, n)), P.Total(r)) : Nat}
      By.nat(n, n2 => {P.Total(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), P.Lay(r0, w), deep), a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(0n, n2)), P.Total(r)) : Nat}, (%Equal.sym(Nat, Q.times2(w, 0n), 0n, times2.zero(w)) : {P.Total(r) == Nat.add(_, P.Total(r)) : Nat}; {==}), +m => (%Equal.sym(Nat, L.Len(Lk.Page.slots(Lk.Page.of(Lk.Pages.funcs(t), w))), R.Two(w), C.page.len(Lk.Pages.funcs(t), w)) : {Nat.add(_, P.Total(r)) == Nat.add(Q.times2(w, 1n+Nat.min(m, 0n)), P.Total(r)) : Nat}; %Equal.sym(Nat, Nat.min(m, 0n), 0n, T.min.zero(m)) : {Nat.add(R.Two(w), P.Total(r)) == Nat.add(Q.times2(w, 1n+_), P.Total(r)) : Nat}; {==}))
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

# FACT: the sum at the tree is that of its pages
def sum(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), g: R.Good(d, n, a, y, deep, t)) -> {P.Sum(P.Of(d, t, a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(t)), P.Sum(r)) : Lk.Sum}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {P.Sum(P.Of(0n, _, a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(_)), P.Sum(r)) : Lk.Sum}
      By.nat(n, n2 => {P.Sum(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep), a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep))), P.Sum(r)) : Lk.Sum}, Equal.sym(Lk.Sum, P.Plus(P.Zero(), P.Sum(r)), P.Sum(r), P.sum.zero(r)), _ => {\{Lk.Page: _ => _ => _ => \{Lk.Sum: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @g2: Lk.Page -> @x2: Lk.Sum -> {P.Plus(Lk.Slots.sum(Lk.Page.slots(g2), Lk.Layout.at(y, L.U(a))), x2) == P.Plus(P.Core(Lk.Page.sum(g2, L.U(a), Lk.Layout.at(y, L.U(a)), deep)), x2) : Lk.Sum}}(Lk.Page.of(Lk.Pages.funcs(t), Lk.Layout.places(y)), P.Sum(r)))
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
      %Equal.sym(Lk.Sum, P.Core(Lk.Pages.sum(t)), P.Plus(x, u), Equal.trans(Lk.Sum, P.Core(Lk.Pages.sum(t)), P.Core(Lk.Pages.sum(Lk.Pages.pair(lo, hi))), P.Plus(x, u), Equal.cong(Lk.Pages, Lk.Sum, v => P.Core(Lk.Pages.sum(v)), t, Lk.Pages.pair(lo, hi), q), {\{Lk.Pages.none: \{Lk.Pages.none: {==}; \{Lk.Pages.page: +s2 => _ => P.core.add(Lk.Sum.zero(), s2); \{Lk.Pages.node: +s2 => _ => _ => P.core.add(Lk.Sum.zero(), s2); \{}}}}; \{Lk.Pages.page: +s2 => _ => \{Lk.Pages.none: P.core.add(s2, Lk.Sum.zero()); \{Lk.Pages.page: +u2 => _ => P.core.add(s2, u2); \{Lk.Pages.node: +u2 => _ => _ => P.core.add(s2, u2); \{}}}}; \{Lk.Pages.node: +s2 => _ => _ => \{Lk.Pages.none: P.core.add(s2, Lk.Sum.zero()); \{Lk.Pages.page: +u2 => _ => P.core.add(s2, u2); \{Lk.Pages.node: +u2 => _ => _ => P.core.add(s2, u2); \{}}}}; \{}}}} : @l2: Lk.Pages -> @h2: Lk.Pages -> {P.Core(Lk.Pages.sum(Lk.Pages.pair(l2, h2))) == P.Plus(P.Core(Lk.Pages.sum(l2)), P.Core(Lk.Pages.sum(h2))) : Lk.Sum}}(lo, hi))) :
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

def knows.pair(l: Lk.Pages, h: Lk.Pages, el: Knows(l), eh: Knows(h)) -> Knows(Lk.Pages.pair(l, h)):
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      {==}
    case Lk.Pages.none{} Lk.Pages.page{+s, +p}:
      knows.two(l, h, el, eh)
    case Lk.Pages.none{} Lk.Pages.node{+s, +x, +y}:
      knows.two(l, h, el, eh)
    case Lk.Pages.page{+s, +p} +u:
      match u:
        case Lk.Pages.none{}:
          knows.two(Lk.Pages.page{s, p}, u, el, eh)
        case Lk.Pages.page{+v, +q}:
          knows.two(Lk.Pages.page{s, p}, u, el, eh)
        case Lk.Pages.node{+v, +x2, +y2}:
          knows.two(Lk.Pages.page{s, p}, u, el, eh)
    case Lk.Pages.node{+s, +x, +y} +u:
      match u:
        case Lk.Pages.none{}:
          knows.two(Lk.Pages.node{s, x, y}, u, el, eh)
        case Lk.Pages.page{+v2, +q2}:
          knows.two(Lk.Pages.node{s, x, y}, u, el, eh)
        case Lk.Pages.node{+v2, +x3, +y3}:
          knows.two(Lk.Pages.node{s, x, y}, u, el, eh)

# FACT
def knows(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, g: R.Good(d, n, a, y, deep, t)) -> Knows(t):
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : Knows(_)
      By.nat(n, n2 => Knows(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep)), {==}, _ => {\{Lk.Page: _ => _ => _ => {==}; \{}} : @g2: Lk.Page -> {Lk.Sum.over(Lk.Page.sum(g2, L.U(a), Lk.Layout.at(y, L.U(a)), deep)) == Fl(Lk.Page.over(g2)) : Nat}}(Lk.Page.of(Lk.Pages.funcs(t), Lk.Layout.places(y))))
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

def plain.pair(+l: Lk.Pages, +h: Lk.Pages) -> {Plain(Lk.Pages.pair(l, h)) == Then(Plain(l), Plain(h)) : R.Fns()}:
  {\{Inl: \{Tuple: a => b => (%Equal.sym(Lk.Pages, l, Lk.Pages.none{}, a) : {Plain(Lk.Pages.pair(_, h)) == Then(Plain(_), Plain(h)) : R.Fns()}; %Equal.sym(Lk.Pages, h, Lk.Pages.none{}, b) : {Plain(Lk.Pages.pair(Lk.Pages.none{}, _)) == Then(Plain(Lk.Pages.none{}), Plain(_)) : R.Fns()}; {==}); \{}}; \{Inr: e => Equal.cong(Lk.Pages, R.Fns(), u => Plain(u), Lk.Pages.pair(l, h), Lk.Pages.node{Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h)), l, h}, e); \{}}} : @c2: Two(l, h) -> {Plain(Lk.Pages.pair(l, h)) == Then(Plain(l), Plain(h)) : R.Fns()}}(two.is(l, h))

# FACT: the functions without a place in a good tree are those of its two sides
def plain.node(+t: Lk.Pages, q: {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}) -> {Plain(t) == Then(Plain(Lk.Pages.lo(t)), Plain(Lk.Pages.hi(t))) : R.Fns()}:
  Equal.trans(R.Fns(), Plain(t), Plain(Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t))), Then(Plain(Lk.Pages.lo(t)), Plain(Lk.Pages.hi(t))), Equal.cong(Lk.Pages, R.Fns(), u => Plain(u), t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), q),
    plain.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)))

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

# FACT: the linker finds all functions without a place
def over(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: R.Fns(), +g: R.Good(d, n, a, y, deep, t)) -> {Lk.Pages.over(t, r) == Then(Plain(t), r) : R.Fns()}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {Lk.Pages.over(_, r) == Then(Plain(_), r) : R.Fns()}
      By.nat(n, n2 => {Lk.Pages.over(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep), r) == Then(Plain(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep)), r) : R.Fns()}, {==}, _ => {==})
    case 1n++e:
      +q = good.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      %Equal.sym(R.Fns(), Plain(t), Then(Plain(lo), Plain(hi)), plain.node(t, q)) : {Lk.Pages.over(t, r) == Then(_, r) : R.Fns()}
      Equal.trans(R.Fns(), Lk.Pages.over(t, r), Lk.Pages.over(Lk.Pages.pair(lo, hi), r), Then(Then(Plain(lo), Plain(hi)), r), Equal.cong(Lk.Pages, R.Fns(), u => Lk.Pages.over(u, r), t, Lk.Pages.pair(lo, hi), q), {\{Inl: \{Tuple: a2 => b => (%Equal.sym(Lk.Pages, lo, Lk.Pages.none{}, a2) : {Lk.Pages.over(Lk.Pages.pair(_, hi), r) == Then(Then(Plain(_), Plain(hi)), r) : R.Fns()}; %Equal.sym(Lk.Pages, hi, Lk.Pages.none{}, b) : {Lk.Pages.over(Lk.Pages.pair(Lk.Pages.none{}, _), r) == Then(Then(Plain(Lk.Pages.none{}), Plain(_)), r) : R.Fns()}; {==}); \{}}; \{Inr: +e2 => (+s = Lk.Sum.add(Lk.Pages.sum(lo), Lk.Pages.sum(hi)); %Equal.sym(Lk.Pages, Lk.Pages.pair(lo, hi), Lk.Pages.node{s, lo, hi}, e2) : {Lk.Pages.over(_, r) == Then(Then(Plain(lo), Plain(hi)), r) : R.Fns()}; By.bool.of(Nat.is_eq(Lk.Sum.over(s), 0n), b2 => {Lk.Leaving.if(Bool.not(b2), r, q2 => Lk.Pages.over(lo, Lk.Pages.over(hi, q2))) == Then(Then(Plain(lo), Plain(hi)), r) : R.Fns()}, eb => (%Equal.sym(R.Fns(), Then(Plain(lo), Plain(hi)), Nil{}, {\{Nil: h2 => {==}; \{Con: +w941 => +rest => h2 => K.ff({Con{w941, rest} == Nil{} : R.Fns()}, Equal.cong(Nat, Bool, n22 => Nat.is_eq(n22, 0n), 1n+Fl(rest), 0n, h2)); \{}}} : @xs2: R.Fns() -> @h2: {Fl(xs2) == 0n : Nat} -> {xs2 == Nil{} : R.Fns()}}(Then(Plain(lo), Plain(hi)), Equal.trans(Nat, Fl(Then(Plain(lo), Plain(hi))), Lk.Sum.over(s), 0n, Equal.sym(Nat, Lk.Sum.over(s), Fl(Then(Plain(lo), Plain(hi))), (%e2 : Knows(_); (%q : Knows(_); knows(1n+e, n, a, y, deep, t, g)))), K.eq.nat(Lk.Sum.over(s), 0n, eb)))) : {r == Then(_, r) : R.Fns()}; {==}), eb => Equal.trans(R.Fns(), Lk.Pages.over(lo, Lk.Pages.over(hi, r)), Then(Plain(lo), Lk.Pages.over(hi, r)), Then(Then(Plain(lo), Plain(hi)), r), over(e, n, a, y, deep, Lk.Pages.lo(t), Lk.Pages.over(Lk.Pages.hi(t), r), good.lo(e, n, a, y, deep, t, g)), (%Equal.sym(R.Fns(), Lk.Pages.over(hi, r), Then(Plain(hi), r), over(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), r, good.hi(e, n, a, y, deep, t, g))) : {Then(Plain(lo), _) == Then(Then(Plain(lo), Plain(hi)), r) : R.Fns()}; Equal.sym(R.Fns(), Then(Then(Plain(lo), Plain(hi)), r), Then(Plain(lo), Then(Plain(hi), r)), then.assoc(Plain(lo), Plain(hi), r)))))); \{}}} : @c2: Two(lo, hi) -> {Lk.Pages.over(Lk.Pages.pair(lo, hi), r) == Then(Then(Plain(lo), Plain(hi)), r) : R.Fns()}}(two.is(lo, hi)))

def into.fill(xs: L.Ss(), ys: L.Ss(), -f: Lk.Func, h: C.Into(f, xs, ys)) -> {L.Fill(ys) == 1n+L.Fill(xs) : Nat}:
  match xs ys:
    case Nil{} _:
      Empty.absurd({L.Fill(ys) == 1n : Nat}, h)
    case Con{_, _} Nil{}:
      Empty.absurd({0n == 1n+L.Fill(xs) : Nat}, h)
    case Con{+x, +xr} Con{+y, +yr}:
      match h:
        case Inl{v}:
          (e, i) = v
          %e : {L.Fill(Con{_, yr}) == 1n+L.Fill(xs) : Nat}
          {\{Lk.Slot.free: into.fill(xr, yr, f, i); \{Lk.Slot.fn: _ => Equal.cong(Nat, Nat, n => 1n+n, L.Fill(yr), 1n+L.Fill(xr), into.fill(xr, yr, f, i)); \{}}} : @x2: Lk.Slot -> {L.Fill(Con{x2, yr}) == 1n+L.Fill(Con{x2, xr}) : Nat}}(x)
        case Inr{v}:
          (e, r) = v
          (g, q) = r
          %Equal.sym(Lk.Slot, x, Lk.Slot.free{}, e) : {L.Fill(ys) == 1n+L.Fill(Con{_, xr}) : Nat}
          %Equal.sym(Lk.Slot, y, Lk.Slot.fn{f}, g) : {L.Fill(Con{_, yr}) == 1n+L.Fill(Con{Lk.Slot.free{}, xr}) : Nat}
          %q : {L.Fill(Con{Lk.Slot.fn{f}, _}) == 1n+L.Fill(Con{Lk.Slot.free{}, xr}) : Nat}
          {==}

# the functions of a page that is being filled: at its numbers, without a place, or not yet
def page.filled(g: Lk.Page) -> Nat:
  match g:
    case Lk.Page{_, ss, os}:
      Nat.add(L.Fill(ss), Fl(os))

def lay.fill(+gs: R.Fns(), +w: Nat, +fs: R.Fns(), +cs: Lk.Cells, +os: R.Fns()) -> {page.filled(Lk.Page.lay(gs, w, fs, cs, os)) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), Fl(gs))) : Nat}:
  match gs:
    case Nil{}:
      Equal.cong(Nat, Nat, n => Nat.add(L.Fill(Lk.Cells.slots(w, cs, gs)), n), Fl(os), Nat.add(Fl(os), 0n), Equal.sym(Nat, Nat.add(Fl(os), 0n), Fl(os), K.add.zero(Fl(os))))
    case Con{+f, +rest}:
      {\{Inl: \{Tuple: +t2 => \{Tuple: i => e => (%Equal.sym(Lk.Page, Lk.Page.lay(gs, w, fs, cs, os), Lk.Page.lay(rest, w, fs, t2, os), e) : {page.filled(_) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat}; Equal.trans(Nat, page.filled(Lk.Page.lay(rest, w, fs, t2, os)), Nat.add(L.Fill(Lk.Cells.slots(w, t2, Nil{})), Nat.add(Fl(os), Fl(rest))), Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))), lay.fill(rest, w, fs, t2, os), (%Equal.sym(Nat, L.Fill(Lk.Cells.slots(w, t2, Nil{})), 1n+L.Fill(Lk.Cells.slots(w, cs, Nil{})), into.fill(Lk.Cells.slots(w, cs, Nil{}), Lk.Cells.slots(w, t2, Nil{}), f, i)) : {Nat.add(_, Nat.add(Fl(os), Fl(rest))) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat}; C.sum.slot(True{}, L.Fill(Lk.Cells.slots(w, cs, Nil{})), Fl(os), Fl(rest))))); \{}}; \{}}; \{Inr: e => (%Equal.sym(Lk.Page, Lk.Page.lay(gs, w, fs, cs, os), Lk.Page.lay(rest, w, fs, cs, Con{f, os}), e) : {page.filled(_) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat}; Equal.trans(Nat, page.filled(Lk.Page.lay(rest, w, fs, cs, Con{f, os})), Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(1n+Fl(os), Fl(rest))), Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))), lay.fill(rest, w, fs, cs, Con{f, os}), C.sum.over(True{}, L.Fill(Lk.Cells.slots(w, cs, Nil{})), Fl(os), Fl(rest)))); \{}}} : @h2: C.Step(f, rest, w, fs, cs, os, Lk.Page.lay(gs, w, fs, cs, os)) -> {page.filled(Lk.Page.lay(gs, w, fs, cs, os)) == Nat.add(L.Fill(Lk.Cells.slots(w, cs, Nil{})), Nat.add(Fl(os), 1n+Fl(rest))) : Nat}}(C.step(f, rest, w, fs, cs, os))

def free.fill(n: Nat, +r: L.Ss()) -> {L.Fill(Lk.Cells.slots(n, Lk.Cells.free{}, r)) == L.Fill(r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, L.Fill(Lk.Cells.slots(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, r))), L.Fill(Lk.Cells.slots(p, Lk.Cells.free{}, r)), L.Fill(r), free.fill(p, Lk.Cells.slots(p, Lk.Cells.free{}, r)), free.fill(p, r))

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
      By.nat(n, n2 => {Nat.add(P.Fill(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep), a, y, r)), Fl(Plain(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep)))) == Nat.add(Fl(Lk.Pages.funcs(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep))), P.Fill(r)) : Nat}, K.add.zero(P.Fill(r)), _ => (+g2 = Lk.Page.of(Lk.Pages.funcs(t), Lk.Layout.places(y)); %Equal.sym(R.Fns(), Lk.Page.funcs(g2), Lk.Pages.funcs(t), R.of.funcs(Lk.Pages.funcs(t), Lk.Layout.places(y))) : {Nat.add(Nat.add(L.Fill(Lk.Page.slots(g2)), P.Fill(r)), Fl(Lk.Page.over(g2))) == Nat.add(Fl(_), P.Fill(r)) : Nat}; %Equal.trans(Nat, page.filled(Lk.Page.lay(Lk.Pages.funcs(t), Lk.Layout.places(y), Lk.Pages.funcs(t), Lk.Cells.free{}, Nil{})), Nat.add(L.Fill(Lk.Cells.slots(Lk.Layout.places(y), Lk.Cells.free{}, Nil{})), Fl(Lk.Pages.funcs(t))), Fl(Lk.Pages.funcs(t)), lay.fill(Lk.Pages.funcs(t), Lk.Layout.places(y), Lk.Pages.funcs(t), Lk.Cells.free{}, Nil{}), Equal.cong(Nat, Nat, n3 => Nat.add(n3, Fl(Lk.Pages.funcs(t))), L.Fill(Lk.Cells.slots(Lk.Layout.places(y), Lk.Cells.free{}, Nil{})), 0n, free.fill(Lk.Layout.places(y), Nil{}))) : {Nat.add(Nat.add(L.Fill(Lk.Page.slots(g2)), P.Fill(r)), Fl(Lk.Page.over(g2))) == Nat.add(_, P.Fill(r)) : Nat}; filled.is(g2, P.Fill(r))))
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

# FACT: the names of the pages, then those of the parts after them
def exact(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +g: R.Good(d, n, a, y, deep, t)) -> {P.Exact(P.Of(d, t, a, y, r)) == Nat.add(P.Exact(P.Of(d, t, a, y, Nil{})), P.Exact(r)) : Nat}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {P.Exact(P.Of(0n, _, a, y, r)) == Nat.add(P.Exact(P.Of(0n, _, a, y, Nil{})), P.Exact(r)) : Nat}
      By.nat(n, n2 => {P.Exact(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep), a, y, r)) == Nat.add(P.Exact(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep), a, y, Nil{})), P.Exact(r)) : Nat}, {==}, _ => (+x = L.Exact(Lk.Page.slots(Lk.Page.of(Lk.Pages.funcs(t), Lk.Layout.places(y))), Lk.Layout.at(y, L.U(a))); %Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : {Nat.add(x, P.Exact(r)) == Nat.add(_, P.Exact(r)) : Nat}; {==}))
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

# FACT: the sum at the tree has their size, up to 2^26
def long(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +g: R.Good(d, n, a, y, deep, t)) -> {Long(Lk.Pages.sum(t)) == Lk.Long.of(P.Exact(P.Of(d, t, a, y, Nil{}))) : U32}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), L.U(a), y, deep), g) : {Long(Lk.Pages.sum(_)) == Lk.Long.of(P.Exact(P.Of(0n, _, a, y, Nil{}))) : U32}
      By.nat(n, n2 => {Long(Lk.Pages.sum(Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep))) == Lk.Long.of(P.Exact(P.Of(0n, Lk.Pages.leaf(n2, Lk.Pages.funcs(t), L.U(a), y, deep), a, y, Nil{}))) : U32}, {==}, _ => (+x2 = L.Exact(Lk.Page.slots(Lk.Page.of(Lk.Pages.funcs(t), Lk.Layout.places(y))), Lk.Layout.at(y, L.U(a))); %Equal.sym(Nat, Nat.add(x2, 0n), x2, K.add.zero(x2)) : {Long(Lk.Pages.sum(Lk.Pages.leaf(1n, Lk.Pages.funcs(t), L.U(a), y, deep))) == Lk.Long.of(_) : U32}; {\{Lk.Page: _ => +ss => _ => L.names.long(ss, Lk.Layout.at(y, L.U(a))); \{}} : @g2: Lk.Page -> {Long(Lk.Page.sum(g2, L.U(a), Lk.Layout.at(y, L.U(a)), deep)) == Lk.Long.of(L.Exact(Lk.Page.slots(g2), Lk.Layout.at(y, L.U(a)))) : U32}}(Lk.Page.of(Lk.Pages.funcs(t), Lk.Layout.places(y)))))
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
      Equal.trans(U32, Long(Lk.Pages.sum(t)), Long(Lk.Pages.sum(Lk.Pages.pair(lo, hi))), Lk.Long.add(Long(Lk.Pages.sum(lo)), Long(Lk.Pages.sum(hi))), Equal.cong(Lk.Pages, U32, x => Long(Lk.Pages.sum(x)), t, Lk.Pages.pair(lo, hi), q), {\{Inl: \{Tuple: a2 => b => (%Equal.sym(Lk.Pages, lo, Lk.Pages.none{}, a2) : {Long(Lk.Pages.sum(Lk.Pages.pair(_, hi))) == Lk.Long.add(Long(Lk.Pages.sum(_)), Long(Lk.Pages.sum(hi))) : U32}; %Equal.sym(Lk.Pages, hi, Lk.Pages.none{}, b) : {Long(Lk.Pages.sum(Lk.Pages.pair(Lk.Pages.none{}, _))) == Lk.Long.add(Long(Lk.Pages.sum(Lk.Pages.none{})), Long(Lk.Pages.sum(_))) : U32}; {==}); \{}}; \{Inr: e2 => Equal.trans(U32, Long(Lk.Pages.sum(Lk.Pages.pair(lo, hi))), Long(Lk.Sum.add(Lk.Pages.sum(lo), Lk.Pages.sum(hi))), Lk.Long.add(Long(Lk.Pages.sum(lo)), Long(Lk.Pages.sum(hi))), Equal.cong(Lk.Pages, U32, u2 => Long(Lk.Pages.sum(u2)), Lk.Pages.pair(lo, hi), Lk.Pages.node{Lk.Sum.add(Lk.Pages.sum(lo), Lk.Pages.sum(hi)), lo, hi}, e2), long.add(Lk.Pages.sum(lo), Lk.Pages.sum(hi))); \{}}} : @c2: Two(lo, hi) -> {Long(Lk.Pages.sum(Lk.Pages.pair(lo, hi))) == Lk.Long.add(Long(Lk.Pages.sum(lo)), Long(Lk.Pages.sum(hi))) : U32}}(two.is(lo, hi)))
