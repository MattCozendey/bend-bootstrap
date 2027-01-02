# Link: the pages of a tree as parts
# ==================================
#
# A good tree (num_tree) has the first n pages, and each one has 2^w numbers. As parts they
# follow each other without a gap. t: a tree of the depth d whose first page is a; r: the
# parts after it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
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
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/double.bend as Dou
import ./num_moving.bend as Snum_mo
import ./terms.bend as Te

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
      %min.split(y, m, w) : {1n+Nat.min(m, Nat.add(y, w)) == 1n+_ : Nat}
      {==}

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
      -t1 = P.Of(e, Lk.Pages.hi(t), Nat.add(a, R.Two(e)), y, r)
      Equal.trans(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, Lk.Pages.lo(t), a, y, t1), r, P.node.parts(e, 0n, a, y, deep, t, r, h),
        (%Equal.sym(P.Ps(), t1, r, zero.parts(e, Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), r, gh)) : {P.Of(e, Lk.Pages.lo(t), a, y, _) == r : P.Ps()};
         zero.parts(e, a, y, deep, Lk.Pages.lo(t), r, gl)))

# FACT: the pages follow each other without a gap
def chain(d: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +hd: K.Yes(Nat.is_le(d, 32n)), g: R.Good(d, n, a, P.Lay(r0, w), deep, t), +h: P.Chain(r, P.At(r0, w, Nat.add(a, Num(d, n))))) ->
  P.Chain(P.Of(d, t, a, P.Lay(r0, w), r), P.At(r0, w, a)):
  match d:
    case 0n:
      +t1 = Lk.Pages.funcs(t)
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, t1, Su.U(a), P.Lay(r0, w), deep), g) : P.Chain(P.Of(0n, _, a, P.Lay(r0, w), r), P.At(r0, w, a))
      By.nat(n, n2 => @h2: P.Chain(r, P.At(r0, w, Nat.add(a, Num(0n, n2)))) -> P.Chain(P.Of(0n, Lk.Pages.leaf(n2, t1, Su.U(a), P.Lay(r0, w), deep), a, P.Lay(r0, w), r), P.At(r0, w, a)), h2 => (%K.add.zero(a) : P.Chain(r, P.At(r0, w, _)); h2), m => h2 => (P.lay.at(r0, w, a), (%Equal.sym(Nat, L.Len(Lk.Page.slots(Lk.Page.of(t1, w))), R.Two(w), C.page.len(t1, w)) : P.Chain(r, Nat.add(P.At(r0, w, a), _)); (%{(%Equal.sym(Nat, Q.times2(w, Nat.add(a, 1n)), Nat.add(Q.times2(w, a), Q.times2(w, 1n)), Dou.times2.sum(w, a, 1n)) : {Nat.add(r0, _) == Nat.add(P.At(r0, w, a), Q.times2(w, 1n)) : Nat}; Equal.sym(Nat, Nat.add(Nat.add(r0, Q.times2(w, a)), Q.times2(w, 1n)), Nat.add(r0, Nat.add(Q.times2(w, a), Q.times2(w, 1n))), K.add.assoc(r0, Q.times2(w, a), Q.times2(w, 1n)))) : {P.At(r0, w, Nat.add(a, 1n)) == Nat.add(P.At(r0, w, a), Q.times2(w, 1n)) : Nat}} : P.Chain(r, _); (%T.min.zero(m) : P.Chain(r, P.At(r0, w, Nat.add(a, 1n+_))); h2)))))(h)
    case 1n++e:
      (p, k) = g
      (gl, gh) = k
      -t3 = Nat.sub(n, R.Two(e))
      +he = K.le.pred(e, 32n, hd)
      +hi = Lk.Pages.hi(t)
      -t2 = P.Of(e, hi, Nat.add(a, R.Two(e)), P.Lay(r0, w), r)
      +z = R.Two(e)
      +t4 = P.Of(e, hi, Nat.add(a, z), P.Lay(r0, w), r)
      +g2 = {(%R.half.two(e, hd) : R.Good(e, Nat.sub(n, _), Nat.add(a, z), P.Lay(r0, w), deep, hi); gh) : R.Good(e, Nat.sub(n, z), Nat.add(a, z), P.Lay(r0, w), deep, hi)}
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, P.Lay(r0, w), r), P.Of(e, Lk.Pages.lo(t), a, P.Lay(r0, w), t4), P.node.parts(e, n, a, P.Lay(r0, w), deep, t, r, p)) : P.Chain(_, P.At(r0, w, a))
      chain(e, n, a, r0, w, deep, Lk.Pages.lo(t), t4, he, gl,
        By.bool(Nat.is_le(z, n), b => @+eb: {Nat.is_le(R.Two(e), n) == b : Bool} -> P.Chain(t2, P.At(r0, w, Nat.add(a, Num(e, n)))), +eb => (%Equal.sym(Nat, Num(e, n), R.Two(e), K.min.far(n, R.Two(e), eb)) : P.Chain(t2, P.At(r0, w, Nat.add(a, _))); chain(e, Nat.sub(n, z), Nat.add(a, z), r0, w, deep, hi, r, he, g2, (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(e)), Num(e, t3)), Nat.add(a, Nat.add(R.Two(e), Num(e, t3))), K.add.assoc(a, R.Two(e), Num(e, t3))) : P.Chain(r, P.At(r0, w, _)); (%K.min.far(n, R.Two(e), eb) : P.Chain(r, P.At(r0, w, Nat.add(a, Nat.add(_, Num(e, t3))))); (%num.split(e, n) : P.Chain(r, P.At(r0, w, Nat.add(a, _))); h))))), +eb => (%Equal.sym(P.Ps(), t2, r, zero.parts(e, Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, hi, r, (%K.sub.no(R.Two(e), n, eb) : R.Good(e, _, Nat.add(a, R.Two(e)), P.Lay(r0, w), deep, hi); g2))) : P.Chain(_, P.At(r0, w, Nat.add(a, Num(e, n)))); %K.add.zero(Num(e, n)) : P.Chain(r, P.At(r0, w, Nat.add(a, _))); %K.sub.no(R.Two(e), n, eb) : P.Chain(r, P.At(r0, w, Nat.add(a, Nat.add(Num(e, n), Num(e, _))))); %num.split(e, n) : P.Chain(r, P.At(r0, w, Nat.add(a, _))); h))({==}))

# How many numbers
# ----------------

# FACT: each page has 2^w numbers
def total(d: Nat, +n: Nat, +a: Nat, +r0: Nat, +w: Nat, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +hd: K.Yes(Nat.is_le(d, 32n)), g: R.Good(d, n, a, P.Lay(r0, w), deep, t)) -> {P.Total(P.Of(d, t, a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(d, n)), P.Total(r)) : Nat}:
  match d:
    case 0n:
      +t1 = Lk.Pages.funcs(t)
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, t1, Su.U(a), P.Lay(r0, w), deep), g) : {P.Total(P.Of(0n, _, a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(0n, n)), P.Total(r)) : Nat}
      By.nat(n, n2 => {P.Total(P.Of(0n, Lk.Pages.leaf(n2, t1, Su.U(a), P.Lay(r0, w), deep), a, P.Lay(r0, w), r)) == Nat.add(Q.times2(w, Num(0n, n2)), P.Total(r)) : Nat}, (%Equal.sym(Nat, Q.times2(w, 0n), 0n, Dou.times2.zero(w)) : {P.Total(r) == Nat.add(_, P.Total(r)) : Nat}; {==}), +m => (%Equal.sym(Nat, L.Len(Lk.Page.slots(Lk.Page.of(t1, w))), R.Two(w), C.page.len(t1, w)) : {Nat.add(_, P.Total(r)) == Nat.add(Q.times2(w, 1n+Nat.min(m, 0n)), P.Total(r)) : Nat}; %Equal.sym(Nat, Nat.min(m, 0n), 0n, T.min.zero(m)) : {Nat.add(R.Two(w), P.Total(r)) == Nat.add(Q.times2(w, 1n+_), P.Total(r)) : Nat}; {==}))
    case 1n++e:
      (p, k) = g
      (gl, gh) = k
      -t2 = Nat.add(Q.times2(w, Num(1n+e, n)), P.Total(r))
      +he = K.le.pred(e, 32n, hd)
      +hi = Lk.Pages.hi(t)
      +z = R.Two(e)
      -t5 = Nat.add(Num(e, n), Num(e, Nat.sub(n, z)))
      +s = P.Of(e, hi, Nat.add(a, z), P.Lay(r0, w), r)
      -t4 = P.Of(e, Lk.Pages.lo(t), a, P.Lay(r0, w), s)
      +x = Q.times2(w, Num(e, n))
      +y = Q.times2(w, Num(e, Nat.sub(n, z)))
      -t3 = Nat.add(x, Nat.add(y, P.Total(r)))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, P.Lay(r0, w), r), t4, P.node.parts(e, n, a, P.Lay(r0, w), deep, t, r, p)) : {P.Total(_) == t2 : Nat}
      %Equal.sym(Nat, P.Total(t4), Nat.add(x, P.Total(s)), total(e, n, a, r0, w, deep, Lk.Pages.lo(t), s, he, gl)) : {_ == t2 : Nat}
      %Equal.sym(Nat, P.Total(s), Nat.add(y, P.Total(r)), total(e, Nat.sub(n, z), Nat.add(a, z), r0, w, deep, hi, r, he, (%R.half.two(e, hd) : R.Good(e, Nat.sub(n, _), Nat.add(a, z), P.Lay(r0, w), deep, hi); gh))) :
        {Nat.add(x, _) == t2 : Nat}
      %Equal.sym(Nat, Num(1n+e, n), t5, num.split(e, n)) : {t3 == Nat.add(Q.times2(w, _), P.Total(r)) : Nat}
      %Equal.sym(Nat, Q.times2(w, t5), Nat.add(x, y), Dou.times2.sum(w, Num(e, n), Num(e, Nat.sub(n, z)))) : {t3 == Nat.add(_, P.Total(r)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(x, y), P.Total(r)), t3, K.add.assoc(x, y, P.Total(r)))

# FACT: the sum at the tree is that of its pages
def sum(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), g: R.Good(d, n, a, y, deep, t)) -> {P.Sum(P.Of(d, t, a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(t)), P.Sum(r)) : Lk.Sum}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : {P.Sum(P.Of(0n, _, a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(_)), P.Sum(r)) : Lk.Sum}
      By.nat(n, n2 => {P.Sum(P.Of(0n, Su.leaf.funcs(n2, t, a, y, deep), a, y, r)) == P.Plus(P.Core(Lk.Pages.sum(Su.leaf.funcs(n2, t, a, y, deep))), P.Sum(r)) : Lk.Sum}, Equal.sym(Lk.Sum, P.Plus(P.Zero(), P.Sum(r)), P.Sum(r), Equal.trans(Lk.Sum, P.Plus(P.Zero(), P.Sum(r)), P.Core(P.Sum(r)), P.Sum(r), {\{Lk.Sum: +z => +t => +e => _ => +p => _ => _ => P.sum.eq(z, t, e, U32.max(0, p), z, t, e, p, {==}, {==}, {==}, L.max.zero(p)); \{}} : @s2: Lk.Sum -> {P.Plus(P.Zero(), s2) == P.Core(s2) : Lk.Sum}}(P.Sum(r)), {\{Nil: {==}; \{Con: \{Lk.Part: _ => i => ss => rest => P.core.plus(Lk.Slots.sum(ss, i), P.Sum(rest)); \{}}; \{}}} : @ps2: P.Ps() -> {P.Core(P.Sum(ps2)) == P.Sum(ps2) : Lk.Sum}}(r))), _ => {\{Lk.Page: _ => _ => _ => \{Lk.Sum: _ => _ => _ => _ => _ => _ => _ => {==}; \{}}; \{}} : @g2: Lk.Page -> @x2: Lk.Sum -> {P.Plus(Lk.Slots.sum(Lk.Page.slots(g2), Lk.Layout.at(y, Su.U(a))), x2) == P.Plus(P.Core(Lk.Page.sum(g2, Su.U(a), Lk.Layout.at(y, Su.U(a)), deep)), x2) : Lk.Sum}}(Te.of.funcs(t, y), P.Sum(r)))
    case 1n++e:
      (+q, m) = g
      (gl, gh) = m
      -t1 = P.Core(Lk.Pages.sum(t))
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +z = Nat.add(a, R.Two(e))
      +s = P.Of(e, hi, z, y, r)
      +x = P.Core(Lk.Pages.sum(lo))
      +u = P.Core(Lk.Pages.sum(hi))
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), P.Of(e, lo, a, y, s), P.node.parts(e, n, a, y, deep, t, r, q)) : {P.Sum(_) == P.Plus(t1, P.Sum(r)) : Lk.Sum}
      %Equal.sym(Lk.Sum, P.Sum(P.Of(e, lo, a, y, s)), P.Plus(x, P.Sum(s)), sum(e, n, a, y, deep, lo, s, gl)) : {_ == P.Plus(t1, P.Sum(r)) : Lk.Sum}
      %Equal.sym(Lk.Sum, P.Sum(s), P.Plus(u, P.Sum(r)), sum(e, Nat.sub(n, Lk.Pages.half(e)), z, y, deep, hi, r, gh)) : {P.Plus(x, _) == P.Plus(t1, P.Sum(r)) : Lk.Sum}
      %Equal.sym(Lk.Sum, t1, P.Plus(x, u), Equal.trans(Lk.Sum, t1, P.Core(Lk.Pages.sum(Lk.Pages.pair(lo, hi))), P.Plus(x, u), (%q : {t1 == P.Core(Lk.Pages.sum(_)) : Lk.Sum}; {==}), {\{Lk.Pages.none: \{Lk.Pages.none: {==}; \{Lk.Pages.page: s2 => _ => P.core.add(Lk.Sum.zero(), s2); \{Lk.Pages.node: s2 => _ => _ => P.core.add(Lk.Sum.zero(), s2); \{}}}}; \{Lk.Pages.page: +s2 => _ => \{Lk.Pages.none: P.core.add(s2, Lk.Sum.zero()); \{Lk.Pages.page: u2 => _ => P.core.add(s2, u2); \{Lk.Pages.node: u2 => _ => _ => P.core.add(s2, u2); \{}}}}; \{Lk.Pages.node: +s2 => _ => _ => \{Lk.Pages.none: P.core.add(s2, Lk.Sum.zero()); \{Lk.Pages.page: u2 => _ => P.core.add(s2, u2); \{Lk.Pages.node: u2 => _ => _ => P.core.add(s2, u2); \{}}}}; \{}}}} : @l2: Lk.Pages -> @h2: Lk.Pages -> {P.Core(Lk.Pages.sum(Lk.Pages.pair(l2, h2))) == P.Plus(P.Core(Lk.Pages.sum(l2)), P.Core(Lk.Pages.sum(h2))) : Lk.Sum}}(lo, hi))) :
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
      %then.len(rest, ys) : {1n+Fl(Then(rest, ys)) == 1n+_ : Nat}
      {==}

def then.assoc(xs: R.Fns(), +ys: R.Fns(), +zs: R.Fns()) -> {Then(Then(xs, ys), zs) == Then(xs, Then(ys, zs)) : R.Fns()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %then.assoc(rest, ys, zs) : {Con{x, Then(Then(rest, ys), zs)} == Con{x, _} : R.Fns()}
      {==}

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
  -t1 = Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h))
  %Equal.sym(Nat, Fl(Then(Plain(l), Plain(h))), Nat.add(Fl(Plain(l)), Fl(Plain(h))), then.len(Plain(l), Plain(h))) : {Lk.Sum.over(t1) == _ : Nat}
  %el : {Lk.Sum.over(t1) == Nat.add(_, Fl(Plain(h))) : Nat}
  %eh : {Lk.Sum.over(t1) == Nat.add(Lk.Sum.over(Lk.Pages.sum(l)), _) : Nat}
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
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : Knows(_)
      By.nat(n, n2 => Knows(Su.leaf.funcs(n2, t, a, y, deep)), {==}, _ => {\{Lk.Page: _ => _ => _ => {==}; \{}} : @g2: Lk.Page -> {Lk.Sum.over(Lk.Page.sum(g2, Su.U(a), Lk.Layout.at(y, Su.U(a)), deep)) == Fl(Lk.Page.over(g2)) : Nat}}(Te.of.funcs(t, y)))
    case 1n++e:
      (q, m) = g
      (gl, gh) = m
      %Equal.sym(Lk.Pages, t, Te.pair.lo(t), q) : Knows(_)
      knows.pair(Lk.Pages.lo(t), Lk.Pages.hi(t), knows(e, n, a, y, deep, Lk.Pages.lo(t), gl), knows(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), gh))

# a pair of trees is a node, but for two that are none
def Two(+l: Lk.Pages, +h: Lk.Pages) -> Data:
  Either<&2, &2, K.P2({l == Lk.Pages.none{} : Lk.Pages}, {h == Lk.Pages.none{} : Lk.Pages}), {Lk.Pages.pair(l, h) == Lk.Pages.node{Lk.Sum.add(Lk.Pages.sum(l), Lk.Pages.sum(h)), l, h} : Lk.Pages}>

def two.is(l: Lk.Pages, h: Lk.Pages) -> Two(l, h):
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      Inl{({==}, {==})}
    case _ Lk.Pages.page{_, _}:
      Inr{{==}}
    case _ Lk.Pages.node{_, _, _}:
      Inr{{==}}
    case Lk.Pages.page{_, _} Lk.Pages.none{}:
      Inr{{==}}
    case Lk.Pages.node{_, _, _} Lk.Pages.none{}:
      Inr{{==}}
def plain.pair(+l: Lk.Pages, +h: Lk.Pages) -> {Plain(Lk.Pages.pair(l, h)) == Then(Plain(l), Plain(h)) : R.Fns()}:
  {\{Inl: \{Tuple: a => b => (%Equal.sym(Lk.Pages, l, Lk.Pages.none{}, a) : {Plain(Lk.Pages.pair(_, h)) == Then(Plain(_), Plain(h)) : R.Fns()}; %Equal.sym(Lk.Pages, h, Lk.Pages.none{}, b) : {Plain(Lk.Pages.pair(Lk.Pages.none{}, _)) == Then(Plain(Lk.Pages.none{}), Plain(_)) : R.Fns()}; {==}); \{}}; \{Inr: e => (%e : {Plain(Lk.Pages.pair(l, h)) == Plain(_) : R.Fns()}; {==}); \{}}} : @c2: Two(l, h) -> {Plain(Lk.Pages.pair(l, h)) == Then(Plain(l), Plain(h)) : R.Fns()}}(two.is(l, h))

# FACT: the functions without a place in a good tree are those of its two sides
def plain.node(+t: Lk.Pages, q: {t == Te.pair.lo(t) : Lk.Pages}) -> {Plain(t) == Then(Plain(Lk.Pages.lo(t)), Plain(Lk.Pages.hi(t))) : R.Fns()}:
  %plain.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : {Plain(t) == _ : R.Fns()}
  %q : {Plain(t) == Plain(_) : R.Fns()}
  {==}

# FACT: the linker finds all functions without a place
def over(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: R.Fns(), +g: R.Good(d, n, a, y, deep, t)) -> {Lk.Pages.over(t, r) == Then(Plain(t), r) : R.Fns()}:
  match d:
    case 0n:
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : {Lk.Pages.over(_, r) == Then(Plain(_), r) : R.Fns()}
      By.nat(n, n2 => {Lk.Pages.over(Su.leaf.funcs(n2, t, a, y, deep), r) == Then(Plain(Su.leaf.funcs(n2, t, a, y, deep)), r) : R.Fns()}, {==}, _ => {==})
    case 1n++e:
      +q = Snum_mo.node.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      -t2 = Lk.Pages.pair(lo, hi)
      +t1 = Then(Plain(lo), Plain(hi))
      %Equal.sym(R.Fns(), Plain(t), t1, plain.node(t, q)) : {Lk.Pages.over(t, r) == Then(_, r) : R.Fns()}
      Equal.trans(R.Fns(), Lk.Pages.over(t, r), Lk.Pages.over(t2, r), Then(t1, r), (%q : {Lk.Pages.over(t, r) == Lk.Pages.over(_, r) : R.Fns()}; {==}), {\{Inl: \{Tuple: a2 => b => (%Equal.sym(Lk.Pages, lo, Lk.Pages.none{}, a2) : {Lk.Pages.over(Lk.Pages.pair(_, hi), r) == Then(Then(Plain(_), Plain(hi)), r) : R.Fns()}; %Equal.sym(Lk.Pages, hi, Lk.Pages.none{}, b) : {Lk.Pages.over(Lk.Pages.pair(Lk.Pages.none{}, _), r) == Then(Then(Plain(Lk.Pages.none{}), Plain(_)), r) : R.Fns()}; {==}); \{}}; \{Inr: +e2 => (+s = Lk.Sum.add(Lk.Pages.sum(lo), Lk.Pages.sum(hi)); %Equal.sym(Lk.Pages, t2, Lk.Pages.node{s, lo, hi}, e2) : {Lk.Pages.over(_, r) == Then(t1, r) : R.Fns()}; By.bool.of(Nat.is_eq(Lk.Sum.over(s), 0n), b2 => {Lk.Leaving.if(Bool.not(b2), r, q2 => Lk.Pages.over(lo, Lk.Pages.over(hi, q2))) == Then(t1, r) : R.Fns()}, eb => (%Equal.sym(R.Fns(), t1, Nil{}, {\{Nil: h2 => {==}; \{Con: w941 => +rest => h2 => K.ff({Con{w941, rest} == Nil{} : R.Fns()}, Equal.cong(Nat, Bool, n22 => Nat.is_eq(n22, 0n), 1n+Fl(rest), 0n, h2)); \{}}} : @xs2: R.Fns() -> @h2: {Fl(xs2) == 0n : Nat} -> {xs2 == Nil{} : R.Fns()}}(t1, (%K.eq.nat(Lk.Sum.over(s), 0n, eb) : {Fl(t1) == _ : Nat}; Equal.sym(Nat, Lk.Sum.over(s), Fl(t1), (%e2 : Knows(_); (%q : Knows(_); knows(1n+e, n, a, y, deep, t, g))))))) : {r == Then(_, r) : R.Fns()}; {==}), eb => Equal.trans(R.Fns(), Lk.Pages.over(lo, Lk.Pages.over(hi, r)), Then(Plain(lo), Lk.Pages.over(hi, r)), Then(t1, r), over(e, n, a, y, deep, Lk.Pages.lo(t), Lk.Pages.over(Lk.Pages.hi(t), r), Snum_mo.node.lo(e, n, a, y, deep, t, g)), (%Equal.sym(R.Fns(), Lk.Pages.over(hi, r), Then(Plain(hi), r), over(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, Lk.Pages.hi(t), r, Snum_mo.node.hi(e, n, a, y, deep, t, g))) : {Then(Plain(lo), _) == Then(t1, r) : R.Fns()}; Equal.sym(R.Fns(), Then(t1, r), Then(Plain(lo), Then(Plain(hi), r)), then.assoc(Plain(lo), Plain(hi), r)))))); \{}}} : @c2: Two(lo, hi) -> {Lk.Pages.over(t2, r) == Then(t1, r) : R.Fns()}}(two.is(lo, hi)))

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
          {\{Lk.Slot.free: into.fill(xr, yr, f, i); \{Lk.Slot.fn: _ => (%into.fill(xr, yr, f, i) : {1n+L.Fill(yr) == 1n+_ : Nat}; {==}); \{}}} : @x2: Lk.Slot -> {L.Fill(Con{x2, yr}) == 1n+L.Fill(Con{x2, xr}) : Nat}}(x)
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
      -t4 = Lk.Page.lay(gs, w, fs, cs, os)
      +t3 = Lk.Cells.slots(w, cs, Nil{})
      -t1 = Nat.add(L.Fill(t3), Nat.add(Fl(os), 1n+Fl(rest)))
      {\{Inl: \{Tuple: +t2 => (+t5 = Lk.Cells.slots(w, t2, Nil{}); \{Tuple: i => e => (%Equal.sym(Lk.Page, t4, Lk.Page.lay(rest, w, fs, t2, os), e) : {page.filled(_) == t1 : Nat}; Equal.trans(Nat, page.filled(Lk.Page.lay(rest, w, fs, t2, os)), Nat.add(L.Fill(t5), Nat.add(Fl(os), Fl(rest))), t1, lay.fill(rest, w, fs, t2, os), (%Equal.sym(Nat, L.Fill(t5), 1n+L.Fill(t3), into.fill(t3, t5, f, i)) : {Nat.add(_, Nat.add(Fl(os), Fl(rest))) == t1 : Nat}; C.sum.slot(True{}, L.Fill(t3), Fl(os), Fl(rest))))); \{}}); \{}}; \{Inr: e => (%Equal.sym(Lk.Page, t4, Lk.Page.lay(rest, w, fs, cs, Con{f, os}), e) : {page.filled(_) == t1 : Nat}; (%C.sum.over(True{}, L.Fill(t3), Fl(os), Fl(rest)) : {page.filled(Lk.Page.lay(rest, w, fs, cs, Con{f, os})) == _ : Nat}; lay.fill(rest, w, fs, cs, Con{f, os}))); \{}}} : @h2: C.Step(f, rest, w, fs, cs, os, t4) -> {page.filled(t4) == t1 : Nat}}(C.step(f, rest, w, fs, cs, os))

def free.fill(n: Nat, +r: L.Ss()) -> {L.Fill(Lk.Cells.slots(n, Lk.Cells.free{}, r)) == L.Fill(r) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %free.fill(p, r) : {L.Fill(Lk.Cells.slots(p, Lk.Cells.free{}, Lk.Cells.slots(p, Lk.Cells.free{}, r))) == _ : Nat}
      free.fill(p, Lk.Cells.slots(p, Lk.Cells.free{}, r))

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
      -t1 = Nat.add(Nat.add(a, b), m)
      Equal.trans(Nat, Nat.add(Nat.add(a, m), b), Nat.add(a, Nat.add(m, b)), t1, K.add.assoc(a, m, b),
        (%K.add.comm(b, m) : {Nat.add(a, _) == t1 : Nat}; Equal.sym(Nat, t1, Nat.add(a, Nat.add(b, m)), K.add.assoc(a, b, m))))

def fill.sum(+x: Nat, +p: Nat, +q: Nat, +f: Nat, +g: Nat, +s: Nat, +r: Nat, h: {Nat.add(x, p) == Nat.add(f, s) : Nat}, k: {Nat.add(s, q) == Nat.add(g, r) : Nat}) -> {Nat.add(x, Nat.add(p, q)) == Nat.add(Nat.add(f, g), r) : Nat}:
  -t1 = Nat.add(Nat.add(f, g), r)
  %K.add.assoc(x, p, q) : {_ == t1 : Nat}
  (%Equal.sym(Nat, Nat.add(x, p), Nat.add(f, s), h) : {Nat.add(_, q) == t1 : Nat};
     Equal.trans(Nat, Nat.add(Nat.add(f, s), q), Nat.add(f, Nat.add(s, q)), t1, K.add.assoc(f, s, q),
       (%Equal.sym(Nat, Nat.add(s, q), Nat.add(g, r), k) : {Nat.add(f, _) == t1 : Nat}; Equal.sym(Nat, t1, Nat.add(f, Nat.add(g, r)), K.add.assoc(f, g, r)))))

# FACT: how many functions the pages have
def fill(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +r: P.Ps(), +g: R.Good(d, n, a, y, deep, t)) -> {Nat.add(P.Fill(P.Of(d, t, a, y, r)), Fl(Plain(t))) == Nat.add(Fl(Flat(d, t)), P.Fill(r)) : Nat}:
  match d:
    case 0n:
      +t3 = Lk.Pages.funcs(t)
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : {Nat.add(P.Fill(P.Of(0n, _, a, y, r)), Fl(Plain(_))) == Nat.add(Fl(Lk.Pages.funcs(_)), P.Fill(r)) : Nat}
      By.nat(n, n2 => (-t2 = Su.leaf.funcs(n2, t, a, y, deep); {Nat.add(P.Fill(P.Of(0n, t2, a, y, r)), Fl(Plain(t2))) == Nat.add(Fl(Lk.Pages.funcs(t2)), P.Fill(r)) : Nat}), K.add.zero(P.Fill(r)), _ => (+g2 = Te.of.funcs(t, y); -t1 = Nat.add(Nat.add(L.Fill(Lk.Page.slots(g2)), P.Fill(r)), Fl(Lk.Page.over(g2))); %Equal.sym(R.Fns(), Lk.Page.funcs(g2), t3, R.of.funcs(t3, Lk.Layout.places(y))) : {t1 == Nat.add(Fl(_), P.Fill(r)) : Nat}; %free.fill(Lk.Layout.places(y), Nil{}) : {t1 == Nat.add(Nat.add(_, Fl(t3)), P.Fill(r)) : Nat}; %lay.fill(t3, Lk.Layout.places(y), t3, Lk.Cells.free{}, Nil{}) : {t1 == Nat.add(_, P.Fill(r)) : Nat}; filled.is(g2, P.Fill(r))))
    case 1n++e:
      -t5 = Nat.add(Fl(Flat(1n+e, t)), P.Fill(r))
      +q = Snum_mo.node.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +s = P.Of(e, hi, Nat.add(a, R.Two(e)), y, r)
      +t4 = P.Of(e, lo, a, y, s)
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), t4, P.node.parts(e, n, a, y, deep, t, r, q)) : {Nat.add(P.Fill(_), Fl(Plain(t))) == t5 : Nat}
      %Equal.sym(R.Fns(), Plain(t), Then(Plain(lo), Plain(hi)), plain.node(t, q)) : {Nat.add(P.Fill(t4), Fl(_)) == t5 : Nat}
      %Equal.sym(Nat, Fl(Then(Plain(lo), Plain(hi))), Nat.add(Fl(Plain(lo)), Fl(Plain(hi))), then.len(Plain(lo), Plain(hi))) : {Nat.add(P.Fill(t4), _) == t5 : Nat}
      %Equal.sym(Nat, Fl(Then(Flat(e, lo), Flat(e, hi))), Nat.add(Fl(Flat(e, lo)), Fl(Flat(e, hi))), then.len(Flat(e, lo), Flat(e, hi))) : {Nat.add(P.Fill(t4), Nat.add(Fl(Plain(lo)), Fl(Plain(hi)))) == Nat.add(_, P.Fill(r)) : Nat}
      fill.sum(P.Fill(t4), Fl(Plain(lo)), Fl(Plain(hi)), Fl(Flat(e, lo)), Fl(Flat(e, hi)), P.Fill(s), P.Fill(r), fill(e, n, a, y, deep, lo, s, Snum_mo.node.lo(e, n, a, y, deep, t, g)),
        fill(e, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, deep, hi, r, Snum_mo.node.hi(e, n, a, y, deep, t, g)))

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
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : {P.Exact(P.Of(0n, _, a, y, r)) == Nat.add(P.Exact(P.Of(0n, _, a, y, Nil{})), P.Exact(r)) : Nat}
      By.nat(n, n2 => {P.Exact(P.Of(0n, Su.leaf.funcs(n2, t, a, y, deep), a, y, r)) == Nat.add(P.Exact(P.Of(0n, Su.leaf.funcs(n2, t, a, y, deep), a, y, Nil{})), P.Exact(r)) : Nat}, {==}, _ => (+x = L.Exact(Lk.Page.slots(Te.of.funcs(t, y)), Lk.Layout.at(y, Su.U(a))); %Equal.sym(Nat, Nat.add(x, 0n), x, K.add.zero(x)) : {Nat.add(x, P.Exact(r)) == Nat.add(_, P.Exact(r)) : Nat}; {==}))
    case 1n++e:
      +q = Snum_mo.node.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      +z = Nat.add(a, R.Two(e))
      +t2 = P.Of(e, hi, z, y, Nil{})
      -t4 = P.Of(e, lo, a, y, t2)
      +t1 = P.Of(e, hi, z, y, r)
      -t3 = P.Of(e, lo, a, y, t1)
      +gl = Snum_mo.node.lo(e, n, a, y, deep, t, g)
      +gh = Snum_mo.node.hi(e, n, a, y, deep, t, g)
      +m = Nat.sub(n, Lk.Pages.half(e))
      +u = P.Exact(P.Of(e, lo, a, y, Nil{}))
      +v = P.Exact(t2)
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, r), t3, P.node.parts(e, n, a, y, deep, t, r, q)) : {P.Exact(_) == Nat.add(P.Exact(P.Of(1n+e, t, a, y, Nil{})), P.Exact(r)) : Nat}
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, Nil{}), t4, P.node.parts(e, n, a, y, deep, t, Nil{}, q)) : {P.Exact(t3) == Nat.add(P.Exact(_), P.Exact(r)) : Nat}
      %Equal.sym(Nat, P.Exact(t3), Nat.add(u, P.Exact(t1)), exact(e, n, a, y, deep, lo, t1, gl)) : {_ == Nat.add(P.Exact(t4), P.Exact(r)) : Nat}
      %Equal.sym(Nat, P.Exact(t4), Nat.add(u, v), exact(e, n, a, y, deep, lo, t2, gl)) : {Nat.add(u, P.Exact(t1)) == Nat.add(_, P.Exact(r)) : Nat}
      %Equal.sym(Nat, P.Exact(t1), Nat.add(v, P.Exact(r)), exact(e, m, z, y, deep, hi, r, gh)) : {Nat.add(u, _) == Nat.add(Nat.add(u, v), P.Exact(r)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(u, v), P.Exact(r)), Nat.add(u, Nat.add(v, P.Exact(r))), K.add.assoc(u, v, P.Exact(r)))

# FACT: the sum at the tree has their size, up to 2^26
def long(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +g: R.Good(d, n, a, y, deep, t)) -> {Long(Lk.Pages.sum(t)) == Lk.Long.of(P.Exact(P.Of(d, t, a, y, Nil{}))) : U32}:
  match d:
    case 0n:
      +t1 = Lk.Layout.at(y, Su.U(a))
      %Equal.sym(Lk.Pages, t, Su.leaf.funcs(n, t, a, y, deep), g) : {Long(Lk.Pages.sum(_)) == Lk.Long.of(P.Exact(P.Of(0n, _, a, y, Nil{}))) : U32}
      By.nat(n, n2 => {Long(Lk.Pages.sum(Su.leaf.funcs(n2, t, a, y, deep))) == Lk.Long.of(P.Exact(P.Of(0n, Su.leaf.funcs(n2, t, a, y, deep), a, y, Nil{}))) : U32}, {==}, _ => (+x2 = L.Exact(Lk.Page.slots(Te.of.funcs(t, y)), t1); %Equal.sym(Nat, Nat.add(x2, 0n), x2, K.add.zero(x2)) : {Long(Lk.Pages.sum(Lk.Pages.leaf(1n, Lk.Pages.funcs(t), Su.U(a), y, deep))) == Lk.Long.of(_) : U32}; {\{Lk.Page: _ => ss => _ => L.names.long(ss, t1); \{}} : @g2: Lk.Page -> {Long(Lk.Page.sum(g2, Su.U(a), t1, deep)) == Lk.Long.of(L.Exact(Lk.Page.slots(g2), t1)) : U32}}(Te.of.funcs(t, y))))
    case 1n++e:
      -t3 = Long(Lk.Pages.sum(t))
      +q = Snum_mo.node.is(e, n, a, y, deep, t, g)
      +lo = Lk.Pages.lo(t)
      +hi = Lk.Pages.hi(t)
      -t5 = Lk.Long.add(Long(Lk.Pages.sum(lo)), Long(Lk.Pages.sum(hi)))
      -t2 = Long(Lk.Pages.sum(Lk.Pages.pair(lo, hi)))
      +z = Nat.add(a, R.Two(e))
      +t4 = P.Of(e, hi, z, y, Nil{})
      +gl = Snum_mo.node.lo(e, n, a, y, deep, t, g)
      +u = P.Exact(P.Of(e, lo, a, y, Nil{}))
      +v = P.Exact(t4)
      %Equal.sym(P.Ps(), P.Of(1n+e, t, a, y, Nil{}), P.Of(e, lo, a, y, t4), P.node.parts(e, n, a, y, deep, t, Nil{}, q)) : {t3 == Lk.Long.of(P.Exact(_)) : U32}
      %Equal.sym(Nat, P.Exact(P.Of(e, lo, a, y, t4)), Nat.add(u, v), exact(e, n, a, y, deep, lo, t4, gl)) : {t3 == Lk.Long.of(_) : U32}
      %Lo.add(u, v) : {t3 == _ : U32}
      %long(e, n, a, y, deep, lo, gl) : {t3 == Lk.Long.add(_, Lk.Long.of(v)) : U32}
      %long(e, Nat.sub(n, Lk.Pages.half(e)), z, y, deep, hi, Snum_mo.node.hi(e, n, a, y, deep, t, g)) : {t3 == Lk.Long.add(Long(Lk.Pages.sum(lo)), _) : U32}
      Equal.trans(U32, t3, t2, t5, (%q : {t3 == Long(Lk.Pages.sum(_)) : U32}; {==}), {\{Inl: \{Tuple: a2 => b => (%Equal.sym(Lk.Pages, lo, Lk.Pages.none{}, a2) : {Long(Lk.Pages.sum(Lk.Pages.pair(_, hi))) == Lk.Long.add(Long(Lk.Pages.sum(_)), Long(Lk.Pages.sum(hi))) : U32}; %Equal.sym(Lk.Pages, hi, Lk.Pages.none{}, b) : {Long(Lk.Pages.sum(Lk.Pages.pair(Lk.Pages.none{}, _))) == Lk.Long.add(Long(Lk.Pages.sum(Lk.Pages.none{})), Long(Lk.Pages.sum(_))) : U32}; {==}); \{}}; \{Inr: e2 => (%long.add(Lk.Pages.sum(lo), Lk.Pages.sum(hi)) : {t2 == _ : U32}; %e2 : {t2 == Long(Lk.Pages.sum(_)) : U32}; {==}); \{}}} : @c2: Two(lo, hi) -> {t2 == t5 : U32}}(two.is(lo, hi)))
