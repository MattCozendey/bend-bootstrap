# Link: the functions that move
# =============================
#
# When the number of pages changes, the functions with another page are among those of
# Pages.moving (moving.has), and all of these are functions that were there (moving.all).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ./num_sorted.bend as S
import ../../../../Shared/proofs/nat.bend as T
import ./num_func.bend as F
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_moves.bend as M
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/order.bend as Ord1
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/u32.bend as U3
import ./flat.bend as Sflat
import ./terms.bend as Te

def Is.some(m: E.One()) -> Bool:
  Maybe.is_some(&2, Lk.Func, m)

# z is among fs
def Has(-fs: F.Fns(), -z: Lk.Func) -> Data:
  K.Yes(Is.some(E.In(fs, z)))

def first.l(m: E.One(), -n: E.One(), h: K.Yes(Is.some(m))) -> K.Yes(Is.some(E.First(Lk.Func, m, n))):
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff(K.Yes(Is.some(n)), h)

def first.r(m: E.One(), -n: E.One(), h: K.Yes(Is.some(n))) -> K.Yes(Is.some(E.First(Lk.Func, m, n))):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def find.has(fs: F.Fns(), +z: Lk.Func, h: K.Yes(Is.some(M.Fs.find(fs, z)))) -> Has(fs, z):
  match fs:
    case Nil{}:
      h
    case Con{+y, +rest}:
      By.cmp.of(Lk.Func.cmp(z, y), c => @h2: {Is.some(Lk.Sorted.find.if(Lk.Func, c, y, u => M.Fs.find(rest, z))) == True{} : Bool} -> Has(Con{y, rest}, z), ec => h2 => K.ff(Has(Con{y, rest}, z), h2), ec => h2 => first.r(E.In(rest, z), S.at.cmp(z, y), (%Equal.sym(Cmp, Lk.Func.cmp(z, y), EQ{}, ec) : K.Yes(Is.some(S.At(Lk.Func, _, Some{y}, None{}))); {==})), ec => h2 => first.l(E.In(rest, z), S.at.cmp(z, y), find.has(rest, z, h2)))(h)

# One page
# --------

def leaving.more(b: Bool, +f: Lk.Func, +more: F.Fns(), +z: Lk.Func, h: Has(more, z)) -> Has(Lk.Leaving.if(b, more, q => Con{f, q}), z):
  match b:
    case True{}:
      first.l(E.In(more, z), S.at.cmp(z, f), h)
    case False{}:
      h

def funcs.more(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +r: F.Fns(), +z: Lk.Func, +h: Has(r, z)) -> Has(Lk.Funcs.leaving(fs, n, c, deep, r), z):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      leaving.more(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), f, Lk.Funcs.leaving(rest, n, c, deep, r), z, funcs.more(rest, n, c, deep, r, z, h))

def one.next(+f: Lk.Func, +z: Lk.Func, +n: U32, +c: U32, +deep: Nat, e: K.Yes(Cmp.is_eq(Lk.Func.cmp(z, f))), h: K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), n), c))) -> K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c)):
  %F.same.x(z, f, W.is_eq.cmp(Lk.Func.cmp(z, f), e)) : K.Yes(U32.is_lt(Lk.Hash.next(deep, _, n), c))
  h

# z is in the rest, or it is the first one
def in.or(m: Bool, t: Bool, -G: Type, +f: Lk.Func, +rest: F.Fns(), +z: Lk.Func, em: {Is.some(E.In(rest, z)) == m : Bool}, et: {Cmp.is_eq(Lk.Func.cmp(z, f)) == t : Bool}, h: Has(Con{f, rest}, z), a: Has(rest, z) -> G, b: K.Yes(Cmp.is_eq(Lk.Func.cmp(z, f))) -> G) -> G:
  match m t:
    case True{} _:
      a(em)
    case False{} True{}:
      b(et)
    case False{} False{}:
      K.ft(G, (%{\{Some: _ => h2 => {==}; \{None: h2 => K.ft(K.Yes(False{}), (%h2 : K.No(_); (%Equal.sym(E.One(), S.at.cmp(z, f), None{}, E.at.no(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}, et)) : {Is.some(_) == m : Bool}; {==}))); \{}}} : @m2: E.One() -> @h2: K.Yes(Is.some(E.First(Lk.Func, m2, S.at.cmp(z, f)))) -> K.Yes(Is.some(m2))}(E.In(rest, z), h) : {_ == m : Bool}; em))

def funcs.has(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +r: F.Fns(), +z: Lk.Func, h: Has(fs, z), +e: K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), n), c))) -> Has(Lk.Funcs.leaving(fs, n, c, deep, r), z):
  match fs:
    case Nil{}:
      K.ff(Has(r, z), h)
    case Con{+f, +rest}:
      +t1 = Lk.Funcs.leaving(rest, n, c, deep, r)
      in.or(Is.some(E.In(rest, z)), Cmp.is_eq(Lk.Func.cmp(z, f)), Has(Lk.Funcs.leaving(fs, n, c, deep, r), z), f, rest, z, {==}, {==}, h,
        g => leaving.more(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), f, t1, z, funcs.has(rest, n, c, deep, r, z, g, e)),
        +g => (%Equal.sym(Bool, U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), True{}, one.next(f, z, n, c, deep, g, e)) : Has(Lk.Leaving.if(_, t1, q => Con{f, q}), z);
          first.r(E.In(t1, z), S.at.cmp(z, f), (%Equal.sym(Cmp, Lk.Func.cmp(z, f), EQ{}, W.is_eq.cmp(Lk.Func.cmp(z, f), g)) : K.Yes(Is.some(S.At(Lk.Func, _, Some{f}, None{}))); {==}))))

def min.lt(+x: U32, +y: U32, +c: U32, +h: K.Yes(Bool.or(U32.is_lt(x, c), U32.is_lt(y, c)))) -> K.Yes(U32.is_lt(U32.min(x, y), c)):
  %Equal.sym(U32, U32.min(x, y), Bool.pick(U32, U32.is_lt(x, y), x, y), Ord1.min.is(x, y)) : K.Yes(U32.is_lt(_, c))
  By.bool.of(U32.is_lt(x, y), b => K.Yes(U32.is_lt(Bool.pick(U32, b, x, y), c)), eb => By.bool.of(U32.is_lt(x, c), t => K.Yes(U32.is_lt(Bool.pick(U32, True{}, x, y), c)), et => et, et => Q.lt.trans(x, y, c, eb, (%et : K.Yes(Bool.or(_, U32.is_lt(y, c))); h))), eb => By.bool.of(U32.is_lt(x, c), t => K.Yes(U32.is_lt(Bool.pick(U32, False{}, x, y), c)), et => Q.le.lt.trans(y, x, c, Sflat.not.lt(x, y, eb), et), et => (%et : K.Yes(Bool.or(_, U32.is_lt(y, c))); h)))

def min.lt.l(+x: U32, +y: U32, +c: U32, h: K.Yes(U32.is_lt(x, c))) -> K.Yes(U32.is_lt(U32.min(x, y), c)):
  min.lt(x, y, c, (%Equal.sym(Bool, U32.is_lt(x, c), True{}, h) : K.Yes(Bool.or(_, U32.is_lt(y, c))); {==}))

def min.lt.r(+x: U32, +y: U32, +c: U32, h: K.Yes(U32.is_lt(y, c))) -> K.Yes(U32.is_lt(U32.min(x, y), c)):
  min.lt(x, y, c, (%Equal.sym(Bool, U32.is_lt(y, c), True{}, h) : K.Yes(Bool.or(U32.is_lt(x, c), _)); K.or.t(U32.is_lt(x, c))))

def next.low(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +z: Lk.Func, h: Has(fs, z), +e: K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), n), c))) -> K.Yes(U32.is_lt(Lk.Funcs.next(fs, n, deep), c)):
  match fs:
    case Nil{}:
      K.ff(K.Yes(U32.is_lt(Ord.Page.never(), c)), h)
    case Con{+f, +rest}:
      in.or(Is.some(E.In(rest, z)), Cmp.is_eq(Lk.Func.cmp(z, f)), K.Yes(U32.is_lt(Lk.Funcs.next(fs, n, deep), c)), f, rest, z, {==}, {==}, h,
        g => min.lt.r(Lk.Hash.next(deep, Lk.Func.x(f), n), Lk.Funcs.next(rest, n, deep), c, next.low(rest, n, c, deep, z, g, e)),
        g => min.lt.l(Lk.Hash.next(deep, Lk.Func.x(f), n), Lk.Funcs.next(rest, n, deep), c, one.next(f, z, n, c, deep, g, e)))

def sum.add(a: Lk.Sum, b: Lk.Sum) -> {Lk.Sum.next(Lk.Sum.add(a, b)) == U32.min(Lk.Sum.next(a), Lk.Sum.next(b)) : U32}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

# one page
def leaf.next(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func, +c: U32, h: Has(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), z), +e: K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(a)), c))) ->
  K.Yes(U32.is_lt(Lk.Sum.next(Lk.Pages.sum(Lk.Pages.leaf(n, fs, a, y, deep))), c)):
  match n:
    case 0n:
      K.ff(K.Yes(U32.is_lt(Ord.Page.never(), c)), h)
    case 1n+_:
      +p = Lk.Page.of(fs, Lk.Layout.places(y))
      %Equal.sym(U32, Lk.Sum.next(Lk.Page.sum(p, a, Lk.Layout.at(y, a), deep)), Lk.Funcs.next(Lk.Page.funcs(p), U32.inc(a), deep), {\{Lk.Page: _ => _ => _ => {==}; \{}} : @p2: Lk.Page -> {Lk.Sum.next(Lk.Page.sum(p2, a, Lk.Layout.at(y, a), deep)) == Lk.Funcs.next(Lk.Page.funcs(p2), U32.inc(a), deep) : U32}}(p)) : K.Yes(U32.is_lt(_, c))
      next.low(Lk.Page.funcs(p), U32.inc(a), c, deep, z, h, e)

def pair.next(l: Lk.Pages, h: Lk.Pages) -> {Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(l, h))) == U32.min(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h))) : U32}:
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      {==}
    case Lk.Pages.none{} Lk.Pages.page{s, _}:
      sum.add(Lk.Sum.zero(), s)
    case Lk.Pages.none{} Lk.Pages.node{s, _, _}:
      sum.add(Lk.Sum.zero(), s)
    case Lk.Pages.page{r, _} +k:
      sum.add(r, Lk.Pages.sum(k))
    case Lk.Pages.node{r, _, _} +k:
      sum.add(r, Lk.Pages.sum(k))

# All pages, when there are more
# ------------------------------

def Few(+e: Nat) -> Data:
  K.Yes(Nat.is_le(1n+e, 32n))

# the page q of a tree is on its second side: its place there
def pos.hi(+e: Nat, +a: Nat, +q: Nat, +hd: Few(e), b: K.No(Te.is_lt.of2(q, e))) -> {Nat.add(Nat.add(a, R.Two(e)), Nat.sub(q, Lk.Pages.half(e))) == Nat.add(a, q) : Nat}:
  +z = Lk.Pages.half(e)
  %R.half.two(e, hd) : {Nat.add(Nat.add(a, _), Nat.sub(q, z)) == Nat.add(a, q) : Nat}
  %K.le.sub(z, q, K.lt.not(q, z, b)) : {Nat.add(Nat.add(a, z), Nat.sub(q, z)) == Nat.add(a, _) : Nat}
  K.add.assoc(a, z, Nat.sub(q, z))

def Next(+deep: Nat, +z: Lk.Func, +n: Nat, +c: U32) -> Data:
  K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(U32.from_nat(n))), c))

def Under(+t: Lk.Pages, +c: U32) -> Data:
  K.Yes(U32.is_lt(Lk.Sum.next(Lk.Pages.sum(t)), c))

def under.pair(b: Bool, +l: Lk.Pages, +h: Lk.Pages, +c: U32, x: K.Yes(b) -> Under(l, c), y: K.No(b) -> Under(h, c)) -> Under(Lk.Pages.pair(l, h), c):
  match b:
    case True{}:
      %Equal.sym(U32, Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(l, h))), U32.min(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h))), pair.next(l, h)) : {U32.is_lt(_, c) == b : Bool}
      min.lt.l(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h)), c, x({==}))
    case False{}:
      %Equal.sym(U32, Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(l, h))), U32.min(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h))), pair.next(l, h)) : K.Yes(U32.is_lt(_, c))
      min.lt.r(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h)), c, y({==}))

def has.side(b: Bool, -l: Lk.Pages, -h: Lk.Pages, -z: Lk.Func, +e: K.Yes(b), g: Has(Lk.Pages.funcs(Bool.pick(Lk.Pages, b, l, h)), z)) -> Has(Lk.Pages.funcs(l), z):
  match b:
    case True{}:
      g
    case False{}:
      K.ff(Has(Lk.Pages.funcs(l), z), e)

def has.other(b: Bool, -l: Lk.Pages, -h: Lk.Pages, -z: Lk.Func, +e: K.No(b), g: Has(Lk.Pages.funcs(Bool.pick(Lk.Pages, b, l, h)), z)) -> Has(Lk.Pages.funcs(h), z):
  match b:
    case True{}:
      K.ft(Has(Lk.Pages.funcs(h), z), e)
    case False{}:
      g

# the sum of a tree says that the function z of the page q goes
def tree.next(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +q: Nat, +z: Lk.Func, +c: U32, +hd: K.Yes(Nat.is_le(d, 32n)), good: R.Good(d, n, a, y, deep, t),
  +hq: K.Yes(Nat.is_lt(q, R.Two(d))), +h: Has(R.Fs(d, t, q), z), +e: Next(deep, z, Nat.add(a, q), c)) -> Under(t, c):
  match d:
    case 0n:
      +g = {good : {t == Te.leaf.funcs(n, t, a, y, deep) : Lk.Pages}}
      %Equal.sym(Lk.Pages, t, Te.leaf.funcs(n, t, a, y, deep), g) : Under(_, c)
      leaf.next(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, z, c, (%g : Has(Lk.Pages.funcs(_), z); h),
        (%K.add.zero(a) : K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(U32.from_nat(_))), c)); (%K.lt.one(q, hq) : Next(deep, z, Nat.add(a, _), c); e)))
    case 1n++f:
      (p, gs) = good
      (gl, gh) = gs
      %Equal.sym(Lk.Pages, t, Te.pair.lo(t), p) : Under(_, c)
      under.pair(Te.is_lt.of2(q, f), Lk.Pages.lo(t), Lk.Pages.hi(t), c,
        +b => tree.next(f, Lk.Pages.lo(t), n, a, y, deep, q, z, c, K.le.pred(f, 32n, hd), gl, (%R.half.two(f, hd) : K.Yes(Nat.is_lt(q, _)); b),
          has.side(Te.is_lt.of2(q, f), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf.hi(f, t, q), z, b, h), e),
        +b => tree.next(f, Lk.Pages.hi(t), Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Nat.sub(q, Lk.Pages.half(f)), z, c, K.le.pred(f, 32n, hd), gh, R.rest.lt(f, q, hd, b, hq),
          has.other(Te.is_lt.of2(q, f), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf.hi(f, t, q), z, b, h),
          (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(f)), Nat.sub(q, Lk.Pages.half(f))), Nat.add(a, q), pos.hi(f, a, q, hd, b)) : Next(deep, z, _, c); e)))

def if.more(b: Bool, -r: F.Fns(), -x: F.Fns() -> F.Fns(), -z: Lk.Func, h: Has(r, z), g: Has(x(r), z)) -> Has(Lk.Leaving.if(b, r, x), z):
  match b:
    case True{}:
      g
    case False{}:
      h

# z, which is among the others, is still there
def tree.more(d: Nat, t: Lk.Pages, +a: U32, +c: U32, +deep: Nat, +r: F.Fns(), +z: Lk.Func, +h: Has(r, z)) -> Has(Lk.Pages.leaving(d, t, a, c, deep, r), z):
  match d t:
    case _ Lk.Pages.page{+s, +p}:
      if.more(U32.is_lt(Lk.Sum.next(s), c), r, q => Lk.Funcs.leaving(Lk.Page.funcs(p), U32.inc(a), c, deep, q), z, h, funcs.more(Lk.Page.funcs(p), U32.inc(a), c, deep, r, z, h))
    case _ Lk.Pages.none{}:
      h
    case 0n Lk.Pages.node{_, _, _}:
      h
    case 1n++e Lk.Pages.node{+s, +lo, +hi}:
      +r1 = Lk.Pages.leaving(e, hi, U32.add(a, U32.shln(1, e)), c, deep, r)
      if.more(U32.is_lt(Lk.Sum.next(s), c), r, q => Lk.Pages.leaving(e, lo, a, c, deep, Lk.Pages.leaving(e, hi, U32.add(a, U32.shln(1, e)), c, deep, q)), z, h, tree.more(e, lo, a, c, deep, r1, z, tree.more(e, hi, U32.add(a, U32.shln(1, e)), c, deep, r, z, h)))

def leaf.has(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func, +c: U32, +r: F.Fns(), +h: Has(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), z), +e: K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(a)), c))) ->
  Has(Lk.Pages.leaving(0n, Lk.Pages.leaf(n, fs, a, y, deep), a, c, deep, r), z):
  match n:
    case 0n:
      K.ff(Has(r, z), h)
    case 1n+_:
      +p = Lk.Page.of(fs, Lk.Layout.places(y))
      %Equal.sym(Bool, U32.is_lt(Lk.Sum.next(Lk.Page.sum(p, a, Lk.Layout.at(y, a), deep)), c), True{}, leaf.next(1n, fs, a, y, deep, z, c, h, e)) :
        Has(Lk.Leaving.if(_, r, q => Lk.Funcs.leaving(Lk.Page.funcs(p), U32.inc(a), c, deep, q)), z)
      funcs.has(Lk.Page.funcs(p), U32.inc(a), c, deep, r, z, h, e)

# the parts of what a good tree is
def node.is(+f: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +t: Lk.Pages, good: R.Good(1n+f, n, a, y, deep, t)) -> {t == Te.pair.lo(t) : Lk.Pages}:
  (p, _) = good
  p

def node.lo(+f: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +t: Lk.Pages, good: R.Good(1n+f, n, a, y, deep, t)) -> R.Good(f, n, a, y, deep, Lk.Pages.lo(t)):
  (_, gs) = good
  (g, _) = gs
  g

def node.hi(+f: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +t: Lk.Pages, good: R.Good(1n+f, n, a, y, deep, t)) -> R.Good(f, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Lk.Pages.hi(t)):
  (_, gs) = good
  (_, g) = gs
  g

def leaving.side(b: Bool, +f: Nat, +l: Lk.Pages, +a: U32, +c: U32, +deep: Nat, +z: Lk.Func, +s: F.Fns(), x: K.Yes(b) -> Has(Lk.Pages.leaving(f, l, a, c, deep, s), z), y: K.No(b) -> Has(s, z)) -> Has(Lk.Pages.leaving(f, l, a, c, deep, s), z):
  match b:
    case True{}:
      x({==})
    case False{}:
      tree.more(f, l, a, c, deep, s, z, y({==}))

# FACT: when there are c pages, which are more, the functions that go are among these
def leaving.has(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +q: Nat, +z: Lk.Func, +c: U32, +r: F.Fns(), +hd: K.Yes(Nat.is_le(d, 32n)), +good: R.Good(d, n, a, y, deep, t),
  +hq: K.Yes(Nat.is_lt(q, R.Two(d))), +h: Has(R.Fs(d, t, q), z), +e: Next(deep, z, Nat.add(a, q), c)) -> Has(Lk.Pages.leaving(d, t, U32.from_nat(a), c, deep, r), z):
  match d:
    case 0n:
      +g = {good : {t == Te.leaf.funcs(n, t, a, y, deep) : Lk.Pages}}
      %Equal.sym(Lk.Pages, t, Te.leaf.funcs(n, t, a, y, deep), g) : Has(Lk.Pages.leaving(0n, _, U32.from_nat(a), c, deep, r), z)
      leaf.has(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, z, c, r, (%g : Has(Lk.Pages.funcs(_), z); h),
        (%K.add.zero(a) : K.Yes(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(U32.from_nat(_))), c)); (%K.lt.one(q, hq) : Next(deep, z, Nat.add(a, _), c); e)))
    case 1n++f:
      -t5 = U32.is_lt(Lk.Sum.next(Lk.Pages.sum(Te.pair.lo(t))), c)
      +t4 = Lk.Pages.hi(t)
      +t3 = Lk.Pages.leaving(f, t4, U32.from_nat(Nat.add(a, R.Two(f))), c, deep, r)
      +t2 = Lk.Pages.lo(t)
      -t1 = U32.add(U32.from_nat(a), U32.shln(1, f))
      %Equal.sym(Lk.Pages, t, Te.pair.lo(t), node.is(f, n, a, y, deep, t, good)) : Has(Lk.Pages.leaving(1n+f, _, U32.from_nat(a), c, deep, r), z)
      %Equal.sym(F.Fns(), Lk.Pages.leaving(1n+f, Te.pair.lo(t), U32.from_nat(a), c, deep, r), Lk.Leaving.if(t5, r, q4 => Lk.Pages.leaving(f, t2, U32.from_nat(a), c, deep, Lk.Pages.leaving(f, t4, t1, c, deep, q4))), {\{Lk.Pages.none: \{Lk.Pages.none: (%Equal.sym(Bool, U32.is_lt(Ord.Page.never(), c), False{}, Q.le.not(c, Ord.Page.never(), Ord1.never.le(c))) : {r == Lk.Leaving.if(_, r, q2 => Lk.Pages.leaving(f, Lk.Pages.none{}, U32.from_nat(a), c, deep, Lk.Pages.leaving(f, Lk.Pages.none{}, t1, c, deep, q2))) : F.Fns()}; {==}); \{Lk.Pages.page: _ => _ => {==}; \{Lk.Pages.node: _ => _ => _ => {==}; \{}}}}; \{Lk.Pages.page: _ => _ => _ => {==}; \{Lk.Pages.node: _ => _ => _ => _ => {==}; \{}}}} : @l2: Lk.Pages -> @h2: Lk.Pages -> {Lk.Pages.leaving(1n+f, Lk.Pages.pair(l2, h2), U32.from_nat(a), c, deep, r) == Lk.Leaving.if(U32.is_lt(Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(l2, h2))), c), r, q3 => Lk.Pages.leaving(f, l2, U32.from_nat(a), c, deep, Lk.Pages.leaving(f, h2, t1, c, deep, q3))) : F.Fns()}}(t2, t4)) : Has(_, z)
      %Equal.sym(Bool, t5, True{}, (%node.is(f, n, a, y, deep, t, good) : K.Yes(U32.is_lt(Lk.Sum.next(Lk.Pages.sum(_)), c)); tree.next(1n+f, t, n, a, y, deep, q, z, c, hd, good, hq, h, e))) : Has(Lk.Leaving.if(_, r, q4 => Lk.Pages.leaving(f, t2, U32.from_nat(a), c, deep, Lk.Pages.leaving(f, t4, t1, c, deep, q4))), z)
      %Equal.sym(U32, t1, U32.from_nat(Nat.add(a, R.Two(f))), R.two.after(a, f)) : Has(Lk.Pages.leaving(f, t2, U32.from_nat(a), c, deep, Lk.Pages.leaving(f, t4, _, c, deep, r)), z)
      leaving.side(Te.is_lt.of2(q, f), f, t2, U32.from_nat(a), c, deep, z, t3, +h3 => leaving.has(f, t2, n, a, y, deep, q, z, c, t3, K.le.pred(f, 32n, hd), node.lo(f, n, a, y, deep, t, good), (%R.half.two(f, hd) : K.Yes(Nat.is_lt(q, _)); h3), has.side(Te.is_lt.of2(q, f), R.Leaf(f, t2, q), R.Leaf.hi(f, t, q), z, h3, h), e), +b => leaving.has(f, t4, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Nat.sub(q, Lk.Pages.half(f)), z, c, r, K.le.pred(f, 32n, hd), node.hi(f, n, a, y, deep, t, good), R.rest.lt(f, q, hd, b, hq), has.other(Te.is_lt.of2(q, f), R.Leaf(f, t2, q), R.Leaf.hi(f, t, q), z, b, h), (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(f)), Nat.sub(q, Lk.Pages.half(f))), Nat.add(a, q), pos.hi(f, a, q, hd, b)) : Next(deep, z, _, c); e)))

def beyond.more(d: Nat, t: Lk.Pages, +n: Nat, +r: F.Fns(), +z: Lk.Func, +h: Has(r, z)) -> Has(Lk.Pages.beyond(d, t, n, r), z):
  match d t:
    case _ Lk.Pages.page{_, +p}:
      +t1 = Lk.Page.funcs(p)
      if.more(Nat.is_eq(n, 0n), r, q => List.append(&2, Lk.Func, t1, q), z, h, (%Equal.sym(E.One(), E.In(List.append(&2, Lk.Func, t1, r), z), E.First(Lk.Func, E.In(r, z), E.In(t1, z)), E.in.app(t1, r, z)) : K.Yes(Is.some(_)); first.l(E.In(r, z), E.In(t1, z), h)))
    case _ Lk.Pages.none{}:
      h
    case 0n Lk.Pages.node{_, _, _}:
      h
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      +w = Lk.Pages.half(e)
      if.more(Nat.is_lt(n, Nat.add(w, w)), r, q => Lk.Pages.beyond(e, lo, n, Lk.Pages.beyond(e, hi, Nat.sub(n, w), q)), z, h,
        beyond.more(e, lo, n, Lk.Pages.beyond(e, hi, Nat.sub(n, w), r), z, beyond.more(e, hi, Nat.sub(n, w), r, z, h)))

def beyond.if(b: Bool, -r: F.Fns(), -x: F.Fns() -> F.Fns(), -z: Lk.Func, k: K.Yes(b), g: Has(x(r), z)) -> Has(Lk.Leaving.if(b, r, x), z):
  match b:
    case True{}:
      g
    case False{}:
      K.ff(Has(r, z), k)

def beyond.empty(e: Nat, +n: Nat, +r: F.Fns()) -> {Lk.Pages.beyond(e, Lk.Pages.none{}, n, r) == r : F.Fns()}:
  match e:
    case 0n:
      {==}
    case 1n+_:
      {==}

def sub.mono(w: Nat, c: Nat, q: Nat, h: K.Yes(Nat.is_le(c, q))) -> K.Yes(Nat.is_le(Nat.sub(c, w), Nat.sub(q, w))):
  match w c q:
    case 0n +c0 +q0:
      %Equal.sym(Nat, Nat.sub(c0, 0n), c0, K.sub.zero(c0)) : K.Yes(Nat.is_le(_, Nat.sub(q0, 0n)))
      %Equal.sym(Nat, Nat.sub(q0, 0n), q0, K.sub.zero(q0)) : K.Yes(Nat.is_le(c0, _))
      h
    case 1n+_ 0n +q0:
      K.le.of_zero(Nat.sub(q0, w))
    case 1n+_ 1n+c1 0n:
      K.ff(K.Yes(Nat.is_le(Nat.sub(1n+c1, w), Nat.sub(0n, w))), h)
    case 1n+v 1n+c1 1n+q1:
      sub.mono(v, c1, q1, h)

# FACT: when there are c pages, which are fewer, the functions of the other ones are these
def beyond.has(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +q: Nat, +z: Lk.Func, +c: Nat, +r: F.Fns(), +hd: K.Yes(Nat.is_le(d, 32n)), +good: R.Good(d, n, a, y, deep, t),
  +hq: K.Yes(Nat.is_lt(q, R.Two(d))), +h: Has(R.Fs(d, t, q), z), +e: K.Yes(Nat.is_le(c, q))) -> Has(Lk.Pages.beyond(d, t, c, r), z):
  match d:
    case 0n:
      +t1 = Lk.Page.funcs(Te.of.funcs(t, y))
      +g = {good : {t == Te.leaf.funcs(n, t, a, y, deep) : Lk.Pages}}
      %Equal.sym(Nat, c, 0n, K.le.zero(c, (%K.lt.one(q, hq) : K.Yes(Nat.is_le(c, _)); e))) : Has(Lk.Pages.beyond(0n, t, _, r), z)
      %Equal.sym(Lk.Pages, t, Te.leaf.funcs(n, t, a, y, deep), g) : Has(Lk.Pages.beyond(0n, _, 0n, r), z)
      By.nat(n, n2 => @h2: Has(Lk.Pages.funcs(Te.leaf.funcs(n2, t, a, y, deep)), z) -> Has(Lk.Pages.beyond(0n, Te.leaf.funcs(n2, t, a, y, deep), 0n, r), z), h2 => K.ff(Has(r, z), h2), _ => h2 => (%Equal.sym(E.One(), E.In(List.append(&2, Lk.Func, t1, r), z), E.First(Lk.Func, E.In(r, z), E.In(t1, z)), E.in.app(t1, r, z)) : K.Yes(Is.some(_)); first.r(E.In(r, z), E.In(t1, z), h2)))((%g : Has(Lk.Pages.funcs(_), z); h))
    case 1n++f:
      +t4 = Lk.Pages.lo(t)
      +t3 = {(%Equal.sym(Nat, Lk.Pages.half(f), R.Two(f), R.half.two(f, hd)) : K.Yes(Nat.is_lt(c, Nat.add(_, _))); %R.two.step(f) : K.Yes(Nat.is_lt(c, _)); K.le.lt(c, R.Two(1n+f), K.le.trans(1n+c, 1n+q, R.Two(1n+f), e, K.lt.le(q, R.Two(1n+f), hq)))) : K.Yes(Nat.is_lt(c, Nat.add(Lk.Pages.half(f), Lk.Pages.half(f))))}
      +t2 = Lk.Pages.beyond(f, Lk.Pages.hi(t), Nat.sub(c, Lk.Pages.half(f)), r)
      %Equal.sym(Lk.Pages, t, Te.pair.lo(t), node.is(f, n, a, y, deep, t, good)) : Has(Lk.Pages.beyond(1n+f, _, c, r), z)
      {\{Lk.Pages.none: \{Lk.Pages.none: g2 => (%beyond.empty(f, Nat.sub(c, Lk.Pages.half(f)), r) : Has(_, z); %beyond.empty(f, c, Lk.Pages.beyond(f, Lk.Pages.none{}, Nat.sub(c, Lk.Pages.half(f)), r)) : Has(_, z); g2); \{Lk.Pages.page: s2 => p => g2 => beyond.if(Nat.is_lt(c, Nat.add(Lk.Pages.half(f), Lk.Pages.half(f))), r, q2 => Lk.Pages.beyond(f, Lk.Pages.none{}, c, Lk.Pages.beyond(f, Lk.Pages.page{s2, p}, Nat.sub(c, Lk.Pages.half(f)), q2)), z, t3, g2); \{Lk.Pages.node: s2 => lo => hi => g2 => beyond.if(Nat.is_lt(c, Nat.add(Lk.Pages.half(f), Lk.Pages.half(f))), r, q2 => Lk.Pages.beyond(f, Lk.Pages.none{}, c, Lk.Pages.beyond(f, Lk.Pages.node{s2, lo, hi}, Nat.sub(c, Lk.Pages.half(f)), q2)), z, t3, g2); \{}}}}; \{Lk.Pages.page: s2 => p => h22 => g2 => beyond.if(Nat.is_lt(c, Nat.add(Lk.Pages.half(f), Lk.Pages.half(f))), r, q2 => Lk.Pages.beyond(f, Lk.Pages.page{s2, p}, c, Lk.Pages.beyond(f, h22, Nat.sub(c, Lk.Pages.half(f)), q2)), z, t3, g2); \{Lk.Pages.node: s2 => lo => hi => h22 => g2 => beyond.if(Nat.is_lt(c, Nat.add(Lk.Pages.half(f), Lk.Pages.half(f))), r, q2 => Lk.Pages.beyond(f, Lk.Pages.node{s2, lo, hi}, c, Lk.Pages.beyond(f, h22, Nat.sub(c, Lk.Pages.half(f)), q2)), z, t3, g2); \{}}}} : @l2: Lk.Pages -> @h3: Lk.Pages -> @g2: Has(Lk.Pages.beyond(f, l2, c, Lk.Pages.beyond(f, h3, Nat.sub(c, Lk.Pages.half(f)), r)), z) -> Has(Lk.Pages.beyond(1n+f, Lk.Pages.pair(l2, h3), c, r), z)}(t4, Lk.Pages.hi(t), By.bool(Te.is_lt.of2(q, f), b2 => @x: (K.Yes(b2) -> @+s: F.Fns() -> Has(Lk.Pages.beyond(f, t4, c, s), z)) -> @y2: (K.No(b2) -> Has(t2, z)) -> Has(Lk.Pages.beyond(f, t4, c, t2), z), x => y2 => x({==}, t2), x => y2 => beyond.more(f, t4, c, t2, z, y2({==})))(+b => s => beyond.has(f, t4, n, a, y, deep, q, z, c, s, K.le.pred(f, 32n, hd), node.lo(f, n, a, y, deep, t, good), (%R.half.two(f, hd) : K.Yes(Nat.is_lt(q, _)); b), has.side(Te.is_lt.of2(q, f), R.Leaf(f, t4, q), R.Leaf.hi(f, t, q), z, b, h), e))(+b => beyond.has(f, Lk.Pages.hi(t), Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Nat.sub(q, Lk.Pages.half(f)), z, Nat.sub(c, Lk.Pages.half(f)), r, K.le.pred(f, 32n, hd), node.hi(f, n, a, y, deep, t, good), R.rest.lt(f, q, hd, b, hq), has.other(Te.is_lt.of2(q, f), R.Leaf(f, t4, q), R.Leaf.hi(f, t, q), z, b, h), sub.mono(Lk.Pages.half(f), c, q, e))))

# The functions that have another page
# ------------------------------------

def by.false(b: Bool, h: K.No(b) -> K.No(True{})) -> K.Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft(K.Yes(b), h({==}))

def pages.eq(+deep: Nat, +b: U32, +c: U32, +z: Lk.Func, +ne: K.No(Nat.is_eq(M.Pg(deep, b, z), M.Pg(deep, c, z))), e: {Lk.Page.find(deep, Lk.Func.x(z), b) == Lk.Page.find(deep, Lk.Func.x(z), c) : U32}) -> K.No(True{}):
  %K.eq.refl(M.Pg(deep, b, z)) : K.No(_)
  %Equal.sym(Nat, M.Pg(deep, b, z), M.Pg(deep, c, z), (%e : {U32.to_nat(Lk.Page.find(deep, Lk.Func.x(z), b)) == U32.to_nat(_) : Nat}; {==})) : K.No(Nat.is_eq(M.Pg(deep, b, z), _))
  ne

# FACT: a function that has another page when there are c pages in place of b moves
def moving.has(m: Bool, +deep: Nat, +t: Lk.Pages, +b: U32, +c: U32, +y: Lk.Layout, +z: Lk.Func, em: {U32.is_lt(b, c) == m : Bool}, +dp: Hs.Deep(deep), +hb: K.Yes(U32.is_lt(0, b)), +good: R.Good(deep, U32.to_nat(b), 0n, y, deep, t),
  +h: Has(R.Fs(deep, t, M.Pg(deep, b, z)), z), +ne: K.No(Nat.is_eq(M.Pg(deep, b, z), M.Pg(deep, c, z)))) -> Has(Lk.Pages.moving(m, t, c, deep), z):
  match m:
    case True{}:
      +t1 = Lk.Page.find(deep, Lk.Func.x(z), b)
      leaving.has(deep, t, U32.to_nat(b), 0n, y, deep, M.Pg(deep, b, z), z, c, Nil{}, M.few(deep, dp), good, Hs.page.small(deep, Lk.Func.x(z), b, dp), h,
        (%Equal.sym(U32, U32.from_nat(M.Pg(deep, b, z)), t1, U3.back(t1)) : {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(_)), c) == m : Bool};
         by.false(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(t1)), c),
           g => pages.eq(deep, b, c, z, ne, Equal.sym(U32, Lk.Page.find(deep, Lk.Func.x(z), c), t1, (+a = t1; +ab = Hs.there(deep, Lk.Func.x(z), b, hb); +ib = T.inc.le(a, b, ab); %Equal.sym(U32, a, Lk.Page.find(deep, Lk.Func.x(z), U32.inc(a)), Hs.grow(deep, Lk.Func.x(z), U32.inc(a), b, ib, (%Equal.sym(Bool, U32.is_le(U32.inc(a), a), Nat.is_le(U32.to_nat(U32.inc(a)), U32.to_nat(a)), T.le.to(U32.inc(a), a)) : K.No(_); %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), T.inc.to(a, b, ab)) : K.No(Nat.is_le(_, U32.to_nat(a))); T.succ.not(U32.to_nat(a))))) : {Lk.Page.find(deep, Lk.Func.x(z), c) == _ : U32}; (%K.add.zero(deep) : {Lk.Page.find(_, Lk.Func.x(z), c) == Lk.Page.find(_, Lk.Func.x(z), U32.inc(a)) : U32}; Hs.next(deep, Lk.Func.x(z), 0n, U32.inc(a), c, Ord1.le.trans(U32.inc(a), b, c, ib, Ord1.lt.le(b, c, em)), Sflat.not.lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(a)), c, g), {\{Tuple: a2 => _ => a2; \{}} : @h2: Hs.Deep(deep) -> Hs.Levels(deep, 0n)}(dp), {==}))))))))
    case False{}:
      beyond.has(deep, t, U32.to_nat(b), 0n, y, deep, M.Pg(deep, b, z), z, U32.to_nat(c), Nil{}, M.few(deep, dp), good, Hs.page.small(deep, Lk.Func.x(z), b, dp), h,
        (%T.le.to(c, Lk.Page.find(deep, Lk.Func.x(z), b)) : K.Yes(_);
         by.false(U32.is_le(c, Lk.Page.find(deep, Lk.Func.x(z), b)),
           g => pages.eq(deep, b, c, z, ne, Hs.grow(deep, Lk.Func.x(z), c, b, Sflat.not.lt(b, c, em), g)))))

# Nothing else moves
# ------------------

def All(fs: F.Fns(), -p: Lk.Func -> Data) -> Data:
  S.All(Lk.Func, fs, p)

# p holds of each function of the tree t
def Every(d: Nat, +t: Lk.Pages, -p: Lk.Func -> Data) -> Data:
  match d:
    case 0n:
      All(Lk.Pages.funcs(t), p)
    case 1n++e:
      K.P2(All(Lk.Pages.funcs(t), p), K.P2(Every(e, Lk.Pages.lo(t), p), Every(e, Lk.Pages.hi(t), p)))

def funcs.all(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +r: F.Fns(), -p: Lk.Func -> Data, h: All(fs, p), +hr: All(r, p)) -> All(Lk.Funcs.leaving(fs, n, c, deep, r), p):
  match fs:
    case Nil{}:
      hr
    case Con{+f, +rest}:
      (hf, +hs) = h
      By.bool(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), b => All(Lk.Leaving.if(b, Lk.Funcs.leaving(rest, n, c, deep, r), q => Con{f, q}), p), (hf, funcs.all(rest, n, c, deep, r, p, hs, hr)), funcs.all(rest, n, c, deep, r, p, hs, hr))

def if.all(b: Bool, -r: F.Fns(), -x: F.Fns() -> F.Fns(), -p: Lk.Func -> Data, h: All(r, p), g: All(x(r), p)) -> All(Lk.Leaving.if(b, r, x), p):
  match b:
    case True{}:
      g
    case False{}:
      h

def leaving.all(d: Nat, t: Lk.Pages, +a: U32, +c: U32, +deep: Nat, +r: F.Fns(), -p: Lk.Func -> Data, h: Every(d, t, p), +hr: All(r, p)) -> All(Lk.Pages.leaving(d, t, a, c, deep, r), p):
  match d t:
    case 0n Lk.Pages.page{+s, +g}:
      if.all(U32.is_lt(Lk.Sum.next(s), c), r, q => Lk.Funcs.leaving(Lk.Page.funcs(g), U32.inc(a), c, deep, q), p, hr, funcs.all(Lk.Page.funcs(g), U32.inc(a), c, deep, r, p, h, hr))
    case 1n++e Lk.Pages.page{+s, +g}:
      (hh, _) = h
      if.all(U32.is_lt(Lk.Sum.next(s), c), r, q => Lk.Funcs.leaving(Lk.Page.funcs(g), U32.inc(a), c, deep, q), p, hr, funcs.all(Lk.Page.funcs(g), U32.inc(a), c, deep, r, p, hh, hr))
    case _ Lk.Pages.none{}:
      hr
    case 0n Lk.Pages.node{_, _, _}:
      hr
    case 1n++e Lk.Pages.node{+s, +lo, +hi}:
      (_, lh) = h
      (hl, h2) = lh
      if.all(U32.is_lt(Lk.Sum.next(s), c), r, q => Lk.Pages.leaving(e, lo, a, c, deep, Lk.Pages.leaving(e, hi, U32.add(a, U32.shln(1, e)), c, deep, q)), p, hr,
        leaving.all(e, lo, a, c, deep, Lk.Pages.leaving(e, hi, U32.add(a, U32.shln(1, e)), c, deep, r), p, hl, leaving.all(e, hi, U32.add(a, U32.shln(1, e)), c, deep, r, p, h2, hr)))

def append.all(xs: F.Fns(), +r: F.Fns(), -p: Lk.Func -> Data, h: All(xs, p), hr: All(r, p)) -> All(List.append(&2, Lk.Func, xs, r), p):
  match xs:
    case Nil{}:
      hr
    case Con{_, +rest}:
      (hx, hs) = h
      (hx, append.all(rest, r, p, hs, hr))

def beyond.all(d: Nat, t: Lk.Pages, +n: Nat, +r: F.Fns(), -p: Lk.Func -> Data, h: Every(d, t, p), +hr: All(r, p)) -> All(Lk.Pages.beyond(d, t, n, r), p):
  match d t:
    case 0n Lk.Pages.page{_, +g}:
      if.all(Nat.is_eq(n, 0n), r, q => List.append(&2, Lk.Func, Lk.Page.funcs(g), q), p, hr, append.all(Lk.Page.funcs(g), r, p, h, hr))
    case 1n++e Lk.Pages.page{_, +g}:
      (hh, _) = h
      if.all(Nat.is_eq(n, 0n), r, q => List.append(&2, Lk.Func, Lk.Page.funcs(g), q), p, hr, append.all(Lk.Page.funcs(g), r, p, hh, hr))
    case _ Lk.Pages.none{}:
      hr
    case 0n Lk.Pages.node{_, _, _}:
      hr
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      (_, lh) = h
      (hl, h2) = lh
      +w = Lk.Pages.half(e)
      if.all(Nat.is_lt(n, Nat.add(w, w)), r, q => Lk.Pages.beyond(e, lo, n, Lk.Pages.beyond(e, hi, Nat.sub(n, w), q)), p, hr,
        beyond.all(e, lo, n, Lk.Pages.beyond(e, hi, Nat.sub(n, w), r), p, hl, beyond.all(e, hi, Nat.sub(n, w), r, p, h2, hr)))

# FACT: the functions that move are functions of the tree
def moving.all(m: Bool, +deep: Nat, +t: Lk.Pages, +c: U32, -p: Lk.Func -> Data, h: Every(deep, t, p)) -> All(Lk.Pages.moving(m, t, c, deep), p):
  match m:
    case True{}:
      leaving.all(deep, t, 0, c, deep, Nil{}, p, h, Unit{})
    case False{}:
      beyond.all(deep, t, U32.to_nat(c), Nil{}, p, h, Unit{})

# FACT: what holds of all of a list holds of the one that one finds, and this is z
def in.all(fs: F.Fns(), +z: Lk.Func, +f: Lk.Func, -p: Lk.Func -> Data, h: All(fs, p), e: {E.In(fs, z) == Some{f} : E.One()}) -> K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}):
  match fs:
    case Nil{}:
      K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e)
    case Con{+y, +rest}:
      (hy, hr) = h
      -t1 = K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp})
      {\{Some: _ => _ => ec2 => e2 => ih2 => ih2(e2); \{None: \{EQ: ec2 => e2 => ih2 => (+q = K.some.inj(Lk.Func, y, f, e2); ((%q : p(_); hy), (%q : {Lk.Func.cmp(z, _) == EQ{} : Cmp}; ec2))); \{LT: ec2 => e2 => ih2 => K.none.some(Lk.Func, t1, f, e2); \{GT: ec2 => e2 => ih2 => K.none.some(Lk.Func, t1, f, e2); \{}}}}; \{}}} : @m2: E.One() -> @c2: Cmp -> @ec2: {Lk.Func.cmp(z, y) == c2 : Cmp} -> @e2: {E.First(Lk.Func, m2, S.At(Lk.Func, c2, Some{y}, None{})) == Some{f} : E.One()} -> @ih2: ({m2 == Some{f} : E.One()} -> t1) -> t1}(E.In(rest, z), Lk.Func.cmp(z, y), {==}, e, g => in.all(rest, z, f, p, hr, g))

def pair.funcs(l: Lk.Pages, h: Lk.Pages) -> {Lk.Pages.funcs(Lk.Pages.pair(l, h)) == Nil{} : F.Fns()}:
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
