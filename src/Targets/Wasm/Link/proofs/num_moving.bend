# Link: the functions that move
# =============================
#
# When the number of pages changes, the functions with another page are among those of
# Pages.moving (moving.has), and all of these are functions that were there (moving.all).

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_sorted.bend as S
import ../../../../Shared/proofs/nat.bend as T
import ./num_func.bend as F
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_moves.bend as M
import ../../../../Shared/order.bend as Ord
import ../../../../Shared/proofs/order.bend as Ord1
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/registry.bend as G2

def Is.some(m: E.One()) -> Bool:
  Maybe.is_some(&2, Lk.Func, m)

# z is among fs
def Has(-fs: F.Fns(), -z: Lk.Func) -> Data:
  {Is.some(E.In(fs, z)) == True{} : Bool}

def first.l(m: E.One(), -n: E.One(), h: {Is.some(m) == True{} : Bool}) -> {Is.some(E.First(Lk.Func, m, n)) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ff({Is.some(n) == True{} : Bool}, h)

def first.r(m: E.One(), -n: E.One(), h: {Is.some(n) == True{} : Bool}) -> {Is.some(E.First(Lk.Func, m, n)) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def first.or(m: E.One(), -n: E.One(), h: {Is.some(E.First(Lk.Func, m, n)) == True{} : Bool}, e: {Is.some(n) == False{} : Bool}) -> {Is.some(m) == True{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      K.ft({False{} == True{} : Bool}, (%h : {_ == False{} : Bool}; e))

# what one finds in a page is there
def find.has.if(c: Cmp, +y: Lk.Func, +rest: F.Fns(), +z: Lk.Func, ec: {Lk.Func.cmp(z, y) == c : Cmp}, h: {Is.some(Lb.Sorted.find.if(Lk.Func, c, y, u => M.Fs.find(rest, z))) == True{} : Bool}, ih: {Is.some(M.Fs.find(rest, z)) == True{} : Bool} -> Has(rest, z)) -> Has(Con{y, rest}, z):
  match c:
    case LT{}:
      K.ff(Has(Con{y, rest}, z), h)
    case EQ{}:
      first.r(E.In(rest, z), S.At(Lk.Func, Lk.Func.cmp(z, y), Some{y}, None{}), (%Equal.sym(Cmp, Lk.Func.cmp(z, y), EQ{}, ec) : {Is.some(S.At(Lk.Func, _, Some{y}, None{})) == True{} : Bool}; {==}))
    case GT{}:
      first.l(E.In(rest, z), S.At(Lk.Func, Lk.Func.cmp(z, y), Some{y}, None{}), ih(h))

def find.has(fs: F.Fns(), +z: Lk.Func, h: {Is.some(M.Fs.find(fs, z)) == True{} : Bool}) -> Has(fs, z):
  match fs:
    case Nil{}:
      h
    case Con{+y, +rest}:
      find.has.if(Lk.Func.cmp(z, y), y, rest, z, {==}, h, g => find.has(rest, z, g))

# One page
# --------

def leaving.more(b: Bool, +f: Lk.Func, +more: F.Fns(), +z: Lk.Func, h: Has(more, z)) -> Has(Lk.Leaving.if(b, more, q => Con{f, q}), z):
  match b:
    case True{}:
      first.l(E.In(more, z), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), h)
    case False{}:
      h

def funcs.more(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +r: F.Fns(), +z: Lk.Func, +h: Has(r, z)) -> Has(Lk.Funcs.leaving(fs, n, c, deep, r), z):
  match fs:
    case Nil{}:
      h
    case Con{+f, +rest}:
      leaving.more(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), f, Lk.Funcs.leaving(rest, n, c, deep, r), z, funcs.more(rest, n, c, deep, r, z, h))

def one.next(+f: Lk.Func, +z: Lk.Func, +n: U32, +c: U32, +deep: Nat, e: {Cmp.is_eq(Lk.Func.cmp(z, f)) == True{} : Bool}, h: {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), n), c) == True{} : Bool}) -> {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c) == True{} : Bool}:
  %F.same.x(z, f, Wo.is_eq.cmp(Lk.Func.cmp(z, f), e)) : {U32.is_lt(Lk.Hash.next(deep, _, n), c) == True{} : Bool}
  h

# z is in the rest, or it is the first one
def in.or(m: Bool, t: Bool, -G: Type, +f: Lk.Func, +rest: F.Fns(), +z: Lk.Func, em: {Is.some(E.In(rest, z)) == m : Bool}, et: {Cmp.is_eq(Lk.Func.cmp(z, f)) == t : Bool}, h: Has(Con{f, rest}, z), a: Has(rest, z) -> G, b: {Cmp.is_eq(Lk.Func.cmp(z, f)) == True{} : Bool} -> G) -> G:
  match m t:
    case True{} _:
      a(em)
    case False{} True{}:
      b(et)
    case False{} False{}:
      K.ft(G, (%first.or(E.In(rest, z), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), h, (%Equal.sym(E.One(), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), None{}, G2.at.no(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}, et)) : {Is.some(_) == False{} : Bool}; {==})) : {_ == False{} : Bool}; em))

def here(+f: Lk.Func, +more: F.Fns(), +z: Lk.Func, g: {Cmp.is_eq(Lk.Func.cmp(z, f)) == True{} : Bool}) -> Has(Con{f, more}, z):
  first.r(E.In(more, z), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}),
    (%Equal.sym(Cmp, Lk.Func.cmp(z, f), EQ{}, Wo.is_eq.cmp(Lk.Func.cmp(z, f), g)) : {Is.some(S.At(Lk.Func, _, Some{f}, None{})) == True{} : Bool}; {==}))

def funcs.has(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +r: F.Fns(), +z: Lk.Func, h: Has(fs, z), +e: {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), n), c) == True{} : Bool}) -> Has(Lk.Funcs.leaving(fs, n, c, deep, r), z):
  match fs:
    case Nil{}:
      K.ff(Has(r, z), h)
    case Con{+f, +rest}:
      in.or(Is.some(E.In(rest, z)), Cmp.is_eq(Lk.Func.cmp(z, f)), Has(Lk.Funcs.leaving(Con{f, rest}, n, c, deep, r), z), f, rest, z, {==}, {==}, h,
        g => leaving.more(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), f, Lk.Funcs.leaving(rest, n, c, deep, r), z, funcs.has(rest, n, c, deep, r, z, g, e)),
        +g => (%Equal.sym(Bool, U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), True{}, one.next(f, z, n, c, deep, g, e)) : Has(Lk.Leaving.if(_, Lk.Funcs.leaving(rest, n, c, deep, r), q => Con{f, q}), z);
          here(f, Lk.Funcs.leaving(rest, n, c, deep, r), z, g)))

# The first page that takes a function away
# -----------------------------------------

def pick.lt(b: Bool, t: Bool, +x: U32, +y: U32, +c: U32, eb: {U32.is_lt(x, y) == b : Bool}, et: {U32.is_lt(x, c) == t : Bool}, h: {Bool.or(U32.is_lt(x, c), U32.is_lt(y, c)) == True{} : Bool}) -> {U32.is_lt(Bool.pick(U32, b, x, y), c) == True{} : Bool}:
  match b t:
    case True{} True{}:
      et
    case True{} False{}:
      Q.lt.trans(x, y, c, eb, (%et : {Bool.or(_, U32.is_lt(y, c)) == True{} : Bool}; h))
    case False{} True{}:
      Q.le.lt.trans(y, x, c, Hs.not.lt(x, y, eb), et)
    case False{} False{}:
      %et : {Bool.or(_, U32.is_lt(y, c)) == True{} : Bool}
      h

def min.lt(+x: U32, +y: U32, +c: U32, h: {Bool.or(U32.is_lt(x, c), U32.is_lt(y, c)) == True{} : Bool}) -> {U32.is_lt(U32.min(x, y), c) == True{} : Bool}:
  %Equal.sym(U32, U32.min(x, y), Bool.pick(U32, U32.is_lt(x, y), x, y), Hs.min.is(x, y)) : {U32.is_lt(_, c) == True{} : Bool}
  pick.lt(U32.is_lt(x, y), U32.is_lt(x, c), x, y, c, {==}, {==}, h)

def min.lt.l(+x: U32, +y: U32, +c: U32, h: {U32.is_lt(x, c) == True{} : Bool}) -> {U32.is_lt(U32.min(x, y), c) == True{} : Bool}:
  min.lt(x, y, c, (%Equal.sym(Bool, U32.is_lt(x, c), True{}, h) : {Bool.or(_, U32.is_lt(y, c)) == True{} : Bool}; {==}))

def min.lt.r(+x: U32, +y: U32, +c: U32, h: {U32.is_lt(y, c) == True{} : Bool}) -> {U32.is_lt(U32.min(x, y), c) == True{} : Bool}:
  min.lt(x, y, c, (%Equal.sym(Bool, U32.is_lt(y, c), True{}, h) : {Bool.or(U32.is_lt(x, c), _) == True{} : Bool}; K.or.t(U32.is_lt(x, c))))

def next.low(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +z: Lk.Func, h: Has(fs, z), +e: {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), n), c) == True{} : Bool}) -> {U32.is_lt(Lk.Funcs.next(fs, n, deep), c) == True{} : Bool}:
  match fs:
    case Nil{}:
      K.ff({U32.is_lt(Ord.Page.never(), c) == True{} : Bool}, h)
    case Con{+f, +rest}:
      in.or(Is.some(E.In(rest, z)), Cmp.is_eq(Lk.Func.cmp(z, f)), {U32.is_lt(Lk.Funcs.next(Con{f, rest}, n, deep), c) == True{} : Bool}, f, rest, z, {==}, {==}, h,
        g => min.lt.r(Lk.Hash.next(deep, Lk.Func.x(f), n), Lk.Funcs.next(rest, n, deep), c, next.low(rest, n, c, deep, z, g, e)),
        g => min.lt.l(Lk.Hash.next(deep, Lk.Func.x(f), n), Lk.Funcs.next(rest, n, deep), c, one.next(f, z, n, c, deep, g, e)))

def sum.page(p: Lk.Page, -a: U32, -i: U32, -deep: Nat) -> {Lk.Sum.next(Lk.Page.sum(p, a, i, deep)) == Lk.Funcs.next(Lk.Page.funcs(p), U32.inc(a), deep) : U32}:
  match p:
    case Lk.Page{_, _, _}:
      {==}

def sum.add(a: Lk.Sum, b: Lk.Sum) -> {Lk.Sum.next(Lk.Sum.add(a, b)) == U32.min(Lk.Sum.next(a), Lk.Sum.next(b)) : U32}:
  match a b:
    case Lk.Sum{_, _, _, _, _, _, _} Lk.Sum{_, _, _, _, _, _, _}:
      {==}

# one page
def leaf.next(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func, +c: U32, h: Has(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), z), +e: {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(a)), c) == True{} : Bool}) ->
  {U32.is_lt(Lk.Sum.next(Lk.Pages.sum(Lk.Pages.leaf(n, fs, a, y, deep))), c) == True{} : Bool}:
  match n:
    case 0n:
      K.ff({U32.is_lt(Ord.Page.never(), c) == True{} : Bool}, h)
    case 1n+_:
      +p = Lk.Page.of(fs, Lk.Layout.places(y))
      %Equal.sym(U32, Lk.Sum.next(Lk.Page.sum(p, a, Lk.Layout.at(y, a), deep)), Lk.Funcs.next(Lk.Page.funcs(p), U32.inc(a), deep), sum.page(p, a, Lk.Layout.at(y, a), deep)) : {U32.is_lt(_, c) == True{} : Bool}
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
  {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}

# the page q of a tree is on its second side: its place there
def pos.hi(+e: Nat, +a: Nat, +q: Nat, +hd: Few(e), b: {Nat.is_lt(q, Lk.Pages.half(e)) == False{} : Bool}) -> {Nat.add(Nat.add(a, R.Two(e)), Nat.sub(q, Lk.Pages.half(e))) == Nat.add(a, q) : Nat}:
  +z = Lk.Pages.half(e)
  %R.half.two(e, hd) : {Nat.add(Nat.add(a, _), Nat.sub(q, z)) == Nat.add(a, q) : Nat}
  Equal.trans(Nat, Nat.add(Nat.add(a, z), Nat.sub(q, z)), Nat.add(a, Nat.add(z, Nat.sub(q, z))), Nat.add(a, q), K.add.assoc(a, z, Nat.sub(q, z)),
    Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(z, Nat.sub(q, z)), q, K.le.sub(z, q, K.lt.not(q, z, b))))

def Next(+deep: Nat, +z: Lk.Func, +n: Nat, +c: U32) -> Data:
  {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(U32.from_nat(n))), c) == True{} : Bool}

def Under(+t: Lk.Pages, +c: U32) -> Data:
  {U32.is_lt(Lk.Sum.next(Lk.Pages.sum(t)), c) == True{} : Bool}

def under.pair(b: Bool, +l: Lk.Pages, +h: Lk.Pages, +c: U32, x: {b == True{} : Bool} -> Under(l, c), y: {b == False{} : Bool} -> Under(h, c)) -> Under(Lk.Pages.pair(l, h), c):
  match b:
    case True{}:
      %Equal.sym(U32, Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(l, h))), U32.min(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h))), pair.next(l, h)) : {U32.is_lt(_, c) == True{} : Bool}
      min.lt.l(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h)), c, x({==}))
    case False{}:
      %Equal.sym(U32, Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(l, h))), U32.min(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h))), pair.next(l, h)) : {U32.is_lt(_, c) == True{} : Bool}
      min.lt.r(Lk.Sum.next(Lk.Pages.sum(l)), Lk.Sum.next(Lk.Pages.sum(h)), c, y({==}))

def has.side(b: Bool, -l: Lk.Pages, -h: Lk.Pages, -z: Lk.Func, +e: {b == True{} : Bool}, g: Has(Lk.Pages.funcs(Bool.pick(Lk.Pages, b, l, h)), z)) -> Has(Lk.Pages.funcs(l), z):
  match b:
    case True{}:
      g
    case False{}:
      K.ff(Has(Lk.Pages.funcs(l), z), e)

def has.other(b: Bool, -l: Lk.Pages, -h: Lk.Pages, -z: Lk.Func, +e: {b == False{} : Bool}, g: Has(Lk.Pages.funcs(Bool.pick(Lk.Pages, b, l, h)), z)) -> Has(Lk.Pages.funcs(h), z):
  match b:
    case True{}:
      K.ft(Has(Lk.Pages.funcs(h), z), e)
    case False{}:
      g

# the sum of a tree says that the function z of the page q goes
def tree.next(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +q: Nat, +z: Lk.Func, +c: U32, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, good: R.Good(d, n, a, y, deep, t),
  +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, +h: Has(R.Fs(d, t, q), z), +e: Next(deep, z, Nat.add(a, q), c)) -> Under(t, c):
  match d:
    case 0n:
      +g = {good : {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}}
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep), g) : Under(_, c)
      leaf.next(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, z, c, (%g : Has(Lk.Pages.funcs(_), z); h),
        (%K.add.zero(a) : {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(U32.from_nat(_))), c) == True{} : Bool}; (%K.lt.one(q, hq) : Next(deep, z, Nat.add(a, _), c); e)))
    case 1n++f:
      (p, gs) = good
      (gl, gh) = gs
      %Equal.sym(Lk.Pages, t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), p) : Under(_, c)
      under.pair(Nat.is_lt(q, Lk.Pages.half(f)), Lk.Pages.lo(t), Lk.Pages.hi(t), c,
        +b => tree.next(f, Lk.Pages.lo(t), n, a, y, deep, q, z, c, R.le.pred(f, Nu.n32(), hd), gl, (%R.half.two(f, hd) : {Nat.is_lt(q, _) == True{} : Bool}; b),
          has.side(Nat.is_lt(q, Lk.Pages.half(f)), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))), z, b, h), e),
        +b => tree.next(f, Lk.Pages.hi(t), Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Nat.sub(q, Lk.Pages.half(f)), z, c, R.le.pred(f, Nu.n32(), hd), gh, R.rest.lt(f, q, hd, b, hq),
          has.other(Nat.is_lt(q, Lk.Pages.half(f)), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))), z, b, h),
          (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(f)), Nat.sub(q, Lk.Pages.half(f))), Nat.add(a, q), pos.hi(f, a, q, hd, b)) : Next(deep, z, _, c); e)))

def never.not(+c: U32) -> {U32.is_lt(Ord.Page.never(), c) == False{} : Bool}:
  Q.le.not(c, Ord.Page.never(), Ord1.never.le(c))

def two.pages(+c: U32, +r: F.Fns(), -go: F.Fns() -> F.Fns()) -> {r == Lk.Leaving.if(U32.is_lt(Ord.Page.never(), c), r, go) : F.Fns()}:
  %Equal.sym(Bool, U32.is_lt(Ord.Page.never(), c), False{}, never.not(c)) : {r == Lk.Leaving.if(_, r, go) : F.Fns()}
  {==}

# the functions of two halves that go
def leaving.pair(+e: Nat, l: Lk.Pages, h: Lk.Pages, +a: U32, +c: U32, +deep: Nat, +r: F.Fns()) ->
  {Lk.Pages.leaving(1n+e, Lk.Pages.pair(l, h), a, c, deep, r) == Lk.Leaving.if(U32.is_lt(Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(l, h))), c), r, q => Lk.Pages.leaving(e, l, a, c, deep, Lk.Pages.leaving(e, h, U32.add(a, U32.shln(1, e)), c, deep, q))) : F.Fns()}:
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      two.pages(c, r, q => Lk.Pages.leaving(e, Lk.Pages.none{}, a, c, deep, Lk.Pages.leaving(e, Lk.Pages.none{}, U32.add(a, U32.shln(1, e)), c, deep, q)))
    case Lk.Pages.none{} Lk.Pages.page{_, _}:
      {==}
    case Lk.Pages.none{} Lk.Pages.node{_, _, _}:
      {==}
    case Lk.Pages.page{_, _} _:
      {==}
    case Lk.Pages.node{_, _, _} _:
      {==}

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
    case 0n Lk.Pages.none{}:
      h
    case 0n Lk.Pages.node{_, _, _}:
      h
    case 1n+_ Lk.Pages.none{}:
      h
    case 1n++e Lk.Pages.node{+s, +lo, +hi}:
      +r1 = Lk.Pages.leaving(e, hi, U32.add(a, U32.shln(1, e)), c, deep, r)
      if.more(U32.is_lt(Lk.Sum.next(s), c), r, q => Lk.Pages.leaving(e, lo, a, c, deep, Lk.Pages.leaving(e, hi, U32.add(a, U32.shln(1, e)), c, deep, q)), z, h, tree.more(e, lo, a, c, deep, r1, z, tree.more(e, hi, U32.add(a, U32.shln(1, e)), c, deep, r, z, h)))

def leaf.has(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func, +c: U32, +r: F.Fns(), +h: Has(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), z), +e: {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(a)), c) == True{} : Bool}) ->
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
def node.is(+f: Nat, +n: Nat, +a: Nat, -y: Lk.Layout, -deep: Nat, +t: Lk.Pages, good: R.Good(1n+f, n, a, y, deep, t)) -> {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}:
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

def leaving.side(b: Bool, +f: Nat, +l: Lk.Pages, +a: U32, +c: U32, +deep: Nat, +z: Lk.Func, +s: F.Fns(), x: {b == True{} : Bool} -> Has(Lk.Pages.leaving(f, l, a, c, deep, s), z), y: {b == False{} : Bool} -> Has(s, z)) -> Has(Lk.Pages.leaving(f, l, a, c, deep, s), z):
  match b:
    case True{}:
      x({==})
    case False{}:
      tree.more(f, l, a, c, deep, s, z, y({==}))

# b: whether the function is on the first side
def leaving.step(b: Bool, +f: Nat, +t: Lk.Pages, +a: Nat, +deep: Nat, +z: Lk.Func, +c: U32, +r: F.Fns(), +p: {t == Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)) : Lk.Pages}, +u: Under(t, c),
  x: {b == True{} : Bool} -> @+s: F.Fns() -> Has(Lk.Pages.leaving(f, Lk.Pages.lo(t), U32.from_nat(a), c, deep, s), z),
  y: {b == False{} : Bool} -> Has(Lk.Pages.leaving(f, Lk.Pages.hi(t), U32.from_nat(Nat.add(a, R.Two(f))), c, deep, r), z)) -> Has(Lk.Pages.leaving(1n+f, t, U32.from_nat(a), c, deep, r), z):
  %Equal.sym(Lk.Pages, t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), p) : Has(Lk.Pages.leaving(1n+f, _, U32.from_nat(a), c, deep, r), z)
  %Equal.sym(F.Fns(), Lk.Pages.leaving(1n+f, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), U32.from_nat(a), c, deep, r),
    Lk.Leaving.if(U32.is_lt(Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)))), c), r, q => Lk.Pages.leaving(f, Lk.Pages.lo(t), U32.from_nat(a), c, deep, Lk.Pages.leaving(f, Lk.Pages.hi(t), U32.add(U32.from_nat(a), U32.shln(1, f)), c, deep, q))),
    leaving.pair(f, Lk.Pages.lo(t), Lk.Pages.hi(t), U32.from_nat(a), c, deep, r)) : Has(_, z)
  %Equal.sym(Bool, U32.is_lt(Lk.Sum.next(Lk.Pages.sum(Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)))), c), True{}, (%p : {U32.is_lt(Lk.Sum.next(Lk.Pages.sum(_)), c) == True{} : Bool}; u)) :
    Has(Lk.Leaving.if(_, r, q => Lk.Pages.leaving(f, Lk.Pages.lo(t), U32.from_nat(a), c, deep, Lk.Pages.leaving(f, Lk.Pages.hi(t), U32.add(U32.from_nat(a), U32.shln(1, f)), c, deep, q))), z)
  %Equal.sym(U32, U32.add(U32.from_nat(a), U32.shln(1, f)), U32.from_nat(Nat.add(a, R.Two(f))), R.two.after(a, f)) :
    Has(Lk.Pages.leaving(f, Lk.Pages.lo(t), U32.from_nat(a), c, deep, Lk.Pages.leaving(f, Lk.Pages.hi(t), _, c, deep, r)), z)
  leaving.side(b, f, Lk.Pages.lo(t), U32.from_nat(a), c, deep, z, Lk.Pages.leaving(f, Lk.Pages.hi(t), U32.from_nat(Nat.add(a, R.Two(f))), c, deep, r), h => x(h, Lk.Pages.leaving(f, Lk.Pages.hi(t), U32.from_nat(Nat.add(a, R.Two(f))), c, deep, r)), y)

# FACT: when there are c pages, which are more, the functions that go are among these
def leaving.has(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +q: Nat, +z: Lk.Func, +c: U32, +r: F.Fns(), +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +good: R.Good(d, n, a, y, deep, t),
  +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, +h: Has(R.Fs(d, t, q), z), +e: Next(deep, z, Nat.add(a, q), c)) -> Has(Lk.Pages.leaving(d, t, U32.from_nat(a), c, deep, r), z):
  match d:
    case 0n:
      +g = {good : {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}}
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep), g) : Has(Lk.Pages.leaving(0n, _, U32.from_nat(a), c, deep, r), z)
      leaf.has(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, z, c, r, (%g : Has(Lk.Pages.funcs(_), z); h),
        (%K.add.zero(a) : {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(U32.from_nat(_))), c) == True{} : Bool}; (%K.lt.one(q, hq) : Next(deep, z, Nat.add(a, _), c); e)))
    case 1n++f:
      leaving.step(Nat.is_lt(q, Lk.Pages.half(f)), f, t, a, deep, z, c, r, node.is(f, n, a, y, deep, t, good), tree.next(1n+f, t, n, a, y, deep, q, z, c, hd, good, hq, h, e),
        +b => +s => leaving.has(f, Lk.Pages.lo(t), n, a, y, deep, q, z, c, s, R.le.pred(f, Nu.n32(), hd), node.lo(f, n, a, y, deep, t, good), (%R.half.two(f, hd) : {Nat.is_lt(q, _) == True{} : Bool}; b),
          has.side(Nat.is_lt(q, Lk.Pages.half(f)), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))), z, b, h), e),
        +b => leaving.has(f, Lk.Pages.hi(t), Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Nat.sub(q, Lk.Pages.half(f)), z, c, r, R.le.pred(f, Nu.n32(), hd), node.hi(f, n, a, y, deep, t, good), R.rest.lt(f, q, hd, b, hq),
          has.other(Nat.is_lt(q, Lk.Pages.half(f)), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))), z, b, h),
          (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(f)), Nat.sub(q, Lk.Pages.half(f))), Nat.add(a, q), pos.hi(f, a, q, hd, b)) : Next(deep, z, _, c); e)))

# All pages, when there are fewer
# -------------------------------

def append.has(xs: F.Fns(), +r: F.Fns(), +z: Lk.Func, h: Has(xs, z)) -> Has(List.append(&2, Lk.Func, xs, r), z):
  %Equal.sym(E.One(), E.In(List.append(&2, Lk.Func, xs, r), z), E.First(Lk.Func, E.In(r, z), E.In(xs, z)), E.in.app(xs, r, z)) : {Is.some(_) == True{} : Bool}
  first.r(E.In(r, z), E.In(xs, z), h)

def append.more(xs: F.Fns(), +r: F.Fns(), +z: Lk.Func, h: Has(r, z)) -> Has(List.append(&2, Lk.Func, xs, r), z):
  %Equal.sym(E.One(), E.In(List.append(&2, Lk.Func, xs, r), z), E.First(Lk.Func, E.In(r, z), E.In(xs, z)), E.in.app(xs, r, z)) : {Is.some(_) == True{} : Bool}
  first.l(E.In(r, z), E.In(xs, z), h)

def beyond.more(d: Nat, t: Lk.Pages, +n: Nat, +r: F.Fns(), +z: Lk.Func, +h: Has(r, z)) -> Has(Lk.Pages.beyond(d, t, n, r), z):
  match d t:
    case _ Lk.Pages.page{_, +p}:
      if.more(Nat.is_eq(n, 0n), r, q => List.append(&2, Lk.Func, Lk.Page.funcs(p), q), z, h, append.more(Lk.Page.funcs(p), r, z, h))
    case 0n Lk.Pages.none{}:
      h
    case 0n Lk.Pages.node{_, _, _}:
      h
    case 1n+_ Lk.Pages.none{}:
      h
    case 1n++e Lk.Pages.node{_, +lo, +hi}:
      +w = Lk.Pages.half(e)
      if.more(Nat.is_lt(n, Nat.add(w, w)), r, q => Lk.Pages.beyond(e, lo, n, Lk.Pages.beyond(e, hi, Nat.sub(n, w), q)), z, h,
        beyond.more(e, lo, n, Lk.Pages.beyond(e, hi, Nat.sub(n, w), r), z, beyond.more(e, hi, Nat.sub(n, w), r, z, h)))

def beyond.if(b: Bool, -r: F.Fns(), -x: F.Fns() -> F.Fns(), -z: Lk.Func, k: {b == True{} : Bool}, g: Has(x(r), z)) -> Has(Lk.Leaving.if(b, r, x), z):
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

def beyond.none(+e: Nat, +n: Nat, +r: F.Fns(), +z: Lk.Func, g: Has(Lk.Pages.beyond(e, Lk.Pages.none{}, n, Lk.Pages.beyond(e, Lk.Pages.none{}, Nat.sub(n, Lk.Pages.half(e)), r)), z)) -> Has(r, z):
  %beyond.empty(e, Nat.sub(n, Lk.Pages.half(e)), r) : Has(_, z)
  %beyond.empty(e, n, Lk.Pages.beyond(e, Lk.Pages.none{}, Nat.sub(n, Lk.Pages.half(e)), r)) : Has(_, z)
  g

# a tree of two halves, with a function in it
def beyond.pair(+e: Nat, l: Lk.Pages, h: Lk.Pages, +n: Nat, +r: F.Fns(), +z: Lk.Func, k: {Nat.is_lt(n, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))) == True{} : Bool},
  g: Has(Lk.Pages.beyond(e, l, n, Lk.Pages.beyond(e, h, Nat.sub(n, Lk.Pages.half(e)), r)), z)) -> Has(Lk.Pages.beyond(1n+e, Lk.Pages.pair(l, h), n, r), z):
  match l h:
    case Lk.Pages.none{} Lk.Pages.none{}:
      beyond.none(e, n, r, z, g)
    case Lk.Pages.none{} Lk.Pages.page{+s, +p}:
      beyond.if(Nat.is_lt(n, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))), r, q => Lk.Pages.beyond(e, Lk.Pages.none{}, n, Lk.Pages.beyond(e, Lk.Pages.page{s, p}, Nat.sub(n, Lk.Pages.half(e)), q)), z, k, g)
    case Lk.Pages.none{} Lk.Pages.node{+s, +lo, +hi}:
      beyond.if(Nat.is_lt(n, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))), r, q => Lk.Pages.beyond(e, Lk.Pages.none{}, n, Lk.Pages.beyond(e, Lk.Pages.node{s, lo, hi}, Nat.sub(n, Lk.Pages.half(e)), q)), z, k, g)
    case Lk.Pages.page{+s, +p} +h2:
      beyond.if(Nat.is_lt(n, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))), r, q => Lk.Pages.beyond(e, Lk.Pages.page{s, p}, n, Lk.Pages.beyond(e, h2, Nat.sub(n, Lk.Pages.half(e)), q)), z, k, g)
    case Lk.Pages.node{+s, +lo, +hi} +h2:
      beyond.if(Nat.is_lt(n, Nat.add(Lk.Pages.half(e), Lk.Pages.half(e))), r, q => Lk.Pages.beyond(e, Lk.Pages.node{s, lo, hi}, n, Lk.Pages.beyond(e, h2, Nat.sub(n, Lk.Pages.half(e)), q)), z, k, g)

def sub.mono(w: Nat, c: Nat, q: Nat, h: {Nat.is_le(c, q) == True{} : Bool}) -> {Nat.is_le(Nat.sub(c, w), Nat.sub(q, w)) == True{} : Bool}:
  match w c q:
    case 0n +c0 +q0:
      %Equal.sym(Nat, Nat.sub(c0, 0n), c0, K.sub.zero(c0)) : {Nat.is_le(_, Nat.sub(q0, 0n)) == True{} : Bool}
      %Equal.sym(Nat, Nat.sub(q0, 0n), q0, K.sub.zero(q0)) : {Nat.is_le(c0, _) == True{} : Bool}
      h
    case 1n+_ 0n +q0:
      K.le.of_zero(Nat.sub(q0, w))
    case 1n+_ 1n+c1 0n:
      K.ff({Nat.is_le(Nat.sub(1n+c1, w), Nat.sub(0n, w)) == True{} : Bool}, h)
    case 1n+v 1n+c1 1n+q1:
      sub.mono(v, c1, q1, h)

def leaf.beyond(n: Nat, +fs: F.Fns(), +a: U32, +y: Lk.Layout, +deep: Nat, +z: Lk.Func, +r: F.Fns(), h: Has(Lk.Pages.funcs(Lk.Pages.leaf(n, fs, a, y, deep)), z)) -> Has(Lk.Pages.beyond(0n, Lk.Pages.leaf(n, fs, a, y, deep), 0n, r), z):
  match n:
    case 0n:
      K.ff(Has(r, z), h)
    case 1n+_:
      append.has(Lk.Page.funcs(Lk.Page.of(fs, Lk.Layout.places(y))), r, z, h)

def beyond.side(b: Bool, +f: Nat, +l: Lk.Pages, +h: Lk.Pages, +c: Nat, +r: F.Fns(), +z: Lk.Func, x: {b == True{} : Bool} -> @+s: F.Fns() -> Has(Lk.Pages.beyond(f, l, c, s), z), y: {b == False{} : Bool} -> Has(Lk.Pages.beyond(f, h, Nat.sub(c, Lk.Pages.half(f)), r), z)) ->
  Has(Lk.Pages.beyond(f, l, c, Lk.Pages.beyond(f, h, Nat.sub(c, Lk.Pages.half(f)), r)), z):
  match b:
    case True{}:
      x({==}, Lk.Pages.beyond(f, h, Nat.sub(c, Lk.Pages.half(f)), r))
    case False{}:
      beyond.more(f, l, c, Lk.Pages.beyond(f, h, Nat.sub(c, Lk.Pages.half(f)), r), z, y({==}))

def below.two(+f: Nat, +c: Nat, +q: Nat, +hd: Few(f), +e: {Nat.is_le(c, q) == True{} : Bool}, +hq: {Nat.is_lt(q, R.Two(1n+f)) == True{} : Bool}) -> {Nat.is_lt(c, Nat.add(Lk.Pages.half(f), Lk.Pages.half(f))) == True{} : Bool}:
  %Equal.sym(Nat, Lk.Pages.half(f), R.Two(f), R.half.two(f, hd)) : {Nat.is_lt(c, Nat.add(_, _)) == True{} : Bool}
  %R.two.step(f) : {Nat.is_lt(c, _) == True{} : Bool}
  K.le.lt(c, R.Two(1n+f), K.le.trans(1n+c, 1n+q, R.Two(1n+f), e, K.lt.le(q, R.Two(1n+f), hq)))

# FACT: when there are c pages, which are fewer, the functions of the other ones are these
def beyond.has(d: Nat, +t: Lk.Pages, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +q: Nat, +z: Lk.Func, +c: Nat, +r: F.Fns(), +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +good: R.Good(d, n, a, y, deep, t),
  +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, +h: Has(R.Fs(d, t, q), z), +e: {Nat.is_le(c, q) == True{} : Bool}) -> Has(Lk.Pages.beyond(d, t, c, r), z):
  match d:
    case 0n:
      +g = {good : {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}}
      %Equal.sym(Nat, c, 0n, K.le.zero(c, (%K.lt.one(q, hq) : {Nat.is_le(c, _) == True{} : Bool}; e))) : Has(Lk.Pages.beyond(0n, t, _, r), z)
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep), g) : Has(Lk.Pages.beyond(0n, _, 0n, r), z)
      leaf.beyond(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep, z, r, (%g : Has(Lk.Pages.funcs(_), z); h))
    case 1n++f:
      %Equal.sym(Lk.Pages, t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), node.is(f, n, a, y, deep, t, good)) : Has(Lk.Pages.beyond(1n+f, _, c, r), z)
      beyond.pair(f, Lk.Pages.lo(t), Lk.Pages.hi(t), c, r, z, below.two(f, c, q, hd, e, hq),
        beyond.side(Nat.is_lt(q, Lk.Pages.half(f)), f, Lk.Pages.lo(t), Lk.Pages.hi(t), c, r, z,
          +b => +s => beyond.has(f, Lk.Pages.lo(t), n, a, y, deep, q, z, c, s, R.le.pred(f, Nu.n32(), hd), node.lo(f, n, a, y, deep, t, good), (%R.half.two(f, hd) : {Nat.is_lt(q, _) == True{} : Bool}; b),
            has.side(Nat.is_lt(q, Lk.Pages.half(f)), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))), z, b, h), e),
          +b => beyond.has(f, Lk.Pages.hi(t), Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Nat.sub(q, Lk.Pages.half(f)), z, Nat.sub(c, Lk.Pages.half(f)), r, R.le.pred(f, Nu.n32(), hd), node.hi(f, n, a, y, deep, t, good), R.rest.lt(f, q, hd, b, hq),
            has.other(Nat.is_lt(q, Lk.Pages.half(f)), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))), z, b, h), sub.mono(Lk.Pages.half(f), c, q, e))))

# The functions that have another page
# ------------------------------------

def by.false(b: Bool, h: {b == False{} : Bool} -> {True{} == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ft({False{} == True{} : Bool}, h({==}))

def pages.eq(+deep: Nat, +b: U32, +c: U32, +z: Lk.Func, +ne: {Nat.is_eq(M.Pg(deep, b, z), M.Pg(deep, c, z)) == False{} : Bool}, e: {Lk.Page.find(deep, Lk.Func.x(z), b) == Lk.Page.find(deep, Lk.Func.x(z), c) : U32}) -> {True{} == False{} : Bool}:
  %K.eq.refl(M.Pg(deep, b, z)) : {_ == False{} : Bool}
  %Equal.sym(Nat, M.Pg(deep, b, z), M.Pg(deep, c, z), Equal.cong(U32, Nat, u => U32.to_nat(u), Lk.Page.find(deep, Lk.Func.x(z), b), Lk.Page.find(deep, Lk.Func.x(z), c), e)) : {Nat.is_eq(M.Pg(deep, b, z), _) == False{} : Bool}
  ne

# FACT: a function that has another page when there are c pages in place of b moves
def moving.has(m: Bool, +deep: Nat, +t: Lk.Pages, +b: U32, +c: U32, +y: Lk.Layout, +z: Lk.Func, em: {U32.is_lt(b, c) == m : Bool}, +dp: Hs.Deep(deep), +hb: {U32.is_lt(0, b) == True{} : Bool}, +good: R.Good(deep, U32.to_nat(b), 0n, y, deep, t),
  +h: Has(R.Fs(deep, t, M.Pg(deep, b, z)), z), +ne: {Nat.is_eq(M.Pg(deep, b, z), M.Pg(deep, c, z)) == False{} : Bool}) -> Has(Lk.Pages.moving(m, t, c, deep), z):
  match m:
    case True{}:
      leaving.has(deep, t, U32.to_nat(b), 0n, y, deep, M.Pg(deep, b, z), z, c, Nil{}, M.few(deep, dp), good, Hs.page.small(deep, Lk.Func.x(z), b, dp), h,
        (%Equal.sym(U32, U32.from_nat(M.Pg(deep, b, z)), Lk.Page.find(deep, Lk.Func.x(z), b), T.from.to(Lk.Page.find(deep, Lk.Func.x(z), b))) : {U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(_)), c) == True{} : Bool};
         by.false(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(z), U32.inc(Lk.Page.find(deep, Lk.Func.x(z), b))), c),
           g => pages.eq(deep, b, c, z, ne, Equal.sym(U32, Lk.Page.find(deep, Lk.Func.x(z), c), Lk.Page.find(deep, Lk.Func.x(z), b), Hs.page.stay(deep, Lk.Func.x(z), b, c, dp, hb, Ord1.lt.le(b, c, em), g))))))
    case False{}:
      beyond.has(deep, t, U32.to_nat(b), 0n, y, deep, M.Pg(deep, b, z), z, U32.to_nat(c), Nil{}, M.few(deep, dp), good, Hs.page.small(deep, Lk.Func.x(z), b, dp), h,
        (%T.le.to(c, Lk.Page.find(deep, Lk.Func.x(z), b)) : {_ == True{} : Bool};
         by.false(U32.is_le(c, Lk.Page.find(deep, Lk.Func.x(z), b)),
           g => pages.eq(deep, b, c, z, ne, Hs.page.back(deep, Lk.Func.x(z), b, c, Hs.not.lt(b, c, em), g)))))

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

def leaving.all.if(b: Bool, +f: Lk.Func, +more: F.Fns(), -p: Lk.Func -> Data, hf: p(f), h: All(more, p)) -> All(Lk.Leaving.if(b, more, q => Con{f, q}), p):
  match b:
    case True{}:
      (hf, h)
    case False{}:
      h

def funcs.all(fs: F.Fns(), +n: U32, +c: U32, +deep: Nat, +r: F.Fns(), -p: Lk.Func -> Data, h: All(fs, p), hr: All(r, p)) -> All(Lk.Funcs.leaving(fs, n, c, deep, r), p):
  match fs:
    case Nil{}:
      hr
    case Con{+f, +rest}:
      (hf, hs) = h
      leaving.all.if(U32.is_lt(Lk.Hash.next(deep, Lk.Func.x(f), n), c), f, Lk.Funcs.leaving(rest, n, c, deep, r), p, hf, funcs.all(rest, n, c, deep, r, p, hs, hr))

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
    case 0n Lk.Pages.none{}:
      hr
    case 0n Lk.Pages.node{_, _, _}:
      hr
    case 1n+_ Lk.Pages.none{}:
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
    case 0n Lk.Pages.none{}:
      hr
    case 0n Lk.Pages.node{_, _, _}:
      hr
    case 1n+_ Lk.Pages.none{}:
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

def in.all.if(m: E.One(), c: Cmp, +y: Lk.Func, +z: Lk.Func, +f: Lk.Func, -p: Lk.Func -> Data, hy: p(y), ec: {Lk.Func.cmp(z, y) == c : Cmp}, e: {E.First(Lk.Func, m, S.At(Lk.Func, c, Some{y}, None{})) == Some{f} : E.One()}, ih: {m == Some{f} : E.One()} -> K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp})) ->
  K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}):
  match m c:
    case Some{_} _:
      ih(e)
    case None{} EQ{}:
      +q = K.some.inj(Lk.Func, y, f, e)
      ((%q : p(_); hy), (%q : {Lk.Func.cmp(z, _) == EQ{} : Cmp}; ec))
    case None{} LT{}:
      K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e)
    case None{} GT{}:
      K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e)

# FACT: what holds of all of a list holds of the one that one finds, and this is z
def in.all(fs: F.Fns(), +z: Lk.Func, +f: Lk.Func, -p: Lk.Func -> Data, h: All(fs, p), e: {E.In(fs, z) == Some{f} : E.One()}) -> K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}):
  match fs:
    case Nil{}:
      K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e)
    case Con{+y, +rest}:
      (hy, hr) = h
      in.all.if(E.In(rest, z), Lk.Func.cmp(z, y), y, z, f, p, hy, {==}, e, g => in.all(rest, z, f, p, hr, g))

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
