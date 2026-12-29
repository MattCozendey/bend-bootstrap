# Link: the changes of a page
# ===========================
#
# What one finds in a page after its changes (edit.find), and what the changes of a page
# are for the function z: those of its own page only (sets.at, cuts.at).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../../../shared/proofs/label_sorted.bend as S
import ./num_func.bend as F
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs

def Fs.is(fs: F.Fns()) -> Data:
  S.Is(~Lk.Func, ~Lk.Func.cmp, fs)

def Fs.find(fs: F.Fns(), +z: Lk.Func) -> E.One():
  Lb.Sorted.find(~Lk.Func, ~Lk.Func.cmp, fs, z)

# One page
# --------

# what one finds of z after the changes cs, when it was m
def After(cs: List<&2, Lk.Change>, +z: Lk.Func, m: E.One()) -> E.One():
  match cs:
    case Nil{}:
      m
    case Con{Lk.Change.set{+f}, rest}:
      S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, After(rest, z, m))
    case Con{Lk.Change.cut{f}, rest}:
      S.At(Lk.Func, Lk.Func.cmp(z, f), None{}, After(rest, z, m))

# FACT: a page stays in order
def edit.is(cs: List<&2, Lk.Change>, +fs: F.Fns(), +h: Fs.is(fs)) -> Fs.is(Lk.Funcs.edit(cs, fs)):
  match cs:
    case Nil{}:
      h
    case Con{Lk.Change.set{+f}, +rest}:
      S.set.is(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.same, Lk.Funcs.edit(rest, fs), f, edit.is(rest, fs, h))
    case Con{Lk.Change.cut{+f}, +rest}:
      S.cut.is(~Lk.Func, ~Lk.Func.cmp, ~F.trans, Lk.Funcs.edit(rest, fs), f, edit.is(rest, fs, h))

# FACT: what one finds in a page after its changes
def edit.find(cs: List<&2, Lk.Change>, +fs: F.Fns(), +z: Lk.Func, +h: Fs.is(fs)) -> {Fs.find(Lk.Funcs.edit(cs, fs), z) == After(cs, z, Fs.find(fs, z)) : E.One()}:
  match cs:
    case Nil{}:
      {==}
    case Con{Lk.Change.set{+f}, +rest}:
      %edit.find(rest, fs, z, h) : {Fs.find(Lb.Sorted.set(~Lk.Func, ~Lk.Func.cmp, Lk.Funcs.edit(rest, fs), f), z) == S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, _) : E.One()}
      S.set.find(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.trans, ~F.same, Lk.Funcs.edit(rest, fs), f, z)
    case Con{Lk.Change.cut{+f}, +rest}:
      %edit.find(rest, fs, z, h) : {Fs.find(Lb.Sorted.cut(~Lk.Func, ~Lk.Func.cmp, Lk.Funcs.edit(rest, fs), f), z) == S.At(Lk.Func, Lk.Func.cmp(z, f), None{}, _) : E.One()}
      S.cut.find(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.trans, ~F.same, Lk.Funcs.edit(rest, fs), f, z, edit.is(rest, fs, h))

def set.all.if(c: Cmp, +f: Lk.Func, +y: Lk.Func, +rest: F.Fns(), +more: F.Fns(), -p: Lk.Func -> Data, hf: p(f), hy: p(y), hr: S.All(Lk.Func, rest, p), hm: S.All(Lk.Func, more, p)) ->
  S.All(Lk.Func, Lb.Sorted.set.if(Lk.Func, c, f, y, rest, u => more), p):
  match c:
    case LT{}:
      (hf, (hy, hr))
    case EQ{}:
      (hf, hr)
    case GT{}:
      (hy, hm)

def cut.all.if(c: Cmp, +y: Lk.Func, +rest: F.Fns(), +more: F.Fns(), -p: Lk.Func -> Data, hy: p(y), hr: S.All(Lk.Func, rest, p), hm: S.All(Lk.Func, more, p)) ->
  S.All(Lk.Func, Lb.Sorted.cut.if(Lk.Func, c, y, rest, u => more), p):
  match c:
    case LT{}:
      (hy, hr)
    case EQ{}:
      hr
    case GT{}:
      (hy, hm)

# what holds of f and of each of xs
def set.all(xs: F.Fns(), +f: Lk.Func, -p: Lk.Func -> Data, +hf: p(f), h: S.All(Lk.Func, xs, p)) -> S.All(Lk.Func, Lb.Sorted.set(~Lk.Func, ~Lk.Func.cmp, xs, f), p):
  match xs:
    case Nil{}:
      (hf, Unit{})
    case Con{+y, +rest}:
      (hy, +hr) = h
      set.all.if(Lk.Func.cmp(f, y), f, y, rest, Lb.Sorted.set(~Lk.Func, ~Lk.Func.cmp, rest, f), p, hf, hy, hr, set.all(rest, f, p, hf, hr))

def cut.all(xs: F.Fns(), +f: Lk.Func, -p: Lk.Func -> Data, h: S.All(Lk.Func, xs, p)) -> S.All(Lk.Func, Lb.Sorted.cut(~Lk.Func, ~Lk.Func.cmp, xs, f), p):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (hy, +hr) = h
      cut.all.if(Lk.Func.cmp(f, y), y, rest, Lb.Sorted.cut(~Lk.Func, ~Lk.Func.cmp, rest, f), p, hy, hr, cut.all(rest, f, p, hr))

# what holds of each function that comes
def Sets(cs: List<&2, Lk.Change>, -p: Lk.Func -> Data) -> Data:
  match cs:
    case Nil{}:
      Unit
    case Con{Lk.Change.set{f}, rest}:
      K.P2(p(f), Sets(rest, p))
    case Con{Lk.Change.cut{_}, rest}:
      Sets(rest, p)

def edit.all(cs: List<&2, Lk.Change>, +fs: F.Fns(), -p: Lk.Func -> Data, hc: Sets(cs, p), +h: S.All(Lk.Func, fs, p)) -> S.All(Lk.Func, Lk.Funcs.edit(cs, fs), p):
  match cs:
    case Nil{}:
      h
    case Con{Lk.Change.set{+f}, +rest}:
      (hf, hr) = hc
      set.all(Lk.Funcs.edit(rest, fs), f, p, hf, edit.all(rest, fs, p, hr, h))
    case Con{Lk.Change.cut{+f}, +rest}:
      cut.all(Lk.Funcs.edit(rest, fs), f, p, edit.all(rest, fs, p, hc, h))

# All pages
# ---------

def Same(-A: Data, b: Bool, x: Maybe<&2, A>, y: Maybe<&2, A>) -> Maybe<&2, A>:
  match b:
    case True{}:
      x
    case False{}:
      y

# n, when there is nothing in m
def Without(m: E.One(), n: E.One()) -> E.One():
  match m:
    case Some{_}:
      None{}
    case None{}:
      n

# whether p is the page of z among c
def At(+deep: Nat, +c: U32, +p: Nat, z: Lk.Func) -> Bool:
  Nat.is_eq(U32.to_nat(Lk.Page.find(deep, Lk.Func.x(z), c)), p)

def Pg(+deep: Nat, +c: U32, z: Lk.Func) -> Nat:
  U32.to_nat(Lk.Page.find(deep, Lk.Func.x(z), c))

# what the changes t say of z at the page p, when it was m
def Got(+deep: Nat, +t: Lk.Changes, +p: Nat, +z: Lk.Func, m: E.One()) -> E.One():
  After(R.Ch(deep, t, p), z, m)

def same.same(-A: Data, b: Bool, -x: Maybe<&2, A>) -> {Same(A, b, x, x) == x : Maybe<&2, A>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.if(c: Cmp, +bf: Bool, +az: Bool, +f: Lk.Func, +x: E.One(), h: {Cmp.is_eq(c) == True{} : Bool} -> {bf == az : Bool}) ->
  {Same(Lk.Func, bf, S.At(Lk.Func, c, Some{f}, x), x) == Same(Lk.Func, az, E.First(Lk.Func, S.At(Lk.Func, c, Some{f}, None{}), x), x) : E.One()}:
  match c:
    case LT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))
    case EQ{}:
      %h({==}) : {Same(Lk.Func, bf, Some{f}, x) == Same(Lk.Func, _, Some{f}, x) : E.One()}
      {==}
    case GT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))

def one.cut.if(c: Cmp, +bf: Bool, +az: Bool, +f: Lk.Func, +x: E.One(), h: {Cmp.is_eq(c) == True{} : Bool} -> {bf == az : Bool}) ->
  {Same(Lk.Func, bf, S.At(Lk.Func, c, None{}, x), x) == Same(Lk.Func, az, Without(S.At(Lk.Func, c, Some{f}, None{}), x), x) : E.One()}:
  match c:
    case LT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))
    case EQ{}:
      %h({==}) : {Same(Lk.Func, bf, None{}, x) == Same(Lk.Func, _, None{}, x) : E.One()}
      {==}
    case GT{}:
      Equal.trans(E.One(), Same(Lk.Func, bf, x, x), x, Same(Lk.Func, az, x, x), same.same(Lk.Func, bf, x), Equal.sym(E.One(), Same(Lk.Func, az, x, x), x, same.same(Lk.Func, az, x)))

# functions that are equal in the order have one page
def pg.same(+deep: Nat, +c: U32, +p: Nat, +z: Lk.Func, +f: Lk.Func, h: {Cmp.is_eq(Lk.Func.cmp(z, f)) == True{} : Bool}) -> {Nat.is_eq(Pg(deep, c, f), p) == At(deep, c, p, z) : Bool}:
  %F.same.x(z, f, E.is.eq(Lk.Func.cmp(z, f), h)) : {Nat.is_eq(U32.to_nat(Lk.Page.find(deep, _, c)), p) == At(deep, c, p, z) : Bool}
  {==}

# the page p after one change of the page q
def step.if(b: Bool, +deep: Nat, +t: Lk.Changes, +q: Nat, +p: Nat, +k: Lk.Change, +z: Lk.Func, +m: E.One(), eb: {Nat.is_eq(q, p) == b : Bool}, hd: {Nat.is_le(deep, 32n) == True{} : Bool}, hq: {Nat.is_lt(q, R.Two(deep)) == True{} : Bool}, hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.add(deep, t, q, k), p, z, m) == Same(Lk.Func, b, After(Con{k, R.Ch(deep, t, p)}, z, m), Got(deep, t, p, z, m)) : E.One()}:
  match b:
    case True{}:
      +e = K.eq.nat(q, p, eb)
      %e : {After(R.Ch(deep, Lk.Changes.add(deep, t, q, k), _), z, m) == After(Con{k, R.Ch(deep, t, _)}, z, m) : E.One()}
      Equal.cong(R.Changes(), E.One(), l => After(l, z, m), R.Ch(deep, Lk.Changes.add(deep, t, q, k), q), Con{k, R.Ch(deep, t, q)}, R.add.here(deep, t, q, k))
    case False{}:
      Equal.cong(R.Changes(), E.One(), l => After(l, z, m), R.Ch(deep, Lk.Changes.add(deep, t, q, k), p), R.Ch(deep, t, p), R.add.other(deep, t, q, p, k, hd, eb, hq, hp))

def few(+deep: Nat, dp: Hs.Deep(deep)) -> {Nat.is_le(deep, 32n) == True{} : Bool}:
  R.le.pred(deep, 32n, Hs.deep.few(deep, dp))

# one function that comes
def one.set(+deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +f: Lk.Func, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.set{f}), p, z, m) == Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  Equal.trans(E.One(), Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.set{f}), p, z, m), Same(Lk.Func, Nat.is_eq(Pg(deep, c, f), p), S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    step.if(Nat.is_eq(Pg(deep, c, f), p), deep, t, Pg(deep, c, f), p, Lk.Change.set{f}, z, m, {==}, few(deep, dp), Hs.page.small(deep, Lk.Func.x(f), c, dp), hp),
    one.if(Lk.Func.cmp(z, f), Nat.is_eq(Pg(deep, c, f), p), At(deep, c, p, z), f, Got(deep, t, p, z, m), h => pg.same(deep, c, p, z, f, h)))

def one.cut(+deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +f: Lk.Func, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.cut{f}), p, z, m) == Same(Lk.Func, At(deep, c, p, z), Without(S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  Equal.trans(E.One(), Got(deep, Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.cut{f}), p, z, m), Same(Lk.Func, Nat.is_eq(Pg(deep, c, f), p), S.At(Lk.Func, Lk.Func.cmp(z, f), None{}, Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    Same(Lk.Func, At(deep, c, p, z), Without(S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{}), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)),
    step.if(Nat.is_eq(Pg(deep, c, f), p), deep, t, Pg(deep, c, f), p, Lk.Change.cut{f}, z, m, {==}, few(deep, dp), Hs.page.small(deep, Lk.Func.x(f), c, dp), hp),
    one.cut.if(Lk.Func.cmp(z, f), Nat.is_eq(Pg(deep, c, f), p), At(deep, c, p, z), f, Got(deep, t, p, z, m), h => pg.same(deep, c, p, z, f, h)))

def sets.if(b: Bool, +r: E.One(), +a: E.One(), +x: E.One()) -> {Same(Lk.Func, b, E.First(Lk.Func, r, Same(Lk.Func, b, E.First(Lk.Func, a, x), x)), Same(Lk.Func, b, E.First(Lk.Func, a, x), x)) == Same(Lk.Func, b, E.First(Lk.Func, E.First(Lk.Func, r, a), x), x) : E.One()}:
  match b:
    case True{}:
      Equal.sym(E.One(), E.First(Lk.Func, E.First(Lk.Func, r, a), x), E.First(Lk.Func, r, E.First(Lk.Func, a, x)), E.or.assoc(Lk.Func, r, a, x))
    case False{}:
      {==}

# FACT: the functions fs come: what this says at the page p
def sets.at(fs: F.Fns(), +deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.sets(fs, c, deep, t), p, z, m) == Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.In(fs, z), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  match fs:
    case Nil{}:
      Equal.sym(E.One(), Same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m), Got(deep, t, p, z, m)), Got(deep, t, p, z, m), same.same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m)))
    case Con{+f, +rest}:
      +u = Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.set{f})
      +a = S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{})
      +x = Got(deep, t, p, z, m)
      Equal.trans(E.One(), Got(deep, Lk.Changes.sets(rest, c, deep, u), p, z, m), Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.In(rest, z), Got(deep, u, p, z, m)), Got(deep, u, p, z, m)),
        Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.First(Lk.Func, E.In(rest, z), a), x), x),
        sets.at(rest, deep, u, c, p, z, m, dp, hp),
        (%Equal.sym(E.One(), Got(deep, u, p, z, m), Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, a, x), x), one.set(deep, t, c, p, f, z, m, dp, hp)) :
           {Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.In(rest, z), _), _) == Same(Lk.Func, At(deep, c, p, z), E.First(Lk.Func, E.First(Lk.Func, E.In(rest, z), a), x), x) : E.One()};
         sets.if(At(deep, c, p, z), E.In(rest, z), a, x)))

def without.or(r: E.One(), a: E.One(), -x: E.One()) -> {Without(r, Without(a, x)) == Without(E.First(Lk.Func, r, a), x) : E.One()}:
  match r a:
    case Some{_} _:
      {==}
    case None{} Some{_}:
      {==}
    case None{} None{}:
      {==}

def cuts.if(b: Bool, +r: E.One(), +a: E.One(), +x: E.One()) -> {Same(Lk.Func, b, Without(r, Same(Lk.Func, b, Without(a, x), x)), Same(Lk.Func, b, Without(a, x), x)) == Same(Lk.Func, b, Without(E.First(Lk.Func, r, a), x), x) : E.One()}:
  match b:
    case True{}:
      without.or(r, a, x)
    case False{}:
      {==}

# FACT: the functions fs go
def cuts.at(fs: F.Fns(), +deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +z: Lk.Func, +m: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}) ->
  {Got(deep, Lk.Changes.cuts(fs, c, deep, t), p, z, m) == Same(Lk.Func, At(deep, c, p, z), Without(E.In(fs, z), Got(deep, t, p, z, m)), Got(deep, t, p, z, m)) : E.One()}:
  match fs:
    case Nil{}:
      Equal.sym(E.One(), Same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m), Got(deep, t, p, z, m)), Got(deep, t, p, z, m), same.same(Lk.Func, At(deep, c, p, z), Got(deep, t, p, z, m)))
    case Con{+f, +rest}:
      +u = Lk.Changes.add(deep, t, Pg(deep, c, f), Lk.Change.cut{f})
      +a = S.At(Lk.Func, Lk.Func.cmp(z, f), Some{f}, None{})
      +x = Got(deep, t, p, z, m)
      Equal.trans(E.One(), Got(deep, Lk.Changes.cuts(rest, c, deep, u), p, z, m), Same(Lk.Func, At(deep, c, p, z), Without(E.In(rest, z), Got(deep, u, p, z, m)), Got(deep, u, p, z, m)),
        Same(Lk.Func, At(deep, c, p, z), Without(E.First(Lk.Func, E.In(rest, z), a), x), x),
        cuts.at(rest, deep, u, c, p, z, m, dp, hp),
        (%Equal.sym(E.One(), Got(deep, u, p, z, m), Same(Lk.Func, At(deep, c, p, z), Without(a, x), x), one.cut(deep, t, c, p, f, z, m, dp, hp)) :
           {Same(Lk.Func, At(deep, c, p, z), Without(E.In(rest, z), _), _) == Same(Lk.Func, At(deep, c, p, z), Without(E.First(Lk.Func, E.In(rest, z), a), x), x) : E.One()};
         cuts.if(At(deep, c, p, z), E.In(rest, z), a, x)))

# The whole change of a page
# --------------------------
#
# old, new: the function z before and after; mv: z among the functions that move; cut, set:
# z among those that go and come. bb, bc: whether the page is the one of z among the pages
# of before and after.

# a function that moves was there
def Was(mv: E.One(), -old: E.One()) -> Data:
  match mv:
    case Some{f}:
      {old == Some{f} : E.One()}
    case None{}:
      Unit

def Kept(old: E.One(), mv: E.One()) -> Data:
  match old mv:
    case Some{_} None{}:
      {True{} == False{} : Bool}
    case _ _:
      Unit

# a function that has another page moves
def Moves(bb: Bool, bc: Bool, old: E.One(), mv: E.One()) -> Data:
  match bb bc:
    case True{} True{}:
      Unit
    case False{} False{}:
      Unit
    case True{} False{}:
      Kept(old, mv)
    case False{} True{}:
      Kept(old, mv)

def G1(bb: Bool, +mv: E.One(), +old: E.One()) -> E.One():
  +b = bb
  +x = Same(Lk.Func, b, old, None{})
  Same(Lk.Func, b, Without(mv, x), x)

def G2(bb: Bool, bc: Bool, +mv: E.One(), +old: E.One()) -> E.One():
  +x = G1(bb, mv, old)
  Same(Lk.Func, bc, E.First(Lk.Func, mv, x), x)

def G3(bb: Bool, bc: Bool, +mv: E.One(), +old: E.One(), cut: E.One()) -> E.One():
  +b = bc
  +x = G2(bb, b, mv, old)
  Same(Lk.Func, b, Without(cut, x), x)

def G4(bb: Bool, bc: Bool, +mv: E.One(), +old: E.One(), cut: E.One(), set: E.One()) -> E.One():
  +b = bc
  +x = G3(bb, b, mv, old, cut)
  Same(Lk.Func, b, E.First(Lk.Func, set, x), x)

# a home without an edit
def table.none(bb: Bool, bc: Bool, old: E.One(), mv: E.One(), w: Was(mv, old), m: Moves(bb, bc, old, mv)) -> {G4(bb, bc, mv, old, None{}, None{}) == Same(Lk.Func, bc, old, None{}) : E.One()}:
  match bb bc old mv:
    case _ _ None{} Some{+f}:
      K.none.some(Lk.Func, {G4(bb, bc, Some{f}, None{}, None{}, None{}) == Same(Lk.Func, bc, None{}, None{}) : E.One()}, f, w)
    case True{} True{} _ None{}:
      {==}
    case False{} False{} _ None{}:
      {==}
    case True{} False{} None{} None{}:
      {==}
    case False{} True{} None{} None{}:
      {==}
    case True{} False{} Some{_} None{}:
      K.ft({G4(True{}, False{}, None{}, old, None{}, None{}) == None{} : E.One()}, m)
    case False{} True{} Some{+x} None{}:
      K.ft({G4(False{}, True{}, None{}, Some{x}, None{}, None{}) == Some{x} : E.One()}, m)
    case True{} True{} Some{+x} Some{+f}:
      Equal.sym(E.One(), Some{x}, Some{f}, w)
    case False{} True{} Some{+x} Some{+f}:
      Equal.sym(E.One(), Some{x}, Some{f}, w)
    case True{} False{} Some{_} Some{_}:
      {==}
    case False{} False{} Some{_} Some{_}:
      {==}

# a page that is not the one of z has it no more
def table.gone(bb: Bool, old: E.One(), mv: E.One(), w: Was(mv, old), m: Moves(bb, False{}, old, mv)) -> {G2(bb, False{}, mv, old) == None{} : E.One()}:
  match bb old mv:
    case False{} None{} None{}:
      {==}
    case False{} None{} Some{_}:
      {==}
    case False{} Some{_} None{}:
      {==}
    case False{} Some{_} Some{_}:
      {==}
    case True{} None{} None{}:
      {==}
    case True{} None{} Some{_}:
      {==}
    case True{} Some{+x} None{}:
      K.ft({G2(True{}, False{}, None{}, Some{x}) == None{} : E.One()}, m)
    case True{} Some{_} Some{_}:
      {==}

# a function that goes and does not come is not there
def table.cut(bb: Bool, old: E.One(), mv: E.One(), w: Was(mv, old)) -> {G4(bb, True{}, mv, old, old, None{}) == None{} : E.One()}:
  match bb old mv:
    case _ Some{_} _:
      {==}
    case True{} None{} None{}:
      {==}
    case False{} None{} None{}:
      {==}
    case _ None{} Some{+f}:
      K.none.some(Lk.Func, {G4(bb, True{}, Some{f}, None{}, None{}, None{}) == None{} : E.One()}, f, w)

# a home with an edit
def table.some(bb: Bool, bc: Bool, new: E.One(), +old: E.One(), +mv: E.One(), +cut: E.One(), w: Was(mv, old), m: Moves(bb, bc, old, mv), h: {new == None{} : E.One()} -> {cut == old : E.One()}) -> {G4(bb, bc, mv, old, cut, new) == Same(Lk.Func, bc, new, None{}) : E.One()}:
  match bb bc new:
    case _ True{} Some{_}:
      {==}
    case True{} False{} _:
      table.gone(True{}, old, mv, w, m)
    case False{} False{} _:
      table.gone(False{}, old, mv, w, Unit{})
    case +b True{} None{}:
      %Equal.sym(E.One(), cut, old, h({==})) : {G4(b, True{}, mv, old, _, None{}) == None{} : E.One()}
      table.cut(b, old, mv, w)
