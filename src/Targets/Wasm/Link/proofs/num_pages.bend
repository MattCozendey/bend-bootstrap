# Link: the pages of a program
# ============================
#
# After a step each page has exactly the functions of the homes that are for it (step).

import Base
import ../../../../Shared/proofs/numop.bend as Qo
import ../../../../Shared/proofs/list.bend as Ls
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ../../../shared/proofs/home_order.bend as O
import ../../../shared/proofs/label_sorted.bend as S
import ../../../../Shared/proofs/nat.bend as T
import ./num_func.bend as F
import ../../../shared/proofs/registry.bend as G
import ./num_body.bend as Sm
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_moves.bend as M
import ./num_moving.bend as V
import ./num_state.bend as St
import ../../../../Shared/proofs/order.bend as Ord
import ../../../shared/parts.bend as Pt
import ../../../shared/backend.bend as Be
import ../../../shared/homes.bend as Hm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../shared/proofs/turns.bend as Tu

# Things of a sorted list
# -----------------------

def find.all.if(c: Cmp, +y: Lk.Func, +z: Lk.Func, +f: Lk.Func, -more: E.One(), -p: Lk.Func -> Data, hy: p(y), ec: {Lk.Func.cmp(z, y) == c : Cmp}, e: {Lb.Sorted.find.if(Lk.Func, c, y, u => more) == Some{f} : E.One()}, ih: {more == Some{f} : E.One()} -> K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp})) ->
  K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}):
  match c:
    case LT{}:
      K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e)
    case EQ{}:
      +q = K.some.inj(Lk.Func, y, f, e)
      ((%q : p(_); hy), (%q : {Lk.Func.cmp(z, _) == EQ{} : Cmp}; ec))
    case GT{}:
      ih(e)

# what one finds is z, and what holds of all holds of it
def find.all(fs: F.Fns(), +z: Lk.Func, +f: Lk.Func, -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p), e: {M.Fs.find(fs, z) == Some{f} : E.One()}) -> K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}):
  match fs:
    case Nil{}:
      K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e)
    case Con{+y, +rest}:
      (hy, hr) = h
      find.all.if(Lk.Func.cmp(z, y), y, z, f, M.Fs.find(rest, z), p, hy, {==}, e, g => find.all(rest, z, f, p, hr, g))

def same.l(+z: Lk.Func, +f: Lk.Func, +y: Lk.Func, e: {Lk.Func.cmp(z, f) == EQ{} : Cmp}) -> {Lk.Func.cmp(z, y) == Lk.Func.cmp(f, y) : Cmp}:
  Equal.trans(Cmp, Lk.Func.cmp(z, y), Ord.flip(Lk.Func.cmp(y, z)), Lk.Func.cmp(f, y), F.flip(y, z),
    Equal.trans(Cmp, Ord.flip(Lk.Func.cmp(y, z)), Ord.flip(Lk.Func.cmp(y, f)), Lk.Func.cmp(f, y), Equal.cong(Cmp, Cmp, k => Ord.flip(k), Lk.Func.cmp(y, z), Lk.Func.cmp(y, f), F.same(z, f, y, e)), Equal.sym(Cmp, Lk.Func.cmp(f, y), Ord.flip(Lk.Func.cmp(y, f)), F.flip(y, f))))

# functions that are equal in the order find the same
def find.same(fs: F.Fns(), +z: Lk.Func, +f: Lk.Func, +e: {Lk.Func.cmp(z, f) == EQ{} : Cmp}) -> {M.Fs.find(fs, z) == M.Fs.find(fs, f) : E.One()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %Equal.sym(Cmp, Lk.Func.cmp(z, y), Lk.Func.cmp(f, y), same.l(z, f, y, e)) : {Lb.Sorted.find.if(Lk.Func, _, y, u => M.Fs.find(rest, z)) == M.Fs.find(Con{y, rest}, f) : E.One()}
      %find.same(rest, z, f, e) : {Lb.Sorted.find.if(Lk.Func, Lk.Func.cmp(f, y), y, u => M.Fs.find(rest, z)) == Lb.Sorted.find.if(Lk.Func, Lk.Func.cmp(f, y), y, u => _) : E.One()}
      {==}

# FACT: one finds each function of a page there
def self.all(+xs: F.Fns(), h: M.Fs.is(xs)) -> S.All(Lk.Func, xs, x => S.Has(~Lk.Func, ~Lk.Func.cmp, xs, x)):
  S.self.all(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.trans, ~F.refl, xs, h)

# One page of a program
# ---------------------

def At0(+deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, -p: Nat, +fs: F.Fns()) -> Data:
  K.P2(M.Fs.is(fs), S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f)))

def sound.side(c: Bool, +e: Nat, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +q: Nat, +t: Lk.Pages, x: {c == True{} : Bool} -> At0(deep, g, b, Nat.add(a, q), R.Fs(e, Lk.Pages.lo(t), q)),
  y: {c == False{} : Bool} -> At0(deep, g, b, Nat.add(a, q), R.Fs(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e))))) ->
  At0(deep, g, b, Nat.add(a, q), Lk.Pages.funcs(Bool.pick(Lk.Pages, c, R.Leaf(e, Lk.Pages.lo(t), q), R.Leaf(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e)))))):
  match c:
    case True{}:
      x({==})
    case False{}:
      y({==})

# what Sound says of the page q
def sound.at(d: Nat, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +t: Lk.Pages, +q: Nat, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, h: St.Sound(d, deep, g, b, a, t)) -> At0(deep, g, b, Nat.add(a, q), R.Fs(d, t, q)):
  match d:
    case 0n:
      %Equal.sym(Nat, q, 0n, K.lt.one(q, hq)) : At0(deep, g, b, Nat.add(a, _), Lk.Pages.funcs(t))
      %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : At0(deep, g, b, _, Lk.Pages.funcs(t))
      h
    case 1n++e:
      (hl, hh) = h
      sound.side(Nat.is_lt(q, Lk.Pages.half(e)), e, deep, g, b, a, q, t,
        c => sound.at(e, deep, g, b, a, Lk.Pages.lo(t), q, R.le.pred(e, Nu.n32(), hd), (%R.half.two(e, hd) : {Nat.is_lt(q, _) == True{} : Bool}; c), hl),
        +c => (%V.pos.hi(e, a, q, hd, c) : At0(deep, g, b, _, R.Fs(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e))));
          sound.at(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e)), R.le.pred(e, Nu.n32(), hd), R.rest.lt(e, q, hd, c, hq), hh)))

# the function u of h, when it is in a list of functions of which p holds
def fns.nth(bs: List<&2, Ob.Body>, k: Nat, +h: Nt.Home, +n: Nat, +f: Lk.Func, -p: Lk.Func -> Data, a: S.All(Lk.Func, F.Fns.of(bs, h, n, Nil{}), p), e: {E.Nth(bs, h, Nat.add(n, k), k) == Some{f} : E.One()}) -> p(f):
  match bs k:
    case Nil{} _:
      K.none.some(Lk.Func, p(f), f, e)
    case Con{+b, +rest} 0n:
      (hb, _) = a
      %K.some.inj(Lk.Func, F.Fn(h, n, b), f, {(%K.add.zero(n) : {Some{F.Fn(h, _, b)} == Some{f} : E.One()}; e) : {Some{F.Fn(h, n, b)} == Some{f} : E.One()}}) : p(_)
      hb
    case Con{+b, +rest} 1n++j:
      (_, hr) = a
      fns.nth(rest, j, h, 1n+n, f, p, hr, (%Equal.sym(Nat, Nat.add(1n+n, j), Nat.add(n, 1n+j), Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j))) : {E.Nth(rest, h, _, j) == Some{f} : E.One()}; e))

# all functions of a program
# --------------------------

# the predicate of a function that is in its page
def In0(+deep: Nat, +b: U32, +t: Lk.Pages, +f: Lk.Func) -> Data:
  S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, t, St.Page.of(deep, b, f)), f)

# p holds of all functions of the homes gs
def Each(gs: G.Reg(Ob.Obj), -p: Lk.Func -> Data) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, o}, rest}:
      K.P2(S.All(Lk.Func, Lk.Maybe.funcs(h, Some{o}, Nil{}), p), Each(rest, p))

def whole.each(gs: G.Reg(Ob.Obj), +deep: Nat, +b: U32, +t: Lk.Pages, h: St.Whole(gs, deep, b, t)) -> Each(gs, f => In0(deep, b, t, f)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{_, _}, +rest}:
      (a, r) = h
      (a, whole.each(rest, deep, b, t, r))

def whole.if(c: Cmp, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +f: Lk.Func, -p: Lk.Func -> Data, ec: {Hm.Home.cmp(h, i) == c : Cmp}, a: S.All(Lk.Func, Lk.Maybe.funcs(i, Some{o}, Nil{}), p),
  e: {E.Of(G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, o}, x => G.Find(Ob.Obj, rest, h))), h, u) == Some{f} : E.One()}, ih: {St.Fun(rest, h, u) == Some{f} : E.One()} -> p(f)) -> p(f):
  match c:
    case LT{}:
      K.none.some(Lk.Func, p(f), f, e)
    case EQ{}:
      fns.nth(Lk.Obj.bodies(o), u, h, 0n, f, p, (%F.home.funcs(h, o, Nil{}) : S.All(Lk.Func, _, p); (%Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : S.All(Lk.Func, Lk.Home.funcs(_, o, Nil{}), p); a)), e)
    case GT{}:
      ih(e)

# FACT: what holds of all functions of the homes gs holds of the function u of h
def each(gs: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +f: Lk.Func, -p: Lk.Func -> Data, a: Each(gs, p), e: {St.Fun(gs, h, u) == Some{f} : E.One()}) -> p(f):
  match gs:
    case Nil{}:
      K.none.some(Lk.Func, p(f), f, e)
    case Con{Pt.Part{+i, +o}, +rest}:
      (ai, ar) = a
      whole.if(Hm.Home.cmp(h, i), i, o, rest, h, u, f, p, {==}, ai, e, g => each(rest, h, u, f, p, ar, g))

# What one finds in a page
# ------------------------

def its.eq(m: Maybe<&2, Ob.Body>, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +f: Lk.Func, e: {E.Its(h, u, m) == Some{f} : E.One()}) -> K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}):
  match m:
    case Some{+b}:
      +q = K.some.inj(Lk.Func, F.Fn(h, u, b), f, e)
      ((%q : F.Own(_); {==}), (%q : {Lk.Func.cmp(F.Fn(h, u, c0), _) == EQ{} : Cmp}; F.fn.refl(h, u, c0, b)))
    case None{}:
      K.none.some(Lk.Func, K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}), f, e)

# the function u of h is one, with this home and number
def of.eq(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +f: Lk.Func, e: {E.Of(p, h, u) == Some{f} : E.One()}) -> K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}):
  match p:
    case Some{+q}:
      its.eq(List.get(&2, Ob.Body, Lk.Obj.bodies(q), u), h, u, c0, f, e)
    case None{}:
      K.none.some(Lk.Func, K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}), f, e)

def page.eq(+deep: Nat, +b: U32, +z: Lk.Func, +f: Lk.Func, e: {Lk.Func.cmp(z, f) == EQ{} : Cmp}) -> {St.Page.of(deep, b, z) == St.Page.of(deep, b, f) : Nat}:
  %F.same.x(z, f, e) : {St.Page.of(deep, b, z) == U32.to_nat(Lk.Page.find(deep, _, b)) : Nat}
  {==}

def eq.true(+a: Nat, +b: Nat, e: {a == b : Nat}) -> {Nat.is_eq(a, b) == True{} : Bool}:
  %e : {Nat.is_eq(a, _) == True{} : Bool}
  K.eq.refl(a)

# a function that is found is one of the program
def found(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +f: Lk.Func, +e: {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}, i: St.Its(deep, g, b, p, f)) ->
  {Some{f} == M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}) : E.One()}:
  (_, i1) = i
  (pf, ff) = i1
  +z = F.Fn(h, u, c0)
  %Equal.sym(Bool, M.At(deep, b, p, F.Fn(h, u, c0)), True{}, eq.true(St.Page.of(deep, b, F.Fn(h, u, c0)), p, Equal.trans(Nat, St.Page.of(deep, b, F.Fn(h, u, c0)), St.Page.of(deep, b, f), p, page.eq(deep, b, F.Fn(h, u, c0), f, e), pf))) :
    {Some{f} == M.Same(Lk.Func, _, St.Fun(g, h, u), None{}) : E.One()}
  %Equal.sym(Nt.Home, h, F.H(f), F.same.h(F.Fn(h, u, c0), f, e)) : {Some{f} == St.Fun(g, _, u) : E.One()}
  %Equal.sym(Nat, u, F.U(f), F.same.u(F.Fn(h, u, c0), f, e)) : {Some{f} == St.Fun(g, F.H(f), _) : E.One()}
  Equal.sym(E.One(), St.Fun(g, F.H(f), F.U(f)), Some{f}, ff)

def found.of(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +f: Lk.Func, i: K.P2(St.Its(deep, g, b, p, f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp})) ->
  {Some{f} == M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}) : E.One()}:
  (j, e) = i
  found(deep, g, b, p, h, u, c0, f, e, j)

# a function of the program is found
def missing(m: E.One(), t: Bool, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +w: Lk.Pages, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +em: {St.Fun(g, h, u) == m : E.One()}, et: {M.At(deep, b, p, F.Fn(h, u, c0)) == t : Bool},
  +e: {M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)) == None{} : E.One()}, hw: St.Whole(g, deep, b, w)) -> {None{} == M.Same(Lk.Func, t, m, None{}) : E.One()}:
  match m t:
    case _ False{}:
      {==}
    case None{} True{}:
      {==}
    case Some{+f} True{}:
      +q = K.p2.snd(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}, of.eq(G.Get(Ob.Obj, g, h), h, u, c0, f, em))
      +pz = K.eq.nat(St.Page.of(deep, b, F.Fn(h, u, c0)), p, et)
      +pf = Equal.trans(Nat, St.Page.of(deep, b, f), St.Page.of(deep, b, F.Fn(h, u, c0)), p, Equal.sym(Nat, St.Page.of(deep, b, F.Fn(h, u, c0)), St.Page.of(deep, b, f), page.eq(deep, b, F.Fn(h, u, c0), f, q)), pz)
      K.none.some(Lk.Func, {None{} == Some{f} : E.One()}, f,
        Equal.trans(E.One(), None{}, M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), Some{f}, Equal.sym(E.One(), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), None{}, e),
          Equal.trans(E.One(), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), M.Fs.find(R.Fs(deep, w, p), f), Some{f}, find.same(R.Fs(deep, w, p), F.Fn(h, u, c0), f, q),
            (%pf : {M.Fs.find(R.Fs(deep, w, _), f) == Some{f} : E.One()}; each(g, h, u, f, x => In0(deep, b, w, x), whole.each(g, deep, b, w, hw), em)))))

def old.if(m: E.One(), +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +w: Lk.Pages, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +e: {M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)) == m : E.One()}, a: At0(deep, g, b, p, R.Fs(deep, w, p)), hw: St.Whole(g, deep, b, w)) ->
  {m == M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}) : E.One()}:
  match m:
    case Some{+f}:
      (_, al) = a
      found.of(deep, g, b, p, h, u, c0, f, find.all(R.Fs(deep, w, p), F.Fn(h, u, c0), f, x => St.Its(deep, g, b, p, x), al, e))
    case None{}:
      missing(St.Fun(g, h, u), M.At(deep, b, p, F.Fn(h, u, c0)), deep, g, b, w, p, h, u, c0, {==}, {==}, e, hw)

# FACT: what one finds in the page p
def old.find(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +w: Lk.Pages, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, hs: St.Sound(deep, deep, g, b, 0n, w), hw: St.Whole(g, deep, b, w)) ->
  {M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)) == M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}) : E.One()}:
  old.if(M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), deep, g, b, w, p, h, u, c0, {==}, sound.at(deep, deep, g, b, 0n, w, p, M.few(deep, dp), hp, hs), hw)

# Pages that are not there
# ------------------------

def funcs.side(b: Bool, -l: Lk.Pages, -h: Lk.Pages, x: {b == True{} : Bool} -> {Lk.Pages.funcs(l) == Nil{} : F.Fns()}, y: {b == False{} : Bool} -> {Lk.Pages.funcs(h) == Nil{} : F.Fns()}) -> {Lk.Pages.funcs(Bool.pick(Lk.Pages, b, l, h)) == Nil{} : F.Fns()}:
  match b:
    case True{}:
      x({==})
    case False{}:
      y({==})

# FACT: past the first n pages of a tree there is nothing
def good.past(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +q: Nat, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, +g: R.Good(d, n, a, y, deep, t), +e: {Nat.is_le(n, q) == True{} : Bool}) -> {R.Fs(d, t, q) == Nil{} : F.Fns()}:
  match d:
    case 0n:
      +n0 = K.le.zero(n, (%K.lt.one(q, hq) : {Nat.is_le(n, _) == True{} : Bool}; e))
      +w = {g : {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}}
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep), w) : {Lk.Pages.funcs(_) == Nil{} : F.Fns()}
      %Equal.sym(Nat, n, 0n, n0) : {Lk.Pages.funcs(Lk.Pages.leaf(_, Lk.Pages.funcs(t), U32.from_nat(a), y, deep)) == Nil{} : F.Fns()}
      {==}
    case 1n++f:
      funcs.side(Nat.is_lt(q, Lk.Pages.half(f)), R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))),
        b => good.past(f, n, a, y, deep, Lk.Pages.lo(t), q, R.le.pred(f, Nu.n32(), hd), (%R.half.two(f, hd) : {Nat.is_lt(q, _) == True{} : Bool}; b), V.node.lo(f, n, a, y, deep, t, g), e),
        +b => good.past(f, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f)), R.le.pred(f, Nu.n32(), hd), R.rest.lt(f, q, hd, b, hq), V.node.hi(f, n, a, y, deep, t, g), V.sub.mono(Lk.Pages.half(f), n, q, e)))

# a page with a function is there
def page.is(m: Bool, +deep: Nat, +n: Nat, +y: Lk.Layout, +t: Lk.Pages, +q: Nat, +z: Lk.Func, +hd: {Nat.is_le(deep, Nu.n32()) == True{} : Bool}, +hq: {Nat.is_lt(q, R.Two(deep)) == True{} : Bool}, +g: R.Good(deep, n, 0n, y, deep, t), +h: V.Has(R.Fs(deep, t, q), z), em: {Nat.is_lt(q, n) == m : Bool}) -> {Nat.is_lt(q, n) == True{} : Bool}:
  match m:
    case True{}:
      em
    case False{}:
      K.ff({Nat.is_lt(q, n) == True{} : Bool}, (%good.past(deep, n, 0n, y, deep, t, q, hd, hq, g, K.lt.not(q, n, em)) : V.Has(_, z); h))

def zero.lt(+q: Nat, +b: U32, h: {Nat.is_lt(q, U32.to_nat(b)) == True{} : Bool}) -> {U32.is_lt(0, b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_lt(0, b), Nat.is_lt(0n, U32.to_nat(b)), T.lt.to(0, b)) : {_ == True{} : Bool}
  K.le.lt(0n, U32.to_nat(b), K.le.trans(1n, 1n+q, U32.to_nat(b), K.le.of_zero(q), K.lt.le(q, U32.to_nat(b), h)))

# The functions that move
# -----------------------

# f is the function of g with its home and number
def Now(-g: G.Reg(Ob.Obj), f: Lk.Func) -> Data:
  match f:
    case Lk.Func{+x, +h, +u, +a, +ds, +m, +w, +b}:
      {St.Fun(g, h, u) == Some{Lk.Func{x, h, u, a, ds, m, w, b}} : E.One()}

def now.of(f: Lk.Func, -g: G.Reg(Ob.Obj), h: {St.Fun(g, F.H(f), F.U(f)) == Some{f} : E.One()}) -> Now(g, f):
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      h

def now.is(f: Lk.Func, -g: G.Reg(Ob.Obj), h: Now(g, f)) -> {St.Fun(g, F.H(f), F.U(f)) == Some{f} : E.One()}:
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      h

def its.one(+f: Lk.Func, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, -p: Nat, h: St.Its(deep, g, b, p, f)) -> Now(g, f):
  (_, h1) = h
  (_, h2) = h1
  now.of(f, g, h2)

def its.now(fs: F.Fns(), +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, -p: Nat, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> S.All(Lk.Func, fs, f => Now(g, f)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, hr) = h
      (its.one(f, deep, g, b, p, hf), its.now(rest, deep, g, b, p, hr))

# the functions of a tree that is good and right
def every(d: Nat, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +n: Nat, +a: Nat, +y: Lk.Layout, +t: Lk.Pages, gd: R.Good(d, n, a, y, deep, t), hs: St.Sound(d, deep, g, b, a, t)) -> V.Every(d, t, f => Now(g, f)):
  match d:
    case 0n:
      (_, al) = hs
      its.now(Lk.Pages.funcs(t), deep, g, b, a, al)
    case 1n++e:
      (p, gs) = gd
      (gl, gh) = gs
      (sl, sh) = hs
      ((%Equal.sym(Lk.Pages, t, Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t)), p) : S.All(Lk.Func, Lk.Pages.funcs(_), f => Now(g, f));
        %Equal.sym(F.Fns(), Lk.Pages.funcs(Lk.Pages.pair(Lk.Pages.lo(t), Lk.Pages.hi(t))), Nil{}, V.pair.funcs(Lk.Pages.lo(t), Lk.Pages.hi(t))) : S.All(Lk.Func, _, f => Now(g, f)); Unit{}),
       (every(e, deep, g, b, n, a, y, Lk.Pages.lo(t), gl, sl), every(e, deep, g, b, Nat.sub(n, Lk.Pages.half(e)), Nat.add(a, R.Two(e)), y, Lk.Pages.hi(t), gh, sh)))

def now.eq(+g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +f: Lk.Func, i: K.P2(Now(g, f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp})) -> {St.Fun(g, h, u) == Some{f} : E.One()}:
  (j, +e) = i
  %Equal.sym(Nt.Home, h, F.H(f), F.same.h(F.Fn(h, u, c0), f, e)) : {St.Fun(g, _, u) == Some{f} : E.One()}
  %Equal.sym(Nat, u, F.U(f), F.same.u(F.Fn(h, u, c0), f, e)) : {St.Fun(g, F.H(f), _) == Some{f} : E.One()}
  now.is(f, g, j)

# a function that moves was there
def was(m: E.One(), +fs: F.Fns(), +g: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +c0: Ob.Body, all: S.All(Lk.Func, fs, f => Now(g, f)), em: {E.In(fs, F.Fn(h, u, c0)) == m : E.One()}) -> M.Was(m, St.Fun(g, h, u)):
  match m:
    case Some{+f}:
      now.eq(g, h, u, c0, f, V.in.all(fs, F.Fn(h, u, c0), f, x => Now(g, x), all, em))
    case None{}:
      Unit{}

def kept(old: E.One(), mv: E.One(), h: {V.Is.some(old) == True{} : Bool} -> {V.Is.some(mv) == True{} : Bool}) -> M.Kept(old, mv):
  match old mv:
    case Some{_} None{}:
      K.ff({True{} == False{} : Bool}, h({==}))
    case Some{_} Some{_}:
      Unit{}
    case None{} _:
      Unit{}

# the tree w of the program g, which has b pages
def Right(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +y: Lk.Layout, +w: Lk.Pages) -> Data:
  K.P2(R.Good(deep, U32.to_nat(b), 0n, y, deep, w), K.P2(St.Sound(deep, deep, g, b, 0n, w), St.Whole(g, deep, b, w)))

def right.good(-deep: Nat, -g: G.Reg(Ob.Obj), -b: U32, -y: Lk.Layout, -w: Lk.Pages, r: Right(deep, g, b, y, w)) -> R.Good(deep, U32.to_nat(b), 0n, y, deep, w):
  (a, _) = r
  a

def right.sound(-deep: Nat, -g: G.Reg(Ob.Obj), -b: U32, -y: Lk.Layout, -w: Lk.Pages, r: Right(deep, g, b, y, w)) -> St.Sound(deep, deep, g, b, 0n, w):
  (_, r1) = r
  (a, _) = r1
  a

def right.whole(-deep: Nat, -g: G.Reg(Ob.Obj), -b: U32, -y: Lk.Layout, -w: Lk.Pages, r: Right(deep, g, b, y, w)) -> St.Whole(g, deep, b, w):
  (_, r1) = r
  (_, a) = r1
  a

# a function of the program is in its page
def there(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), s: {V.Is.some(St.Fun(g, h, u)) == True{} : Bool}) -> V.Has(R.Fs(deep, w, M.Pg(deep, b, F.Fn(h, u, c0))), F.Fn(h, u, c0)):
  +z = F.Fn(h, u, c0)
  V.find.has(R.Fs(deep, w, M.Pg(deep, b, F.Fn(h, u, c0))), F.Fn(h, u, c0),
    (%Equal.sym(E.One(), M.Fs.find(R.Fs(deep, w, M.Pg(deep, b, F.Fn(h, u, c0))), F.Fn(h, u, c0)), M.Same(Lk.Func, M.At(deep, b, M.Pg(deep, b, F.Fn(h, u, c0)), F.Fn(h, u, c0)), St.Fun(g, h, u), None{}),
        old.find(deep, g, b, w, M.Pg(deep, b, F.Fn(h, u, c0)), h, u, c0, dp, Hs.page.small(deep, F.X(h, u), b, dp), right.sound(deep, g, b, y, w, r), right.whole(deep, g, b, y, w, r))) : {V.Is.some(_) == True{} : Bool};
     %Equal.sym(Bool, M.At(deep, b, M.Pg(deep, b, F.Fn(h, u, c0)), F.Fn(h, u, c0)), True{}, K.eq.refl(M.Pg(deep, b, F.Fn(h, u, c0)))) : {V.Is.some(M.Same(Lk.Func, _, St.Fun(g, h, u), None{})) == True{} : Bool}; s))

# a function with another page moves
def goes(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +ne: {Nat.is_eq(M.Pg(deep, b, F.Fn(h, u, c0)), M.Pg(deep, c, F.Fn(h, u, c0))) == False{} : Bool},
  +s: {V.Is.some(St.Fun(g, h, u)) == True{} : Bool}) -> V.Has(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0)):
  +z = F.Fn(h, u, c0)
  +t = there(deep, g, b, y, w, h, u, c0, dp, r, s)
  +gd = right.good(deep, g, b, y, w, r)
  V.moving.has(U32.is_lt(b, c), deep, w, b, c, y, F.Fn(h, u, c0), {==}, dp,
    zero.lt(M.Pg(deep, b, F.Fn(h, u, c0)), b, page.is(Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), U32.to_nat(b)), deep, U32.to_nat(b), y, w, M.Pg(deep, b, F.Fn(h, u, c0)), F.Fn(h, u, c0), M.few(deep, dp), Hs.page.small(deep, F.X(h, u), b, dp), gd, t, {==})),
    gd, t, ne)

def not.self(x: Bool, e: {x == Bool.not(x) : Bool}) -> {True{} == False{} : Bool}:
  match x:
    case True{}:
      e
    case False{}:
      Equal.sym(Bool, False{}, True{}, e)

def differ(+a: Nat, +b: Nat, +p: Nat, +x: Bool, ea: {Nat.is_eq(a, p) == x : Bool}, eb: {Nat.is_eq(b, p) == Bool.not(x) : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  G.not.by(Nat.is_eq(a, b), e => not.self(x, Equal.trans(Bool, x, Nat.is_eq(a, p), Bool.not(x), Equal.sym(Bool, Nat.is_eq(a, p), x, ea), (%Equal.sym(Nat, a, b, K.eq.nat(a, b, e)) : {Nat.is_eq(_, p) == Bool.not(x) : Bool}; eb))))

def moves(bb: Bool, bc: Bool, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w),
  eb: {M.At(deep, b, p, F.Fn(h, u, c0)) == bb : Bool}, ec: {M.At(deep, c, p, F.Fn(h, u, c0)) == bc : Bool}) -> M.Moves(bb, bc, St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0))):
  match bb bc:
    case True{} True{}:
      Unit{}
    case False{} False{}:
      Unit{}
    case True{} False{}:
      kept(St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0)), s => goes(deep, g, b, c, y, w, h, u, c0, dp, r, differ(M.Pg(deep, b, F.Fn(h, u, c0)), M.Pg(deep, c, F.Fn(h, u, c0)), p, True{}, eb, ec), s))
    case False{} True{}:
      kept(St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0)), s => goes(deep, g, b, c, y, w, h, u, c0, dp, r, differ(M.Pg(deep, b, F.Fn(h, u, c0)), M.Pg(deep, c, F.Fn(h, u, c0)), p, False{}, eb, ec), s))

# A page after the step
# ---------------------

def compose(+ab: Bool, +ac: Bool, +mv: E.One(), +old: E.One(), +cz: E.One(), +sz: E.One(), +m: E.One(), +g1: E.One(), +g2: E.One(), +g3: E.One(), +g4: E.One(),
  em: {m == M.Same(Lk.Func, ab, old, None{}) : E.One()}, e1: {g1 == M.Same(Lk.Func, ab, M.Without(mv, m), m) : E.One()}, e2: {g2 == M.Same(Lk.Func, ac, E.First(Lk.Func, mv, g1), g1) : E.One()},
  e3: {g3 == M.Same(Lk.Func, ac, M.Without(cz, g2), g2) : E.One()}, e4: {g4 == M.Same(Lk.Func, ac, E.First(Lk.Func, sz, g3), g3) : E.One()}) -> {g4 == M.G4(ab, ac, mv, old, cz, sz) : E.One()}:
  +f1 = {(%em : {g1 == M.Same(Lk.Func, ab, M.Without(mv, _), _) : E.One()}; e1) : {g1 == M.G1(ab, mv, old) : E.One()}}
  +f2 = {(%f1 : {g2 == M.Same(Lk.Func, ac, E.First(Lk.Func, mv, _), _) : E.One()}; e2) : {g2 == M.G2(ab, ac, mv, old) : E.One()}}
  +f3 = {(%f2 : {g3 == M.Same(Lk.Func, ac, M.Without(cz, _), _) : E.One()}; e3) : {g3 == M.G3(ab, ac, mv, old, cz) : E.One()}}
  %f3 : {g4 == M.Same(Lk.Func, ac, E.First(Lk.Func, sz, _), _) : E.One()}
  e4

# the changes of a step
def X1(+deep: Nat, +b: U32, mv: F.Fns()) -> Lk.Changes:
  Lk.Changes.cuts(mv, b, deep, Lk.Changes.none{})

def X2(+deep: Nat, +b: U32, +c: U32, +mv: F.Fns()) -> Lk.Changes:
  Lk.Changes.sets(mv, c, deep, X1(deep, b, mv))

def X3(+deep: Nat, +b: U32, +c: U32, +mv: F.Fns(), ct: F.Fns()) -> Lk.Changes:
  Lk.Changes.cuts(ct, c, deep, X2(deep, b, c, mv))

def X4(+deep: Nat, +b: U32, +c: U32, +mv: F.Fns(), ct: F.Fns(), st: F.Fns()) -> Lk.Changes:
  Lk.Changes.sets(st, c, deep, X3(deep, b, c, mv, ct))

# what they say of z at the page p, when it was m there
def got(+deep: Nat, +b: U32, +c: U32, +mv: F.Fns(), +ct: F.Fns(), +st: F.Fns(), +p: Nat, +z: Lk.Func, +m: E.One(), +old: E.One(), +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool},
  em: {m == M.Same(Lk.Func, M.At(deep, b, p, z), old, None{}) : E.One()}) -> {M.Got(deep, X4(deep, b, c, mv, ct, st), p, z, m) == M.G4(M.At(deep, b, p, z), M.At(deep, c, p, z), E.In(mv, z), old, E.In(ct, z), E.In(st, z)) : E.One()}:
  compose(M.At(deep, b, p, z), M.At(deep, c, p, z), E.In(mv, z), old, E.In(ct, z), E.In(st, z), m, M.Got(deep, X1(deep, b, mv), p, z, m), M.Got(deep, X2(deep, b, c, mv), p, z, m), M.Got(deep, X3(deep, b, c, mv, ct), p, z, m), M.Got(deep, X4(deep, b, c, mv, ct, st), p, z, m),
    em,
    (%{Equal.cong(R.Changes(), E.One(), l => M.After(l, z, m), R.Ch(deep, Lk.Changes.none{}, p), Nil{}, R.none.ch(deep, p)) : {M.Got(deep, Lk.Changes.none{}, p, z, m) == m : E.One()}} :
        {M.Got(deep, X1(deep, b, mv), p, z, m) == M.Same(Lk.Func, M.At(deep, b, p, z), M.Without(E.In(mv, z), _), _) : E.One()};
     M.cuts.at(mv, deep, Lk.Changes.none{}, b, p, z, m, dp, hp)),
    M.sets.at(mv, deep, X1(deep, b, mv), c, p, z, m, dp, hp),
    M.cuts.at(ct, deep, X2(deep, b, c, mv), c, p, z, m, dp, hp),
    M.sets.at(st, deep, X3(deep, b, c, mv, ct), c, p, z, m, dp, hp))

# the tree w after a step
def New(+deep: Nat, +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>) -> Lk.Pages:
  Lk.Pages.change(deep, w, Lk.Pages.changes(w, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), U32.to_nat(c), 0, y, deep)

# its page p
def new.page(+deep: Nat, +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +p: Nat, +hp: {Nat.is_lt(p, U32.to_nat(c)) == True{} : Bool}) ->
  {R.Fs(deep, New(deep, b, c, y, w, es), p) == Lk.Funcs.edit(R.Ch(deep, X4(deep, b, c, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), Lk.Edits.cuts(es), Lk.Edits.sets(es)), p), R.Fs(deep, w, p)) : F.Fns()}:
  +x = X4(deep, b, c, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), Lk.Edits.cuts(es), Lk.Edits.sets(es))
  %R.range.ch(deep, U32.to_nat(b), U32.to_nat(c), x, p) : {R.Fs(deep, New(deep, b, c, y, w, es), p) == Lk.Funcs.edit(_, R.Fs(deep, w, p)) : F.Fns()}
  R.change.funcs(deep, w, Lk.Pages.changes(w, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), U32.to_nat(c), 0, y, deep, p, hp)

def get.some(-A: Data, +xs: List<&2, A>, +u: Nat, h: {Nat.is_lt(u, List.length(&2, A, xs)) == True{} : Bool}, e: {List.get(&2, A, xs, u) == None{} : Maybe<&2, A>}) -> {True{} == False{} : Bool}:
  Equal.trans(Bool, True{}, Nat.is_lt(u, List.length(&2, A, xs)), False{}, Equal.sym(Bool, Nat.is_lt(u, List.length(&2, A, xs)), True{}, h), Ls.get.past(A, xs, u, e))

def its.none(m: Maybe<&2, Ob.Body>, +h: Nt.Home, +u: Nat, e: {E.Its(h, u, m) == None{} : E.One()}) -> {m == None{} : Maybe<&2, Ob.Body>}:
  match m:
    case Some{+b}:
      K.none.some(Lk.Func, {Some{b} == None{} : Maybe<&2, Ob.Body>}, F.Fn(h, u, b), Equal.sym(E.One(), Some{F.Fn(h, u, b)}, None{}, e))
    case None{}:
      {==}

# a home has the functions below its count
def of.there(q: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, l: {Nat.is_lt(u, Lk.Maybe.count(q)) == True{} : Bool}, e: {E.Of(q, h, u) == None{} : E.One()}) -> {True{} == False{} : Bool}:
  match q:
    case Some{+o}:
      get.some(Ob.Body, Lk.Obj.bodies(o), u, (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Lk.Obj.count(o), E.count.len(o)) : {Nat.is_lt(u, _) == True{} : Bool}; l),
        its.none(List.get(&2, Ob.Body, Lk.Obj.bodies(o), u), h, u, e))
    case None{}:
      K.lt.zero({True{} == False{} : Bool}, u, l)

def late.all(l: Bool, +q: Maybe<&2, Ob.Obj>, +h: Nt.Home, +u: Nat, -old: E.One(), el: {Nat.is_lt(u, Lk.Maybe.count(q)) == l : Bool}, e: {E.Of(q, h, u) == None{} : E.One()}) -> {E.Late(l, old) == old : E.One()}:
  match l:
    case True{}:
      K.ft({None{} == old : E.One()}, of.there(q, h, u, el, e))
    case False{}:
      {==}

def get.there(-A: Data, +xs: List<&2, A>, +u: Nat, h: {Maybe.is_some(&2, A, List.get(&2, A, xs, u)) == True{} : Bool}) -> {Nat.is_lt(u, List.length(&2, A, xs)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(u, List.length(&2, A, xs)), Maybe.is_some(&2, A, List.get(&2, A, xs, u)), True{}, Ls.get.bound(A, xs, u), h)

def late.there(l: Bool, -m: E.One(), h: {l == True{} : Bool}) -> {E.Late(l, m) == None{} : E.One()}:
  match l:
    case True{}:
      {==}
    case False{}:
      K.ff({E.Late(False{}, m) == None{} : E.One()}, h)

# t: whether the new body b is the old one, c. FACT: then nothing is cut and nothing is set, and the function stays where it is
def news.same(t: Bool, +b: Ob.Body, +c: Ob.Body, +ab: Bool, +ac: Bool, +old: E.One(), +mv: E.One(), +cut: E.One(), +h: Nt.Home, +u: Nat, et: {Lk.Body.is_eq(b, c) == t : Bool}, eo: {old == Some{F.Fn(h, u, c)} : E.One()}, w: M.Was(mv, old), v: M.Moves(ab, ac, old, mv),
  hg: {Some{F.Fn(h, u, b)} == None{} : E.One()} -> {cut == old : E.One()}, e0: {cut == None{} : E.One()}) -> {M.G4(ab, ac, mv, old, cut, E.Its(h, u, E.Newer.if(t, b))) == M.Same(Lk.Func, ac, Some{F.Fn(h, u, b)}, None{}) : E.One()}:
  match t:
    case False{}:
      M.table.some(ab, ac, Some{F.Fn(h, u, b)}, old, mv, cut, w, v, hg)
    case True{}:
      %Equal.sym(E.One(), cut, None{}, e0) : {M.G4(ab, ac, mv, old, _, None{}) == M.Same(Lk.Func, ac, Some{F.Fn(h, u, b)}, None{}) : E.One()}
      %Equal.sym(Ob.Body, b, c, Sm.body.eq(b, c, et)) : {M.G4(ab, ac, mv, old, None{}, None{}) == M.Same(Lk.Func, ac, Some{F.Fn(h, u, _)}, None{}) : E.One()}
      %eo : {M.G4(ab, ac, mv, old, None{}, None{}) == M.Same(Lk.Func, ac, _, None{}) : E.One()}
      M.table.none(ab, ac, old, mv, w, v)

# n, m: the body of the function after the edit and before it
def news.body(n: Maybe<&2, Ob.Body>, m: Maybe<&2, Ob.Body>, +ab: Bool, +ac: Bool, +old: E.One(), +mv: E.One(), +cut: E.One(), +h: Nt.Home, +u: Nat, eo: {old == E.Its(h, u, m) : E.One()}, w: M.Was(mv, old), v: M.Moves(ab, ac, old, mv),
  hg: {E.Its(h, u, n) == None{} : E.One()} -> {cut == old : E.One()}, hc: {Maybe.is_some(&2, Ob.Body, n) == True{} : Bool} -> {cut == None{} : E.One()}) -> {M.G4(ab, ac, mv, old, cut, E.Its(h, u, E.Newer(n, m))) == M.Same(Lk.Func, ac, E.Its(h, u, n), None{}) : E.One()}:
  match n m:
    case None{} _:
      M.table.some(ab, ac, None{}, old, mv, cut, w, v, hg)
    case Some{+b} None{}:
      M.table.some(ab, ac, Some{F.Fn(h, u, b)}, old, mv, cut, w, v, hg)
    case Some{+b} Some{+c}:
      news.same(Lk.Body.is_eq(b, c), b, c, ab, ac, old, mv, cut, h, u, {==}, eo, w, v, hg, hc({==}))

# the function u of a home whose object was o and is now q
def news.table(o: Maybe<&2, Ob.Obj>, q: Maybe<&2, Ob.Obj>, +ab: Bool, +ac: Bool, +old: E.One(), +mv: E.One(), +cut: E.One(), +h: Nt.Home, +u: Nat, +eo: {old == E.Of(o, h, u) : E.One()}, w: M.Was(mv, old), v: M.Moves(ab, ac, old, mv), hg: {E.Of(q, h, u) == None{} : E.One()} -> {cut == old : E.One()},
  +ec: {cut == E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)) : E.One()}) -> {M.G4(ab, ac, mv, old, cut, E.Fresh(o, q, h, u)) == M.Same(Lk.Func, ac, E.Of(q, h, u), None{}) : E.One()}:
  match o q:
    case _ None{}:
      M.table.some(ab, ac, None{}, old, mv, cut, w, v, hg)
    case None{} Some{+q0}:
      M.table.some(ab, ac, E.Of(Some{q0}, h, u), old, mv, cut, w, v, hg)
    case Some{+o0} Some{+q0}:
      news.body(List.get(&2, Ob.Body, Lk.Obj.bodies(q0), u), List.get(&2, Ob.Body, Lk.Obj.bodies(o0), u), ab, ac, old, mv, cut, h, u, eo, w, v, hg,
        x => Equal.trans(E.One(), cut, E.Late(Nat.is_lt(u, Lk.Obj.count(q0)), E.Of(Some{o0}, h, u)), None{}, ec,
          late.there(Nat.is_lt(u, Lk.Obj.count(q0)), E.Of(Some{o0}, h, u), (%E.count.len(q0) : {Nat.is_lt(u, _) == True{} : Bool}; get.there(Ob.Body, Lk.Obj.bodies(q0), u, x)))))

# the function z before and after the step, by the edit of its home
def says.table(m: Maybe<&2, Be.Edit<Ob.Obj>>, +ab: Bool, +ac: Bool, +mv: E.One(), +g: G.Reg(Ob.Obj), +es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +u: Nat, +c0: Ob.Body, gi: G.Is(Ob.Obj, g), w: M.Was(mv, St.Fun(g, h, u)), v: M.Moves(ab, ac, St.Fun(g, h, u), mv), s: E.Says(es, g, h, u, c0, m)) ->
  {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0))) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}) : E.One()}:
  match m:
    case None{}:
      (e1, s1) = s
      (e2, e3) = s1
      %Equal.sym(E.One(), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0)), None{}, e1) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), _) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}) : E.One()}
      %Equal.sym(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), None{}, e2) : {M.G4(ab, ac, mv, St.Fun(g, h, u), _, None{}) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}) : E.One()}
      %Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.edits.get(Ob.Obj, es, g, h, gi)) : {M.G4(ab, ac, mv, St.Fun(g, h, u), None{}, None{}) == M.Same(Lk.Func, ac, E.Of(_, h, u), None{}) : E.One()}
      %Equal.sym(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.Get(Ob.Obj, g, h), e3) : {M.G4(ab, ac, mv, St.Fun(g, h, u), None{}, None{}) == M.Same(Lk.Func, ac, E.Of(_, h, u), None{}) : E.One()}
      M.table.none(ab, ac, St.Fun(g, h, u), mv, w, v)
    case Some{Be.Edit{_, +o, +q}}:
      (e1, s1) = s
      (e6, s2) = s1
      (e3, e5) = s2
      +e2 = {e6 : {E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)) == E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)) : E.One()}}
      +e4 = {e5 : {G.Get(Ob.Obj, g, h) == o : Maybe<&2, Ob.Obj>}}
      %Equal.sym(E.One(), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0)), E.Fresh(o, q, h, u), e1) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), _) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}) : E.One()}
      %Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), G.edits.get(Ob.Obj, es, g, h, gi)) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Fresh(o, q, h, u)) == M.Same(Lk.Func, ac, E.Of(_, h, u), None{}) : E.One()}
      %Equal.sym(Maybe<&2, Ob.Obj>, G.After(Ob.Obj, es, h, G.Get(Ob.Obj, g, h)), q, e3) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Fresh(o, q, h, u)) == M.Same(Lk.Func, ac, E.Of(_, h, u), None{}) : E.One()}
      news.table(o, q, ab, ac, St.Fun(g, h, u), mv, E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), h, u, (%e4 : {E.Of(G.Get(Ob.Obj, g, h), h, u) == E.Of(_, h, u) : E.One()}; {==}), w, v,
        x => Equal.trans(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)), St.Fun(g, h, u), e2,
          (%Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g, h), o, e4) : {E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)) == E.Of(_, h, u) : E.One()}; late.all(Nat.is_lt(u, Lk.Maybe.count(q)), q, h, u, E.Of(o, h, u), {==}, x))), e2)

def at.sorted(-deep: Nat, -g: G.Reg(Ob.Obj), -b: U32, -p: Nat, -fs: F.Fns(), h: At0(deep, g, b, p, fs)) -> M.Fs.is(fs):
  (a, _) = h
  a

def page.sorted(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, r: Right(deep, g, b, y, w)) -> M.Fs.is(R.Fs(deep, w, p)):
  at.sorted(deep, g, b, p, R.Fs(deep, w, p), sound.at(deep, deep, g, b, 0n, w, p, M.few(deep, dp), hp, right.sound(deep, g, b, y, w, r)))

# the functions that move are those of the program
def moving.now(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +r: Right(deep, g, b, y, w)) -> S.All(Lk.Func, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), f => Now(g, f)):
  V.moving.all(U32.is_lt(b, c), deep, w, c, f => Now(g, f), every(deep, deep, g, b, U32.to_nat(b), 0n, y, w, right.good(deep, g, b, y, w, r), right.sound(deep, g, b, y, w, r)))

# FACT: what one finds in the page p after the step
def new.find(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +hc: {Nat.is_lt(p, U32.to_nat(c)) == True{} : Bool},
  +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g)) ->
  {M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), F.Fn(h, u, c0)) == M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}) : E.One()}:
  +mv = Lk.Pages.moving(U32.is_lt(b, c), w, c, deep)
  +x = X4(deep, b, c, mv, Lk.Edits.cuts(es), Lk.Edits.sets(es))
  %Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), new.page(deep, b, c, y, w, es, p, hc)) :
    {M.Fs.find(_, F.Fn(h, u, c0)) == M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}) : E.One()}
  Equal.trans(E.One(), M.Fs.find(Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), F.Fn(h, u, c0)), M.Got(deep, x, p, F.Fn(h, u, c0), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0))),
    M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}),
    M.edit.find(R.Ch(deep, x, p), R.Fs(deep, w, p), F.Fn(h, u, c0), page.sorted(deep, g, b, y, w, p, dp, hp, r)),
    Equal.trans(E.One(), M.Got(deep, x, p, F.Fn(h, u, c0), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0))),
      M.G4(M.At(deep, b, p, F.Fn(h, u, c0)), M.At(deep, c, p, F.Fn(h, u, c0)), E.In(mv, F.Fn(h, u, c0)), St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0))),
      M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}),
      got(deep, b, c, mv, Lk.Edits.cuts(es), Lk.Edits.sets(es), p, F.Fn(h, u, c0), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), St.Fun(g, h, u), dp, hp,
        old.find(deep, g, b, w, p, h, u, c0, dp, hp, right.sound(deep, g, b, y, w, r), right.whole(deep, g, b, y, w, r))),
      says.table(Tu.Edited(Ob.Obj, es, h), M.At(deep, b, p, F.Fn(h, u, c0)), M.At(deep, c, p, F.Fn(h, u, c0)), E.In(mv, F.Fn(h, u, c0)), g, es, h, u, c0, gi,
        was(E.In(mv, F.Fn(h, u, c0)), mv, g, h, u, c0, moving.now(deep, g, b, c, y, w, r), {==}),
        moves(M.At(deep, b, p, F.Fn(h, u, c0)), M.At(deep, c, p, F.Fn(h, u, c0)), deep, g, b, c, y, w, p, h, u, c0, dp, r, {==}, {==}),
        E.says(es, g, h, u, c0, fr))))

# The new pages are right
# -----------------------

# a function is one of the program at its page
def its.of(t: Bool, m: E.One(), +deep: Nat, +g: G.Reg(Ob.Obj), +c: U32, +p: Nat, +f: Lk.Func, own: F.Own(f), et: {M.At(deep, c, p, f) == t : Bool}, em: {St.Fun(g, F.H(f), F.U(f)) == m : E.One()}, e: {M.Same(Lk.Func, t, m, None{}) == Some{f} : E.One()}) -> St.Its(deep, g, c, p, f):
  match t:
    case True{}:
      (own, (K.eq.nat(St.Page.of(deep, c, f), p, et), Equal.trans(E.One(), St.Fun(g, F.H(f), F.U(f)), m, Some{f}, em, e)))
    case False{}:
      K.none.some(Lk.Func, St.Its(deep, g, c, p, f), f, e)

# all functions have the form of a function of a home
def Owns(fs: F.Fns()) -> Data:
  S.All(Lk.Func, fs, f => F.Own(f))

def Comes(cs: R.Changes()) -> Data:
  M.Sets(cs, f => F.Own(f))

def now.own(+f: Lk.Func, +g: G.Reg(Ob.Obj), h: Now(g, f)) -> F.Own(f):
  K.p2.fst(F.Own(f), {Lk.Func.cmp(F.Fn(F.H(f), F.U(f), F.B(f)), f) == EQ{} : Cmp}, of.eq(G.Get(Ob.Obj, g, F.H(f)), F.H(f), F.U(f), F.B(f), f, now.is(f, g, h)))

def nows.own(fs: F.Fns(), +g: G.Reg(Ob.Obj), h: S.All(Lk.Func, fs, f => Now(g, f))) -> Owns(fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, hr) = h
      (now.own(f, g, hf), nows.own(rest, g, hr))

def fns.own(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), hr: Owns(r)) -> Owns(F.Fns.of(bs, h, n, r)):
  match bs:
    case Nil{}:
      hr
    case Con{+b, +rest}:
      (F.own(h, n, b), fns.own(rest, h, 1n+n, r, hr))

def funcs.own(p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +r: F.Fns(), hr: Owns(r)) -> Owns(Lk.Maybe.funcs(h, p, r)):
  match p:
    case Some{+o}:
      %Equal.sym(F.Fns(), Lk.Home.funcs(h, o, r), F.Fns.of(Lk.Obj.bodies(o), h, 0n, r), F.home.funcs(h, o, r)) : Owns(_)
      fns.own(Lk.Obj.bodies(o), h, 0n, r, hr)
    case None{}:
      hr

def news.if.own(t: Bool, +f: Lk.Func, +r: F.Fns(), h: F.Own(f), hr: Owns(r)) -> Owns(Lk.Bodies.news.if(t, x => f, r)):
  match t:
    case True{}:
      hr
    case False{}:
      (h, hr)

def newl.own(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), hr: Owns(r)) -> Owns(E.News.of(bs, cs, h, n, r)):
  match bs cs:
    case Nil{} _:
      hr
    case Con{+b, +rest} Nil{}:
      (F.own(h, n, b), newl.own(rest, Nil{}, h, 1n+n, r, hr))
    case Con{+b, +rest} Con{+c, +more}:
      news.if.own(Lk.Body.is_eq(b, c), F.Fn(h, n, b), E.News.of(rest, more, h, 1n+n, r), F.own(h, n, b), newl.own(rest, more, h, 1n+n, r, hr))

def news.own(o: Maybe<&2, Ob.Obj>, p: Maybe<&2, Ob.Obj>, +h: Nt.Home, +r: F.Fns(), hr: Owns(r)) -> Owns(Lk.Maybe.news(h, o, p, r)):
  match o p:
    case _ None{}:
      hr
    case Some{+e} Some{+q}:
      %Equal.sym(F.Fns(), Lk.Maybe.news(h, Some{e}, Some{q}, r), E.News.of(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r), E.news.of(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r)) : Owns(_)
      newl.own(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r, hr)
    case None{} Some{+q}:
      funcs.own(Some{q}, h, r, hr)

def sets.own(es: List<&2, Be.Edit<Ob.Obj>>) -> Owns(Lk.Edits.sets(es)):
  match es:
    case Nil{}:
      Unit{}
    case Con{Be.Edit{+h, +o, +p}, +rest}:
      news.own(o, p, h, Lk.Edits.sets(rest), sets.own(rest))

def its.own(fs: F.Fns(), +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, -p: Nat, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> Owns(fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (hf, hr) = h
      (hn, _) = hf
      (hn, its.own(rest, deep, g, b, p, hr))

# one change more at the page p
def comes.if(b: Bool, +deep: Nat, +t: Lk.Changes, +q: Nat, +p: Nat, +k: Lk.Change, eb: {Nat.is_eq(q, p) == b : Bool}, hd: {Nat.is_le(deep, Nu.n32()) == True{} : Bool}, hq: {Nat.is_lt(q, R.Two(deep)) == True{} : Bool}, hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, h: Comes(Con{k, R.Ch(deep, t, p)}), g: Comes(R.Ch(deep, t, p))) ->
  Comes(R.Ch(deep, Lk.Changes.add(deep, t, q, k), p)):
  match b:
    case True{}:
      +e = K.eq.nat(q, p, eb)
      %e : Comes(R.Ch(deep, Lk.Changes.add(deep, t, q, k), _))
      %Equal.sym(R.Changes(), R.Ch(deep, Lk.Changes.add(deep, t, q, k), q), Con{k, R.Ch(deep, t, q)}, R.add.here(deep, t, q, k)) : Comes(_)
      %Equal.sym(Nat, q, p, e) : Comes(Con{k, R.Ch(deep, t, _)})
      h
    case False{}:
      %Equal.sym(R.Changes(), R.Ch(deep, Lk.Changes.add(deep, t, q, k), p), R.Ch(deep, t, p), R.add.other(deep, t, q, p, k, hd, eb, hq, hp)) : Comes(_)
      g

def comes.sets(fs: F.Fns(), +deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, hf: Owns(fs), +ht: Comes(R.Ch(deep, t, p))) -> Comes(R.Ch(deep, Lk.Changes.sets(fs, c, deep, t), p)):
  match fs:
    case Nil{}:
      ht
    case Con{+f, +rest}:
      (h, hr) = hf
      comes.sets(rest, deep, Lk.Changes.add(deep, t, M.Pg(deep, c, f), Lk.Change.set{f}), c, p, dp, hp, hr,
        comes.if(Nat.is_eq(M.Pg(deep, c, f), p), deep, t, M.Pg(deep, c, f), p, Lk.Change.set{f}, {==}, M.few(deep, dp), Hs.page.small(deep, Lk.Func.x(f), c, dp), hp, (h, ht), ht))

def comes.cuts(fs: F.Fns(), +deep: Nat, +t: Lk.Changes, +c: U32, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +ht: Comes(R.Ch(deep, t, p))) -> Comes(R.Ch(deep, Lk.Changes.cuts(fs, c, deep, t), p)):
  match fs:
    case Nil{}:
      ht
    case Con{+f, +rest}:
      comes.cuts(rest, deep, Lk.Changes.add(deep, t, M.Pg(deep, c, f), Lk.Change.cut{f}), c, p, dp, hp,
        comes.if(Nat.is_eq(M.Pg(deep, c, f), p), deep, t, M.Pg(deep, c, f), p, Lk.Change.cut{f}, {==}, M.few(deep, dp), Hs.page.small(deep, Lk.Func.x(f), c, dp), hp, ht, ht))

def none.comes(+deep: Nat, +p: Nat) -> Comes(R.Ch(deep, Lk.Changes.none{}, p)):
  %Equal.sym(R.Changes(), R.Ch(deep, Lk.Changes.none{}, p), Nil{}, R.none.ch(deep, p)) : Comes(_)
  Unit{}

def changes.own(+deep: Nat, +b: U32, +c: U32, +mv: F.Fns(), +ct: F.Fns(), +st: F.Fns(), +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, hm: Owns(mv), hs: Owns(st)) -> Comes(R.Ch(deep, X4(deep, b, c, mv, ct, st), p)):
  comes.sets(st, deep, X3(deep, b, c, mv, ct), c, p, dp, hp, hs, comes.cuts(ct, deep, X2(deep, b, c, mv), c, p, dp, hp, comes.sets(mv, deep, X1(deep, b, mv), c, p, dp, hp, hm, comes.cuts(mv, deep, Lk.Changes.none{}, b, p, dp, hp, none.comes(deep, p)))))

def at.its(-deep: Nat, -g: G.Reg(Ob.Obj), -b: U32, -p: Nat, -fs: F.Fns(), h: At0(deep, g, b, p, fs)) -> S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f)):
  (_, a) = h
  a

# each function of the new page p is one of the program
def new.its(xs: F.Fns(), +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +hc: {Nat.is_lt(p, U32.to_nat(c)) == True{} : Bool},
  +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +ho: Owns(xs), hs: S.All(Lk.Func, xs, x => S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, New(deep, b, c, y, w, es), p), x))) -> S.All(Lk.Func, xs, f => St.Its(deep, G.Reg.edits(Ob.Obj, es, g), c, p, f)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (sf, se) = hs
      +of = S.all.head(Lk.Func, f, rest, x => F.Own(x), ho)
      +oe = S.all.tail(Lk.Func, f, rest, x => F.Own(x), ho)
      +fe = F.own.eq(f, of)
      +g2 = G.Reg.edits(Ob.Obj, es, g)
      +n = {(%Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), fe) :
              {M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), _) == M.Same(Lk.Func, M.At(deep, c, p, _), St.Fun(g2, F.H(f), F.U(f)), None{}) : E.One()};
             new.find(deep, g, b, c, y, w, es, p, F.H(f), F.U(f), F.B(f), dp, hp, hc, r, gi, fr)) : {M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), f) == M.Same(Lk.Func, M.At(deep, c, p, f), St.Fun(g2, F.H(f), F.U(f)), None{}) : E.One()}}
      (its.of(M.At(deep, c, p, f), St.Fun(g2, F.H(f), F.U(f)), deep, g2, c, p, f, of, {==}, {==}, Equal.trans(E.One(), M.Same(Lk.Func, M.At(deep, c, p, f), St.Fun(g2, F.H(f), F.U(f)), None{}), M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), f), Some{f},
          Equal.sym(E.One(), M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), f), M.Same(Lk.Func, M.At(deep, c, p, f), St.Fun(g2, F.H(f), F.U(f)), None{}), n), sf)),
       new.its(rest, deep, g, b, c, y, w, es, p, dp, hp, hc, r, gi, fr, oe, se))

# a page that is there
def new.here(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +hc: {Nat.is_lt(p, U32.to_nat(c)) == True{} : Bool},
  +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g)) -> At0(deep, G.Reg.edits(Ob.Obj, es, g), c, p, R.Fs(deep, New(deep, b, c, y, w, es), p)):
  +mv = Lk.Pages.moving(U32.is_lt(b, c), w, c, deep)
  +x = X4(deep, b, c, mv, Lk.Edits.cuts(es), Lk.Edits.sets(es))
  +np = new.page(deep, b, c, y, w, es, p, hc)
  +old = sound.at(deep, deep, g, b, 0n, w, p, M.few(deep, dp), hp, right.sound(deep, g, b, y, w, r))
  +so = {(%Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), np) : M.Fs.is(_);
          M.edit.is(R.Ch(deep, x, p), R.Fs(deep, w, p), at.sorted(deep, g, b, p, R.Fs(deep, w, p), old))) : M.Fs.is(R.Fs(deep, New(deep, b, c, y, w, es), p))}
  (so, new.its(R.Fs(deep, New(deep, b, c, y, w, es), p), deep, g, b, c, y, w, es, p, dp, hp, hc, r, gi, fr,
    (%Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), np) : Owns(_);
     M.edit.all(R.Ch(deep, x, p), R.Fs(deep, w, p), f => F.Own(f), changes.own(deep, b, c, mv, Lk.Edits.cuts(es), Lk.Edits.sets(es), p, dp, hp, nows.own(mv, g, moving.now(deep, g, b, c, y, w, r)), sets.own(es)),
       its.own(R.Fs(deep, w, p), deep, g, b, p, at.its(deep, g, b, p, R.Fs(deep, w, p), old)))),
    self.all(R.Fs(deep, New(deep, b, c, y, w, es), p), so)))

# FACT: the tree after the step is good
def new.good(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +dp: Hs.Deep(deep), r: Right(deep, g, b, y, w)) -> R.Good(deep, U32.to_nat(c), 0n, y, deep, New(deep, b, c, y, w, es)):
  +x = X4(deep, b, c, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), Lk.Edits.cuts(es), Lk.Edits.sets(es))
  R.change.good(deep, w, Lk.Changes.range(deep, U32.to_nat(b), U32.to_nat(c), x), U32.to_nat(b), U32.to_nat(c), 0n, y, deep, M.few(deep, dp), right.good(deep, g, b, y, w, r), R.range.cover(deep, U32.to_nat(b), U32.to_nat(c), x, M.few(deep, dp)))

def new.if(m: Bool, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, em: {Nat.is_lt(p, U32.to_nat(c)) == m : Bool},
  +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g)) -> At0(deep, G.Reg.edits(Ob.Obj, es, g), c, p, R.Fs(deep, New(deep, b, c, y, w, es), p)):
  match m:
    case True{}:
      new.here(deep, g, b, c, y, w, es, p, dp, hp, em, r, gi, fr)
    case False{}:
      %Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Nil{}, good.past(deep, U32.to_nat(c), 0n, y, deep, New(deep, b, c, y, w, es), p, M.few(deep, dp), hp, new.good(deep, g, b, c, y, w, es, dp, r), K.lt.not(p, U32.to_nat(c), em))) :
        At0(deep, G.Reg.edits(Ob.Obj, es, g), c, p, _)
      (Unit{}, Unit{})

# FACT: each page after the step has functions of the program only, its own ones
def new.at(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g)) ->
  At0(deep, G.Reg.edits(Ob.Obj, es, g), c, p, R.Fs(deep, New(deep, b, c, y, w, es), p)):
  new.if(Nat.is_lt(p, U32.to_nat(c)), deep, g, b, c, y, w, es, p, dp, hp, {==}, r, gi, fr)

# Ways through the tree
# ---------------------
#
# A way is a list of turns, the last one first: True{} to the first side.

# the tree at the end of the way
def Down(ws: List<&2, Bool>, t: Lk.Pages) -> Lk.Pages:
  match ws:
    case Nil{}:
      t
    case Con{True{}, rest}:
      Lk.Pages.lo(Down(rest, t))
    case Con{False{}, rest}:
      Lk.Pages.hi(Down(rest, t))

# the place q of the tree of the depth d there, in the whole tree
def Place(ws: List<&2, Bool>, +d: Nat, q: Nat) -> Nat:
  match ws:
    case Nil{}:
      q
    case Con{True{}, rest}:
      Place(rest, 1n+d, q)
    case Con{False{}, rest}:
      Place(rest, 1n+d, Nat.add(R.Two(d), q))

def Whole.depth(ws: List<&2, Bool>, d: Nat) -> Nat:
  match ws:
    case Nil{}:
      d
    case Con{_, rest}:
      Whole.depth(rest, 1n+d)

def two.lt(+d: Nat, +q: Nat, h: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}) -> {Nat.is_lt(q, R.Two(1n+d)) == True{} : Bool}:
  %Equal.sym(Nat, R.Two(1n+d), Nat.add(R.Two(d), R.Two(d)), R.two.step(d)) : {Nat.is_lt(q, _) == True{} : Bool}
  K.lt.le.lt(q, R.Two(d), Nat.add(R.Two(d), R.Two(d)), h, K.le.add(R.Two(d), R.Two(d)))

def two.hi(+d: Nat, +q: Nat, h: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(R.Two(d), q), R.Two(1n+d)) == True{} : Bool}:
  %Equal.sym(Nat, R.Two(1n+d), Nat.add(R.Two(d), R.Two(d)), R.two.step(d)) : {Nat.is_lt(Nat.add(R.Two(d), q), _) == True{} : Bool}
  Equal.trans(Bool, Nat.is_lt(Nat.add(R.Two(d), q), Nat.add(R.Two(d), R.Two(d))), Nat.is_lt(q, R.Two(d)), True{}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(Nat.add(R.Two(d), q), Nat.add(R.Two(d), R.Two(d))), Nat.cmp(q, R.Two(d)), T.cmp.add(R.Two(d), q, R.Two(d))), h)

def add.not(z: Nat, +q: Nat) -> {Nat.is_lt(Nat.add(z, q), z) == False{} : Bool}:
  match z:
    case 0n:
      K.lt.none(q)
    case 1n+y:
      add.not(y, q)

def leaf.lo(+d: Nat, +t: Lk.Pages, +q: Nat, +hd: {Nat.is_le(1n+d, Nu.n32()) == True{} : Bool}, h: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}) -> {R.Leaf(1n+d, t, q) == R.Leaf(d, Lk.Pages.lo(t), q) : Lk.Pages}:
  %Equal.sym(Bool, Nat.is_lt(q, Lk.Pages.half(d)), True{}, (%Equal.sym(Nat, Lk.Pages.half(d), R.Two(d), R.half.two(d, hd)) : {Nat.is_lt(q, _) == True{} : Bool}; h)) :
    {Bool.pick(Lk.Pages, _, R.Leaf(d, Lk.Pages.lo(t), q), R.Leaf(d, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(d)))) == R.Leaf(d, Lk.Pages.lo(t), q) : Lk.Pages}
  {==}

def leaf.hi(+d: Nat, +t: Lk.Pages, +q: Nat, +hd: {Nat.is_le(1n+d, Nu.n32()) == True{} : Bool}) -> {R.Leaf(1n+d, t, Nat.add(R.Two(d), q)) == R.Leaf(d, Lk.Pages.hi(t), q) : Lk.Pages}:
  %R.half.two(d, hd) : {R.Leaf(1n+d, t, Nat.add(_, q)) == R.Leaf(d, Lk.Pages.hi(t), q) : Lk.Pages}
  %Equal.sym(Bool, Nat.is_lt(Nat.add(Lk.Pages.half(d), q), Lk.Pages.half(d)), False{}, add.not(Lk.Pages.half(d), q)) :
    {Bool.pick(Lk.Pages, _, R.Leaf(d, Lk.Pages.lo(t), Nat.add(Lk.Pages.half(d), q)), R.Leaf(d, Lk.Pages.hi(t), Nat.sub(Nat.add(Lk.Pages.half(d), q), Lk.Pages.half(d)))) == R.Leaf(d, Lk.Pages.hi(t), q) : Lk.Pages}
  Equal.cong(Nat, Lk.Pages, n => R.Leaf(d, Lk.Pages.hi(t), n), Nat.sub(Nat.add(Lk.Pages.half(d), q), Lk.Pages.half(d)), q, K.sub.add(Lk.Pages.half(d), q))

def depth.le(ws: List<&2, Bool>, +d: Nat) -> {Nat.is_le(d, Whole.depth(ws, d)) == True{} : Bool}:
  match ws:
    case Nil{}:
      K.le.refl(d)
    case Con{_, +rest}:
      R.le.pred(d, Whole.depth(rest, 1n+d), depth.le(rest, 1n+d))

def Fits(+ws: List<&2, Bool>, +d: Nat) -> Data:
  {Nat.is_le(Whole.depth(ws, d), Nu.n32()) == True{} : Bool}

# the page at a place of the tree at the end of a way
def way.leaf(ws: List<&2, Bool>, +d: Nat, +t: Lk.Pages, +q: Nat, +hd: Fits(ws, d), +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}) -> {R.Leaf(Whole.depth(ws, d), t, Place(ws, d, q)) == R.Leaf(d, Down(ws, t), q) : Lk.Pages}:
  match ws:
    case Nil{}:
      {==}
    case Con{True{}, +rest}:
      Equal.trans(Lk.Pages, R.Leaf(Whole.depth(rest, 1n+d), t, Place(rest, 1n+d, q)), R.Leaf(1n+d, Down(rest, t), q), R.Leaf(d, Lk.Pages.lo(Down(rest, t)), q),
        way.leaf(rest, 1n+d, t, q, hd, two.lt(d, q, hq)), leaf.lo(d, Down(rest, t), q, K.le.trans(1n+d, Whole.depth(rest, 1n+d), Nu.n32(), depth.le(rest, 1n+d), hd), hq))
    case Con{False{}, +rest}:
      Equal.trans(Lk.Pages, R.Leaf(Whole.depth(rest, 1n+d), t, Place(rest, 1n+d, Nat.add(R.Two(d), q))), R.Leaf(1n+d, Down(rest, t), Nat.add(R.Two(d), q)), R.Leaf(d, Lk.Pages.hi(Down(rest, t)), q),
        way.leaf(rest, 1n+d, t, Nat.add(R.Two(d), q), hd, two.hi(d, q, hq)), leaf.hi(d, Down(rest, t), q, K.le.trans(1n+d, Whole.depth(rest, 1n+d), Nu.n32(), depth.le(rest, 1n+d), hd)))

def place.lt(ws: List<&2, Bool>, +d: Nat, +q: Nat, +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}) -> {Nat.is_lt(Place(ws, d, q), R.Two(Whole.depth(ws, d))) == True{} : Bool}:
  match ws:
    case Nil{}:
      hq
    case Con{True{}, +rest}:
      place.lt(rest, 1n+d, q, two.lt(d, q, hq))
    case Con{False{}, +rest}:
      place.lt(rest, 1n+d, Nat.add(R.Two(d), q), two.hi(d, q, hq))

def place.add(ws: List<&2, Bool>, +d: Nat, +x: Nat, +q: Nat) -> {Place(ws, d, Nat.add(x, q)) == Nat.add(Place(ws, d, x), q) : Nat}:
  match ws:
    case Nil{}:
      {==}
    case Con{True{}, +rest}:
      place.add(rest, 1n+d, x, q)
    case Con{False{}, +rest}:
      %K.add.assoc(R.Two(d), x, q) : {Place(rest, 1n+d, _) == Nat.add(Place(rest, 1n+d, Nat.add(R.Two(d), x)), q) : Nat}
      place.add(rest, 1n+d, Nat.add(R.Two(d), x), q)

# FACT: the tree after the step has functions of the program only
def new.sound(d: Nat, +ws: List<&2, Bool>, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +e: {Whole.depth(ws, d) == deep : Nat}, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g)) ->
  St.Sound(d, deep, G.Reg.edits(Ob.Obj, es, g), c, Place(ws, d, 0n), Down(ws, New(deep, b, c, y, w, es))):
  match d:
    case 0n:
      +p = Place(ws, 0n, 0n)
      +n = New(deep, b, c, y, w, es)
      +hp = {(%e : {Nat.is_lt(p, R.Two(_)) == True{} : Bool}; place.lt(ws, 0n, 0n, {==})) : {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}}
      +le = {(%e : {R.Leaf(_, n, p) == Down(ws, n) : Lk.Pages}; way.leaf(ws, 0n, n, 0n, (%Equal.sym(Nat, Whole.depth(ws, 0n), deep, e) : {Nat.is_le(_, Nu.n32()) == True{} : Bool}; M.few(deep, dp)), {==})) : {R.Leaf(deep, n, p) == Down(ws, n) : Lk.Pages}}
      %le : At0(deep, G.Reg.edits(Ob.Obj, es, g), c, p, Lk.Pages.funcs(_))
      new.at(deep, g, b, c, y, w, es, p, dp, hp, r, gi, fr)
    case 1n++f:
      (new.sound(f, Con{True{}, ws}, deep, g, b, c, y, w, es, e, dp, r, gi, fr),
       (%place.add(ws, 1n+f, 0n, R.Two(f)) : St.Sound(f, deep, G.Reg.edits(Ob.Obj, es, g), c, _, Lk.Pages.hi(Down(ws, New(deep, b, c, y, w, es))));
        %K.add.zero(R.Two(f)) : St.Sound(f, deep, G.Reg.edits(Ob.Obj, es, g), c, Place(ws, 1n+f, _), Lk.Pages.hi(Down(ws, New(deep, b, c, y, w, es))));
        new.sound(f, Con{False{}, ws}, deep, g, b, c, y, w, es, e, dp, r, gi, fr)))

# All functions are there
# -----------------------

# there is a page when there is a function
def Room(+g: G.Reg(Ob.Obj), +c: U32) -> Data:
  {Bool.or(Nat.is_eq(St.Count(g), 0n), U32.is_lt(0, c)) == True{} : Bool}

# the function u of the home h is in its page
def new.has(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +hc: {U32.is_lt(0, c) == True{} : Bool},
  e: {St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u) == Some{F.Fn(h, u, c0)} : E.One()}) -> In0(deep, c, New(deep, b, c, y, w, es), F.Fn(h, u, c0)):
  +p = St.Page.of(deep, c, F.Fn(h, u, c0))
  %Equal.sym(E.One(), M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), F.Fn(h, u, c0)), M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}),
    new.find(deep, g, b, c, y, w, es, p, h, u, c0, dp, Hs.page.small(deep, F.X(h, u), c, dp), Qo.lt.nat(Lk.Page.find(deep, F.X(h, u), c), c, Hs.there(deep, F.X(h, u), c, hc)), r, gi, fr)) : {_ == Some{F.Fn(h, u, c0)} : E.One()}
  %Equal.sym(Bool, M.At(deep, c, p, F.Fn(h, u, c0)), True{}, K.eq.refl(p)) : {M.Same(Lk.Func, _, St.Fun(G.Reg.edits(Ob.Obj, es, g), h, u), None{}) == Some{F.Fn(h, u, c0)} : E.One()}
  e

def room.tail(a: Nat, +b: Nat, z: Bool, h: {Bool.or(Nat.is_eq(Nat.add(a, b), 0n), z) == True{} : Bool}) -> {Bool.or(Nat.is_eq(b, 0n), z) == True{} : Bool}:
  match a z:
    case 0n _:
      h
    case 1n+_ True{}:
      K.or.t(Nat.is_eq(b, 0n))
    case 1n+_ False{}:
      K.ff({Bool.or(Nat.is_eq(b, 0n), False{}) == True{} : Bool}, h)

def room.here(a: Nat, -b: Nat, -z: Bool, +i: Nat, e: {a == 1n+i : Nat}, h: {Bool.or(Nat.is_eq(Nat.add(a, b), 0n), z) == True{} : Bool}) -> {z == True{} : Bool}:
  match a:
    case 0n:
      K.zero.succ({z == True{} : Bool}, i, e)
    case 1n+_:
      h

# what comes after some others
def Back(pre: List<&2, Ob.Body>, bs: List<&2, Ob.Body>) -> List<&2, Ob.Body>:
  match pre:
    case Nil{}:
      bs
    case Con{b, rest}:
      Back(rest, Con{b, bs})

def back.get(pre: List<&2, Ob.Body>, +bs: List<&2, Ob.Body>, +j: Nat) -> {List.get(&2, Ob.Body, Back(pre, bs), Nat.add(List.length(&2, Ob.Body, pre), j)) == List.get(&2, Ob.Body, bs, j) : Maybe<&2, Ob.Body>}:
  match pre:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %K.add.succ(List.length(&2, Ob.Body, rest), j) : {List.get(&2, Ob.Body, Back(rest, Con{b, bs}), _) == List.get(&2, Ob.Body, bs, j) : Maybe<&2, Ob.Body>}
      back.get(rest, Con{b, bs}, 1n+j)

# the functions of the home h, whose object is o, from the number of pre on
def new.home(bs: List<&2, Ob.Body>, +pre: List<&2, Ob.Body>, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +o: Ob.Obj, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +hc: {U32.is_lt(0, c) == True{} : Bool},
  +eo: {G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h) == Some{o} : Maybe<&2, Ob.Obj>}, +eb: {Lk.Obj.bodies(o) == Back(pre, bs) : List<&2, Ob.Body>}) ->
  S.All(Lk.Func, F.Fns.of(bs, h, List.length(&2, Ob.Body, pre), Nil{}), f => In0(deep, c, New(deep, b, c, y, w, es), f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +n = List.length(&2, Ob.Body, pre)
      (new.has(deep, g, b, c, y, w, es, h, n, x, dp, r, gi, fr, hc,
         (%Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h), Some{o}, eo) : {E.Of(_, h, n) == Some{F.Fn(h, n, x)} : E.One()};
          %Equal.sym(List<&2, Ob.Body>, Lk.Obj.bodies(o), Back(pre, Con{x, rest}), eb) : {E.Its(h, n, List.get(&2, Ob.Body, _, n)) == Some{F.Fn(h, n, x)} : E.One()};
          %K.add.zero(n) : {E.Its(h, n, List.get(&2, Ob.Body, Back(pre, Con{x, rest}), _)) == Some{F.Fn(h, n, x)} : E.One()};
          %Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Back(pre, Con{x, rest}), Nat.add(n, 0n)), Some{x}, back.get(pre, Con{x, rest}, 0n)) : {E.Its(h, n, _) == Some{F.Fn(h, n, x)} : E.One()}; {==})),
       new.home(rest, Con{x, pre}, deep, g, b, c, y, w, es, h, o, dp, r, gi, fr, hc, eo, eb))

# the functions of a home need a page
def home.room(bs: List<&2, Ob.Body>, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +h: Nt.Home, +o: Ob.Obj, +n: Nat, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g),
  +eo: {G.Get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h) == Some{o} : Maybe<&2, Ob.Obj>}, +eb: {Lk.Obj.bodies(o) == bs : List<&2, Ob.Body>}, rm: {Bool.or(Nat.is_eq(Nat.add(Lk.Obj.count(o), n), 0n), U32.is_lt(0, c)) == True{} : Bool}) ->
  S.All(Lk.Func, F.Fns.of(bs, h, 0n, Nil{}), f => In0(deep, c, New(deep, b, c, y, w, es), f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      new.home(Con{x, rest}, Nil{}, deep, g, b, c, y, w, es, h, o, dp, r, gi, fr,
        room.here(Lk.Obj.count(o), n, U32.is_lt(0, c), List.length(&2, Ob.Body, rest),
          (%E.count.len(o) : {_ == 1n+List.length(&2, Ob.Body, rest) : Nat}; Equal.cong(List<&2, Ob.Body>, Nat, l => List.length(&2, Ob.Body, l), Lk.Obj.bodies(o), Con{x, rest}, eb)), rm), eo, eb)

# FACT: all functions of the program are in the tree after the step
def new.whole(gs: G.Reg(Ob.Obj), +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g),
  hs: S.All(Nb.Part, gs, x => G.Has(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), x)), +rm: Room(gs, c)) -> St.Whole(gs, deep, c, New(deep, b, c, y, w, es)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+h, +o}, +rest}:
      (ho, hr) = hs
      ((%Equal.sym(F.Fns(), Lk.Home.funcs(h, o, Nil{}), F.Fns.of(Lk.Obj.bodies(o), h, 0n, Nil{}), F.home.funcs(h, o, Nil{})) : S.All(Lk.Func, _, f => In0(deep, c, New(deep, b, c, y, w, es), f));
        home.room(Lk.Obj.bodies(o), deep, g, b, c, y, w, es, h, o, St.Count(rest), dp, r, gi, fr, G.has.get(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), h, o, ho), {==}, rm)),
       new.whole(rest, deep, g, b, c, y, w, es, dp, r, gi, fr, hr, room.tail(Lk.Obj.count(o), St.Count(rest), U32.is_lt(0, c), rm)))

# FACT: the tree after the step is the one of the program after the step
def new.right(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Be.Edit<Ob.Obj>>, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(Ob.Obj, g), +fr: Tu.Fair(Ob.Obj, es, g), +rm: Room(G.Reg.edits(Ob.Obj, es, g), c)) ->
  Right(deep, G.Reg.edits(Ob.Obj, es, g), c, y, New(deep, b, c, y, w, es)):
  (new.good(deep, g, b, c, y, w, es, dp, r),
   (new.sound(deep, Nil{}, deep, g, b, c, y, w, es, {==}, dp, r, gi, fr),
    new.whole(G.Reg.edits(Ob.Obj, es, g), deep, g, b, c, y, w, es, dp, r, gi, fr, G.self.all(Ob.Obj, G.Reg.edits(Ob.Obj, es, g), G.edits.is(Ob.Obj, es, g, gi)), rm)))
