# Link: the pages of a program
# ============================
#
# After a step each page has exactly the functions of the homes that are for it (step).

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_sorted.bend as S
import ../../../../Shared/proofs/nat.bend as T
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_body.bend as Sm
import ./num_edit.bend as E
import ./num_tree.bend as R
import ./num_hash.bend as Hs
import ./num_moves.bend as M
import ./num_moving.bend as V
import ./num_state.bend as St
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/split.bend as By

# Things of a sorted list
# -----------------------

# what one finds is z, and what holds of all holds of it
def find.all(fs: F.Fns(), +z: Lk.Func, +f: Lk.Func, -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p), e: {M.Fs.find(fs, z) == Some{f} : E.One()}) -> K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}):
  match fs:
    case Nil{}:
      K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e)
    case Con{+y, +rest}:
      (hy, hr) = h
      By.cmp.of(Lk.Func.cmp(z, y), c => @e2: {Lk.Sorted.find.if(Lk.Func, c, y, u => M.Fs.find(rest, z)) == Some{f} : E.One()} -> K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), ec => e2 => K.none.some(Lk.Func, K.P2(p(f), {Lk.Func.cmp(z, f) == EQ{} : Cmp}), f, e2), ec => e2 => (+q = K.some.inj(Lk.Func, y, f, e2); ((%q : p(_); hy), (%q : {Lk.Func.cmp(z, _) == EQ{} : Cmp}; ec))), ec => e2 => find.all(rest, z, f, p, hr, e2))(e)

# functions that are equal in the order find the same
def find.same(fs: F.Fns(), +z: Lk.Func, +f: Lk.Func, +e: {Lk.Func.cmp(z, f) == EQ{} : Cmp}) -> {M.Fs.find(fs, z) == M.Fs.find(fs, f) : E.One()}:
  match fs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %Equal.sym(Cmp, Lk.Func.cmp(z, y), Lk.Func.cmp(f, y), Equal.trans(Cmp, Lk.Func.cmp(z, y), Ord.flip(Lk.Func.cmp(y, z)), Lk.Func.cmp(f, y), F.flip(y, z), Equal.trans(Cmp, Ord.flip(Lk.Func.cmp(y, z)), Ord.flip(Lk.Func.cmp(y, f)), Lk.Func.cmp(f, y), Equal.cong(Cmp, Cmp, k => Ord.flip(k), Lk.Func.cmp(y, z), Lk.Func.cmp(y, f), F.same(z, f, y, e)), Equal.sym(Cmp, Lk.Func.cmp(f, y), Ord.flip(Lk.Func.cmp(y, f)), F.flip(y, f))))) : {Lk.Sorted.find.if(Lk.Func, _, y, u => M.Fs.find(rest, z)) == M.Fs.find(fs, f) : E.One()}
      %find.same(rest, z, f, e) : {Lk.Sorted.find.if(Lk.Func, Lk.Func.cmp(f, y), y, u => M.Fs.find(rest, z)) == Lk.Sorted.find.if(Lk.Func, Lk.Func.cmp(f, y), y, u => _) : E.One()}
      {==}

# One page of a program
# ---------------------

def At0(+deep: Nat, -g: G.Reg(), +b: U32, -p: Nat, +fs: F.Fns()) -> Data:
  K.P2(M.Fs.is(fs), S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f)))

# what Sound says of the page q
def sound.at(d: Nat, +deep: Nat, -g: G.Reg(), +b: U32, +a: Nat, +t: Lk.Pages, +q: Nat, +hd: {Nat.is_le(d, 32n) == True{} : Bool}, +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, h: St.Sound(d, deep, g, b, a, t)) -> At0(deep, g, b, Nat.add(a, q), R.Fs(d, t, q)):
  match d:
    case 0n:
      %Equal.sym(Nat, q, 0n, K.lt.one(q, hq)) : At0(deep, g, b, Nat.add(a, _), Lk.Pages.funcs(t))
      %Equal.sym(Nat, Nat.add(a, 0n), a, K.add.zero(a)) : At0(deep, g, b, _, Lk.Pages.funcs(t))
      h
    case 1n++e:
      (hl, hh) = h
      By.bool(Nat.is_lt(q, Lk.Pages.half(e)), c2 => @x: ({c2 == True{} : Bool} -> At0(deep, g, b, Nat.add(a, q), R.Fs(e, Lk.Pages.lo(t), q))) -> @y: ({c2 == False{} : Bool} -> At0(deep, g, b, Nat.add(a, q), R.Fs(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e))))) -> At0(deep, g, b, Nat.add(a, q), Lk.Pages.funcs(Bool.pick(Lk.Pages, c2, R.Leaf(e, Lk.Pages.lo(t), q), R.Leaf(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e)))))), x => y => x({==}), x => y => y({==}))(c => sound.at(e, deep, g, b, a, Lk.Pages.lo(t), q, R.le.pred(e, 32n, hd), (%R.half.two(e, hd) : {Nat.is_lt(q, _) == True{} : Bool}; c), hl))(+c => (%V.pos.hi(e, a, q, hd, c) : At0(deep, g, b, _, R.Fs(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e)))); sound.at(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e)), R.le.pred(e, 32n, hd), R.rest.lt(e, q, hd, c, hq), hh)))

# the function u of h, when it is in a list of functions of which p holds
def fns.nth(bs: List<&2, Ob.Body>, k: Nat, +h: Nt.Home, +n: Nat, +f: Lk.Func, -p: Lk.Func -> Data, a: S.All(Lk.Func, F.Fns.of(bs, h, n, Nil{}), p), e: {E.Nth(bs, h, Nat.add(n, k), k) == Some{f} : E.One()}) -> p(f):
  match bs k:
    case Nil{} _:
      K.none.some(Lk.Func, p(f), f, e)
    case Con{+b, _} 0n:
      (hb, _) = a
      %K.some.inj(Lk.Func, F.Fn(h, n, b), f, {(%K.add.zero(n) : {Some{F.Fn(h, _, b)} == Some{f} : E.One()}; e) : {Some{F.Fn(h, n, b)} == Some{f} : E.One()}}) : p(_)
      hb
    case Con{_, +rest} 1n++j:
      (_, hr) = a
      fns.nth(rest, j, h, 1n+n, f, p, hr, (%Equal.sym(Nat, Nat.add(1n+n, j), Nat.add(n, 1n+j), Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j))) : {E.Nth(rest, h, _, j) == Some{f} : E.One()}; e))

# all functions of a program
# --------------------------

# the predicate of a function that is in its page
def In0(+deep: Nat, +b: U32, +t: Lk.Pages, +f: Lk.Func) -> Data:
  S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, t, St.Page.of(deep, b, f)), f)

# p holds of all functions of the homes gs
def Each(gs: G.Reg(), -p: Lk.Func -> Data) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nb.Part{h, o}, rest}:
      K.P2(S.All(Lk.Func, Lk.Maybe.funcs(h, Some{o}, Nil{}), p), Each(rest, p))

def whole.each(gs: G.Reg(), +deep: Nat, +b: U32, +t: Lk.Pages, h: St.Whole(gs, deep, b, t)) -> Each(gs, f => In0(deep, b, t, f)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{_, _}, +rest}:
      (a, r) = h
      (a, whole.each(rest, deep, b, t, r))

# FACT: what holds of all functions of the homes gs holds of the function u of h
def each(gs: G.Reg(), +h: Nt.Home, +u: Nat, +f: Lk.Func, -p: Lk.Func -> Data, a: Each(gs, p), e: {St.Fun(gs, h, u) == Some{f} : E.One()}) -> p(f):
  match gs:
    case Nil{}:
      K.none.some(Lk.Func, p(f), f, e)
    case Con{Nb.Part{+i, +o}, +rest}:
      (ai, ar) = a
      By.cmp.of(Lk.Home.cmp(h, i), c => @e2: {E.Of(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, x => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))), h, u) == Some{f} : E.One()} -> p(f), ec => e2 => K.none.some(Lk.Func, p(f), f, e2), ec => e2 => fns.nth(Lk.Obj.bodies(o), u, h, 0n, f, p, (%F.home.funcs(h, o, Nil{}) : S.All(Lk.Func, _, p); (%Equal.sym(Nt.Home, h, i, O.home.eq(h, i, ec)) : S.All(Lk.Func, Lk.Home.funcs(_, o, Nil{}), p); ai)), e2), ec => e2 => each(rest, h, u, f, p, ar, e2))(e)

# the function u of h is one, with this home and number
def of.eq(p: G.Obj(), +h: Nt.Home, +u: Nat, +c0: Ob.Body, +f: Lk.Func, e: {E.Of(p, h, u) == Some{f} : E.One()}) -> K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}):
  match p:
    case Some{+q}:
      By.maybe(Ob.Body, List.get(&2, Ob.Body, Lk.Obj.bodies(q), u), m => @e2: {E.Its(h, u, m) == Some{f} : E.One()} -> K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}), e2 => K.none.some(Lk.Func, K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}), f, e2), +b => e2 => (+q2 = K.some.inj(Lk.Func, F.Fn(h, u, b), f, e2); ((%q2 : F.Own(_); {==}), (%q2 : {Lk.Func.cmp(F.Fn(h, u, c0), _) == EQ{} : Cmp}; F.fn.refl(h, u, c0, b)))))(e)
    case None{}:
      K.none.some(Lk.Func, K.P2(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}), f, e)

def page.eq(+deep: Nat, +b: U32, +z: Lk.Func, +f: Lk.Func, e: {Lk.Func.cmp(z, f) == EQ{} : Cmp}) -> {St.Page.of(deep, b, z) == St.Page.of(deep, b, f) : Nat}:
  %F.same.x(z, f, e) : {St.Page.of(deep, b, z) == U32.to_nat(Lk.Page.find(deep, _, b)) : Nat}
  {==}

def found.of(+deep: Nat, +g: G.Reg(), +b: U32, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +f: Lk.Func, i: K.P2(St.Its(deep, g, b, p, f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp})) ->
  {Some{f} == M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}) : E.One()}:
  (j, +e) = i
  (_, i1) = j
  (pf, ff) = i1
  +z = F.Fn(h, u, c0)
  %Equal.sym(Bool, M.At(deep, b, p, F.Fn(h, u, c0)), True{}, (%Equal.trans(Nat, St.Page.of(deep, b, F.Fn(h, u, c0)), St.Page.of(deep, b, f), p, page.eq(deep, b, F.Fn(h, u, c0), f, e), pf) : {Nat.is_eq(St.Page.of(deep, b, F.Fn(h, u, c0)), _) == True{} : Bool}; K.eq.refl(St.Page.of(deep, b, F.Fn(h, u, c0))))) : {Some{f} == M.Same(Lk.Func, _, St.Fun(g, h, u), None{}) : E.One()}
  %Equal.sym(Nt.Home, h, F.H(f), F.same.h(F.Fn(h, u, c0), f, e)) : {Some{f} == St.Fun(g, _, u) : E.One()}
  %Equal.sym(Nat, u, F.U(f), F.same.u(F.Fn(h, u, c0), f, e)) : {Some{f} == St.Fun(g, F.H(f), _) : E.One()}
  Equal.sym(E.One(), St.Fun(g, F.H(f), F.U(f)), Some{f}, ff)

# a function of the program is found
def missing(m: E.One(), t: Bool, +deep: Nat, +g: G.Reg(), +b: U32, +w: Lk.Pages, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +em: {St.Fun(g, h, u) == m : E.One()}, et: {M.At(deep, b, p, F.Fn(h, u, c0)) == t : Bool},
  +e: {M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)) == None{} : E.One()}, hw: St.Whole(g, deep, b, w)) -> {None{} == M.Same(Lk.Func, t, m, None{}) : E.One()}:
  match m t:
    case _ False{}:
      {==}
    case None{} True{}:
      {==}
    case Some{+f} True{}:
      +q = K.p2.snd(F.Own(f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}, of.eq(G.Get(g, h), h, u, c0, f, em))
      +pz = K.eq.nat(St.Page.of(deep, b, F.Fn(h, u, c0)), p, et)
      +pf = Equal.trans(Nat, St.Page.of(deep, b, f), St.Page.of(deep, b, F.Fn(h, u, c0)), p, Equal.sym(Nat, St.Page.of(deep, b, F.Fn(h, u, c0)), St.Page.of(deep, b, f), page.eq(deep, b, F.Fn(h, u, c0), f, q)), pz)
      K.none.some(Lk.Func, {None{} == m : E.One()}, f,
        Equal.trans(E.One(), None{}, M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), m, Equal.sym(E.One(), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), None{}, e),
          Equal.trans(E.One(), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), M.Fs.find(R.Fs(deep, w, p), f), m, find.same(R.Fs(deep, w, p), F.Fn(h, u, c0), f, q),
            (%pf : {M.Fs.find(R.Fs(deep, w, _), f) == m : E.One()}; each(g, h, u, f, x => In0(deep, b, w, x), whole.each(g, deep, b, w, hw), em)))))

# FACT: what one finds in the page p
def old.find(+deep: Nat, +g: G.Reg(), +b: U32, +w: Lk.Pages, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, hs: St.Sound(deep, deep, g, b, 0n, w), hw: St.Whole(g, deep, b, w)) ->
  {M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)) == M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}) : E.One()}:
  {\{Some: +f => +e2 => \{Tuple: _ => al => found.of(deep, g, b, p, h, u, c0, f, find.all(R.Fs(deep, w, p), F.Fn(h, u, c0), f, x => St.Its(deep, g, b, p, x), al, e2)); \{}}; \{None: +e2 => a2 => missing(St.Fun(g, h, u), M.At(deep, b, p, F.Fn(h, u, c0)), deep, g, b, w, p, h, u, c0, {==}, {==}, e2, hw); \{}}} : @m2: E.One() -> @+e2: {M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)) == m2 : E.One()} -> @a2: At0(deep, g, b, p, R.Fs(deep, w, p)) -> {m2 == M.Same(Lk.Func, M.At(deep, b, p, F.Fn(h, u, c0)), St.Fun(g, h, u), None{}) : E.One()}}(M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), {==}, sound.at(deep, deep, g, b, 0n, w, p, M.few(deep, dp), hp, hs))

# FACT: past the first n pages of a tree there is nothing
def good.past(d: Nat, +n: Nat, +a: Nat, +y: Lk.Layout, +deep: Nat, +t: Lk.Pages, +q: Nat, +hd: {Nat.is_le(d, 32n) == True{} : Bool}, +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, +g: R.Good(d, n, a, y, deep, t), +e: {Nat.is_le(n, q) == True{} : Bool}) -> {R.Fs(d, t, q) == Nil{} : F.Fns()}:
  match d:
    case 0n:
      +n0 = K.le.zero(n, (%K.lt.one(q, hq) : {Nat.is_le(n, _) == True{} : Bool}; e))
      +w = {g : {t == Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep) : Lk.Pages}}
      %Equal.sym(Lk.Pages, t, Lk.Pages.leaf(n, Lk.Pages.funcs(t), U32.from_nat(a), y, deep), w) : {Lk.Pages.funcs(_) == Nil{} : F.Fns()}
      %Equal.sym(Nat, n, 0n, n0) : {Lk.Pages.funcs(Lk.Pages.leaf(_, Lk.Pages.funcs(t), U32.from_nat(a), y, deep)) == Nil{} : F.Fns()}
      {==}
    case 1n++f:
      By.bool(Nat.is_lt(q, Lk.Pages.half(f)), b2 => @x: ({b2 == True{} : Bool} -> {Lk.Pages.funcs(R.Leaf(f, Lk.Pages.lo(t), q)) == Nil{} : F.Fns()}) -> @y2: ({b2 == False{} : Bool} -> {Lk.Pages.funcs(R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f)))) == Nil{} : F.Fns()}) -> {Lk.Pages.funcs(Bool.pick(Lk.Pages, b2, R.Leaf(f, Lk.Pages.lo(t), q), R.Leaf(f, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f))))) == Nil{} : F.Fns()}, x => y2 => x({==}), x => y2 => y2({==}))(b => good.past(f, n, a, y, deep, Lk.Pages.lo(t), q, R.le.pred(f, 32n, hd), (%R.half.two(f, hd) : {Nat.is_lt(q, _) == True{} : Bool}; b), V.node.lo(f, n, a, y, deep, t, g), e))(+b => good.past(f, Nat.sub(n, Lk.Pages.half(f)), Nat.add(a, R.Two(f)), y, deep, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(f)), R.le.pred(f, 32n, hd), R.rest.lt(f, q, hd, b, hq), V.node.hi(f, n, a, y, deep, t, g), V.sub.mono(Lk.Pages.half(f), n, q, e)))

# The functions that move
# -----------------------

# f is the function of g with its home and number
def Now(-g: G.Reg(), f: Lk.Func) -> Data:
  match f:
    case Lk.Func{+x, +h, +u, +a, +ds, +m, +w, +b}:
      {St.Fun(g, h, u) == Some{f} : E.One()}

def now.of(f: Lk.Func, -g: G.Reg(), h: {St.Fun(g, F.H(f), F.U(f)) == Some{f} : E.One()}) -> Now(g, f):
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      h

def now.is(f: Lk.Func, -g: G.Reg(), h: Now(g, f)) -> {St.Fun(g, F.H(f), F.U(f)) == Some{f} : E.One()}:
  match f:
    case Lk.Func{_, _, _, _, _, _, _, _}:
      h

def its.now(fs: F.Fns(), +deep: Nat, -g: G.Reg(), +b: U32, -p: Nat, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> S.All(Lk.Func, fs, f => Now(g, f)):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (hf, hr) = h
      ({\{Tuple: _ => \{Tuple: _ => h2 => now.of(f, g, h2); \{}}; \{}} : @h3: St.Its(deep, g, b, p, f) -> Now(g, f)}(hf), its.now(rest, deep, g, b, p, hr))

# the functions of a tree that is good and right
def every(d: Nat, +deep: Nat, -g: G.Reg(), +b: U32, +n: Nat, +a: Nat, +y: Lk.Layout, +t: Lk.Pages, gd: R.Good(d, n, a, y, deep, t), hs: St.Sound(d, deep, g, b, a, t)) -> V.Every(d, t, f => Now(g, f)):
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

def kept(old: E.One(), mv: E.One(), h: {V.Is.some(old) == True{} : Bool} -> {V.Is.some(mv) == True{} : Bool}) -> M.Kept(old, mv):
  match old mv:
    case Some{_} None{}:
      K.ff({True{} == False{} : Bool}, h({==}))
    case Some{_} Some{_}:
      Unit{}
    case None{} _:
      Unit{}

# the tree w of the program g, which has b pages
def Right(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages) -> Data:
  K.P2(R.Good(deep, U32.to_nat(b), 0n, y, deep, w), K.P2(St.Sound(deep, deep, g, b, 0n, w), St.Whole(g, deep, b, w)))

def right.good(-deep: Nat, -g: G.Reg(), -b: U32, -y: Lk.Layout, -w: Lk.Pages, r: Right(deep, g, b, y, w)) -> R.Good(deep, U32.to_nat(b), 0n, y, deep, w):
  (a, _) = r
  a

def right.sound(-deep: Nat, -g: G.Reg(), -b: U32, -y: Lk.Layout, -w: Lk.Pages, r: Right(deep, g, b, y, w)) -> St.Sound(deep, deep, g, b, 0n, w):
  (_, r1) = r
  (a, _) = r1
  a

def right.whole(-deep: Nat, -g: G.Reg(), -b: U32, -y: Lk.Layout, -w: Lk.Pages, r: Right(deep, g, b, y, w)) -> St.Whole(g, deep, b, w):
  (_, r1) = r
  (_, a) = r1
  a

# a function with another page moves
def goes(+deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +ne: {Nat.is_eq(M.Pg(deep, b, F.Fn(h, u, c0)), M.Pg(deep, c, F.Fn(h, u, c0))) == False{} : Bool},
  +s: {V.Is.some(St.Fun(g, h, u)) == True{} : Bool}) -> V.Has(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0)):
  +z = F.Fn(h, u, c0)
  +t = {(+z2 = F.Fn(h, u, c0); V.find.has(R.Fs(deep, w, M.Pg(deep, b, F.Fn(h, u, c0))), F.Fn(h, u, c0), (%Equal.sym(E.One(), M.Fs.find(R.Fs(deep, w, M.Pg(deep, b, F.Fn(h, u, c0))), F.Fn(h, u, c0)), M.Same(Lk.Func, M.At(deep, b, M.Pg(deep, b, F.Fn(h, u, c0)), F.Fn(h, u, c0)), St.Fun(g, h, u), None{}), old.find(deep, g, b, w, M.Pg(deep, b, F.Fn(h, u, c0)), h, u, c0, dp, Hs.page.small(deep, F.X(h, u), b, dp), right.sound(deep, g, b, y, w, r), right.whole(deep, g, b, y, w, r))) : {V.Is.some(_) == True{} : Bool}; %Equal.sym(Bool, M.At(deep, b, M.Pg(deep, b, F.Fn(h, u, c0)), F.Fn(h, u, c0)), True{}, K.eq.refl(M.Pg(deep, b, F.Fn(h, u, c0)))) : {V.Is.some(M.Same(Lk.Func, _, St.Fun(g, h, u), None{})) == True{} : Bool}; s))) : V.Has(R.Fs(deep, w, M.Pg(deep, b, F.Fn(h, u, c0))), F.Fn(h, u, c0))}
  +gd = right.good(deep, g, b, y, w, r)
  V.moving.has(U32.is_lt(b, c), deep, w, b, c, y, F.Fn(h, u, c0), {==}, dp,
    (%Equal.sym(Bool, U32.is_lt(0, b), Nat.is_lt(0n, U32.to_nat(b)), T.lt.to(0, b)) : {_ == True{} : Bool}; K.le.lt(0n, U32.to_nat(b), K.le.trans(1n, 1n+M.Pg(deep, b, F.Fn(h, u, c0)), U32.to_nat(b), K.le.of_zero(M.Pg(deep, b, F.Fn(h, u, c0))), K.lt.le(M.Pg(deep, b, F.Fn(h, u, c0)), U32.to_nat(b), By.bool.of(Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), U32.to_nat(b)), m => {Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), U32.to_nat(b)) == True{} : Bool}, em => em, em => K.ff({Nat.is_lt(M.Pg(deep, b, F.Fn(h, u, c0)), U32.to_nat(b)) == True{} : Bool}, (%good.past(deep, U32.to_nat(b), 0n, y, deep, w, M.Pg(deep, b, F.Fn(h, u, c0)), M.few(deep, dp), Hs.page.small(deep, F.X(h, u), b, dp), gd, K.lt.not(M.Pg(deep, b, F.Fn(h, u, c0)), U32.to_nat(b), em)) : V.Has(_, F.Fn(h, u, c0)); t))))))),
    gd, t, ne)

def differ(+a: Nat, +b: Nat, +p: Nat, +x: Bool, ea: {Nat.is_eq(a, p) == x : Bool}, eb: {Nat.is_eq(b, p) == Bool.not(x) : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  E.not.by(Nat.is_eq(a, b), e => By.bool(x, x2 => @e2: {x2 == Bool.not(x2) : Bool} -> {True{} == False{} : Bool}, e2 => e2, e2 => Equal.sym(Bool, False{}, True{}, e2))(Equal.trans(Bool, x, Nat.is_eq(a, p), Bool.not(x), Equal.sym(Bool, Nat.is_eq(a, p), x, ea), (%Equal.sym(Nat, a, b, K.eq.nat(a, b, e)) : {Nat.is_eq(_, p) == Bool.not(x) : Bool}; eb))))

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
  +f1 = {(%em : {M.Got(deep, X1(deep, b, mv), p, z, m) == M.Same(Lk.Func, M.At(deep, b, p, z), M.Without(E.In(mv, z), _), _) : E.One()}; (%{Equal.cong(R.Changes(), E.One(), l => M.After(l, z, m), R.Ch(deep, Lk.Changes.none{}, p), Nil{}, R.none.ch(deep, p)) : {M.Got(deep, Lk.Changes.none{}, p, z, m) == m : E.One()}} : {M.Got(deep, X1(deep, b, mv), p, z, m) == M.Same(Lk.Func, M.At(deep, b, p, z), M.Without(E.In(mv, z), _), _) : E.One()}; M.cuts.at(mv, deep, Lk.Changes.none{}, b, p, z, m, dp, hp))) : {M.Got(deep, X1(deep, b, mv), p, z, m) == M.G1(M.At(deep, b, p, z), E.In(mv, z), old) : E.One()}}
  +f2 = {(%f1 : {M.Got(deep, X2(deep, b, c, mv), p, z, m) == M.Same(Lk.Func, M.At(deep, c, p, z), E.First(Lk.Func, E.In(mv, z), _), _) : E.One()}; M.sets.at(mv, deep, X1(deep, b, mv), c, p, z, m, dp, hp)) : {M.Got(deep, X2(deep, b, c, mv), p, z, m) == M.G2(M.At(deep, b, p, z), M.At(deep, c, p, z), E.In(mv, z), old) : E.One()}}
  +f3 = {(%f2 : {M.Got(deep, X3(deep, b, c, mv, ct), p, z, m) == M.Same(Lk.Func, M.At(deep, c, p, z), M.Without(E.In(ct, z), _), _) : E.One()}; M.cuts.at(ct, deep, X2(deep, b, c, mv), c, p, z, m, dp, hp)) : {M.Got(deep, X3(deep, b, c, mv, ct), p, z, m) == M.G3(M.At(deep, b, p, z), M.At(deep, c, p, z), E.In(mv, z), old, E.In(ct, z)) : E.One()}}
  %f3 : {M.Got(deep, X4(deep, b, c, mv, ct, st), p, z, m) == M.Same(Lk.Func, M.At(deep, c, p, z), E.First(Lk.Func, E.In(st, z), _), _) : E.One()}
  M.sets.at(st, deep, X3(deep, b, c, mv, ct), c, p, z, m, dp, hp)

# the tree w after a step
def New(+deep: Nat, +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>) -> Lk.Pages:
  Lk.Pages.change(deep, w, Lk.Pages.changes(w, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), U32.to_nat(c), 0, y, deep)

# its page p
def new.page(+deep: Nat, +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +p: Nat, +hp: {Nat.is_lt(p, U32.to_nat(c)) == True{} : Bool}) ->
  {R.Fs(deep, New(deep, b, c, y, w, es), p) == Lk.Funcs.edit(R.Ch(deep, X4(deep, b, c, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), Lk.Edits.cuts(es), Lk.Edits.sets(es)), p), R.Fs(deep, w, p)) : F.Fns()}:
  +x = X4(deep, b, c, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), Lk.Edits.cuts(es), Lk.Edits.sets(es))
  %R.range.ch(deep, U32.to_nat(b), U32.to_nat(c), x, p) : {R.Fs(deep, New(deep, b, c, y, w, es), p) == Lk.Funcs.edit(_, R.Fs(deep, w, p)) : F.Fns()}
  R.change.funcs(deep, w, Lk.Pages.changes(w, b, c, Lk.Edits.cuts(es), Lk.Edits.sets(es), deep), U32.to_nat(c), 0, y, deep, p, hp)

def get.some(-A: Data, xs: List<&2, A>, u: Nat, h: {Nat.is_lt(u, List.length(&2, A, xs)) == True{} : Bool}, e: {List.get(&2, A, xs, u) == None{} : Maybe<&2, A>}) -> {True{} == False{} : Bool}:
  match xs u:
    case Nil{} +v:
      K.lt.zero({True{} == False{} : Bool}, v, h)
    case Con{x, _} 0n:
      K.none.some(A, {True{} == False{} : Bool}, x, Equal.sym(Maybe<&2, A>, Some{x}, None{}, e))
    case Con{_, rest} 1n+v:
      get.some(A, rest, v, h, e)

def its.none(m: Maybe<&2, Ob.Body>, +h: Nt.Home, +u: Nat, e: {E.Its(h, u, m) == None{} : E.One()}) -> {m == None{} : Maybe<&2, Ob.Body>}:
  match m:
    case Some{+b}:
      K.none.some(Lk.Func, {m == None{} : Maybe<&2, Ob.Body>}, F.Fn(h, u, b), Equal.sym(E.One(), Some{F.Fn(h, u, b)}, None{}, e))
    case None{}:
      {==}

def late.all(l: Bool, +q: G.Obj(), +h: Nt.Home, +u: Nat, -old: E.One(), el: {Nat.is_lt(u, Lk.Maybe.count(q)) == l : Bool}, e: {E.Of(q, h, u) == None{} : E.One()}) -> {E.Late(l, old) == old : E.One()}:
  match l:
    case True{}:
      K.ft({None{} == old : E.One()}, {\{Some: +o => l2 => e2 => get.some(Ob.Body, Lk.Obj.bodies(o), u, (%Equal.sym(Nat, List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Lk.Obj.count(o), E.count.len(o)) : {Nat.is_lt(u, _) == True{} : Bool}; l2), its.none(List.get(&2, Ob.Body, Lk.Obj.bodies(o), u), h, u, e2)); \{None: l2 => e2 => K.lt.zero({True{} == False{} : Bool}, u, l2); \{}}} : @q2: G.Obj() -> @l2: {Nat.is_lt(u, Lk.Maybe.count(q2)) == True{} : Bool} -> @e2: {E.Of(q2, h, u) == None{} : E.One()} -> {True{} == False{} : Bool}}(q, el, e))
    case False{}:
      {==}

def get.there(-A: Data, xs: List<&2, A>, u: Nat, h: {Maybe.is_some(&2, A, List.get(&2, A, xs, u)) == True{} : Bool}) -> {Nat.is_lt(u, List.length(&2, A, xs)) == True{} : Bool}:
  match xs u:
    case Nil{} +v:
      K.ff({Nat.is_lt(v, 0n) == True{} : Bool}, h)
    case Con{_, _} 0n:
      {==}
    case Con{_, rest} 1n+v:
      get.there(A, rest, v, h)

# the function u of a home whose object was o and is now q
def news.table(+o: G.Obj(), q: G.Obj(), +ab: Bool, +ac: Bool, +old: E.One(), +mv: E.One(), +cut: E.One(), +h: Nt.Home, +u: Nat, +eo: {old == E.Of(o, h, u) : E.One()}, +w: M.Was(mv, old), +v: M.Moves(ab, ac, old, mv), hg: {E.Of(q, h, u) == None{} : E.One()} -> {cut == old : E.One()},
  +ec: {cut == E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)) : E.One()}) -> {M.G4(ab, ac, mv, old, cut, E.Fresh(o, q, h, u)) == M.Same(Lk.Func, ac, E.Of(q, h, u), None{}) : E.One()}:
  match o q:
    case _ None{}:
      M.table.some(ab, ac, q, old, mv, cut, w, v, hg)
    case None{} Some{+q0}:
      M.table.some(ab, ac, E.Of(q, h, u), old, mv, cut, w, v, hg)
    case Some{+o0} Some{+q0}:
      {\{None: _ => eo2 => hg2 => hc2 => M.table.some(ab, ac, None{}, old, mv, cut, w, v, hg2); \{Some: +b => \{None: eo2 => hg2 => hc2 => M.table.some(ab, ac, Some{F.Fn(h, u, b)}, old, mv, cut, w, v, hg2); \{Some: +c => eo2 => hg2 => hc2 => By.bool.of(Lk.Body.is_eq(b, c), t => {M.G4(ab, ac, mv, old, cut, E.Its(h, u, E.Newer.if(t, b))) == M.Same(Lk.Func, ac, Some{F.Fn(h, u, b)}, None{}) : E.One()}, et => (%Equal.sym(E.One(), cut, None{}, hc2({==})) : {M.G4(ab, ac, mv, old, _, None{}) == M.Same(Lk.Func, ac, Some{F.Fn(h, u, b)}, None{}) : E.One()}; %Equal.sym(Ob.Body, b, c, Sm.body.eq(b, c, et)) : {M.G4(ab, ac, mv, old, None{}, None{}) == M.Same(Lk.Func, ac, Some{F.Fn(h, u, _)}, None{}) : E.One()}; %eo2 : {M.G4(ab, ac, mv, old, None{}, None{}) == M.Same(Lk.Func, ac, _, None{}) : E.One()}; M.table.none(ab, ac, old, mv, w, v)), et => M.table.some(ab, ac, Some{F.Fn(h, u, b)}, old, mv, cut, w, v, hg2)); \{}}}; \{}}} : @n2: Maybe<&2, Ob.Body> -> @m2: Maybe<&2, Ob.Body> -> @eo2: {old == E.Its(h, u, m2) : E.One()} -> @hg2: ({E.Its(h, u, n2) == None{} : E.One()} -> {cut == old : E.One()}) -> @hc2: ({Maybe.is_some(&2, Ob.Body, n2) == True{} : Bool} -> {cut == None{} : E.One()}) -> {M.G4(ab, ac, mv, old, cut, E.Its(h, u, E.Newer(n2, m2))) == M.Same(Lk.Func, ac, E.Its(h, u, n2), None{}) : E.One()}}(List.get(&2, Ob.Body, Lk.Obj.bodies(q0), u), List.get(&2, Ob.Body, Lk.Obj.bodies(o0), u), eo, hg, x => Equal.trans(E.One(), cut, E.Late(Nat.is_lt(u, Lk.Obj.count(q0)), E.Of(o, h, u)), None{}, ec, By.bool(Nat.is_lt(u, Lk.Obj.count(q0)), l => @h2: {l == True{} : Bool} -> {E.Late(l, E.Of(o, h, u)) == None{} : E.One()}, h2 => {==}, h2 => K.ff({E.Late(False{}, E.Of(o, h, u)) == None{} : E.One()}, h2))((%E.count.len(q0) : {Nat.is_lt(u, _) == True{} : Bool}; get.there(Ob.Body, Lk.Obj.bodies(q0), u, x)))))

# the function z before and after the step, by the edit of its home
def says.table(m: E.Edit(), +ab: Bool, +ac: Bool, +mv: E.One(), +g: G.Reg(), +es: List<&2, Lk.Edit>, +h: Nt.Home, +u: Nat, +c0: Ob.Body, gi: G.Is(g), w: M.Was(mv, St.Fun(g, h, u)), v: M.Moves(ab, ac, St.Fun(g, h, u), mv), s: E.Says(es, g, h, u, c0, m)) ->
  {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0))) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(es, g), h, u), None{}) : E.One()}:
  match m:
    case None{}:
      (e1, s1) = s
      (e2, e3) = s1
      %Equal.sym(E.One(), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0)), m, e1) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), _) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(es, g), h, u), m) : E.One()}
      %Equal.sym(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), m, e2) : {M.G4(ab, ac, mv, St.Fun(g, h, u), _, m) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(es, g), h, u), m) : E.One()}
      %Equal.sym(G.Obj(), G.Get(G.Reg.edits(es, g), h), G.After(es, h, G.Get(g, h)), G.edits.get(es, g, h, gi)) : {M.G4(ab, ac, mv, St.Fun(g, h, u), m, m) == M.Same(Lk.Func, ac, E.Of(_, h, u), m) : E.One()}
      %Equal.sym(G.Obj(), G.After(es, h, G.Get(g, h)), G.Get(g, h), e3) : {M.G4(ab, ac, mv, St.Fun(g, h, u), m, m) == M.Same(Lk.Func, ac, E.Of(_, h, u), m) : E.One()}
      M.table.none(ab, ac, St.Fun(g, h, u), mv, w, v)
    case Some{Lk.Edit{_, +o, +q}}:
      (e1, s1) = s
      (e6, s2) = s1
      (e3, e5) = s2
      +e2 = {e6 : {E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)) == E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)) : E.One()}}
      +e4 = {e5 : {G.Get(g, h) == o : G.Obj()}}
      %Equal.sym(E.One(), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0)), E.Fresh(o, q, h, u), e1) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), _) == M.Same(Lk.Func, ac, St.Fun(G.Reg.edits(es, g), h, u), None{}) : E.One()}
      %Equal.sym(G.Obj(), G.Get(G.Reg.edits(es, g), h), G.After(es, h, G.Get(g, h)), G.edits.get(es, g, h, gi)) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Fresh(o, q, h, u)) == M.Same(Lk.Func, ac, E.Of(_, h, u), None{}) : E.One()}
      %Equal.sym(G.Obj(), G.After(es, h, G.Get(g, h)), q, e3) : {M.G4(ab, ac, mv, St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Fresh(o, q, h, u)) == M.Same(Lk.Func, ac, E.Of(_, h, u), None{}) : E.One()}
      news.table(o, q, ab, ac, St.Fun(g, h, u), mv, E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), h, u, (%e4 : {E.Of(G.Get(g, h), h, u) == E.Of(_, h, u) : E.One()}; {==}), w, v,
        x => Equal.trans(E.One(), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)), St.Fun(g, h, u), e2,
          (%Equal.sym(G.Obj(), G.Get(g, h), o, e4) : {E.Late(Nat.is_lt(u, Lk.Maybe.count(q)), E.Of(o, h, u)) == E.Of(_, h, u) : E.One()}; late.all(Nat.is_lt(u, Lk.Maybe.count(q)), q, h, u, E.Of(o, h, u), {==}, x))), e2)

def at.sorted(-deep: Nat, -g: G.Reg(), -b: U32, -p: Nat, -fs: F.Fns(), h: At0(deep, g, b, p, fs)) -> M.Fs.is(fs):
  (a, _) = h
  a

def page.sorted(+deep: Nat, +g: G.Reg(), +b: U32, +y: Lk.Layout, +w: Lk.Pages, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, r: Right(deep, g, b, y, w)) -> M.Fs.is(R.Fs(deep, w, p)):
  at.sorted(deep, g, b, p, R.Fs(deep, w, p), sound.at(deep, deep, g, b, 0n, w, p, M.few(deep, dp), hp, right.sound(deep, g, b, y, w, r)))

# the functions that move are those of the program
def moving.now(+deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +r: Right(deep, g, b, y, w)) -> S.All(Lk.Func, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), f => Now(g, f)):
  V.moving.all(U32.is_lt(b, c), deep, w, c, f => Now(g, f), every(deep, deep, g, b, U32.to_nat(b), 0n, y, w, right.good(deep, g, b, y, w, r), right.sound(deep, g, b, y, w, r)))

# FACT: what one finds in the page p after the step
def new.find(+deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +p: Nat, +h: Nt.Home, +u: Nat, +c0: Ob.Body, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +hc: {Nat.is_lt(p, U32.to_nat(c)) == True{} : Bool},
  +r: Right(deep, g, b, y, w), +gi: G.Is(g), +fr: E.Fair(es, g)) ->
  {M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), F.Fn(h, u, c0)) == M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(es, g), h, u), None{}) : E.One()}:
  +mv = Lk.Pages.moving(U32.is_lt(b, c), w, c, deep)
  +x = X4(deep, b, c, mv, Lk.Edits.cuts(es), Lk.Edits.sets(es))
  %Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), new.page(deep, b, c, y, w, es, p, hc)) :
    {M.Fs.find(_, F.Fn(h, u, c0)) == M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(es, g), h, u), None{}) : E.One()}
  Equal.trans(E.One(), M.Fs.find(Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), F.Fn(h, u, c0)), M.Got(deep, x, p, F.Fn(h, u, c0), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0))),
    M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(es, g), h, u), None{}),
    M.edit.find(R.Ch(deep, x, p), R.Fs(deep, w, p), F.Fn(h, u, c0), page.sorted(deep, g, b, y, w, p, dp, hp, r)),
    Equal.trans(E.One(), M.Got(deep, x, p, F.Fn(h, u, c0), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0))),
      M.G4(M.At(deep, b, p, F.Fn(h, u, c0)), M.At(deep, c, p, F.Fn(h, u, c0)), E.In(mv, F.Fn(h, u, c0)), St.Fun(g, h, u), E.In(Lk.Edits.cuts(es), F.Fn(h, u, c0)), E.In(Lk.Edits.sets(es), F.Fn(h, u, c0))),
      M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(G.Reg.edits(es, g), h, u), None{}),
      got(deep, b, c, mv, Lk.Edits.cuts(es), Lk.Edits.sets(es), p, F.Fn(h, u, c0), M.Fs.find(R.Fs(deep, w, p), F.Fn(h, u, c0)), St.Fun(g, h, u), dp, hp,
        old.find(deep, g, b, w, p, h, u, c0, dp, hp, right.sound(deep, g, b, y, w, r), right.whole(deep, g, b, y, w, r))),
      says.table(E.Edited(es, h), M.At(deep, b, p, F.Fn(h, u, c0)), M.At(deep, c, p, F.Fn(h, u, c0)), E.In(mv, F.Fn(h, u, c0)), g, es, h, u, c0, gi,
        {\{Some: +f => em2 => {\{Tuple: j => +e => (%Equal.sym(Nt.Home, h, F.H(f), F.same.h(F.Fn(h, u, c0), f, e)) : {St.Fun(g, _, u) == Some{f} : E.One()}; %Equal.sym(Nat, u, F.U(f), F.same.u(F.Fn(h, u, c0), f, e)) : {St.Fun(g, F.H(f), _) == Some{f} : E.One()}; now.is(f, g, j)); \{}} : @i2: K.P2(Now(g, f), {Lk.Func.cmp(F.Fn(h, u, c0), f) == EQ{} : Cmp}) -> {St.Fun(g, h, u) == Some{f} : E.One()}}(V.in.all(mv, F.Fn(h, u, c0), f, x2 => Now(g, x2), moving.now(deep, g, b, c, y, w, r), em2)); \{None: em2 => Unit{}; \{}}} : @m2: E.One() -> @em2: {E.In(mv, F.Fn(h, u, c0)) == m2 : E.One()} -> M.Was(m2, St.Fun(g, h, u))}(E.In(mv, F.Fn(h, u, c0)), {==}),
        By.bool.of(M.At(deep, b, p, F.Fn(h, u, c0)), bb => M.Moves(bb, M.At(deep, c, p, F.Fn(h, u, c0)), St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0))), eb => By.bool.of(M.At(deep, c, p, F.Fn(h, u, c0)), bc => M.Moves(True{}, bc, St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0))), ec => Unit{}, ec => kept(St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0)), s => goes(deep, g, b, c, y, w, h, u, c0, dp, r, differ(M.Pg(deep, b, F.Fn(h, u, c0)), M.Pg(deep, c, F.Fn(h, u, c0)), p, True{}, eb, ec), s))), eb => By.bool.of(M.At(deep, c, p, F.Fn(h, u, c0)), bc => M.Moves(False{}, bc, St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0))), ec => kept(St.Fun(g, h, u), E.In(Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), F.Fn(h, u, c0)), s => goes(deep, g, b, c, y, w, h, u, c0, dp, r, differ(M.Pg(deep, b, F.Fn(h, u, c0)), M.Pg(deep, c, F.Fn(h, u, c0)), p, False{}, eb, ec), s)), ec => Unit{})),
        E.says(es, g, h, u, c0, fr))))

# all functions have the form of a function of a home
def Owns(fs: F.Fns()) -> Data:
  S.All(Lk.Func, fs, f => F.Own(f))

def Comes(cs: R.Changes()) -> Data:
  M.Sets(cs, f => F.Own(f))

def now.own(+f: Lk.Func, +g: G.Reg(), h: Now(g, f)) -> F.Own(f):
  K.p2.fst(F.Own(f), {Lk.Func.cmp(F.Fn(F.H(f), F.U(f), F.B(f)), f) == EQ{} : Cmp}, of.eq(G.Get(g, F.H(f)), F.H(f), F.U(f), F.B(f), f, now.is(f, g, h)))

def nows.own(fs: F.Fns(), +g: G.Reg(), h: S.All(Lk.Func, fs, f => Now(g, f))) -> Owns(fs):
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

def newl.own(bs: List<&2, Ob.Body>, cs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: F.Fns(), +hr: Owns(r)) -> Owns(E.News.of(bs, cs, h, n, r)):
  match bs cs:
    case Nil{} _:
      hr
    case Con{+b, +rest} Nil{}:
      (F.own(h, n, b), newl.own(rest, cs, h, 1n+n, r, hr))
    case Con{+b, +rest} Con{+c, +more}:
      By.bool(Lk.Body.is_eq(b, c), t => Owns(Lk.Bodies.news.if(t, x => F.Fn(h, n, b), E.News.of(rest, more, h, 1n+n, r))), newl.own(rest, more, h, 1n+n, r, hr), (F.own(h, n, b), newl.own(rest, more, h, 1n+n, r, hr)))

def news.own(o: G.Obj(), p: G.Obj(), +h: Nt.Home, +r: F.Fns(), hr: Owns(r)) -> Owns(Lk.Maybe.news(h, o, p, r)):
  match o p:
    case _ None{}:
      hr
    case Some{+e} Some{+q}:
      %Equal.sym(F.Fns(), Lk.Maybe.news(h, o, p, r), E.News.of(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r), E.news.of(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r)) : Owns(_)
      newl.own(Lk.Obj.bodies(q), Lk.Obj.bodies(e), h, 0n, r, hr)
    case None{} Some{+q}:
      {\{Some: +o2 => (%Equal.sym(F.Fns(), Lk.Home.funcs(h, o2, r), F.Fns.of(Lk.Obj.bodies(o2), h, 0n, r), F.home.funcs(h, o2, r)) : Owns(_); fns.own(Lk.Obj.bodies(o2), h, 0n, r, hr)); \{None: hr; \{}}} : @p2: G.Obj() -> Owns(Lk.Maybe.funcs(h, p2, r))}(p)

def sets.own(es: List<&2, Lk.Edit>) -> Owns(Lk.Edits.sets(es)):
  match es:
    case Nil{}:
      Unit{}
    case Con{Lk.Edit{+h, +o, +p}, +rest}:
      news.own(o, p, h, Lk.Edits.sets(rest), sets.own(rest))

def its.own(fs: F.Fns(), +deep: Nat, -g: G.Reg(), +b: U32, -p: Nat, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f))) -> Owns(fs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{_, +rest}:
      (hf, hr) = h
      (hn, _) = hf
      (hn, its.own(rest, deep, g, b, p, hr))

# one change more at the page p
def comes.if(b: Bool, +deep: Nat, +t: Lk.Changes, +q: Nat, +p: Nat, +k: Lk.Change, eb: {Nat.is_eq(q, p) == b : Bool}, hd: {Nat.is_le(deep, 32n) == True{} : Bool}, hq: {Nat.is_lt(q, R.Two(deep)) == True{} : Bool}, hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, h: Comes(Con{k, R.Ch(deep, t, p)}), g: Comes(R.Ch(deep, t, p))) ->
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

def at.its(-deep: Nat, -g: G.Reg(), -b: U32, -p: Nat, -fs: F.Fns(), h: At0(deep, g, b, p, fs)) -> S.All(Lk.Func, fs, f => St.Its(deep, g, b, p, f)):
  (_, a) = h
  a

# each function of the new page p is one of the program
def new.its(xs: F.Fns(), +deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +p: Nat, +dp: Hs.Deep(deep), +hp: {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}, +hc: {Nat.is_lt(p, U32.to_nat(c)) == True{} : Bool},
  +r: Right(deep, g, b, y, w), +gi: G.Is(g), +fr: E.Fair(es, g), +ho: Owns(xs), hs: S.All(Lk.Func, xs, x => S.Has(~Lk.Func, ~Lk.Func.cmp, R.Fs(deep, New(deep, b, c, y, w, es), p), x))) -> S.All(Lk.Func, xs, f => St.Its(deep, G.Reg.edits(es, g), c, p, f)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+f, +rest}:
      (sf, se) = hs
      +of = S.all.head(Lk.Func, f, rest, x => F.Own(x), ho)
      +oe = S.all.tail(Lk.Func, f, rest, x => F.Own(x), ho)
      +fe = F.own.eq(f, of)
      +g2 = G.Reg.edits(es, g)
      +n = {(%Equal.sym(Lk.Func, f, F.Fn(F.H(f), F.U(f), F.B(f)), fe) :
              {M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), _) == M.Same(Lk.Func, M.At(deep, c, p, _), St.Fun(g2, F.H(f), F.U(f)), None{}) : E.One()};
             new.find(deep, g, b, c, y, w, es, p, F.H(f), F.U(f), F.B(f), dp, hp, hc, r, gi, fr)) : {M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), f) == M.Same(Lk.Func, M.At(deep, c, p, f), St.Fun(g2, F.H(f), F.U(f)), None{}) : E.One()}}
      (By.bool.of(M.At(deep, c, p, f), t => @e: {M.Same(Lk.Func, t, St.Fun(g2, F.H(f), F.U(f)), None{}) == Some{f} : E.One()} -> St.Its(deep, g2, c, p, f), et => e => (of, (K.eq.nat(St.Page.of(deep, c, f), p, et), Equal.trans(E.One(), St.Fun(g2, F.H(f), F.U(f)), St.Fun(g2, F.H(f), F.U(f)), Some{f}, {==}, e))), et => e => K.none.some(Lk.Func, St.Its(deep, g2, c, p, f), f, e))(Equal.trans(E.One(), M.Same(Lk.Func, M.At(deep, c, p, f), St.Fun(g2, F.H(f), F.U(f)), None{}), M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), f), Some{f}, Equal.sym(E.One(), M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), f), M.Same(Lk.Func, M.At(deep, c, p, f), St.Fun(g2, F.H(f), F.U(f)), None{}), n), sf)),
       new.its(rest, deep, g, b, c, y, w, es, p, dp, hp, hc, r, gi, fr, oe, se))

# FACT: the tree after the step is good
def new.good(+deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +dp: Hs.Deep(deep), r: Right(deep, g, b, y, w)) -> R.Good(deep, U32.to_nat(c), 0n, y, deep, New(deep, b, c, y, w, es)):
  +x = X4(deep, b, c, Lk.Pages.moving(U32.is_lt(b, c), w, c, deep), Lk.Edits.cuts(es), Lk.Edits.sets(es))
  R.change.good(deep, w, Lk.Changes.range(deep, U32.to_nat(b), U32.to_nat(c), x), U32.to_nat(b), U32.to_nat(c), 0n, y, deep, M.few(deep, dp), right.good(deep, g, b, y, w, r), R.range.cover(deep, U32.to_nat(b), U32.to_nat(c), x, M.few(deep, dp)))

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

def zero.not(q: Nat) -> {Nat.is_lt(q, 0n) == False{} : Bool}:
  match q:
    case 0n:
      {==}
    case 1n+_:
      {==}

def add.not(z: Nat, +q: Nat) -> {Nat.is_lt(Nat.add(z, q), z) == False{} : Bool}:
  match z:
    case 0n:
      zero.not(q)
    case 1n+y:
      add.not(y, q)

def depth.le(ws: List<&2, Bool>, +d: Nat) -> {Nat.is_le(d, Whole.depth(ws, d)) == True{} : Bool}:
  match ws:
    case Nil{}:
      K.le.refl(d)
    case Con{_, +rest}:
      R.le.pred(d, Whole.depth(rest, 1n+d), depth.le(rest, 1n+d))

def Fits(+ws: List<&2, Bool>, +d: Nat) -> Data:
  {Nat.is_le(Whole.depth(ws, d), 32n) == True{} : Bool}

# the page at a place of the tree at the end of a way
def way.leaf(ws: List<&2, Bool>, +d: Nat, +t: Lk.Pages, +q: Nat, +hd: Fits(ws, d), +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}) -> {R.Leaf(Whole.depth(ws, d), t, Place(ws, d, q)) == R.Leaf(d, Down(ws, t), q) : Lk.Pages}:
  match ws:
    case Nil{}:
      {==}
    case Con{True{}, +rest}:
      Equal.trans(Lk.Pages, R.Leaf(Whole.depth(rest, 1n+d), t, Place(rest, 1n+d, q)), R.Leaf(1n+d, Down(rest, t), q), R.Leaf(d, Lk.Pages.lo(Down(rest, t)), q),
        way.leaf(rest, 1n+d, t, q, hd, two.lt(d, q, hq)), (%Equal.sym(Bool, Nat.is_lt(q, Lk.Pages.half(d)), True{}, (%Equal.sym(Nat, Lk.Pages.half(d), R.Two(d), R.half.two(d, K.le.trans(1n+d, Whole.depth(rest, 1n+d), 32n, depth.le(rest, 1n+d), hd))) : {Nat.is_lt(q, _) == True{} : Bool}; hq)) : {Bool.pick(Lk.Pages, _, R.Leaf(d, Lk.Pages.lo(Down(rest, t)), q), R.Leaf(d, Lk.Pages.hi(Down(rest, t)), Nat.sub(q, Lk.Pages.half(d)))) == R.Leaf(d, Lk.Pages.lo(Down(rest, t)), q) : Lk.Pages}; {==}))
    case Con{False{}, +rest}:
      Equal.trans(Lk.Pages, R.Leaf(Whole.depth(rest, 1n+d), t, Place(rest, 1n+d, Nat.add(R.Two(d), q))), R.Leaf(1n+d, Down(rest, t), Nat.add(R.Two(d), q)), R.Leaf(d, Lk.Pages.hi(Down(rest, t)), q),
        way.leaf(rest, 1n+d, t, Nat.add(R.Two(d), q), hd, two.hi(d, q, hq)), (%R.half.two(d, K.le.trans(1n+d, Whole.depth(rest, 1n+d), 32n, depth.le(rest, 1n+d), hd)) : {R.Leaf(1n+d, Down(rest, t), Nat.add(_, q)) == R.Leaf(d, Lk.Pages.hi(Down(rest, t)), q) : Lk.Pages}; %Equal.sym(Bool, Nat.is_lt(Nat.add(Lk.Pages.half(d), q), Lk.Pages.half(d)), False{}, add.not(Lk.Pages.half(d), q)) : {Bool.pick(Lk.Pages, _, R.Leaf(d, Lk.Pages.lo(Down(rest, t)), Nat.add(Lk.Pages.half(d), q)), R.Leaf(d, Lk.Pages.hi(Down(rest, t)), Nat.sub(Nat.add(Lk.Pages.half(d), q), Lk.Pages.half(d)))) == R.Leaf(d, Lk.Pages.hi(Down(rest, t)), q) : Lk.Pages}; Equal.cong(Nat, Lk.Pages, n => R.Leaf(d, Lk.Pages.hi(Down(rest, t)), n), Nat.sub(Nat.add(Lk.Pages.half(d), q), Lk.Pages.half(d)), q, K.sub.add(Lk.Pages.half(d), q))))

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
def new.sound(d: Nat, +ws: List<&2, Bool>, +deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +e: {Whole.depth(ws, d) == deep : Nat}, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(g), +fr: E.Fair(es, g)) ->
  St.Sound(d, deep, G.Reg.edits(es, g), c, Place(ws, d, 0n), Down(ws, New(deep, b, c, y, w, es))):
  match d:
    case 0n:
      +p = Place(ws, 0n, 0n)
      +n = New(deep, b, c, y, w, es)
      +hp = {(%e : {Nat.is_lt(p, R.Two(_)) == True{} : Bool}; place.lt(ws, 0n, 0n, {==})) : {Nat.is_lt(p, R.Two(deep)) == True{} : Bool}}
      +le = {(%e : {R.Leaf(_, n, p) == Down(ws, n) : Lk.Pages}; way.leaf(ws, 0n, n, 0n, (%Equal.sym(Nat, Whole.depth(ws, 0n), deep, e) : {Nat.is_le(_, 32n) == True{} : Bool}; M.few(deep, dp)), {==})) : {R.Leaf(deep, n, p) == Down(ws, n) : Lk.Pages}}
      %le : At0(deep, G.Reg.edits(es, g), c, p, Lk.Pages.funcs(_))
      By.bool.of(Nat.is_lt(p, U32.to_nat(c)), m => At0(deep, G.Reg.edits(es, g), c, p, R.Fs(deep, New(deep, b, c, y, w, es), p)), +em => (+mv = Lk.Pages.moving(U32.is_lt(b, c), w, c, deep); +x = X4(deep, b, c, mv, Lk.Edits.cuts(es), Lk.Edits.sets(es)); +np = new.page(deep, b, c, y, w, es, p, em); +old = sound.at(deep, deep, g, b, 0n, w, p, M.few(deep, dp), hp, right.sound(deep, g, b, y, w, r)); +so = {(%Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), np) : M.Fs.is(_); M.edit.is(R.Ch(deep, x, p), R.Fs(deep, w, p), at.sorted(deep, g, b, p, R.Fs(deep, w, p), old))) : M.Fs.is(R.Fs(deep, New(deep, b, c, y, w, es), p))}; (so, new.its(R.Fs(deep, New(deep, b, c, y, w, es), p), deep, g, b, c, y, w, es, p, dp, hp, em, r, gi, fr, (%Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Lk.Funcs.edit(R.Ch(deep, x, p), R.Fs(deep, w, p)), np) : Owns(_); M.edit.all(R.Ch(deep, x, p), R.Fs(deep, w, p), f2 => F.Own(f2), comes.sets(Lk.Edits.sets(es), deep, X3(deep, b, c, mv, Lk.Edits.cuts(es)), c, p, dp, hp, sets.own(es), comes.cuts(Lk.Edits.cuts(es), deep, X2(deep, b, c, mv), c, p, dp, hp, comes.sets(mv, deep, X1(deep, b, mv), c, p, dp, hp, nows.own(mv, g, moving.now(deep, g, b, c, y, w, r)), comes.cuts(mv, deep, Lk.Changes.none{}, b, p, dp, hp, (%Equal.sym(R.Changes(), R.Ch(deep, Lk.Changes.none{}, p), Nil{}, R.none.ch(deep, p)) : Comes(_); Unit{}))))), its.own(R.Fs(deep, w, p), deep, g, b, p, at.its(deep, g, b, p, R.Fs(deep, w, p), old)))), S.self.all(~Lk.Func, ~Lk.Func.cmp, ~F.flip, ~F.trans, ~F.refl, R.Fs(deep, New(deep, b, c, y, w, es), p), so)))), em => (%Equal.sym(F.Fns(), R.Fs(deep, New(deep, b, c, y, w, es), p), Nil{}, good.past(deep, U32.to_nat(c), 0n, y, deep, New(deep, b, c, y, w, es), p, M.few(deep, dp), hp, new.good(deep, g, b, c, y, w, es, dp, r), K.lt.not(p, U32.to_nat(c), em))) : At0(deep, G.Reg.edits(es, g), c, p, _); (Unit{}, Unit{})))
    case 1n++f:
      (new.sound(f, Con{True{}, ws}, deep, g, b, c, y, w, es, e, dp, r, gi, fr),
       (%place.add(ws, 1n+f, 0n, R.Two(f)) : St.Sound(f, deep, G.Reg.edits(es, g), c, _, Lk.Pages.hi(Down(ws, New(deep, b, c, y, w, es))));
        %K.add.zero(R.Two(f)) : St.Sound(f, deep, G.Reg.edits(es, g), c, Place(ws, 1n+f, _), Lk.Pages.hi(Down(ws, New(deep, b, c, y, w, es))));
        new.sound(f, Con{False{}, ws}, deep, g, b, c, y, w, es, e, dp, r, gi, fr)))

# All functions are there
# -----------------------

# there is a page when there is a function
def Room(+g: G.Reg(), +c: U32) -> Data:
  {Bool.or(Nat.is_eq(St.Count(g), 0n), U32.is_lt(0, c)) == True{} : Bool}

def room.tail(a: Nat, +b: Nat, z: Bool, h: {Bool.or(Nat.is_eq(Nat.add(a, b), 0n), z) == True{} : Bool}) -> {Bool.or(Nat.is_eq(b, 0n), z) == True{} : Bool}:
  match a z:
    case 0n _:
      h
    case 1n+_ True{}:
      K.or.t(Nat.is_eq(b, 0n))
    case 1n+_ False{}:
      K.ff({Bool.or(Nat.is_eq(b, 0n), z) == True{} : Bool}, h)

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
def new.home(bs: List<&2, Ob.Body>, +pre: List<&2, Ob.Body>, +deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +h: Nt.Home, +o: Ob.Obj, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(g), +fr: E.Fair(es, g), +hc: {U32.is_lt(0, c) == True{} : Bool},
  +eo: {G.Get(G.Reg.edits(es, g), h) == Some{o} : G.Obj()}, +eb: {Lk.Obj.bodies(o) == Back(pre, bs) : List<&2, Ob.Body>}) ->
  S.All(Lk.Func, F.Fns.of(bs, h, List.length(&2, Ob.Body, pre), Nil{}), f => In0(deep, c, New(deep, b, c, y, w, es), f)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{+x, +rest}:
      +n = List.length(&2, Ob.Body, pre)
      ((+p = St.Page.of(deep, c, F.Fn(h, n, x)); %Equal.sym(E.One(), M.Fs.find(R.Fs(deep, New(deep, b, c, y, w, es), p), F.Fn(h, n, x)), M.Same(Lk.Func, M.At(deep, c, p, F.Fn(h, n, x)), St.Fun(G.Reg.edits(es, g), h, n), None{}), new.find(deep, g, b, c, y, w, es, p, h, n, x, dp, Hs.page.small(deep, F.X(h, n), c, dp), (%T.lt.to(Lk.Page.find(deep, F.X(h, n), c), c) : {_ == True{} : Bool}; Hs.there(deep, F.X(h, n), c, hc)), r, gi, fr)) : {_ == Some{F.Fn(h, n, x)} : E.One()}; %Equal.sym(Bool, M.At(deep, c, p, F.Fn(h, n, x)), True{}, K.eq.refl(p)) : {M.Same(Lk.Func, _, St.Fun(G.Reg.edits(es, g), h, n), None{}) == Some{F.Fn(h, n, x)} : E.One()}; (%Equal.sym(G.Obj(), G.Get(G.Reg.edits(es, g), h), Some{o}, eo) : {E.Of(_, h, n) == Some{F.Fn(h, n, x)} : E.One()}; %Equal.sym(List<&2, Ob.Body>, Lk.Obj.bodies(o), Back(pre, bs), eb) : {E.Its(h, n, List.get(&2, Ob.Body, _, n)) == Some{F.Fn(h, n, x)} : E.One()}; %K.add.zero(n) : {E.Its(h, n, List.get(&2, Ob.Body, Back(pre, bs), _)) == Some{F.Fn(h, n, x)} : E.One()}; %Equal.sym(Maybe<&2, Ob.Body>, List.get(&2, Ob.Body, Back(pre, bs), Nat.add(n, 0n)), Some{x}, back.get(pre, bs, 0n)) : {E.Its(h, n, _) == Some{F.Fn(h, n, x)} : E.One()}; {==})),
       new.home(rest, Con{x, pre}, deep, g, b, c, y, w, es, h, o, dp, r, gi, fr, hc, eo, eb))

def reg.key(g: G.Reg(), +h: Nt.Home, +o: Ob.Obj) -> {Lk.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}) == Lk.Sorted.find(~Nb.Part, ~G.cmp, g, G.Key(h)) : Maybe<&2, Nb.Part>}:
  match g:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      %reg.key(rest, h, o) : {Lk.Sorted.find.if(Nb.Part, G.cmp(Nb.Part{h, o}, y), y, u => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, Nb.Part{h, o})) == Lk.Sorted.find.if(Nb.Part, G.cmp(G.Key(h), y), y, u => _) : Maybe<&2, Nb.Part>}
      {==}

# a home of a list finds its object there
def reg.get(+g: G.Reg(), +h: Nt.Home, +o: Ob.Obj, e: S.Has(~Nb.Part, ~G.cmp, g, Nb.Part{h, o})) -> {G.Get(g, h) == Some{o} : G.Obj()}:
  %reg.key(g, h, o) : {G.Its(_) == Some{o} : G.Obj()}
  Equal.cong(Maybe<&2, Nb.Part>, G.Obj(), m => G.Its(m), Lk.Sorted.find(~Nb.Part, ~G.cmp, g, Nb.Part{h, o}), Some{Nb.Part{h, o}}, e)

# FACT: all functions of the program are in the tree after the step
def new.whole(gs: G.Reg(), +deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(g), +fr: E.Fair(es, g),
  hs: S.All(Nb.Part, gs, x => S.Has(~Nb.Part, ~G.cmp, G.Reg.edits(es, g), x)), +rm: Room(gs, c)) -> St.Whole(gs, deep, c, New(deep, b, c, y, w, es)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+h, +o}, +rest}:
      (ho, hr) = hs
      ((%Equal.sym(F.Fns(), Lk.Home.funcs(h, o, Nil{}), F.Fns.of(Lk.Obj.bodies(o), h, 0n, Nil{}), F.home.funcs(h, o, Nil{})) : S.All(Lk.Func, _, f => In0(deep, c, New(deep, b, c, y, w, es), f));
        {\{Nil: +eb2 => Unit{}; \{Con: +x2 => +rest2 => +eb2 => new.home(Con{x2, rest2}, Nil{}, deep, g, b, c, y, w, es, h, o, dp, r, gi, fr, By.nat(Lk.Obj.count(o), a => @e: {a == 1n+List.length(&2, Ob.Body, rest2) : Nat} -> @h2: {Bool.or(Nat.is_eq(Nat.add(a, St.Count(rest)), 0n), U32.is_lt(0, c)) == True{} : Bool} -> {U32.is_lt(0, c) == True{} : Bool}, e => h2 => K.zero.succ({U32.is_lt(0, c) == True{} : Bool}, List.length(&2, Ob.Body, rest2), e), _ => e => h2 => h2)((%E.count.len(o) : {_ == 1n+List.length(&2, Ob.Body, rest2) : Nat}; Equal.cong(List<&2, Ob.Body>, Nat, l => List.length(&2, Ob.Body, l), Lk.Obj.bodies(o), Con{x2, rest2}, eb2)))(rm), reg.get(G.Reg.edits(es, g), h, o, ho), eb2); \{}}} : @bs2: List<&2, Ob.Body> -> @+eb2: {Lk.Obj.bodies(o) == bs2 : List<&2, Ob.Body>} -> S.All(Lk.Func, F.Fns.of(bs2, h, 0n, Nil{}), f3 => In0(deep, c, New(deep, b, c, y, w, es), f3))}(Lk.Obj.bodies(o), {==})),
       new.whole(rest, deep, g, b, c, y, w, es, dp, r, gi, fr, hr, room.tail(Lk.Obj.count(o), St.Count(rest), U32.is_lt(0, c), rm)))

def reg.refl(+a: Nb.Part) -> {G.cmp(a, a) == EQ{} : Cmp}:
  O.home.refl(G.home(a))

# FACT: the tree after the step is the one of the program after the step
def new.right(+deep: Nat, +g: G.Reg(), +b: U32, +c: U32, +y: Lk.Layout, +w: Lk.Pages, +es: List<&2, Lk.Edit>, +dp: Hs.Deep(deep), +r: Right(deep, g, b, y, w), +gi: G.Is(g), +fr: E.Fair(es, g), +rm: Room(G.Reg.edits(es, g), c)) ->
  Right(deep, G.Reg.edits(es, g), c, y, New(deep, b, c, y, w, es)):
  (new.good(deep, g, b, c, y, w, es, dp, r),
   (new.sound(deep, Nil{}, deep, g, b, c, y, w, es, {==}, dp, r, gi, fr),
    new.whole(G.Reg.edits(es, g), deep, g, b, c, y, w, es, dp, r, gi, fr, S.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~reg.refl, G.Reg.edits(es, g), G.edits.is(es, g, gi)), rm)))
