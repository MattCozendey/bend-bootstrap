# Link: how many functions there are
# ==================================
#
# Each function of the homes is once in the pages, and nothing else is there. So the pages
# have as many functions as the homes. Two lists that have each function equally often are
# of one length (perm).

import Base
import ../../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ../../../../Shared/proofs/nat.bend as T
import ./num_sorted.bend as S
import ./num_tree.bend as R
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ./num_cells.bend as C
import ./num_hash.bend as Hs
import ./num_moving.bend as V
import ./num_pages.bend as Pg
import ./num_tiles.bend as Ti
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/arith.bend as A
import ./terms.bend as Te

def Fns() -> Data:
  List<&2, Lk.Func>

def Len(fs: Fns()) -> Nat:
  List.length(&2, Lk.Func, fs)

# whether z is f
def Is(z: Lk.Func, f: Lk.Func) -> Bool:
  Cmp.is_eq(Lk.Func.cmp(z, f))

# how often z is in fs
def Of(fs: Fns(), +z: Lk.Func) -> Nat:
  C.Fns.times(fs, z)

# One less
# --------

def Rem.if(b: Bool, y: Lk.Func, rest: Fns(), more: Unit -> Fns()) -> Fns():
  match b:
    case True{}:
      rest
    case False{}:
      Con{y, more(Unit{})}

# fs without the first one that is x
def Rem(fs: Fns(), +x: Lk.Func) -> Fns():
  match fs:
    case Nil{}:
      fs
    case Con{+y, +rest}:
      Rem.if(Is(x, y), y, rest, u => Rem(rest, x))

def rem.len(fs: Fns(), +x: Lk.Func, +k: Nat, e: {Of(fs, x) == 1n+k : Nat}) -> {Len(fs) == 1n+Len(Rem(fs, x)) : Nat}:
  match fs:
    case Nil{}:
      K.zero.succ({0n == 1n : Nat}, k, e)
    case Con{+y, +rest}:
      By.bool(Is(x, y), b => @e2: {Sd.Nat.inc_if(b, Of(rest, x)) == 1n+k : Nat} -> {1n+Len(rest) == 1n+Len(Rem.if(b, y, rest, u => Rem(rest, x))) : Nat}, e2 => {==}, e2 => (%rem.len(rest, x, k, e2) : {1n+Len(rest) == 1n+_ : Nat}; {==}))(e)

# x is one more in fs than in fs without x, and each other one is as often in both
def rem.of(fs: Fns(), +x: Lk.Func, +z: Lk.Func, +k: Nat, e: {Of(fs, x) == 1n+k : Nat}) -> {Of(fs, z) == Sd.Nat.inc_if(Is(z, x), Of(Rem(fs, x), z)) : Nat}:
  match fs:
    case Nil{}:
      K.zero.succ({0n == Sd.Nat.inc_if(Is(z, x), 0n) : Nat}, k, e)
    case Con{+y, +rest}:
      By.bool.of(Is(x, y), b => @e2: {Sd.Nat.inc_if(b, Of(rest, x)) == 1n+k : Nat} -> {Sd.Nat.inc_if(Is(z, y), Of(rest, z)) == Sd.Nat.inc_if(Is(z, x), Of(Rem.if(b, y, rest, u => Rem(rest, x)), z)) : Nat}, eb => e2 => (%F.same(x, y, z, W.is_eq.cmp(Lk.Func.cmp(x, y), eb)) : {Sd.Nat.inc_if(Cmp.is_eq(_), Of(rest, z)) == Sd.Nat.inc_if(Is(z, x), Of(rest, z)) : Nat}; {==}), eb => e2 => (%C.hit.swap(Is(z, y), Is(z, x), Of(Rem(rest, x), z)) : {Sd.Nat.inc_if(Is(z, y), Of(rest, z)) == _ : Nat}; %rem.of(rest, x, z, k, e2) : {Sd.Nat.inc_if(Is(z, y), Of(rest, z)) == Sd.Nat.inc_if(Is(z, y), _) : Nat}; {==}))(e)

def rem.all(fs: Fns(), +x: Lk.Func, -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p)) -> S.All(Lk.Func, Rem(fs, x), p):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (hy, +hr) = h
      By.bool(Is(x, y), b => S.All(Lk.Func, Rem.if(b, y, rest, u => Rem(rest, x)), p), hr, (hy, rem.all(rest, x, p, hr)))

# Equally often
# -------------

def Same(+xs: Fns(), +ys: Fns(), zs: Fns()) -> Data:
  S.All(Lk.Func, zs, z => {Of(xs, z) == Of(ys, z) : Nat})

def less.all(zs: Fns(), +x: Lk.Func, +xs: Fns(), +ys: Fns(), +k: Nat, +e: {Of(ys, x) == 1n+k : Nat}, h: Same(Con{x, xs}, ys, zs)) -> Same(xs, Rem(ys, x), zs):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (hz, hr) = h
      (By.bool(Is(z, x), b => @h2: {Sd.Nat.inc_if(b, Of(xs, z)) == Sd.Nat.inc_if(b, Of(Rem(ys, x), z)) : Nat} -> {Of(xs, z) == Of(Rem(ys, x), z) : Nat}, h2 => (%h2 : {K.pred(1n+Of(xs, z)) == K.pred(_) : Nat}; {==}), h2 => h2)(Equal.trans(Nat, Sd.Nat.inc_if(Is(z, x), Of(xs, z)), Of(ys, z), Sd.Nat.inc_if(Is(z, x), Of(Rem(ys, x), z)), hz, rem.of(ys, x, z, k, e))), less.all(rest, x, xs, ys, k, e, hr))

def self.of(+x: Lk.Func, +fs: Fns()) -> {Of(Con{x, fs}, x) == 1n+Of(fs, x) : Nat}:
  %Equal.sym(Cmp, Lk.Func.cmp(x, x), EQ{}, F.refl(x)) : {Sd.Nat.inc_if(Cmp.is_eq(_), Of(fs, x)) == 1n+Of(fs, x) : Nat}
  {==}

# FACT: two lists that have each of their functions equally often are of one length
def perm(xs: Fns(), +ys: Fns(), h: Same(xs, ys, xs), g: Same(xs, ys, ys)) -> {Len(xs) == Len(ys) : Nat}:
  match xs:
    case Nil{}:
      match ys:
        case Nil{}:
          {==}
        case Con{+y, +rest2}:
          (e2, _) = g
          K.zero.succ({0n == 1n+Len(rest2) : Nat}, Of(rest2, y), (%self.of(y, rest2) : {0n == _ : Nat}; e2))
    case Con{+x, +rest}:
      (hx, hr) = h
      +e = {Equal.trans(Nat, Of(ys, x), Of(xs, x), 1n+Of(rest, x), Equal.sym(Nat, Of(xs, x), Of(ys, x), hx), self.of(x, rest)) : {Of(ys, x) == 1n+Of(rest, x) : Nat}}
      %Equal.sym(Nat, Len(ys), 1n+Len(Rem(ys, x)), rem.len(ys, x, Of(rest, x), e)) : {1n+Len(rest) == _ : Nat}
      %perm(rest, Rem(ys, x), less.all(rest, x, rest, ys, Of(rest, x), e, hr), less.all(Rem(ys, x), x, rest, ys, Of(rest, x), e, rem.all(ys, x, z => {Of(xs, z) == Of(ys, z) : Nat}, g))) : {1n+Len(rest) == 1n+_ : Nat}
      {==}

# The functions of the homes
# --------------------------

# all functions of the homes gs
def Funcs(gs: G.Reg()) -> Fns():
  match gs:
    case Nil{}:
      gs
    case Con{Nb.Part{h, o}, rest}:
      Lk.Maybe.funcs(h, Some{o}, Funcs(rest))

def fns.len(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: Fns()) -> {Len(F.Fns.of(bs, h, n, r)) == Nat.add(List.length(&2, Ob.Body, bs), Len(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      %fns.len(rest, h, 1n+n, r) : {1n+Len(F.Fns.of(rest, h, 1n+n, r)) == 1n+_ : Nat}
      {==}

def funcs.is(+h: Nt.Home, +o: Ob.Obj, +r: Fns()) -> {Lk.Maybe.funcs(h, Some{o}, r) == F.Fns.of(Lk.Obj.bodies(o), h, 0n, r) : Fns()}:
  F.home.funcs(h, o, r)

# FACT: how many they are
def funcs.len(gs: G.Reg()) -> {Len(Funcs(gs)) == St.Count(gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{Nb.Part{+h, +o}, +rest}:
      -t2 = F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest))
      -t1 = List.length(&2, Ob.Body, Lk.Obj.bodies(o))
      %Equal.sym(Fns(), Lk.Maybe.funcs(h, Some{o}, Funcs(rest)), t2, funcs.is(h, o, Funcs(rest))) : {Len(_) == St.add.Count(o, rest) : Nat}
      Equal.trans(Nat, Len(t2), Nat.add(t1, Len(Funcs(rest))), St.add.Count(o, rest), fns.len(Lk.Obj.bodies(o), h, 0n, Funcs(rest)),
        (%funcs.len(rest) : {Nat.add(t1, Len(Funcs(rest))) == Nat.add(Lk.Obj.count(o), _) : Nat};
         Equal.cong(Nat, Nat, n => Nat.add(n, Len(Funcs(rest))), t1, Lk.Obj.count(o), E.count.len(o))))

def of.skip(+z: Lk.Func, +f: Lk.Func, +r: Fns(), h: K.No(Is(z, f))) -> {Of(Con{f, r}, z) == Of(r, z) : Nat}:
  %Equal.sym(Bool, Is(z, f), False{}, h) : {Sd.Nat.inc_if(_, Of(r, z)) == Of(r, z) : Nat}
  {==}

# those of another home
def of.home(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: Fns(), +z: Lk.Func, +e: K.No(Cmp.is_eq(Lk.Home.cmp(F.H(z), h)))) -> {Of(F.Fns.of(bs, h, n, r), z) == Of(r, z) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %of.home(rest, h, 1n+n, r, z, e) : {Of(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, z) == _ : Nat}
      of.skip(z, F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), E.ne.h(z, F.Fn(h, n, b), e))

# those with larger numbers
def of.late(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: Fns(), +z: Lk.Func, +e: K.Yes(Nat.is_lt(F.U(z), n))) -> {Of(F.Fns.of(bs, h, n, r), z) == Of(r, z) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      %of.late(rest, h, 1n+n, r, z, K.lt.succ(F.U(z), n, e)) : {Of(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, z) == _ : Nat}
      of.skip(z, F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), E.ne.u(z, F.Fn(h, n, b), K.lt.ne(F.U(z), n, e)))

# the function with the number n + k is there once
def of.nth(bs: List<&2, Ob.Body>, k: Nat, +h: Nt.Home, +n: Nat, +r: Fns(), +c: Ob.Body, +b0: Ob.Body, e: {List.get(&2, Ob.Body, bs, k) == Some{b0} : Maybe<&2, Ob.Body>}) -> {Of(F.Fns.of(bs, h, n, r), F.Fn(h, Nat.add(n, k), c)) == 1n+Of(r, F.Fn(h, Nat.add(n, k), c)) : Nat}:
  match bs k:
    case Nil{} +j:
      K.none.some(Ob.Body, {Of(r, F.Fn(h, Nat.add(n, j), c)) == 1n+Of(r, F.Fn(h, Nat.add(n, j), c)) : Nat}, b0, e)
    case Con{+b, +rest} 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Of(F.Fns.of(bs, h, n, r), F.Fn(h, _, c)) == 1n+Of(r, F.Fn(h, _, c)) : Nat}
      %Equal.sym(Cmp, Lk.Func.cmp(F.Fn(h, n, c), F.Fn(h, n, b)), EQ{}, F.fn.refl(h, n, c, b)) : {Sd.Nat.inc_if(Cmp.is_eq(_), Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c))) == 1n+Of(r, F.Fn(h, n, c)) : Nat}
      %of.late(rest, h, 1n+n, r, F.Fn(h, n, c), A.lt.next(n)) : {1n+Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c)) == 1n+_ : Nat}
      {==}
    case Con{+b, +rest} 1n++j:
      +t1 = F.Fns.of(rest, h, 1n+n, r)
      +u = Nat.add(n, 1n+j)
      Equal.trans(Nat, Of(Con{F.Fn(h, n, b), t1}, F.Fn(h, u, c)), Of(t1, F.Fn(h, u, c)), 1n+Of(r, F.Fn(h, u, c)), of.skip(F.Fn(h, u, c), F.Fn(h, n, b), t1, E.ne.u(F.Fn(h, u, c), F.Fn(h, n, b), E.add.ne(n, j))),
        (%Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {Of(t1, F.Fn(h, _, c)) == 1n+Of(r, F.Fn(h, _, c)) : Nat};
         of.nth(rest, j, h, 1n+n, r, c, b0, e)))

# z has another home than all of gs
def None(gs: G.Reg(), +z: Lk.Func) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nb.Part{h, _}, rest}:
      K.P2(K.No(Cmp.is_eq(Lk.Home.cmp(F.H(z), h))), None(rest, z))

def of.none(gs: G.Reg(), +z: Lk.Func, h: None(gs, z)) -> {Of(Funcs(gs), z) == 0n : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      (e, k) = h
      -t1 = F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest))
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), t1, funcs.is(i, o, Funcs(rest))) : {Of(_, z) == 0n : Nat}
      %of.none(rest, z, k) : {Of(t1, z) == _ : Nat}
      of.home(Lk.Obj.bodies(o), i, 0n, Funcs(rest), z, e)

def low.none(rest: G.Reg(), +i: Nt.Home, +o: Ob.Obj, +z: Lk.Func, +e: {F.H(z) == i : Nt.Home}, l: S.All(Nb.Part, rest, p => {G.cmp(Nb.Part{i, o}, p) == LT{} : Cmp})) -> None(rest, z):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+j, _}, +more}:
      (h, k) = l
      ((%Equal.sym(Nt.Home, F.H(z), i, e) : K.No(Cmp.is_eq(Lk.Home.cmp(_, j))); (%h : {Cmp.is_eq(Lk.Home.cmp(i, j)) == Cmp.is_eq(_) : Bool}; {==})), low.none(more, i, o, z, e, k))

# FACT: a function of the homes is there once
def once(gs: G.Reg(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +f: Lk.Func, gi: G.Is(gs), e: {St.Fun(gs, h, u) == Some{f} : E.One()}) -> {Of(Funcs(gs), F.Fn(h, u, b)) == 1n : Nat}:
  match gs:
    case Nil{}:
      K.none.some(Lk.Func, {0n == 1n : Nat}, f, e)
    case Con{Nb.Part{+i, +o}, +rest}:
      (lo, +ir) = gi
      +t3 = Lk.Obj.bodies(o)
      -t2 = F.Fns.of(t3, h, 0n, Funcs(rest))
      -t1 = F.Fns.of(t3, i, 0n, Funcs(rest))
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), t1, funcs.is(i, o, Funcs(rest))) : {Of(_, F.Fn(h, u, b)) == 1n : Nat}
      By.cmp.of(Lk.Home.cmp(h, i), c => @e2: {E.Of(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, x => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))), h, u) == Some{f} : E.One()} -> {Of(t1, F.Fn(h, u, b)) == 1n : Nat}, +ec => e2 => K.none.some(Lk.Func, {Of(t1, F.Fn(h, u, b)) == 1n : Nat}, f, e2), +ec => e2 => (+hi = O.home.eq(h, i, ec); %hi : {Of(F.Fns.of(t3, _, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}; By.maybe.of(Ob.Body, Te.get.of2(o, u), m => {Of(t2, F.Fn(h, u, b)) == 1n : Nat}, em => K.none.some(Lk.Func, {Of(t2, F.Fn(h, u, b)) == 1n : Nat}, f, (%em : {E.Its(h, u, _) == Some{f} : E.One()}; e2)), b0 => em => (%of.none(rest, F.Fn(h, u, b), low.none(rest, i, o, F.Fn(h, u, b), hi, S.lows(~Nb.Part, ~G.cmp, ~G.trans, rest, Nb.Part{i, o}, lo, ir))) : {Of(t2, F.Fn(h, u, b)) == 1n+_ : Nat}; of.nth(t3, u, h, 0n, Funcs(rest), b, b0, em)))), ec => e2 => (%once(rest, h, u, b, f, ir, e2) : {Of(t1, F.Fn(h, u, b)) == _ : Nat}; of.home(t3, i, 0n, Funcs(rest), F.Fn(h, u, b), (%ec : {Cmp.is_eq(Lk.Home.cmp(h, i)) == Cmp.is_eq(_) : Bool}; {==}))))(e)

# all of them are functions of the homes g. pre: the bodies before bs
def fns.now(bs: List<&2, Ob.Body>, +pre: List<&2, Ob.Body>, +h: Nt.Home, +o: Ob.Obj, +g: G.Reg(), +r: Fns(), +eg: {G.Get(g, h) == Some{o} : G.Obj()}, +eb: {Pg.Back(pre, bs) == Lk.Obj.bodies(o) : List<&2, Ob.Body>}, hr: S.All(Lk.Func, r, z => Pg.Now(g, z))) ->
  S.All(Lk.Func, F.Fns.of(bs, h, List.length(&2, Ob.Body, pre), r), z => Pg.Now(g, z)):
  match bs:
    case Nil{}:
      hr
    case Con{+b, +rest}:
      +n = List.length(&2, Ob.Body, pre)
      (Pg.now.of(F.Fn(h, n, b), g,
          (%Equal.sym(G.Obj(), G.Get(g, h), Some{o}, eg) : {E.Of(_, h, n) == Some{F.Fn(h, n, b)} : E.One()};
           (%eb : {E.Its(h, n, List.get(&2, Ob.Body, _, n)) == Some{F.Fn(h, n, b)} : E.One()};
            Equal.cong(Maybe<&2, Ob.Body>, E.One(), m => E.Its(h, n, m), List.get(&2, Ob.Body, Pg.Back(pre, bs), n), Some{b},
              (%K.add.zero(n) : {List.get(&2, Ob.Body, Pg.Back(pre, bs), _) == Some{b} : Maybe<&2, Ob.Body>}; Pg.back.get(pre, bs, 0n)))))),
        fns.now(rest, Con{b, pre}, h, o, g, r, eg, eb, hr))

def funcs.now(gs: G.Reg(), +g: G.Reg(), h: S.All(Nb.Part, gs, p => S.Has(~Nb.Part, ~G.cmp, g, p))) -> S.All(Lk.Func, Funcs(gs), z => Pg.Now(g, z)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+i, +o}, +rest}:
      (hp, hr) = h
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), funcs.is(i, o, Funcs(rest))) : S.All(Lk.Func, _, z => Pg.Now(g, z))
      fns.now(Lk.Obj.bodies(o), Nil{}, i, o, g, Funcs(rest), Pg.reg.get(g, i, o, hp), {==}, funcs.now(rest, g, hr))

# FACT: the functions of the homes are functions of the homes
def all.now(+g: G.Reg(), gi: G.Is(g)) -> S.All(Lk.Func, Funcs(g), z => Pg.Now(g, z)):
  funcs.now(g, g, S.self.all(~Nb.Part, ~G.cmp, ~G.flip, ~G.trans, ~Pg.reg.refl, g, gi))

# The functions of the pages
# --------------------------

def Zp(+deep: Nat, +b: U32, +z: Lk.Func) -> Nat:
  St.Page.of(deep, b, z)

def then.all(xs: Fns(), +ys: Fns(), -p: Lk.Func -> Data, h: S.All(Lk.Func, xs, p), g: S.All(Lk.Func, ys, p)) -> S.All(Lk.Func, Ti.Then(xs, ys), p):
  match xs:
    case Nil{}:
      g
    case Con{_, +rest}:
      (a, r) = h
      (a, then.all(rest, ys, p, r, g))

def then.of(xs: Fns(), +ys: Fns(), +z: Lk.Func) -> {Of(Ti.Then(xs, ys), z) == Nat.add(Of(xs, z), Of(ys, z)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      %Equal.sym(Nat, Nat.add(Sd.Nat.inc_if(Is(z, x), Of(rest, z)), Of(ys, z)), Sd.Nat.inc_if(Is(z, x), Nat.add(Of(rest, z), Of(ys, z))), C.hit.add(Is(z, x), Of(rest, z), Of(ys, z))) : {Sd.Nat.inc_if(Is(z, x), Of(Ti.Then(rest, ys), z)) == _ : Nat}
      %then.of(rest, ys, z) : {Sd.Nat.inc_if(Is(z, x), Of(Ti.Then(rest, ys), z)) == Sd.Nat.inc_if(Is(z, x), _) : Nat}
      {==}

def then.sum(+xs: Fns(), +ys: Fns(), +z: Lk.Func, +m: Nat, +n: Nat, h: {Of(xs, z) == m : Nat}, g: {Of(ys, z) == n : Nat}) -> {Of(Ti.Then(xs, ys), z) == Nat.add(m, n) : Nat}:
  %h : {Of(Ti.Then(xs, ys), z) == Nat.add(_, n) : Nat}
  %g : {Of(Ti.Then(xs, ys), z) == Nat.add(Of(xs, z), _) : Nat}
  then.of(xs, ys, z)

def flat.now(d: Nat, +deep: Nat, -g: G.Reg(), +b: U32, +a: Nat, +t: Lk.Pages, s: St.Sound(d, deep, g, b, a, t)) -> S.All(Lk.Func, Ti.Flat(d, t), z => Pg.Now(g, z)):
  match d:
    case 0n:
      (_, h) = s
      Pg.its.now(Lk.Pages.funcs(t), deep, g, b, a, h)
    case 1n++e:
      (l, h) = s
      then.all(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z => Pg.Now(g, z), flat.now(e, deep, g, b, a, Lk.Pages.lo(t), l), flat.now(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), h))

# z has another page
def page.no(fs: Fns(), +deep: Nat, -g: G.Reg(), +b: U32, +a: Nat, +z: Lk.Func, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, a, f)), +ne: K.No(Nat.is_eq(Zp(deep, b, z), a))) -> {Of(fs, z) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (hf, hr) = h
      +ef = {\{Tuple: _ => \{Tuple: e2 => _ => e2; \{}}; \{}} : @h2: St.Its(deep, g, b, a, f) -> {St.Page.of(deep, b, f) == a : Nat}}(hf)
      %page.no(rest, deep, g, b, a, z, hr, ne) : {Of(fs, z) == _ : Nat}
      of.skip(z, f, rest, E.not.by(Is(z, f), e =>
          (%K.eq.refl(a) : K.No(_);
           (%ef : K.No(Nat.is_eq(_, a)); %Pg.page.eq(deep, b, z, f, W.is_eq.cmp(Lk.Func.cmp(z, f), e)) : K.No(Nat.is_eq(_, a)); ne) : K.No(True{}))))

# the page of z is before a
def below(d: Nat, +deep: Nat, -g: G.Reg(), +b: U32, +a: Nat, +t: Lk.Pages, +z: Lk.Func, +h: K.Yes(Nat.is_lt(Zp(deep, b, z), a)), s: St.Sound(d, deep, g, b, a, t)) -> {Of(Ti.Flat(d, t), z) == 0n : Nat}:
  match d:
    case 0n:
      (_, i) = s
      page.no(Lk.Pages.funcs(t), deep, g, b, a, z, i, K.lt.ne(Zp(deep, b, z), a, h))
    case 1n++e:
      (l, r) = s
      then.sum(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z, 0n, 0n, below(e, deep, g, b, a, Lk.Pages.lo(t), z, h, l),
        below(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), z, K.lt.le.lt(Zp(deep, b, z), a, Nat.add(a, R.Two(e)), h, K.le.add(a, R.Two(e))), r))

# it is after the last one
def above(d: Nat, +deep: Nat, -g: G.Reg(), +b: U32, +a: Nat, +t: Lk.Pages, +z: Lk.Func, +h: K.Yes(Nat.is_le(Nat.add(a, R.Two(d)), Zp(deep, b, z))), s: St.Sound(d, deep, g, b, a, t)) -> {Of(Ti.Flat(d, t), z) == 0n : Nat}:
  match d:
    case 0n:
      (_, i) = s
      page.no(Lk.Pages.funcs(t), deep, g, b, a, z, i, E.not.by(Nat.is_eq(Zp(deep, b, z), a), e2 => (%T.succ.not(a) : {True{} == _ : Bool}; (%K.eq.nat(Zp(deep, b, z), a, e2) : {True{} == Nat.is_le(1n+a, _) : Bool}; Equal.sym(Bool, Nat.is_le(1n+a, Zp(deep, b, z)), True{}, (%K.add.comm(a, 1n) : K.Yes(Nat.is_le(_, Zp(deep, b, z))); h))))))
    case 1n++e:
      (l, r) = s
      +x = R.Two(e)
      +k = {(%R.two.step(e) : K.Yes(Nat.is_le(Nat.add(a, _), Zp(deep, b, z))); h) : K.Yes(Nat.is_le(Nat.add(a, Nat.add(x, x)), Zp(deep, b, z)))}
      then.sum(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z, 0n, 0n,
        above(e, deep, g, b, a, Lk.Pages.lo(t), z, K.le.trans(Nat.add(a, x), Nat.add(a, Nat.add(x, x)), Zp(deep, b, z), K.le.mono(a, x, Nat.add(x, x), K.le.add(x, x)), k), l),
        above(e, deep, g, b, Nat.add(a, x), Lk.Pages.hi(t), z, (%Equal.sym(Nat, Nat.add(Nat.add(a, x), x), Nat.add(a, Nat.add(x, x)), K.add.assoc(a, x, x)) : K.Yes(Nat.is_le(_, Zp(deep, b, z))); k), r))

def one(d: Nat, +deep: Nat, +g: G.Reg(), +b: U32, +a: Nat, +t: Lk.Pages, +q: Nat, +z: Lk.Func, +hd: K.Yes(Nat.is_le(d, 32n)), +hq: K.Yes(Nat.is_lt(q, R.Two(d))), +ep: {Zp(deep, b, z) == Nat.add(a, q) : Nat}, s: St.Sound(d, deep, g, b, a, t),
  o: {Of(R.Fs(d, t, q), z) == 1n : Nat}) -> {Of(Ti.Flat(d, t), z) == 1n : Nat}:
  match d:
    case 0n:
      o
    case 1n++e:
      +t2 = Lk.Pages.hi(t)
      +t1 = Lk.Pages.lo(t)
      +k = K.le.pred(e, 32n, hd)
      {\{True: ec2 => \{Tuple: l2 => r2 => o2 => il2 => ih2 => then.sum(Ti.Flat(e, t1), Ti.Flat(e, t2), z, 1n, 0n, il2({==}, o2, l2), below(e, deep, g, b, Nat.add(a, R.Two(e)), t2, z, (%Equal.sym(Nat, Zp(deep, b, z), Nat.add(a, q), ep) : K.Yes(Nat.is_lt(_, Nat.add(a, R.Two(e)))); (%Equal.sym(Cmp, Nat.cmp(Nat.add(a, q), Nat.add(a, R.Two(e))), Nat.cmp(q, R.Two(e)), T.cmp.add(a, q, R.Two(e))) : K.Yes(Cmp.is_lt(_)); (%R.half.two(e, hd) : K.Yes(Nat.is_lt(q, _)); ec2))), r2)); \{}}; \{False: ec2 => \{Tuple: l2 => r2 => o2 => il2 => ih2 => then.sum(Ti.Flat(e, t1), Ti.Flat(e, t2), z, 0n, 1n, above(e, deep, g, b, a, t1, z, (%Equal.sym(Nat, Zp(deep, b, z), Nat.add(a, q), ep) : K.Yes(Nat.is_le(Nat.add(a, R.Two(e)), _)); K.le.mono(a, R.Two(e), q, K.lt.not(q, R.Two(e), (%R.half.two(e, hd) : K.No(Nat.is_lt(q, _)); ec2)))), l2), ih2({==}, o2, r2)); \{}}; \{}}} : @c2: Bool -> @+ec2: {Te.is_lt.of2(q, e) == c2 : Bool} -> @s2: St.Sound(1n+e, deep, g, b, a, t) -> @o2: {Of(Lk.Pages.funcs(Bool.pick(Lk.Pages, c2, R.Leaf(e, t1, q), R.Leaf.hi(e, t, q))), z) == 1n : Nat} -> @il2: (K.Yes(c2) -> {Of(R.Fs(e, t1, q), z) == 1n : Nat} -> St.Sound(e, deep, g, b, a, t1) -> {Of(Ti.Flat(e, t1), z) == 1n : Nat}) -> @ih2: (K.No(c2) -> {Of(R.Fs(e, t2, Nat.sub(q, Lk.Pages.half(e))), z) == 1n : Nat} -> St.Sound(e, deep, g, b, Nat.add(a, R.Two(e)), t2) -> {Of(Ti.Flat(e, t2), z) == 1n : Nat}) -> {Of(Ti.Flat(1n+e, t), z) == 1n : Nat}}(Te.is_lt.of2(q, e), {==}, s, o, c => p => l => one(e, deep, g, b, a, t1, q, z, k, (%R.half.two(e, hd) : K.Yes(Nat.is_lt(q, _)); c), ep, l, p), +c => p => r => one(e, deep, g, b, Nat.add(a, R.Two(e)), t2, Nat.sub(q, Lk.Pages.half(e)), z, k, R.rest.lt(e, q, hd, c, hq), (%Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(e)), Nat.sub(q, Lk.Pages.half(e))), Nat.add(a, q), V.pos.hi(e, a, q, hd, c)) : {Zp(deep, b, z) == _ : Nat}; ep), r, p))

# FACT: a function of the homes is once in the pages
def pages.once(+deep: Nat, +g: G.Reg(), +b: U32, +w: Lk.Pages, +z: Lk.Func, +dp: Hs.Deep(deep), +s: St.Sound(deep, deep, g, b, 0n, w), hw: St.Whole(g, deep, b, w), n: Pg.Now(g, z)) -> {Of(Ti.Flat(deep, w), z) == 1n : Nat}:
  +p = Zp(deep, b, z)
  +t1 = R.Fs(deep, w, p)
  +hd = K.le.pred(deep, 32n, Hs.deep.few(deep, dp))
  +hp = Hs.page.small(deep, Lk.Func.x(z), b, dp)
  one(deep, deep, g, b, 0n, w, p, z, hd, hp, {==}, s,
    {\{Tuple: i => _ => (%Pg.each(g, F.H(z), F.U(z), z, f => Pg.In0(deep, b, w, f), Pg.whole.each(g, deep, b, w, hw), Pg.now.is(z, g, n)) : {Of(t1, z) == C.One(_) : Nat}; C.sorted.times(t1, z, i)); \{}} : @a2: Pg.At0(deep, g, b, p, t1) -> {Of(t1, z) == 1n : Nat}}(Pg.sound.at(deep, deep, g, b, 0n, w, p, hd, hp, s)))

def once.now(+g: G.Reg(), +z: Lk.Func, +gi: G.Is(g), +n: Pg.Now(g, z)) -> {Of(Funcs(g), z) == 1n : Nat}:
  %Equal.sym(Lk.Func, z, F.Fn(F.H(z), F.U(z), F.B(z)), F.own.eq(z, Pg.now.own(z, g, n))) : {Of(Funcs(g), _) == 1n : Nat}
  once(g, F.H(z), F.U(z), F.B(z), z, gi, Pg.now.is(z, g, n))

def once.both(+deep: Nat, +g: G.Reg(), +b: U32, +w: Lk.Pages, +z: Lk.Func, +gi: G.Is(g), +dp: Hs.Deep(deep), +s: St.Sound(deep, deep, g, b, 0n, w), hw: St.Whole(g, deep, b, w), +n: Pg.Now(g, z)) -> {Of(Ti.Flat(deep, w), z) == Of(Funcs(g), z) : Nat}:
  Equal.trans(Nat, Of(Ti.Flat(deep, w), z), 1n, Of(Funcs(g), z), pages.once(deep, g, b, w, z, dp, s, hw, n), Equal.sym(Nat, Of(Funcs(g), z), 1n, once.now(g, z, gi, n)))

def once.all(zs: Fns(), +deep: Nat, +g: G.Reg(), +b: U32, +w: Lk.Pages, +gi: G.Is(g), +dp: Hs.Deep(deep), +s: St.Sound(deep, deep, g, b, 0n, w), +hw: St.Whole(g, deep, b, w), h: S.All(Lk.Func, zs, z => Pg.Now(g, z))) -> Same(Ti.Flat(deep, w), Funcs(g), zs):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (hz, hr) = h
      (once.both(deep, g, b, w, z, gi, dp, s, hw, hz), once.all(rest, deep, g, b, w, gi, dp, s, hw, hr))
