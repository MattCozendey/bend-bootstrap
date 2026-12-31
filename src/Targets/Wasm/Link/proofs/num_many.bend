# Link: how many functions there are
# ==================================
#
# Each function of the homes is once in the pages, and nothing else is there. So the pages
# have as many functions as the homes. Two lists that have each function equally often are
# of one length (perm).

import Base
import ../../../../Shared/proofs/word.bend as Wo
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../../../Shared/proofs/kit.bend as K
import ../impl.bend as Lk
import ../../../shared/label.bend as Lb
import ../numbers.bend as Nb
import ../../../shared/proofs/home_order.bend as O
import ../../../../Shared/proofs/nat.bend as T
import ../../../shared/proofs/label_sorted.bend as S
import ./num_tree.bend as R
import ./num_func.bend as F
import ../../../shared/proofs/registry.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ./num_cells.bend as C
import ./num_hash.bend as Hs
import ./num_moving.bend as V
import ./num_pages.bend as Pg
import ./num_tiles.bend as Ti
import ../../../shared/parts.bend as Pt
import ../../../shared/homes.bend as Hm
import ../../../../Shared/proofs/nums.bend as Nu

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
      Nil{}
    case Con{+y, +rest}:
      Rem.if(Is(x, y), y, rest, u => Rem(rest, x))

def zero.succ(-G: Type, -n: Nat, e: {0n == 1n+n : Nat}) -> G:
  K.ft(G, Equal.cong(Nat, Bool, m => Nat.is_eq(m, 0n), 0n, 1n+n, e))

def rem.len.if(b: Bool, +y: Lk.Func, +rest: Fns(), +more: Fns(), +n: Nat, +k: Nat, e: {C.Hit(b, n) == 1n+k : Nat}, ih: {n == 1n+k : Nat} -> {Len(rest) == 1n+Len(more) : Nat}) -> {1n+Len(rest) == 1n+Len(Rem.if(b, y, rest, u => more)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      Equal.cong(Nat, Nat, m => 1n+m, Len(rest), 1n+Len(more), ih(e))

def rem.len(fs: Fns(), +x: Lk.Func, +k: Nat, e: {Of(fs, x) == 1n+k : Nat}) -> {Len(fs) == 1n+Len(Rem(fs, x)) : Nat}:
  match fs:
    case Nil{}:
      zero.succ({0n == 1n : Nat}, k, e)
    case Con{+y, +rest}:
      rem.len.if(Is(x, y), y, rest, Rem(rest, x), Of(rest, x), k, e, q => rem.len(rest, x, k, q))

def rem.of.if(b: Bool, +x: Lk.Func, +y: Lk.Func, +z: Lk.Func, +rest: Fns(), +n: Nat, +k: Nat, eb: {Is(x, y) == b : Bool}, e: {C.Hit(b, n) == 1n+k : Nat}, ih: {n == 1n+k : Nat} -> {Of(rest, z) == C.Hit(Is(z, x), Of(Rem(rest, x), z)) : Nat}) ->
  {C.Hit(Is(z, y), Of(rest, z)) == C.Hit(Is(z, x), Of(Rem.if(b, y, rest, u => Rem(rest, x)), z)) : Nat}:
  match b:
    case True{}:
      %F.same(x, y, z, Wo.is_eq.cmp(Lk.Func.cmp(x, y), eb)) : {C.Hit(Cmp.is_eq(_), Of(rest, z)) == C.Hit(Is(z, x), Of(rest, z)) : Nat}
      {==}
    case False{}:
      Equal.trans(Nat, C.Hit(Is(z, y), Of(rest, z)), C.Hit(Is(z, y), C.Hit(Is(z, x), Of(Rem(rest, x), z))), C.Hit(Is(z, x), C.Hit(Is(z, y), Of(Rem(rest, x), z))),
        Equal.cong(Nat, Nat, m => C.Hit(Is(z, y), m), Of(rest, z), C.Hit(Is(z, x), Of(Rem(rest, x), z)), ih(e)), C.hit.swap(Is(z, y), Is(z, x), Of(Rem(rest, x), z)))

# x is one more in fs than in fs without x, and each other one is as often in both
def rem.of(fs: Fns(), +x: Lk.Func, +z: Lk.Func, +k: Nat, e: {Of(fs, x) == 1n+k : Nat}) -> {Of(fs, z) == C.Hit(Is(z, x), Of(Rem(fs, x), z)) : Nat}:
  match fs:
    case Nil{}:
      zero.succ({0n == C.Hit(Is(z, x), 0n) : Nat}, k, e)
    case Con{+y, +rest}:
      rem.of.if(Is(x, y), x, y, z, rest, Of(rest, x), k, {==}, e, q => rem.of(rest, x, z, k, q))

def rem.all.if(b: Bool, +y: Lk.Func, +rest: Fns(), +more: Fns(), -p: Lk.Func -> Data, hy: p(y), hr: S.All(Lk.Func, rest, p), hm: S.All(Lk.Func, more, p)) -> S.All(Lk.Func, Rem.if(b, y, rest, u => more), p):
  match b:
    case True{}:
      hr
    case False{}:
      (hy, hm)

def rem.all(fs: Fns(), +x: Lk.Func, -p: Lk.Func -> Data, h: S.All(Lk.Func, fs, p)) -> S.All(Lk.Func, Rem(fs, x), p):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+y, +rest}:
      (hy, +hr) = h
      rem.all.if(Is(x, y), y, rest, Rem(rest, x), p, hy, hr, rem.all(rest, x, p, hr))

# Equally often
# -------------

def Same(+xs: Fns(), +ys: Fns(), zs: Fns()) -> Data:
  S.All(Lk.Func, zs, z => {Of(xs, z) == Of(ys, z) : Nat})

def Prev(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def hit.inj(b: Bool, -m: Nat, -n: Nat, h: {C.Hit(b, m) == C.Hit(b, n) : Nat}) -> {m == n : Nat}:
  match b:
    case True{}:
      Equal.cong(Nat, Nat, k => Prev(k), 1n+m, 1n+n, h)
    case False{}:
      h

def less.all(zs: Fns(), +x: Lk.Func, +xs: Fns(), +ys: Fns(), +k: Nat, +e: {Of(ys, x) == 1n+k : Nat}, h: Same(Con{x, xs}, ys, zs)) -> Same(xs, Rem(ys, x), zs):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (hz, hr) = h
      (hit.inj(Is(z, x), Of(xs, z), Of(Rem(ys, x), z), Equal.trans(Nat, C.Hit(Is(z, x), Of(xs, z)), Of(ys, z), C.Hit(Is(z, x), Of(Rem(ys, x), z)), hz, rem.of(ys, x, z, k, e))), less.all(rest, x, xs, ys, k, e, hr))

def self.of(+x: Lk.Func, +fs: Fns()) -> {Of(Con{x, fs}, x) == 1n+Of(fs, x) : Nat}:
  %Equal.sym(Cmp, Lk.Func.cmp(x, x), EQ{}, F.refl(x)) : {C.Hit(Cmp.is_eq(_), Of(fs, x)) == 1n+Of(fs, x) : Nat}
  {==}

def perm.nil(ys: Fns(), g: Same(Nil{}, ys, ys)) -> {0n == Len(ys) : Nat}:
  match ys:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      (e, _) = g
      zero.succ({0n == 1n+Len(rest) : Nat}, Of(rest, y), Equal.trans(Nat, 0n, Of(Con{y, rest}, y), 1n+Of(rest, y), e, self.of(y, rest)))

# FACT: two lists that have each of their functions equally often are of one length
def perm(xs: Fns(), +ys: Fns(), h: Same(xs, ys, xs), g: Same(xs, ys, ys)) -> {Len(xs) == Len(ys) : Nat}:
  match xs:
    case Nil{}:
      perm.nil(ys, g)
    case Con{+x, +rest}:
      (hx, hr) = h
      +e = {Equal.trans(Nat, Of(ys, x), Of(Con{x, rest}, x), 1n+Of(rest, x), Equal.sym(Nat, Of(Con{x, rest}, x), Of(ys, x), hx), self.of(x, rest)) : {Of(ys, x) == 1n+Of(rest, x) : Nat}}
      Equal.trans(Nat, 1n+Len(rest), 1n+Len(Rem(ys, x)), Len(ys), Equal.cong(Nat, Nat, n => 1n+n, Len(rest), Len(Rem(ys, x)),
          perm(rest, Rem(ys, x), less.all(rest, x, rest, ys, Of(rest, x), e, hr), less.all(Rem(ys, x), x, rest, ys, Of(rest, x), e, rem.all(ys, x, z => {Of(Con{x, rest}, z) == Of(ys, z) : Nat}, g)))),
        Equal.sym(Nat, Len(ys), 1n+Len(Rem(ys, x)), rem.len(ys, x, Of(rest, x), e)))

# The functions of the homes
# --------------------------

# all functions of the homes gs
def Funcs(gs: G.Reg(Ob.Obj)) -> Fns():
  match gs:
    case Nil{}:
      Nil{}
    case Con{Pt.Part{h, o}, rest}:
      Lk.Maybe.funcs(h, Some{o}, Funcs(rest))

def fns.len(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: Fns()) -> {Len(F.Fns.of(bs, h, n, r)) == Nat.add(List.length(&2, Ob.Body, bs), Len(r)) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, m => 1n+m, Len(F.Fns.of(rest, h, 1n+n, r)), Nat.add(List.length(&2, Ob.Body, rest), Len(r)), fns.len(rest, h, 1n+n, r))

def funcs.is(+h: Nt.Home, +o: Ob.Obj, +r: Fns()) -> {Lk.Maybe.funcs(h, Some{o}, r) == F.Fns.of(Lk.Obj.bodies(o), h, 0n, r) : Fns()}:
  F.home.funcs(h, o, r)

# FACT: how many they are
def funcs.len(gs: G.Reg(Ob.Obj)) -> {Len(Funcs(gs)) == St.Count(gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{Pt.Part{+h, +o}, +rest}:
      %Equal.sym(Fns(), Lk.Maybe.funcs(h, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), funcs.is(h, o, Funcs(rest))) : {Len(_) == Nat.add(Lk.Obj.count(o), St.Count(rest)) : Nat}
      Equal.trans(Nat, Len(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest))), Nat.add(List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Len(Funcs(rest))), Nat.add(Lk.Obj.count(o), St.Count(rest)), fns.len(Lk.Obj.bodies(o), h, 0n, Funcs(rest)),
        (%funcs.len(rest) : {Nat.add(List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Len(Funcs(rest))) == Nat.add(Lk.Obj.count(o), _) : Nat};
         Equal.cong(Nat, Nat, n => Nat.add(n, Len(Funcs(rest))), List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Lk.Obj.count(o), E.count.len(o))))

def of.skip(+z: Lk.Func, +f: Lk.Func, +r: Fns(), h: {Is(z, f) == False{} : Bool}) -> {Of(Con{f, r}, z) == Of(r, z) : Nat}:
  %Equal.sym(Bool, Is(z, f), False{}, h) : {C.Hit(_, Of(r, z)) == Of(r, z) : Nat}
  {==}

# those of another home
def of.home(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: Fns(), +z: Lk.Func, +e: {Cmp.is_eq(Hm.Home.cmp(F.H(z), h)) == False{} : Bool}) -> {Of(F.Fns.of(bs, h, n, r), z) == Of(r, z) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Nat, Of(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, z), Of(F.Fns.of(rest, h, 1n+n, r), z), Of(r, z), of.skip(z, F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), E.ne.h(z, F.Fn(h, n, b), e)), of.home(rest, h, 1n+n, r, z, e))

# those with larger numbers
def of.late(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: Fns(), +z: Lk.Func, +e: {Nat.is_lt(F.U(z), n) == True{} : Bool}) -> {Of(F.Fns.of(bs, h, n, r), z) == Of(r, z) : Nat}:
  match bs:
    case Nil{}:
      {==}
    case Con{+b, +rest}:
      Equal.trans(Nat, Of(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, z), Of(F.Fns.of(rest, h, 1n+n, r), z), Of(r, z), of.skip(z, F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), E.ne.u(z, F.Fn(h, n, b), E.lt.ne(F.U(z), n, e))),
        of.late(rest, h, 1n+n, r, z, K.lt.succ(F.U(z), n, e)))

# the function with the number n + k is there once
def of.nth(bs: List<&2, Ob.Body>, k: Nat, +h: Nt.Home, +n: Nat, +r: Fns(), +c: Ob.Body, +b0: Ob.Body, e: {List.get(&2, Ob.Body, bs, k) == Some{b0} : Maybe<&2, Ob.Body>}) -> {Of(F.Fns.of(bs, h, n, r), F.Fn(h, Nat.add(n, k), c)) == 1n+Of(r, F.Fn(h, Nat.add(n, k), c)) : Nat}:
  match bs k:
    case Nil{} +j:
      K.none.some(Ob.Body, {Of(r, F.Fn(h, Nat.add(n, j), c)) == 1n+Of(r, F.Fn(h, Nat.add(n, j), c)) : Nat}, b0, e)
    case Con{+b, +rest} 0n:
      %Equal.sym(Nat, Nat.add(n, 0n), n, K.add.zero(n)) : {Of(F.Fns.of(Con{b, rest}, h, n, r), F.Fn(h, _, c)) == 1n+Of(r, F.Fn(h, _, c)) : Nat}
      %Equal.sym(Cmp, Lk.Func.cmp(F.Fn(h, n, c), F.Fn(h, n, b)), EQ{}, F.fn.refl(h, n, c, b)) : {C.Hit(Cmp.is_eq(_), Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c))) == 1n+Of(r, F.Fn(h, n, c)) : Nat}
      Equal.cong(Nat, Nat, m => 1n+m, Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c)), Of(r, F.Fn(h, n, c)), of.late(rest, h, 1n+n, r, F.Fn(h, n, c), K.lt.next(n)))
    case Con{+b, +rest} 1n++j:
      +u = Nat.add(n, 1n+j)
      Equal.trans(Nat, Of(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, F.Fn(h, u, c)), Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, u, c)), 1n+Of(r, F.Fn(h, u, c)), of.skip(F.Fn(h, u, c), F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), E.ne.u(F.Fn(h, u, c), F.Fn(h, n, b), E.add.ne(n, j))),
        (%Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, _, c)) == 1n+Of(r, F.Fn(h, _, c)) : Nat};
         of.nth(rest, j, h, 1n+n, r, c, b0, e)))

# z has another home than all of gs
def None(gs: G.Reg(Ob.Obj), +z: Lk.Func) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Pt.Part{h, _}, rest}:
      K.P2({Cmp.is_eq(Hm.Home.cmp(F.H(z), h)) == False{} : Bool}, None(rest, z))

def of.none(gs: G.Reg(Ob.Obj), +z: Lk.Func, h: None(gs, z)) -> {Of(Funcs(gs), z) == 0n : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{Pt.Part{+i, +o}, +rest}:
      (e, k) = h
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), funcs.is(i, o, Funcs(rest))) : {Of(_, z) == 0n : Nat}
      Equal.trans(Nat, Of(F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), z), Of(Funcs(rest), z), 0n, of.home(Lk.Obj.bodies(o), i, 0n, Funcs(rest), z, e), of.none(rest, z, k))

def home.lt(+i: Nt.Home, +j: Nt.Home, +z: Lk.Func, e: {F.H(z) == i : Nt.Home}, h: {Hm.Home.cmp(i, j) == LT{} : Cmp}) -> {Cmp.is_eq(Hm.Home.cmp(F.H(z), j)) == False{} : Bool}:
  %Equal.sym(Nt.Home, F.H(z), i, e) : {Cmp.is_eq(Hm.Home.cmp(_, j)) == False{} : Bool}
  Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Hm.Home.cmp(i, j), LT{}, h)

def low.none(rest: G.Reg(Ob.Obj), +i: Nt.Home, +o: Ob.Obj, +z: Lk.Func, +e: {F.H(z) == i : Nt.Home}, l: S.All(Nb.Part, rest, p => {G.cmp(Ob.Obj, Pt.Part{i, o}, p) == LT{} : Cmp})) -> None(rest, z):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+j, _}, +more}:
      (h, k) = l
      (home.lt(i, j, z, e, h), low.none(more, i, o, z, e, k))

def nth.some(m: Maybe<&2, Ob.Body>, +o: Ob.Obj, +h: Nt.Home, +u: Nat, +b: Ob.Body, +f: Lk.Func, +rest: G.Reg(Ob.Obj), em: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == m : Maybe<&2, Ob.Body>}, e: {E.Its(h, u, List.get(&2, Ob.Body, Lk.Obj.bodies(o), u)) == Some{f} : E.One()},
  z: {Of(Funcs(rest), F.Fn(h, u, b)) == 0n : Nat}) -> {Of(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}:
  match m:
    case Some{+b0}:
      Equal.trans(Nat, Of(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), F.Fn(h, u, b)), 1n+Of(Funcs(rest), F.Fn(h, u, b)), 1n, of.nth(Lk.Obj.bodies(o), u, h, 0n, Funcs(rest), b, b0, em), Equal.cong(Nat, Nat, n => 1n+n, Of(Funcs(rest), F.Fn(h, u, b)), 0n, z))
    case None{}:
      K.none.some(Lk.Func, {Of(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}, f, (%em : {E.Its(h, u, _) == Some{f} : E.One()}; e))

def once.if(c: Cmp, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +b: Ob.Body, +f: Lk.Func, +ec: {Hm.Home.cmp(h, i) == c : Cmp}, l: S.All(Nb.Part, rest, p => {G.cmp(Ob.Obj, Pt.Part{i, o}, p) == LT{} : Cmp}),
  e: {E.Of(G.Its(Ob.Obj, Lb.Sorted.find.if(Nb.Part, c, Pt.Part{i, o}, x => G.Find(Ob.Obj, rest, h))), h, u) == Some{f} : E.One()}, ih: {St.Fun(rest, h, u) == Some{f} : E.One()} -> {Of(Funcs(rest), F.Fn(h, u, b)) == 1n : Nat}) ->
  {Of(F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}:
  match c:
    case LT{}:
      K.none.some(Lk.Func, {Of(F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}, f, e)
    case EQ{}:
      +hi = O.home.eq(h, i, ec)
      %hi : {Of(F.Fns.of(Lk.Obj.bodies(o), _, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}
      nth.some(List.get(&2, Ob.Body, Lk.Obj.bodies(o), u), o, h, u, b, f, rest, {==}, e, of.none(rest, F.Fn(h, u, b), low.none(rest, i, o, F.Fn(h, u, b), hi, l)))
    case GT{}:
      Equal.trans(Nat, Of(F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), F.Fn(h, u, b)), Of(Funcs(rest), F.Fn(h, u, b)), 1n,
        of.home(Lk.Obj.bodies(o), i, 0n, Funcs(rest), F.Fn(h, u, b), Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Hm.Home.cmp(h, i), GT{}, ec)), ih(e))

# FACT: a function of the homes is there once
def once(gs: G.Reg(Ob.Obj), +h: Nt.Home, +u: Nat, +b: Ob.Body, +f: Lk.Func, gi: G.Is(Ob.Obj, gs), e: {St.Fun(gs, h, u) == Some{f} : E.One()}) -> {Of(Funcs(gs), F.Fn(h, u, b)) == 1n : Nat}:
  match gs:
    case Nil{}:
      K.none.some(Lk.Func, {0n == 1n : Nat}, f, e)
    case Con{Pt.Part{+i, +o}, +rest}:
      (lo, +ir) = gi
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), funcs.is(i, o, Funcs(rest))) : {Of(_, F.Fn(h, u, b)) == 1n : Nat}
      once.if(Hm.Home.cmp(h, i), i, o, rest, h, u, b, f, {==}, G.lows(Ob.Obj, rest, Pt.Part{i, o}, lo, ir), e, q => once(rest, h, u, b, f, ir, q))

def once.now(+g: G.Reg(Ob.Obj), +z: Lk.Func, +gi: G.Is(Ob.Obj, g), +n: Pg.Now(g, z)) -> {Of(Funcs(g), z) == 1n : Nat}:
  %Equal.sym(Lk.Func, z, F.Fn(F.H(z), F.U(z), F.B(z)), F.own.eq(z, Pg.now.own(z, g, n))) : {Of(Funcs(g), _) == 1n : Nat}
  once(g, F.H(z), F.U(z), F.B(z), z, gi, Pg.now.is(z, g, n))

# all of them are functions of the homes g. pre: the bodies before bs
def fns.now(bs: List<&2, Ob.Body>, +pre: List<&2, Ob.Body>, +h: Nt.Home, +o: Ob.Obj, +g: G.Reg(Ob.Obj), +r: Fns(), +eg: {G.Get(Ob.Obj, g, h) == Some{o} : Maybe<&2, Ob.Obj>}, +eb: {Pg.Back(pre, bs) == Lk.Obj.bodies(o) : List<&2, Ob.Body>}, hr: S.All(Lk.Func, r, z => Pg.Now(g, z))) ->
  S.All(Lk.Func, F.Fns.of(bs, h, List.length(&2, Ob.Body, pre), r), z => Pg.Now(g, z)):
  match bs:
    case Nil{}:
      hr
    case Con{+b, +rest}:
      +n = List.length(&2, Ob.Body, pre)
      (Pg.now.of(F.Fn(h, n, b), g,
          (%Equal.sym(Maybe<&2, Ob.Obj>, G.Get(Ob.Obj, g, h), Some{o}, eg) : {E.Of(_, h, n) == Some{F.Fn(h, n, b)} : E.One()};
           (%eb : {E.Its(h, n, List.get(&2, Ob.Body, _, n)) == Some{F.Fn(h, n, b)} : E.One()};
            Equal.cong(Maybe<&2, Ob.Body>, E.One(), m => E.Its(h, n, m), List.get(&2, Ob.Body, Pg.Back(pre, Con{b, rest}), n), Some{b},
              (%K.add.zero(n) : {List.get(&2, Ob.Body, Pg.Back(pre, Con{b, rest}), _) == Some{b} : Maybe<&2, Ob.Body>}; Pg.back.get(pre, Con{b, rest}, 0n)))))),
        fns.now(rest, Con{b, pre}, h, o, g, r, eg, eb, hr))

def funcs.now(gs: G.Reg(Ob.Obj), +g: G.Reg(Ob.Obj), h: S.All(Nb.Part, gs, p => G.Has(Ob.Obj, g, p))) -> S.All(Lk.Func, Funcs(gs), z => Pg.Now(g, z)):
  match gs:
    case Nil{}:
      Unit{}
    case Con{Pt.Part{+i, +o}, +rest}:
      (hp, hr) = h
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), funcs.is(i, o, Funcs(rest))) : S.All(Lk.Func, _, z => Pg.Now(g, z))
      fns.now(Lk.Obj.bodies(o), Nil{}, i, o, g, Funcs(rest), G.has.get(Ob.Obj, g, i, o, hp), {==}, funcs.now(rest, g, hr))

# FACT: the functions of the homes are functions of the homes
def all.now(+g: G.Reg(Ob.Obj), gi: G.Is(Ob.Obj, g)) -> S.All(Lk.Func, Funcs(g), z => Pg.Now(g, z)):
  funcs.now(g, g, G.self.all(Ob.Obj, g, gi))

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
      Equal.trans(Nat, C.Hit(Is(z, x), Of(Ti.Then(rest, ys), z)), C.Hit(Is(z, x), Nat.add(Of(rest, z), Of(ys, z))), Nat.add(C.Hit(Is(z, x), Of(rest, z)), Of(ys, z)),
        Equal.cong(Nat, Nat, n => C.Hit(Is(z, x), n), Of(Ti.Then(rest, ys), z), Nat.add(Of(rest, z), Of(ys, z)), then.of(rest, ys, z)),
        Equal.sym(Nat, Nat.add(C.Hit(Is(z, x), Of(rest, z)), Of(ys, z)), C.Hit(Is(z, x), Nat.add(Of(rest, z), Of(ys, z))), C.hit.add(Is(z, x), Of(rest, z), Of(ys, z))))

def then.sum(+xs: Fns(), +ys: Fns(), +z: Lk.Func, +m: Nat, +n: Nat, h: {Of(xs, z) == m : Nat}, g: {Of(ys, z) == n : Nat}) -> {Of(Ti.Then(xs, ys), z) == Nat.add(m, n) : Nat}:
  %h : {Of(Ti.Then(xs, ys), z) == Nat.add(_, n) : Nat}
  %g : {Of(Ti.Then(xs, ys), z) == Nat.add(Of(xs, z), _) : Nat}
  then.of(xs, ys, z)

def flat.now(d: Nat, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +t: Lk.Pages, s: St.Sound(d, deep, g, b, a, t)) -> S.All(Lk.Func, Ti.Flat(d, t), z => Pg.Now(g, z)):
  match d:
    case 0n:
      (_, h) = s
      Pg.its.now(Lk.Pages.funcs(t), deep, g, b, a, h)
    case 1n++e:
      (l, h) = s
      then.all(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z => Pg.Now(g, z), flat.now(e, deep, g, b, a, Lk.Pages.lo(t), l), flat.now(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), h))

def its.page(-deep: Nat, -g: G.Reg(Ob.Obj), -b: U32, -a: Nat, -f: Lk.Func, h: St.Its(deep, g, b, a, f)) -> {St.Page.of(deep, b, f) == a : Nat}:
  (_, k) = h
  (e, _) = k
  e

# z has another page
def page.no(fs: Fns(), +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +z: Lk.Func, h: S.All(Lk.Func, fs, f => St.Its(deep, g, b, a, f)), +ne: {Nat.is_eq(Zp(deep, b, z), a) == False{} : Bool}) -> {Of(fs, z) == 0n : Nat}:
  match fs:
    case Nil{}:
      {==}
    case Con{+f, +rest}:
      (hf, hr) = h
      +ef = its.page(deep, g, b, a, f, hf)
      Equal.trans(Nat, Of(Con{f, rest}, z), Of(rest, z), 0n, of.skip(z, f, rest, E.not.by(Is(z, f), e =>
          (%K.eq.refl(a) : {_ == False{} : Bool};
           (%Equal.trans(Nat, Zp(deep, b, z), St.Page.of(deep, b, f), a, Pg.page.eq(deep, b, z, f, Wo.is_eq.cmp(Lk.Func.cmp(z, f), e)), ef) : {Nat.is_eq(_, a) == False{} : Bool}; ne) : {True{} == False{} : Bool}))), page.no(rest, deep, g, b, a, z, hr, ne))

# the page of z is before a
def below(d: Nat, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +t: Lk.Pages, +z: Lk.Func, +h: {Nat.is_lt(Zp(deep, b, z), a) == True{} : Bool}, s: St.Sound(d, deep, g, b, a, t)) -> {Of(Ti.Flat(d, t), z) == 0n : Nat}:
  match d:
    case 0n:
      (_, i) = s
      page.no(Lk.Pages.funcs(t), deep, g, b, a, z, i, K.lt.ne(Zp(deep, b, z), a, h))
    case 1n++e:
      (l, r) = s
      then.sum(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z, 0n, 0n, below(e, deep, g, b, a, Lk.Pages.lo(t), z, h, l),
        below(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), z, K.lt.le.lt(Zp(deep, b, z), a, Nat.add(a, R.Two(e)), h, K.le.add(a, R.Two(e))), r))

def after.no(+a: Nat, +p: Nat, h: {Nat.is_le(Nat.add(a, 1n), p) == True{} : Bool}) -> {Nat.is_eq(p, a) == False{} : Bool}:
  E.not.by(Nat.is_eq(p, a), e => Equal.trans(Bool, True{}, Nat.is_le(1n+a, a), False{}, (%K.eq.nat(p, a, e) : {True{} == Nat.is_le(1n+a, _) : Bool};
    Equal.sym(Bool, Nat.is_le(1n+a, p), True{}, (%K.add.comm(a, 1n) : {Nat.is_le(_, p) == True{} : Bool}; h))), T.succ.not(a)))

# it is after the last one
def above(d: Nat, +deep: Nat, -g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +t: Lk.Pages, +z: Lk.Func, +h: {Nat.is_le(Nat.add(a, R.Two(d)), Zp(deep, b, z)) == True{} : Bool}, s: St.Sound(d, deep, g, b, a, t)) -> {Of(Ti.Flat(d, t), z) == 0n : Nat}:
  match d:
    case 0n:
      (_, i) = s
      page.no(Lk.Pages.funcs(t), deep, g, b, a, z, i, after.no(a, Zp(deep, b, z), h))
    case 1n++e:
      (l, r) = s
      +x = R.Two(e)
      +k = {(%R.two.step(e) : {Nat.is_le(Nat.add(a, _), Zp(deep, b, z)) == True{} : Bool}; h) : {Nat.is_le(Nat.add(a, Nat.add(x, x)), Zp(deep, b, z)) == True{} : Bool}}
      then.sum(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z, 0n, 0n,
        above(e, deep, g, b, a, Lk.Pages.lo(t), z, K.le.trans(Nat.add(a, x), Nat.add(a, Nat.add(x, x)), Zp(deep, b, z), K.le.mono(a, x, Nat.add(x, x), K.le.add(x, x)), k), l),
        above(e, deep, g, b, Nat.add(a, x), Lk.Pages.hi(t), z, (%Equal.sym(Nat, Nat.add(Nat.add(a, x), x), Nat.add(a, Nat.add(x, x)), K.add.assoc(a, x, x)) : {Nat.is_le(_, Zp(deep, b, z)) == True{} : Bool}; k), r))

# the page of z is there, at the place q
def one.if(c: Bool, +e: Nat, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +t: Lk.Pages, +q: Nat, +z: Lk.Func, +hd: {Nat.is_le(1n+e, Nu.n32()) == True{} : Bool}, +ec: {Nat.is_lt(q, Lk.Pages.half(e)) == c : Bool}, +ep: {Zp(deep, b, z) == Nat.add(a, q) : Nat},
  s: St.Sound(1n+e, deep, g, b, a, t), o: {Of(Lk.Pages.funcs(Bool.pick(Lk.Pages, c, R.Leaf(e, Lk.Pages.lo(t), q), R.Leaf(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e))))), z) == 1n : Nat},
  il: {c == True{} : Bool} -> {Of(R.Fs(e, Lk.Pages.lo(t), q), z) == 1n : Nat} -> St.Sound(e, deep, g, b, a, Lk.Pages.lo(t)) -> {Of(Ti.Flat(e, Lk.Pages.lo(t)), z) == 1n : Nat},
  ih: {c == False{} : Bool} -> {Of(R.Fs(e, Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e))), z) == 1n : Nat} -> St.Sound(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t)) -> {Of(Ti.Flat(e, Lk.Pages.hi(t)), z) == 1n : Nat}) ->
  {Of(Ti.Flat(1n+e, t), z) == 1n : Nat}:
  match c:
    case True{}:
      (l, r) = s
      then.sum(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z, 1n, 0n, il({==}, o, l),
        below(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), z, (%Equal.sym(Nat, Zp(deep, b, z), Nat.add(a, q), ep) : {Nat.is_lt(_, Nat.add(a, R.Two(e))) == True{} : Bool};
          (%Equal.sym(Cmp, Nat.cmp(Nat.add(a, q), Nat.add(a, R.Two(e))), Nat.cmp(q, R.Two(e)), T.cmp.add(a, q, R.Two(e))) : {Cmp.is_lt(_) == True{} : Bool}; (%R.half.two(e, hd) : {Nat.is_lt(q, _) == True{} : Bool}; ec))), r))
    case False{}:
      (l, r) = s
      then.sum(Ti.Flat(e, Lk.Pages.lo(t)), Ti.Flat(e, Lk.Pages.hi(t)), z, 0n, 1n,
        above(e, deep, g, b, a, Lk.Pages.lo(t), z, (%Equal.sym(Nat, Zp(deep, b, z), Nat.add(a, q), ep) : {Nat.is_le(Nat.add(a, R.Two(e)), _) == True{} : Bool};
          K.le.mono(a, R.Two(e), q, K.lt.not(q, R.Two(e), (%R.half.two(e, hd) : {Nat.is_lt(q, _) == False{} : Bool}; ec)))), l),
        ih({==}, o, r))

def one(d: Nat, +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +a: Nat, +t: Lk.Pages, +q: Nat, +z: Lk.Func, +hd: {Nat.is_le(d, Nu.n32()) == True{} : Bool}, +hq: {Nat.is_lt(q, R.Two(d)) == True{} : Bool}, +ep: {Zp(deep, b, z) == Nat.add(a, q) : Nat}, s: St.Sound(d, deep, g, b, a, t),
  o: {Of(R.Fs(d, t, q), z) == 1n : Nat}) -> {Of(Ti.Flat(d, t), z) == 1n : Nat}:
  match d:
    case 0n:
      o
    case 1n++e:
      +k = R.le.pred(e, Nu.n32(), hd)
      one.if(Nat.is_lt(q, Lk.Pages.half(e)), e, deep, g, b, a, t, q, z, hd, {==}, ep, s, o,
        c => p => l => one(e, deep, g, b, a, Lk.Pages.lo(t), q, z, k, (%R.half.two(e, hd) : {Nat.is_lt(q, _) == True{} : Bool}; c), ep, l, p),
        +c => p => r => one(e, deep, g, b, Nat.add(a, R.Two(e)), Lk.Pages.hi(t), Nat.sub(q, Lk.Pages.half(e)), z, k, R.rest.lt(e, q, hd, c, hq),
          Equal.trans(Nat, Zp(deep, b, z), Nat.add(a, q), Nat.add(Nat.add(a, R.Two(e)), Nat.sub(q, Lk.Pages.half(e))), ep, Equal.sym(Nat, Nat.add(Nat.add(a, R.Two(e)), Nat.sub(q, Lk.Pages.half(e))), Nat.add(a, q), V.pos.hi(e, a, q, hd, c))), r, p))

def there(-deep: Nat, -g: G.Reg(Ob.Obj), -b: U32, -p: Nat, +fs: Fns(), +z: Lk.Func, a: Pg.At0(deep, g, b, p, fs), h: S.Has(~Lk.Func, ~Lk.Func.cmp, fs, z)) -> {Of(fs, z) == 1n : Nat}:
  (i, _) = a
  Equal.trans(Nat, Of(fs, z), C.One(Lb.Sorted.find(~Lk.Func, ~Lk.Func.cmp, fs, z)), 1n, C.sorted.times(fs, z, i), Equal.cong(E.One(), Nat, m => C.One(m), Lb.Sorted.find(~Lk.Func, ~Lk.Func.cmp, fs, z), Some{z}, h))

# FACT: a function of the homes is once in the pages
def pages.once(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +w: Lk.Pages, +z: Lk.Func, +dp: Hs.Deep(deep), +s: St.Sound(deep, deep, g, b, 0n, w), hw: St.Whole(g, deep, b, w), n: Pg.Now(g, z)) -> {Of(Ti.Flat(deep, w), z) == 1n : Nat}:
  +p = Zp(deep, b, z)
  +hd = R.le.pred(deep, Nu.n32(), Hs.deep.few(deep, dp))
  +hp = Hs.page.small(deep, Lk.Func.x(z), b, dp)
  one(deep, deep, g, b, 0n, w, p, z, hd, hp, {==}, s,
    there(deep, g, b, p, R.Fs(deep, w, p), z, Pg.sound.at(deep, deep, g, b, 0n, w, p, hd, hp, s), Pg.each(g, F.H(z), F.U(z), z, f => Pg.In0(deep, b, w, f), Pg.whole.each(g, deep, b, w, hw), Pg.now.is(z, g, n))))

def once.both(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +w: Lk.Pages, +z: Lk.Func, +gi: G.Is(Ob.Obj, g), +dp: Hs.Deep(deep), +s: St.Sound(deep, deep, g, b, 0n, w), hw: St.Whole(g, deep, b, w), +n: Pg.Now(g, z)) -> {Of(Ti.Flat(deep, w), z) == Of(Funcs(g), z) : Nat}:
  Equal.trans(Nat, Of(Ti.Flat(deep, w), z), 1n, Of(Funcs(g), z), pages.once(deep, g, b, w, z, dp, s, hw, n), Equal.sym(Nat, Of(Funcs(g), z), 1n, once.now(g, z, gi, n)))

def once.all(zs: Fns(), +deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +w: Lk.Pages, +gi: G.Is(Ob.Obj, g), +dp: Hs.Deep(deep), +s: St.Sound(deep, deep, g, b, 0n, w), +hw: St.Whole(g, deep, b, w), h: S.All(Lk.Func, zs, z => Pg.Now(g, z))) -> Same(Ti.Flat(deep, w), Funcs(g), zs):
  match zs:
    case Nil{}:
      Unit{}
    case Con{+z, +rest}:
      (hz, hr) = h
      (once.both(deep, g, b, w, z, gi, dp, s, hw, hz), once.all(rest, deep, g, b, w, gi, dp, s, hw, hr))

# FACT: the pages have as many functions as the homes
def count(+deep: Nat, +g: G.Reg(Ob.Obj), +b: U32, +w: Lk.Pages, +gi: G.Is(Ob.Obj, g), +dp: Hs.Deep(deep), +s: St.Sound(deep, deep, g, b, 0n, w), +hw: St.Whole(g, deep, b, w)) -> {Len(Ti.Flat(deep, w)) == St.Count(g) : Nat}:
  Equal.trans(Nat, Len(Ti.Flat(deep, w)), Len(Funcs(g)), St.Count(g),
    perm(Ti.Flat(deep, w), Funcs(g), once.all(Ti.Flat(deep, w), deep, g, b, w, gi, dp, s, hw, flat.now(deep, deep, g, b, 0n, w, s)), once.all(Funcs(g), deep, g, b, w, gi, dp, s, hw, all.now(g, gi))), funcs.len(g))
