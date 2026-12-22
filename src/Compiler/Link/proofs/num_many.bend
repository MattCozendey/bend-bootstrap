# Link: how many functions there are
# ==================================
#
# Each function of the homes is once in the pages, and nothing else is there. So the pages
# have as many functions as the homes. Two lists that have each function equally often are
# of one length (perm).

import Base
import ../../Native/impl.bend as Nt
import ../../Object/impl.bend as Ob
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ./num_order.bend as O
import ./num_nat.bend as T
import ./num_sorted.bend as S
import ./num_tree.bend as R
import ./num_func.bend as F
import ./num_reg.bend as G
import ./num_edit.bend as E
import ./num_state.bend as St
import ./num_cells.bend as C
import ./num_hash.bend as Hs
import ./num_moves.bend as M
import ./num_pages.bend as Pg
import ./num_tiles.bend as Ti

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
      %F.same(x, y, z, E.is.eq(Lk.Func.cmp(x, y), eb)) : {C.Hit(Cmp.is_eq(_), Of(rest, z)) == C.Hit(Is(z, x), Of(rest, z)) : Nat}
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
def Funcs(gs: G.Reg()) -> Fns():
  match gs:
    case Nil{}:
      Nil{}
    case Con{Nb.Part{h, o}, rest}:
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
def funcs.len(gs: G.Reg()) -> {Len(Funcs(gs)) == St.Count(gs) : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{Nb.Part{+h, +o}, +rest}:
      %Equal.sym(Fns(), Lk.Maybe.funcs(h, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), funcs.is(h, o, Funcs(rest))) : {Len(_) == Nat.add(Lk.Obj.count(o), St.Count(rest)) : Nat}
      Equal.trans(Nat, Len(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest))), Nat.add(List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Len(Funcs(rest))), Nat.add(Lk.Obj.count(o), St.Count(rest)), fns.len(Lk.Obj.bodies(o), h, 0n, Funcs(rest)),
        (%funcs.len(rest) : {Nat.add(List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Len(Funcs(rest))) == Nat.add(Lk.Obj.count(o), _) : Nat};
         Equal.cong(Nat, Nat, n => Nat.add(n, Len(Funcs(rest))), List.length(&2, Ob.Body, Lk.Obj.bodies(o)), Lk.Obj.count(o), E.count.len(o))))

def of.skip(+z: Lk.Func, +f: Lk.Func, +r: Fns(), h: {Is(z, f) == False{} : Bool}) -> {Of(Con{f, r}, z) == Of(r, z) : Nat}:
  %Equal.sym(Bool, Is(z, f), False{}, h) : {C.Hit(_, Of(r, z)) == Of(r, z) : Nat}
  {==}

# those of another home
def of.home(bs: List<&2, Ob.Body>, +h: Nt.Home, +n: Nat, +r: Fns(), +z: Lk.Func, +e: {Cmp.is_eq(Lk.Home.cmp(F.H(z), h)) == False{} : Bool}) -> {Of(F.Fns.of(bs, h, n, r), z) == Of(r, z) : Nat}:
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
      Equal.cong(Nat, Nat, m => 1n+m, Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, n, c)), Of(r, F.Fn(h, n, c)), of.late(rest, h, 1n+n, r, F.Fn(h, n, c), E.lt.self(n)))
    case Con{+b, +rest} 1n++j:
      +u = Nat.add(n, 1n+j)
      Equal.trans(Nat, Of(Con{F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r)}, F.Fn(h, u, c)), Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, u, c)), 1n+Of(r, F.Fn(h, u, c)), of.skip(F.Fn(h, u, c), F.Fn(h, n, b), F.Fns.of(rest, h, 1n+n, r), E.ne.u(F.Fn(h, u, c), F.Fn(h, n, b), E.add.ne(n, j))),
        (%Equal.sym(Nat, Nat.add(n, 1n+j), Nat.add(1n+n, j), K.add.succ(n, j)) : {Of(F.Fns.of(rest, h, 1n+n, r), F.Fn(h, _, c)) == 1n+Of(r, F.Fn(h, _, c)) : Nat};
         of.nth(rest, j, h, 1n+n, r, c, b0, e)))

# z has another home than all of gs
def None(gs: G.Reg(), +z: Lk.Func) -> Data:
  match gs:
    case Nil{}:
      Unit
    case Con{Nb.Part{h, _}, rest}:
      K.P2({Cmp.is_eq(Lk.Home.cmp(F.H(z), h)) == False{} : Bool}, None(rest, z))

def of.none(gs: G.Reg(), +z: Lk.Func, h: None(gs, z)) -> {Of(Funcs(gs), z) == 0n : Nat}:
  match gs:
    case Nil{}:
      {==}
    case Con{Nb.Part{+i, +o}, +rest}:
      (e, k) = h
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), funcs.is(i, o, Funcs(rest))) : {Of(_, z) == 0n : Nat}
      Equal.trans(Nat, Of(F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), z), Of(Funcs(rest), z), 0n, of.home(Lk.Obj.bodies(o), i, 0n, Funcs(rest), z, e), of.none(rest, z, k))

def home.lt(+i: Nt.Home, +j: Nt.Home, +z: Lk.Func, e: {F.H(z) == i : Nt.Home}, h: {Lk.Home.cmp(i, j) == LT{} : Cmp}) -> {Cmp.is_eq(Lk.Home.cmp(F.H(z), j)) == False{} : Bool}:
  %Equal.sym(Nt.Home, F.H(z), i, e) : {Cmp.is_eq(Lk.Home.cmp(_, j)) == False{} : Bool}
  Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Lk.Home.cmp(i, j), LT{}, h)

def low.none(rest: G.Reg(), +i: Nt.Home, +o: Ob.Obj, +z: Lk.Func, +e: {F.H(z) == i : Nt.Home}, l: S.All(Nb.Part, rest, p => {G.cmp(Nb.Part{i, o}, p) == LT{} : Cmp})) -> None(rest, z):
  match rest:
    case Nil{}:
      Unit{}
    case Con{Nb.Part{+j, _}, +more}:
      (h, k) = l
      (home.lt(i, j, z, e, h), low.none(more, i, o, z, e, k))

def nth.some(m: Maybe<&2, Ob.Body>, +o: Ob.Obj, +h: Nt.Home, +u: Nat, +b: Ob.Body, +f: Lk.Func, +rest: G.Reg(), em: {List.get(&2, Ob.Body, Lk.Obj.bodies(o), u) == m : Maybe<&2, Ob.Body>}, e: {E.Its(h, u, List.get(&2, Ob.Body, Lk.Obj.bodies(o), u)) == Some{f} : E.One()},
  z: {Of(Funcs(rest), F.Fn(h, u, b)) == 0n : Nat}) -> {Of(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}:
  match m:
    case Some{+b0}:
      Equal.trans(Nat, Of(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), F.Fn(h, u, b)), 1n+Of(Funcs(rest), F.Fn(h, u, b)), 1n, of.nth(Lk.Obj.bodies(o), u, h, 0n, Funcs(rest), b, b0, em), Equal.cong(Nat, Nat, n => 1n+n, Of(Funcs(rest), F.Fn(h, u, b)), 0n, z))
    case None{}:
      K.none.some(Lk.Func, {Of(F.Fns.of(Lk.Obj.bodies(o), h, 0n, Funcs(rest)), F.Fn(h, u, b)) == 1n : Nat}, f, (%em : {E.Its(h, u, _) == Some{f} : E.One()}; e))

def once.if(c: Cmp, +i: Nt.Home, +o: Ob.Obj, +rest: G.Reg(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +f: Lk.Func, +ec: {Lk.Home.cmp(h, i) == c : Cmp}, l: S.All(Nb.Part, rest, p => {G.cmp(Nb.Part{i, o}, p) == LT{} : Cmp}),
  e: {E.Of(G.Its(Lk.Sorted.find.if(Nb.Part, c, Nb.Part{i, o}, x => Lk.Sorted.find(~Nb.Part, ~G.cmp, rest, G.Key(h)))), h, u) == Some{f} : E.One()}, ih: {St.Fun(rest, h, u) == Some{f} : E.One()} -> {Of(Funcs(rest), F.Fn(h, u, b)) == 1n : Nat}) ->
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
        of.home(Lk.Obj.bodies(o), i, 0n, Funcs(rest), F.Fn(h, u, b), Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), Lk.Home.cmp(h, i), GT{}, ec)), ih(e))

# FACT: a function of the homes is there once
def once(gs: G.Reg(), +h: Nt.Home, +u: Nat, +b: Ob.Body, +f: Lk.Func, gi: G.Is(gs), e: {St.Fun(gs, h, u) == Some{f} : E.One()}) -> {Of(Funcs(gs), F.Fn(h, u, b)) == 1n : Nat}:
  match gs:
    case Nil{}:
      K.none.some(Lk.Func, {0n == 1n : Nat}, f, e)
    case Con{Nb.Part{+i, +o}, +rest}:
      (lo, +ir) = gi
      %Equal.sym(Fns(), Lk.Maybe.funcs(i, Some{o}, Funcs(rest)), F.Fns.of(Lk.Obj.bodies(o), i, 0n, Funcs(rest)), funcs.is(i, o, Funcs(rest))) : {Of(_, F.Fn(h, u, b)) == 1n : Nat}
      once.if(Lk.Home.cmp(h, i), i, o, rest, h, u, b, f, {==}, S.lows(~Nb.Part, ~G.cmp, ~G.trans, rest, Nb.Part{i, o}, lo, ir), e, q => once(rest, h, u, b, f, ir, q))

def once.now(+g: G.Reg(), +z: Lk.Func, +gi: G.Is(g), +n: Pg.Now(g, z)) -> {Of(Funcs(g), z) == 1n : Nat}:
  %Equal.sym(Lk.Func, z, F.Fn(F.H(z), F.U(z), F.B(z)), F.own.eq(z, Pg.now.own(z, g, n))) : {Of(Funcs(g), _) == 1n : Nat}
  once(g, F.H(z), F.U(z), F.B(z), z, gi, Pg.now.is(z, g, n))
