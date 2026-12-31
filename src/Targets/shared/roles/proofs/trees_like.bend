# The value that a block has, and those that its word stands for
# ==============================================================
#
# The writer of a block refuses functions and thunks (../block.bend). Without them only a list of one value has the tree of another value,
# as Level.is_like of ../../../Pair/role.bend says it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../names.bend as Nm
import ./block_spec.bend as S
import ./trees_one.bend as O
import ./trees_held.bend as H

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# v has no function and no thunk
def Val.is_own(v: Fl.Val) -> Bool:
  match v:
    case Fl.Val.ctor{_, vs}:
      Val.is_own(vs)
    case Fl.Val.tup{_, a, b}:
      Val.is_own(a) && Val.is_own(b)
    case Fl.Val.con{a, b}:
      Val.is_own(a) && Val.is_own(b)
    case Fl.Val.fun{_, _}:
      False{}
    case Fl.Val.exp{_, _}:
      False{}
    case _:
      True{}

def both(a: Bool, -b: Bool, h: Yes(a), g: Yes(b)) -> Yes(a && b):
  K.and.i(a, b, h, g)

# LAW: a value that goes over is one
def goes.own(v: Fl.Val, +ks: List<&2, Nm.Name()>, h: Yes(S.Val.goes(v, ks))) -> Yes(Val.is_own(v)):
  match v h:
    case Fl.Val.ctor{+k, +vs} e:
      goes.own(vs, ks, K.and.r(S.Names.has(ks, k), S.Val.goes(vs, ks), e))
    case Fl.Val.tup{_, +a, +b} +e:
      both(Val.is_own(a), Val.is_own(b), goes.own(a, ks, K.and.l(S.Val.goes(a, ks), S.Val.goes(b, ks), e)), goes.own(b, ks, K.and.r(S.Val.goes(a, ks), S.Val.goes(b, ks), e)))
    case Fl.Val.con{+a, +b} +e:
      both(Val.is_own(a), Val.is_own(b), goes.own(a, ks, K.and.l(S.Val.goes(a, ks), S.Val.goes(b, ks), e)), goes.own(b, ks, K.and.r(S.Val.goes(a, ks), S.Val.goes(b, ks), e)))
    case Fl.Val.fun{_, _} e:
      e
    case Fl.Val.exp{_, _} e:
      e
    case Fl.Val.nil{} _:
      {==}
    case Fl.Val.lab{+k} _:
      {==}
    case Fl.Val.rfl{} _:
      {==}
    case Fl.Val.opq{} _:
      {==}
    case Fl.Val.nat{+n} _:
      {==}
    case Fl.Val.u32{+w} _:
      {==}
    case Fl.Val.word{+n, +w} _:
      {==}
    case Fl.Val.odd{+k} _:
      {==}

# in: v is the list of the fields of a constructor. Else it is a term
def Good(+v: Fl.Val, in: Bool) -> Data:
  match in:
    case True{}:
      Yes(Re.Val.is_good(v, Re.Place.fields{}))
    case False{}:
      Yes(Fl.Val.is_term(v) && Re.Val.is_good(v, Re.Place.value{}))

def Full(+v: Fl.Val, in: Bool) -> Data:
  match in:
    case True{}:
      Yes(O.Val.is_list(v) && O.Val.is_full(v, True{}))
    case False{}:
      Yes(O.Val.is_full(v, False{}))

# a term and what comes after it
def good.con(+a: Fl.Val, +b: Fl.Val, +p: Re.Place, +e: Yes(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, p))) -> Gc.And(Good(a, False{}), Yes(Re.Val.is_good(b, p))):
  (K.and.l(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, p), e), K.and.r(Fl.Val.is_term(a) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, p), e))

def own.con(+a: Fl.Val, +b: Fl.Val, g: Gc.And(Good(a, False{}), Yes(Re.Val.is_good(b, Re.Place.fields{}))), f1: @+x: Good(a, False{}) -> Full(a, False{}), f2: @+x: Good(b, True{}) -> Full(b, True{})) -> Full(Fl.Val.con{a, b}, True{}):
  (+g1, +g2) = g
  both(O.Val.is_full(a, False{}), O.Val.is_full(b, True{}), f1(g1), K.and.r(O.Val.is_list(b), O.Val.is_full(b, True{}), f2(g2)))

def own.tup(+a: Fl.Val, +b: Fl.Val, +e: Yes(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{})), f1: @+x: Good(a, False{}) -> Full(a, False{}), f2: @+x: Good(b, False{}) -> Full(b, False{})) -> Yes(O.Val.is_full(a, False{}) && O.Val.is_full(b, False{})):
  +r = {K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e) : Yes(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}))}
  +s = {K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), r) : Yes(Fl.Val.is_term(a) && Fl.Val.is_term(b))}
  both(O.Val.is_full(a, False{}), O.Val.is_full(b, False{}), f1(both(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a), Fl.Val.is_term(b), s), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), r))), f2(both(Fl.Val.is_term(b), Re.Val.is_good(b, Re.Place.value{}), K.and.r(Fl.Val.is_term(a), Fl.Val.is_term(b), s), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e))))

# LAW: such a value has no list of one value
def own.full(v: Fl.Val, in: Bool, g: Good(v, in), h: Yes(Val.is_own(v))) -> Full(v, in):
  match v in g h:
    case Fl.Val.con{+a, +b} True{} e +i:
      own.con(a, b, good.con(a, b, Re.Place.fields{}, e), +g1 => own.full(a, False{}, g1, K.and.l(Val.is_own(a), Val.is_own(b), i)), +g2 => own.full(b, True{}, g2, K.and.r(Val.is_own(a), Val.is_own(b), i)))
    case Fl.Val.con{+a, +b} False{} e _:
      K.ff(Full(Fl.Val.con{a, b}, False{}), e)
    case Fl.Val.nil{} True{} _ _:
      {==}
    case Fl.Val.nil{} False{} _ _:
      {==}
    case Fl.Val.tup{+q, +a, +b} False{} +e +i:
      own.tup(a, b, e, +g1 => own.full(a, False{}, g1, K.and.l(Val.is_own(a), Val.is_own(b), i)), +g2 => own.full(b, False{}, g2, K.and.r(Val.is_own(a), Val.is_own(b), i)))
    case Fl.Val.ctor{+k, +vs} False{} e i:
      own.full(vs, True{}, K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), e), i)
    case Fl.Val.fun{+f, +vs} False{} _ i:
      K.ff(Full(Fl.Val.fun{f, vs}, False{}), i)
    case Fl.Val.exp{+f, +vs} False{} _ i:
      K.ff(Full(Fl.Val.exp{f, vs}, False{}), i)
    case Fl.Val.lab{+k} True{} e _:
      K.ff(Full(Fl.Val.lab{k}, True{}), e)
    case Fl.Val.rfl{} True{} e _:
      K.ff(Full(Fl.Val.rfl{}, True{}), e)
    case Fl.Val.opq{} True{} e _:
      K.ff(Full(Fl.Val.opq{}, True{}), e)
    case Fl.Val.nat{+n} True{} e _:
      K.ff(Full(Fl.Val.nat{n}, True{}), e)
    case Fl.Val.u32{+w} True{} e _:
      K.ff(Full(Fl.Val.u32{w}, True{}), e)
    case Fl.Val.word{+n, +w} True{} e _:
      K.ff(Full(Fl.Val.word{n, w}, True{}), e)
    case Fl.Val.odd{+k} True{} e _:
      K.ff(Full(Fl.Val.odd{k}, True{}), e)
    case Fl.Val.tup{+q, +c, +d} True{} e _:
      K.ff(Full(Fl.Val.tup{q, c, d}, True{}), e)
    case Fl.Val.ctor{+l, +c} True{} e _:
      K.ff(Full(Fl.Val.ctor{l, c}, True{}), e)
    case Fl.Val.fun{+f, +c} True{} e _:
      K.ff(Full(Fl.Val.fun{f, c}, True{}), e)
    case Fl.Val.exp{+f, +c} True{} e _:
      K.ff(Full(Fl.Val.exp{f, c}, True{}), e)
    case Fl.Val.lab{+k} False{} _ _:
      {==}
    case Fl.Val.rfl{} False{} _ _:
      {==}
    case Fl.Val.opq{} False{} _ _:
      {==}
    case Fl.Val.nat{+n} False{} _ _:
      {==}
    case Fl.Val.u32{+w} False{} _ _:
      {==}
    case Fl.Val.word{+n, +w} False{} _ _:
      {==}
    case Fl.Val.odd{+k} False{} _ _:
      {==}

# The other value
# ---------------

# v is good in a place of any kind but that of what a code captured
def Fits(v: Fl.Val, in: Bool) -> Data:
  match in:
    case True{}:
      Yes(Re.Val.is_good(v, Re.Place.fields{}))
    case False{}:
      Yes(Re.Val.is_good(v, Re.Place.value{}))

def fits.con(+a: Fl.Val, +b: Fl.Val, +p: Re.Place, g: Gc.And(Good(a, False{}), Yes(Re.Val.is_good(b, p)))) -> Gc.And(Fits(a, False{}), Yes(Re.Val.is_good(b, p))):
  (x, y) = g
  (K.and.r(Fl.Val.is_term(a), Re.Val.is_good(a, Re.Place.value{}), x), y)

def norm.con(+a: Fl.Val, +b: Fl.Val, +p: Re.Place, +x: Fl.Val, +y: Fl.Val, +i: Yes(Val.is_own(x) && Val.is_own(y)), g: Gc.And(Fits(a, False{}), Yes(Re.Val.is_good(b, p))),
  f1: Fits(a, False{}) -> Yes(Val.is_own(x)) -> Yes(Val.is_own(a)), f2: Yes(Re.Val.is_good(b, p)) -> Yes(Val.is_own(y)) -> Yes(Val.is_own(b))) -> Yes(Val.is_own(a) && Val.is_own(b)):
  (g1, g2) = g
  both(Val.is_own(a), Val.is_own(b), f1(g1, K.and.l(Val.is_own(x), Val.is_own(y), i)), f2(g2, K.and.r(Val.is_own(x), Val.is_own(y), i)))

def norm.list(+a: Fl.Val, b: Fl.Val, +x: Fl.Val, +y: Fl.Val, i: Yes(Val.is_own(O.List.norm(b, x, y))), g: Gc.And(Fits(a, False{}), Yes(Re.Val.is_good(b, Re.Place.value{}))),
  f1: Fits(a, False{}) -> Yes(Val.is_own(x)) -> Yes(Val.is_own(a)), f2: Yes(Re.Val.is_good(b, Re.Place.value{})) -> Yes(Val.is_own(y)) -> Yes(Val.is_own(b))) -> Yes(Val.is_own(a) && Val.is_own(b)):
  match b i g f2:
    case Fl.Val.nil{} i0 Tuple{g1, _} _:
      both(Val.is_own(a), True{}, f1(g1, i0), {==})
    case Fl.Val.lab{+k} i0 g0 h0:
      norm.con(a, Fl.Val.lab{k}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.rfl{} i0 g0 h0:
      norm.con(a, Fl.Val.rfl{}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.opq{} i0 g0 h0:
      norm.con(a, Fl.Val.opq{}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.nat{+n} i0 g0 h0:
      norm.con(a, Fl.Val.nat{n}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.u32{+w} i0 g0 h0:
      norm.con(a, Fl.Val.u32{w}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.word{+n, +w} i0 g0 h0:
      norm.con(a, Fl.Val.word{n, w}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.odd{+k} i0 g0 h0:
      norm.con(a, Fl.Val.odd{k}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.tup{+q, +c, +d} i0 g0 h0:
      norm.con(a, Fl.Val.tup{q, c, d}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.ctor{+l, +c} i0 g0 h0:
      norm.con(a, Fl.Val.ctor{l, c}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.fun{+f, +c} i0 g0 h0:
      norm.con(a, Fl.Val.fun{f, c}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.exp{+f, +c} i0 g0 h0:
      norm.con(a, Fl.Val.exp{f, c}, Re.Place.value{}, x, y, i0, g0, f1, h0)
    case Fl.Val.con{+c, +d} i0 g0 h0:
      norm.con(a, Fl.Val.con{c, d}, Re.Place.value{}, x, y, i0, g0, f1, h0)

def norm.held(vs: Fl.Val, +w: Fl.Val, g: Fits(vs, True{}), i: Yes(Val.is_own(O.Held.norm(Fl.Val.length(vs), w))), f: Fits(vs, True{}) -> Yes(Val.is_own(w)) -> Yes(Val.is_own(vs))) -> Yes(Val.is_own(vs)):
  match vs g i f:
    case Fl.Val.nil{} _ _ _:
      {==}
    case Fl.Val.con{_, _} g0 i0 f0:
      f0(g0, i0)
    case Fl.Val.lab{+k} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.lab{k})), e)
    case Fl.Val.rfl{} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.rfl{})), e)
    case Fl.Val.opq{} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.opq{})), e)
    case Fl.Val.nat{+n} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.nat{n})), e)
    case Fl.Val.u32{+w} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.u32{w})), e)
    case Fl.Val.word{+n, +w} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.word{n, w})), e)
    case Fl.Val.odd{+k} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.odd{k})), e)
    case Fl.Val.tup{+q, +c, +d} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.tup{q, c, d})), e)
    case Fl.Val.ctor{+l, +c} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.ctor{l, c})), e)
    case Fl.Val.fun{+f, +c} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.fun{f, c})), e)
    case Fl.Val.exp{+f, +c} e _ _:
      K.ff(Yes(Val.is_own(Fl.Val.exp{f, c})), e)

def fits.tup(+a: Fl.Val, +b: Fl.Val, +e: Yes(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}) && Re.Val.is_good(b, Re.Place.value{}))) -> Gc.And(Fits(a, False{}), Yes(Re.Val.is_good(b, Re.Place.value{}))):
  (K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b), Re.Val.is_good(a, Re.Place.value{}), K.and.l(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e)), K.and.r(Fl.Val.is_term(a) && Fl.Val.is_term(b) && Re.Val.is_good(a, Re.Place.value{}), Re.Val.is_good(b, Re.Place.value{}), e))

# LAW: a value whose tree has no function has none
def norm.own(u: Fl.Val, in: Bool, g: Fits(u, in), i: Yes(Val.is_own(O.Val.norm(u, in)))) -> Yes(Val.is_own(u)):
  match u in g i:
    case Fl.Val.con{+a, +b} True{} e j:
      norm.con(a, b, Re.Place.fields{}, O.Val.norm(a, False{}), O.Val.norm(b, True{}), j, fits.con(a, b, Re.Place.fields{}, good.con(a, b, Re.Place.fields{}, e)), g1 => i1 => norm.own(a, False{}, g1, i1), g2 => i2 => norm.own(b, True{}, g2, i2))
    case Fl.Val.con{+a, +b} False{} e j:
      norm.list(a, b, O.Val.norm(a, False{}), O.Val.norm(b, False{}), j, fits.con(a, b, Re.Place.value{}, good.con(a, b, Re.Place.value{}, e)), g1 => i1 => norm.own(a, False{}, g1, i1), g2 => i2 => norm.own(b, False{}, g2, i2))
    case Fl.Val.nil{} True{} _ _:
      {==}
    case Fl.Val.nil{} False{} _ _:
      {==}
    case Fl.Val.tup{_, +a, +b} False{} e j:
      norm.con(a, b, Re.Place.value{}, O.Val.norm(a, False{}), O.Val.norm(b, False{}), j, fits.tup(a, b, e), g1 => i1 => norm.own(a, False{}, g1, i1), g2 => i2 => norm.own(b, False{}, g2, i2))
    case Fl.Val.ctor{_, +vs} False{} e j:
      norm.held(vs, O.Val.norm(vs, True{}), K.and.r(Nat.is_lt(Fl.Val.length(vs), 16n), Re.Val.is_good(vs, Re.Place.fields{}), e), j, g1 => i1 => norm.own(vs, True{}, g1, i1))
    case Fl.Val.fun{_, _} False{} _ j:
      j
    case Fl.Val.exp{_, _} False{} _ j:
      j
    case Fl.Val.lab{+k} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.lab{k})), e)
    case Fl.Val.rfl{} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.rfl{})), e)
    case Fl.Val.opq{} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.opq{})), e)
    case Fl.Val.nat{+n} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.nat{n})), e)
    case Fl.Val.u32{+w} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.u32{w})), e)
    case Fl.Val.word{+n, +w} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.word{n, w})), e)
    case Fl.Val.odd{+k} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.odd{k})), e)
    case Fl.Val.tup{+q, +c, +d} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.tup{q, c, d})), e)
    case Fl.Val.ctor{+l, +c} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.ctor{l, c})), e)
    case Fl.Val.fun{+f, +c} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.fun{f, c})), e)
    case Fl.Val.exp{+f, +c} True{} e _:
      K.ff(Yes(Val.is_own(Fl.Val.exp{f, c})), e)
    case Fl.Val.lab{+k} False{} _ _:
      {==}
    case Fl.Val.rfl{} False{} _ _:
      {==}
    case Fl.Val.opq{} False{} _ _:
      {==}
    case Fl.Val.nat{+n} False{} _ _:
      {==}
    case Fl.Val.u32{+w} False{} _ _:
      {==}
    case Fl.Val.word{+n, +w} False{} _ _:
      {==}
    case Fl.Val.odd{+k} False{} _ _:
      {==}

# Both
# ----

# x, the norm of a list of two values or more, is no term
def list.no(-G: Data, +v: Fl.Val, +a: Fl.Val, +b: Fl.Val, t: Yes(Fl.Val.is_term(v)), e: {v == Fl.Val.con{a, b} : Fl.Val}) -> G:
  K.ff(G, (%e : Yes(Fl.Val.is_term(_)); t))

def like.con(+v: Fl.Val, +a: Fl.Val, b: Fl.Val, +t: Yes(Fl.Val.is_term(v)), e: {v == O.List.norm(b, O.Val.norm(a, False{}), O.Val.norm(b, False{})) : Fl.Val}, g: Gc.And(Good(a, False{}), Yes(Re.Val.is_good(b, Re.Place.value{}))), i: Yes(Val.is_own(Fl.Val.con{a, b}))) -> O.Level.same(v, Fl.Val.con{a, b}):
  match b e g i:
    case Fl.Val.nil{} e0 Tuple{ga, _} i0:
      Inr{Equal.cong(Fl.Val, Fl.Val, x => Fl.Val.con{x, Fl.Val.nil{}}, v, a, Equal.trans(Fl.Val, v, O.Val.norm(a, False{}), a, e0, O.norm.same(a, False{}, own.full(a, False{}, ga, K.and.l(Val.is_own(a), True{}, i0)))))}
    case Fl.Val.lab{+k} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.lab{k}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.lab{k}, False{}), t, e0)
    case Fl.Val.rfl{} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.rfl{}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.rfl{}, False{}), t, e0)
    case Fl.Val.opq{} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.opq{}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.opq{}, False{}), t, e0)
    case Fl.Val.nat{+n} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.nat{n}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.nat{n}, False{}), t, e0)
    case Fl.Val.u32{+w} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.u32{w}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.u32{w}, False{}), t, e0)
    case Fl.Val.word{+n, +w} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.word{n, w}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.word{n, w}, False{}), t, e0)
    case Fl.Val.odd{+k} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.odd{k}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.odd{k}, False{}), t, e0)
    case Fl.Val.tup{+q, +c, +d} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.tup{q, c, d}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.tup{q, c, d}, False{}), t, e0)
    case Fl.Val.ctor{+l, +c} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.ctor{l, c}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.ctor{l, c}, False{}), t, e0)
    case Fl.Val.fun{+f, +c} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.fun{f, c}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.fun{f, c}, False{}), t, e0)
    case Fl.Val.exp{+f, +c} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.exp{f, c}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.exp{f, c}, False{}), t, e0)
    case Fl.Val.con{+c, +d} e0 _ _:
      list.no(O.Level.same(v, Fl.Val.con{a, Fl.Val.con{c, d}}), v, O.Val.norm(a, False{}), O.Val.norm(Fl.Val.con{c, d}, False{}), t, e0)

def like.term(+v: Fl.Val, +u: Fl.Val, e: {v == O.Val.norm(u, False{}) : Fl.Val}, g: Good(u, False{}), i: Yes(Val.is_own(u))) -> O.Level.same(v, u):
  Inl{Equal.trans(Fl.Val, v, O.Val.norm(u, False{}), u, e, O.norm.same(u, False{}, own.full(u, False{}, g, i)))}

def like.norm(+v: Fl.Val, u: Fl.Val, +t: Yes(Fl.Val.is_term(v)), +e: {v == O.Val.norm(u, False{}) : Fl.Val}, g: Yes(Re.Val.is_good(u, Re.Place.value{})), i: Yes(Val.is_own(u))) -> O.Level.same(v, u):
  match u e g i:
    case Fl.Val.con{+a, +b} e0 g0 i0:
      like.con(v, a, b, t, e0, good.con(a, b, Re.Place.value{}, g0), i0)
    case Fl.Val.nil{} e0 _ _:
      K.ff(O.Level.same(v, Fl.Val.nil{}), (%e0 : Yes(Fl.Val.is_term(_)); t))
    case Fl.Val.odd{+k} e0 _ _:
      K.ff(O.Level.same(v, Fl.Val.odd{k}), (%e0 : Yes(Fl.Val.is_term(_)); t))
    case Fl.Val.lab{+k} e0 g0 i0:
      like.term(v, Fl.Val.lab{k}, e0, g0, i0)
    case Fl.Val.rfl{} e0 g0 i0:
      like.term(v, Fl.Val.rfl{}, e0, g0, i0)
    case Fl.Val.opq{} e0 g0 i0:
      like.term(v, Fl.Val.opq{}, e0, g0, i0)
    case Fl.Val.nat{+n} e0 g0 i0:
      like.term(v, Fl.Val.nat{n}, e0, g0, i0)
    case Fl.Val.u32{+w} e0 g0 i0:
      like.term(v, Fl.Val.u32{w}, e0, g0, i0)
    case Fl.Val.word{+n, +w} e0 g0 i0:
      like.term(v, Fl.Val.word{n, w}, e0, g0, i0)
    case Fl.Val.tup{+q, +c, +d} e0 g0 i0:
      like.term(v, Fl.Val.tup{q, c, d}, e0, g0, i0)
    case Fl.Val.ctor{+l, +c} e0 g0 i0:
      like.term(v, Fl.Val.ctor{l, c}, e0, g0, i0)
    case Fl.Val.fun{+f, +c} e0 g0 i0:
      like.term(v, Fl.Val.fun{f, c}, e0, g0, i0)
    case Fl.Val.exp{+f, +c} e0 g0 i0:
      like.term(v, Fl.Val.exp{f, c}, e0, g0, i0)

# LAW: v is a term with no function. Then a good value with its tree is v or the list of v
def tree.like(+v: Fl.Val, +u: Fl.Val, +t: Yes(Fl.Val.is_term(v)), +g: Yes(Re.Val.is_good(v, Re.Place.value{})), +i: Yes(Val.is_own(v)), +h: Yes(Re.Val.is_good(u, Re.Place.value{})), e: {Re.Tree.of(v) == Re.Tree.of(u) : Gc.Tree}) -> O.Level.same(v, u):
  +n = {K.sym_trans(Fl.Val, O.Val.norm(v, False{}), v, O.Val.norm(u, False{}), O.norm.same(v, False{}, own.full(v, False{}, both(Fl.Val.is_term(v), Re.Val.is_good(v, Re.Place.value{}), t, g), i)), O.tree.one(v, u, e)) : {v == O.Val.norm(u, False{}) : Fl.Val}}
  like.norm(v, u, t, n, h, norm.own(u, False{}, h, (%n : Yes(Val.is_own(_)); i)))

# LAW: so a word that holds such a v stands for each good value u that it holds, as the law of a pair allows
def word.like(+v: Fl.Val, +u: Fl.Val, +m: H.Mem(), +n1: H.Spots(), +o1: H.Spots(), +n2: H.Spots(), +o2: H.Spots(), +w: Nt.Wd, +t: Yes(Fl.Val.is_term(v)), +g: Yes(Re.Val.is_good(v, Re.Place.value{})), +i: Yes(Val.is_own(v)), +h: Yes(Re.Val.is_good(u, Re.Place.value{})),
  a: Ah.Holds(Re.Tree.of(v), m, n1, o1, w), b: Ah.Holds(Re.Tree.of(u), m, n2, o2, w)) -> O.Level.same(v, u):
  tree.like(v, u, t, g, i, h, H.value.tree(v, u, m, n1, o1, n2, o2, w, a, b))
