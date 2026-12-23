# Drive: the tools of the proofs about values
# ===========================================
#
# When a value of Flow stands for a value of K, its parts do so too. The lemmas
# .use take such a fact apart: they prove a goal G of the value of K from G of the
# value that its parts make.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R

# Booleans
# --------

def is_t(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_f(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_t(_); Unit{} : Empty))

def ft(-G: Type, e: {True{} == False{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, True{}, False{}, e) : is_f(_); Unit{} : Empty))

def and.l(a: Bool, -b: Bool, h: R.True(Bool.and(a, b))) -> R.True(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def and.r(a: Bool, -b: Bool, h: R.True(Bool.and(a, b))) -> R.True(b):
  match a:
    case True{}:
      h
    case False{}:
      ff(R.True(b), h)

def and.i(a: Bool, -b: Bool, h: R.True(a), g: R.True(b)) -> R.True(Bool.and(a, b)):
  match a:
    case True{}:
      g
    case False{}:
      h

# Maybe
# -----

def is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def or_else(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def none.some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  ff(G, Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), None{}, Some{x}, h))

def some.none(-A: Data, -G: Type, -x: A, h: {Some{x} == None{} : Maybe<&2, A>}) -> G:
  ft(G, Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), Some{x}, None{}, h))

def some.inj(-A: Data, -x: A, -y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => or_else(A, m, x), Some{x}, Some{y}, h)

# the value x, which is y
def is.use(-y: Cd.Val, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Some{y}, x), g: G(y)) -> G(x):
  %some.inj(Cd.Val, y, x, h) : G(_)
  g

# nothing is no value
def no.use(-G: Type, -x: Cd.Val, h: R.Is(None{}, x)) -> G:
  none.some(Cd.Val, G, x, h)

def when.use(ok: Bool, -v: Unit -> Maybe<&2, Cd.Val>, -G: Type, -x: Cd.Val, h: R.Is(D.Maybe.when(ok, v), x), f: @+a: R.True(ok) -> @+b: R.Is(v(Unit{}), x) -> G) -> G:
  match ok:
    case True{}:
      f({==}, h)
    case False{}:
      no.use(G, x, h)

# Names
# -----

def cmp.fin.eq(x: Bool, y: Bool, c: Cmp, h: R.True(Cmp.is_eq(Word.cmp.fin(x, y, c)))) -> R.True(Cmp.is_eq(c)):
  match c:
    case LT{}:
      h
    case EQ{}:
      {==}
    case GT{}:
      h

def cmp.fin.bit(c: Cmp, x: Bool, y: Bool, h: R.True(Cmp.is_eq(Word.cmp.fin(x, y, c)))) -> {x == y : Bool}:
  match c:
    case LT{}:
      ff({x == y : Bool}, h)
    case EQ{}:
      match x y:
        case True{} True{}:
          {==}
        case False{} False{}:
          {==}
        case True{} False{}:
          ff({True{} == False{} : Bool}, h)
        case False{} True{}:
          h
    case GT{}:
      ff({x == y : Bool}, h)

# words that compare equal are equal
def word.eq(n: Nat, a: Word(n), b: Word(n), +h: R.True(Cmp.is_eq(Word.cmp(n, a, b)))) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +c = Word.cmp(p, at, bt)
          %cmp.fin.bit(c, x, y, h) : {WCon{x, at} == WCon{_, bt} : Word(1n+p)}
          %word.eq(p, at, bt, cmp.fin.eq(x, y, c, h)) : {WCon{x, at} == WCon{x, _} : Word(1n+p)}
          {==}

# names that compare equal are equal
def name.eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: R.True(Sd.Name.is_eq(a, b))) -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{y, ys}:
      ff({Nil{} == Con{y, ys} : List<&2, Word(8n)>}, h)
    case Con{x, xs} Nil{}:
      ff({Con{x, xs} == Nil{} : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      +e1 = word.eq(8n, x, y, and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      +e2 = name.eq(xs, ys, and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      %e1 : {Con{x, xs} == Con{_, ys} : List<&2, Word(8n)>}
      %e2 : {Con{x, xs} == Con{x, _} : List<&2, Word(8n)>}
      {==}

def same.eq(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +h: R.True(Nm.Name.same(a, b))) -> {a == b : List<&2, Word(8n)>}:
  Np.same.eq(a, b, h)

# Parts of values
# ---------------

def con.use(m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Cd.Atom.vals.con(m, n), x),
  f: @+y: Cd.Val -> @+z: Cd.Val -> @+a: R.Is(m, y) -> @+b: R.Is(n, z) -> G(Cd.Val.con{y, z})) -> G(x):
  match m n:
    case Some{+y} Some{+z}:
      is.use(Cd.Val.con{y, z}, G, x, h, f(y, z, {==}, {==}))
    case Some{_} None{}:
      no.use(G(x), x, h)
    case None{} _:
      no.use(G(x), x, h)

def pair.use(q: Bk.Quan, m: Maybe<&2, Cd.Val>, n: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Pair.den(q, m, n), x),
  f: @+y: Cd.Val -> @+z: Cd.Val -> @+a: R.Is(m, y) -> @+b: R.Is(n, z) -> @+t: R.True(Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z))) -> G(Cd.Val.tup{q, y, z})) -> G(x):
  match m n:
    case Some{+y} Some{+z}:
      when.use(Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z)), u => Some{Cd.Val.tup{q, y, z}}, G(x), x, h,
        t => e => is.use(Cd.Val.tup{q, y, z}, G, x, e, f(y, z, {==}, {==}, t)))
    case Some{_} None{}:
      no.use(G(x), x, h)
    case None{} _:
      no.use(G(x), x, h)

def ctor.use(-k: List<&2, Word(8n)>, m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Ctor.den(k, m), x),
  f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+t: R.True(Ks.Val.are_terms(ys)) -> G(D.K.ctor(k, ys))) -> G(x):
  match m:
    case Some{+ys}:
      when.use(Ks.Val.are_terms(ys), u => Some{D.K.ctor(k, ys)}, G(x), x, h, t => e => is.use(D.K.ctor(k, ys), G, x, e, f(ys, {==}, t)))
    case None{}:
      no.use(G(x), x, h)

# the other way: the parts make the value
def con.mk(-m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(n, z)) -> R.Is(Cd.Atom.vals.con(m, n), Cd.Val.con{y, z}):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, a) : R.Is(Cd.Atom.vals.con(_, n), Cd.Val.con{y, z})
  %Equal.sym(Maybe<&2, Cd.Val>, n, Some{z}, b) : R.Is(Cd.Atom.vals.con(Some{y}, _), Cd.Val.con{y, z})
  {==}

def pair.mk(-q: Bk.Quan, -m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(n, z), t: R.True(Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z)))) ->
  R.Is(D.Pair.den(q, m, n), Cd.Val.tup{q, y, z}):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, a) : R.Is(D.Pair.den(q, _, n), Cd.Val.tup{q, y, z})
  %Equal.sym(Maybe<&2, Cd.Val>, n, Some{z}, b) : R.Is(D.Pair.den(q, Some{y}, _), Cd.Val.tup{q, y, z})
  %Equal.sym(Bool, Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z)), True{}, t) : R.Is(D.Maybe.when(_, u => Some{Cd.Val.tup{q, y, z}}), Cd.Val.tup{q, y, z})
  {==}

def ctor.mk(-k: List<&2, Word(8n)>, -m: Maybe<&2, Cd.Val>, -ys: Cd.Val, a: R.Is(m, ys), t: R.True(Ks.Val.are_terms(ys))) -> R.Is(D.Ctor.den(k, m), D.K.ctor(k, ys)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{ys}, a) : R.Is(D.Ctor.den(k, _), D.K.ctor(k, ys))
  %Equal.sym(Bool, Ks.Val.are_terms(ys), True{}, t) : R.Is(D.Maybe.when(_, u => Some{D.K.ctor(k, ys)}), D.K.ctor(k, ys))
  {==}

# Lists of terms
# --------------

def terms.list(x: Cd.Val, h: R.True(Ks.Val.are_terms(x))) -> {Ks.Val.is_term(x) == False{} : Bool}:
  match x:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.lab{_}:
      ff({True{} == False{} : Bool}, h)
    case Cd.Val.rfl{}:
      ff({True{} == False{} : Bool}, h)
    case Cd.Val.opq{}:
      ff({True{} == False{} : Bool}, h)
    case Cd.Val.tup{_, _, _}:
      ff({True{} == False{} : Bool}, h)
    case Cd.Val.fun{_, _, _}:
      ff({True{} == False{} : Bool}, h)
    case Cd.Val.exp{_, _}:
      ff({True{} == False{} : Bool}, h)
    case Cd.Val.pap{_, _, _}:
      ff({True{} == False{} : Bool}, h)

def row.term(xs: Cd.Val) -> R.True(Ks.Val.is_term(D.K.row(xs))):
  match xs:
    case Cd.Val.lab{_}:
      {==}
    case Cd.Val.rfl{}:
      {==}
    case Cd.Val.opq{}:
      {==}
    case Cd.Val.tup{_, _, _}:
      {==}
    case Cd.Val.fun{_, _, _}:
      {==}
    case Cd.Val.exp{_, _}:
      {==}
    case Cd.Val.pap{_, _, _}:
      {==}
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}

# Functions and thunks
# --------------------

# x has the words of the cell for the values ys
def Room(-ys: Cd.Val, -x: Cd.Val) -> Data:
  R.True(Nat.is_le(Sp.Cell.words(D.Held.size(ys)), Sp.Val.words(x, False{})))

def map.use(v: Maybe<&2, Cd.Val>, -g: Cd.Val -> Cd.Val, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Val.map(v, g), x), f: @+xs: Cd.Val -> @+a: R.Is(v, xs) -> G(g(xs))) -> G(x):
  match v:
    case Some{+xs}:
      is.use(g(xs), G, x, h, f(xs, {==}))
    case None{}:
      no.use(G(x), x, h)

def holds.use(v: Maybe<&2, Cd.Val>, +ys: Cd.Val, -G: Type, -x: Cd.Val, h: R.Is(D.Holds.den(v, ys), x), f: @+a: R.Is(v, x) -> @+b: Room(ys, x) -> G) -> G:
  match v:
    case Some{+y}:
      when.use(Nat.is_le(Sp.Cell.words(D.Held.size(ys)), Sp.Val.words(y, False{})), u => Some{y}, G, x, h,
        t => +e => f(e, (%some.inj(Cd.Val, y, x, e) : Room(ys, _); t)))
    case None{}:
      no.use(G, x, h)

# a function of K
def fun.body(b: Dr.Body, +kd: List<&2, Cd.Def>, +r: D.Rho(), -d: Bool, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Fun.den.body(b, kd, r, d), x),
  f: @+c: Cd.Code -> @+xs: Cd.Val -> G(Cd.Val.fun{d, c, xs}), g: @+k: List<&2, Word(8n)> -> @+e: Bool -> @+xs: Cd.Val -> G(Cd.Val.pap{k, e, xs})) -> G(x):
  match b:
    case Dr.Body.fun{+c, vs}:
      map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.fun{d, c, xs}, G, x, h, xs => a => f(c, xs))
    case Dr.Body.pap{+k, +e, p}:
      map.use(D.Sym.den(kd, r, p), xs => Cd.Val.pap{k, e, xs}, G, x, h, xs => a => g(k, e, xs))
    case Dr.Body.args{_, _}:
      no.use(G(x), x, h)
    case Dr.Body.frs{_}:
      no.use(G(x), x, h)
    case Dr.Body.go{_, _, _, _}:
      no.use(G(x), x, h)

# a function of Flow with the template t and the values vs, which are m in K, is a
# function of K that has room for these values
def fun.use(t: Maybe<&2, Dr.Tpl>, +kd: List<&2, Cd.Def>, +l: D.Fit, +vs: Fl.Val, m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Fun.den(t, kd, l, vs, m), x),
  f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+d: Bool -> @+c: Cd.Code -> @+xs: Cd.Val -> @+z: Room(ys, Cd.Val.fun{d, c, xs}) -> G(Cd.Val.fun{d, c, xs}),
  g: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+k: List<&2, Word(8n)> -> @+e: Bool -> @+xs: Cd.Val -> @+z: Room(ys, Cd.Val.pap{k, e, xs}) -> G(Cd.Val.pap{k, e, xs})) -> G(x):
  match t m:
    case Some{Dr.Tpl{Fl.Way.fun{+d}, +b, +t2, _}} Some{+ys}:
      when.use(Bool.and(D.Vals.fit(l, ys), Bool.and(D.Body.takes(b, d), D.Tab.fits(True{}, t2, Fl.Val.con{Fl.Val.nil{}, vs}))),
        u => D.Holds.den(D.Fun.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), d), ys), G(x), x, h,
        u => e => holds.use(D.Fun.den.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), d), ys, G(x), x, e,
          a => z => fun.body(b, kd, D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)}), d, y => @+z: Room(ys, y) -> G(y), x, a,
            c => xs => z2 => f(ys, {==}, d, c, xs, z2), k => i => xs => z2 => g(ys, {==}, k, i, xs, z2))(z)))
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} None{}:
      no.use(G(x), x, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} _:
      no.use(G(x), x, h)
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} _:
      no.use(G(x), x, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} _:
      no.use(G(x), x, h)
    case None{} _:
      no.use(G(x), x, h)

def exp.body(b: Dr.Body, +kd: List<&2, Cd.Def>, +r: D.Rho(), -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Exp.den.body(b, kd, r), x), f: @+c: Cd.Code -> @+xs: Cd.Val -> G(Cd.Val.exp{c, xs})) -> G(x):
  match b:
    case Dr.Body.go{+c, vs, Nil{}, _}:
      map.use(D.Syms.den(kd, r, vs), xs => Cd.Val.exp{c, xs}, G, x, h, xs => a => f(c, xs))
    case Dr.Body.go{_, _, Con{_, _}, _}:
      no.use(G(x), x, h)
    case Dr.Body.fun{_, _}:
      no.use(G(x), x, h)
    case Dr.Body.pap{_, _, _}:
      no.use(G(x), x, h)
    case Dr.Body.args{_, _}:
      no.use(G(x), x, h)
    case Dr.Body.frs{_}:
      no.use(G(x), x, h)

# the same for a thunk
def exp.use(t: Maybe<&2, Dr.Tpl>, +kd: List<&2, Cd.Def>, +l: D.Fit, +vs: Fl.Val, m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Exp.den(t, kd, l, vs, m), x),
  f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+c: Cd.Code -> @+xs: Cd.Val -> @+z: Room(ys, Cd.Val.exp{c, xs}) -> G(Cd.Val.exp{c, xs})) -> G(x):
  match t m:
    case Some{Dr.Tpl{Fl.Way.exp{}, +b, +t2, _}} Some{+ys}:
      when.use(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, t2, vs)), u => D.Holds.den(D.Exp.den.body(b, kd, D.Tab.eval(kd, t2, D.Rho.of(ys))), ys), G(x), x, h,
        u => e => holds.use(D.Exp.den.body(b, kd, D.Tab.eval(kd, t2, D.Rho.of(ys))), ys, G(x), x, e,
          a => z => exp.body(b, kd, D.Tab.eval(kd, t2, D.Rho.of(ys)), y => @+z: Room(ys, y) -> G(y), x, a, c => xs => z2 => f(ys, {==}, c, xs, z2))(z)))
    case Some{Dr.Tpl{Fl.Way.exp{}, _, _, _}} None{}:
      no.use(G(x), x, h)
    case Some{Dr.Tpl{Fl.Way.run{}, _, _, _}} _:
      no.use(G(x), x, h)
    case Some{Dr.Tpl{Fl.Way.fun{_}, _, _, _}} _:
      no.use(G(x), x, h)
    case Some{Dr.Tpl{Fl.Way.frame{}, _, _, _}} _:
      no.use(G(x), x, h)
    case None{} _:
      no.use(G(x), x, h)
