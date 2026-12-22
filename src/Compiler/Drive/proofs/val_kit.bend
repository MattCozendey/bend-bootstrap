# Drive: the tools of the proofs about values
# ===========================================
#
# When a value of Flow stands for a value of K, its parts do so too. The lemmas
# .use take such a fact apart: they prove a goal G of the value of K from G of the
# value that its parts make.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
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
