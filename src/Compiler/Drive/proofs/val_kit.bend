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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1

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

# Maybe
# -----

# the value x, which is y
def is.use(-y: Cd.Val, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Some{y}, x), g: G(y)) -> G(x):
  %K1.some.inj(Cd.Val, y, x, h) : G(_)
  g

# nothing is no value
def no.use(-G: Type, -x: Cd.Val, h: R.Is(None{}, x)) -> G:
  K1.none.some(Cd.Val, G, x, h)

def when.use(ok: Bool, -v: Unit -> Maybe<&2, Cd.Val>, -G: Type, -x: Cd.Val, h: R.Is(D.Maybe.when(ok, v), x), f: @+a: K1.Yes(ok) -> @+b: R.Is(v(Unit{}), x) -> G) -> G:
  match ok:
    case True{}:
      f({==}, h)
    case False{}:
      no.use(G, x, h)

# words that compare equal are equal
def word.eq(n: Nat, a: Word(n), b: Word(n), +h: K1.Yes(Cmp.is_eq(Word.cmp(n, a, b)))) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          +c = Word.cmp(p, at, bt)
          %{\{LT: x2 => y2 => h3 => K1.ff({x2 == y2 : Bool}, h3); \{EQ: \{True: \{True: h3 => {==}; \{False: h3 => K1.ff(K1.No(True{}), h3); \{}}}; \{False: \{False: h3 => {==}; \{True: h3 => h3; \{}}}; \{}}}; \{GT: x2 => y2 => h3 => K1.ff({x2 == y2 : Bool}, h3); \{}}}} : @c3: Cmp -> @x2: Bool -> @y2: Bool -> @h3: K1.Yes(Cmp.is_eq(Word.cmp.fin(x2, y2, c3))) -> {x2 == y2 : Bool}}(c, x, y, h) : {a == WCon{_, bt} : Word(1n+p)}
          %word.eq(p, at, bt, By.cmp(c, c2 => @h2: K1.Yes(Cmp.is_eq(Word.cmp.fin(x, y, c2))) -> K1.Yes(Cmp.is_eq(c2)), h2 => h2, h2 => {==}, h2 => h2)(h)) : {a == WCon{x, _} : Word(1n+p)}
          {==}

# names that compare equal are equal
def name.eq(a: List<&2, Word(8n)>, b: List<&2, Word(8n)>, +h: K1.Yes(Sd.Name.is_eq(a, b))) -> {a == b : List<&2, Word(8n)>}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} Con{_, _}:
      K1.ff({a == b : List<&2, Word(8n)>}, h)
    case Con{_, _} Nil{}:
      K1.ff({a == b : List<&2, Word(8n)>}, h)
    case Con{+x, +xs} Con{+y, +ys}:
      +e1 = word.eq(8n, x, y, K1.and.l(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      +e2 = name.eq(xs, ys, K1.and.r(Sd.Byte.is_eq(x, y), Sd.Name.is_eq(xs, ys), h))
      %e1 : {a == Con{_, ys} : List<&2, Word(8n)>}
      %e2 : {a == Con{x, _} : List<&2, Word(8n)>}
      {==}

def same.eq(+a: List<&2, Word(8n)>, +b: List<&2, Word(8n)>, +h: K1.Yes(Nm.Name.same(a, b))) -> {a == b : List<&2, Word(8n)>}:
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
  f: @+y: Cd.Val -> @+z: Cd.Val -> @+a: R.Is(m, y) -> @+b: R.Is(n, z) -> @+t: K1.Yes(Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z))) -> G(Cd.Val.tup{q, y, z})) -> G(x):
  match m n:
    case Some{+y} Some{+z}:
      when.use(Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z)), u => Some{Cd.Val.tup{q, y, z}}, G(x), x, h,
        t => e => is.use(Cd.Val.tup{q, y, z}, G, x, e, f(y, z, {==}, {==}, t)))
    case Some{_} None{}:
      no.use(G(x), x, h)
    case None{} _:
      no.use(G(x), x, h)

def ctor.use(-k: List<&2, Word(8n)>, m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Ctor.den(k, m), x),
  f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+t: K1.Yes(Ks.Val.are_terms(ys)) -> G(D.K.ctor(k, ys))) -> G(x):
  match m:
    case Some{+ys}:
      when.use(Ks.Val.are_terms(ys), u => Some{D.K.ctor(k, ys)}, G(x), x, h, t => e => is.use(D.K.ctor(k, ys), G, x, e, f(ys, {==}, t)))
    case None{}:
      no.use(G(x), x, h)

# the other way: the parts make the value

def pair.mk(-q: Bk.Quan, -m: Maybe<&2, Cd.Val>, -n: Maybe<&2, Cd.Val>, -y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(n, z), t: K1.Yes(Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z)))) ->
  R.Is(D.Pair.den(q, m, n), Cd.Val.tup{q, y, z}):
  -t1: Cd.Val = Cd.Val.tup{q, y, z}
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, a) : R.Is(D.Pair.den(q, _, n), t1)
  %Equal.sym(Maybe<&2, Cd.Val>, n, Some{z}, b) : R.Is(D.Pair.den(q, Some{y}, _), t1)
  %Equal.sym(Bool, Bool.and(Ks.Val.is_term(y), Ks.Val.is_term(z)), True{}, t) : R.Is(D.Maybe.when(_, u => Some{t1}), t1)
  {==}

def ctor.mk(-k: List<&2, Word(8n)>, -m: Maybe<&2, Cd.Val>, -ys: Cd.Val, a: R.Is(m, ys), t: K1.Yes(Ks.Val.are_terms(ys))) -> R.Is(D.Ctor.den(k, m), D.K.ctor(k, ys)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{ys}, a) : R.Is(D.Ctor.den(k, _), D.K.ctor(k, ys))
  %Equal.sym(Bool, Ks.Val.are_terms(ys), True{}, t) : R.Is(D.Maybe.when(_, u => Some{D.K.ctor(k, ys)}), D.K.ctor(k, ys))
  {==}

# Lists of terms
# --------------

def terms.list(x: Cd.Val, h: K1.Yes(Ks.Val.are_terms(x))) -> K1.No(Ks.Val.is_term(x)):
  match x:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{_, _}:
      {==}
    case Cd.Val.lab{_}:
      K1.ff(K1.No(True{}), h)
    case Cd.Val.rfl{}:
      K1.ff(K1.No(True{}), h)
    case Cd.Val.opq{}:
      K1.ff(K1.No(True{}), h)
    case Cd.Val.tup{_, _, _}:
      K1.ff(K1.No(True{}), h)
    case Cd.Val.fun{_, _, _}:
      K1.ff(K1.No(True{}), h)
    case Cd.Val.exp{_, _}:
      K1.ff(K1.No(True{}), h)
    case Cd.Val.pap{_, _, _}:
      K1.ff(K1.No(True{}), h)

def row.term(xs: Cd.Val) -> K1.Yes(Ks.Val.is_term(D.K.row(xs))):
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
  K1.Yes(Nat.is_le(Sp.Cell.words(D.Held.size(ys)), Sp.Val.words(x, False{})))

def map.use(v: Maybe<&2, Cd.Val>, -g: Cd.Val -> Cd.Val, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Val.map(v, g), x), f: @+xs: Cd.Val -> @+a: R.Is(v, xs) -> G(g(xs))) -> G(x):
  match v:
    case Some{+xs}:
      is.use(g(xs), G, x, h, f(xs, {==}))
    case None{}:
      no.use(G(x), x, h)

def holds.use(v: Maybe<&2, Cd.Val>, +ys: Cd.Val, -G: Type, -x: Cd.Val, h: R.Is(D.Holds.den(v, ys), x), f: @+a: R.Is(v, x) -> @+b: Room(ys, x) -> G) -> G:
  match v:
    case Some{+y}:
      when.use(Nat.is_le(Sp.Cell.words(D.Held.size(ys)), Sp.Val.words(y, False{})), u => v, G, x, h,
        t => +e => f(e, (%K1.some.inj(Cd.Val, y, x, e) : Room(ys, _); t)))
    case None{}:
      no.use(G, x, h)

# a function of Flow with the template t and the values vs, which are m in K, is a
# function of K that has room for these values
def fun.use(t: Maybe<&2, Dr.Tpl>, +kd: List<&2, Cd.Def>, +l: D.Fit, +vs: Fl.Val, m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Fun.den(t, kd, l, vs, m), x),
  f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+d: Bool -> @+c: Cd.Code -> @+xs: Cd.Val -> @+z: Room(ys, Cd.Val.fun{d, c, xs}) -> G(Cd.Val.fun{d, c, xs}),
  g: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+k: List<&2, Word(8n)> -> @+e: Bool -> @+xs: Cd.Val -> @+z: Room(ys, Cd.Val.pap{k, e, xs}) -> G(Cd.Val.pap{k, e, xs})) -> G(x):
  match t m:
    case Some{Dr.Tpl{Fl.Way.fun{+d}, +b, +t2, _}} Some{+ys}:
      +t1 = D.Tab.eval(kd, t2, Con{None{}, D.Rho.of(ys)})
      when.use(Bool.and(D.Vals.fit(l, ys), Bool.and(D.Body.takes(b, d), D.fits.con(t2, vs))),
        u => D.Holds.den(D.Fun.den.body(b, kd, t1, d), ys), G(x), x, h,
        u => e => holds.use(D.Fun.den.body(b, kd, t1, d), ys, G(x), x, e,
          a => z => {\{Dr.Body.fun: +c2 => vs2 => h2 => map.use(D.Syms.den(kd, t1, vs2), xs2 => Cd.Val.fun{d, c2, xs2}, y => @+z: Room(ys, y) -> G(y), x, h2, xs2 => a2 => (z2 => f(ys, {==}, d, c2, xs2, z2))); \{Dr.Body.pap: +k2 => +e2 => p => h2 => map.use(D.Sym.den(kd, t1, p), xs2 => Cd.Val.pap{k2, e2, xs2}, y => @+z: Room(ys, y) -> G(y), x, h2, xs2 => a2 => (z2 => g(ys, {==}, k2, e2, xs2, z2))); \{Dr.Body.args: _ => _ => h2 => no.use((@+z: Room(ys, x) -> G(x)), x, h2); \{Dr.Body.frs: _ => h2 => no.use((@+z: Room(ys, x) -> G(x)), x, h2); \{Dr.Body.go: _ => _ => _ => _ => h2 => no.use((@+z: Room(ys, x) -> G(x)), x, h2); \{}}}}}} : @b2: Dr.Body -> @h2: R.Is(D.Fun.den.body(b2, kd, t1, d), x) -> (@+z: Room(ys, x) -> G(x))}(b, a)(z)))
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
      +t1 = D.Tab.eval(kd, t2, D.Rho.of(ys))
      when.use(Bool.and(D.Vals.fit(l, ys), D.Tab.fits(False{}, t2, vs)), u => D.Holds.den(D.Exp.den.body(b, kd, t1), ys), G(x), x, h,
        u => e => holds.use(D.Exp.den.body(b, kd, t1), ys, G(x), x, e,
          a => z => exp.body(b, kd, t1, y => @+z: Room(ys, y) -> G(y), x, a, c => xs => z2 => f(ys, {==}, c, xs, z2))(z)))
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

def ff(-G: Type, e: {False{} == True{} : Bool}) -> G:
  Empty.absurd(G, (%Equal.sym(Bool, False{}, True{}, e) : is_t(_); Unit{} : Empty))
