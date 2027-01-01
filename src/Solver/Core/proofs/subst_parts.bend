import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ./meaning.bend as Mg
import ./store_suc.bend as Sc
import ./state.bend as St
import ./store.bend as Sl
import ../../../Theory/proofs/subst.bend as TS
import ./subst_terms.bend as Tm
import ../../../Shared/proofs/bools.bend as Bo
import ./ctx.bend as Ctx

# What a map does to a term
# =========================
#
# R is what a map (E.Map) gives for X under d binders. The values es of the indexes: X with es is R. A
# variable v, which stands for V: R with V for the index 0 is X. Both are one equation, with a list of values
# on each side.

type Sb is Data:
  Sb.env{es: Ctx.Terms()}
  Sb.pick{v: U32, top: U32, V: Bk.Term}

def Sb.xs(sb: Sb) -> Ctx.Terms():
  match sb:
    case Sb.env{es}:
      es
    case Sb.pick{_, _, _}:
      Nil{}

def Sb.ys(sb: Sb) -> Ctx.Terms():
  match sb:
    case Sb.env{_}:
      Nil{}
    case Sb.pick{_, _, V}:
      Con{V, Nil{}}

# how many indexes X, and R, may need more than d
def Sb.in(sb: Sb) -> Nat:
  match sb:
    case Sb.env{es}:
      List.length(&2, Bk.Term, es)
    case Sb.pick{_, _, _}:
      0n

def Sb.out(sb: Sb) -> Nat:
  match sb:
    case Sb.env{_}:
      0n
    case Sb.pick{_, _, _}:
      1n

# nothing is said of the free variables
def Sb.any(sb: Sb) -> Bool:
  match sb:
    case Sb.env{_}:
      True{}
    case Sb.pick{v, top, _}:
      Bool.not(U32.is_eq(v, S.Ref.free(top)))

def Sb.top(sb: Sb) -> Nat:
  match sb:
    case Sb.env{_}:
      0n
    case Sb.pick{_, top, _}:
      U32.to_nat(top)

# a then b
def Imp(a: Bool, b: Bool) -> Bool:
  Bool.or(b, Bool.not(a))

# an index below d that is not in X is not in R
def Keeps(d: Nat, -X: Bk.Term, -R: Bk.Term) -> Data:
  match d:
    case 0n:
      Unit
    case 1n++p:
      K.P2(Bo.True(Imp(Mg.Term.lacks(X, p), Mg.Term.lacks(R, p))), Keeps(p, X, R))

# at all times
type Shape<-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term> is Data:
  Shape{lo: Bo.True(Nat.is_le(Mg.Term.loose(R), Nat.add(d, Sb.out(sb)))), ke: Keeps(d, X, R)}

def Low(sb: Sb, X: Bk.Term, R: Bk.Term) -> Bool:
  +sb = sb
  Bool.or(Sb.any(sb), Imp(Mg.Term.below(X, 1n+Sb.top(sb)), Mg.Term.below(R, Sb.top(sb))))

# while there are steps
type Good<-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term> is Data:
  Good{
    eq: {Ev.Term.subst(X, Sb.xs(sb), d) == Ev.Term.subst(R, Sb.ys(sb), d) : Bk.Term},
    be: Bo.True(Low(sb, X, R))}

# Parts
# -----

def lo_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Shape<sb, d, X, R>) -> Bo.True(Nat.is_le(Mg.Term.loose(R), Nat.add(d, Sb.out(sb)))):
  match p:
    case Shape{lo, ke}:
      lo

def ke_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Shape<sb, d, X, R>) -> Keeps(d, X, R):
  match p:
    case Shape{lo, ke}:
      ke

def eq_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Good<sb, d, X, R>) -> {Ev.Term.subst(X, Sb.xs(sb), d) == Ev.Term.subst(R, Sb.ys(sb), d) : Bk.Term}:
  match p:
    case Good{eq, be}:
      eq

def be_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Good<sb, d, X, R>) -> Bo.True(Low(sb, X, R)):
  match p:
    case Good{eq, be}:
      be

# Numbers and Bools
# -----------------

def imp_same(a: Bool) -> Bo.True(Imp(a, a)):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def imp_yes(-a: Bool, -b: Bool, h: Bo.True(b)) -> Bo.True(Imp(a, b)):
  %Equal.sym(Bool, b, True{}, h) : Bo.True(Bool.or(_, Bool.not(a)))
  {==}

def imp_no(a: Bool, b: Bool, h: Bo.False(a)) -> Bo.True(Imp(a, b)):
  match a b:
    case True{} b:
      Tm.no(Bo.True(Imp(True{}, b)), Equal.sym(Bool, True{}, False{}, h))
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def imp_and(a: Bool, x: Bool, b: Bool, y: Bool, h: Bo.True(Imp(a, x)), g: Bo.True(Imp(b, y))) -> Bo.True(Imp(Bool.and(a, b), Bool.and(x, y))):
  match a x b y:
    case True{} True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      Tm.no(Bo.True(Imp(Bool.and(True{}, True{}), Bool.and(True{}, False{}))), g)
    case True{} True{} False{} True{}:
      {==}
    case True{} True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      Tm.no(Bo.True(Imp(Bool.and(True{}, True{}), Bool.and(False{}, True{}))), h)
    case True{} False{} True{} False{}:
      Tm.no(Bo.True(Imp(Bool.and(True{}, True{}), Bool.and(False{}, False{}))), h)
    case True{} False{} False{} True{}:
      Tm.no(Bo.True(Imp(Bool.and(True{}, False{}), Bool.and(False{}, True{}))), h)
    case True{} False{} False{} False{}:
      Tm.no(Bo.True(Imp(Bool.and(True{}, False{}), Bool.and(False{}, False{}))), h)
    case False{} True{} True{} True{}:
      {==}
    case False{} True{} True{} False{}:
      Tm.no(Bo.True(Imp(Bool.and(False{}, True{}), Bool.and(True{}, False{}))), g)
    case False{} True{} False{} True{}:
      {==}
    case False{} True{} False{} False{}:
      {==}
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      Tm.no(Bo.True(Imp(Bool.and(False{}, True{}), Bool.and(False{}, False{}))), g)
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def or_imp_and(c: Bool, a: Bool, x: Bool, b: Bool, y: Bool, h: Bo.True(Bool.or(c, Imp(a, x))), g: Bo.True(Bool.or(c, Imp(b, y)))) -> Bo.True(Bool.or(c, Imp(Bool.and(a, b), Bool.and(x, y)))):
  match c:
    case True{}:
      {==}
    case False{}:
      imp_and(a, x, b, y, h, g)

def lt_plus(q: Nat, +i: Nat, +d: Nat, h: Bo.True(Nat.is_lt(i, d))) -> Bo.True(Nat.is_lt(Nat.add(q, i), Nat.add(q, d))):
  match q:
    case 0n:
      h
    case 1n+q:
      lt_plus(q, i, d, h)

# What is kept
# ------------

def Kept(-X: Bk.Term, -R: Bk.Term, i: Nat) -> Data:
  +i = i
  Bo.True(Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)))

def imp_get(a: Bool, b: Bool, h: Bo.True(Imp(a, b)), g: Bo.True(a)) -> Bo.True(b):
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      h
    case False{} b:
      Tm.no(Bo.True(b), g)

def keeps_no(+X: Bk.Term, +R: Bk.Term, +i: Nat, +p: Nat, l: Bool, el: {Nat.is_lt(i, 1n+p) == l : Bool}, ee: Bo.False(Nat.is_eq(i, p)), g: Bo.True(Imp(Nat.is_lt(i, p), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i))))) -> Bo.True(Imp(l, Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)))):
  match l:
    case True{}:
      imp_yes(True{}, Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), imp_get(Nat.is_lt(i, p), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), g, K.lt.before(i, p, el, ee)))
    case False{}:
      imp_no(False{}, Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), {==})

def keeps_at(+X: Bk.Term, +R: Bk.Term, +i: Nat, +p: Nat, e: Bool, ee: {Nat.is_eq(i, p) == e : Bool}, h: Kept(X, R, p), g: Bo.True(Imp(Nat.is_lt(i, p), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i))))) -> Bo.True(Imp(Nat.is_lt(i, 1n+p), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)))):
  match e:
    case True{}:
      imp_yes(Nat.is_lt(i, 1n+p), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), (%Equal.sym(Nat, i, p, K.eq.nat(i, p, ee)) : Kept(X, R, _); h))
    case False{}:
      keeps_no(X, R, i, p, Nat.is_lt(i, 1n+p), {==}, ee, g)

def keeps_all(d: Nat, +X: Bk.Term, +R: Bk.Term, +i: Nat, k: Keeps(d, X, R)) -> Bo.True(Imp(Nat.is_lt(i, d), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)))):
  match d:
    case 0n:
      imp_no(Nat.is_lt(i, 0n), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), Equal.sym(Bool, False{}, Nat.is_lt(i, 0n), TS.not_lt_zero(i)))
    case 1n++p:
      (here, rest) = k
      keeps_at(X, R, i, p, Nat.is_eq(i, p), {==}, here, keeps_all(p, X, R, i, rest))

def keeps_get(+d: Nat, +X: Bk.Term, +R: Bk.Term, +i: Nat, h: Bo.True(Nat.is_lt(i, d)), k: Keeps(d, X, R)) -> Kept(X, R, i):
  imp_get(Nat.is_lt(i, d), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), keeps_all(d, X, R, i, k), h)

def keeps_same(d: Nat, +X: Bk.Term) -> Keeps(d, X, X):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (imp_same(Mg.Term.lacks(X, p)), keeps_same(p, X))

# a term with no index keeps all
def keeps_low(d: Nat, -X: Bk.Term, +R: Bk.Term, +h: {Mg.Term.loose(R) == 0n : Nat}) -> Keeps(d, X, R):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (imp_yes(Mg.Term.lacks(X, p), Mg.Term.lacks(R, p), Tm.lacks_high(R, p, (%Equal.sym(Nat, Mg.Term.loose(R), 0n, h) : Bo.True(Nat.is_le(_, p)); K.le.of_zero(p)))), keeps_low(p, X, R, h))

def keeps_var(d: Nat, +X: Bk.Term, +i: Nat, +h: Bo.True(Nat.is_le(d, i))) -> Keeps(d, X, Bk.Term.Var{i}):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (imp_yes(Mg.Term.lacks(X, p), Bool.not(Nat.is_eq(i, p)), (%Q.neq.sym(p, i) : Bo.True(Bool.not(_)); Tm.lt_ne2(p, i, K.le.lt(p, i, h)))), keeps_var(p, X, i, K.lt.weak(p, i, K.le.lt(p, i, h))))

def keeps1(+k: Nat, +f: Bo.True(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +X: Bk.Term, +R: Bk.Term, +d: Nat, e: Nat, +le: Bo.True(Nat.is_le(e, d)), +kx: Keeps(Nat.add(Sl.Dep(k), d), X, R)) -> Keeps(e, Mg.Made1(N, k, m, a, X), Mg.Made1(N, k, m2, a2, R)):
  match e:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Made1(N, k, m, a, X), p), Mg.Term.lacks(X, Nat.add(Sl.Dep(k), p)), Tm.lacks1(k, N, m, a, X, p, f)) : Bo.True(Imp(_, Mg.Term.lacks(Mg.Made1(N, k, m2, a2, R), p)));
        %Equal.sym(Bool, Mg.Term.lacks(Mg.Made1(N, k, m2, a2, R), p), Mg.Term.lacks(R, Nat.add(Sl.Dep(k), p)), Tm.lacks1(k, N, m2, a2, R, p, f)) : Bo.True(Imp(Mg.Term.lacks(X, Nat.add(Sl.Dep(k), p)), _));
        keeps_get(Nat.add(Sl.Dep(k), d), X, R, Nat.add(Sl.Dep(k), p), lt_plus(Sl.Dep(k), p, d, K.le.lt(p, d, le)), kx)),
       keeps1(k, f, N, m, a, m2, a2, X, R, d, p, K.lt.weak(p, d, K.le.lt(p, d, le)), kx))

def keeps2(+k: Nat, +f: Bo.True(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +d: Nat, e: Nat, +le: Bo.True(Nat.is_le(e, d)), +kx: Keeps(d, X, R), +ky: Keeps(Nat.add(Sl.Dep(k), d), Y, S)) -> Keeps(e, Mg.Made2(N, k, m, a, X, Y), Mg.Made2(N, k, m2, a2, R, S)):
  match e:
    case 0n:
      Unit{}
    case 1n++p:
      +i = Nat.add(Sl.Dep(k), p)
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), p), Bool.and(Mg.Term.lacks(X, p), Mg.Term.lacks(Y, i)), Tm.lacks2(k, N, m, a, X, Y, p, f)) : Bo.True(Imp(_, Mg.Term.lacks(Mg.Made2(N, k, m2, a2, R, S), p)));
        %Equal.sym(Bool, Mg.Term.lacks(Mg.Made2(N, k, m2, a2, R, S), p), Bool.and(Mg.Term.lacks(R, p), Mg.Term.lacks(S, i)), Tm.lacks2(k, N, m2, a2, R, S, p, f)) : Bo.True(Imp(Bool.and(Mg.Term.lacks(X, p), Mg.Term.lacks(Y, i)), _));
        imp_and(Mg.Term.lacks(X, p), Mg.Term.lacks(R, p), Mg.Term.lacks(Y, i), Mg.Term.lacks(S, i),
          keeps_get(d, X, R, p, K.le.lt(p, d, le), kx),
          keeps_get(Nat.add(Sl.Dep(k), d), Y, S, i, lt_plus(Sl.Dep(k), p, d, K.le.lt(p, d, le)), ky))),
       keeps2(k, f, N, m, a, m2, a2, X, R, Y, S, d, p, K.lt.weak(p, d, K.le.lt(p, d, le)), kx, ky))

def keeps3(+k: Nat, +f: Bo.True(Tm.Three(k)), +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +Z: Bk.Term, +V: Bk.Term, +d: Nat, e: Nat, +le: Bo.True(Nat.is_le(e, d)), +kx: Keeps(d, X, R), +ky: Keeps(Nat.add(Sl.Dep(k), d), Y, S), +kz: Keeps(d, Z, V)) -> Keeps(e, Mg.Made3(k, X, Y, Z), Mg.Made3(k, R, S, V)):
  match e:
    case 0n:
      Unit{}
    case 1n++p:
      +i = Nat.add(Sl.Dep(k), p)
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Made3(k, X, Y, Z), p), Bool.and(Mg.Term.lacks(X, p), Bool.and(Mg.Term.lacks(Y, i), Mg.Term.lacks(Z, p))), Tm.lacks3(k, X, Y, Z, p, f)) : Bo.True(Imp(_, Mg.Term.lacks(Mg.Made3(k, R, S, V), p)));
        %Equal.sym(Bool, Mg.Term.lacks(Mg.Made3(k, R, S, V), p), Bool.and(Mg.Term.lacks(R, p), Bool.and(Mg.Term.lacks(S, i), Mg.Term.lacks(V, p))), Tm.lacks3(k, R, S, V, p, f)) : Bo.True(Imp(Bool.and(Mg.Term.lacks(X, p), Bool.and(Mg.Term.lacks(Y, i), Mg.Term.lacks(Z, p))), _));
        imp_and(Mg.Term.lacks(X, p), Mg.Term.lacks(R, p), Bool.and(Mg.Term.lacks(Y, i), Mg.Term.lacks(Z, p)), Bool.and(Mg.Term.lacks(S, i), Mg.Term.lacks(V, p)),
          keeps_get(d, X, R, p, K.le.lt(p, d, le), kx),
          imp_and(Mg.Term.lacks(Y, i), Mg.Term.lacks(S, i), Mg.Term.lacks(Z, p), Mg.Term.lacks(V, p),
            keeps_get(Nat.add(Sl.Dep(k), d), Y, S, i, lt_plus(Sl.Dep(k), p, d, K.le.lt(p, d, le)), ky),
            keeps_get(d, Z, V, p, K.le.lt(p, d, le), kz)))),
       keeps3(k, f, X, R, Y, S, Z, V, d, p, K.lt.weak(p, d, K.le.lt(p, d, le)), kx, ky, kz))

# Shapes of the parts
# -------------------

def add_in(q: Nat, +d: Nat, +o: Nat, -a: Nat, h: Bo.True(Nat.is_le(a, Nat.add(Nat.add(q, d), o)))) -> Bo.True(Nat.is_le(a, Nat.add(q, Nat.add(d, o)))):
  %K.add.assoc(q, d, o) : Bo.True(Nat.is_le(a, _))
  h

def le_self(+d: Nat, +o: Nat) -> Bo.True(Nat.is_le(d, Nat.add(d, o))):
  K.le.add(d, o)

# X stays
def shape_same(+sb: Sb, +d: Nat, +X: Bk.Term, h: Bo.True(Nat.is_le(Mg.Term.loose(X), d))) -> Shape<sb, d, X, X>:
  Shape{K.le.trans(Mg.Term.loose(X), d, Nat.add(d, Sb.out(sb)), h, le_self(d, Sb.out(sb))), keeps_same(d, X)}

def shape_low(+sb: Sb, +d: Nat, -X: Bk.Term, +R: Bk.Term, +h: {Mg.Term.loose(R) == 0n : Nat}) -> Shape<sb, d, X, R>:
  Shape{(%Equal.sym(Nat, Mg.Term.loose(R), 0n, h) : Bo.True(Nat.is_le(_, Nat.add(d, Sb.out(sb)))); K.le.of_zero(Nat.add(d, Sb.out(sb)))), keeps_low(d, X, R, h)}

def shape1(+k: Nat, +f: Bo.True(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +p: Shape<sb, Nat.add(Sl.Dep(k), d), X, R>) -> Shape<sb, d, Mg.Made1(N, k, m, a, X), Mg.Made1(N, k, m2, a2, R)>:
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Made1(N, k, m2, a2, R)), Nat.sub(Mg.Term.loose(R), Sl.Dep(k)), Tm.loose1(k, N, m2, a2, R, f)) : Bo.True(Nat.is_le(_, Nat.add(d, Sb.out(sb))));
     Tm.sub_le(Sl.Dep(k), Mg.Term.loose(R), Nat.add(d, Sb.out(sb)), add_in(Sl.Dep(k), d, Sb.out(sb), Mg.Term.loose(R), lo_of(sb, Nat.add(Sl.Dep(k), d), X, R, p)))),
    keeps1(k, f, N, m, a, m2, a2, X, R, d, d, K.le.refl(d), ke_of(sb, Nat.add(Sl.Dep(k), d), X, R, p))}

def shape2(+k: Nat, +f: Bo.True(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +p: Shape<sb, d, X, R>, +q: Shape<sb, Nat.add(Sl.Dep(k), d), Y, S>) -> Shape<sb, d, Mg.Made2(N, k, m, a, X, Y), Mg.Made2(N, k, m2, a2, R, S)>:
  +o = Nat.add(d, Sb.out(sb))
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Made2(N, k, m2, a2, R, S)), Mg.Most(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k))), Tm.loose2(k, N, m2, a2, R, S, f)) : Bo.True(Nat.is_le(_, o));
     Tm.most_le(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k)), o, lo_of(sb, d, X, R, p), Tm.sub_le(Sl.Dep(k), Mg.Term.loose(S), o, add_in(Sl.Dep(k), d, Sb.out(sb), Mg.Term.loose(S), lo_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q))))),
    keeps2(k, f, N, m, a, m2, a2, X, R, Y, S, d, d, K.le.refl(d), ke_of(sb, d, X, R, p), ke_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q))}

def shape3(+k: Nat, +f: Bo.True(Tm.Three(k)), +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +Z: Bk.Term, +V: Bk.Term, +p: Shape<sb, d, X, R>, +q: Shape<sb, Nat.add(Sl.Dep(k), d), Y, S>, +r: Shape<sb, d, Z, V>) -> Shape<sb, d, Mg.Made3(k, X, Y, Z), Mg.Made3(k, R, S, V)>:
  +o = Nat.add(d, Sb.out(sb))
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Made3(k, R, S, V)), Mg.Most(Mg.Most(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k))), Mg.Term.loose(V)), Tm.loose3(k, R, S, V, f)) : Bo.True(Nat.is_le(_, o));
     Tm.most_le(Mg.Most(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k))), Mg.Term.loose(V), o,
       Tm.most_le(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k)), o, lo_of(sb, d, X, R, p), Tm.sub_le(Sl.Dep(k), Mg.Term.loose(S), o, add_in(Sl.Dep(k), d, Sb.out(sb), Mg.Term.loose(S), lo_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q)))),
       lo_of(sb, d, Z, V, r))),
    keeps3(k, f, X, R, Y, S, Z, V, d, d, K.le.refl(d), ke_of(sb, d, X, R, p), ke_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q), ke_of(sb, d, Z, V, r))}

# What holds while there are steps
# --------------------------------

# X stays. The free variables: any, or X has none of the level top
def good_same(+sb: Sb, +d: Nat, +X: Bk.Term, +h: Bo.True(Nat.is_le(Mg.Term.loose(X), d)), b: Bo.True(Low(sb, X, X))) -> Good<sb, d, X, X>:
  Good{
    (%Tm.subst_low(X, Sb.xs(sb), d, h) : {_ == Ev.Term.subst(X, Sb.ys(sb), d) : Bk.Term};
     Tm.subst_low(X, Sb.ys(sb), d, h)), b}

def good1(+k: Nat, +f: Bo.True(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +p: Good<sb, Nat.add(Sl.Dep(k), d), X, R>) -> Good<sb, d, Mg.Made1(N, k, m, a, X), Mg.Made1(N, k, m, a, R)>:
  +e = Nat.add(Sl.Dep(k), d)
  Good{
    (%Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made1(N, k, m, a, X), Sb.xs(sb), d), Mg.Made1(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), e)), Tm.subst1(k, N, m, a, X, Sb.xs(sb), d, f)) : {_ == Ev.Term.subst(Mg.Made1(N, k, m, a, R), Sb.ys(sb), d) : Bk.Term};
     %Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made1(N, k, m, a, R), Sb.ys(sb), d), Mg.Made1(N, k, m, a, Ev.Term.subst(R, Sb.ys(sb), e)), Tm.subst1(k, N, m, a, R, Sb.ys(sb), d, f)) : {Mg.Made1(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), e)) == _ : Bk.Term};
     Equal.cong(Bk.Term, Bk.Term, x => Mg.Made1(N, k, m, a, x), Ev.Term.subst(X, Sb.xs(sb), e), Ev.Term.subst(R, Sb.ys(sb), e), eq_of(sb, e, X, R, p))),
    (%Equal.sym(Bool, Mg.Term.below(Mg.Made1(N, k, m, a, X), 1n+Sb.top(sb)), Mg.Term.below(X, 1n+Sb.top(sb)), Tm.below1(k, N, m, a, X, 1n+Sb.top(sb), f)) : Bo.True(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(Mg.Made1(N, k, m, a, R), Sb.top(sb)))));
     %Equal.sym(Bool, Mg.Term.below(Mg.Made1(N, k, m, a, R), Sb.top(sb)), Mg.Term.below(R, Sb.top(sb)), Tm.below1(k, N, m, a, R, Sb.top(sb), f)) : Bo.True(Bool.or(Sb.any(sb), Imp(Mg.Term.below(X, 1n+Sb.top(sb)), _)));
     be_of(sb, e, X, R, p))}

def good2(+k: Nat, +f: Bo.True(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +p: Good<sb, d, X, R>, +q: Good<sb, Nat.add(Sl.Dep(k), d), Y, S>) -> Good<sb, d, Mg.Made2(N, k, m, a, X, Y), Mg.Made2(N, k, m, a, R, S)>:
  +e = Nat.add(Sl.Dep(k), d)
  +t = Sb.top(sb)
  Good{
    (%Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), Sb.xs(sb), d), Mg.Made2(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), d), Ev.Term.subst(Y, Sb.xs(sb), e)), Tm.subst2(k, N, m, a, X, Y, Sb.xs(sb), d, f)) : {_ == Ev.Term.subst(Mg.Made2(N, k, m, a, R, S), Sb.ys(sb), d) : Bk.Term};
     %Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made2(N, k, m, a, R, S), Sb.ys(sb), d), Mg.Made2(N, k, m, a, Ev.Term.subst(R, Sb.ys(sb), d), Ev.Term.subst(S, Sb.ys(sb), e)), Tm.subst2(k, N, m, a, R, S, Sb.ys(sb), d, f)) : {Mg.Made2(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), d), Ev.Term.subst(Y, Sb.xs(sb), e)) == _ : Bk.Term};
     %eq_of(sb, d, X, R, p) : {Mg.Made2(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), d), Ev.Term.subst(Y, Sb.xs(sb), e)) == Mg.Made2(N, k, m, a, _, Ev.Term.subst(S, Sb.ys(sb), e)) : Bk.Term};
     %eq_of(sb, e, Y, S, q) : {Mg.Made2(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), d), Ev.Term.subst(Y, Sb.xs(sb), e)) == Mg.Made2(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), d), _) : Bk.Term};
     {==}),
    (%Equal.sym(Bool, Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), 1n+t), Bool.and(Mg.Term.below(X, 1n+t), Mg.Term.below(Y, 1n+t)), Tm.below2(k, N, m, a, X, Y, 1n+t, f)) : Bo.True(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(Mg.Made2(N, k, m, a, R, S), t))));
     %Equal.sym(Bool, Mg.Term.below(Mg.Made2(N, k, m, a, R, S), t), Bool.and(Mg.Term.below(R, t), Mg.Term.below(S, t)), Tm.below2(k, N, m, a, R, S, t, f)) : Bo.True(Bool.or(Sb.any(sb), Imp(Bool.and(Mg.Term.below(X, 1n+t), Mg.Term.below(Y, 1n+t)), _)));
     or_imp_and(Sb.any(sb), Mg.Term.below(X, 1n+t), Mg.Term.below(R, t), Mg.Term.below(Y, 1n+t), Mg.Term.below(S, t), be_of(sb, d, X, R, p), be_of(sb, e, Y, S, q)))}

def good3(+k: Nat, +f: Bo.True(Tm.Three(k)), +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +Z: Bk.Term, +V: Bk.Term, +p: Good<sb, d, X, R>, +q: Good<sb, Nat.add(Sl.Dep(k), d), Y, S>, +r: Good<sb, d, Z, V>) -> Good<sb, d, Mg.Made3(k, X, Y, Z), Mg.Made3(k, R, S, V)>:
  +e = Nat.add(Sl.Dep(k), d)
  +t = Sb.top(sb)
  +x1 = Ev.Term.subst(X, Sb.xs(sb), d)
  +y1 = Ev.Term.subst(Y, Sb.xs(sb), e)
  +z1 = Ev.Term.subst(Z, Sb.xs(sb), d)
  Good{
    (%Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made3(k, X, Y, Z), Sb.xs(sb), d), Mg.Made3(k, x1, y1, z1), Tm.subst3(k, X, Y, Z, Sb.xs(sb), d, f)) : {_ == Ev.Term.subst(Mg.Made3(k, R, S, V), Sb.ys(sb), d) : Bk.Term};
     %Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made3(k, R, S, V), Sb.ys(sb), d), Mg.Made3(k, Ev.Term.subst(R, Sb.ys(sb), d), Ev.Term.subst(S, Sb.ys(sb), e), Ev.Term.subst(V, Sb.ys(sb), d)), Tm.subst3(k, R, S, V, Sb.ys(sb), d, f)) : {Mg.Made3(k, x1, y1, z1) == _ : Bk.Term};
     %eq_of(sb, d, X, R, p) : {Mg.Made3(k, x1, y1, z1) == Mg.Made3(k, _, Ev.Term.subst(S, Sb.ys(sb), e), Ev.Term.subst(V, Sb.ys(sb), d)) : Bk.Term};
     %eq_of(sb, e, Y, S, q) : {Mg.Made3(k, x1, y1, z1) == Mg.Made3(k, x1, _, Ev.Term.subst(V, Sb.ys(sb), d)) : Bk.Term};
     %eq_of(sb, d, Z, V, r) : {Mg.Made3(k, x1, y1, z1) == Mg.Made3(k, x1, y1, _) : Bk.Term};
     {==}),
    (%Equal.sym(Bool, Mg.Term.below(Mg.Made3(k, X, Y, Z), 1n+t), Bool.and(Mg.Term.below(X, 1n+t), Bool.and(Mg.Term.below(Y, 1n+t), Mg.Term.below(Z, 1n+t))), Tm.below3(k, X, Y, Z, 1n+t, f)) : Bo.True(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(Mg.Made3(k, R, S, V), t))));
     %Equal.sym(Bool, Mg.Term.below(Mg.Made3(k, R, S, V), t), Bool.and(Mg.Term.below(R, t), Bool.and(Mg.Term.below(S, t), Mg.Term.below(V, t))), Tm.below3(k, R, S, V, t, f)) : Bo.True(Bool.or(Sb.any(sb), Imp(Bool.and(Mg.Term.below(X, 1n+t), Bool.and(Mg.Term.below(Y, 1n+t), Mg.Term.below(Z, 1n+t))), _)));
     or_imp_and(Sb.any(sb), Mg.Term.below(X, 1n+t), Mg.Term.below(R, t), Bool.and(Mg.Term.below(Y, 1n+t), Mg.Term.below(Z, 1n+t)), Bool.and(Mg.Term.below(S, t), Mg.Term.below(V, t)), be_of(sb, d, X, R, p),
       or_imp_and(Sb.any(sb), Mg.Term.below(Y, 1n+t), Mg.Term.below(S, t), Mg.Term.below(Z, 1n+t), Mg.Term.below(V, t), be_of(sb, e, Y, S, q), be_of(sb, d, Z, V, r))))}

# Runs of successors: each one is two pairs
# -----------------------------------------

def lacks_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +i: Nat) -> {Mg.Term.lacks(Mg.Sucs(n, s, u, X), i) == Mg.Term.lacks(X, i) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Bool, Mg.Term.lacks(Mg.Sucs(n, s, u, X), i), Mg.Term.lacks(X, i), lacks_sucs(n, s, u, X, i)) : {Bool.and(_, True{}) == Mg.Term.lacks(X, i) : Bool}
      K.and.t(Mg.Term.lacks(X, i))

def subst_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, -es: Ctx.Terms(), -d: Nat) -> {Ev.Term.subst(Mg.Sucs(n, s, u, X), es, d) == Mg.Sucs(n, s, u, Ev.Term.subst(X, es, d)) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      Equal.cong(Bk.Term, Bk.Term, x => Mg.Suc(s, u, x), Ev.Term.subst(Mg.Sucs(n, s, u, X), es, d), Mg.Sucs(n, s, u, Ev.Term.subst(X, es, d)), subst_sucs(n, s, u, X, es, d))

def keeps_sucs(d: Nat, +n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +R: Bk.Term, k: Keeps(d, X, R)) -> Keeps(d, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, R)):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (h, k) = k
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Sucs(n, s, u, X), p), Mg.Term.lacks(X, p), lacks_sucs(n, s, u, X, p)) : Bo.True(Imp(_, Mg.Term.lacks(Mg.Sucs(n, s, u, R), p)));
        %Equal.sym(Bool, Mg.Term.lacks(Mg.Sucs(n, s, u, R), p), Mg.Term.lacks(R, p), lacks_sucs(n, s, u, R, p)) : Bo.True(Imp(Mg.Term.lacks(X, p), _));
        h),
       keeps_sucs(p, n, s, u, X, R, k))

def shape_sucs(+n: Nat, +sb: Sb, +d: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +R: Bk.Term, +p: Shape<sb, d, X, R>) -> Shape<sb, d, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, R)>:
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Sucs(n, s, u, R)), Mg.Term.loose(R), Sc.loose_sucs(n, s, u, R)) : Bo.True(Nat.is_le(_, Nat.add(d, Sb.out(sb))));
     lo_of(sb, d, X, R, p)),
    keeps_sucs(d, n, s, u, X, R, ke_of(sb, d, X, R, p))}

def good_sucs(+n: Nat, +sb: Sb, -d: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +R: Bk.Term, +p: Good<sb, d, X, R>) -> Good<sb, d, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, R)>:
  Good{
    (%Equal.sym(Bk.Term, Ev.Term.subst(Mg.Sucs(n, s, u, X), Sb.xs(sb), d), Mg.Sucs(n, s, u, Ev.Term.subst(X, Sb.xs(sb), d)), subst_sucs(n, s, u, X, Sb.xs(sb), d)) : {_ == Ev.Term.subst(Mg.Sucs(n, s, u, R), Sb.ys(sb), d) : Bk.Term};
     %Equal.sym(Bk.Term, Ev.Term.subst(Mg.Sucs(n, s, u, R), Sb.ys(sb), d), Mg.Sucs(n, s, u, Ev.Term.subst(R, Sb.ys(sb), d)), subst_sucs(n, s, u, R, Sb.ys(sb), d)) : {Mg.Sucs(n, s, u, Ev.Term.subst(X, Sb.xs(sb), d)) == _ : Bk.Term};
     Equal.cong(Bk.Term, Bk.Term, x => Mg.Sucs(n, s, u, x), Ev.Term.subst(X, Sb.xs(sb), d), Ev.Term.subst(R, Sb.ys(sb), d), eq_of(sb, d, X, R, p))),
    (%Equal.sym(Bool, Mg.Term.below(Mg.Sucs(n, s, u, X), 1n+Sb.top(sb)), Mg.Term.below(X, 1n+Sb.top(sb)), Sc.below_sucs(n, s, u, X, 1n+Sb.top(sb))) : Bo.True(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(Mg.Sucs(n, s, u, R), Sb.top(sb)))));
     %Equal.sym(Bool, Mg.Term.below(Mg.Sucs(n, s, u, R), Sb.top(sb)), Mg.Term.below(R, Sb.top(sb)), Sc.below_sucs(n, s, u, R, Sb.top(sb))) : Bo.True(Bool.or(Sb.any(sb), Imp(Mg.Term.below(X, 1n+Sb.top(sb)), _)));
     be_of(sb, d, X, R, p))}

# The indexes that the parts need
# -------------------------------

def add_out(q: Nat, +d: Nat, +o: Nat, -a: Nat, h: Bo.True(Nat.is_le(a, Nat.add(q, Nat.add(d, o))))) -> Bo.True(Nat.is_le(a, Nat.add(Nat.add(q, d), o))):
  %Equal.sym(Nat, Nat.add(Nat.add(q, d), o), Nat.add(q, Nat.add(d, o)), K.add.assoc(q, d, o)) : Bo.True(Nat.is_le(a, _))
  h

# X needs at most the indexes of d binders and i more
def Needs(-X: Bk.Term, d: Nat, i: Nat) -> Data:
  Bo.True(Nat.is_le(Mg.Term.loose(X), Nat.add(d, i)))

def needs1(+k: Nat, f: Bo.True(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, +d: Nat, +i: Nat, h: Needs(Mg.Made1(N, k, m, a, X), d, i)) -> Needs(X, Nat.add(Sl.Dep(k), d), i):
  add_out(Sl.Dep(k), d, i, Mg.Term.loose(X),
    Tm.le_sub(Sl.Dep(k), Mg.Term.loose(X), Nat.add(d, i),
      (%Tm.loose1(k, N, m, a, X, f) : Bo.True(Nat.is_le(_, Nat.add(d, i))); h)))

def needs2(+k: Nat, f: Bo.True(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, +Y: Bk.Term, +d: Nat, +i: Nat, h: Needs(Mg.Made2(N, k, m, a, X, Y), d, i)) -> K.P2(Needs(X, d, i), Needs(Y, Nat.add(Sl.Dep(k), d), i)):
  +g = {%Tm.loose2(k, N, m, a, X, Y, f) : Bo.True(Nat.is_le(_, Nat.add(d, i))); h : Bo.True(Nat.is_le(Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k))), Nat.add(d, i)))}
  (Tm.most_l(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k)), Nat.add(d, i), g),
   add_out(Sl.Dep(k), d, i, Mg.Term.loose(Y), Tm.le_sub(Sl.Dep(k), Mg.Term.loose(Y), Nat.add(d, i), Tm.most_r(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k)), Nat.add(d, i), g))))

def needs3(+k: Nat, f: Bo.True(Tm.Three(k)), +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term, +d: Nat, +i: Nat, h: Needs(Mg.Made3(k, X, Y, Z), d, i)) -> K.P2(Needs(X, d, i), K.P2(Needs(Y, Nat.add(Sl.Dep(k), d), i), Needs(Z, d, i))):
  +xy = Mg.Most(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k)))
  +g = {%Tm.loose3(k, X, Y, Z, f) : Bo.True(Nat.is_le(_, Nat.add(d, i))); h : Bo.True(Nat.is_le(Mg.Most(xy, Mg.Term.loose(Z)), Nat.add(d, i)))}
  +g2 = Tm.most_l(xy, Mg.Term.loose(Z), Nat.add(d, i), g)
  (Tm.most_l(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k)), Nat.add(d, i), g2),
   (add_out(Sl.Dep(k), d, i, Mg.Term.loose(Y), Tm.le_sub(Sl.Dep(k), Mg.Term.loose(Y), Nat.add(d, i), Tm.most_r(Mg.Term.loose(X), Nat.sub(Mg.Term.loose(Y), Sl.Dep(k)), Nat.add(d, i), g2))),
    Tm.most_r(xy, Mg.Term.loose(Z), Nat.add(d, i), g)))

# A term that the store made
# --------------------------

def shape_made(+sb: Sb, +d: Nat, -X: Bk.Term, -R: Bk.Term, -T: Bk.Term, p: Shape<sb, d, X, R>, g: Sl.Made<T, R>) -> Shape<sb, d, X, T>:
  match g:
    case Sl.Made.is{e}:
      %Equal.sym(Bk.Term, T, R, e) : Shape<sb, d, X, _>
      p
    case Sl.Made.rfl{e}:
      %Equal.sym(Bk.Term, T, Bk.Term.Rfl{}, e) : Shape<sb, d, X, _>
      shape_low(sb, d, X, Bk.Term.Rfl{}, {==})

def good_made(-m: St.M, -sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, -T: Bk.Term, p: St.May<m, Good<sb, d, X, R>>, g: St.May<m, {T == R : Bk.Term}>) -> St.May<m, Good<sb, d, X, T>>:
  match p g:
    case St.May.dead{e} _:
      St.May.dead{e}
    case St.May.yes{_} St.May.dead{e}:
      St.May.dead{e}
    case St.May.yes{p} St.May.yes{e}:
      St.May.yes{%Equal.sym(Bk.Term, T, R, e) : Good<sb, d, X, _>; p}
