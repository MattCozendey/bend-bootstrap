import Base
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/numop.bend as Q
import ../store.bend as S
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst_terms.bend as Tm
import ../../../Shared/proofs/split.bend as By
import ../../../Theory/proofs/act.bend as Ac
import ./store_suc.bend as Sto
import ./read_seek.bend as Re
import ../../../Shared/proofs/arith.bend as A1
import ../../../Shared/proofs/bools.bend as Bo

# What a map does to a term
# =========================
#
# R is what a map (E.Map) gives for X under d binders. The values es of the indexes: X with es is R. A
# variable v, which stands for V: R with V for the index 0 is X. Both are one equation, with a list of values
# on each side.

type Sb is Data:
  Sb.env{es: List<&2, Bk.Term>}
  Sb.pick{v: U32, top: U32, V: Bk.Term}

def Sb.xs(sb: Sb) -> List<&2, Bk.Term>:
  match sb:
    case Sb.env{es}:
      es
    case Sb.pick{_, _, _}:
      Nil{}

def Sb.ys(sb: Sb) -> List<&2, Bk.Term>:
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
      K.P2(K.Yes(Imp(Mg.Term.lacks(X, p), Mg.Term.lacks(R, p))), Keeps(p, X, R))

# at all times
type Shape<-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term> is Data:
  Shape{lo: K.Yes(Nat.is_le(Mg.Term.loose(R), Nat.add(d, Sb.out(sb)))), ke: Keeps(d, X, R)}

def Low(sb: Sb, X: Bk.Term, R: Bk.Term) -> Bool:
  +sb = sb
  Bool.or(Sb.any(sb), Imp(Mg.Term.below(X, 1n+Sb.top(sb)), Mg.Term.below(R, Sb.top(sb))))

# while there are steps
type Good<-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term> is Data:
  Good{
    eq: {Ev.Term.subst(X, Sb.xs(sb), d) == Ev.Term.subst(R, Sb.ys(sb), d) : Bk.Term},
    be: K.Yes(Low(sb, X, R))}

# Parts
# -----

def lo_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Shape<sb, d, X, R>) -> K.Yes(Nat.is_le(Mg.Term.loose(R), Nat.add(d, Sb.out(sb)))):
  match p:
    case Shape{lo, _}:
      lo

def ke_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Shape<sb, d, X, R>) -> Keeps(d, X, R):
  match p:
    case Shape{_, ke}:
      ke

def eq_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Good<sb, d, X, R>) -> {Ev.Term.subst(X, Sb.xs(sb), d) == Ev.Term.subst(R, Sb.ys(sb), d) : Bk.Term}:
  match p:
    case Good{eq, _}:
      eq

def be_of(-sb: Sb, -d: Nat, -X: Bk.Term, -R: Bk.Term, p: Good<sb, d, X, R>) -> K.Yes(Low(sb, X, R)):
  match p:
    case Good{_, be}:
      be

def imp_no(a: Bool, b: Bool, h: K.No(a)) -> K.Yes(Imp(a, b)):
  match a b:
    case True{} b:
      K.ff({Imp(a, b) == a : Bool}, Equal.sym(Bool, a, False{}, h))
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def imp_and(a: Bool, x: Bool, b: Bool, y: Bool, h: K.Yes(Imp(a, x)), g: K.Yes(Imp(b, y))) -> K.Yes(Imp(Bool.and(a, b), Bool.and(x, y))):
  match a x b y:
    case _ True{} True{} True{}:
      {==}
    case True{} True{} True{} False{}:
      K.ff({Imp(Bool.and(a, a), Bool.and(a, y)) == a : Bool}, g)
    case _ True{} False{} True{}:
      {==}
    case _ True{} False{} False{}:
      {==}
    case True{} False{} True{} True{}:
      K.ff({Imp(Bool.and(a, a), Bool.and(x, a)) == a : Bool}, h)
    case True{} False{} True{} False{}:
      K.ff({Imp(Bool.and(a, a), Bool.and(x, x)) == a : Bool}, h)
    case True{} False{} False{} True{}:
      K.ff({Imp(Bool.and(a, x), Bool.and(x, a)) == a : Bool}, h)
    case True{} False{} False{} False{}:
      K.ff({Imp(Bool.and(a, x), Bool.and(x, x)) == a : Bool}, h)
    case False{} True{} True{} False{}:
      K.ff({Imp(Bool.and(a, x), Bool.and(x, a)) == x : Bool}, g)
    case False{} False{} True{} True{}:
      {==}
    case False{} False{} True{} False{}:
      K.ff({Imp(Bool.and(a, b), Bool.and(a, a)) == b : Bool}, g)
    case False{} False{} False{} True{}:
      {==}
    case False{} False{} False{} False{}:
      {==}

def or_imp_and(c: Bool, a: Bool, x: Bool, b: Bool, y: Bool, h: K.Yes(Bool.or(c, Imp(a, x))), g: K.Yes(Bool.or(c, Imp(b, y)))) -> K.Yes(Bool.or(c, Imp(Bool.and(a, b), Bool.and(x, y)))):
  match c:
    case True{}:
      {==}
    case False{}:
      imp_and(a, x, b, y, h, g)
# What is kept
# ------------

def Kept(-X: Bk.Term, -R: Bk.Term, i: Nat) -> Data:
  +i = i
  K.Yes(Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)))

def keeps_all(d: Nat, +X: Bk.Term, +R: Bk.Term, +i: Nat, k: Keeps(d, X, R)) -> K.Yes(Imp(Nat.is_lt(i, d), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)))):
  match d:
    case 0n:
      imp_no(Nat.is_lt(i, 0n), Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), Equal.sym(Bool, False{}, Nat.is_lt(i, 0n), Equal.sym(Bool, Cmp.is_lt(Nat.cmp(i, 0n)), False{}, A1.lt.none(i))))
    case 1n++p:
      (here, rest) = k
      +t1 = Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i))
      By.bool.of(Nat.is_eq(i, p), e => K.Yes(Imp(Nat.is_lt(i, 1n+p), t1)), ee => Bo.or.l(t1, Bool.not(Nat.is_lt(i, 1n+p)), (%Equal.sym(Nat, i, p, K.eq.nat(i, p, ee)) : Kept(X, R, _); here)), ee => By.bool.of(Nat.is_lt(i, 1n+p), l => K.Yes(Imp(l, t1)), el => Bo.or.l(t1, Bool.not(True{}), Bo.or.unless(t1, Nat.is_lt(i, p), keeps_all(p, X, R, i, rest), Re.lt_before(i, p, el, ee))), el => imp_no(False{}, t1, {==})))

def keeps_get(+d: Nat, +X: Bk.Term, +R: Bk.Term, +i: Nat, h: K.Yes(Nat.is_lt(i, d)), k: Keeps(d, X, R)) -> Kept(X, R, i):
  Bo.or.unless(Imp(Mg.Term.lacks(X, i), Mg.Term.lacks(R, i)), Nat.is_lt(i, d), keeps_all(d, X, R, i, k), h)

def keeps_same(d: Nat, +X: Bk.Term) -> Keeps(d, X, X):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (By.bool(Mg.Term.lacks(X, p), a => K.Yes(Imp(a, a)), {==}, {==}), keeps_same(p, X))

# a term with no index keeps all
def keeps_low(d: Nat, -X: Bk.Term, +R: Bk.Term, +h: {Mg.Term.loose(R) == 0n : Nat}) -> Keeps(d, X, R):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (Bo.or.l(Mg.Term.lacks(R, p), Bool.not(Mg.Term.lacks(X, p)), Ac.lacks_high(R, p, (%Equal.sym(Nat, Mg.Term.loose(R), 0n, h) : K.Yes(Nat.is_le(_, p)); K.le.of_zero(p)))), keeps_low(p, X, R, h))

def keeps_var(d: Nat, +X: Bk.Term, +i: Nat, +h: K.Yes(Nat.is_le(d, i))) -> Keeps(d, X, Bk.Term.Var{i}):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (Bo.or.l(Bool.not(Nat.is_eq(i, p)), Bool.not(Mg.Term.lacks(X, p)), (%Q.neq.sym(p, i) : K.Yes(Bool.not(_)); (%Equal.sym(Bool, Nat.is_eq(p, i), False{}, K.lt.ne(p, i, K.le.lt(p, i, h))) : K.Yes(Bool.not(_)); {==}))), keeps_var(p, X, i, K.lt.weak(p, i, K.le.lt(p, i, h))))

def keeps1(+k: Nat, +f: K.Yes(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +X: Bk.Term, +R: Bk.Term, +d: Nat, e: Nat, +le: K.Yes(Nat.is_le(e, d)), +kx: Keeps(Nat.add(Sl.Dep(k), d), X, R)) -> Keeps(e, Mg.Made1(N, k, m, a, X), Mg.Made1(N, k, m2, a2, R)):
  match e:
    case 0n:
      Unit{}
    case 1n++p:
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Made1(N, k, m, a, X), p), Mg.Term.lacks(X, Nat.add(Sl.Dep(k), p)), Tm.lacks1(k, N, m, a, X, p, f)) : K.Yes(Imp(_, Mg.Term.lacks(Mg.Made1(N, k, m2, a2, R), p)));
        %Equal.sym(Bool, Mg.Term.lacks(Mg.Made1(N, k, m2, a2, R), p), Mg.Term.lacks(R, Nat.add(Sl.Dep(k), p)), Tm.lacks1(k, N, m2, a2, R, p, f)) : K.Yes(Imp(Mg.Term.lacks(X, Nat.add(Sl.Dep(k), p)), _));
        keeps_get(Nat.add(Sl.Dep(k), d), X, R, Nat.add(Sl.Dep(k), p), Sto.lt_plus(Sl.Dep(k), p, d, K.le.lt(p, d, le)), kx)),
       keeps1(k, f, N, m, a, m2, a2, X, R, d, p, K.lt.weak(p, d, K.le.lt(p, d, le)), kx))

def keeps2(+k: Nat, +f: K.Yes(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +d: Nat, e: Nat, +le: K.Yes(Nat.is_le(e, d)), +kx: Keeps(d, X, R), +ky: Keeps(Nat.add(Sl.Dep(k), d), Y, S)) -> Keeps(e, Mg.Made2(N, k, m, a, X, Y), Mg.Made2(N, k, m2, a2, R, S)):
  match e:
    case 0n:
      Unit{}
    case 1n++p:
      -t2 = Mg.Term.lacks(Mg.Made2(N, k, m2, a2, R, S), p)
      +i = Nat.add(Sl.Dep(k), p)
      -t1 = Bool.and(Mg.Term.lacks(X, p), Mg.Term.lacks(Y, i))
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Made2(N, k, m, a, X, Y), p), t1, Tm.lacks2(k, N, m, a, X, Y, p, f)) : K.Yes(Imp(_, t2));
        %Equal.sym(Bool, t2, Bool.and(Mg.Term.lacks(R, p), Mg.Term.lacks(S, i)), Tm.lacks2(k, N, m2, a2, R, S, p, f)) : K.Yes(Imp(t1, _));
        imp_and(Mg.Term.lacks(X, p), Mg.Term.lacks(R, p), Mg.Term.lacks(Y, i), Mg.Term.lacks(S, i),
          keeps_get(d, X, R, p, K.le.lt(p, d, le), kx),
          keeps_get(Nat.add(Sl.Dep(k), d), Y, S, i, Sto.lt_plus(Sl.Dep(k), p, d, K.le.lt(p, d, le)), ky))),
       keeps2(k, f, N, m, a, m2, a2, X, R, Y, S, d, p, K.lt.weak(p, d, K.le.lt(p, d, le)), kx, ky))

def keeps3(+k: Nat, +f: K.Yes(Tm.Three(k)), +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +Z: Bk.Term, +V: Bk.Term, +d: Nat, e: Nat, +le: K.Yes(Nat.is_le(e, d)), +kx: Keeps(d, X, R), +ky: Keeps(Nat.add(Sl.Dep(k), d), Y, S), +kz: Keeps(d, Z, V)) -> Keeps(e, Mg.Made3(k, X, Y, Z), Mg.Made3(k, R, S, V)):
  match e:
    case 0n:
      Unit{}
    case 1n++p:
      +t2 = K.le.lt(p, d, le)
      +i = Nat.add(Sl.Dep(k), p)
      -t1 = Bool.and(Mg.Term.lacks(X, p), Bool.and(Mg.Term.lacks(Y, i), Mg.Term.lacks(Z, p)))
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Made3(k, X, Y, Z), p), t1, Tm.lacks3(k, X, Y, Z, p, f)) : K.Yes(Imp(_, Mg.Term.lacks(Mg.Made3(k, R, S, V), p)));
        %Equal.sym(Bool, Mg.Term.lacks(Mg.Made3(k, R, S, V), p), Bool.and(Mg.Term.lacks(R, p), Bool.and(Mg.Term.lacks(S, i), Mg.Term.lacks(V, p))), Tm.lacks3(k, R, S, V, p, f)) : K.Yes(Imp(t1, _));
        imp_and(Mg.Term.lacks(X, p), Mg.Term.lacks(R, p), Bool.and(Mg.Term.lacks(Y, i), Mg.Term.lacks(Z, p)), Bool.and(Mg.Term.lacks(S, i), Mg.Term.lacks(V, p)),
          keeps_get(d, X, R, p, t2, kx),
          imp_and(Mg.Term.lacks(Y, i), Mg.Term.lacks(S, i), Mg.Term.lacks(Z, p), Mg.Term.lacks(V, p),
            keeps_get(Nat.add(Sl.Dep(k), d), Y, S, i, Sto.lt_plus(Sl.Dep(k), p, d, t2), ky),
            keeps_get(d, Z, V, p, t2, kz)))),
       keeps3(k, f, X, R, Y, S, Z, V, d, p, K.lt.weak(p, d, t2), kx, ky, kz))

# Shapes of the parts
# -------------------

def add_in(q: Nat, +d: Nat, +o: Nat, -a: Nat, h: K.Yes(Nat.is_le(a, Nat.add(Nat.add(q, d), o)))) -> K.Yes(Nat.is_le(a, Nat.add(q, Nat.add(d, o)))):
  %K.add.assoc(q, d, o) : K.Yes(Nat.is_le(a, _))
  h

# X stays
def shape_same(+sb: Sb, +d: Nat, +X: Bk.Term, h: K.Yes(Mg.is_le.of2(X, d))) -> Shape<sb, d, X, X>:
  Shape{K.le.trans(Mg.Term.loose(X), d, Nat.add(d, Sb.out(sb)), h, K.le.add(d, Sb.out(sb))), keeps_same(d, X)}

def shape_low(+sb: Sb, +d: Nat, -X: Bk.Term, +R: Bk.Term, +h: {Mg.Term.loose(R) == 0n : Nat}) -> Shape<sb, d, X, R>:
  Shape{(%Equal.sym(Nat, Mg.Term.loose(R), 0n, h) : K.Yes(Nat.is_le(_, Nat.add(d, Sb.out(sb)))); K.le.of_zero(Nat.add(d, Sb.out(sb)))), keeps_low(d, X, R, h)}

def shape2(+k: Nat, +f: K.Yes(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +p: Shape<sb, d, X, R>, +q: Shape<sb, Nat.add(Sl.Dep(k), d), Y, S>) -> Shape<sb, d, Mg.Made2(N, k, m, a, X, Y), Mg.Made2(N, k, m2, a2, R, S)>:
  +o = Nat.add(d, Sb.out(sb))
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Made2(N, k, m2, a2, R, S)), Nat.max(Mg.Term.loose(R), Sl.sub.Dep(S, k)), Tm.loose2(k, N, m2, a2, R, S, f)) : K.Yes(Nat.is_le(_, o));
     K.most_le(Mg.Term.loose(R), Sl.sub.Dep(S, k), o, lo_of(sb, d, X, R, p), K.sub_le(Sl.Dep(k), Mg.Term.loose(S), o, add_in(Sl.Dep(k), d, Sb.out(sb), Mg.Term.loose(S), lo_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q))))),
    keeps2(k, f, N, m, a, m2, a2, X, R, Y, S, d, d, K.le.refl(d), ke_of(sb, d, X, R, p), ke_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q))}
# What holds while there are steps
# --------------------------------


def good2(+k: Nat, +f: K.Yes(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +p: Good<sb, d, X, R>, +q: Good<sb, Nat.add(Sl.Dep(k), d), Y, S>) -> Good<sb, d, Mg.Made2(N, k, m, a, X, Y), Mg.Made2(N, k, m, a, R, S)>:
  -t2 = Mg.Made2(N, k, m, a, R, S)
  +e = Nat.add(Sl.Dep(k), d)
  -t1 = Mg.Made2(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), d), Ev.Term.subst(Y, Sb.xs(sb), e))
  +t = Sb.top(sb)
  -t3 = Bool.and(Mg.Term.below(X, 1n+t), Mg.Term.below(Y, 1n+t))
  Good{
    (%Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made2(N, k, m, a, X, Y), Sb.xs(sb), d), t1, Tm.subst2(k, N, m, a, X, Y, Sb.xs(sb), d, f)) : {_ == Ev.Term.subst(t2, Sb.ys(sb), d) : Bk.Term};
     %Equal.sym(Bk.Term, Ev.Term.subst(t2, Sb.ys(sb), d), Mg.Made2(N, k, m, a, Ev.Term.subst(R, Sb.ys(sb), d), Ev.Term.subst(S, Sb.ys(sb), e)), Tm.subst2(k, N, m, a, R, S, Sb.ys(sb), d, f)) : {t1 == _ : Bk.Term};
     %eq_of(sb, d, X, R, p) : {t1 == Mg.Made2(N, k, m, a, _, Ev.Term.subst(S, Sb.ys(sb), e)) : Bk.Term};
     %eq_of(sb, e, Y, S, q) : {t1 == Mg.Made2(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), d), _) : Bk.Term};
     {==}),
    (%Equal.sym(Bool, Mg.Term.below(Mg.Made2(N, k, m, a, X, Y), 1n+t), t3, Tm.below2(k, N, m, a, X, Y, 1n+t, f)) : K.Yes(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(t2, t))));
     %Equal.sym(Bool, Mg.Term.below(t2, t), Bool.and(Mg.Term.below(R, t), Mg.Term.below(S, t)), Tm.below2(k, N, m, a, R, S, t, f)) : K.Yes(Bool.or(Sb.any(sb), Imp(t3, _)));
     or_imp_and(Sb.any(sb), Mg.Term.below(X, 1n+t), Mg.Term.below(R, t), Mg.Term.below(Y, 1n+t), Mg.Term.below(S, t), be_of(sb, d, X, R, p), be_of(sb, e, Y, S, q)))}
def lacks_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +i: Nat) -> {Mg.Term.lacks(Mg.Sucs(n, s, u, X), i) == Mg.Term.lacks(X, i) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %Equal.sym(Bool, Mg.Term.lacks(Mg.Sucs(n, s, u, X), i), Mg.Term.lacks(X, i), lacks_sucs(n, s, u, X, i)) : {Bool.and(_, True{}) == Mg.Term.lacks(X, i) : Bool}
      K.and.t(Mg.Term.lacks(X, i))
def subst_sucs(n: Nat, -s: Mg.Name, -u: Mg.Name, -X: Bk.Term, -es: List<&2, Bk.Term>, -d: Nat) -> {Ev.Term.subst(Mg.Sucs(n, s, u, X), es, d) == Mg.Sucs(n, s, u, Ev.Term.subst(X, es, d)) : Bk.Term}:
  match n:
    case 0n:
      {==}
    case 1n++n:
      %subst_sucs(n, s, u, X, es, d) : {Mg.Suc(s, u, Ev.Term.subst(Mg.Sucs(n, s, u, X), es, d)) == Mg.Suc(s, u, _) : Bk.Term}
      {==}

def keeps_sucs(d: Nat, +n: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +R: Bk.Term, k: Keeps(d, X, R)) -> Keeps(d, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, R)):
  match d:
    case 0n:
      Unit{}
    case 1n++p:
      (h, k) = k
      ((%Equal.sym(Bool, Mg.Term.lacks(Mg.Sucs(n, s, u, X), p), Mg.Term.lacks(X, p), lacks_sucs(n, s, u, X, p)) : K.Yes(Imp(_, Mg.Term.lacks(Mg.Sucs(n, s, u, R), p)));
        %Equal.sym(Bool, Mg.Term.lacks(Mg.Sucs(n, s, u, R), p), Mg.Term.lacks(R, p), lacks_sucs(n, s, u, R, p)) : K.Yes(Imp(Mg.Term.lacks(X, p), _));
        h),
       keeps_sucs(p, n, s, u, X, R, k))

# The indexes that the parts need
# -------------------------------

def add_out(q: Nat, +d: Nat, +o: Nat, -a: Nat, h: K.Yes(Nat.is_le(a, Nat.add(q, Nat.add(d, o))))) -> K.Yes(Nat.is_le(a, Nat.add(Nat.add(q, d), o))):
  %Equal.sym(Nat, Nat.add(Nat.add(q, d), o), Nat.add(q, Nat.add(d, o)), K.add.assoc(q, d, o)) : K.Yes(Nat.is_le(a, _))
  h

# X needs at most the indexes of d binders and i more
def Needs(-X: Bk.Term, d: Nat, i: Nat) -> Data:
  K.Yes(Nat.is_le(Mg.Term.loose(X), Nat.add(d, i)))

def needs1(+k: Nat, f: K.Yes(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, +d: Nat, +i: Nat, h: Needs(Mg.Made1(N, k, m, a, X), d, i)) -> Needs(X, Nat.add(Sl.Dep(k), d), i):
  add_out(Sl.Dep(k), d, i, Mg.Term.loose(X),
    Ac.le_sub(Sl.Dep(k), Mg.Term.loose(X), Nat.add(d, i),
      (%Tm.loose1(k, N, m, a, X, f) : K.Yes(Nat.is_le(_, Nat.add(d, i))); h)))

def needs2(+k: Nat, f: K.Yes(Tm.Two(k)), -N: Mg.Names, -m: U32, -a: U32, +X: Bk.Term, +Y: Bk.Term, +d: Nat, +i: Nat, h: Needs(Mg.Made2(N, k, m, a, X, Y), d, i)) -> K.P2(Needs(X, d, i), Needs(Y, Nat.add(Sl.Dep(k), d), i)):
  +g = {%Tm.loose2(k, N, m, a, X, Y, f) : K.Yes(Nat.is_le(_, Nat.add(d, i))); h : K.Yes(Nat.is_le(Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k)), Nat.add(d, i)))}
  (K.most_l(Mg.Term.loose(X), Sl.sub.Dep(Y, k), Nat.add(d, i), g),
   add_out(Sl.Dep(k), d, i, Mg.Term.loose(Y), Ac.le_sub(Sl.Dep(k), Mg.Term.loose(Y), Nat.add(d, i), K.most_r(Mg.Term.loose(X), Sl.sub.Dep(Y, k), Nat.add(d, i), g))))

def needs3(+k: Nat, f: K.Yes(Tm.Three(k)), +X: Bk.Term, +Y: Bk.Term, +Z: Bk.Term, +d: Nat, +i: Nat, h: Needs(Mg.Made3(k, X, Y, Z), d, i)) -> K.P2(Needs(X, d, i), K.P2(Needs(Y, Nat.add(Sl.Dep(k), d), i), Needs(Z, d, i))):
  +xy = Nat.max(Mg.Term.loose(X), Sl.sub.Dep(Y, k))
  +g = {%Tm.loose3(k, X, Y, Z, f) : K.Yes(Nat.is_le(_, Nat.add(d, i))); h : K.Yes(Nat.is_le(Nat.max(xy, Mg.Term.loose(Z)), Nat.add(d, i)))}
  +g2 = K.most_l(xy, Mg.Term.loose(Z), Nat.add(d, i), g)
  (K.most_l(Mg.Term.loose(X), Sl.sub.Dep(Y, k), Nat.add(d, i), g2),
   (add_out(Sl.Dep(k), d, i, Mg.Term.loose(Y), Ac.le_sub(Sl.Dep(k), Mg.Term.loose(Y), Nat.add(d, i), K.most_r(Mg.Term.loose(X), Sl.sub.Dep(Y, k), Nat.add(d, i), g2))),
    K.most_r(xy, Mg.Term.loose(Z), Nat.add(d, i), g)))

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
    case St.May.dead{_} _:
      p
    case St.May.yes{_} St.May.dead{_}:
      g
    case St.May.yes{p} St.May.yes{e}:
      St.May.yes{%Equal.sym(Bk.Term, T, R, e) : Good<sb, d, X, _>; p}

def good3(+k: Nat, +f: K.Yes(Tm.Three(k)), +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +Z: Bk.Term, +V: Bk.Term, +p: Good<sb, d, X, R>, +q: Good<sb, Nat.add(Sl.Dep(k), d), Y, S>, +r: Good<sb, d, Z, V>) -> Good<sb, d, Mg.Made3(k, X, Y, Z), Mg.Made3(k, R, S, V)>:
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
    (%Equal.sym(Bool, Mg.Term.below(Mg.Made3(k, X, Y, Z), 1n+t), Bool.and(Mg.Term.below(X, 1n+t), Bool.and(Mg.Term.below(Y, 1n+t), Mg.Term.below(Z, 1n+t))), Tm.below3(k, X, Y, Z, 1n+t, f)) : K.Yes(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(Mg.Made3(k, R, S, V), t))));
     %Equal.sym(Bool, Mg.Term.below(Mg.Made3(k, R, S, V), t), Bool.and(Mg.Term.below(R, t), Bool.and(Mg.Term.below(S, t), Mg.Term.below(V, t))), Tm.below3(k, R, S, V, t, f)) : K.Yes(Bool.or(Sb.any(sb), Imp(Bool.and(Mg.Term.below(X, 1n+t), Bool.and(Mg.Term.below(Y, 1n+t), Mg.Term.below(Z, 1n+t))), _)));
     or_imp_and(Sb.any(sb), Mg.Term.below(X, 1n+t), Mg.Term.below(R, t), Bool.and(Mg.Term.below(Y, 1n+t), Mg.Term.below(Z, 1n+t)), Bool.and(Mg.Term.below(S, t), Mg.Term.below(V, t)), be_of(sb, d, X, R, p),
       or_imp_and(Sb.any(sb), Mg.Term.below(Y, 1n+t), Mg.Term.below(S, t), Mg.Term.below(Z, 1n+t), Mg.Term.below(V, t), be_of(sb, e, Y, S, q), be_of(sb, d, Z, V, r))))}

def shape3(+k: Nat, +f: K.Yes(Tm.Three(k)), +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +Y: Bk.Term, +S: Bk.Term, +Z: Bk.Term, +V: Bk.Term, +p: Shape<sb, d, X, R>, +q: Shape<sb, Nat.add(Sl.Dep(k), d), Y, S>, +r: Shape<sb, d, Z, V>) -> Shape<sb, d, Mg.Made3(k, X, Y, Z), Mg.Made3(k, R, S, V)>:
  +o = Nat.add(d, Sb.out(sb))
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Made3(k, R, S, V)), Nat.max(Nat.max(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k))), Mg.Term.loose(V)), Tm.loose3(k, R, S, V, f)) : K.Yes(Nat.is_le(_, o));
     K.most_le(Nat.max(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k))), Mg.Term.loose(V), o, K.most_le(Mg.Term.loose(R), Nat.sub(Mg.Term.loose(S), Sl.Dep(k)), o, lo_of(sb, d, X, R, p), K.sub_le(Sl.Dep(k), Mg.Term.loose(S), o, add_in(Sl.Dep(k), d, Sb.out(sb), Mg.Term.loose(S), lo_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q)))), lo_of(sb, d, Z, V, r))),
    keeps3(k, f, X, R, Y, S, Z, V, d, d, K.le.refl(d), ke_of(sb, d, X, R, p), ke_of(sb, Nat.add(Sl.Dep(k), d), Y, S, q), ke_of(sb, d, Z, V, r))}

def good1(+k: Nat, +f: K.Yes(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +p: Good<sb, Nat.add(Sl.Dep(k), d), X, R>) -> Good<sb, d, Mg.Made1(N, k, m, a, X), Mg.Made1(N, k, m, a, R)>:
  +e = Nat.add(Sl.Dep(k), d)
  Good{
    (%Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made1(N, k, m, a, X), Sb.xs(sb), d), Mg.Made1(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), e)), Tm.subst1(k, N, m, a, X, Sb.xs(sb), d, f)) : {_ == Ev.Term.subst(Mg.Made1(N, k, m, a, R), Sb.ys(sb), d) : Bk.Term};
     %Equal.sym(Bk.Term, Ev.Term.subst(Mg.Made1(N, k, m, a, R), Sb.ys(sb), d), Mg.Made1(N, k, m, a, Ev.Term.subst(R, Sb.ys(sb), e)), Tm.subst1(k, N, m, a, R, Sb.ys(sb), d, f)) : {Mg.Made1(N, k, m, a, Ev.Term.subst(X, Sb.xs(sb), e)) == _ : Bk.Term};
     Equal.cong(Bk.Term, Bk.Term, x => Mg.Made1(N, k, m, a, x), Ev.Term.subst(X, Sb.xs(sb), e), Ev.Term.subst(R, Sb.ys(sb), e), eq_of(sb, e, X, R, p))),
    (%Equal.sym(Bool, Mg.Term.below(Mg.Made1(N, k, m, a, X), 1n+Sb.top(sb)), Mg.Term.below(X, 1n+Sb.top(sb)), Tm.below1(k, N, m, a, X, 1n+Sb.top(sb), f)) : K.Yes(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(Mg.Made1(N, k, m, a, R), Sb.top(sb)))));
     %Equal.sym(Bool, Mg.Term.below(Mg.Made1(N, k, m, a, R), Sb.top(sb)), Mg.Term.below(R, Sb.top(sb)), Tm.below1(k, N, m, a, R, Sb.top(sb), f)) : K.Yes(Bool.or(Sb.any(sb), Imp(Mg.Term.below(X, 1n+Sb.top(sb)), _)));
     be_of(sb, e, X, R, p))}

def shape1(+k: Nat, +f: K.Yes(Tm.One(k)), -N: Mg.Names, -m: U32, -a: U32, -m2: U32, -a2: U32, +sb: Sb, +d: Nat, +X: Bk.Term, +R: Bk.Term, +p: Shape<sb, Nat.add(Sl.Dep(k), d), X, R>) -> Shape<sb, d, Mg.Made1(N, k, m, a, X), Mg.Made1(N, k, m2, a2, R)>:
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Made1(N, k, m2, a2, R)), Nat.sub(Mg.Term.loose(R), Sl.Dep(k)), Tm.loose1(k, N, m2, a2, R, f)) : K.Yes(Nat.is_le(_, Nat.add(d, Sb.out(sb))));
     K.sub_le(Sl.Dep(k), Mg.Term.loose(R), Nat.add(d, Sb.out(sb)), add_in(Sl.Dep(k), d, Sb.out(sb), Mg.Term.loose(R), lo_of(sb, Nat.add(Sl.Dep(k), d), X, R, p)))),
    keeps1(k, f, N, m, a, m2, a2, X, R, d, d, K.le.refl(d), ke_of(sb, Nat.add(Sl.Dep(k), d), X, R, p))}

def good_sucs(+n: Nat, +sb: Sb, -d: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +R: Bk.Term, +p: Good<sb, d, X, R>) -> Good<sb, d, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, R)>:
  Good{
    (%Equal.sym(Bk.Term, Ev.Term.subst(Mg.Sucs(n, s, u, X), Sb.xs(sb), d), Mg.Sucs(n, s, u, Ev.Term.subst(X, Sb.xs(sb), d)), subst_sucs(n, s, u, X, Sb.xs(sb), d)) : {_ == Ev.Term.subst(Mg.Sucs(n, s, u, R), Sb.ys(sb), d) : Bk.Term};
     %Equal.sym(Bk.Term, Ev.Term.subst(Mg.Sucs(n, s, u, R), Sb.ys(sb), d), Mg.Sucs(n, s, u, Ev.Term.subst(R, Sb.ys(sb), d)), subst_sucs(n, s, u, R, Sb.ys(sb), d)) : {Mg.Sucs(n, s, u, Ev.Term.subst(X, Sb.xs(sb), d)) == _ : Bk.Term};
     Equal.cong(Bk.Term, Bk.Term, x => Mg.Sucs(n, s, u, x), Ev.Term.subst(X, Sb.xs(sb), d), Ev.Term.subst(R, Sb.ys(sb), d), eq_of(sb, d, X, R, p))),
    (%Equal.sym(Bool, Mg.Term.below(Mg.Sucs(n, s, u, X), 1n+Sb.top(sb)), Mg.Term.below(X, 1n+Sb.top(sb)), Sto.below_sucs(n, s, u, X, 1n+Sb.top(sb))) : K.Yes(Bool.or(Sb.any(sb), Imp(_, Mg.Term.below(Mg.Sucs(n, s, u, R), Sb.top(sb)))));
     %Equal.sym(Bool, Mg.Term.below(Mg.Sucs(n, s, u, R), Sb.top(sb)), Mg.Term.below(R, Sb.top(sb)), Sto.below_sucs(n, s, u, R, Sb.top(sb))) : K.Yes(Bool.or(Sb.any(sb), Imp(Mg.Term.below(X, 1n+Sb.top(sb)), _)));
     be_of(sb, d, X, R, p))}

def shape_sucs(+n: Nat, +sb: Sb, +d: Nat, -s: Mg.Name, -u: Mg.Name, +X: Bk.Term, +R: Bk.Term, +p: Shape<sb, d, X, R>) -> Shape<sb, d, Mg.Sucs(n, s, u, X), Mg.Sucs(n, s, u, R)>:
  Shape{
    (%Equal.sym(Nat, Mg.Term.loose(Mg.Sucs(n, s, u, R)), Mg.Term.loose(R), Sto.loose_sucs(n, s, u, R)) : K.Yes(Nat.is_le(_, Nat.add(d, Sb.out(sb))));
     lo_of(sb, d, X, R, p)),
    keeps_sucs(d, n, s, u, X, R, ke_of(sb, d, X, R, p))}
