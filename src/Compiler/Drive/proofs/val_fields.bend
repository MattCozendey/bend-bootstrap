# Drive: the fields of a constructor of K
# =======================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ./den.bend as D
import ./rel.bend as R
import ./val_spec.bend as S
import ./val_kit.bend as K
import ../../../Shared/proofs/kit.bend as Q
import ../../../Shared/proofs/lin.bend as L

# no fields: the label ()
def end.use(ok: Bool, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Cd.Val.fields.end(ok), x), f: @+a: Q.Yes(ok) -> G(Cd.Val.nil{})) -> G(x):
  match ok:
    case True{}:
      K.is.use(Cd.Val.nil{}, G, x, h, f({==}))
    case False{}:
      K.no.use(G(x), x, h)

# a live pair and the fields after it
def more.use(dead: Bool, -a: Cd.Val, r: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(Cd.Val.fields.con(dead, a, r), x),
  f: @+d: Q.No(dead) -> @+ys: Cd.Val -> @+e: R.Is(r, ys) -> G(Cd.Val.con{a, ys})) -> G(x):
  match dead r:
    case False{} Some{+ys}:
      K.is.use(Cd.Val.con{a, ys}, G, x, h, f({==}, ys, {==}))
    case _ None{}:
      K.no.use(G(x), x, h)
    case True{} Some{_}:
      K.no.use(G(x), x, h)
def count.end(ok: Bool, h: Q.Yes(ok)) -> {R.K.count.end(ok) == Some{0n} : Maybe<&2, Nat>}:
  match ok:
    case True{}:
      {==}
    case False{}:
      Q.ff({None{} == Some{0n} : Maybe<&2, Nat>}, h)

def fields.count(+n: Nat, +m: Nat, +t: Cd.Val, -xs: Cd.Val, +h: R.Is(Cd.Val.fields(n, t), xs), l: Q.Yes(Nat.is_le(n, m))) -> {R.K.count(m, t) == Some{n} : Maybe<&2, Nat>}:
  match n m t:
    case 0n 0n Cd.Val.lab{_}:
      end.use(Cd.Val.is_unit(t), z => {R.K.count.end(Cd.Val.is_unit(t)) == Some{0n} : Maybe<&2, Nat>}, xs, h, e => count.end(Cd.Val.is_unit(t), e))
    case 0n 1n+_ Cd.Val.lab{_}:
      end.use(Cd.Val.is_unit(t), z => {R.K.count.end(Cd.Val.is_unit(t)) == Some{0n} : Maybe<&2, Nat>}, xs, h, e => count.end(Cd.Val.is_unit(t), e))
    case 0n _ Cd.Val.rfl{}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 0n _ Cd.Val.opq{}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 0n _ Cd.Val.tup{_, _, _}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 0n _ Cd.Val.fun{_, _, _}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 0n _ Cd.Val.exp{_, _}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 0n _ Cd.Val.pap{_, _, _}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 0n _ Cd.Val.nil{}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 0n _ Cd.Val.con{_, _}:
      K.no.use({R.K.count(m, t) == Some{0n} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.tup{u, a, b}:
      more.use(Cd.Quan.is_dead(u), a, Cd.Val.fields(p, b), z => {R.K.count(1n+q, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h,
        d => ys => e => (%Equal.sym(Bool, Cd.Quan.is_dead(u), False{}, d) : {R.K.count.con(_, R.K.count(q, b)) == Some{1n+p} : Maybe<&2, Nat>}; %Equal.sym(Maybe<&2, Nat>, R.K.count(q, b), Some{p}, fields.count(p, q, b, ys, e, l)) : {R.K.count.con(False{}, _) == Some{1n+p} : Maybe<&2, Nat>}; {==}))
    case 1n+p 1n+q Cd.Val.lab{_}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.rfl{}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.opq{}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.fun{_, _, _}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.exp{_, _}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.pap{_, _, _}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.nil{}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 1n+q Cd.Val.con{_, _}:
      K.no.use({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, xs, h)
    case 1n+p 0n _:
      Q.ff({R.K.count(m, t) == Some{1n+p} : Maybe<&2, Nat>}, l)

def S.fields.count(n, m, t, xs, h, l):
  fields.count(n, m, t, xs, h, l)

def S.fields.one(n, m, t, xs, ys, h, g):
  +k = Nat.add(n, m)
  Q.some.inj(Nat, n, m, (%fields.count(n, k, t, xs, h, Q.le.add(n, m)) : {_ == Some{m} : Maybe<&2, Nat>}; fields.count(m, k, t, ys, g, L.le.up(n, m))))

# how many values the list xs has
def Val.length(xs: Cd.Val) -> Nat:
  match xs:
    case Cd.Val.con{_, b}:
      1n+Val.length(b)
    case _:
      0n

# the pairs of the terms xs are these fields
def row.fields(xs: Cd.Val, +t: Q.Yes(Ks.Val.are_terms(xs))) -> R.Is(Cd.Val.fields(Val.length(xs), D.K.row(xs)), xs):
  match xs:
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.con{+a, +b}:
      %Equal.sym(Maybe<&2, Cd.Val>, Cd.Val.fields(Val.length(b), D.K.row(b)), Some{b}, row.fields(b, Q.and.r(Ks.Val.is_term(a), Ks.Val.are_terms(b), t))) :
        R.Is(Cd.Val.fields.con(False{}, a, _), xs)
      {==}
    case Cd.Val.lab{_}:
      Q.ff(R.Is(Cd.Val.fields(0n, D.K.row(xs)), xs), t)
    case Cd.Val.rfl{}:
      Q.ff(R.Is(Cd.Val.fields(0n, D.K.row(xs)), xs), t)
    case Cd.Val.opq{}:
      Q.ff(R.Is(Cd.Val.fields(0n, D.K.row(xs)), xs), t)
    case Cd.Val.tup{_, _, _}:
      Q.ff(R.Is(Cd.Val.fields(0n, D.K.row(xs)), xs), t)
    case Cd.Val.fun{_, _, _}:
      Q.ff(R.Is(Cd.Val.fields(0n, D.K.row(xs)), xs), t)
    case Cd.Val.exp{_, _}:
      Q.ff(R.Is(Cd.Val.fields(0n, D.K.row(xs)), xs), t)
    case Cd.Val.pap{_, _, _}:
      Q.ff(R.Is(Cd.Val.fields(0n, D.K.row(xs)), xs), t)

# more terms than n are more than n fields
def row.many(n: Nat, xs: Cd.Val, h: Q.Yes(Nat.is_lt(n, Val.length(xs)))) -> {R.K.count(n, D.K.row(xs)) == None{} : Maybe<&2, Nat>}:
  match n xs:
    case 0n Cd.Val.con{_, _}:
      {==}
    case 1n+(+p) Cd.Val.con{_, +b}:
      %Equal.sym(Maybe<&2, Nat>, R.K.count(p, D.K.row(b)), None{}, row.many(p, b, h)) : {R.K.count.con(False{}, _) == None{} : Maybe<&2, Nat>}
      {==}
    case 0n Cd.Val.lab{_}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.rfl{}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.opq{}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.tup{_, _, _}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.fun{_, _, _}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.exp{_, _}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.pap{_, _, _}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 0n Cd.Val.nil{}:
      Q.ff({R.K.count(0n, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.lab{_}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.rfl{}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.opq{}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.tup{_, _, _}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.fun{_, _, _}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.exp{_, _}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.pap{_, _, _}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
    case 1n+(+p) Cd.Val.nil{}:
      Q.ff({R.K.count(1n+p, Cd.Val.lab{Cd.Name.unit()}) == None{} : Maybe<&2, Nat>}, h)
