# Kinds: values of an environment
# ===============================

import Base
import ../impl.bend as Cd
import ./kinds.bend as K

# Nothing and something
# ---------------------

def some.is(-A: Data, m: Maybe<&2, A>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def some.no(-A: Data, -G: Type, -x: A, e: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  Empty.absurd(G, (%Equal.sym(Maybe<&2, A>, None{}, Some{x}, e) : some.is(A, _); Unit{} : Empty))

def some.or(-A: Data, x: A, m: Maybe<&2, A>) -> A:
  match m:
    case Some{y}:
      y
    case None{}:
      x

def some.eq(-A: Data, -x: A, -y: A, e: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => some.or(A, x, m), Some{x}, Some{y}, e)

# what With holds for
def Sorted(-m: Maybe<&2, List<&2, K.Sort>>, -f: List<&2, K.Sort> -> Data) -> Data:
  Sigma<&2, &2, List<&2, K.Sort>, vs => K.P2({m == Some{vs} : Maybe<&2, List<&2, K.Sort>>}, f(vs))>

def with.inv(m: Maybe<&2, List<&2, K.Sort>>, -f: List<&2, K.Sort> -> Data, h: K.With(m, f)) -> Sorted(m, f):
  match m:
    case Some{+vs}:
      (vs, {==}, h)
    case None{}:
      Empty.absurd(Sorted(None{}, f), h)

# Levels
# ------

# the maybe value v is there, and has the shape s
def Got(-v: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -s: K.Shape) -> Data:
  Sigma<&2, &2, Cd.Val, x => K.P2({v == Some{x} : Maybe<&2, Cd.Val>}, K.Wf(x, kd, s))>

def one.eq(-x: Cd.Val, -kd: List<&2, Cd.Def>, -j: K.Sort, -k: K.Sort, e: {j == k : K.Sort}, h: K.Wf(x, kd, K.Shape.one{j})) -> K.Wf(x, kd, K.Shape.one{k}):
  %e : K.Wf(x, kd, K.Shape.one{_})
  h

def at.wf(e: Cd.Val, i: Nat, -kd: List<&2, Cd.Def>, ks: List<&2, K.Sort>, -k: K.Sort, h: K.Wf(e, kd, K.Shape.env{ks}), g: {K.Sorts.at(ks, i) == Some{k} : Maybe<&2, K.Sort>}) ->
  Got(Cd.Val.at(e, i), kd, K.Shape.one{k}):
  match e:
    case Cd.Val.con{+a, +b}:
      match i:
        case 0n:
          match ks:
            case Con{j, js}:
              (ha, _) = h
              (a, {==}, one.eq(a, kd, j, k, some.eq(K.Sort, j, k, g), ha))
            case Nil{}:
              Empty.absurd(Got(Some{a}, kd, K.Shape.one{k}), h)
        case 1n+p:
          match ks:
            case Con{j, js}:
              (_, hb) = h
              at.wf(b, p, kd, js, k, hb, g)
            case Nil{}:
              Empty.absurd(Got(Cd.Val.at(b, p), kd, K.Shape.one{k}), h)
    case Cd.Val.nil{}:
      match ks:
        case Nil{}:
          some.no(K.Sort, Got(None{}, kd, K.Shape.one{k}), k, g)
        case Con{_, _}:
          Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)
    case Cd.Val.lab{_}:
      Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)
    case Cd.Val.opq{}:
      Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(Got(None{}, kd, K.Shape.one{k}), h)

# one value more
def snoc.wf(e: Cd.Val, +x: Cd.Val, -kd: List<&2, Cd.Def>, ks: List<&2, K.Sort>, -k: K.Sort, h: K.Wf(e, kd, K.Shape.env{ks}), g: K.Wf(x, kd, K.Shape.one{k})) ->
  K.Wf(Cd.Val.snoc(e, x), kd, K.Shape.env{K.Sorts.snoc(ks, k)}):
  match e:
    case Cd.Val.con{+a, +b}:
      match ks:
        case Con{j, js}:
          (ha, hb) = h
          (ha, snoc.wf(b, x, kd, js, k, hb, g))
        case Nil{}:
          Empty.absurd(K.Wf(Cd.Val.con{a, Cd.Val.snoc(b, x)}, kd, K.Shape.env{[k]}), h)
    case Cd.Val.nil{}:
      match ks:
        case Nil{}:
          (g, Unit{})
        case Con{j, js}:
          Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{Con{j, K.Sorts.snoc(js, k)}}), h)
    case Cd.Val.lab{_}:
      Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{K.Sorts.snoc(ks, k)}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{K.Sorts.snoc(ks, k)}), h)
    case Cd.Val.opq{}:
      Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{K.Sorts.snoc(ks, k)}), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{K.Sorts.snoc(ks, k)}), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{K.Sorts.snoc(ks, k)}), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{K.Sorts.snoc(ks, k)}), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(K.Wf(Cd.Val.con{x, Cd.Val.nil{}}, kd, K.Shape.env{K.Sorts.snoc(ks, k)}), h)

# the values of e, then those of xs
def append.wf(e: Cd.Val, +xs: Cd.Val, -kd: List<&2, Cd.Def>, ks: List<&2, K.Sort>, -js: List<&2, K.Sort>, h: K.Wf(e, kd, K.Shape.env{ks}), g: K.Wf(xs, kd, K.Shape.env{js})) ->
  K.Wf(Cd.Val.append(e, xs), kd, K.Shape.env{K.Sorts.append(ks, js)}):
  match e:
    case Cd.Val.con{+a, +b}:
      match ks:
        case Con{i, it}:
          (ha, hb) = h
          (ha, append.wf(b, xs, kd, it, js, hb, g))
        case Nil{}:
          Empty.absurd(K.Wf(Cd.Val.con{a, Cd.Val.append(b, xs)}, kd, K.Shape.env{js}), h)
    case Cd.Val.nil{}:
      match ks:
        case Nil{}:
          g
        case Con{i, it}:
          Empty.absurd(K.Wf(xs, kd, K.Shape.env{Con{i, K.Sorts.append(it, js)}}), h)
    case Cd.Val.lab{_}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.env{K.Sorts.append(ks, js)}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.env{K.Sorts.append(ks, js)}), h)
    case Cd.Val.opq{}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.env{K.Sorts.append(ks, js)}), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.env{K.Sorts.append(ks, js)}), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.env{K.Sorts.append(ks, js)}), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.env{K.Sorts.append(ks, js)}), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.env{K.Sorts.append(ks, js)}), h)

# the same for lists of terms
def list.wf(e: Cd.Val, +xs: Cd.Val, -kd: List<&2, Cd.Def>, h: K.Wf(e, kd, K.Shape.one{K.Sort.list{}}), g: K.Wf(xs, kd, K.Shape.one{K.Sort.list{}})) ->
  K.Wf(Cd.Val.append(e, xs), kd, K.Shape.one{K.Sort.list{}}):
  match e:
    case Cd.Val.con{+a, +b}:
      (ha, hb) = h
      (ha, list.wf(b, xs, kd, hb, g))
    case Cd.Val.nil{}:
      g
    case Cd.Val.lab{_}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h)
    case Cd.Val.opq{}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(K.Wf(xs, kd, K.Shape.one{K.Sort.list{}}), h)

# Atoms
# -----

def glo.wf(d: Maybe<&2, Cd.Def>, -kd: List<&2, Cd.Def>, -k: K.Sort, g: {K.Sort.glo(d) == Some{k} : Maybe<&2, K.Sort>}) -> Got(Cd.Val.glo(d), kd, K.Shape.one{k}):
  match d:
    case Some{Cd.Def.fun{+n, +e, +c}}:
      (Cd.Val.pap{n, e, Cd.Val.nil{}}, {==}, one.eq(Cd.Val.pap{n, e, Cd.Val.nil{}}, kd, K.Sort.term{}, k, some.eq(K.Sort, K.Sort.term{}, k, g), Unit{}))
    case Some{Cd.Def.run{_, _}}:
      some.no(K.Sort, Got(None{}, kd, K.Shape.one{k}), k, g)
    case None{}:
      some.no(K.Sort, Got(None{}, kd, K.Shape.one{k}), k, g)

# an atom has a value, of its sort
def atom.wf(a: Cd.Atom, +kd: List<&2, Cd.Def>, +e: Cd.Val, +ks: List<&2, K.Sort>, -k: K.Sort, h: K.Wf(e, kd, K.Shape.env{ks}), g: K.As(a, kd, ks, k)) ->
  Got(Cd.Atom.val(kd, e, a), kd, K.Shape.one{k}):
  match a:
    case Cd.Atom.loc{i}:
      at.wf(e, i, kd, ks, k, h, g)
    case Cd.Atom.lab{+n}:
      (Cd.Val.lab{n}, {==}, one.eq(Cd.Val.lab{n}, kd, K.Sort.term{}, k, some.eq(K.Sort, K.Sort.term{}, k, g), Unit{}))
    case Cd.Atom.rfl{}:
      (Cd.Val.rfl{}, {==}, one.eq(Cd.Val.rfl{}, kd, K.Sort.term{}, k, some.eq(K.Sort, K.Sort.term{}, k, g), Unit{}))
    case Cd.Atom.opq{}:
      (Cd.Val.opq{}, {==}, one.eq(Cd.Val.opq{}, kd, K.Sort.term{}, k, some.eq(K.Sort, K.Sort.term{}, k, g), Unit{}))
    case Cd.Atom.nil{}:
      (Cd.Val.nil{}, {==}, one.eq(Cd.Val.nil{}, kd, K.Sort.list{}, k, some.eq(K.Sort, K.Sort.list{}, k, g), Unit{}))
    case Cd.Atom.glo{+n}:
      glo.wf(Cd.Def.find(kd, n), kd, k, g)
    case Cd.Atom.bad{}:
      (Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, {==},
        one.eq(Cd.Val.exp{Cd.Code.stuck{}, Cd.Val.nil{}}, kd, K.Sort.term{}, k, some.eq(K.Sort, K.Sort.term{}, k, g), (Nil{}, Unit{}, Unit{})))

# Lists of atoms
# --------------

def Parts(-ma: Maybe<&2, K.Sort>, -mr: Maybe<&2, List<&2, K.Sort>>, -vs: List<&2, K.Sort>) -> Data:
  Sigma<&2, &2, K.Sort, x => Sigma<&2, &2, List<&2, K.Sort>, xs =>
    K.P3({ma == Some{x} : Maybe<&2, K.Sort>}, {mr == Some{xs} : Maybe<&2, List<&2, K.Sort>>}, {Con{x, xs} == vs : List<&2, K.Sort>})>>

def parts(ma: Maybe<&2, K.Sort>, mr: Maybe<&2, List<&2, K.Sort>>, -vs: List<&2, K.Sort>, g: {K.Atoms.sorts.con(ma, mr) == Some{vs} : Maybe<&2, List<&2, K.Sort>>}) -> Parts(ma, mr, vs):
  match ma mr:
    case Some{+x} Some{+xs}:
      (x, xs, {==}, {==}, some.eq(List<&2, K.Sort>, Con{x, xs}, vs, g))
    case Some{+x} None{}:
      some.no(List<&2, K.Sort>, Parts(Some{x}, None{}, vs), vs, g)
    case None{} +m:
      some.no(List<&2, K.Sort>, Parts(None{}, m, vs), vs, g)

def env.eq(-x: Cd.Val, -kd: List<&2, Cd.Def>, -js: List<&2, K.Sort>, -ks: List<&2, K.Sort>, e: {js == ks : List<&2, K.Sort>}, h: K.Wf(x, kd, K.Shape.env{js})) -> K.Wf(x, kd, K.Shape.env{ks}):
  %e : K.Wf(x, kd, K.Shape.env{_})
  h

def vals.con(-a: Maybe<&2, Cd.Val>, -r: Maybe<&2, Cd.Val>, -x: Cd.Val, -xs: Cd.Val, e: {a == Some{x} : Maybe<&2, Cd.Val>}, g: {r == Some{xs} : Maybe<&2, Cd.Val>}) ->
  {Cd.Atom.vals.con(a, r) == Some{Cd.Val.con{x, xs}} : Maybe<&2, Cd.Val>}:
  %Equal.sym(Maybe<&2, Cd.Val>, a, Some{x}, e) : {Cd.Atom.vals.con(_, r) == Some{Cd.Val.con{x, xs}} : Maybe<&2, Cd.Val>}
  %Equal.sym(Maybe<&2, Cd.Val>, r, Some{xs}, g) : {Cd.Atom.vals.con(Some{x}, _) == Some{Cd.Val.con{x, xs}} : Maybe<&2, Cd.Val>}
  {==}

def got.con(-a: Maybe<&2, Cd.Val>, -r: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -x: K.Sort, -xs: List<&2, K.Sort>, ga: Got(a, kd, K.Shape.one{x}), gr: Got(r, kd, K.Shape.env{xs})) ->
  Got(Cd.Atom.vals.con(a, r), kd, K.Shape.env{Con{x, xs}}):
  (+va, qa, wa) = ga
  (+vr, qr, wr) = gr
  (Cd.Val.con{va, vr}, vals.con(a, r, va, vr, qa, qr), (wa, wr))

def got.list(-a: Maybe<&2, Cd.Val>, -r: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, ga: Got(a, kd, K.Shape.one{K.Sort.term{}}), gr: Got(r, kd, K.Shape.one{K.Sort.list{}})) ->
  Got(Cd.Atom.vals.con(a, r), kd, K.Shape.one{K.Sort.list{}}):
  (+va, qa, wa) = ga
  (+vr, qr, wr) = gr
  (Cd.Val.con{va, vr}, vals.con(a, r, va, vr, qa, qr), (wa, wr))

def got.env(-m: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -js: List<&2, K.Sort>, -ks: List<&2, K.Sort>, e: {js == ks : List<&2, K.Sort>}, h: Got(m, kd, K.Shape.env{js})) -> Got(m, kd, K.Shape.env{ks}):
  %e : Got(m, kd, K.Shape.env{_})
  h

def atoms.con(+a: Cd.Atom, -rest: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +e: Cd.Val, +ks: List<&2, K.Sort>, -vs: List<&2, K.Sort>, h: K.Wf(e, kd, K.Shape.env{ks}),
  p: Parts(K.Atom.sort(a, kd, ks), K.Atoms.sorts(rest, kd, ks), vs), ih: @-xs: List<&2, K.Sort> -> {K.Atoms.sorts(rest, kd, ks) == Some{xs} : Maybe<&2, List<&2, K.Sort>>} -> Got(Cd.Atom.vals(kd, e, rest), kd, K.Shape.env{xs})) ->
  Got(Cd.Atom.vals.con(Cd.Atom.val(kd, e, a), Cd.Atom.vals(kd, e, rest)), kd, K.Shape.env{vs}):
  (x, xs, ea, er, ev) = p
  got.env(Cd.Atom.vals.con(Cd.Atom.val(kd, e, a), Cd.Atom.vals(kd, e, rest)), kd, Con{x, xs}, vs, ev,
    got.con(Cd.Atom.val(kd, e, a), Cd.Atom.vals(kd, e, rest), kd, x, xs, atom.wf(a, kd, e, ks, x, h, ea), ih(xs, er)))

# the values of the atoms as are an environment of their sorts
def atoms.wf(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +e: Cd.Val, +ks: List<&2, K.Sort>, -vs: List<&2, K.Sort>, +h: K.Wf(e, kd, K.Shape.env{ks}),
  g: {K.Atoms.sorts(as, kd, ks) == Some{vs} : Maybe<&2, List<&2, K.Sort>>}) -> Got(Cd.Atom.vals(kd, e, as), kd, K.Shape.env{vs}):
  match as:
    case Nil{}:
      (Cd.Val.nil{}, {==}, env.eq(Cd.Val.nil{}, kd, Nil{}, vs, some.eq(List<&2, K.Sort>, Nil{}, vs, g), Unit{}))
    case Con{+a, +rest}:
      atoms.con(a, rest, kd, e, ks, vs, h, parts(K.Atom.sort(a, kd, ks), K.Atoms.sorts(rest, kd, ks), vs, g), xs => er => atoms.wf(rest, kd, e, ks, xs, h, er))

# the values of terms are a list of terms
def terms.wf(as: List<&2, Cd.Atom>, +kd: List<&2, Cd.Def>, +e: Cd.Val, +ks: List<&2, K.Sort>, +h: K.Wf(e, kd, K.Shape.env{ks}), g: K.Terms(as, kd, ks)) ->
  Got(Cd.Atom.vals(kd, e, as), kd, K.Shape.one{K.Sort.list{}}):
  match as:
    case Nil{}:
      (Cd.Val.nil{}, {==}, Unit{})
    case Con{+a, +rest}:
      (ga, gr) = g
      got.list(Cd.Atom.val(kd, e, a), Cd.Atom.vals(kd, e, rest), kd, atom.wf(a, kd, e, ks, K.Sort.term{}, h, ga), terms.wf(rest, kd, e, ks, h, gr))

# Fields
# ------

# the fields of a constructor are n terms
def Flds(m: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, n: Nat) -> Data:
  match m:
    case Some{xs}:
      K.Wf(xs, kd, K.Shape.env{K.Sorts.terms(n)})
    case None{}:
      Unit

def flds.end(b: Bool, -kd: List<&2, Cd.Def>) -> Flds(Cd.Val.fields.end(b), kd, 0n):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

def flds.con(dead: Bool, +a: Cd.Val, r: Maybe<&2, Cd.Val>, -kd: List<&2, Cd.Def>, -p: Nat, h: K.Wf(a, kd, K.Shape.one{K.Sort.term{}}), g: Flds(r, kd, p)) ->
  Flds(Cd.Val.fields.con(dead, a, r), kd, 1n+p):
  match dead r:
    case False{} Some{xs}:
      (h, g)
    case False{} None{}:
      Unit{}
    case True{} _:
      Unit{}

def flds(n: Nat, v: Cd.Val, -kd: List<&2, Cd.Def>, h: K.Wf(v, kd, K.Shape.one{K.Sort.term{}})) -> Flds(Cd.Val.fields(n, v), kd, n):
  match n:
    case 0n:
      flds.end(Cd.Val.is_unit(v), kd)
    case 1n+ +p:
      match v:
        case Cd.Val.tup{q, +a, +b}:
          (ha, hb) = h
          flds.con(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b), kd, p, ha, flds(p, b, kd, hb))
        case Cd.Val.lab{_}:
          Unit{}
        case Cd.Val.rfl{}:
          Unit{}
        case Cd.Val.opq{}:
          Unit{}
        case Cd.Val.fun{_, _, _}:
          Unit{}
        case Cd.Val.exp{_, _}:
          Unit{}
        case Cd.Val.pap{_, _, _}:
          Unit{}
        case Cd.Val.nil{}:
          Unit{}
        case Cd.Val.con{_, _}:
          Unit{}
