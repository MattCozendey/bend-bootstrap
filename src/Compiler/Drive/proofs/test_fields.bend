# Drive, tests: the fields of a constructor, seen from K
# ======================================================

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./val_kit.bend as K
import ./val_fields.bend as F
import ./val_norm.bend as No
import ./tab_names.bend as N

# Data
# ----

# v is Data, when the sort so says so
def Datas(so: Dr.Sort, -v: Cd.Val) -> Data:
  match so:
    case Dr.Sort.data{}:
      R.True(Cd.Val.is_data(v))
    case Dr.Sort.num{_}:
      R.True(Cd.Val.is_data(v))
    case _:
      Unit

def datas.of(so: Dr.Sort, -v: Cd.Val, h: R.True(Cd.Val.is_data(v))) -> Datas(so, v):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      h
    case Dr.Sort.num{_}:
      h

# what a proof for Data gives for each sort
def datas.map(so: Dr.Sort, -v: Cd.Val, -w: Cd.Val, h: Datas(so, v), f: R.True(Cd.Val.is_data(v)) -> R.True(Cd.Val.is_data(w))) -> Datas(so, w):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      f(h)
    case Dr.Sort.num{_}:
      f(h)

def datas.two(so: Dr.Sort, -v: Cd.Val, -u: Cd.Val, -w: Cd.Val, h: Datas(so, v), g: Datas(so, u), f: R.True(Cd.Val.is_data(v)) -> R.True(Cd.Val.is_data(u)) -> R.True(Cd.Val.is_data(w))) -> Datas(so, w):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      f(h, g)
    case Dr.Sort.num{_}:
      f(h, g)

# the live component of a pair that is Data
def live.data(dead: Bool, a: Bool, -b: Bool, d: {dead == False{} : Bool}, h: R.True(Bool.or(dead, a) && b)) -> R.True(a):
  match dead a:
    case False{} True{}:
      {==}
    case False{} False{}:
      K.and.l(False{}, b, h)
    case True{} a0:
      K.ft(R.True(a0), d)

def part.sorted(so: Dr.Sort, -at: Maybe<&2, Fl.Atom>, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, h: Datas(so, v)) -> R.Sorted(Dr.Sort.part(so), at, x, i, env, v):
  match so:
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      h
    case Dr.Sort.num{_}:
      h

# Lists of fields
# ---------------

# the values ys are those of terms, and Data when so says so
def Each(ys: Cd.Val, -so: Dr.Sort) -> Data:
  match ys:
    case Cd.Val.con{y, z}:
      R.P3(R.True(Ks.Val.is_clean(y)), Datas(so, y), Each(z, so))
    case Cd.Val.nil{}:
      Unit
    case _:
      Empty

def Each.first(-y: Cd.Val, -z: Cd.Val, -so: Dr.Sort, h: Each(Cd.Val.con{y, z}, so)) -> R.P2(R.True(Ks.Val.is_clean(y)), Datas(so, y)):
  (a, (b, _)) = h
  (a, b)

def Each.rest(-y: Cd.Val, -z: Cd.Val, -so: Dr.Sort, h: Each(Cd.Val.con{y, z}, so)) -> Each(z, so):
  (_, (_, c)) = h
  c

def Each.terms(ys: Cd.Val, -so: Dr.Sort, h: Each(ys, so)) -> R.True(Ks.Val.are_terms(ys)):
  match ys:
    case Cd.Val.con{+y, +z}:
      (a, (_, c)) = h
      K.and.i(Ks.Val.is_term(y), Ks.Val.are_terms(z), N.clean.term(y, a), Each.terms(z, so, c))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      Empty.absurd(R.True(False{}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(R.True(False{}), h)
    case Cd.Val.opq{}:
      Empty.absurd(R.True(False{}), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(R.True(False{}), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(R.True(False{}), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(R.True(False{}), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(R.True(False{}), h)

# the pairs of these fields
def Each.clean(ys: Cd.Val, -so: Dr.Sort, h: Each(ys, so)) -> R.True(Ks.Val.is_clean(D.K.row(ys))):
  match ys:
    case Cd.Val.con{+y, +z}:
      (a, (_, c)) = h
      K.and.i(Ks.Val.is_clean(y), Ks.Val.is_clean(D.K.row(z)), a, Each.clean(z, so, c))
    case Cd.Val.nil{}:
      {==}
    case Cd.Val.lab{_}:
      Empty.absurd(R.True(Ks.Val.is_clean(Cd.Val.lab{Cd.Name.unit()})), h)
    case Cd.Val.rfl{}:
      Empty.absurd(R.True(Ks.Val.is_clean(Cd.Val.lab{Cd.Name.unit()})), h)
    case Cd.Val.opq{}:
      Empty.absurd(R.True(Ks.Val.is_clean(Cd.Val.lab{Cd.Name.unit()})), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(R.True(Ks.Val.is_clean(Cd.Val.lab{Cd.Name.unit()})), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(R.True(Ks.Val.is_clean(Cd.Val.lab{Cd.Name.unit()})), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(R.True(Ks.Val.is_clean(Cd.Val.lab{Cd.Name.unit()})), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(R.True(Ks.Val.is_clean(Cd.Val.lab{Cd.Name.unit()})), h)

def Each.data(ys: Cd.Val, +so: Dr.Sort, h: Each(ys, so)) -> Datas(so, D.K.row(ys)):
  match ys:
    case Cd.Val.con{+y, +z}:
      (_, (b, c)) = h
      datas.two(so, y, D.K.row(z), Cd.Val.tup{Bk.Quan.Q1{}, y, D.K.row(z)}, b, Each.data(z, so, c), p => q => K.and.i(Cd.Val.is_data(y), Cd.Val.is_data(D.K.row(z)), p, q))
    case Cd.Val.nil{}:
      datas.of(so, Cd.Val.lab{Cd.Name.unit()}, {==})
    case Cd.Val.lab{_}:
      Empty.absurd(Datas(so, Cd.Val.lab{Cd.Name.unit()}), h)
    case Cd.Val.rfl{}:
      Empty.absurd(Datas(so, Cd.Val.lab{Cd.Name.unit()}), h)
    case Cd.Val.opq{}:
      Empty.absurd(Datas(so, Cd.Val.lab{Cd.Name.unit()}), h)
    case Cd.Val.tup{_, _, _}:
      Empty.absurd(Datas(so, Cd.Val.lab{Cd.Name.unit()}), h)
    case Cd.Val.fun{_, _, _}:
      Empty.absurd(Datas(so, Cd.Val.lab{Cd.Name.unit()}), h)
    case Cd.Val.exp{_, _}:
      Empty.absurd(Datas(so, Cd.Val.lab{Cd.Name.unit()}), h)
    case Cd.Val.pap{_, _, _}:
      Empty.absurd(Datas(so, Cd.Val.lab{Cd.Name.unit()}), h)

def Each.length(ys: Cd.Val, -so: Dr.Sort, h: Each(ys, so)) -> {D.Rho.length(D.Rho.of(ys)) == F.Val.length(ys) : Nat}:
  match ys:
    case Cd.Val.con{+y, +z}:
      (_, (_, c)) = h
      Equal.cong(Nat, Nat, n => 1n+n, D.Rho.length(D.Rho.of(z)), F.Val.length(z), Each.length(z, so, c))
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

def fields.tup(+p: Nat, +q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +so: Dr.Sort, -xs: Cd.Val, +c: R.True(Bool.and(Ks.Val.is_clean(a), Ks.Val.is_clean(b))), +d: Datas(so, Cd.Val.tup{q, a, b}), h: R.Is(Cd.Val.fields.con(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b)), xs),
  f: @y: Cd.Val -> R.True(Ks.Val.is_clean(b)) -> Datas(so, b) -> R.Is(Cd.Val.fields(p, b), y) -> Each(y, so)) -> Each(xs, so):
  F.more.use(Cd.Quan.is_dead(q), a, Cd.Val.fields(p, b), z => Each(z, so), xs, h, e => ys => g =>
    (K.and.l(Ks.Val.is_clean(a), Ks.Val.is_clean(b), c),
      (datas.map(so, Cd.Val.tup{q, a, b}, a, d, k => live.data(Cd.Quan.is_dead(q), Cd.Val.is_data(a), Cd.Val.is_data(b), e, k)),
        f(ys, K.and.r(Ks.Val.is_clean(a), Ks.Val.is_clean(b), c), datas.map(so, Cd.Val.tup{q, a, b}, b, d, k => K.and.r(Bool.or(Cd.Quan.is_dead(q), Cd.Val.is_data(a)), Cd.Val.is_data(b), k)), g))))

# the n fields of the value t, which is clean
def fields.each(n: Nat, t: Cd.Val, +so: Dr.Sort, -xs: Cd.Val, c: R.True(Ks.Val.is_clean(t)), d: Datas(so, t), h: R.Is(Cd.Val.fields(n, t), xs)) -> Each(xs, so):
  match n t:
    case 0n t0:
      F.end.use(Cd.Val.is_unit(t0), z => Each(z, so), xs, h, e => Unit{})
    case 1n+(+p) Cd.Val.tup{+q, +a, +b}:
      fields.tup(p, q, a, b, so, xs, c, d, h, y => c2 => d2 => g => fields.each(p, b, so, y, c2, d2, g))
    case 1n+p Cd.Val.lab{_}:
      K.no.use(Each(xs, so), xs, h)
    case 1n+p Cd.Val.rfl{}:
      K.no.use(Each(xs, so), xs, h)
    case 1n+p Cd.Val.opq{}:
      K.no.use(Each(xs, so), xs, h)
    case 1n+p Cd.Val.fun{_, _, _}:
      K.no.use(Each(xs, so), xs, h)
    case 1n+p Cd.Val.exp{_, _}:
      K.no.use(Each(xs, so), xs, h)
    case 1n+p Cd.Val.pap{_, _, _}:
      K.no.use(Each(xs, so), xs, h)
    case 1n+p Cd.Val.nil{}:
      K.no.use(Each(xs, so), xs, h)
    case 1n+p Cd.Val.con{_, _}:
      K.no.use(Each(xs, so), xs, h)

# Constructors
# ------------

def Ctor.name(m: Maybe<&2, R.Ctor>) -> List<&2, Word(8n)>:
  match m:
    case Some{R.Ctor{k, _}}:
      k
    case None{}:
      Nil{}

def Ctor.rest(m: Maybe<&2, R.Ctor>) -> Cd.Val:
  match m:
    case Some{R.Ctor{_, t}}:
      t
    case None{}:
      Cd.Val.nil{}

# a value that a case takes for the constructor k is a live pair of the label k
def view.tup(q: Bk.Quan, +j: List<&2, Word(8n)>, +z: Cd.Val, -k: List<&2, Word(8n)>, -t: Cd.Val, -G: Cd.Val -> Type, h: {R.K.view(Cd.Val.tup{q, Cd.Val.lab{j}, z}) == Some{R.Ctor{k, t}} : Maybe<&2, R.Ctor>},
  f: @+p: Bk.Quan -> @+d: {Cd.Quan.is_dead(p) == False{} : Bool} -> G(Cd.Val.tup{p, Cd.Val.lab{k}, t})) -> G(Cd.Val.tup{q, Cd.Val.lab{j}, z}):
  match q:
    case Bk.Quan.Q0{}:
      K.none.some(R.Ctor, G(Cd.Val.tup{Bk.Quan.Q0{}, Cd.Val.lab{j}, z}), R.Ctor{k, t}, h)
    case Bk.Quan.Q1{}:
      %Equal.sym(Maybe<&2, R.Ctor>, Some{R.Ctor{j, z}}, Some{R.Ctor{k, t}}, h) : G(Cd.Val.tup{Bk.Quan.Q1{}, Cd.Val.lab{Ctor.name(_)}, Ctor.rest(_)})
      f(Bk.Quan.Q1{}, {==})
    case Bk.Quan.Q2{}:
      %Equal.sym(Maybe<&2, R.Ctor>, Some{R.Ctor{j, z}}, Some{R.Ctor{k, t}}, h) : G(Cd.Val.tup{Bk.Quan.Q2{}, Cd.Val.lab{Ctor.name(_)}, Ctor.rest(_)})
      f(Bk.Quan.Q2{}, {==})

def view.not(+q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, -k: List<&2, Word(8n)>, -t: Cd.Val, -G: Type, h: {R.K.view(Cd.Val.tup{q, y, z}) == Some{R.Ctor{k, t}} : Maybe<&2, R.Ctor>}, e: {No.Val.is_lab(y) == False{} : Bool}) -> G:
  K.none.some(R.Ctor, G, R.Ctor{k, t}, Equal.trans(Maybe<&2, R.Ctor>, None{}, R.K.view(Cd.Val.tup{q, y, z}), Some{R.Ctor{k, t}}, Equal.sym(Maybe<&2, R.Ctor>, R.K.view(Cd.Val.tup{q, y, z}), None{}, No.view.none(q, y, z, e)), h))

def view.pair(+q: Bk.Quan, +y: Cd.Val, +z: Cd.Val, -k: List<&2, Word(8n)>, -t: Cd.Val, -G: Cd.Val -> Type, h: {R.K.view(Cd.Val.tup{q, y, z}) == Some{R.Ctor{k, t}} : Maybe<&2, R.Ctor>},
  f: @+p: Bk.Quan -> @+d: {Cd.Quan.is_dead(p) == False{} : Bool} -> G(Cd.Val.tup{p, Cd.Val.lab{k}, t})) -> G(Cd.Val.tup{q, y, z}):
  match y:
    case Cd.Val.lab{+j}:
      view.tup(q, j, z, k, t, G, h, f)
    case Cd.Val.rfl{}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})
    case Cd.Val.opq{}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})
    case Cd.Val.tup{_, _, _}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})
    case Cd.Val.fun{_, _, _}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})
    case Cd.Val.exp{_, _}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})
    case Cd.Val.pap{_, _, _}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})
    case Cd.Val.nil{}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})
    case Cd.Val.con{_, _}:
      view.not(q, y, z, k, t, G(Cd.Val.tup{q, y, z}), h, {==})

def view.use(v: Cd.Val, -k: List<&2, Word(8n)>, -t: Cd.Val, -G: Cd.Val -> Type, h: {R.K.view(v) == Some{R.Ctor{k, t}} : Maybe<&2, R.Ctor>},
  f: @+q: Bk.Quan -> @+d: {Cd.Quan.is_dead(q) == False{} : Bool} -> G(Cd.Val.tup{q, Cd.Val.lab{k}, t})) -> G(v):
  match v:
    case Cd.Val.tup{+q, +y, +z}:
      view.pair(q, y, z, k, t, G, h, f)
    case Cd.Val.lab{_}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)
    case Cd.Val.rfl{}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)
    case Cd.Val.opq{}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)
    case Cd.Val.fun{_, _, _}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)
    case Cd.Val.exp{_, _}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)
    case Cd.Val.pap{_, _, _}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)
    case Cd.Val.nil{}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)
    case Cd.Val.con{_, _}:
      K.none.some(R.Ctor, G(v), R.Ctor{k, t}, h)

# the fields of a value that is clean, and Data when so says so
def view.each(+v: Cd.Val, -k: List<&2, Word(8n)>, +n: Nat, -xs: Cd.Val, +so: Dr.Sort, h: R.View(v, k, n, xs), c: R.True(Ks.Val.is_clean(v)), d: Datas(so, v)) -> Each(xs, so):
  (+t, (e, g)) = h
  view.use(v, k, t, w => R.True(Ks.Val.is_clean(w)) -> Datas(so, w) -> Each(xs, so), e,
    q => l => a => b => fields.each(n, t, so, xs, K.and.r(True{}, Ks.Val.is_clean(t), a), datas.map(so, Cd.Val.tup{q, Cd.Val.lab{k}, t}, t, b, z => K.and.r(Bool.or(Cd.Quan.is_dead(q), True{}), Cd.Val.is_data(t), z)), g))(c, d)

# the constructor that has these fields
def ctor.clean(-k: List<&2, Word(8n)>, +xs: Cd.Val, -so: Dr.Sort, h: Each(xs, so)) -> R.True(Ks.Val.is_clean(D.K.ctor(k, xs))):
  K.and.i(True{}, Ks.Val.is_clean(D.K.row(xs)), {==}, Each.clean(xs, so, h))

def ctor.data(-k: List<&2, Word(8n)>, +xs: Cd.Val, +so: Dr.Sort, h: Each(xs, so)) -> Datas(so, D.K.ctor(k, xs)):
  datas.map(so, D.K.row(xs), D.K.ctor(k, xs), Each.data(xs, so, h), z => K.and.i(True{}, Cd.Val.is_data(D.K.row(xs)), {==}, z))
