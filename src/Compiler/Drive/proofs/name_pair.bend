# Drive: names for pairs
# ======================
#
# A pair becomes a constructor when its first component is a label and the second one a
# row of fields: a constant, the name that a case took apart, or a new name. Else it is a
# row or a pair, with a new name.

import Base
import ../../Names/proof.bend as Np
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Program/impl.bend as Pg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./val_spec.bend as V
import ./val_kit.bend as K
import ./val_num.bend as N
import ./val_fields.bend as F
import ./val_den.bend as Vd
import ./val_imm.bend as Vi
import ./val_pack.bend as P
import ./act_spec.bend as A
import ./name_eq.bend as Q
import ./name_const.bend as C
import ./name_sort.bend as S
import ../../../Shared/proofs/nums.bend as Nu

# More names
# ----------

def append.nil(r: D.Rho()) -> {r == List.append(&2, Maybe<&2, Cd.Val>, r, Nil{}) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+a, +s}:
      Equal.cong(D.Rho(), D.Rho(), q => Con{a, q}, s, List.append(&2, Maybe<&2, Cd.Val>, s, Nil{}), append.nil(s))

def append.assoc(r: D.Rho(), +p: D.Rho(), +q: D.Rho()) ->
  {List.append(&2, Maybe<&2, Cd.Val>, List.append(&2, Maybe<&2, Cd.Val>, r, p), q) == List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, p, q)) : D.Rho()}:
  match r:
    case Nil{}:
      {==}
    case Con{+a, +s}:
      Equal.cong(D.Rho(), D.Rho(), z => Con{a, z}, List.append(&2, Maybe<&2, Cd.Val>, List.append(&2, Maybe<&2, Cd.Val>, s, p), q), List.append(&2, Maybe<&2, Cd.Val>, s, List.append(&2, Maybe<&2, Cd.Val>, p, q)), append.assoc(s, p, q))

def grown.refl(+r: D.Rho()) -> R.Grown(r, r):
  (Nil{}, append.nil(r))

def grown.snoc(+r: D.Rho(), +y: Maybe<&2, Cd.Val>) -> R.Grown(r, D.Rho.snoc(r, y)):
  ([y], Tn.rho.snoc.append(r, y))

def grown.trans(+r: D.Rho(), +p: D.Rho(), -q: D.Rho(), a: R.Grown(r, p), b: R.Grown(p, q)) -> R.Grown(r, q):
  (+s, e) = a
  (+z, g) = b
  (List.append(&2, Maybe<&2, Cd.Val>, s, z), Equal.trans(D.Rho(), q, List.append(&2, Maybe<&2, Cd.Val>, p, z), List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, s, z)), g,
    Equal.trans(D.Rho(), List.append(&2, Maybe<&2, Cd.Val>, p, z), List.append(&2, Maybe<&2, Cd.Val>, List.append(&2, Maybe<&2, Cd.Val>, r, s), z), List.append(&2, Maybe<&2, Cd.Val>, r, List.append(&2, Maybe<&2, Cd.Val>, s, z)),
      Equal.cong(D.Rho(), D.Rho(), y => List.append(&2, Maybe<&2, Cd.Val>, y, z), p, List.append(&2, Maybe<&2, Cd.Val>, r, s), e), append.assoc(r, s, z))))

# a new name for the node nd, which stands for v
def node.makes(t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +nd: Dr.Node, +so: Dr.Sort, +v: Cd.Val, c: R.True(Ks.Val.is_clean(v)), b: R.Node.says(nd),
  k: R.Known(nd, R.Cx.env(x), env, D.Rho.snoc(r, Some{v}), v), s: R.Sorted(so, None{}, x, D.Rho.length(r), env, v)) -> A.Makes(Dr.Tab.node(t, nd, so), x, env, r, v):
  match t:
    case Dr.Tab{+es, +m, +n}:
      (_, h1) = h
      (e, _) = h1
      +p = D.Rho.snoc(r, Some{v})
      (p, (grown.snoc(r, Some{v}), (T.tab.add(Dr.Tab{es, m, n}, x, env, r, h, Dr.Ent{None{}, nd, so, None{}}, v, (c, (b, (k, (s, (Unit{}, Unit{})))))),
        (%Equal.sym(Nat, m, D.Rho.length(r), e) : R.Is(D.Rho.at(p, _), v); Tn.rho.last(r, Some{v})))))

# a symbol of the same table
def same.makes(+t: Dr.Tab, -x: R.Cx, -env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +s: Dr.Sym, -v: Cd.Val, q: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v)) -> A.Makes(Dr.Named{s, t}, x, env, r, v):
  (r, (grown.refl(r), (h, q)))

# Values
# ------

def is.same(-m: Maybe<&2, Cd.Val>, +y: Cd.Val, -z: Cd.Val, a: R.Is(m, y), b: R.Is(m, z)) -> {y == z : Cd.Val}:
  K.some.inj(Cd.Val, y, z, Equal.trans(Maybe<&2, Cd.Val>, Some{y}, m, Some{z}, Equal.sym(Maybe<&2, Cd.Val>, m, Some{y}, a), b))

# the value of a term is clean
def look.clean(l: Dr.Look, -s: Dr.Sym, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val, h: T.Look.is(l, s, x, env, r, v), t: R.True(Ks.Val.is_term(v))) -> R.True(Ks.Val.is_clean(v)):
  match l:
    case Dr.Look.imm{+u}:
      V.val.clean(R.Cx.env(x), u, v, V.val.imm(R.Cx.env(x), u, v, h), t)
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      (_, h1) = h
      (_, h2) = h1
      (c, _) = h2
      c
    case Dr.Look.con{+a, +b}:
      (y, h1) = h
      (z, h2) = h1
      (e, _) = h2
      K.ff(R.True(Ks.Val.is_clean(v)), Equal.trans(Bool, False{}, Ks.Val.is_term(v), True{}, Equal.sym(Bool, Ks.Val.is_term(v), False{}, Equal.cong(Cd.Val, Bool, w => Ks.Val.is_term(w), v, Cd.Val.con{y, z}, e)), t))

# Rows and labels
# ---------------

def row.use(m: Maybe<&2, Cd.Val>, -G: Cd.Val -> Type, -x: Cd.Val, h: R.Is(D.Row.den(m), x), f: @+ys: Cd.Val -> @+a: R.Is(m, ys) -> @+t: R.True(Ks.Val.are_terms(ys)) -> G(D.K.row(ys))) -> G(x):
  match m:
    case Some{+ys}:
      K.when.use(Ks.Val.are_terms(ys), u => Some{D.K.row(ys)}, G(x), x, h, t => e => K.is.use(D.K.row(ys), G, x, e, f(ys, {==}, t)))
    case None{}:
      K.no.use(G(x), x, h)

def row.mk(-m: Maybe<&2, Cd.Val>, -ys: Cd.Val, a: R.Is(m, ys), t: R.True(Ks.Val.are_terms(ys))) -> R.Is(D.Row.den(m), D.K.row(ys)):
  %Equal.sym(Maybe<&2, Cd.Val>, m, Some{ys}, a) : R.Is(D.Row.den(_), D.K.row(ys))
  %Equal.sym(Bool, Ks.Val.are_terms(ys), True{}, t) : R.Is(D.Maybe.when(_, u => Some{D.K.row(ys)}), D.K.row(ys))
  {==}

# m has the symbols of the fields whose pairs v is
def Row.is(m: Maybe<&2, List<&2, Dr.Sym>>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -v: Cd.Val) -> Data:
  match m:
    case Some{as}:
      Sigma<&2, &2, Cd.Val, ys => R.P3(R.Is(D.Syms.den(kd, r, as), ys), R.True(Ks.Val.are_terms(ys)), {v == D.K.row(ys) : Cd.Val})>
    case None{}:
      Unit

def short.is(ok: Bool, -as: List<&2, Dr.Sym>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Cd.Val, h: Row.is(Some{as}, kd, r, v)) -> Row.is(Dr.Row.short(ok, as), kd, r, v):
  match ok:
    case True{}:
      h
    case False{}:
      Unit{}

def unit.row(ok: Bool, +k: List<&2, Word(8n)>, -kd: List<&2, Cd.Def>, -r: D.Rho(), -v: Cd.Val, e: {Sd.Name.is_eq(k, Pg.Program.name.unit()) == ok : Bool}, h: R.Is(Some{Cd.Val.lab{k}}, v)) -> Row.is(Dr.Row.short(ok, Nil{}), kd, r, v):
  match ok:
    case True{}:
      (Cd.Val.nil{}, ({==}, ({==}, (%K.name.eq(k, Pg.Program.name.unit(), e) : {v == Cd.Val.lab{_} : Cd.Val}; Equal.sym(Cd.Val, Cd.Val.lab{k}, v, K.some.inj(Cd.Val, Cd.Val.lab{k}, v, h))))))
    case False{}:
      Unit{}

def node.row(as: List<&2, Dr.Sym>, +E: D.Env, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(Dr.Node.row{as}, E, env, r, v)) -> Row.is(Some{as}, D.Env.defs(E), r, v):
  match as:
    case Nil{}:
      K.no.use(Row.is(Some{Nil{}}, D.Env.defs(E), r, v), v, h)
    case Con{+a, +rest}:
      row.use(D.Syms.den(D.Env.defs(E), r, Con{a, rest}), y => Row.is(Some{Con{a, rest}}, D.Env.defs(E), r, y), v, h, ys => b => t => (ys, (b, (t, {==}))))

def look.row(l: Dr.Look, -s: Dr.Sym, +x: R.Cx, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: T.Look.is(l, s, x, env, r, v)) -> Row.is(Dr.Look.row(l), R.Cx.defs(x), r, v):
  match l:
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.imm{Fl.Val.lab{+k}}:
      unit.row(Sd.Name.is_eq(k, Pg.Program.name.unit()), k, R.Cx.defs(x), r, v, {==}, h)
    case Dr.Look.imm{Fl.Val.rfl{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.opq{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.nat{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.u32{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.odd{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.nil{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{+as}, +so, +up}}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (k, _) = h4
      short.is(Nat.is_lt(List.length(&2, Dr.Sym, as), 15n), as, R.Cx.defs(x), r, v, node.row(as, R.Cx.env(x), env, r, v, k))
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.any{}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.ctor{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.norm{_}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.view{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.two{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.exp{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.part{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.rest{_, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.open{_}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _}}:
      Unit{}
    case Dr.Look.nam{_, Dr.Ent{_, Dr.Node.pick{_, _, _, _, _}, _, _}}:
      Unit{}

# u is the label that m says
def Label.is(m: Maybe<&2, List<&2, Word(8n)>>, -u: Cd.Val) -> Data:
  match m:
    case Some{k}:
      {u == Cd.Val.lab{k} : Cd.Val}
    case None{}:
      Unit

def look.label(l: Dr.Look, -s: Dr.Sym, -x: R.Cx, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: T.Look.is(l, s, x, env, r, v)) -> Label.is(Dr.Look.label(l), v):
  match l:
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{_, _}:
      Unit{}
    case Dr.Look.imm{Fl.Val.lab{+k}}:
      Equal.sym(Cd.Val, Cd.Val.lab{k}, v, K.some.inj(Cd.Val, Cd.Val.lab{k}, v, h))
    case Dr.Look.imm{Fl.Val.rfl{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.opq{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.tup{_, _, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.ctor{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.nat{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.u32{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.word{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.odd{_}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.fun{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.exp{_, _}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.nil{}}:
      Unit{}
    case Dr.Look.imm{Fl.Val.con{_, _}}:
      Unit{}

# Old names
# ---------

# the number z is a constructor of terms, whose pairs have the quantity Q1
def num.ctor(z: Nt.Number) -> Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Cd.Val, ys => R.P2({D.K.num(z) == D.K.ctor(k, ys) : Cd.Val}, R.True(Ks.Val.are_terms(ys)))>>:
  match z:
    case Nt.Number.nat{0n}:
      (Nt.Name.zero(), (Cd.Val.nil{}, ({==}, {==})))
    case Nt.Number.nat{1n+ +n}:
      (Nt.Name.succ(), (D.K.one(D.K.nat(n)), ({==}, K.and.i(Ks.Val.is_term(D.K.nat(n)), True{}, Vd.nat.term(n), {==}))))
    case Nt.Number.u32{U32{+w}}:
      (Nt.Name.u32(), (D.K.one(D.K.word(Nu.n32(), w)), ({==}, K.and.i(Ks.Val.is_term(D.K.word(Nu.n32(), w)), True{}, Vd.word.term(Nu.n32(), w), {==}))))
    case Nt.Number.word{0n, _}:
      (Pg.Program.name.wnil(), (Cd.Val.nil{}, ({==}, {==})))
    case Nt.Number.word{1n+ +n, WCon{+b, +w}}:
      (Pg.Program.name.wcon(), (Cd.Val.con{D.K.bool(b), D.K.one(D.K.word(n, w))}, ({==}, K.and.i(Ks.Val.is_term(D.K.word(n, w)), True{}, Vd.word.term(n, w), {==}))))

def Ctor.name(c: Maybe<&2, R.Ctor>, d: List<&2, Word(8n)>) -> List<&2, Word(8n)>:
  match c:
    case Some{R.Ctor{k, _}}:
      k
    case None{}:
      d

def Ctor.rest(c: Maybe<&2, R.Ctor>) -> Cd.Val:
  match c:
    case Some{R.Ctor{_, t}}:
      t
    case None{}:
      Cd.Val.nil{}

# a constructor of terms with pairs of the quantity Q1 is the one that a case sees
def view.ctor(+l: List<&2, Word(8n)>, +zs: Cd.Val, +t: R.True(Ks.Val.are_terms(zs)), +k: List<&2, Word(8n)>, +n: Nat, +ys: Cd.Val, h: R.View(D.K.ctor(l, zs), k, n, ys)) -> {D.K.ctor(l, zs) == D.K.ctor(k, ys) : Cd.Val}:
  (+u, a) = h
  (+e, f) = a
  +g = {Equal.cong(Maybe<&2, R.Ctor>, Cd.Val, c => Ctor.rest(c), Some{R.Ctor{l, D.K.row(zs)}}, Some{R.Ctor{k, u}}, e) : {D.K.row(zs) == u : Cd.Val}}
  +f2 = {(%Equal.sym(Cd.Val, D.K.row(zs), u, g) : R.Is(Cd.Val.fields(n, _), ys); f) : R.Is(Cd.Val.fields(n, D.K.row(zs)), ys)}
  %Equal.cong(Maybe<&2, R.Ctor>, List<&2, Word(8n)>, c => Ctor.name(c, l), Some{R.Ctor{l, D.K.row(zs)}}, Some{R.Ctor{k, u}}, e) : {D.K.ctor(l, zs) == D.K.ctor(_, ys) : Cd.Val}
  %is.same(Cd.Val.fields(n, D.K.row(zs)), zs, ys, (%Equal.sym(Nat, n, F.Val.length(zs), V.fields.one(n, F.Val.length(zs), D.K.row(zs), ys, zs, f2, F.row.fields(zs, t))) : R.Is(Cd.Val.fields(_, D.K.row(zs)), zs); F.row.fields(zs, t)), f2) :
    {D.K.ctor(l, zs) == D.K.ctor(l, _) : Cd.Val}
  {==}

def syms.same(+kd: List<&2, Cd.Def>, +r: D.Rho(), +as: List<&2, Dr.Sym>, +bs: List<&2, Dr.Sym>, +ys: Cd.Val, -zs: Cd.Val, e: {as == bs : List<&2, Dr.Sym>}, a: R.Is(D.Syms.den(kd, r, as), ys), b: R.Is(D.Syms.den(kd, r, bs), zs)) -> {ys == zs : Cd.Val}:
  is.same(D.Syms.den(kd, r, bs), ys, zs, (%e : R.Is(D.Syms.den(kd, r, _), ys); a), b)

# the node of a name that is the constructor k with the fields as
def ctor.same(+l: List<&2, Word(8n)>, +bs: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), -w: Cd.Val, +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(kd, r, as), ys),
  +b: R.True(Dr.Bool.all(Sd.Name.same(k, l), u => Dr.Syms.is_eq(as, bs))), h: R.Is(D.Ctor.den(l, D.Syms.den(kd, r, bs)), w)) -> {w == D.K.ctor(k, ys) : Cd.Val}:
  K.ctor.use(l, D.Syms.den(kd, r, bs), v => {v == D.K.ctor(k, ys) : Cd.Val}, w, h, zs => a => t =>
    (%Np.same.eq(k, l, Q.all.l(Sd.Name.same(k, l), u => Dr.Syms.is_eq(as, bs), b)) : {D.K.ctor(_, zs) == D.K.ctor(k, ys) : Cd.Val};
      Equal.cong(Cd.Val, Cd.Val, y => D.K.ctor(k, y), zs, ys, Equal.sym(Cd.Val, ys, zs, syms.same(kd, r, as, bs, ys, zs, Q.syms.eq(as, bs, Q.all.r(Sd.Name.same(k, l), u => Dr.Syms.is_eq(as, bs), b)), d, a)))))

def view.of(+l: List<&2, Word(8n)>, +bs: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +w: Cd.Val, +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(kd, r, as), ys),
  +b: R.True(Dr.Bool.all(Sd.Name.same(k, l), u => Dr.Syms.is_eq(as, bs))), +z: Nt.Number, c: Sigma<&2, &2, List<&2, Word(8n)>, j => Sigma<&2, &2, Cd.Val, zs => R.P2({D.K.num(z) == D.K.ctor(j, zs) : Cd.Val}, R.True(Ks.Val.are_terms(zs)))>>,
  -t: Nt.Num, n: R.P2({w == D.K.num(z) : Cd.Val}, N.Of(z, t)), h: Sigma<&2, &2, Cd.Val, xs => R.P2(R.Is(D.Syms.den(kd, r, bs), xs), R.View(w, l, List.length(&2, Dr.Sym, bs), xs))>) -> {w == D.K.ctor(k, ys) : Cd.Val}:
  (+j, c1) = c
  (+zs, c2) = c1
  (e, t0) = c2
  (g, _) = n
  (+xs, h1) = h
  (a, v) = h1
  +q = {Equal.trans(Cd.Val, w, D.K.num(z), D.K.ctor(j, zs), g, e) : {w == D.K.ctor(j, zs) : Cd.Val}}
  Equal.trans(Cd.Val, w, D.K.ctor(l, xs), D.K.ctor(k, ys),
    Equal.trans(Cd.Val, w, D.K.ctor(j, zs), D.K.ctor(l, xs), q, view.ctor(j, zs, t0, l, List.length(&2, Dr.Sym, bs), xs, (%q : R.View(_, l, List.length(&2, Dr.Sym, bs), xs); v))),
    (%Np.same.eq(k, l, Q.all.l(Sd.Name.same(k, l), u => Dr.Syms.is_eq(as, bs), b)) : {D.K.ctor(_, xs) == D.K.ctor(k, ys) : Cd.Val};
      Equal.cong(Cd.Val, Cd.Val, y => D.K.ctor(k, y), xs, ys, Equal.sym(Cd.Val, ys, xs, syms.same(kd, r, as, bs, ys, xs, Q.syms.eq(as, bs, Q.all.r(Sd.Name.same(k, l), u => Dr.Syms.is_eq(as, bs), b)), d, a)))))

# the same for a number that a case took apart
def view.same(+l: List<&2, Word(8n)>, +bs: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +w: Cd.Val, +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(kd, r, as), ys),
  +b: R.True(Dr.Bool.all(Sd.Name.same(k, l), u => Dr.Syms.is_eq(as, bs))), -t: Nt.Num, n: S.Says(Dr.Sort.num{t}, w),
  h: Sigma<&2, &2, Cd.Val, xs => R.P2(R.Is(D.Syms.den(kd, r, bs), xs), R.View(w, l, List.length(&2, Dr.Sym, bs), xs))>) -> {w == D.K.ctor(k, ys) : Cd.Val}:
  (+z, e) = n
  view.of(l, bs, kd, r, w, k, as, ys, d, b, z, num.ctor(z), t, e, h)

# a name whose entry is the constructor k with the fields as stands for it
def ent.same(e: Dr.Ent, +x: R.Cx, -i: Nat, -env: Fl.Val, +r: D.Rho(), +w: Cd.Val, +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys), b: R.True(Dr.Ctor.same(e, k, as)),
  h: R.EntOk(e, x, i, env, r, w)) -> {w == D.K.ctor(k, ys) : Cd.Val}:
  match e:
    case Dr.Ent{+at, Dr.Node.ctor{+l, +bs}, +so, +up}:
      (_, h1) = h
      (_, h2) = h1
      (c, _) = h2
      ctor.same(l, bs, R.Cx.defs(x), r, w, k, as, ys, d, b, c)
    case Dr.Ent{+at, Dr.Node.view{+l, +bs}, Dr.Sort.num{+t}, +up}:
      (_, h1) = h
      (_, h2) = h1
      (c, h3) = h2
      (g, _) = h3
      view.same(l, bs, R.Cx.defs(x), r, w, k, as, ys, d, b, t, S.sorted.kind(Dr.Sort.num{t}, at, x, i, env, w, g), c)
    case Dr.Ent{_, Dr.Node.view{_, _}, Dr.Sort.any{}, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.view{_, _}, Dr.Sort.free{}, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.view{_, _}, Dr.Sort.data{}, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.any{}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.tup{_, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.row{_}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.norm{_}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.two{_, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.fun{_, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.pap{_, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.exp{_, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.part{_, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.rest{_, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.tail{_, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.open{_}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.prim{_, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)
    case Dr.Ent{_, Dr.Node.pick{_, _, _, _, _}, _, _}:
      K.ff({w == D.K.ctor(k, ys) : Cd.Val}, b)

# the name m, if any, stands for v
def Old.is(m: Maybe<&2, Nat>, -r: D.Rho(), -v: Cd.Val) -> Data:
  match m:
    case Some{i}:
      R.Is(D.Rho.at(r, i), v)
    case None{}:
      Unit

def old.if(same: Bool, -p: Nat, -r: D.Rho(), -v: Cd.Val, h: @e: R.True(same) -> R.Is(D.Rho.at(r, p), v)) -> Old.is(Dr.Ctor.old.if(same, p), r, v):
  match same:
    case True{}:
      h({==})
    case False{}:
      Unit{}

def old.of(up: Maybe<&2, Nat>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), n: R.Up(up, r), +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys)) ->
  Old.is(Dr.Ctor.old.of(up, t, k, as), r, D.K.ctor(k, ys)):
  match up:
    case None{}:
      Unit{}
    case Some{+p}:
      (+w, +q) = n
      old.if(Dr.Ctor.same(Dr.Tab.at(t, p), k, as), p, r, D.K.ctor(k, ys),
        b => (%ent.same(Dr.Tab.at(t, p), x, p, env, r, w, k, as, ys, d, b, T.tab.at(t, x, env, r, h, p, w, q)) : R.Is(D.Rho.at(r, p), _); q))

def ent.up(e: Dr.Ent, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(e, x, i, env, r, v)) -> R.Up(Dr.Ent.up(e), r):
  match e:
    case Dr.Ent{_, _, _, _}:
      (_, h1) = h
      (_, h2) = h1
      (_, h3) = h2
      (_, h4) = h3
      (n, _) = h4
      n

# the old name of a constructor
def ctor.old(as: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys)) ->
  Old.is(Dr.Ctor.old(t, k, as), r, D.K.ctor(k, ys)):
  match as:
    case Nil{}:
      Unit{}
    case Con{Dr.Sym.imm{_}, _}:
      Unit{}
    case Con{Dr.Sym.con{_, _}, _}:
      Unit{}
    case Con{Dr.Sym.nam{+i}, +rest}:
      K.con.use(D.Rho.at(r, i), D.Syms.den(R.Cx.defs(x), r, rest), zs => Old.is(Dr.Ctor.old(t, k, Con{Dr.Sym.nam{i}, rest}), r, D.K.ctor(k, ys)), ys, d,
        y => z => a => b => old.of(Dr.Ent.up(Dr.Tab.at(t, i)), t, x, env, r, h, ent.up(Dr.Tab.at(t, i), x, i, env, r, y, T.tab.at(t, x, env, r, h, i, y, a)), k, Con{Dr.Sym.nam{i}, rest}, ys, d))

# Names
# -----

def ctor.of(m: Maybe<&2, Nat>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys),
  tt: R.True(Ks.Val.are_terms(ys)), c: R.True(Ks.Val.is_clean(D.K.ctor(k, ys))), o: Old.is(m, r, D.K.ctor(k, ys))) -> A.Makes(Dr.Ctor.named.of(m, t, k, as), x, env, r, D.K.ctor(k, ys)):
  match m:
    case Some{+i}:
      same.makes(t, x, env, r, h, Dr.Sym.nam{i}, D.K.ctor(k, ys), o)
    case None{}:
      +p = D.Rho.snoc(r, Some{D.K.ctor(k, ys)})
      node.makes(t, x, env, r, h, Dr.Node.ctor{k, as}, Dr.Ctor.sort(Nt.Special.of(k), as, t), D.K.ctor(k, ys), c, Unit{},
        K.ctor.mk(k, D.Syms.den(R.Cx.defs(x), p, as), ys, T.syms.grow(R.Cx.defs(x), r, p, grown.snoc(r, Some{D.K.ctor(k, ys)}), as, ys, d), tt),
        S.ctor.claim(Nt.Special.of(k), as, t, x, env, r, h, k, P.special.named(k), ys, d))

# the constant that the constructor k with the constants m is
def bind.use(m: Maybe<&2, Fl.Val>, +k: List<&2, Word(8n)>, -w: Fl.Val, h: {Maybe.bind(&2, Fl.Val, Fl.Val, m, vs => Fc.Val.flat(Fl.Val.pack(k, vs))) == Some{w} : Maybe<&2, Fl.Val>}) ->
  Sigma<&2, &2, Fl.Val, vs => R.P2({m == Some{vs} : Maybe<&2, Fl.Val>}, {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{w} : Maybe<&2, Fl.Val>})>:
  match m:
    case Some{+vs}:
      (vs, ({==}, h))
    case None{}:
      K.none.some(Fl.Val, Sigma<&2, &2, Fl.Val, vs => R.P2({None{} == Some{vs} : Maybe<&2, Fl.Val>}, {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{w} : Maybe<&2, Fl.Val>})>, w, h)

def const.den(+as: List<&2, Dr.Sym>, +kd: List<&2, Cd.Def>, +r: D.Rho(), +k: List<&2, Word(8n)>, +w: Fl.Val, +ys: Cd.Val, d: R.Is(D.Syms.den(kd, r, as), ys),
  b: Sigma<&2, &2, Fl.Val, vs => R.P2({Dr.Syms.vals(as) == Some{vs} : Maybe<&2, Fl.Val>}, {Fc.Val.flat(Fl.Val.pack(k, vs)) == Some{w} : Maybe<&2, Fl.Val>})>) -> R.Is(D.Imm.den(kd, w), D.K.ctor(k, ys)):
  (+vs, b1) = b
  (e, g) = b1
  C.flat.pack(k, vs, kd, w, ys, g, (%C.syms.vals(as, kd, r, vs, e) : R.Is(_, ys); d))

def ctor.if(v: Maybe<&2, Fl.Val>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys),
  tt: R.True(Ks.Val.are_terms(ys)), c: R.True(Ks.Val.is_clean(D.K.ctor(k, ys))), e: {Maybe.bind(&2, Fl.Val, Fl.Val, Dr.Syms.vals(as), vs => Fc.Val.flat(Fl.Val.pack(k, vs))) == v : Maybe<&2, Fl.Val>}) ->
  A.Makes(Dr.Ctor.named.if(v, t, k, as), x, env, r, D.K.ctor(k, ys)):
  match v:
    case Some{+w}:
      same.makes(t, x, env, r, h, Dr.Sym.imm{w}, D.K.ctor(k, ys), const.den(as, R.Cx.defs(x), r, k, w, ys, d, bind.use(Dr.Syms.vals(as), k, w, e)))
    case None{}:
      ctor.of(Dr.Ctor.old(t, k, as), t, x, env, r, h, k, as, ys, d, tt, c, ctor.old(as, t, x, env, r, h, k, ys, d))

# the constructor k with the fields as
def ctor.named(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +k: List<&2, Word(8n)>, +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys),
  tt: R.True(Ks.Val.are_terms(ys)), c: R.True(Ks.Val.is_clean(D.K.row(ys)))) -> A.Makes(Dr.Ctor.named(t, k, as), x, env, r, D.K.ctor(k, ys)):
  ctor.if(Maybe.bind(&2, Fl.Val, Fl.Val, Dr.Syms.vals(as), vs => Fc.Val.flat(Fl.Val.pack(k, vs))), t, x, env, r, h, k, as, ys, d, tt, c, {==})

# the pair of a and of the row as
def row.named(m: Maybe<&2, List<&2, Word(8n)>>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +u: Cd.Val, ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), u), l: Label.is(m, u),
  +as: List<&2, Dr.Sym>, +ys: Cd.Val, +d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys), tu: R.True(Ks.Val.is_term(u)), tt: R.True(Ks.Val.are_terms(ys)), cu: R.True(Ks.Val.is_clean(u)), c: R.True(Ks.Val.is_clean(D.K.row(ys)))) ->
  A.Makes(Dr.Row.named(m, t, a, as), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, u, D.K.row(ys)}):
  match m:
    case Some{+j}:
      %Equal.sym(Cd.Val, u, Cd.Val.lab{j}, l) : A.Makes(Dr.Ctor.named(t, j, as), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, _, D.K.row(ys)})
      ctor.named(t, x, env, r, h, j, as, ys, d, tt, c)
    case None{}:
      +v = {Cd.Val.tup{Bk.Quan.Q1{}, u, D.K.row(ys)} : Cd.Val}
      +p = D.Rho.snoc(r, Some{v})
      +kd = R.Cx.defs(x)
      node.makes(t, x, env, r, h, Dr.Node.row{Con{a, as}}, Dr.Sort.any{}, v, K.and.i(Ks.Val.is_clean(u), Ks.Val.is_clean(D.K.row(ys)), cu, c), Unit{},
        row.mk(D.Syms.den(kd, p, Con{a, as}), Cd.Val.con{u, ys}, K.con.mk(D.Sym.den(kd, p, a), D.Syms.den(kd, p, as), u, ys, T.sym.grow(kd, r, p, grown.snoc(r, Some{v}), a, u, ha), T.syms.grow(kd, r, p, grown.snoc(r, Some{v}), as, ys, d)),
          K.and.i(Ks.Val.is_term(u), Ks.Val.are_terms(ys), tu, tt)), Unit{})

# a pair that is no constructor
def tup.named(+q: Bk.Quan, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +b: Dr.Sym, +u: Cd.Val, +v: Cd.Val, ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), u), hb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), v),
  ta: R.True(Ks.Val.is_term(u)), tb: R.True(Ks.Val.is_term(v)), ca: R.True(Ks.Val.is_clean(u)), cb: R.True(Ks.Val.is_clean(v))) -> A.Makes(Dr.Tab.node(t, Dr.Node.tup{q, a, b}, Dr.Sort.any{}), x, env, r, Cd.Val.tup{q, u, v}):
  +w = {Cd.Val.tup{q, u, v} : Cd.Val}
  +p = D.Rho.snoc(r, Some{w})
  +kd = R.Cx.defs(x)
  node.makes(t, x, env, r, h, Dr.Node.tup{q, a, b}, Dr.Sort.any{}, w, K.and.i(Ks.Val.is_clean(u), Ks.Val.is_clean(v), ca, cb), Unit{},
    K.pair.mk(q, D.Sym.den(kd, p, a), D.Sym.den(kd, p, b), u, v, T.sym.grow(kd, r, p, grown.snoc(r, Some{w}), a, u, ha), T.sym.grow(kd, r, p, grown.snoc(r, Some{w}), b, v, hb),
      K.and.i(Ks.Val.is_term(u), Ks.Val.is_term(v), ta, tb)), Unit{})

# the pair of a and of the value v, which is the row as
def pair.row(+as: List<&2, Dr.Sym>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +u: Cd.Val, +v: Cd.Val, +ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), u), ta: R.True(Ks.Val.is_term(u)),
  ca: R.True(Ks.Val.is_clean(u)), cb: R.True(Ks.Val.is_clean(v)), +ys: Cd.Val, d: R.Is(D.Syms.den(R.Cx.defs(x), r, as), ys), tt: R.True(Ks.Val.are_terms(ys)), +e: {v == D.K.row(ys) : Cd.Val}) ->
  A.Makes(Dr.Row.named(Dr.Look.label(Dr.Tab.look(t, a)), t, a, as), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, u, v}):
  %Equal.sym(Cd.Val, v, D.K.row(ys), e) : A.Makes(Dr.Row.named(Dr.Look.label(Dr.Tab.look(t, a)), t, a, as), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, u, _})
  row.named(Dr.Look.label(Dr.Tab.look(t, a)), t, x, env, r, h, a, u, ha, look.label(Dr.Tab.look(t, a), a, x, env, r, u, Tn.look(a, t, x, env, r, h, u, ha)), as, ys, d, ta, tt, ca,
    (%e : R.True(Ks.Val.is_clean(_)); cb))

# b is the row m, when m says so
def pair.of(m: Maybe<&2, List<&2, Dr.Sym>>, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +b: Dr.Sym, +u: Cd.Val, +v: Cd.Val, +ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), u), hb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), v),
  ta: R.True(Ks.Val.is_term(u)), tb: R.True(Ks.Val.is_term(v)), ca: R.True(Ks.Val.is_clean(u)), cb: R.True(Ks.Val.is_clean(v)), w: Row.is(m, R.Cx.defs(x), r, v)) -> A.Makes(Dr.Pair.named.of(m, t, a, b), x, env, r, Cd.Val.tup{Bk.Quan.Q1{}, u, v}):
  match m:
    case None{}:
      tup.named(Bk.Quan.Q1{}, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, ca, cb)
    case Some{+as}:
      (+ys, w1) = w
      (d, w2) = w1
      (tt, e) = w2
      pair.row(as, t, x, env, r, h, a, u, v, ha, ta, ca, cb, ys, d, tt, e)

def pair(q: Bk.Quan, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +b: Dr.Sym, +u: Cd.Val, +v: Cd.Val, +ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), u), +hb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), v),
  ta: R.True(Ks.Val.is_term(u)), tb: R.True(Ks.Val.is_term(v)), ca: R.True(Ks.Val.is_clean(u)), cb: R.True(Ks.Val.is_clean(v))) -> A.Makes(Dr.Pair.named(q, t, a, b), x, env, r, Cd.Val.tup{q, u, v}):
  match q:
    case Bk.Quan.Q1{}:
      pair.of(Dr.Look.row(Dr.Tab.look(t, b)), t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, ca, cb, look.row(Dr.Tab.look(t, b), b, x, env, r, v, Tn.look(b, t, x, env, r, h, v, hb)))
    case Bk.Quan.Q0{}:
      tup.named(Bk.Quan.Q0{}, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, ca, cb)
    case Bk.Quan.Q2{}:
      tup.named(Bk.Quan.Q2{}, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, ca, cb)

def sym.clean(+t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), h: R.TabOk(t, x, env, r), +s: Dr.Sym, +v: Cd.Val, e: R.Is(D.Sym.den(R.Cx.defs(x), r, s), v), c: R.True(Ks.Val.is_term(v))) -> R.True(Ks.Val.is_clean(v)):
  look.clean(Dr.Tab.look(t, s), s, x, env, r, v, Tn.look(s, t, x, env, r, h, v, e), c)

# the pair of a and b
def named(+q: Bk.Quan, +t: Dr.Tab, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +h: R.TabOk(t, x, env, r), +a: Dr.Sym, +b: Dr.Sym, +u: Cd.Val, +v: Cd.Val, +ha: R.Is(D.Sym.den(R.Cx.defs(x), r, a), u), +hb: R.Is(D.Sym.den(R.Cx.defs(x), r, b), v),
  +ta: R.True(Ks.Val.is_term(u)), +tb: R.True(Ks.Val.is_term(v))) -> A.Makes(Dr.Pair.named(q, t, a, b), x, env, r, Cd.Val.tup{q, u, v}):
  pair(q, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb, sym.clean(t, x, env, r, h, a, u, ha, ta), sym.clean(t, x, env, r, h, b, v, hb, tb))

def A.pair.named(t, x, env, r, h, q, a, b, u, v, ha, hb, ta, tb):
  named(q, t, x, env, r, h, a, b, u, v, ha, hb, ta, tb)
