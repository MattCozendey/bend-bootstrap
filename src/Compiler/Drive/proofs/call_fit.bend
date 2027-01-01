# Calls: whether the arguments are numbers
# ========================================
#
# Dr.Args.fit says that the arguments of a call are numbers of the kinds that the operation
# takes, or which name must be built or tested first.

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_names.bend as Tn
import ./code_kit.bend as Ki
import ./code_act.bend as Ac
import ./val_num.bend as Vn
import ./call_does.bend as Do
import ./view_dr.bend as Vd

# Entries
# -------

# where the value that the optimizer sees is
def Look.place(l: Dr.Look) -> Maybe<&2, Fl.Atom>:
  match l:
    case Dr.Look.nam{_, e}:
      Ac.Ent.at(e)
    case Dr.Look.imm{v}:
      Some{Fl.Atom.imm{v}}
    case Dr.Look.con{_, _}:
      None{}

def place.of(-i: Nat, e: Dr.Ent) -> {Ac.Ent.at(e) == Look.place(Dr.Look.of(i, e)) : Maybe<&2, Fl.Atom>}:
  match e:
    case Dr.Ent{None{}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.loc{_}}, _, _, _}:
      {==}
    case Dr.Ent{Some{Fl.Atom.imm{+w}}, nd, +so, +up}:
      Vd.node.closure_or(nd, Maybe<&2, Fl.Atom>,
        n0 => Look.place(Dr.Look.of(i, Dr.Ent{Some{Fl.Atom.imm{w}}, n0, so, up})),
        _ => Some{Fl.Atom.imm{w}},
        _ => r => {Some{Fl.Atom.imm{w}} == r : Maybe<&2, Fl.Atom>},
        _ => {==}, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})

# the entry of the name i is at the place that the optimizer sees
def place.at(+t: Dr.Tab, -s: Dr.Sym, +i: Nat, -l: Dr.Look, -a: Maybe<&2, Fl.Atom>, e: {s == Dr.Sym.nam{i} : Dr.Sym}, q: {Dr.Tab.look(t, s) == l : Dr.Look}, p: {Look.place(l) == a : Maybe<&2, Fl.Atom>}) ->
  {Ac.Ent.at(Dr.Tab.at(t, i)) == a : Maybe<&2, Fl.Atom>}:
  Equal.trans(Maybe<&2, Fl.Atom>, Ac.Ent.at(Dr.Tab.at(t, i)), Look.place(Dr.Look.of(i, Dr.Tab.at(t, i))), a, place.of(i, Dr.Tab.at(t, i)),
    Equal.trans(Maybe<&2, Fl.Atom>, Look.place(Dr.Tab.look(t, Dr.Sym.nam{i})), Look.place(l), a,
      Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, Dr.Sym.nam{i}), l, (%e : {Dr.Tab.look(t, _) == l : Dr.Look}; q)), p))

# One argument
# ------------

# the name i, which is at a, stands for a value that K held
def Asks(+t: Dr.Tab, +i: Nat, -a: Fl.Atom, -x: R.Cx, -r: D.Rho()) -> Data:
  Sigma<&2, &2, Cd.Val, v => R.P3(R.Is(D.Rho.at(r, i), v), {Ac.Ent.at(Dr.Tab.at(t, i)) == Some{a} : Maybe<&2, Fl.Atom>}, Do.Big(v, x))>

# what f says of the value v, which the optimizer sees as l
def One(f: Dr.Fit, -l: Dr.Look, +t: Dr.Tab, -u: Nt.Num, -x: R.Cx, -r: D.Rho(), -v: Cd.Val) -> Data:
  match f:
    case Dr.Fit.ok{}:
      Sigma<&2, &2, Nt.Number, z => R.P3({v == D.K.num(z) : Cd.Val}, Vn.Of(z, u), Do.Lit(l, z))>
    case Dr.Fit.no{}:
      Unit
    case Dr.Fit.miss{i}:
      R.Named(r, i)
    case Dr.Fit.ask{i, _, a}:
      Asks(t, i, a, x, r)

def imm.fit(b: Bool, +w: Fl.Val, +t: Dr.Tab, +u: Nt.Num, +x: R.Cx, -r: D.Rho(), +v: Cd.Val, h: R.Is(D.Imm.den(R.Cx.defs(x), w), v), e: {Fl.Val.is_num(u, w) == b : Bool}) -> One(Dr.Fit.if(b), Dr.Look.imm{w}, t, u, x, r, v):
  match b:
    case True{}:
      Ki.sig.use(Nt.Number, z => R.P2({w == Fl.Number.val(z) : Fl.Val}, Vn.Of(z, u)), One(Dr.Fit.ok{}, Dr.Look.imm{w}, t, u, x, r, v), Vn.is_num.val(u, w, e),
        z => p => Ki.p2.use({w == Fl.Number.val(z) : Fl.Val}, Vn.Of(z, u), One(Dr.Fit.ok{}, Dr.Look.imm{w}, t, u, x, r, v), p,
          q => k => (z, (Ki.some.inj(Cd.Val, v, D.K.num(z), Equal.trans(Maybe<&2, Cd.Val>, Some{v}, D.Imm.den(R.Cx.defs(x), w), Some{D.K.num(z)}, Equal.sym(Maybe<&2, Cd.Val>, D.Imm.den(R.Cx.defs(x), w), Some{v}, h),
            (%Equal.sym(Fl.Val, w, Fl.Number.val(z), q) : R.Is(D.Imm.den(R.Cx.defs(x), _), D.K.num(z)); Do.imm.num(R.Cx.defs(x), z)))), (k, q)))))
    case False{}:
      Unit{}

# a name whose sort says that it is a number of the kind w
def num.fit(b: Bool, +i: Nat, +e0: Dr.Ent, +t: Dr.Tab, +u: Nt.Num, +w: Nt.Num, -x: R.Cx, -r: D.Rho(), -v: Cd.Val, h: Sigma<&2, &2, Nt.Number, z => R.P2({v == D.K.num(z) : Cd.Val}, Vn.Of(z, w))>, e: {Nt.Num.is_eq(u, w) == b : Bool}) ->
  One(Dr.Fit.if(b), Dr.Look.nam{i, e0}, t, u, x, r, v):
  match b:
    case True{}:
      (+z, p) = h
      (q, k) = p
      (z, (q, ((%Equal.sym(Nt.Num, u, w, Vn.num.eq(u, w, e)) : Vn.Of(z, _); k), Unit{})))
    case False{}:
      Unit{}

def sorted.num(at: Maybe<&2, Fl.Atom>, -w: Nt.Num, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, h: R.Sorted(Dr.Sort.num{w}, at, x, i, env, v)) -> Sigma<&2, &2, Nt.Number, z => R.P2({v == D.K.num(z) : Cd.Val}, Vn.Of(z, w))>:
  (+z, p) = h
  (q, p2) = p
  (k, _) = p2
  (z, (q, k))

def one.ask(+i: Nat, +a: Fl.Atom, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.Sym, +t: Dr.Tab, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val,
  h: T.Look.is(Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}}, s, x, env, r, v),
  q: {Dr.Tab.look(t, s) == Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}} : Dr.Look}, g: Do.Big(v, x)) -> Asks(t, i, a, x, r):
  (e, h1) = h
  (d, _) = h1
  (v, (d, (place.at(t, s, i, Dr.Tab.look(t, s), Some{a}, e, {==}, Equal.cong(Dr.Look, Maybe<&2, Fl.Atom>, z => Look.place(z), Dr.Tab.look(t, s), Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}}, q)), g)))

def one.miss(+i: Nat, +nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.Sym, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val,
  h: T.Look.is(Dr.Look.nam{i, Dr.Ent{None{}, nd, so, up}}, s, x, env, r, v)) -> R.Named(r, i):
  (_, h1) = h
  (d, _) = h1
  (v, d)

def one.some(+i: Nat, +a: Fl.Atom, nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.Sym, +t: Dr.Tab, +u: Nt.Num, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val,
  h: T.Look.is(Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}}, s, x, env, r, v),
  q: {Dr.Tab.look(t, s) == Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}} : Dr.Look}, g: Do.Big(v, x),
  e: {Vd.node.sees(Dr.Fit, Vd.node.closure_mask(Dr.Fit, n0 => Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, n0, so, up}}, u), _ => Dr.Fit.ask{i, u, a})) == Vd.node.sees(Dr.Fit, Vd.node.def_f(Dr.Fit, _ => Dr.Fit.ask{i, u, a})) : Dr.Node -> Dr.Fit -> Type},
  ef: @+d0: Bool -> @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> {Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.fun{d0, fn, vs}, so, up}}, u) == Dr.Fit.no{} : Dr.Fit},
  ep: @+k: List<&2, Word(8n)> -> @+d0: Bool -> @+p: Dr.Sym -> {Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.pap{k, d0, p}, so, up}}, u) == Dr.Fit.no{} : Dr.Fit},
  ee: @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> {Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.exp{fn, vs}, so, up}}, u) == Dr.Fit.no{} : Dr.Fit}) ->
  One(Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}}, u), Dr.Look.nam{i, Dr.Ent{Some{a}, nd, so, up}}, t, u, x, r, v):
  Vd.node.closure_or(nd, Dr.Fit, n0 => Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, n0, so, up}}, u), _ => Dr.Fit.ask{i, u, a},
    n0 => f0 => T.Look.is(Dr.Look.nam{i, Dr.Ent{Some{a}, n0, so, up}}, s, x, env, r, v) -> {Dr.Tab.look(t, s) == Dr.Look.nam{i, Dr.Ent{Some{a}, n0, so, up}} : Dr.Look} -> One(f0, Dr.Look.nam{i, Dr.Ent{Some{a}, n0, so, up}}, t, u, x, r, v),
    n0 => h0 => q0 => one.ask(i, a, n0, so, up, s, t, x, env, r, v, h0, q0, g), e,
    d0 => fn => vs => _ => _ => (%Equal.sym(Dr.Fit, Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.fun{d0, fn, vs}, so, up}}, u), Dr.Fit.no{}, ef(d0, fn, vs)) : One(_, Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.fun{d0, fn, vs}, so, up}}, t, u, x, r, v); Unit{}),
    k => d0 => p => _ => _ => (%Equal.sym(Dr.Fit, Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.pap{k, d0, p}, so, up}}, u), Dr.Fit.no{}, ep(k, d0, p)) : One(_, Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.pap{k, d0, p}, so, up}}, t, u, x, r, v); Unit{}),
    fn => vs => _ => _ => (%Equal.sym(Dr.Fit, Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.exp{fn, vs}, so, up}}, u), Dr.Fit.no{}, ee(fn, vs)) : One(_, Dr.Look.nam{i, Dr.Ent{Some{a}, Dr.Node.exp{fn, vs}, so, up}}, t, u, x, r, v); Unit{}))(h, q)

def one.none(+i: Nat, nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.Sym, +t: Dr.Tab, +u: Nt.Num, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val,
  h: T.Look.is(Dr.Look.nam{i, Dr.Ent{None{}, nd, so, up}}, s, x, env, r, v),
  e: {Vd.node.sees(Dr.Fit, Vd.node.closure_mask(Dr.Fit, n0 => Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, n0, so, up}}, u), _ => Dr.Fit.miss{i})) == Vd.node.sees(Dr.Fit, Vd.node.def_f(Dr.Fit, _ => Dr.Fit.miss{i})) : Dr.Node -> Dr.Fit -> Type},
  ef: @+d0: Bool -> @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> {Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.fun{d0, fn, vs}, so, up}}, u) == Dr.Fit.no{} : Dr.Fit},
  ep: @+k: List<&2, Word(8n)> -> @+d0: Bool -> @+p: Dr.Sym -> {Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.pap{k, d0, p}, so, up}}, u) == Dr.Fit.no{} : Dr.Fit},
  ee: @+fn: Cd.Code -> @+vs: List<&2, Dr.Sym> -> {Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.exp{fn, vs}, so, up}}, u) == Dr.Fit.no{} : Dr.Fit}) ->
  One(Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, nd, so, up}}, u), Dr.Look.nam{i, Dr.Ent{None{}, nd, so, up}}, t, u, x, r, v):
  Vd.node.closure_or(nd, Dr.Fit, n0 => Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, n0, so, up}}, u), _ => Dr.Fit.miss{i},
    n0 => f0 => T.Look.is(Dr.Look.nam{i, Dr.Ent{None{}, n0, so, up}}, s, x, env, r, v) -> One(f0, Dr.Look.nam{i, Dr.Ent{None{}, n0, so, up}}, t, u, x, r, v),
    n0 => h0 => one.miss(i, n0, so, up, s, x, env, r, v, h0), e,
    d0 => fn => vs => _ => (%Equal.sym(Dr.Fit, Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.fun{d0, fn, vs}, so, up}}, u), Dr.Fit.no{}, ef(d0, fn, vs)) : One(_, Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.fun{d0, fn, vs}, so, up}}, t, u, x, r, v); Unit{}),
    k => d0 => p => _ => (%Equal.sym(Dr.Fit, Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.pap{k, d0, p}, so, up}}, u), Dr.Fit.no{}, ep(k, d0, p)) : One(_, Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.pap{k, d0, p}, so, up}}, t, u, x, r, v); Unit{}),
    fn => vs => _ => (%Equal.sym(Dr.Fit, Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.exp{fn, vs}, so, up}}, u), Dr.Fit.no{}, ee(fn, vs)) : One(_, Dr.Look.nam{i, Dr.Ent{None{}, Dr.Node.exp{fn, vs}, so, up}}, t, u, x, r, v); Unit{}))(h)

def fit.num(at: Maybe<&2, Fl.Atom>, nd: Dr.Node, +i: Nat, +w: Nt.Num, +up: Maybe<&2, Nat>, +u: Nt.Num) ->
  {Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{w}, up}}, u) == Dr.Fit.if(Nt.Num.is_eq(u, w)) : Dr.Fit}:
  match at:
    case Some{+a}:
      Vd.node.closure_or(nd, Dr.Fit, n0 => Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{Some{a}, n0, Dr.Sort.num{w}, up}}, u), _ => Dr.Fit.if(Nt.Num.is_eq(u, w)),
        _ => r => {r == Dr.Fit.if(Nt.Num.is_eq(u, w)) : Dr.Fit}, _ => {==}, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})
    case None{}:
      Vd.node.closure_or(nd, Dr.Fit, n0 => Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{None{}, n0, Dr.Sort.num{w}, up}}, u), _ => Dr.Fit.if(Nt.Num.is_eq(u, w)),
        _ => r => {r == Dr.Fit.if(Nt.Num.is_eq(u, w)) : Dr.Fit}, _ => {==}, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})

def one.ent(so: Dr.Sort, +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +up: Maybe<&2, Nat>, +i: Nat, +s: Dr.Sym, +t: Dr.Tab, +u: Nt.Num, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val,
  h: T.Look.is(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, s, x, env, r, v),
  q: {Dr.Tab.look(t, s) == Dr.Look.nam{i, Dr.Ent{at, nd, so, up}} : Dr.Look}, g: Do.Big(v, x)) ->
  One(Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, u), Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, t, u, x, r, v):
  match so:
    case Dr.Sort.num{+w}:
      (_, (_, (_, (_, (_, (so0, _)))))) = h
      %Equal.sym(Dr.Fit, Dr.Look.fit(Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{w}, up}}, u), Dr.Fit.if(Nt.Num.is_eq(u, w)), fit.num(at, nd, i, w, up, u)) :
        One(_, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{w}, up}}, t, u, x, r, v)
      num.fit(Nt.Num.is_eq(u, w), i, Dr.Ent{at, nd, Dr.Sort.num{w}, up}, t, u, w, x, r, v, sorted.num(at, w, x, i, env, v, so0), {==})
    case Dr.Sort.any{}:
      match at:
        case Some{+a}: one.some(i, a, nd, Dr.Sort.any{}, up, s, t, u, x, env, r, v, h, q, g, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})
        case None{}: one.none(i, nd, Dr.Sort.any{}, up, s, t, u, x, env, r, v, h, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})
    case Dr.Sort.free{}:
      match at:
        case Some{+a}: one.some(i, a, nd, Dr.Sort.free{}, up, s, t, u, x, env, r, v, h, q, g, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})
        case None{}: one.none(i, nd, Dr.Sort.free{}, up, s, t, u, x, env, r, v, h, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})
    case Dr.Sort.data{}:
      match at:
        case Some{+a}: one.some(i, a, nd, Dr.Sort.data{}, up, s, t, u, x, env, r, v, h, q, g, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})
        case None{}: one.none(i, nd, Dr.Sort.data{}, up, s, t, u, x, env, r, v, h, {==}, _ => _ => _ => {==}, _ => _ => _ => {==}, _ => _ => {==})

def one.fit(l: Dr.Look, +s: Dr.Sym, +t: Dr.Tab, +u: Nt.Num, +x: R.Cx, -env: Fl.Val, -r: D.Rho(), +v: Cd.Val, h: T.Look.is(l, s, x, env, r, v), q: {Dr.Tab.look(t, s) == l : Dr.Look}, g: Do.Big(v, x)) -> One(Dr.Look.fit(l, u), l, t, u, x, r, v):
  match l:
    case Dr.Look.imm{+w}:
      imm.fit(Fl.Val.is_num(u, w), w, t, u, x, r, v, h, {==})
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      one.ent(so, at, nd, up, i, s, t, u, x, env, r, v, h, q, g)
