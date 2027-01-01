# Drive, tests: the instruction case
# ==================================

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as S
import ./val_kit.bend as K
import ./code_step.bend as Sp
import ./test_ent.bend as En
import ./test_spot.bend as Pl
import ./test_step.bend as Ts
import ./test_known.bend as Kn
import ./test_num.bend as Tn
import ./test_pick.bend as Pk
import ./test_norm.bend as Tm
import ./test_arm.bend as Am
import ./test_held.bend as Hd
import ./code_act.bend as Ac
import ./code_kit.bend as Ki
import ./call_does.bend as Do
import ./call_calc.bend as Ca
import ./view_dr.bend as Vd
import ../../../Shared/proofs/nums.bend as Nu

# A number
# --------

# a value that is Data is no closure
def data.open(nd: Dr.Node, +E: D.Env, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, E, env, r, v), d: R.True(Cd.Val.is_data(v))) -> {R.Node.is_closure(nd) == False{} : Bool}:
  Vd.node.closure_or(nd, Bool, n0 => R.Node.is_closure(n0), _ => False{},
    n0 => b => R.Known(n0, E, env, r, v) -> R.True(Cd.Val.is_data(v)) -> {b == False{} : Bool}, _ => _ => _ => {==}, {==},
    d0 => f0 => vs0 => h0 => d1 => K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.fun{d0, f0, z}, w => R.True(Cd.Val.is_data(w)) -> {True{} == False{} : Bool}, v, h0, _ => _ => d2 => K.ff({True{} == False{} : Bool}, d2))(d1),
    k0 => d0 => p0 => h0 => d1 => K.map.use(D.Sym.den(D.Env.defs(E), r, p0), z => Cd.Val.pap{k0, d0, z}, w => R.True(Cd.Val.is_data(w)) -> {True{} == False{} : Bool}, v, h0, _ => _ => d2 => K.ff({True{} == False{} : Bool}, d2))(d1),
    f0 => vs0 => h0 => d1 => K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.exp{f0, z}, w => R.True(Cd.Val.is_data(w)) -> {True{} == False{} : Bool}, v, h0, _ => _ => d2 => K.ff({True{} == False{} : Bool}, d2))(d1))(h, d)

def num.sorted(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +u: Nt.Num, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v), +m1: Cd.Code,
  h: R.Sorted(Dr.Sort.num{u}, at, x, i, env, v)) -> R.Act.is(Dr.St.case.num(~limits, u, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}, t, m1), x, env):
  (+z, (+ev, (+fz, (+sz, fw)))) = h
  Tn.num.ok(~limits, u, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, z, (%ev : R.Is(D.Rho.at(r, i), _); g), Dr.Ent{at, nd, Dr.Sort.num{u}, up}, (%ev : R.EntOk(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, _); ke),
    data.open(nd, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v, ke), (%Equal.sym(Cd.Val, v, D.K.num(z), ev) : R.True(Cd.Val.is_data(_)); S.num.data(z))), fz, sz, fw, m1)

def num.ent(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +u: Nt.Num, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v), +m1: Cd.Code) ->
  R.Act.is(Dr.St.case.num(~limits, u, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}, t, m1), x, env):
  num.sorted(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, nd, u, up, ke, m1, En.ent.sorted(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v, ke))

# A value that no code has looked into
# ------------------------------------

def norm.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.norm(~limits, e0, Sp.at(c, e, fs, t, o), i), x, env):
  Tm.norm.ok(~limits, e0, i, Dr.Run.code{c, e}, fs, t, o, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), v, g, ke, cl,
    q => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.case.none(v, k, l, h1, m1, xs, gs, q))))

# ask first whether the value is a Nat, when K held it
def count.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), p: R.True(R.Cx.plain(x)), +b: Do.Big(v, x)) ->
  R.Act.is(Dr.St.count(~limits, e0, Sp.at(c, e, fs, t, o), i), x, env):
  +st = Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp)
  Ac.use.ok(~limits, e0, Dr.St{Dr.Run.code{c, e}, fs, t, o}, i, a => Dr.Act.guard{Nt.Num.nat{}, a, Dr.St.names(Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(e0, Nt.Num.nat{})))}, x, env, r, n, st, (v, g),
    a => q => (p, Ca.guard.ent(e0, i, Nt.Num.nat{}, a, Dr.Run.code{c, e}, fs, t, o, x, env, r, n, st, v, g, q, b, ke)))

def look.if(~limits: Cfg.Limits, held: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs), eh: {Dr.St.holds(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, i) == held : Bool}) ->
  R.Act.is(Dr.St.look.if(~limits, held, e0, Sp.at(c, e, fs, t, o), i), x, env):
  match held:
    case True{}:
      Ki.p2.use(R.True(R.Cx.plain(x)), Do.Big(v, x), R.Act.is(Dr.St.count(~limits, e0, Sp.at(c, e, fs, t, o), i), x, env),
        Hd.holds.big(~limits, c, e, fs, t, o, i, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), v, g, eh),
        p => b => count.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, p, b))
    case False{}: norm.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)

def look.of(~limits: Cfg.Limits, u: Nt.Special, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.look(~limits, u, e0, Sp.at(c, e, fs, t, o), i), x, env):
  match u:
    case Nt.Special.zero{}: look.if(~limits, Dr.St.holds(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk, {==})
    case Nt.Special.succ{}: look.if(~limits, Dr.St.holds(~limits, Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk, {==})
    case Nt.Special.wnil{}: norm.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)
    case Nt.Special.wcon{}: norm.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)
    case Nt.Special.u32{}: norm.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)
    case Nt.Special.none{}: norm.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)

def look.ok(~limits: Cfg.Limits, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.look(~limits, Nt.Special.of(k), e0, Sp.at(c, e, fs, t, o), i), x, env):
  look.of(~limits, Nt.Special.of(k), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)

# a row whose first symbol is the label lb, if it is one
def row.if(~limits: Cfg.Limits, lb: Maybe<&2, List<&2, Word(8n)>>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +a: Dr.Sym, +as: List<&2, Dr.Sym>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v),
  +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs), +el: {Dr.Look.label(Dr.Tab.look(t, a)) == lb : Maybe<&2, List<&2, Word(8n)>>}) ->
  R.Act.is(Dr.St.case.other(~limits, lb, as, Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, Sp.at(c, e, fs, t, o), i, k, l, h1, m1, e, t), x, env):
  match lb:
    case Some{+j}: Kn.row.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, a, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v, ke), el, kk)
    case None{}: look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, ke, {==}, k, l, h1, m1, kk)

# Functions and thunks
# --------------------

def closed(nd: Dr.Node, +E: D.Env, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, E, env, r, v), c: R.True(R.Node.is_closure(nd))) -> {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}:
  Vd.node.closure_or(nd, Bool, n0 => R.Node.is_closure(n0), _ => False{},
    n0 => b => R.Known(n0, E, env, r, v) -> R.True(b) -> {R.K.view(v) == None{} : Maybe<&2, R.Ctor>},
    _ => _ => c0 => K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c0), {==},
    d0 => f0 => vs0 => h0 => _ => K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.fun{d0, f0, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h0, _ => _ => {==}),
    k0 => d0 => p0 => h0 => _ => K.map.use(D.Sym.den(D.Env.defs(E), r, p0), z => Cd.Val.pap{k0, d0, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h0, _ => _ => {==}),
    f0 => vs0 => h0 => _ => K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.exp{f0, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h0, _ => _ => {==}))(h, c)

# What the optimizer sees of the value
# ------------------------------------

def case.known(~limits: Cfg.Limits, so: Dr.Sort, +i: Nat, +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code,
  -a: Dr.Act,
  e0: {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.any{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == a : Dr.Act},
  e1: {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == a : Dr.Act},
  e2: {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == a : Dr.Act},
  e3: @+u: Nt.Num -> {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == a : Dr.Act},
  h: R.Act.is(a, x, env)) -> R.Act.is(Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env):
  match so:
    case Dr.Sort.any{}: (%Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.any{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), a, e0) : R.Act.is(_, x, env); h)
    case Dr.Sort.free{}: (%Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), a, e1) : R.Act.is(_, x, env); h)
    case Dr.Sort.data{}: (%Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), a, e2) : R.Act.is(_, x, env); h)
    case Dr.Sort.num{+u}: (%Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), a, e3(u)) : R.Act.is(_, x, env); h)

def case.num_or(~limits: Cfg.Limits, so: Dr.Sort, +i: Nat, +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +ke: R.EntOk(Dr.Ent{at, nd, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code,
  -r0: Dr.Sort -> Dr.Act,
  e0: {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.any{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == r0(Dr.Sort.any{}) : Dr.Act},
  e1: {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == r0(Dr.Sort.free{}) : Dr.Act},
  e2: {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == r0(Dr.Sort.data{}) : Dr.Act},
  e3: @+u: Nt.Num -> {Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t) == Dr.St.case.num(~limits, u, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}, t, m1) : Dr.Act},
  hf: @+s0: Dr.Sort -> @+ke0: R.EntOk(Dr.Ent{at, nd, s0, up}, x, i, env, r, v) -> R.Act.is(r0(s0), x, env)) ->
  R.Act.is(Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env):
  match so:
    case Dr.Sort.num{+u}:
      %Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), Dr.St.case.num(~limits, u, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}, t, m1), e3(u)) : R.Act.is(_, x, env)
      num.ent(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, nd, u, up, ke, m1)
    case Dr.Sort.any{}: (%Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.any{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), r0(Dr.Sort.any{}), e0) : R.Act.is(_, x, env); hf(Dr.Sort.any{}, ke))
    case Dr.Sort.free{}: (%Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.free{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), r0(Dr.Sort.free{}), e1) : R.Act.is(_, x, env); hf(Dr.Sort.free{}, ke))
    case Dr.Sort.data{}: (%Equal.sym(Dr.Act, Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, Dr.Sort.data{}, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), r0(Dr.Sort.data{}), e2) : R.Act.is(_, x, env); hf(Dr.Sort.data{}, ke))

def case.pick(~limits: Cfg.Limits, so: Dr.Sort, +i: Nat, +at: Maybe<&2, Fl.Atom>, +r0: Nt.Rel, +a0: Dr.Sym, +b0: Dr.Sym, +x0: Dr.Sym, +y0: Dr.Sym, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +ke: R.EntOk(Dr.Ent{at, Dr.Node.pick{r0, a0, b0, x0, y0}, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, Dr.Node.pick{r0, a0, b0, x0, y0}, so, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env):
  match so:
    case Dr.Sort.num{+u}: num.ent(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.pick{r0, a0, b0, x0, y0}, u, up, ke, m1)
    case Dr.Sort.data{}: Pk.pick.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, a0, b0, r0, x0, y0, up, ke, m1)
    case Dr.Sort.any{}: look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.pick{r0, a0, b0, x0, y0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Sort.free{}: look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.pick{r0, a0, b0, x0, y0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)

def case.nam(~limits: Cfg.Limits, +i: Nat, +at: Maybe<&2, Fl.Atom>, nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +ke: R.EntOk(Dr.Ent{at, nd, so, up}, x, i, env, r, v), +k: List<&2, Word(8n)>, +l: Nat, +few: R.True(Nat.is_lt(l, Nu.n16())), +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.of(~limits, Dr.Look.nam{i, Dr.Ent{at, nd, so, up}}, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env):
  match nd:
    case Dr.Node.ctor{+j, +as}:
      case.known(~limits, so, i, at, Dr.Node.ctor{j, as}, up, c, e, fs, t, o, x, env, k, l, h1, m1, Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), {==}, {==}, {==}, _ => {==},
        Kn.ctor.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.ctor{j, as}, so, up}, x, i, env, r, v, ke), kk))
    case Dr.Node.view{+j, +as}:
      case.known(~limits, so, i, at, Dr.Node.view{j, as}, up, c, e, fs, t, o, x, env, k, l, h1, m1, Dr.St.case.known(Sp.at(c, e, fs, t, o), j, as, k, l, h1, m1, e, t), {==}, {==}, {==}, _ => {==},
        Kn.view.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.view{j, as}, so, up}, x, i, env, r, v, ke), kk))
    case Dr.Node.norm{+a0}:
      case.num_or(~limits, so, i, at, Dr.Node.norm{a0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1,
        s0 => Dr.St.emit(~limits, Sp.at(c, e, fs, t, o), _ => Dr.Act.test(Dr.Fork.arm{a0, k, l}, Dr.St.hit(Sp.at(c, e, fs, t, o), h1, e, a0, i, Dr.Ent{at, Dr.Node.norm{a0}, s0, up}, k, l), Dr.St.go(Sp.at(c, e, fs, t, o), m1, e, t), m1)),
        {==}, {==}, {==}, _ => {==}, s0 => ke0 => Am.arm.ok(~limits, a0, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, at, s0, up, ke0, g, k, l, few, h1, m1, kk))
    case Dr.Node.fun{+d0, +f0, +vs0}:
      case.num_or(~limits, so, i, at, Dr.Node.fun{d0, f0, vs0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, _ => Dr.Act.stuck(), {==}, {==}, {==}, _ => {==},
        s0 => ke0 => Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.fun{d0, f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.fun{d0, f0, vs0}, s0, up}, x, i, env, r, v, ke0), {==})))
    case Dr.Node.pap{+k0, +d0, +p0}:
      case.num_or(~limits, so, i, at, Dr.Node.pap{k0, d0, p0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, _ => Dr.Act.stuck(), {==}, {==}, {==}, _ => {==},
        s0 => ke0 => Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.pap{k0, d0, p0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.pap{k0, d0, p0}, s0, up}, x, i, env, r, v, ke0), {==})))
    case Dr.Node.exp{+f0, +vs0}:
      case.num_or(~limits, so, i, at, Dr.Node.exp{f0, vs0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, _ => Dr.Act.stuck(), {==}, {==}, {==}, _ => {==},
        s0 => ke0 => Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.exp{f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.exp{f0, vs0}, s0, up}, x, i, env, r, v, ke0), {==})))
    case Dr.Node.row{Con{+a, +as}}:
      case.num_or(~limits, so, i, at, Dr.Node.row{Con{a, as}}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1,
        s0 => Dr.St.case.other(~limits, Dr.Look.label(Dr.Tab.look(t, a)), as, Dr.Ent{at, Dr.Node.row{Con{a, as}}, s0, up}, Sp.at(c, e, fs, t, o), i, k, l, h1, m1, e, t),
        {==}, {==}, {==}, _ => {==}, s0 => ke0 => row.if(~limits, Dr.Look.label(Dr.Tab.look(t, a)), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, a, as, s0, up, ke0, k, l, h1, m1, kk, {==}))
    case Dr.Node.row{Nil{}}:
      case.num_or(~limits, so, i, at, Dr.Node.row{Nil{}}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1,
        s0 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.row{Nil{}}, s0, up}, Sp.at(c, e, fs, t, o), i),
        {==}, {==}, {==}, _ => {==}, s0 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.row{Nil{}}, s0, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.pick{+r0, +a0, +b0, +x0, +y0}:
      case.pick(~limits, so, i, at, r0, a0, b0, x0, y0, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, kk)
    case Dr.Node.any{}:
      case.num_or(~limits, so, i, at, Dr.Node.any{}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s0 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.any{}, s0, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s0 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.any{}, s0, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.tup{+q0, +a0, +b0}:
      case.num_or(~limits, so, i, at, Dr.Node.tup{q0, a0, b0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s0 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.tup{q0, a0, b0}, s0, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s0 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tup{q0, a0, b0}, s0, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.two{+l0, +a0, +b0}:
      case.num_or(~limits, so, i, at, Dr.Node.two{l0, a0, b0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s0 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.two{l0, a0, b0}, s0, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s0 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.two{l0, a0, b0}, s0, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.part{+s0, +f0, +j0}:
      case.num_or(~limits, so, i, at, Dr.Node.part{s0, f0, j0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s1 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.part{s0, f0, j0}, s1, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s1 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.part{s0, f0, j0}, s1, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.rest{+s0, +n0}:
      case.num_or(~limits, so, i, at, Dr.Node.rest{s0, n0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s1 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.rest{s0, n0}, s1, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s1 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.rest{s0, n0}, s1, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.tail{+s0, +n0, +as0}:
      case.num_or(~limits, so, i, at, Dr.Node.tail{s0, n0, as0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s1 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.tail{s0, n0, as0}, s1, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s1 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tail{s0, n0, as0}, s1, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.open{+n0}:
      case.num_or(~limits, so, i, at, Dr.Node.open{n0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s1 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.open{n0}, s1, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s1 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.open{n0}, s1, up}, ke0, {==}, k, l, h1, m1, kk))
    case Dr.Node.prim{+p0, +a0, +b0}:
      case.num_or(~limits, so, i, at, Dr.Node.prim{p0, a0, b0}, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, h1, m1, s1 => Dr.St.look(~limits, Nt.Special.of(k), Dr.Ent{at, Dr.Node.prim{p0, a0, b0}, s1, up}, Sp.at(c, e, fs, t, o), i), {==}, {==}, {==}, _ => {==}, s1 => ke0 => look.ok(~limits, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.prim{p0, a0, b0}, s1, up}, ke0, {==}, k, l, h1, m1, kk))

def case.of(~limits: Cfg.Limits, lk: Dr.Look, -s: Dr.Sym, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, hl: T.Look.is(lk, s, x, env, r, v), +k: List<&2, Word(8n)>, +l: Nat, +few: R.True(Nat.is_lt(l, Nu.n16())), +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.of(~limits, lk, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env):
  match lk:
    case Dr.Look.imm{+u}: Kn.const.ok(u, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, hl, kk)
    case Dr.Look.con{_, _}: Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, +nd, +so, +up}}:
      (_, (+g, ke)) = hl
      case.nam(~limits, i, at, nd, so, up, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, g, ke, k, l, few, h1, m1, kk)
