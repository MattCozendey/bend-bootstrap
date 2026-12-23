# Drive, tests: the instruction case
# ==================================

import Base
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

# A number
# --------

# a value that is Data is no closure
def data.open(nd: Dr.Node, +E: D.Env, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, E, env, r, v), d: R.True(Cd.Val.is_data(v))) -> {R.Node.is_closure(nd) == False{} : Bool}:
  match nd:
    case Dr.Node.any{}:
      {==}
    case Dr.Node.tup{_, _, _}:
      {==}
    case Dr.Node.row{_}:
      {==}
    case Dr.Node.ctor{_, _}:
      {==}
    case Dr.Node.norm{_}:
      {==}
    case Dr.Node.view{_, _}:
      {==}
    case Dr.Node.two{_, _, _}:
      {==}
    case Dr.Node.fun{+d0, +f0, +vs0}:
      K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.fun{d0, f0, z}, w => R.True(Cd.Val.is_data(w)) -> {True{} == False{} : Bool}, v, h, zs => p => d2 => K.ff({True{} == False{} : Bool}, d2))(d)
    case Dr.Node.pap{+k0, +d0, +p0}:
      K.map.use(D.Sym.den(D.Env.defs(E), r, p0), z => Cd.Val.pap{k0, d0, z}, w => R.True(Cd.Val.is_data(w)) -> {True{} == False{} : Bool}, v, h, zs => p => d2 => K.ff({True{} == False{} : Bool}, d2))(d)
    case Dr.Node.exp{+f0, +vs0}:
      K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.exp{f0, z}, w => R.True(Cd.Val.is_data(w)) -> {True{} == False{} : Bool}, v, h, zs => p => d2 => K.ff({True{} == False{} : Bool}, d2))(d)
    case Dr.Node.part{_, _, _}:
      {==}
    case Dr.Node.rest{_, _}:
      {==}
    case Dr.Node.tail{_, _, _}:
      {==}
    case Dr.Node.open{_}:
      {==}
    case Dr.Node.prim{_, _, _}:
      {==}
    case Dr.Node.pick{_, _, _, _, _}:
      {==}

def num.sorted(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +u: Nt.Num, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v), +m1: Cd.Code,
  h: R.Sorted(Dr.Sort.num{u}, at, x, i, env, v)) -> R.Act.is(Dr.St.case.num(u, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}, t, m1), x, env):
  match h:
    case (+z, (+ev, (+fz, (+sz, fw)))):
      Tn.num.ok(u, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, z, (%ev : R.Is(D.Rho.at(r, i), _); g), Dr.Ent{at, nd, Dr.Sort.num{u}, up}, (%ev : R.EntOk(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, _); ke),
        data.open(nd, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v, ke), (%Equal.sym(Cd.Val, v, D.K.num(z), ev) : R.True(Cd.Val.is_data(_)); S.num.data(z))), fz, sz, fw, m1)

def num.ent(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +nd: Dr.Node, +u: Nt.Num, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v), +m1: Cd.Code) ->
  R.Act.is(Dr.St.case.num(u, Sp.at(c, e, fs, t, o), i, Dr.Ent{at, nd, Dr.Sort.num{u}, up}, t, m1), x, env):
  num.sorted(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, nd, u, up, ke, m1, En.ent.sorted(Dr.Ent{at, nd, Dr.Sort.num{u}, up}, x, i, env, r, v, ke))

# A value that no code has looked into
# ------------------------------------

def norm.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.norm(e0, Sp.at(c, e, fs, t, o), i), x, env):
  Tm.norm.ok(e0, i, Dr.Run.code{c, e}, fs, t, o, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), Pl.Spot.tab(c, e, fs, t, o, x, env, r, n, xs, gs, sp), v, g, ke, cl,
    q => (1n+n, Equal.trans(Cd.Step, R.Cx.at(x, 1n+n), Cd.Step.case(v, k, l, h1, m1, xs, gs), Cd.Step.stuck{}, kk, Ts.case.none(v, k, l, h1, m1, xs, gs, q))))

# ask first whether the value is a Nat, when K held it
def count.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), p: R.True(R.Cx.plain(x)), +b: Do.Big(v, x)) ->
  R.Act.is(Dr.St.count(e0, Sp.at(c, e, fs, t, o), i), x, env):
  +st = Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp)
  Ac.use.ok(e0, Dr.St{Dr.Run.code{c, e}, fs, t, o}, i, a => Dr.Act.guard{Nt.Num.nat{}, a, Dr.St.names(Dr.St{Dr.Run.code{c, e}, fs, t, o}, Dr.Tab.set(t, i, Dr.Ent.num(e0, Nt.Num.nat{})))}, x, env, r, n, st, (v, g),
    a => q => (p, Ca.guard.ent(e0, i, Nt.Num.nat{}, a, Dr.Run.code{c, e}, fs, t, o, x, env, r, n, st, v, g, q, b, ke)))

def look.if(held: Bool, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs), eh: {Dr.St.holds(Dr.St{Dr.Run.code{c, e}, fs, t, o}, i) == held : Bool}) ->
  R.Act.is(Dr.St.look.if(held, e0, Sp.at(c, e, fs, t, o), i), x, env):
  match held:
    case True{}:
      Ki.p2.use(R.True(R.Cx.plain(x)), Do.Big(v, x), R.Act.is(Dr.St.count(e0, Sp.at(c, e, fs, t, o), i), x, env),
        Hd.holds.big(c, e, fs, t, o, i, x, env, r, n, Pl.Spot.st(c, e, fs, t, o, x, env, r, n, xs, gs, sp), v, g, eh),
        p => b => count.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, p, b))
    case False{}:
      norm.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)

def look.of(u: Nt.Special, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.look(u, e0, Sp.at(c, e, fs, t, o), i), x, env):
  match u:
    case Nt.Special.zero{}:
      look.if(Dr.St.holds(Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk, {==})
    case Nt.Special.succ{}:
      look.if(Dr.St.holds(Dr.St{Dr.Run.code{c, e}, fs, t, o}, i), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk, {==})
    case Nt.Special.wnil{}:
      norm.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)
    case Nt.Special.wcon{}:
      norm.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)
    case Nt.Special.u32{}:
      norm.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)
    case Nt.Special.none{}:
      norm.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)

def look.ok(+c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +e0: Dr.Ent, +ke: R.EntOk(e0, x, i, env, r, v), +cl: {R.Node.is_closure(Dr.Ent.node(e0)) == False{} : Bool}, +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.look(Nt.Special.of(k), e0, Sp.at(c, e, fs, t, o), i), x, env):
  look.of(Nt.Special.of(k), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, e0, ke, cl, k, l, h1, m1, kk)

# a row whose first symbol is the label lb, if it is one
def row.if(lb: Maybe<&2, List<&2, Word(8n)>>, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +i: Nat, +v: Cd.Val, +g: R.Is(D.Rho.at(r, i), v), +at: Maybe<&2, Fl.Atom>, +a: Dr.Sym, +as: List<&2, Dr.Sym>, +so: Dr.Sort, +up: Maybe<&2, Nat>, +ke: R.EntOk(Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v),
  +k: List<&2, Word(8n)>, +l: Nat, +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs), +el: {Dr.Look.label(Dr.Tab.look(t, a)) == lb : Maybe<&2, List<&2, Word(8n)>>}) ->
  R.Act.is(Dr.St.case.other(lb, as, Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, Sp.at(c, e, fs, t, o), i, k, l, h1, m1, e, t), x, env):
  match lb:
    case Some{+j}:
      Kn.row.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, a, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, x, i, env, r, v, ke), el, kk)
    case None{}:
      look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.row{Con{a, as}}, so, up}, ke, {==}, k, l, h1, m1, kk)

# Functions and thunks
# --------------------

def closed(nd: Dr.Node, +E: D.Env, -env: Fl.Val, +r: D.Rho(), -v: Cd.Val, h: R.Known(nd, E, env, r, v), c: R.True(R.Node.is_closure(nd))) -> {R.K.view(v) == None{} : Maybe<&2, R.Ctor>}:
  match nd:
    case Dr.Node.any{}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.tup{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.row{_}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.ctor{_, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.norm{_}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.view{_, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.two{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.fun{+d0, +f0, +vs0}:
      K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.fun{d0, f0, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, zs => p => {==})
    case Dr.Node.pap{+k0, +d0, +p0}:
      K.map.use(D.Sym.den(D.Env.defs(E), r, p0), z => Cd.Val.pap{k0, d0, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, zs => p => {==})
    case Dr.Node.exp{+f0, +vs0}:
      K.map.use(D.Syms.den(D.Env.defs(E), r, vs0), z => Cd.Val.exp{f0, z}, w => {R.K.view(w) == None{} : Maybe<&2, R.Ctor>}, v, h, zs => p => {==})
    case Dr.Node.part{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.rest{_, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.tail{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.open{_}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.prim{_, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)
    case Dr.Node.pick{_, _, _, _, _}:
      K.ff({R.K.view(v) == None{} : Maybe<&2, R.Ctor>}, c)

# What the optimizer sees of the value
# ------------------------------------

def case.of(lk: Dr.Look, -s: Dr.Sym, +c: Cd.Code, +e: List<&2, Dr.Sym>, +fs: List<&2, Dr.Fr>, +t: Dr.Tab, +o: Dr.Mode, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +xs: Cd.Val, +gs: List<&2, Cd.Frame>, +sp: Pl.Spot(c, e, fs, t, o, x, env, r, n, xs, gs), +v: Cd.Val, hl: T.Look.is(lk, s, x, env, r, v), +k: List<&2, Word(8n)>, +l: Nat, +few: R.True(Nat.is_lt(l, 16n)), +h1: Cd.Code, +m1: Cd.Code, +kk: Kn.Casing(x, n, v, k, l, h1, m1, xs, gs)) ->
  R.Act.is(Dr.St.case.of(lk, Sp.at(c, e, fs, t, o), k, l, h1, m1, e, t), x, env):
  match lk:
    case Dr.Look.imm{+u}:
      Kn.const.ok(u, c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, hl, kk)
    case Dr.Look.con{_, _}:
      Unit{}
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.any{}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.any{}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.any{}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.any{}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.any{}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tup{+q0, +a0, +b0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.tup{q0, a0, b0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tup{+q0, +a0, +b0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tup{q0, a0, b0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tup{+q0, +a0, +b0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tup{q0, a0, b0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tup{+q0, +a0, +b0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tup{q0, a0, b0}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{+as0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.row{as0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{Nil{}}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.row{Nil{}}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{Con{+a, +as}}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          row.if(Dr.Look.label(Dr.Tab.look(t, a)), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, a, as, Dr.Sort.any{}, up, ke, k, l, h1, m1, kk, {==})
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{Nil{}}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.row{Nil{}}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{Con{+a, +as}}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          row.if(Dr.Look.label(Dr.Tab.look(t, a)), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, a, as, Dr.Sort.free{}, up, ke, k, l, h1, m1, kk, {==})
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{Nil{}}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.row{Nil{}}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.row{Con{+a, +as}}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          row.if(Dr.Look.label(Dr.Tab.look(t, a)), c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, a, as, Dr.Sort.data{}, up, ke, k, l, h1, m1, kk, {==})
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.ctor{+j, +as}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.ctor.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.ctor{j, as}, Dr.Sort.any{}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.ctor{+j, +as}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.ctor.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.ctor{j, as}, Dr.Sort.free{}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.ctor{+j, +as}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.ctor.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.ctor{j, as}, Dr.Sort.data{}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.ctor{+j, +as}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.ctor.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.ctor{j, as}, Dr.Sort.num{u}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.norm{+a0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.norm{a0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.norm{+a0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Am.arm.ok(a0, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, at, Dr.Sort.any{}, up, ke, g, k, l, few, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.norm{+a0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Am.arm.ok(a0, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, at, Dr.Sort.free{}, up, ke, g, k, l, few, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.norm{+a0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Am.arm.ok(a0, c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, at, Dr.Sort.data{}, up, ke, g, k, l, few, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.view{+j, +as}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.view.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.view{j, as}, Dr.Sort.any{}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.view{+j, +as}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.view.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.view{j, as}, Dr.Sort.free{}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.view{+j, +as}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.view.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.view{j, as}, Dr.Sort.data{}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.view{+j, +as}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (_, ke)):
          Kn.view.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, j, as, k, l, h1, m1, En.ent.known(Dr.Ent{at, Dr.Node.view{j, as}, Dr.Sort.num{u}, up}, x, i, env, r, v, ke), kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.two{+l0, +a0, +b0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.two{l0, a0, b0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.two{+l0, +a0, +b0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.two{l0, a0, b0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.two{+l0, +a0, +b0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.two{l0, a0, b0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.two{+l0, +a0, +b0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.two{l0, a0, b0}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.fun{+d0, +f0, +vs0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.fun{d0, f0, vs0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.fun{+d0, +f0, +vs0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.fun{d0, f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.fun{d0, f0, vs0}, Dr.Sort.any{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.fun{+d0, +f0, +vs0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.fun{d0, f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.fun{d0, f0, vs0}, Dr.Sort.free{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.fun{+d0, +f0, +vs0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.fun{d0, f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.fun{d0, f0, vs0}, Dr.Sort.data{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pap{+k0, +d0, +p0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.pap{k0, d0, p0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pap{+k0, +d0, +p0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.pap{k0, d0, p0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.pap{k0, d0, p0}, Dr.Sort.any{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pap{+k0, +d0, +p0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.pap{k0, d0, p0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.pap{k0, d0, p0}, Dr.Sort.free{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pap{+k0, +d0, +p0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.pap{k0, d0, p0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.pap{k0, d0, p0}, Dr.Sort.data{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.exp{+f0, +vs0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.exp{f0, vs0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.exp{+f0, +vs0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.exp{f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.exp{f0, vs0}, Dr.Sort.any{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.exp{+f0, +vs0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.exp{f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.exp{f0, vs0}, Dr.Sort.free{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.exp{+f0, +vs0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Kn.none.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, v, k, l, h1, m1, kk, closed(Dr.Node.exp{f0, vs0}, R.Cx.env(x), env, r, v, En.ent.known(Dr.Ent{at, Dr.Node.exp{f0, vs0}, Dr.Sort.data{}, up}, x, i, env, r, v, ke), {==}))
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.part{+s0, +f0, +j0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.part{s0, f0, j0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.part{+s0, +f0, +j0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.part{s0, f0, j0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.part{+s0, +f0, +j0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.part{s0, f0, j0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.part{+s0, +f0, +j0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.part{s0, f0, j0}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.rest{+s0, +n0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.rest{s0, n0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.rest{+s0, +n0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.rest{s0, n0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.rest{+s0, +n0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.rest{s0, n0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.rest{+s0, +n0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.rest{s0, n0}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tail{+s0, +n0, +as0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.tail{s0, n0, as0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tail{+s0, +n0, +as0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tail{s0, n0, as0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tail{+s0, +n0, +as0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tail{s0, n0, as0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.tail{+s0, +n0, +as0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.tail{s0, n0, as0}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.open{+n0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.open{n0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.open{+n0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.open{n0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.open{+n0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.open{n0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.open{+n0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.open{n0}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.prim{+p0, +a0, +b0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.prim{p0, a0, b0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.prim{+p0, +a0, +b0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.prim{p0, a0, b0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.prim{+p0, +a0, +b0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.prim{p0, a0, b0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.prim{+p0, +a0, +b0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.prim{p0, a0, b0}, Dr.Sort.data{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pick{+r0, +a0, +b0, +x0, +y0}, Dr.Sort.num{+u}, +up}}:
      match hl:
        case (_, (+g, ke)):
          num.ent(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, Dr.Node.pick{r0, a0, b0, x0, y0}, u, up, ke, m1)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pick{+r0, +a0, +b0, +x0, +y0}, Dr.Sort.any{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.pick{r0, a0, b0, x0, y0}, Dr.Sort.any{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pick{+r0, +a0, +b0, +x0, +y0}, Dr.Sort.free{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          look.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, Dr.Ent{at, Dr.Node.pick{r0, a0, b0, x0, y0}, Dr.Sort.free{}, up}, ke, {==}, k, l, h1, m1, kk)
    case Dr.Look.nam{+i, Dr.Ent{+at, Dr.Node.pick{+r0, +a0, +b0, +x0, +y0}, Dr.Sort.data{}, +up}}:
      match hl:
        case (_, (+g, ke)):
          Pk.pick.ok(c, e, fs, t, o, x, env, r, n, xs, gs, sp, i, v, g, at, a0, b0, r0, x0, y0, up, ke, m1)
