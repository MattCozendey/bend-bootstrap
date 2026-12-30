# Drive: functions and thunks that are built
# ==========================================
#
# The block of a function or a thunk captures the values of its template. A def with its
# first arguments has a block of its own, which gets them as they are.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Face/impl.bend as Fc
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_syms.bend as Sm
import ./tab_made.bend as Md
import ./val_kit.bend as K
import ./call_take.bend as Ta
import ./name_pair.bend as N
import ./name_op.bend as O
import ./name_fun.bend as F

# Closures
# --------

# m makes the function or the thunk v, which the name i stands for
def hold.ok(m: Dr.Made, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +i: Nat, +nd: Dr.Node, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(R.Node.is_closure(nd)), k: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), a: T.Made.closes(m, x, env, r, v)) ->
  R.Act.is(Dr.Made.hold(m, s, i, nd), x, env):
  match m:
    case Dr.Made.ok{+t, +as}:
      match a:
        case (+us, (+ys, (b, d))):
          (r, (n, (us, (ys, (v, (h, (b, (d, (hi, (c, k))))))))))
    case Dr.Made.miss{+j, +t}:
      O.task.ok(s, x, env, r, n, h, j, a)
    case Dr.Made.no{}:
      Unit{}

def fun.ok(~limits: Cfg.Limits, +d: Bool, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +k: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.fun{d, f, vs}), v)) ->
  R.Act.is(Dr.Made.hold(Dr.Fun.tpl(~limits, Dr.St.tab(s), d, f, vs), s, i, Dr.Node.fun{d, f, vs}), x, env):
  K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, w => @hi: R.Is(D.Rho.at(r, i), w) -> R.Act.is(Dr.Made.hold(Dr.Fun.tpl(~limits, Dr.St.tab(s), d, f, vs), s, i, Dr.Node.fun{d, f, vs}), x, env), v, k,
    +xs => +a => hi2 => hold.ok(Dr.Fun.tpl(~limits, Dr.St.tab(s), d, f, vs), s, x, env, r, n, h, i, Dr.Node.fun{d, f, vs}, Cd.Val.fun{d, f, xs}, hi2, {==}, Sm.map.mk(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, xs, a),
      T.fun.tpl(~limits, Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), d, f, vs, xs, a)))(hi)

def exp.ok(~limits: Cfg.Limits, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +k: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.exp{f, vs}), v)) ->
  R.Act.is(Dr.Made.hold(Dr.Exp.tpl(~limits, Dr.St.tab(s), f, vs), s, i, Dr.Node.exp{f, vs}), x, env):
  K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, w => @hi: R.Is(D.Rho.at(r, i), w) -> R.Act.is(Dr.Made.hold(Dr.Exp.tpl(~limits, Dr.St.tab(s), f, vs), s, i, Dr.Node.exp{f, vs}), x, env), v, k,
    +xs => +a => hi2 => hold.ok(Dr.Exp.tpl(~limits, Dr.St.tab(s), f, vs), s, x, env, r, n, h, i, Dr.Node.exp{f, vs}, Cd.Val.exp{f, xs}, hi2, {==}, Sm.map.mk(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, xs, a),
      T.exp.tpl(~limits, Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), f, vs, xs, a)))(hi)

# A def with some of its arguments
# --------------------------------

# a block that captures the list of the arguments
def pap.hold(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +xs: Cd.Val, hi: R.Is(D.Rho.at(r, i), Cd.Val.pap{k, d, xs}), +a: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs)) ->
  R.Act.is(Dr.Made.hold(Dr.Pap.tpl(~limits, Dr.St.tab(s), k, d, p), s, i, Dr.Node.pap{k, d, p}), x, env):
  hold.ok(Dr.Pap.tpl(~limits, Dr.St.tab(s), k, d, p), s, x, env, r, n, h, i, Dr.Node.pap{k, d, p}, Cd.Val.pap{k, d, xs}, hi, {==}, Sm.map.mk(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{k, d, z}, xs, a),
    T.pap.tpl(~limits, Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), k, d, p, xs, a))

# The checker unfolds a template with all its fuel when it compares two acts, which takes
# seconds. So there is one def for each step that needs this: *.none, *.build
def pap.none(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +xs: Cd.Val, hi: R.Is(D.Rho.at(r, i), Cd.Val.pap{k, d, xs}), +a: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs)) ->
  R.Act.is(Dr.St.build.pap(~limits, None{}, s, i, k, d, p), x, env):
  pap.hold(~limits, k, d, p, s, x, env, r, n, h, i, xs, hi, a)

def fun.build(~limits: Cfg.Limits, +so: Dr.Sort, +up: Maybe<&2, Nat>, +cx: Dr.Ctx, +d: Bool, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +k: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.fun{d, f, vs}), v)) ->
  R.Act.is(Dr.St.build(~limits, Dr.Ent{None{}, Dr.Node.fun{d, f, vs}, so, up}, cx, s, i), x, env):
  fun.ok(~limits, d, f, vs, s, x, env, r, n, h, i, v, hi, k)

def exp.build(~limits: Cfg.Limits, +so: Dr.Sort, +up: Maybe<&2, Nat>, +cx: Dr.Ctx, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +k: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.exp{f, vs}), v)) ->
  R.Act.is(Dr.St.build(~limits, Dr.Ent{None{}, Dr.Node.exp{f, vs}, so, up}, cx, s, i), x, env):
  exp.ok(~limits, f, vs, s, x, env, r, n, h, i, v, hi, k)

def pair.no(-G: Type, +z: Nt.Number, -v: Cd.Val, n: {R.K.is_pair(v) == False{} : Bool}, e: {v == D.K.num(z) : Cd.Val}, c: Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Cd.Val, ys => R.P2({D.K.num(z) == D.K.ctor(k, ys) : Cd.Val}, R.True(Ks.Val.are_terms(ys)))>>) -> G:
  match c:
    case (+k, (+ys, (e2, _))):
      K.ft(G, Equal.trans(Bool, R.K.is_pair(D.K.ctor(k, ys)), R.K.is_pair(v), False{}, Equal.cong(Cd.Val, Bool, w => R.K.is_pair(w), D.K.ctor(k, ys), v, Equal.sym(Cd.Val, v, D.K.ctor(k, ys), Equal.trans(Cd.Val, v, D.K.num(z), D.K.ctor(k, ys), e, e2))), n))

# a value that is no pair is no number
def no.num(so: Dr.Sort, -x: R.Cx, -i: Nat, -env: Fl.Val, -v: Cd.Val, n: {R.K.is_pair(v) == False{} : Bool}, g: R.Sorted(so, None{}, x, i, env, v), -w: Fl.Val) -> O.Stores(so, v, w):
  match so:
    case Dr.Sort.num{+t}:
      match g:
        case (+z, (e, _)):
          pair.no(O.Stores(Dr.Sort.num{t}, v, w), z, v, n, e, N.num.ctor(z))
    case Dr.Sort.any{}:
      Unit{}
    case Dr.Sort.free{}:
      Unit{}
    case Dr.Sort.data{}:
      Unit{}

def fun.run(-env: Fl.Val, -as: List<&2, Fl.Atom>, -f: Nt.Fn, -vs: Fl.Val, e: {Fl.Atom.vals(env, as) == Some{vs} : Maybe<&2, Fl.Val>}) -> {Fl.Op.run(Fl.Op.fun{f, as}, env) == Some{Fl.Val.fun{f, vs}} : Maybe<&2, Fl.Val>}:
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Maybe.map(&2, Fl.Val, Fl.Val, z => Fl.Val.fun{f, z}, _) == Some{Fl.Val.fun{f, vs}} : Maybe<&2, Fl.Val>}
  {==}

# the values at the atoms as are the first u arguments ys of k
def pap.does(~limits: Cfg.Limits, +u: Nat, +ds: List<&2, Bool>, +ys: Cd.Val, +k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +x: R.Cx, +env: Fl.Val, +xs: Cd.Val, +as: List<&2, Fl.Atom>, eds: {Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)) == ds : List<&2, Bool>}, sp: O.Spread(as, R.Cx.env(x), env, ys),
  t: R.True(Ks.Val.are_terms(ys)), +b: {xs == Ta.zip(ds, ys) : Cd.Val}, +g: {List.get(&2, Bool, ds, u) == Some{d} : Maybe<&2, Bool>}, +l: F.Long(u, ys), st: @w: Fl.Val -> O.Stores(so, Cd.Val.pap{k, d, xs}, w)) -> O.Does(Fl.Op.fun{Nt.Fn.value(k, u), as}, Dr.Node.pap{k, d, p}, so, x, env, Cd.Val.pap{k, d, xs}):
  match sp:
    case (+vs, (+e, dv)):
      (Fl.Val.fun{Nt.Fn.value(k, u), vs}, ({==}, (fun.run(env, as, Nt.Fn.value(k, u), vs, e), ((%Equal.sym(Cd.Val, xs, Ta.zip(ds, ys), b) : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.fun{Nt.Fn.value(k, u), vs}), Cd.Val.pap{k, d, _}); F.value.den(~limits, R.Cx.env(x), k, u, ds, ys, d, vs, eds, l, g, t, dv)),
        (st(Fl.Val.fun{Nt.Fn.value(k, u), vs}), (Unit{}, O.ever.none(x)))))))

def ent.sorted(+nd: Dr.Node, +so: Dr.Sort, +up: Maybe<&2, Nat>, -x: R.Cx, -i: Nat, -env: Fl.Val, -r: D.Rho(), -v: Cd.Val, h: R.EntOk(Dr.Ent{None{}, nd, so, up}, x, i, env, r, v)) -> R.Sorted(so, None{}, x, i, env, v):
  match h:
    case (_, (_, (_, (g, _)))):
      g

def pap.last(~limits: Cfg.Limits, +ss: List<&2, Dr.Sym>, +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +x: R.Cx, +eds: {Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)) == ds : List<&2, Bool>}, +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n),
  +i: Nat, +xs: Cd.Val, +hi: R.Is(D.Rho.at(r, i), Cd.Val.pap{k, d, xs}), +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, Cd.Val.pap{k, d, xs}),
  +ys: Cd.Val, a: R.Is(D.Syms.den(R.Cx.defs(x), r, ss), ys), +b: {xs == Ta.zip(ds, ys) : Cd.Val}, +g: {List.get(&2, Bool, ds, List.length(&2, Dr.Sym, ss)) == Some{d} : Maybe<&2, Bool>}, +l: F.Long(List.length(&2, Dr.Sym, ss), ys)) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.pap{k, d, p}, as => Fl.Op.fun{Nt.Fn.value(k, List.length(&2, Dr.Sym, ss)), as}), x, env):
  +t = Dr.St.tab(s)
  +u = List.length(&2, Dr.Sym, ss)
  O.got.ok(Dr.Tab.atoms(t, ss), s, x, env, r, n, h, i, Dr.Node.pap{k, d, p}, so, up, Cd.Val.pap{k, d, xs}, hi, e, he, as => Fl.Op.fun{Nt.Fn.value(k, List.length(&2, Dr.Sym, ss)), as}, ss, ys, {==}, T.atoms.ok(t, x, env, r, O.tab.of(s, x, env, r, n, h), ss, ys, a),
    +as => e2 => sp => t2 => pap.does(~limits, u, ds, ys, k, d, p, so, x, env, xs, as, eds, sp, t2, b, g, l, w => no.num(so, x, i, env, Cd.Val.pap{k, d, xs}, {==}, ent.sorted(Dr.Node.pap{k, d, p}, so, up, x, i, env, r, Cd.Val.pap{k, d, xs}, he), w)))

# the arguments are the symbols ss
def pap.got(~limits: Cfg.Limits, +ss: List<&2, Dr.Sym>, +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +x: R.Cx, +eds: {Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)) == ds : List<&2, Bool>}, +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n),
  +i: Nat, +xs: Cd.Val, +hi: R.Is(D.Rho.at(r, i), Cd.Val.pap{k, d, xs}), +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, Cd.Val.pap{k, d, xs}), q: F.Prefix(ds, ss, d, xs, R.Cx.defs(x), r)) ->
  R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.pap{k, d, p}, as => Fl.Op.fun{Nt.Fn.value(k, List.length(&2, Dr.Sym, ss)), as}), x, env):
  match q:
    case (+ys, (a, (+b, (+g, l)))):
      pap.last(~limits, ss, ds, k, x, eds, d, p, so, up, s, env, r, n, h, i, xs, hi, e, he, ys, a, b, g, l)

# m: the symbols of the arguments, when they are the first ones of the def
def pap.at(~limits: Cfg.Limits, m: Maybe<&2, List<&2, Dr.Sym>>, +ds: List<&2, Bool>, +k: List<&2, Word(8n)>, +x: R.Cx, +eds: {Fc.Info.args(D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)) == ds : List<&2, Bool>}, +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n),
  +i: Nat, +xs: Cd.Val, +hi: R.Is(D.Rho.at(r, i), Cd.Val.pap{k, d, xs}), +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, Cd.Val.pap{k, d, xs}), +a: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs),
  em: {Dr.Args.prefix(ds, d, p) == m : Maybe<&2, List<&2, Dr.Sym>>}) -> R.Act.is(Dr.St.build.pap(~limits, m, s, i, k, d, p), x, env):
  match m:
    case Some{+ss}:
      pap.got(~limits, ss, ds, k, x, eds, d, p, so, up, s, env, r, n, h, i, xs, hi, e, he, F.prefix.ok(ds, p, d, R.Cx.defs(x), r, ss, xs, em, a))
    case None{}:
      pap.none(~limits, k, d, p, s, x, env, r, n, h, i, xs, hi, a)

def no.args(-d: Bool, -p: Dr.Sym) -> {None{} == Dr.Args.prefix(Fc.Info.args(None{}), d, p) : Maybe<&2, List<&2, Dr.Sym>>}:
  {==}

# j: what the optimizer knows of the def k
def pap.known(~limits: Cfg.Limits, j: Maybe<&2, Fc.Info>, +k: List<&2, Word(8n)>, +x: R.Cx, hj: R.Info.part(j, D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k)), +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n),
  +i: Nat, +xs: Cd.Val, +hi: R.Is(D.Rho.at(r, i), Cd.Val.pap{k, d, xs}), +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up} : Dr.Ent}, +he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, Cd.Val.pap{k, d, xs}), +a: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs)) ->
  R.Act.is(Dr.St.build.pap(~limits, Dr.Args.prefix(Fc.Info.args(j), d, p), s, i, k, d, p), x, env):
  match j:
    case Some{+j0}:
      pap.at(~limits, Dr.Args.prefix(Fc.Info.args(Some{j0}), d, p), Fc.Info.args(Some{j0}), k, x, Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, z => Fc.Info.args(z), D.Info.of(~limits, D.Env.book(R.Cx.env(x)), k), Some{j0}, hj), d, p, so, up, s, env, r, n, h, i, xs, hi, e, he, a, {==})
    case None{}:
      %no.args(d, p) : R.Act.is(Dr.St.build.pap(~limits, _, s, i, k, d, p), x, env)
      pap.none(~limits, k, d, p, s, x, env, r, n, h, i, xs, hi, a)

# the name i stands for the def k on the list p of arguments
def pap.ok(~limits: Cfg.Limits, +cx: Dr.Ctx, +k: List<&2, Word(8n)>, +x: R.Cx, hk: R.Name.known(~limits, cx, R.Cx.env(x), k), +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up} : Dr.Ent}, he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, v), c: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.pap{k, d, p}), v)) ->
  R.Act.is(Dr.St.build.pap(~limits, Dr.Args.prefix(Fc.Info.args(Dr.Ctx.info(cx, k)), d, p), s, i, k, d, p), x, env):
  K.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{k, d, z},
    w => @hi: R.Is(D.Rho.at(r, i), w) -> @he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, w) -> @hk: R.Name.known(~limits, cx, R.Cx.env(x), k) -> R.Act.is(Dr.St.build.pap(~limits, Dr.Args.prefix(Fc.Info.args(Dr.Ctx.info(cx, k)), d, p), s, i, k, d, p), x, env), v, c,
    +xs => a => hi2 => he2 => hk2 => pap.known(~limits, Dr.Ctx.info(cx, k), k, x, hk2, d, p, so, up, s, env, r, n, h, i, xs, hi2, e, he2, a))(hi)(he)(hk)
