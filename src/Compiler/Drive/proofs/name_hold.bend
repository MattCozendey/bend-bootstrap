# Drive: functions and thunks that are built
# ==========================================
#
# The block of a function or a thunk captures the values of its template. A def with its
# first arguments has a block of its own, which gets them as they are.

import Base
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
import ../../../Shared/proofs/split.bend as By

# Closures
# --------

# m makes the function or the thunk v, which the name i stands for
def hold.ok(m: Dr.Made, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, h: R.StOk(s, x, env, r, n), +i: Nat, +nd: Dr.Node, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), c: R.True(R.Node.is_closure(nd)), k: R.Is(D.Node.den(R.Cx.defs(x), r, nd), v), a: T.Made.closes(m, x, env, r, v)) ->
  R.Act.is(Dr.Made.hold(m, s, i, nd), x, env):
  match m:
    case Dr.Made.ok{_, _}:
      match a:
        case (+us, (+ys, (b, d))):
          (r, (n, (us, (ys, (v, (h, (b, (d, (hi, (c, k))))))))))
    case Dr.Made.miss{+j, _}:
      O.task.ok(s, x, env, r, n, h, j, a)
    case Dr.Made.no{}:
      Unit{}

# The checker unfolds a template with all its fuel when it compares two acts, which takes
# seconds. So there is one def for each step that needs this: *.none, *.build
def pap.none(+k: List<&2, Word(8n)>, +d: Bool, +p: Dr.Sym, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +xs: Cd.Val, hi: R.Is(D.Rho.at(r, i), Cd.Val.pap{k, d, xs}), +a: R.Is(D.Sym.den(R.Cx.defs(x), r, p), xs)) ->
  R.Act.is(Dr.St.build.pap(None{}, s, i, k, d, p), x, env):
  hold.ok(Dr.Pap.tpl(Dr.St.tab(s), k, d, p), s, x, env, r, n, h, i, Dr.Node.pap{k, d, p}, Cd.Val.pap{k, d, xs}, hi, {==}, Sm.map.mk(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{k, d, z}, xs, a), T.pap.tpl(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), k, d, p, xs, a))

def fun.build(+so: Dr.Sort, +up: Maybe<&2, Nat>, +cx: Dr.Ctx, +d: Bool, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +k: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.fun{d, f, vs}), v)) ->
  R.Act.is(Dr.St.build(Dr.Ent{None{}, Dr.Node.fun{d, f, vs}, so, up}, cx, s, i), x, env):
  K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, w => @hi3: R.Is(D.Rho.at(r, i), w) -> R.Act.is(Dr.Made.hold(Dr.Fun.tpl(Dr.St.tab(s), d, f, vs), s, i, Dr.Node.fun{d, f, vs}), x, env), v, k, +xs => +a => hi2 => hold.ok(Dr.Fun.tpl(Dr.St.tab(s), d, f, vs), s, x, env, r, n, h, i, Dr.Node.fun{d, f, vs}, Cd.Val.fun{d, f, xs}, hi2, {==}, Sm.map.mk(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.fun{d, f, z}, xs, a), T.fun.tpl(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), d, f, vs, xs, a)))(hi)

def exp.build(+so: Dr.Sort, +up: Maybe<&2, Nat>, +cx: Dr.Ctx, +f: Cd.Code, +vs: List<&2, Dr.Sym>, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v), +k: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.exp{f, vs}), v)) ->
  R.Act.is(Dr.St.build(Dr.Ent{None{}, Dr.Node.exp{f, vs}, so, up}, cx, s, i), x, env):
  K.map.use(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, w => @hi3: R.Is(D.Rho.at(r, i), w) -> R.Act.is(Dr.Made.hold(Dr.Exp.tpl(Dr.St.tab(s), f, vs), s, i, Dr.Node.exp{f, vs}), x, env), v, k, +xs => +a => hi2 => hold.ok(Dr.Exp.tpl(Dr.St.tab(s), f, vs), s, x, env, r, n, h, i, Dr.Node.exp{f, vs}, Cd.Val.exp{f, xs}, hi2, {==}, Sm.map.mk(D.Syms.den(R.Cx.defs(x), r, vs), z => Cd.Val.exp{f, z}, xs, a), T.exp.tpl(Dr.St.tab(s), x, env, r, O.tab.of(s, x, env, r, n, h), f, vs, xs, a)))(hi)

def pair.no(-G: Type, +z: Nt.Number, -v: Cd.Val, n: {R.K.is_pair(v) == False{} : Bool}, e: {v == D.K.num(z) : Cd.Val}, c: Sigma<&2, &2, List<&2, Word(8n)>, k => Sigma<&2, &2, Cd.Val, ys => R.P2({D.K.num(z) == D.K.ctor(k, ys) : Cd.Val}, R.True(Ks.Val.are_terms(ys)))>>) -> G:
  match c:
    case (+k, (+ys, (e2, _))):
      K.ft(G, Equal.trans(Bool, R.K.is_pair(D.K.ctor(k, ys)), R.K.is_pair(v), False{}, Equal.cong(Cd.Val, Bool, w => R.K.is_pair(w), D.K.ctor(k, ys), v, Equal.sym(Cd.Val, v, D.K.ctor(k, ys), Equal.trans(Cd.Val, v, D.K.num(z), D.K.ctor(k, ys), e, e2))), n))

# the name i stands for the def k on the list p of arguments
def pap.ok(+cx: Dr.Ctx, +k: List<&2, Word(8n)>, +x: R.Cx, hk: R.Name.known(cx, R.Cx.env(x), k), +d: Bool, +p: Dr.Sym, +so: Dr.Sort, +up: Maybe<&2, Nat>, +s: Dr.St, +env: Fl.Val, +r: D.Rho(), +n: Nat, +h: R.StOk(s, x, env, r, n), +i: Nat, +v: Cd.Val, hi: R.Is(D.Rho.at(r, i), v),
  +e: {Dr.Tab.at(Dr.St.tab(s), i) == Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up} : Dr.Ent}, he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, v), c: R.Is(D.Node.den(R.Cx.defs(x), r, Dr.Node.pap{k, d, p}), v)) ->
  R.Act.is(Dr.St.build.pap(Dr.Args.prefix(Fc.Info.args(Dr.Ctx.info(cx, k)), d, p), s, i, k, d, p), x, env):
  K.map.use(D.Sym.den(R.Cx.defs(x), r, p), z => Cd.Val.pap{k, d, z},
    +w => @hi: R.Is(D.Rho.at(r, i), w) -> @he: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, w) -> @hk: R.Name.known(cx, R.Cx.env(x), k) -> R.Act.is(Dr.St.build.pap(Dr.Args.prefix(Fc.Info.args(Dr.Ctx.info(cx, k)), d, p), s, i, k, d, p), x, env), v, c,
    +xs => +a => +hi2 => +he2 => hk2 => By.maybe(Fc.Info, Dr.Ctx.info(cx, k), +j => @hj: R.Info.part(j, D.Info.of(D.Env.book(R.Cx.env(x)), k)) -> R.Act.is(Dr.St.build.pap(Dr.Args.prefix(Fc.Info.args(j), d, p), s, i, k, d, p), x, env), hj => (%{{==} : {None{} == Dr.Args.prefix(Fc.Info.args(None{}), d, p) : Maybe<&2, List<&2, Dr.Sym>>}} : R.Act.is(Dr.St.build.pap(_, s, i, k, d, p), x, env); pap.none(k, d, p, s, x, env, r, n, h, i, xs, hi2, a)), +j0 => hj => By.maybe.of(List<&2, Dr.Sym>, Dr.Args.prefix(Fc.Info.args(Some{j0}), d, p), m => R.Act.is(Dr.St.build.pap(m, s, i, k, d, p), x, env), em => pap.none(k, d, p, s, x, env, r, n, h, i, xs, hi2, a), +ss => em => {\{Tuple: +ys => \{Tuple: a2 => \{Tuple: +b => \{Tuple: +g => l => (+t = Dr.St.tab(s); +u = List.length(&2, Dr.Sym, ss); O.got.ok(Dr.Tab.atoms(t, ss), s, x, env, r, n, h, i, Dr.Node.pap{k, d, p}, so, up, Cd.Val.pap{k, d, xs}, hi2, e, he2, as2 => Fl.Op.fun{Nt.Fn.value(k, List.length(&2, Dr.Sym, ss)), as2}, ss, ys, {==}, T.atoms.ok(t, x, env, r, O.tab.of(s, x, env, r, n, h), ss, ys, a2), +as2 => e2 => sp => t2 => {\{Tuple: +vs => \{Tuple: +e4 => dv => (Fl.Val.fun{Nt.Fn.value(k, u), vs}, ({==}, ((%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as2), Some{vs}, e4) : {Maybe.map(&2, Fl.Val, Fl.Val, z22 => Fl.Val.fun{Nt.Fn.value(k, u), z22}, _) == Some{Fl.Val.fun{Nt.Fn.value(k, u), vs}} : Maybe<&2, Fl.Val>}; {==}), ((%Equal.sym(Cd.Val, xs, Ta.zip(Fc.Info.args(Some{j0}), ys), b) : R.Is(D.Val.den(R.Cx.env(x), Fl.Val.fun{Nt.Fn.value(k, u), vs}), Cd.Val.pap{k, d, _}); F.value.den(R.Cx.env(x), k, u, Fc.Info.args(Some{j0}), ys, d, vs, Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, z2 => Fc.Info.args(z2), D.Info.of(D.Env.book(R.Cx.env(x)), k), Some{j0}, hj), l, g, t2, dv)), ({\{Dr.Sort.num: +t3 => \{Tuple: +z3 => \{Tuple: e3 => _ => pair.no(O.Stores(Dr.Sort.num{t3}, Cd.Val.pap{k, d, xs}, Fl.Val.fun{Nt.Fn.value(k, u), vs}), z3, Cd.Val.pap{k, d, xs}, {==}, e3, N.num.ctor(z3)); \{}}; \{}}; \{Dr.Sort.any: g2 => Unit{}; \{Dr.Sort.free: g2 => Unit{}; \{Dr.Sort.data: g2 => Unit{}; \{}}}}} : @so2: Dr.Sort -> @g2: R.Sorted(so2, None{}, x, i, env, Cd.Val.pap{k, d, xs}) -> O.Stores(so2, Cd.Val.pap{k, d, xs}, Fl.Val.fun{Nt.Fn.value(k, u), vs})}(so, {\{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: g3 => _ => g3; \{}}; \{}}; \{}}; \{}} : @h2: R.EntOk(Dr.Ent{None{}, Dr.Node.pap{k, d, p}, so, up}, x, i, env, r, Cd.Val.pap{k, d, xs}) -> R.Sorted(so, None{}, x, i, env, Cd.Val.pap{k, d, xs})}(he2)), (Unit{}, O.ever.none(x))))))); \{}}; \{}} : @sp2: O.Spread(as2, R.Cx.env(x), env, ys) -> O.Does(Fl.Op.fun{Nt.Fn.value(k, u), as2}, Dr.Node.pap{k, d, p}, so, x, env, Cd.Val.pap{k, d, xs})}(sp))); \{}}; \{}}; \{}}; \{}} : @q2: F.Prefix(Fc.Info.args(Some{j0}), ss, d, xs, R.Cx.defs(x), r) -> R.Act.is(Dr.St.build.got(Dr.Tab.atoms(Dr.St.tab(s), ss), s, i, Dr.Node.pap{k, d, p}, as => Fl.Op.fun{Nt.Fn.value(k, List.length(&2, Dr.Sym, ss)), as}), x, env)}(F.prefix.ok(Fc.Info.args(Some{j0}), p, d, R.Cx.defs(x), r, ss, xs, em, a))))(hk2))(hi)(he)(hk)
