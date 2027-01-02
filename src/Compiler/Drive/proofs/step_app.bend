# Drive: a block ends with a call of a function
# =============================================
#
# The function names its block, which gets the argument and then what the function captured.
# An argument that is dead when it must not be, or the other way round, is stuck, in K too.

import Base
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Naive/spec.bend as Sp
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./tab_nat.bend as W
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./prog_homes.bend as H
import ./prog_vals.bend as Pv
import ../../../Shared/proofs/lin.bend as L
import ./call_words.bend as Wo
import ./step_kind.bend as Kd
import ./step_enter.bend as En
# the laws of other packages that the proofs use are filled in these files
import ./tab_call.bend as Ca
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/shared.bend as Sd
import ../../../Shared/proofs/bools.bend as Bo
import ./terms.bend as Te

# Blocks of functions
# -------------------

# a function gives a term

def gives.fun(+E: D.Env, +f: Nt.Fn, +t: Dr.Tpl, -d: Bool, e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, way: {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}) -> K1.No(N.Fn.gives(E, f)):
  -t1 = N.Fn.said(f, y => N.Specs.gives(N.Env.specs(E), f))
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{t}, e) : {N.Tpl.gives(_, z => t1) == False{} : Bool}
  {\{Dr.Tpl: w => b => t2 => sl => way2 => (%Equal.sym(Fl.Way, w, Fl.Way.fun{d}, way2) : {N.Tpl.gives(Some{Dr.Tpl{_, b, t2, sl}}, z => t1) == False{} : Bool}; {==}); \{}} : @t3: Dr.Tpl -> @way2: {R.Tpl.way(t3) == Fl.Way.fun{d} : Fl.Way} -> {N.Tpl.gives(Some{t3}, z => t1) == False{} : Bool}}(t, way)

# Calls
# -----

# K is at a call that it has no rule for
def app.stuck(-x: R.Cx, -n: Nat, -p: Cd.Step, -c: Nat, -w: Nat, g: N.Gets(x, n, p, c, w), e: {p == Cd.Step.stuck{} : Cd.Step}) -> R.Stuck(x):
  (+m, (_, (at, _))) = g
  (m, (%e : {R.Cx.at(x, m) == _ : Cd.Step}; at))

# K is at the place p, where a block starts later than the one before (En.Soon), and held w
# words
def Got(-x: R.Cx, -n: Nat, -q: Nat, -p: Cd.Step, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, m => K1.P3(En.Soon(n, m, q), {R.Cx.at(x, m) == p : Cd.Step}, R.Held(x, m, 0n, w))>

def got.of(-x: R.Cx, -n: Nat, -q: Nat, -p: Cd.Step, -w: Nat, g: N.Gets(x, n, p, 0n, w)) -> Got(x, n, q, p, w):
  (m, (l, r)) = g
  (m, ((True{}, l), r))

def got.stuck(-x: R.Cx, -n: Nat, -q: Nat, -p: Cd.Step, -w: Nat, g: Got(x, n, q, p, w), e: {p == Cd.Step.stuck{} : Cd.Step}) -> R.Stuck(x):
  (+m, (_, (at, _))) = g
  (m, (%e : {R.Cx.at(x, m) == _ : Cd.Step}; at))

# what T.app.starts says of the function u, with the block f and the values env
def Starts(-E: D.Env, -f: Nt.Fn, -env: Fl.Val, -u: Cd.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>, -t: Dr.Tpl, -d: Bool) -> Type:
  K1.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}, K1.P4({Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, {D.Tpl.pos.if(D.Fn.gets(E, f), t, E, env, kf) == Some{Cd.Step.app(D.Env.defs(E), d, u, v, kf)} : Maybe<&2, Cd.Step>}, {Cd.Step.app(D.Env.defs(E), Bool.not(d), u, v, kf) == Cd.Step.stuck{} : Cd.Step}, T.Fits(t, E, env, kf, 4n+R.add.Hands(u, v, kf))))

def held.four(-x: R.Cx, -m: Nat, -w: Nat, h: R.Held(x, m, 0n, w)) -> R.Held(x, m, 4n, 4n+w):
  h

def same.starts(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +t: Dr.Tpl, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: K1.Yes(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), b: N.Below.env(x, fs, kf),
  s: Starts(R.Cx.env(x), f, env, u, v, kf, t, d), g: Got(x, n, q, R.app.defs(x, d, u, v, kf), R.add.Hands(u, v, kf))) -> S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), d, env, fs), p, x, n, q):
  (+e, (+way, (count, (pos, (_, fit))))) = s
  (+m, (l, (+at, held0))) = g
  +t5 = R.app.defs(x, d, u, v, kf)
  -t4 = Fl.Block.find(Fs.Prog.blocks(p), f)
  +w = R.add.Hands(u, v, kf)
  +held = {held0 : R.Held(x, m, 0n, w)}
  {\{Tuple: +c => find0 => (+find = {find0 : {t4 == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}}; %Equal.sym(Maybe<&2, Fl.Block>, t4, Some{Dr.Tpl.block(t, f, c)}, find) : S.Step.right(Fl.Step.app.enter(_, d, env, fs), p, x, n, q); {\{Dr.Tpl: +w2 => b2 => +t2 => sl => find2 => way2 => count2 => l2 => b3 => (-t6 = Nat.is_eq(Dr.Tab.vals(t2), Fl.Val.length(env)); (%Equal.sym(Fl.Way, w2, Fl.Way.fun{d}, way2) : S.Step.right(Fl.Step.app.enter(Some{Fl.Block{f, _, Dr.Tab.vals(t2), c}}, d, env, fs), p, x, n, q); %Equal.sym(Bool, Sd.Bool.is_eq(d, d), True{}, Bo.eq.same(d)) : S.Step.right(Fl.Step.app.if(_, t6, c, env, fs), p, x, n, q); En.start.if(t6, p, x, c, env, fs, n, q, (%Equal.sym(Nat, Fl.Val.length(env), Dr.Tab.vals(t2), count2) : K1.Yes(Nat.is_eq(Dr.Tab.vals(t2), _)); K1.eq.refl(Dr.Tab.vals(t2))), En.start.right(p, x, f, Dr.Tpl{w2, b2, t2, sl}, c, env, fs, kf, n, m, q, find2, l2, b3)))); \{}} : @t3: Dr.Tpl -> @find2: {t4 == Some{Dr.Tpl.block(t3, f, c)} : Maybe<&2, Fl.Block>} -> @way2: {R.Tpl.way(t3) == Fl.Way.fun{d} : Fl.Way} -> @count2: {Fl.Val.length(env) == Dr.Tpl.count(t3) : Nat} -> @l2: K1.Yes(N.Later(n, m, q, N.Rank.of(f, t3))) -> @b3: N.Begins(f, t3, x, m, env, fs, kf) -> S.Step.right(Fl.Step.app.enter(Some{Dr.Tpl.block(t3, f, c)}, d, env, fs), p, x, n, q)}(t, find, way, count, En.soon.later(n, m, q, f, t, l), (e, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), f), False{}, gives.fun(R.Cx.env(x), f, t, d, e, way)) : N.Below(R.Cx.env(x), _, fs, kf); b), (En.place.mk(D.Fn.gets(R.Cx.env(x), f), t, x, m, env, kf, 4n+w, t5, at, pos, fit, held.four(x, m, w, held)), (%Equal.sym(Fl.Way, R.Tpl.way(t), Fl.Way.fun{d}, way) : N.Called(_, f, x, m); %Equal.sym(Cd.Step, R.Cx.at(x, m), t5, at) : R.Held(x, m, 4n, R.Step.size(_)); Rk.held.le(x, m, 4n, R.Step.size(t5), 4n+R.add.Hands(u, v, kf), {\{Cd.Val.fun: +e2 => +f2 => +us => By.bool(Sd.Bool.is_eq(d, e2), ok => W.Le(R.Step.size(Cd.Step.if(ok, Cd.State{f2, Cd.Val.snoc(us, v), kf})), 4n+Nat.add(Sp.Val.words(Cd.Val.fun{e2, f2, us}, False{}), R.Hands(v, kf))), L.le([W.cost(Cd.Val.snoc(us, v)), W.one(v), W.cost(us), W.own(v), Sp.Frames.words(kf), Sp.Cell.words(W.cost(us))], [L.f.V2(), L.F{L.V{1n}, L.P{L.C{1n}, L.P{L.V{3n}, L.C{0n}}}}, L.F{L.V{2n}, L.V{5n}}], L.P{L.V{0n}, L.V{4n}}, L.P{L.C{4n}, L.P{L.V{5n}, L.P{L.V{3n}, L.V{4n}}}}, (Ca.cost.snoc(us, v), (W.entry.le(v, W.own(v), 0n), (W.cell.le(W.cost(us)), {==})))), K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.fun{e2, f2, us}, False{}), R.Hands(v, kf)))); \{Cd.Val.pap: +k => +e2 => +us => (+t1 = K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e2, us}, False{}), R.Hands(v, kf))); By.bool(Sd.Bool.is_eq(d, e2), ok2 => W.Le(R.Step.size(Cd.Step.app.pap(ok2, R.Cx.defs(x), k, us, d, v, kf)), 4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e2, us}, False{}), R.Hands(v, kf))), {\{Some: \{Cd.Def.fun: _ => _ => _ => (+j = {Cd.Val.append(us, Te.con.lab(d, v)) : Cd.Val}; L.le([Wo.all(Cd.Val.con{j, Cd.Val.nil{}}), Wo.one(j), Wo.in(us), Wo.one(v), Sp.Frames.words(kf)], [L.f.V7(), L.F{L.V{1n}, L.P{L.C{2n}, L.P{L.V{2n}, L.V{3n}}}}], L.P{L.V{0n}, L.V{4n}}, L.P{L.C{4n}, L.p.V6()}, (Wo.all.one(j), (Wo.snoc.le(us, d, v), {==})))); \{Cd.Def.run: _ => _ => t1; \{}}}; \{None: t1; \{}}} : @m2: Maybe<&2, Cd.Def> -> W.Le(R.Step.size(Cd.Step.call(m2, Cd.Val.append(us, Te.con.lab(d, v)), kf)), 4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e2, us}, False{}), R.Hands(v, kf)))}(Cd.Def.find(R.Cx.defs(x), k)), t1)); \{Cd.Val.lab: k0 => K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.lab{k0}, False{}), R.Hands(v, kf))); \{Cd.Val.rfl: K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.rfl{}, False{}), R.Hands(v, kf))); \{Cd.Val.opq: K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.opq{}, False{}), R.Hands(v, kf))); \{Cd.Val.tup: k0 => k1 => k2 => K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.tup{k0, k1, k2}, False{}), R.Hands(v, kf))); \{Cd.Val.exp: k0 => k1 => K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.exp{k0, k1}, False{}), R.Hands(v, kf))); \{Cd.Val.nil: K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.nil{}, False{}), R.Hands(v, kf))); \{Cd.Val.con: k0 => k1 => K1.le.of_zero(4n+Nat.add(Sp.Val.words(Cd.Val.con{k0, k1}, False{}), R.Hands(v, kf))); \{}}}}}}}}}} : @u2: Cd.Val -> W.Le(R.Step.size(R.app.defs(x, d, u2, v, kf)), 4n+R.add.Hands(u2, v, kf))}(u), held.four(x, m, R.add.Hands(u, v, kf), held)))))))); \{}} : @h2: En.Found(p, f, t) -> S.Step.right(Fl.Step.app.enter(t4, d, env, fs), p, x, n, q)}(En.found(p, R.Cx.env(x), has, f, t, hf, e))

def not.starts(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +t: Dr.Tpl, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: K1.Yes(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))),
  s: Starts(R.Cx.env(x), f, env, u, v, kf, t, d), g: Got(x, n, q, Cd.Step.app(R.Cx.defs(x), Bool.not(d), u, v, kf), R.add.Hands(u, v, kf))) ->
  S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Bool.not(d), env, fs), p, x, n, q):
  (e, (way, (_, (_, (k, _))))) = s
  {\{Tuple: +c => find => (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), f), Some{Dr.Tpl.block(t, f, c)}, find) : S.Step.right(Fl.Step.app.enter(_, Bool.not(d), env, fs), p, x, n, q); {\{Dr.Tpl: w2 => _ => +t2 => _ => way2 => (%Equal.sym(Fl.Way, w2, Fl.Way.fun{d}, way2) : S.Step.right(Fl.Step.app.enter(Some{Fl.Block{f, _, Dr.Tab.vals(t2), c}}, Bool.not(d), env, fs), p, x, n, q); %Equal.sym(Bool, Sd.Bool.is_eq(Bool.not(d), d), False{}, En.dead.not(d)) : S.Step.right(Fl.Step.app.if(_, Nat.is_eq(Dr.Tab.vals(t2), Fl.Val.length(env)), c, env, fs), p, x, n, q); got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), Bool.not(d), u, v, kf), R.add.Hands(u, v, kf), g, k)); \{}} : @t3: Dr.Tpl -> @way2: {R.Tpl.way(t3) == Fl.Way.fun{d} : Fl.Way} -> S.Step.right(Fl.Step.app.enter(Some{Dr.Tpl.block(t3, f, c)}, Bool.not(d), env, fs), p, x, n, q)}(t, way)); \{}} : @h2: En.Found(p, f, t) -> S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Bool.not(d), env, fs), p, x, n, q)}(En.found(p, R.Cx.env(x), has, f, t, hf, e))

def fun.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +env: Fl.Val, +e: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: K1.Yes(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), b: N.Below.env(x, fs, kf),
  s: Sigma<&1, &1, Dr.Tpl, t => Sigma<&1, &1, Bool, d => Starts(R.Cx.env(x), f, env, u, v, kf, t, d)>>, g: Got(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf))) ->
  S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), e, env, fs), p, x, n, q):
  (+t, (+d, r)) = s
  {\{True: \{True: s2 => g2 => same.starts(p, x, has, f, t, True{}, env, fs, u, v, kf, n, q, hf, b, s2, g2); \{False: s2 => g2 => not.starts(p, x, has, f, t, False{}, env, fs, u, v, kf, n, q, hf, s2, g2); \{}}}; \{False: \{False: s2 => g2 => same.starts(p, x, has, f, t, False{}, env, fs, u, v, kf, n, q, hf, b, s2, g2); \{True: s2 => g2 => not.starts(p, x, has, f, t, True{}, env, fs, u, v, kf, n, q, hf, s2, g2); \{}}}; \{}}} : @e2: Bool -> @d2: Bool -> @s2: Starts(R.Cx.env(x), f, env, u, v, kf, t, d2) -> @g2: Got(x, n, q, R.app.defs(x, e2, u, v, kf), R.add.Hands(u, v, kf)) -> S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), e2, env, fs), p, x, n, q)}(e, d, r, g)

# call the function g with a, which are u and v in K
def app.goes(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), g: Fl.Val, +a: Fl.Val, +e: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), dg: R.is.den(x, g, u), da: R.is.den(x, a, v), ta: K1.Yes(Ks.Val.is_term(v)),
  b: N.Below.env(x, fs, kf), k: Got(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf))) -> S.Step.right(Fl.Step.app(Fs.Prog.blocks(p), e, g, a, fs), p, x, n, q):
  match g:
    case Fl.Val.fun{+f, +vs}:
      fun.right(p, x, has, f, Fl.Val.con{a, vs}, e, fs, u, v, kf, n, q, K1.and.l(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Val.in(vs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), h), b, T.app.starts(R.Cx.env(x), f, vs, u, dg, a, v, da, ta, kf), k)
    case Fl.Val.lab{+j}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.rfl{}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.opq{}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.tup{+r, +c1, +c2}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.ctor{+j, +us}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.nat{+i}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.u32{+z}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.word{+i, +w}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.odd{+j}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.exp{+j, +us}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.nil{}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.con{+c1, +c2}:
      got.stuck(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k, Kd.no.app(u, Kd.flow.form(g), R.Cx.defs(x), e, v, kf, Kd.kind(g, R.Cx.env(x), u, dg), {==}))

def app.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +g: Fl.Val, +a: Fl.Val, +e: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), dg: R.is.den(x, g, u), da: R.is.den(x, a, v), ta: K1.Yes(Ks.Val.is_term(v)),
  b: N.Below.env(x, fs, kf), k: N.Gets(x, n, R.app.defs(x, e, u, v, kf), 0n, R.add.Hands(u, v, kf))) -> S.Step.right(Fl.Step.app(Fs.Prog.blocks(p), e, g, a, fs), p, x, n, q):
  app.goes(p, x, has, g, a, e, fs, u, v, kf, n, q, h, dg, da, ta, b, got.of(x, n, q, R.app.defs(x, e, u, v, kf), R.add.Hands(u, v, kf), k))
