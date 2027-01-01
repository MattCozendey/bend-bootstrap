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
import ./tab_kit.bend as K
import ./tab_nat.bend as W
import ./tab_tpl.bend as P
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./prog_homes.bend as H
import ./prog_vals.bend as Pv
import ../../../Shared/proofs/lin.bend as Li
import ./call_words.bend as Wo
import ./step_kind.bend as Kd
import ./step_enter.bend as En
# the laws of other packages that the proofs use are filled in these files
import ./tab_call.bend as Ca

# Blocks of functions
# -------------------

# a function gives a term
def gives.way(t: Dr.Tpl, -said: Unit -> Bool, -d: Bool, way: {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}) -> {N.Tpl.gives(Some{t}, said) == False{} : Bool}:
  match t:
    case Dr.Tpl{+w, +b, +t2, +sl}:
      %Equal.sym(Fl.Way, w, Fl.Way.fun{d}, way) : {N.Tpl.gives(Some{Dr.Tpl{_, b, t2, sl}}, said) == False{} : Bool}
      {==}

def gives.fun(+E: D.Env, +f: Nt.Fn, +t: Dr.Tpl, -d: Bool, e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, way: {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}) -> {N.Fn.gives(E, f) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{t}, e) : {N.Tpl.gives(_, z => N.Fn.said(f, y => N.Specs.gives(N.Env.specs(E), f))) == False{} : Bool}
  gives.way(t, z => N.Fn.said(f, y => N.Specs.gives(N.Env.specs(E), f)), d, way)

# the argument is as the block takes it
def app.same(t: Dr.Tpl, +p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +d: Bool, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -n: Nat, +m: Nat, -q: Nat, find: {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>},
  way: {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}, count: {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, l: R.True(N.Later(n, m, q, N.Rank.of(f, t))), b: N.Begins(f, t, x, m, env, fs, kf)) -> S.Step.right(Fl.Step.app.enter(Some{Dr.Tpl.block(t, f, c)}, d, env, fs), p, x, n, q):
  match t:
    case Dr.Tpl{+w2, +b2, +t2, +sl}:
      %Equal.sym(Fl.Way, w2, Fl.Way.fun{d}, way) : S.Step.right(Fl.Step.app.enter(Some{Fl.Block{f, _, Dr.Tab.vals(t2), c}}, d, env, fs), p, x, n, q)
      %Equal.sym(Bool, Nt.Bool.is_eq(d, d), True{}, En.dead.same(d)) : S.Step.right(Fl.Step.app.if(_, Nat.is_eq(Dr.Tab.vals(t2), Fl.Val.length(env)), c, env, fs), p, x, n, q)
      En.start.if(Nat.is_eq(Dr.Tab.vals(t2), Fl.Val.length(env)), p, x, c, env, fs, n, q,
        (%Equal.sym(Nat, Fl.Val.length(env), Dr.Tab.vals(t2), count) : {Nat.is_eq(Dr.Tab.vals(t2), _) == True{} : Bool}; P.nat.same(Dr.Tab.vals(t2))),
        En.start.right(p, x, f, Dr.Tpl{w2, b2, t2, sl}, c, env, fs, kf, n, m, q, find, l, b))

# it is not
def app.not(t: Dr.Tpl, -p: Fs.Prog, -x: R.Cx, +f: Nt.Fn, +d: Bool, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -n: Nat, -q: Nat, way: {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}, h: R.Stuck(x)) ->
  S.Step.right(Fl.Step.app.enter(Some{Dr.Tpl.block(t, f, c)}, Bool.not(d), env, fs), p, x, n, q):
  match t:
    case Dr.Tpl{+w2, +b2, +t2, +sl}:
      %Equal.sym(Fl.Way, w2, Fl.Way.fun{d}, way) : S.Step.right(Fl.Step.app.enter(Some{Fl.Block{f, _, Dr.Tab.vals(t2), c}}, Bool.not(d), env, fs), p, x, n, q)
      %Equal.sym(Bool, Nt.Bool.is_eq(Bool.not(d), d), False{}, En.dead.not(d)) : S.Step.right(Fl.Step.app.if(_, Nat.is_eq(Dr.Tab.vals(t2), Fl.Val.length(env)), c, env, fs), p, x, n, q)
      h

# Calls
# -----

# K is at a call that it has no rule for
def app.stuck(-x: R.Cx, -n: Nat, -p: Cd.Step, -c: Nat, -w: Nat, g: N.Gets(x, n, p, c, w), e: {p == Cd.Step.stuck{} : Cd.Step}) -> R.Stuck(x):
  (+m, (_, (at, _))) = g
  (m, Equal.trans(Cd.Step, R.Cx.at(x, m), p, Cd.Step.stuck{}, at, e))

# K is at the place p, where a block starts later than the one before (En.Soon), and held w
# words
def Got(-x: R.Cx, -n: Nat, -q: Nat, -p: Cd.Step, -w: Nat) -> Data:
  Sigma<&2, &2, Nat, m => R.P3(En.Soon(n, m, q), {R.Cx.at(x, m) == p : Cd.Step}, R.Held(x, m, 0n, w))>

def got.of(-x: R.Cx, -n: Nat, -q: Nat, -p: Cd.Step, -w: Nat, g: N.Gets(x, n, p, 0n, w)) -> Got(x, n, q, p, w):
  (m, (l, r)) = g
  (m, ((True{}, l), r))

def got.stuck(-x: R.Cx, -n: Nat, -q: Nat, -p: Cd.Step, -w: Nat, g: Got(x, n, q, p, w), e: {p == Cd.Step.stuck{} : Cd.Step}) -> R.Stuck(x):
  (+m, (_, (at, _))) = g
  (m, Equal.trans(Cd.Step, R.Cx.at(x, m), p, Cd.Step.stuck{}, at, e))

# what T.app.starts says of the function u, with the block f and the values env
def Starts(-E: D.Env, -f: Nt.Fn, -env: Fl.Val, -u: Cd.Val, -v: Cd.Val, -kf: List<&2, Cd.Frame>, -t: Dr.Tpl, -d: Bool) -> Type:
  R.P3({D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way},
    R.P4({Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, {D.Tpl.pos.if(D.Fn.gets(E, f), t, E, env, kf) == Some{Cd.Step.app(D.Env.defs(E), d, u, v, kf)} : Maybe<&2, Cd.Step>},
      {Cd.Step.app(D.Env.defs(E), Bool.not(d), u, v, kf) == Cd.Step.stuck{} : Cd.Step}, T.Fits(t, E, env, kf, 4n+Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))))

def held.four(-x: R.Cx, -m: Nat, -w: Nat, h: R.Held(x, m, 0n, w)) -> R.Held(x, m, 4n, 4n+w):
  h

# K joins the argument to what the function has, and takes at most 4 words for it
def size.fun(ok: Bool, +e: Bool, +f: Cd.Code, +us: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> W.Le(R.Step.size(Cd.Step.if(ok, Cd.State{f, Cd.Val.snoc(us, v), kf})), 4n+Nat.add(Sp.Val.words(Cd.Val.fun{e, f, us}, False{}), R.Hands(v, kf))):
  match ok:
    case True{}:
      Li.lin([W.cost(Cd.Val.snoc(us, v)), W.one(v), W.cost(us), W.own(v), Sp.Frames.words(kf), Sp.Cell.words(W.cost(us))],
        [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.k{0n}}}}, Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.v{5n}}], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{5n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==},
        (Ca.cost.snoc(us, v), (W.entry.le(v, W.own(v), 0n), (W.cell.le(W.cost(us)), {==}))))
    case False{}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.fun{e, f, us}, False{}), R.Hands(v, kf)))

def size.call(m: Maybe<&2, Cd.Def>, +k: List<&2, Word(8n)>, +e: Bool, +d: Bool, +us: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> W.Le(R.Step.size(Cd.Step.call(m, Cd.Val.append(us, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}), kf)), 4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e, us}, False{}), R.Hands(v, kf))):
  match m:
    case Some{Cd.Def.fun{_, _, _}}:
      +j = {Cd.Val.append(us, Cd.Val.con{Cd.Val.lab{Cd.Name.quan(d)}, Cd.Val.con{v, Cd.Val.nil{}}}) : Cd.Val}
      Li.lin([Wo.all(Cd.Val.con{j, Cd.Val.nil{}}), Wo.one(j), Wo.in(us), Wo.one(v), Sp.Frames.words(kf)], [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{1n}}}, Li.Hy{1n, Li.Ex.v{1n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{3n}}}}],
        Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{4n}}, Li.Ex.add{Li.Ex.k{4n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{4n}}}}, {==}, (Wo.all.one(j), (Wo.snoc.le(us, d, v), {==})))
    case Some{Cd.Def.run{_, _}}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e, us}, False{}), R.Hands(v, kf)))
    case None{}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e, us}, False{}), R.Hands(v, kf)))

def size.pap(ok: Bool, +kd: List<&2, Cd.Def>, +k: List<&2, Word(8n)>, +e: Bool, +d: Bool, +us: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> W.Le(R.Step.size(Cd.Step.app.pap(ok, kd, k, us, d, v, kf)), 4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e, us}, False{}), R.Hands(v, kf))):
  match ok:
    case True{}:
      size.call(Cd.Def.find(kd, k), k, e, d, us, v, kf)
    case False{}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.pap{k, e, us}, False{}), R.Hands(v, kf)))

def app.size(u: Cd.Val, +kd: List<&2, Cd.Def>, +d: Bool, +v: Cd.Val, +kf: List<&2, Cd.Frame>) -> W.Le(R.Step.size(Cd.Step.app(kd, d, u, v, kf)), 4n+Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))):
  match u:
    case Cd.Val.fun{+e, +f, +us}:
      size.fun(Cd.Bool.is_eq(d, e), e, f, us, v, kf)
    case Cd.Val.pap{+k, +e, +us}:
      size.pap(Cd.Bool.is_eq(d, e), kd, k, e, d, us, v, kf)
    case Cd.Val.lab{+k0}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.lab{k0}, False{}), R.Hands(v, kf)))
    case Cd.Val.rfl{}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.rfl{}, False{}), R.Hands(v, kf)))
    case Cd.Val.opq{}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.opq{}, False{}), R.Hands(v, kf)))
    case Cd.Val.tup{+k0, +k1, +k2}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.tup{k0, k1, k2}, False{}), R.Hands(v, kf)))
    case Cd.Val.exp{+k0, +k1}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.exp{k0, k1}, False{}), R.Hands(v, kf)))
    case Cd.Val.nil{}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.nil{}, False{}), R.Hands(v, kf)))
    case Cd.Val.con{+k0, +k1}:
      W.le.zero(4n+Nat.add(Sp.Val.words(Cd.Val.con{k0, k1}, False{}), R.Hands(v, kf)))

# a function's block starts where K held the state that it is in
def called.fun(-w: Fl.Way, -d: Bool, -f: Nt.Fn, +x: R.Cx, -m: Nat, +kd: List<&2, Cd.Def>, +e: Bool, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, way: {w == Fl.Way.fun{d} : Fl.Way}, at: {R.Cx.at(x, m) == Cd.Step.app(kd, e, u, v, kf) : Cd.Step},
  h: R.Held(x, m, 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> N.Called(w, f, x, m):
  %Equal.sym(Fl.Way, w, Fl.Way.fun{d}, way) : N.Called(_, f, x, m)
  %Equal.sym(Cd.Step, R.Cx.at(x, m), Cd.Step.app(kd, e, u, v, kf), at) : R.Held(x, m, 4n, R.Step.size(_))
  Rk.held.le(x, m, 4n, R.Step.size(Cd.Step.app(kd, e, u, v, kf)), 4n+Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), app.size(u, kd, e, v, kf), held.four(x, m, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), h))

def same.found(+p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +t: Dr.Tpl, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -n: Nat, +m: Nat, -q: Nat, h: En.Found(p, f, t), way: {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}, count: {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat},
  l: R.True(N.Later(n, m, q, N.Rank.of(f, t))), b: N.Begins(f, t, x, m, env, fs, kf)) -> S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), d, env, fs), p, x, n, q):
  (+c, find0) = h
  +find = {find0 : {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), f), Some{Dr.Tpl.block(t, f, c)}, find) : S.Step.right(Fl.Step.app.enter(_, d, env, fs), p, x, n, q)
  app.same(t, p, x, f, d, c, env, fs, kf, n, m, q, find, way, count, l, b)

def same.starts(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +t: Dr.Tpl, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  s: Starts(R.Cx.env(x), f, env, u, v, kf, t, d), g: Got(x, n, q, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), d, env, fs), p, x, n, q):
  (+e, (+way, (count, (pos, (_, fit))))) = s
  (+m, (l, (+at, held0))) = g
  +w = Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))
  +held = {held0 : R.Held(x, m, 0n, w)}
  same.found(p, x, f, t, d, env, fs, kf, n, m, q, En.found(p, R.Cx.env(x), has, f, t, hf, e), way, count, En.soon.later(n, m, q, f, t, l),
    (e, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), f), False{}, gives.fun(R.Cx.env(x), f, t, d, e, way)) : N.Below(R.Cx.env(x), _, fs, kf); b),
      (En.place.mk(D.Fn.gets(R.Cx.env(x), f), t, x, m, env, kf, 4n+w, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), at, pos, fit, held.four(x, m, w, held)), called.fun(R.Tpl.way(t), d, f, x, m, R.Cx.defs(x), d, u, v, kf, way, at, held)))))

def not.found(+p: Fs.Prog, -x: R.Cx, +f: Nt.Fn, +t: Dr.Tpl, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -n: Nat, -q: Nat, h: En.Found(p, f, t), way: {R.Tpl.way(t) == Fl.Way.fun{d} : Fl.Way}, k: R.Stuck(x)) ->
  S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Bool.not(d), env, fs), p, x, n, q):
  (+c, find) = h
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), f), Some{Dr.Tpl.block(t, f, c)}, find) : S.Step.right(Fl.Step.app.enter(_, Bool.not(d), env, fs), p, x, n, q)
  app.not(t, p, x, f, d, c, env, fs, n, q, way, k)

def not.starts(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +t: Dr.Tpl, +d: Bool, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))),
  s: Starts(R.Cx.env(x), f, env, u, v, kf, t, d), g: Got(x, n, q, Cd.Step.app(R.Cx.defs(x), Bool.not(d), u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) ->
  S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Bool.not(d), env, fs), p, x, n, q):
  (e, (way, (_, (_, (k, _))))) = s
  not.found(p, x, f, t, d, env, fs, n, q, En.found(p, R.Cx.env(x), has, f, t, hf, e), way, got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), Bool.not(d), u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), g, k))

# e: the argument is dead (e) or not, and the block takes one that is dead (d) or not
def fun.if(e: Bool, d: Bool, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +t: Dr.Tpl, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  s: Starts(R.Cx.env(x), f, env, u, v, kf, t, d), g: Got(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), e, env, fs), p, x, n, q):
  match e d:
    case True{} True{}:
      same.starts(p, x, has, f, t, True{}, env, fs, u, v, kf, n, q, hf, b, s, g)
    case False{} False{}:
      same.starts(p, x, has, f, t, False{}, env, fs, u, v, kf, n, q, hf, b, s, g)
    case True{} False{}:
      not.starts(p, x, has, f, t, False{}, env, fs, u, v, kf, n, q, hf, s, g)
    case False{} True{}:
      not.starts(p, x, has, f, t, True{}, env, fs, u, v, kf, n, q, hf, s, g)

def fun.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +env: Fl.Val, +e: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  s: Sigma<&1, &1, Dr.Tpl, t => Sigma<&1, &1, Bool, d => Starts(R.Cx.env(x), f, env, u, v, kf, t, d)>>, g: Got(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) ->
  S.Step.right(Fl.Step.app.enter(Fl.Block.find(Fs.Prog.blocks(p), f), e, env, fs), p, x, n, q):
  (+t, (+d, r)) = s
  fun.if(e, d, p, x, has, f, t, env, fs, u, v, kf, n, q, hf, b, r, g)

# call the function g with a, which are u and v in K
def app.goes(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), g: Fl.Val, +a: Fl.Val, +e: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), dg: R.Is(D.Val.den(R.Cx.env(x), g), u), da: R.Is(D.Val.den(R.Cx.env(x), a), v), ta: R.True(Ks.Val.is_term(v)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), k: Got(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> S.Step.right(Fl.Step.app(Fs.Prog.blocks(p), e, g, a, fs), p, x, n, q):
  match g:
    case Fl.Val.fun{+f, +vs}:
      fun.right(p, x, has, f, Fl.Val.con{a, vs}, e, fs, u, v, kf, n, q, K.and.l(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Val.in(vs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), h), b, T.app.starts(R.Cx.env(x), f, vs, u, dg, a, v, da, ta, kf), k)
    case Fl.Val.lab{+j}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.lab{j}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.lab{j}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.rfl{}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.rfl{}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.rfl{}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.opq{}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.opq{}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.opq{}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.tup{+r, +c1, +c2}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.tup{r, c1, c2}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.tup{r, c1, c2}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.ctor{+j, +us}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.ctor{j, us}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.ctor{j, us}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.nat{+i}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.nat{i}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.nat{i}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.u32{+z}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.u32{z}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.u32{z}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.word{+i, +w}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.word{i, w}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.word{i, w}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.odd{+j}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.odd{j}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.odd{j}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.exp{+j, +us}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.exp{j, us}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.exp{j, us}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.nil{}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.nil{}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.nil{}, R.Cx.env(x), u, dg), {==}))
    case Fl.Val.con{+c1, +c2}:
      got.stuck(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k, Kd.no.app(u, Kd.flow.form(Fl.Val.con{c1, c2}), R.Cx.defs(x), e, v, kf, Kd.kind(Fl.Val.con{c1, c2}, R.Cx.env(x), u, dg), {==}))

def app.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +g: Fl.Val, +a: Fl.Val, +e: Bool, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Pv.Ok(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), dg: R.Is(D.Val.den(R.Cx.env(x), g), u), da: R.Is(D.Val.den(R.Cx.env(x), a), v), ta: R.True(Ks.Val.is_term(v)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), k: N.Gets(x, n, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)))) -> S.Step.right(Fl.Step.app(Fs.Prog.blocks(p), e, g, a, fs), p, x, n, q):
  app.goes(p, x, has, g, a, e, fs, u, v, kf, n, q, h, dg, da, ta, b, got.of(x, n, q, Cd.Step.app(R.Cx.defs(x), e, u, v, kf), Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf)), k))
