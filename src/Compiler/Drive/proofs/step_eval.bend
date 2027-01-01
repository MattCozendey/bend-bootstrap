# Drive: a value runs that is not evaluated yet
# =============================================
#
# A value that is Data is its own value: Flow gives it at once, and K gets to the same value
# after some steps. A thunk names its block. Of a pair, one component runs first, and a frame
# of the runtime waits for it.

import Base
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Code/spec.bend as Ks
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./val_spec.bend as V
import ./tab_kit.bend as K
import ./tab_nat.bend as W
import ./tab_names.bend as Tn
import ./code_run.bend as Rn
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./prog_homes.bend as H
import ./prog_vals.bend as Pv
import ./prog_within.bend as Pw
import ./step_kind.bend as Kd
import ./step_enter.bend as En
import ./step_ret.bend as Re
import ./step_wait.bend as Wa
# the laws of other packages that the proofs use are filled in these files
import ./val_view.bend as Vv

# Data
# ----

def lt.more(+n: Nat, +m: Nat, +j: Nat, h: R.True(Nat.is_lt(n, m))) -> R.True(Nat.is_lt(n, 1n+Nat.add(m, j))):
  Rk.lt.le(n, m, 1n+Nat.add(m, j), h, W.le.s(m, Nat.add(m, j), W.le.to(m, Nat.add(j, m), Nat.add(m, j), W.le.more(j, m), Kt.add.comm(j, m))))

def ends.more(+x: R.Cx, +n: Nat, +m: Nat, +u: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_lt(n, m)),
  h: Sigma<&2, &2, Nat, j => R.P2({R.Cx.at(x, 1n+Nat.add(m, j)) == Cd.Step.ret(u, kf) : Cd.Step}, R.Held(x, 1n+Nat.add(m, j), 4n, R.Hands(u, kf)))>) -> N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf)):
  (+j, (a, b)) = h
  (1n+Nat.add(m, j), (lt.more(n, m, j, l), (a, b)))

# K goes on from the state s, and ends with the value u
def ends.gets(+x: R.Cx, +n: Nat, +m: Nat, +s: Cd.State, +u: Cd.Val, +kf: List<&2, Cd.Frame>, l: R.True(Nat.is_lt(n, m)), at: {R.Cx.at(x, m) == Cd.Step.next{s} : Cd.Step}, h: Rn.Ends(R.Cx.defs(x), s, u, kf)) -> N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf)):
  ends.more(x, n, m, u, kf, l, Rn.at.ends(x, m, s, u, kf, at, h))

def first.ends(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, ha: R.True(Cd.Val.is_data(a)), hb: R.True(Cd.Val.is_data(b))) -> Rn.Ends(kd, Rn.first(q, a, b, kf), Cd.Val.tup{q, a, b}, kf):
  Rn.first.end(kd, q, a, b, kf, Rn.eval.run(a, kd, Cd.Atom.loc{0n}, Cd.Val.con{a, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.pair_a(q), Cd.Val.con{b, Cd.Val.nil{}}}, kf}, ha, {==}),
    Rn.eval.run(b, kd, Cd.Atom.loc{0n}, Cd.Val.con{b, Cd.Val.con{a, Cd.Val.nil{}}}, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.nil{}}}, kf}, hb, {==}))

def second.ends(+q: Bk.Quan, +a: Cd.Val, +b: Cd.Val, +kd: List<&2, Cd.Def>, +kf: List<&2, Cd.Frame>, hb: R.True(Cd.Val.is_data(b))) -> Rn.Ends(kd, Rn.second(q, a, Cd.Val.con{b, Cd.Val.nil{}}, kf), Cd.Val.tup{q, a, b}, kf):
  Rn.second.end(kd, q, a, b, Cd.Val.con{b, Cd.Val.nil{}}, kf, Rn.eval.run(b, kd, Cd.Atom.loc{0n}, Cd.Val.con{b, Cd.Val.nil{}}, Con{Cd.Frame{Cd.Code.pair_b(q), Cd.Val.con{a, Cd.Val.nil{}}}, kf}, hb, {==}))

# a value that K gives at once
def same.gets(-x: R.Cx, -n: Nat, -p: Cd.Step, -p2: Cd.Step, +w: Nat, e: {p == p2 : Cd.Step}, g: N.Gets(x, n, p, 0n, w)) -> N.Gets(x, n, p2, 4n, w):
  (+m, (l, (at, h))) = g
  (m, (l, (Equal.trans(Cd.Step, R.Cx.at(x, m), p, p2, at, e), Rk.held.more(x, m, 0n, 4n, w, {==}, h))))

def data.gets(u: Cd.Val, +x: R.Cx, +n: Nat, +kf: List<&2, Cd.Frame>, h: R.True(Cd.Val.is_data(u)), g: N.Gets(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf))) -> N.Gets(x, n, Cd.Step.ret(u, kf), 4n, R.Hands(u, kf)):
  match u:
    case Cd.Val.lab{+k}:
      same.gets(x, n, Cd.Step.ret(Cd.Val.lab{k}, kf), Cd.Step.ret(Cd.Val.lab{k}, kf), R.Hands(Cd.Val.lab{k}, kf), {==}, g)
    case Cd.Val.rfl{}:
      same.gets(x, n, Cd.Step.ret(Cd.Val.rfl{}, kf), Cd.Step.ret(Cd.Val.rfl{}, kf), R.Hands(Cd.Val.rfl{}, kf), {==}, g)
    case Cd.Val.tup{Bk.Quan.Q0{}, +a, +b}:
      (+m, (l, (at, _))) = g
      ends.gets(x, n, m, Rn.second(Bk.Quan.Q0{}, a, Cd.Val.con{b, Cd.Val.nil{}}, kf), Cd.Val.tup{Bk.Quan.Q0{}, a, b}, kf, l, at, second.ends(Bk.Quan.Q0{}, a, b, R.Cx.defs(x), kf, h))
    case Cd.Val.tup{Bk.Quan.Q1{}, +a, +b}:
      (+m, (l, (at, _))) = g
      +i = {h : R.True(Bool.and(Cd.Val.is_data(a), Cd.Val.is_data(b)))}
      ends.gets(x, n, m, Rn.first(Bk.Quan.Q1{}, a, b, kf), Cd.Val.tup{Bk.Quan.Q1{}, a, b}, kf, l, at, first.ends(Bk.Quan.Q1{}, a, b, R.Cx.defs(x), kf, K.and.l(Cd.Val.is_data(a), Cd.Val.is_data(b), i), K.and.r(Cd.Val.is_data(a), Cd.Val.is_data(b), i)))
    case Cd.Val.tup{Bk.Quan.Q2{}, +a, +b}:
      (+m, (l, (at, _))) = g
      +i = {h : R.True(Bool.and(Cd.Val.is_data(a), Cd.Val.is_data(b)))}
      ends.gets(x, n, m, Rn.first(Bk.Quan.Q2{}, a, b, kf), Cd.Val.tup{Bk.Quan.Q2{}, a, b}, kf, l, at, first.ends(Bk.Quan.Q2{}, a, b, R.Cx.defs(x), kf, K.and.l(Cd.Val.is_data(a), Cd.Val.is_data(b), i), K.and.r(Cd.Val.is_data(a), Cd.Val.is_data(b), i)))
    case Cd.Val.opq{}:
      K.ff(N.Gets(x, n, Cd.Step.ret(Cd.Val.opq{}, kf), 4n, R.Hands(Cd.Val.opq{}, kf)), h)
    case Cd.Val.fun{+d, +f, +xs}:
      K.ff(N.Gets(x, n, Cd.Step.ret(Cd.Val.fun{d, f, xs}, kf), 4n, R.Hands(Cd.Val.fun{d, f, xs}, kf)), h)
    case Cd.Val.exp{+f, +xs}:
      K.ff(N.Gets(x, n, Cd.Step.ret(Cd.Val.exp{f, xs}, kf), 4n, R.Hands(Cd.Val.exp{f, xs}, kf)), h)
    case Cd.Val.pap{+k, +d, +xs}:
      K.ff(N.Gets(x, n, Cd.Step.ret(Cd.Val.pap{k, d, xs}, kf), 4n, R.Hands(Cd.Val.pap{k, d, xs}, kf)), h)
    case Cd.Val.nil{}:
      K.ff(N.Gets(x, n, Cd.Step.ret(Cd.Val.nil{}, kf), 4n, R.Hands(Cd.Val.nil{}, kf)), h)
    case Cd.Val.con{+a, +b}:
      K.ff(N.Gets(x, n, Cd.Step.ret(Cd.Val.con{a, b}, kf), 4n, R.Hands(Cd.Val.con{a, b}, kf)), h)

# Thunks
# ------

def gives.way(t: Dr.Tpl, -said: Unit -> Bool, way: {R.Tpl.way(t) == Fl.Way.exp{} : Fl.Way}) -> {N.Tpl.gives(Some{t}, said) == False{} : Bool}:
  match t:
    case Dr.Tpl{+w, +b, +t2, +sl}:
      %Equal.sym(Fl.Way, w, Fl.Way.exp{}, way) : {N.Tpl.gives(Some{Dr.Tpl{_, b, t2, sl}}, said) == False{} : Bool}
      {==}

# a thunk gives a term
def gives.exp(+E: D.Env, +f: Nt.Fn, +t: Dr.Tpl, e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}, way: {R.Tpl.way(t) == Fl.Way.exp{} : Fl.Way}) -> {N.Fn.gives(E, f) == False{} : Bool}:
  %Equal.sym(Maybe<&2, Dr.Tpl>, D.Spec.at(E, f), Some{t}, e) : {N.Tpl.gives(_, z => N.Fn.said(f, y => N.Specs.gives(N.Env.specs(E), f))) == False{} : Bool}
  gives.way(t, z => N.Fn.said(f, y => N.Specs.gives(N.Env.specs(E), f)), way)

def called.not(-w: Fl.Way, -f: Nt.Fn, -x: R.Cx, -m: Nat, e: {w == Fl.Way.exp{} : Fl.Way}) -> N.Called(w, f, x, m):
  %Equal.sym(Fl.Way, w, Fl.Way.exp{}, e) : N.Called(_, f, x, m)
  Unit{}

def exp.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +vs: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  s: Sigma<&1, &1, Dr.Tpl, t => R.P5({D.Spec.at(R.Cx.env(x), f) == Some{t} : Maybe<&2, Dr.Tpl>}, {R.Tpl.way(t) == Fl.Way.exp{} : Fl.Way}, {Fl.Val.length(vs) == Dr.Tpl.count(t) : Nat},
    {D.Tpl.pos.if(D.Fn.gets(R.Cx.env(x), f), t, R.Cx.env(x), vs, kf) == Some{Cd.Step.eval(u, kf)} : Maybe<&2, Cd.Step>}, T.Fits(t, R.Cx.env(x), vs, kf, R.Hands(u, kf)))>,
  g: N.Gets(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf))) -> S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), Fl.Way.exp{}, vs, fs), p, x, n, q):
  (+t, (+e, (+way, (count, (pos, fit))))) = s
  (+m, (l, (at, held))) = g
  En.enter.right(p, x, f, t, Fl.Way.exp{}, vs, fs, kf, n, m, q, En.found(p, R.Cx.env(x), has, f, t, hf, e), way, count, En.later.mk(n, m, q, N.Rank.of(f, t), l),
    (e, ((%Equal.sym(Bool, N.Fn.gives(R.Cx.env(x), f), False{}, gives.exp(R.Cx.env(x), f, t, e, way)) : N.Below(R.Cx.env(x), _, fs, kf); b),
      (En.place.mk(D.Fn.gets(R.Cx.env(x), f), t, x, m, vs, kf, R.Hands(u, kf), Cd.Step.eval(u, kf), at, pos, fit, Rk.held.more(x, m, 0n, 4n, R.Hands(u, kf), {==}, held)), called.not(R.Tpl.way(t), f, x, m, way)))))

# Pairs
# -----

# the program runs the value a, which is y in K, on the frames fs
def evals.mk(-p: Fs.Prog, +x: R.Cx, +a: Fl.Val, +y: Cd.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +n: Nat, +m: Nat, -q: Nat, l: R.True(Nat.is_lt(n, m)), d: R.Is(D.Val.den(R.Cx.env(x), a), y), t: R.True(Ks.Val.is_term(y)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), at: {R.Cx.at(x, m) == Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{y, Cd.Val.nil{}}, kf}} : Cd.Step}) ->
  S.Step.right(Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.nil{}}, fs}}, p, x, n, q):
  (m, (0n, (En.later.mk(n, m, q, 0n, l), (False{}, (a, (y, (fs, (kf, ({==}, (d, (t, (b, at))))))))))))

def one.fits(+y: Cd.Val, t: R.True(Ks.Val.is_term(y))) -> R.True(D.Vals.fit(D.Fit.terms{}, Cd.Val.con{y, Cd.Val.nil{}})):
  K.and.i(Ks.Val.is_term(y), True{}, t, {==})

# the frame f of the code k waits, for a term. Its value c is z in K
def wait.right(-p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +k: Cd.Code, +a: Fl.Val, +y: Cd.Val, +c: Fl.Val, +z: Cd.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, -w: Nat, h: Wa.Waits(R.Cx.env(x), f, k), lw: {Dr.List.waits(k, 1n) == False{} : Bool}, e: {D.Fn.gets(R.Cx.env(x), f) == D.Fit.terms{} : D.Fit}, da: R.Is(D.Val.den(R.Cx.env(x), a), y),
  dc: R.Is(D.Val.den(R.Cx.env(x), c), z), ty: R.True(Ks.Val.is_term(y)), +tz: R.True(Ks.Val.is_term(z)), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  g: N.Gets(x, n, Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{y, Cd.Val.nil{}}, Con{Cd.Frame{k, Cd.Val.con{z, Cd.Val.nil{}}}, kf}}}, 0n, w)) ->
  S.Step.right(Fl.Step.next{Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{a, Fl.Val.nil{}}, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}}}, p, x, n, q):
  (+m, (l, (at, _))) = g
  evals.mk(p, x, a, y, Con{Fl.Frame{f, Fl.Val.con{c, Fl.Val.nil{}}}, fs}, Con{Cd.Frame{k, Cd.Val.con{z, Cd.Val.nil{}}}, kf}, n, m, q, l, da, ty,
    Wa.frame.below(f, k, R.Cx.env(x), c, z, fs, kf, h, dc, (%Equal.sym(D.Fit, D.Fn.gets(R.Cx.env(x), f), D.Fit.terms{}, e) : R.True(D.Vals.fit(_, Cd.Val.con{z, Cd.Val.nil{}})); one.fits(z, tz)), W.one.term(z, tz), lw, b), at)

# the frames of a pair hold terms
def first.gets(E: D.Env, q: Bk.Quan) -> {D.Fn.gets(E, Fl.Rt.pair_a(q)) == D.Fit.terms{} : D.Fit}:
  match E q:
    case D.Env{_, _} Bk.Quan.Q0{}:
      {==}
    case D.Env{_, _} Bk.Quan.Q1{}:
      {==}
    case D.Env{_, _} Bk.Quan.Q2{}:
      {==}

def second.gets(E: D.Env, q: Bk.Quan) -> {D.Fn.gets(E, Fl.Rt.pair_b(q)) == D.Fit.terms{} : D.Fit}:
  match E q:
    case D.Env{_, _} Bk.Quan.Q0{}:
      {==}
    case D.Env{_, _} Bk.Quan.Q1{}:
      {==}
    case D.Env{_, _} Bk.Quan.Q2{}:
      {==}

def pair.right(r: Bk.Quan, -p: Fs.Prog, +x: R.Cx, +a: Fl.Val, +c: Fl.Val, +y: Cd.Val, +z: Cd.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, -w: Nat, da: R.Is(D.Val.den(R.Cx.env(x), a), y), dc: R.Is(D.Val.den(R.Cx.env(x), c), z),
  ty: R.True(Ks.Val.is_term(y)), tz: R.True(Ks.Val.is_term(z)), b: N.Below(R.Cx.env(x), False{}, fs, kf), g: N.Gets(x, n, Cd.Step.eval(Cd.Val.tup{r, y, z}, kf), 0n, w)) -> S.Step.right(Fl.Step.eval.pair(Cd.Quan.is_dead(r), r, a, c, fs), p, x, n, q):
  match r:
    case Bk.Quan.Q0{}:
      wait.right(p, x, Fl.Rt.pair_b(Bk.Quan.Q0{}), Cd.Code.pair_b(Bk.Quan.Q0{}), c, z, a, y, fs, kf, n, q, w, Wa.second.waits(R.Cx.env(x), Bk.Quan.Q0{}), {==}, second.gets(R.Cx.env(x), Bk.Quan.Q0{}), dc, da, tz, ty, b, g)
    case Bk.Quan.Q1{}:
      wait.right(p, x, Fl.Rt.pair_a(Bk.Quan.Q1{}), Cd.Code.pair_a(Bk.Quan.Q1{}), a, y, c, z, fs, kf, n, q, w, Wa.first.waits(R.Cx.env(x), Bk.Quan.Q1{}, {==}), {==}, first.gets(R.Cx.env(x), Bk.Quan.Q1{}), da, dc, ty, tz, b, g)
    case Bk.Quan.Q2{}:
      wait.right(p, x, Fl.Rt.pair_a(Bk.Quan.Q2{}), Cd.Code.pair_a(Bk.Quan.Q2{}), a, y, c, z, fs, kf, n, q, w, Wa.first.waits(R.Cx.env(x), Bk.Quan.Q2{}, {==}), {==}, first.gets(R.Cx.env(x), Bk.Quan.Q2{}), da, dc, ty, tz, b, g)

# Values
# ------

# t: the pair that v is. A value that is none, and no thunk, is its own value
def two.right(t: Maybe<&2, Fl.Two>, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +v: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +d: R.Is(D.Val.den(R.Cx.env(x), v), u), +tu: R.True(Ks.Val.is_term(u)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), g: N.Gets(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf)), h: V.Two.is(t, R.Cx.env(x), u), k: {Kd.is_exp(Kd.flow.form(v)) == False{} : Bool}) -> S.Step.right(Fl.Step.eval.two(Fs.Prog.blocks(p), t, v, fs), p, x, n, q):
  match t:
    case Some{Fl.Two{+r, +a, +c}}:
      (+y, (+z, (da, (dc, e0)))) = h
      +e = {e0 : {u == Cd.Val.tup{r, y, z} : Cd.Val}}
      +i = {(%e : R.True(Ks.Val.is_clean(_)); V.val.clean(R.Cx.env(x), v, u, d, tu)) : R.True(Bool.and(Ks.Val.is_clean(y), Ks.Val.is_clean(z)))}
      pair.right(r, p, x, a, c, y, z, fs, kf, n, q, R.Hands(u, kf), da, dc, Tn.clean.term(y, K.and.l(Ks.Val.is_clean(y), Ks.Val.is_clean(z), i)), Tn.clean.term(z, K.and.r(Ks.Val.is_clean(y), Ks.Val.is_clean(z), i)), b,
        (%e : N.Gets(x, n, Cd.Step.eval(_, kf), 0n, R.Hands(u, kf)); g))
    case None{}:
      Re.ret.right(p, x, has, v, fs, u, kf, n, q, hf, d, False{}, tu, b,
        same.gets(x, n, Cd.Step.eval(u, kf), Cd.Step.ret(u, kf), R.Hands(u, kf), Kd.no.eval(u, Kd.flow.form(v), kf, Kd.kind(v, R.Cx.env(x), u, d), k, h), g))

def eval.if(data: Bool, v: Fl.Val, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hv: Pv.Ok(v, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +d: R.Is(D.Val.den(R.Cx.env(x), v), u), +tu: R.True(Ks.Val.is_term(u)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), g: N.Gets(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf)), e: {Fl.Val.is_data(v) == data : Bool}) -> S.Step.right(Fl.Step.eval.if(data, Fs.Prog.blocks(p), v, fs), p, x, n, q):
  match data v:
    case True{} +v0:
      Re.ret.right(p, x, has, v0, fs, u, kf, n, q, hf, d, False{}, tu, b,
        data.gets(u, x, n, kf, Equal.trans(Bool, Cd.Val.is_data(u), Fl.Val.is_data(v0), True{}, Equal.sym(Bool, Fl.Val.is_data(v0), Cd.Val.is_data(u), V.val.data(R.Cx.env(x), v0, u, d)), e), g))
    case False{} Fl.Val.exp{+f, +vs}:
      exp.right(p, x, has, f, vs, fs, u, kf, n, q, K.and.l(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Val.in(vs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), hv), b, T.eval.starts(R.Cx.env(x), f, vs, u, d, kf), g)
    case False{} Fl.Val.lab{+j}:
      two.right(Fl.Val.two(Fl.Val.lab{j}), p, x, has, Fl.Val.lab{j}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.lab{j}, u, d), {==})
    case False{} Fl.Val.rfl{}:
      two.right(Fl.Val.two(Fl.Val.rfl{}), p, x, has, Fl.Val.rfl{}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.rfl{}, u, d), {==})
    case False{} Fl.Val.opq{}:
      two.right(Fl.Val.two(Fl.Val.opq{}), p, x, has, Fl.Val.opq{}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.opq{}, u, d), {==})
    case False{} Fl.Val.tup{+r, +c1, +c2}:
      two.right(Fl.Val.two(Fl.Val.tup{r, c1, c2}), p, x, has, Fl.Val.tup{r, c1, c2}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.tup{r, c1, c2}, u, d), {==})
    case False{} Fl.Val.ctor{+j, +us}:
      two.right(Fl.Val.two(Fl.Val.ctor{j, us}), p, x, has, Fl.Val.ctor{j, us}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.ctor{j, us}, u, d), {==})
    case False{} Fl.Val.nat{+i}:
      two.right(Fl.Val.two(Fl.Val.nat{i}), p, x, has, Fl.Val.nat{i}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.nat{i}, u, d), {==})
    case False{} Fl.Val.u32{+z}:
      two.right(Fl.Val.two(Fl.Val.u32{z}), p, x, has, Fl.Val.u32{z}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.u32{z}, u, d), {==})
    case False{} Fl.Val.word{+i, +w}:
      two.right(Fl.Val.two(Fl.Val.word{i, w}), p, x, has, Fl.Val.word{i, w}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.word{i, w}, u, d), {==})
    case False{} Fl.Val.odd{+j}:
      two.right(Fl.Val.two(Fl.Val.odd{j}), p, x, has, Fl.Val.odd{j}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.odd{j}, u, d), {==})
    case False{} Fl.Val.fun{+j, +us}:
      two.right(Fl.Val.two(Fl.Val.fun{j, us}), p, x, has, Fl.Val.fun{j, us}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.fun{j, us}, u, d), {==})
    case False{} Fl.Val.nil{}:
      two.right(Fl.Val.two(Fl.Val.nil{}), p, x, has, Fl.Val.nil{}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.nil{}, u, d), {==})
    case False{} Fl.Val.con{+c1, +c2}:
      two.right(Fl.Val.two(Fl.Val.con{c1, c2}), p, x, has, Fl.Val.con{c1, c2}, fs, u, kf, n, q, hf, d, tu, b, g, V.val.two(R.Cx.env(x), Fl.Val.con{c1, c2}, u, d), {==})

# the value v, which is u in K, runs on the frames fs
def eval.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +v: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, hv: Pv.Ok(v, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +d: R.Is(D.Val.den(R.Cx.env(x), v), u), +tu: R.True(Ks.Val.is_term(u)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), g: N.Gets(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf))) -> S.Step.right(Fl.Step.eval(Fs.Prog.blocks(p), v, fs), p, x, n, q):
  eval.if(Fl.Val.is_data(v), v, p, x, has, fs, u, kf, n, q, hv, hf, d, tu, b, g, {==})
