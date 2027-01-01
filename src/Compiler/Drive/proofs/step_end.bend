# Drive: the last instruction of a block, and the step after it
# =============================================================
#
# One lemma for each instruction that ends a block, from what End.right says of it. Any other
# instruction is stuck there, where K is stuck too. A value that runs by itself goes on in the
# same way as one that a block ends with.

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
import ./val_spec.bend as V
import ./tab_kit.bend as K
import ./tab_names.bend as Tn
import ./code_kit.bend as Ki
import ./code_run.bend as Rn
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./run_book.bend as B
import ./prog_homes.bend as H
import ./prog_vals.bend as Pv
import ./prog_within.bend as Pw
import ./step_place.bend as Pl
import ./step_words.bend as Wo
import ./step_enter.bend as En
import ./step_ret.bend as Re
import ./step_app.bend as Ap
import ./step_eval.bend as Ev
import ./step_apply.bend as Al
import ./step_min.bend as Mi

# States
# ------

# the state s does the step r
def step.mk(-bs: List<&2, Fl.Block>, -s: Fl.State, -r: Fl.Step, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, f: {Fl.State.is_fine(s) == True{} : Bool}, e: {Fl.State.step.of(bs, s) == r : Fl.Step}, h: S.Step.right(r, p, x, n, q)) -> S.Step.right(Fl.State.step(bs, s), p, x, n, q):
  %Equal.sym(Bool, Fl.State.is_fine(s), True{}, f) : S.Step.right(Fl.State.step.if(_, bs, s), p, x, n, q)
  %Equal.sym(Fl.Step, Fl.State.step.of(bs, s), r, e) : S.Step.right(_, p, x, n, q)
  h

# the names in the code c, the values env and the frames fs
def Names(-c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -x: R.Cx, -p: Fs.Prog) -> Data:
  R.P3(R.True(H.Code.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), Pv.Ok(env, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)))

def names.and(+a: Bool, +b: Bool, +c: Bool, +h: R.True(Bool.and(a, Bool.and(b, c)))) -> R.P3(R.True(a), R.True(b), R.True(c)):
  +g = {K.and.r(a, Bool.and(b, c), h) : R.True(Bool.and(b, c))}
  (K.and.l(a, Bool.and(b, c), h), (K.and.l(b, c, g), K.and.r(b, c, g)))

def names.of(+c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +x: R.Cx, +p: Fs.Prog, h: S.Within(Fl.State{c, env, fs}, S.Env.names(R.Cx.env(x)), p)) -> Names(c, env, fs, x, p):
  +bk = S.Env.names(R.Cx.env(x))
  +ps = S.Prog.parts(p)
  names.and(H.Code.in(c, bk, ps), H.Val.in(env, bk, ps), H.Frames.in(fs, bk, ps), (%H.state.in(Fl.State{c, env, fs}, bk, ps) : R.True(_); h))

# Values at atoms
# ---------------

# the value v at the atom a is u in K
def Holds(-x: R.Cx, -env: Fl.Val, -a: Fl.Atom, -v: Fl.Val, -u: Cd.Val) -> Data:
  R.P2({Fl.Atom.val(env, a) == Some{v} : Maybe<&2, Fl.Val>}, R.Is(D.Val.den(R.Cx.env(x), v), u))

def At(-x: R.Cx, -env: Fl.Val, -a: Fl.Atom, -u: Cd.Val) -> Data:
  Sigma<&2, &2, Fl.Val, v => Holds(x, env, a, v, u)>

def at.of(+x: R.Cx, +env: Fl.Val, +a: Fl.Atom, +u: Cd.Val, d: R.Atom.is(R.Cx.env(x), env, a, u)) -> At(x, env, a, u):
  Tn.vals.at(Fl.Atom.val(env, a), R.Cx.env(x), u, d)

def at.fine(+x: R.Cx, +env: Fl.Val, +a: Fl.Atom, +v: Fl.Val, +u: Cd.Val, h: Holds(x, env, a, v, u), t: R.True(Ks.Val.is_term(u))) -> {Fl.Atom.is_term(env, a) == True{} : Bool}:
  (e, d) = h
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{v}, e) : {Fl.Val.is_term(Maybe.default(&2, Fl.Val, _, Fl.Val.nil{})) == True{} : Bool}
  Equal.trans(Bool, Fl.Val.is_term(v), Ks.Val.is_term(u), True{}, V.val.term(R.Cx.env(x), v, u, d), t)

def at.names(+x: R.Cx, +p: Fs.Prog, +env: Fl.Val, +a: Fl.Atom, -v: Fl.Val, -u: Cd.Val, h: Holds(x, env, a, v, u), he: Pv.Ok(env, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), ha: R.True(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)))) ->
  Pv.Ok(v, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)):
  (e, _) = h
  %e : R.True(Pv.May.in(_, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)))
  Pv.atom.in(env, a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p), he, ha)

def at.den(-x: R.Cx, -env: Fl.Val, -a: Fl.Atom, -v: Fl.Val, -u: Cd.Val, h: Holds(x, env, a, v, u)) -> R.Is(D.Val.den(R.Cx.env(x), v), u):
  (_, d) = h
  d

# the step f of the value at a
def with.one(-x: R.Cx, -env: Fl.Val, -a: Fl.Atom, -v: Fl.Val, -u: Cd.Val, -f: Fl.Val -> Fl.Step, h: Holds(x, env, a, v, u)) -> {Fl.Step.with(Fl.Atom.val(env, a), f) == f(v) : Fl.Step}:
  (e, _) = h
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{v}, e) : {Fl.Step.with(_, f) == f(v) : Fl.Step}
  {==}

def with.two(-x: R.Cx, -env: Fl.Val, -a: Fl.Atom, -b: Fl.Atom, -v: Fl.Val, -w: Fl.Val, -u: Cd.Val, -z: Cd.Val, -f: Fl.Val -> Fl.Val -> Fl.Step, h: Holds(x, env, a, v, u), g: Holds(x, env, b, w, z)) -> {Fl.Step.with2(Fl.Atom.val(env, a), Fl.Atom.val(env, b), f) == f(v, w) : Fl.Step}:
  (e, _) = h
  (i, _) = g
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{v}, e) : {Fl.Step.with2(_, Fl.Atom.val(env, b), f) == f(v, w) : Fl.Step}
  %Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, b), Some{w}, i) : {Fl.Step.with2(Some{v}, _, f) == f(v, w) : Fl.Step}
  {==}

# Blocks that are named
# ---------------------

def begins.at(-f: Nt.Fn, -t: Dr.Tpl, -x: R.Cx, -m: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>, b: N.Begins(f, t, x, m, env, fs, kf)) -> {D.Spec.at(R.Cx.env(x), f) == Some{t} : Maybe<&2, Dr.Tpl>}:
  (e, _) = b
  e

def begins.count(+f: Nt.Fn, +t: Dr.Tpl, +x: R.Cx, +m: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, b: N.Begins(f, t, x, m, env, fs, kf)) -> {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}:
  (_, (_, ((at, (_, (+ys, (d, _)))), _))) = b
  K.snd(R.True(D.Vals.fit(D.Fit.start(D.Fn.gets(R.Cx.env(x), f), R.Tpl.way(t)), ys)), {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, Pl.fits(t, D.Fn.gets(R.Cx.env(x), f), R.Cx.env(x), env, kf, ys, R.Cx.at(x, m), d, at))

# the block f starts right
def enters.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +f: Nt.Fn, +w: Fl.Way, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +n: Nat, -q: Nat, hf: R.True(H.Fn.in(f, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))), h: N.Enters(f, w, x, n, q, env, fs)) ->
  S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), w, env, fs), p, x, n, q):
  (+t, (+m, (+kf, (way, (l, b0))))) = h
  +b = {b0 : N.Begins(f, t, x, m, env, fs, kf)}
  En.enter.right(p, x, f, t, w, env, fs, kf, n, m, q, En.found(p, R.Cx.env(x), has, f, t, hf, begins.at(f, t, x, m, env, fs, kf, b)), way, begins.count(f, t, x, m, env, fs, kf, b), l, b)
# Ends
# ----

# K gives the value to the frames, or the first frame goes on by itself
def ret.fine(+x: R.Cx, +env: Fl.Val, +a: Fl.Atom, fs: List<&2, Fl.Frame>, +v: Fl.Val, +u: Cd.Val, +i: Bool, -kf: List<&2, Cd.Frame>, h: Holds(x, env, a, v, u), j: R.True(D.Val.fits(D.Fit.sort(i), u)), b: N.Below(R.Cx.env(x), i, fs, kf)) -> {Fl.Ret.is_fine(env, a, fs) == True{} : Bool}:
  match fs:
    case Nil{}:
      (_, t) = b
      at.fine(x, env, a, v, u, h, Re.last.term(i, u, j, t))
    case Con{_, _}:
      {==}

def pops.right(fs: List<&2, Fl.Frame>, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +env: Fl.Val, +a: Fl.Atom, +v: Fl.Val, +n: Nat, -q: Nat, hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), e: {Fl.State.step.of(Fs.Prog.blocks(p), Fl.State{Fl.Code.ret{a}, env, fs}) == Fl.Step.ret(Fs.Prog.blocks(p), v, fs) : Fl.Step},
  h: N.Pops(fs, x, n, q, v)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.ret{a}, env, fs}), p, x, n, q):
  match fs:
    case Con{Fl.Frame{+f, +vs}, +rest}:
      +bk = S.Env.names(R.Cx.env(x))
      +ps = S.Prog.parts(p)
      step.mk(Fs.Prog.blocks(p), Fl.State{Fl.Code.ret{a}, env, Con{Fl.Frame{f, vs}, rest}}, Fl.Step.ret(Fs.Prog.blocks(p), v, Con{Fl.Frame{f, vs}, rest}), p, x, n, q, {==}, e,
        enters.right(p, x, has, f, Fl.Way.frame{}, Fl.Val.con{v, vs}, rest, n, q, K.and.l(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps), K.and.l(Bool.and(H.Fn.in(f, bk, ps), H.Val.in(vs, bk, ps)), H.Frames.in(rest, bk, ps), hf)), h))
    case Nil{}:
      Empty.absurd(S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.ret{a}, env, Nil{}}), p, x, n, q), h)

def ret.if(b: Bool, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +env: Fl.Val, +a: Fl.Atom, +fs: List<&2, Fl.Frame>, +v: Fl.Val, +n: Nat, -q: Nat, hf: Pw.FsIn(fs, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), +ea: {Fl.Atom.val(env, a) == Some{v} : Maybe<&2, Fl.Val>},
  h: R.Data.if(b, N.Rets(x, n, v, fs), N.Pops(fs, x, n, q, v))) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.ret{a}, env, fs}), p, x, n, q):
  match b:
    case True{}:
      (+u, (+kf, (+i, (+d, (+j, (+l, g)))))) = h
      +bs = Fs.Prog.blocks(p)
      step.mk(bs, Fl.State{Fl.Code.ret{a}, env, fs}, Fl.Step.ret(bs, v, fs), p, x, n, q, ret.fine(x, env, a, fs, v, u, i, kf, (ea, d), j, l), with.one(x, env, a, v, u, w => Fl.Step.ret(bs, w, fs), (ea, d)),
        Re.ret.right(p, x, has, v, fs, u, kf, n, q, hf, d, i, j, l, g))
    case False{}:
      pops.right(fs, p, x, has, env, a, v, n, q, hf, (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.val(env, a), Some{v}, ea) : {Fl.Step.with(_, w => Fl.Step.ret(Fs.Prog.blocks(p), w, fs)) == Fl.Step.ret(Fs.Prog.blocks(p), v, fs) : Fl.Step}; {==}), h)

def ret.end(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +env: Fl.Val, +a: Fl.Atom, +fs: List<&2, Fl.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.ret{a}, env, fs, x, p), r: N.End.right(Fl.State{Fl.Code.ret{a}, env, fs}, x, n, q)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.ret{a}, env, fs}), p, x, n, q):
  (_, (_, hf)) = h
  (+v, (ea, (b, g))) = r
  ret.if(b, p, x, has, env, a, fs, v, n, q, hf, ea, g)

# an unevaluated value
def eval.goes(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +env: Fl.Val, +a: Fl.Atom, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.eval{a}, env, fs, x, p), +tu: R.True(Ks.Val.is_term(u)), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  g: N.Gets(x, n, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf)), l: At(x, env, a, u)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.eval{a}, env, fs}), p, x, n, q):
  (ha, (he, hf)) = h
  (+v, e0) = l
  +e = {e0 : Holds(x, env, a, v, u)}
  +bs = Fs.Prog.blocks(p)
  step.mk(bs, Fl.State{Fl.Code.eval{a}, env, fs}, Fl.Step.eval(bs, v, fs), p, x, n, q, at.fine(x, env, a, v, u, e, tu), with.one(x, env, a, v, u, w => Fl.Step.eval(bs, w, fs), e),
    Ev.eval.right(p, x, has, v, fs, u, kf, n, q, at.names(x, p, env, a, v, u, e, he, ha), hf, at.den(x, env, a, v, u, e), tu, b, g))

def eval.end(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +env: Fl.Val, +a: Fl.Atom, +fs: List<&2, Fl.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.eval{a}, env, fs, x, p), r: N.End.right(Fl.State{Fl.Code.eval{a}, env, fs}, x, n, q)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.eval{a}, env, fs}), p, x, n, q):
  (+u, (+kf, ((d, tu), (b, g)))) = r
  eval.goes(p, x, has, env, a, fs, u, kf, n, q, h, tu, b, g, at.of(x, env, a, u, d))

def app.goes(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +d: Bool, +env: Fl.Val, +a: Fl.Atom, +c: Fl.Atom, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.app{d, a, c}, env, fs, x, p), +tu: R.True(Ks.Val.is_term(u)), tv: R.True(Ks.Val.is_term(v)), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  g: N.Gets(x, n, Cd.Step.app(R.Cx.defs(x), d, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), l: At(x, env, a, u), m: At(x, env, c, v)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.app{d, a, c}, env, fs}), p, x, n, q):
  (h0, (+he, hf)) = h
  (+f, l0) = l
  (+y, m0) = m
  +ha = {h0 : R.True(Bool.and(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))))}
  +e = {l0 : Holds(x, env, a, f, u)}
  +i = {m0 : Holds(x, env, c, y, v)}
  +bs = Fs.Prog.blocks(p)
  +ia = K.and.l(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), ha)
  +ic = K.and.r(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), ha)
  step.mk(bs, Fl.State{Fl.Code.app{d, a, c}, env, fs}, Fl.Step.app(bs, d, f, y, fs), p, x, n, q, at.fine(x, env, a, f, u, e, tu), with.two(x, env, a, c, f, y, u, v, z => w => Fl.Step.app(bs, d, z, w, fs), e, i),
    Ap.app.right(p, x, has, f, y, d, fs, u, v, kf, n, q, at.names(x, p, env, a, f, u, e, he, ia), at.den(x, env, a, f, u, e), at.den(x, env, c, y, v, i), tv, b, g))

def app.end(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +d: Bool, +env: Fl.Val, +a: Fl.Atom, +c: Fl.Atom, +fs: List<&2, Fl.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.app{d, a, c}, env, fs, x, p), r: N.End.right(Fl.State{Fl.Code.app{d, a, c}, env, fs}, x, n, q)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.app{d, a, c}, env, fs}), p, x, n, q):
  (+u, (+v, (+kf, ((du, tu), ((dv, tv), (b, (g, _))))))) = r
  app.goes(p, x, has, d, env, a, c, fs, u, v, kf, n, q, h, tu, tv, b, g, at.of(x, env, a, u, du), at.of(x, env, c, v, dv))

def apply.goes(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), real: N.Real(x), +t: Bool, +env: Fl.Val, +a: Fl.Atom, +c: Fl.Atom, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.apply{t, a, c}, env, fs, x, p), +tu: R.True(Ks.Val.is_term(u)), ts: R.True(Ks.Val.are_terms(v)), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  g: N.Gets(x, n, Cd.Step.apply(R.Cx.defs(x), t, u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), l: At(x, env, a, u), m: At(x, env, c, v)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.apply{t, a, c}, env, fs}), p, x, n, q):
  (h0, (+he, hf)) = h
  (+f, l0) = l
  (+y, m0) = m
  +ha = {h0 : R.True(Bool.and(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))))}
  +e = {l0 : Holds(x, env, a, f, u)}
  +i = {m0 : Holds(x, env, c, y, v)}
  +bs = Fs.Prog.blocks(p)
  +ia = K.and.l(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), ha)
  +ic = K.and.r(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), ha)
  step.mk(bs, Fl.State{Fl.Code.apply{t, a, c}, env, fs}, Fl.Step.apply(bs, t, f, y, fs), p, x, n, q, at.fine(x, env, a, f, u, e, tu), with.two(x, env, a, c, f, y, u, v, z => w => Fl.Step.apply(bs, t, z, w, fs), e, i),
    Al.apply.right(p, x, has, real, t, f, y, fs, u, v, kf, n, q, at.names(x, p, env, a, f, u, e, he, ia), hf, at.den(x, env, a, f, u, e), at.den(x, env, c, y, v, i), tu, ts, b, g))

def apply.end(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), real: N.Real(x), +t: Bool, +env: Fl.Val, +a: Fl.Atom, +c: Fl.Atom, +fs: List<&2, Fl.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.apply{t, a, c}, env, fs, x, p), r: N.End.right(Fl.State{Fl.Code.apply{t, a, c}, env, fs}, x, n, q)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.apply{t, a, c}, env, fs}), p, x, n, q):
  (+u, (+v, (+kf, ((du, tu), (dv, (ts, (b, (g, _)))))))) = r
  apply.goes(p, x, has, real, t, env, a, c, fs, u, v, kf, n, q, h, tu, ts, b, g, at.of(x, env, a, u, du), at.of(x, env, c, v, dv))

def min.goes(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +env: Fl.Val, +a: Fl.Atom, +c: Fl.Atom, +fs: List<&2, Fl.Frame>, +u: Cd.Val, +v: Cd.Val, +kf: List<&2, Cd.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.min{a, c}, env, fs, x, p), +tu: R.True(Ks.Val.is_term(u)), tv: R.True(Ks.Val.is_term(v)), b: N.Below(R.Cx.env(x), False{}, fs, kf),
  g: N.Gets(x, n, Cd.Step.min(u, v, kf), 0n, Nat.add(Sp.Val.words(u, False{}), R.Hands(v, kf))), l: At(x, env, a, u), m: At(x, env, c, v)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.min{a, c}, env, fs}), p, x, n, q):
  (h0, (+he, hf)) = h
  (+f, l0) = l
  (+y, m0) = m
  +ha = {h0 : R.True(Bool.and(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p))))}
  +e = {l0 : Holds(x, env, a, f, u)}
  +i = {m0 : Holds(x, env, c, y, v)}
  +bs = Fs.Prog.blocks(p)
  +ia = K.and.l(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), ha)
  +ic = K.and.r(H.Atom.in(a, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atom.in(c, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), ha)
  step.mk(bs, Fl.State{Fl.Code.min{a, c}, env, fs}, Fl.Step.min(f, y, bs, fs), p, x, n, q, K.and.i(Fl.Atom.is_term(env, a), Fl.Atom.is_term(env, c), at.fine(x, env, a, f, u, e, tu), at.fine(x, env, c, y, v, i, tv)), with.two(x, env, a, c, f, y, u, v, z => w => Fl.Step.min(z, w, bs, fs), e, i),
    Mi.min.right(f, y, p, x, has, fs, u, v, kf, n, q, hf, at.den(x, env, a, f, u, e), at.den(x, env, c, y, v, i), b, g))

def min.end(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +env: Fl.Val, +a: Fl.Atom, +c: Fl.Atom, +fs: List<&2, Fl.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.min{a, c}, env, fs, x, p), r: N.End.right(Fl.State{Fl.Code.min{a, c}, env, fs}, x, n, q)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.min{a, c}, env, fs}), p, x, n, q):
  (+u, (+v, (+kf, ((du, tu), ((dv, tv), (b, (g, _))))))) = r
  min.goes(p, x, has, env, a, c, fs, u, v, kf, n, q, h, tu, tv, b, g, at.of(x, env, a, u, du), at.of(x, env, c, v, dv))

# another block
def jump.end(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +g: Nt.Fn, +as: List<&2, Fl.Atom>, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +n: Nat, -q: Nat, h: Names(Fl.Code.jump{g, as}, env, fs, x, p), r: N.End.right(Fl.State{Fl.Code.jump{g, as}, env, fs}, x, n, q)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.jump{g, as}, env, fs}), p, x, n, q):
  (hg, _) = h
  (+vs, (e, k)) = r
  +bs = Fs.Prog.blocks(p)
  step.mk(bs, Fl.State{Fl.Code.jump{g, as}, env, fs}, Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, vs, fs), p, x, n, q, {==},
    (%Equal.sym(Maybe<&2, Fl.Val>, Fl.Atom.vals(env, as), Some{vs}, e) : {Fl.Step.with(_, ws => Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, ws, fs)) == Fl.Step.enter(Fl.Block.find(bs, g), Fl.Way.run{}, vs, fs) : Fl.Step}; {==}),
    enters.right(p, x, has, g, Fl.Way.run{}, vs, fs, n, q, K.and.l(H.Fn.in(g, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), H.Atoms.in(as, S.Env.names(R.Cx.env(x)), S.Prog.parts(p)), hg), k))

# an instruction that looks at no block
def same.if(fine: Bool, -bs: List<&2, Fl.Block>, -s: Fl.State, e: {Fl.State.step.of(Nil{}, s) == Fl.State.step.of(bs, s) : Fl.Step}, h: {Fl.State.step.if(fine, Nil{}, s) == Fl.Step.stuck{} : Fl.Step}) -> {Fl.State.step.if(fine, bs, s) == Fl.Step.stuck{} : Fl.Step}:
  match fine:
    case True{}:
      Equal.trans(Fl.Step, Fl.State.step.of(bs, s), Fl.State.step.of(Nil{}, s), Fl.Step.stuck{}, Equal.sym(Fl.Step, Fl.State.step.of(Nil{}, s), Fl.State.step.of(bs, s), e), h)
    case False{}:
      h

def stuck.end(-p: Fs.Prog, -x: R.Cx, -fs: List<&2, Fl.Frame>, +s: Fl.State, -n: Nat, -q: Nat, e: {Fl.State.step.of(Nil{}, s) == Fl.State.step.of(Fs.Prog.blocks(p), s) : Fl.Step}, r: R.P2({Fl.State.step(Nil{}, s) == Fl.Step.stuck{} : Fl.Step}, N.Halts(x, fs))) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), s), p, x, n, q):
  (h, (k, _)) = r
  %Equal.sym(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), s), Fl.Step.stuck{}, same.if(Fl.State.is_fine(s), Fs.Prog.blocks(p), s, e, h)) : S.Step.right(_, p, x, n, q)
  k

# The laws
# --------

def ends(e: Fl.State, +p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), real: N.Real(x), h: S.Within(e, S.Env.names(R.Cx.env(x)), p), +n: Nat, -q: Nat, r: N.End.right(e, x, n, q)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), e), p, x, n, q):
  match e:
    case Fl.State{c, +env, +fs}:
      match c:
        case Fl.Code.ret{+a}:
          ret.end(p, x, has, env, a, fs, n, q, names.of(Fl.Code.ret{a}, env, fs, x, p, h), r)
        case Fl.Code.eval{+a}:
          eval.end(p, x, has, env, a, fs, n, q, names.of(Fl.Code.eval{a}, env, fs, x, p, h), r)
        case Fl.Code.app{+d, +a, +b}:
          app.end(p, x, has, d, env, a, b, fs, n, q, names.of(Fl.Code.app{d, a, b}, env, fs, x, p, h), r)
        case Fl.Code.apply{+t, +a, +b}:
          apply.end(p, x, has, real, t, env, a, b, fs, n, q, names.of(Fl.Code.apply{t, a, b}, env, fs, x, p, h), r)
        case Fl.Code.min{+a, +b}:
          min.end(p, x, has, env, a, b, fs, n, q, names.of(Fl.Code.min{a, b}, env, fs, x, p, h), r)
        case Fl.Code.jump{+g, +as}:
          jump.end(p, x, has, g, as, env, fs, n, q, names.of(Fl.Code.jump{g, as}, env, fs, x, p, h), r)
        case Fl.Code.op{+o, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.op{o, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.push{+f, +as, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.push{f, as, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.open{+a, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.open{a, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.split{+b, +a, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.split{b, a, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.pair{+b, +a, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.pair{b, a, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.unpair{+a, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.unpair{a, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.data{+a, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.data{a, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.rfl{+a, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.rfl{a, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.mat{+a, +k, +i, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.mat{a, k, i, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.norm{+a, +d}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.norm{a, d}, env, fs}, n, q, {==}, r)
        case Fl.Code.arm{+a, +k, +j, +i, +o, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.arm{a, k, j, i, o, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.more{+a, +i, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.more{a, i, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.num{+t, +a, +i, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.num{t, a, i, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.test{+o, +a, +b, +i, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.test{o, a, b, i, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.len{+a, +i, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.len{a, i, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.at{+a, +b, +o, +i, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.at{a, b, o, i, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.put{+a, +b, +o, +v, +i, +m}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.put{a, b, o, v, i, m}, env, fs}, n, q, {==}, r)
        case Fl.Code.stuck{}:
          stuck.end(p, x, fs, Fl.State{Fl.Code.stuck{}, env, fs}, n, q, {==}, r)

def S.end.step(p, x, has, real, e, h, n, q, r):
  ends(e, p, x, has, real, h, n, q, r)

# A value that runs by itself
# ---------------------------

# the state of K that runs the value u on the frames kf
def runs(u: Cd.Val, kf: List<&2, Cd.Frame>) -> Cd.State:
  Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{u, Cd.Val.nil{}}, kf}

def runs.held(+x: R.Cx, +m: Nat, +u: Cd.Val, +kf: List<&2, Cd.Frame>, at: {R.Cx.at(x, m) == Cd.Step.next{runs(u, kf)} : Cd.Step}) -> R.Held(x, 1n+m, 0n, R.Hands(u, kf)):
  Rn.held.now(x, m, runs(u, kf), at, R.Hands(u, kf), {==})

# K does one step more
def runs.gets(+x: R.Cx, +m: Nat, +u: Cd.Val, +kf: List<&2, Cd.Frame>, +at: {R.Cx.at(x, m) == Cd.Step.next{runs(u, kf)} : Cd.Step}) -> N.Gets(x, m, Cd.Step.eval(u, kf), 0n, R.Hands(u, kf)):
  (1n+m, (Ki.lt.next(m), (Rn.at.next(x, m, runs(u, kf), at), runs.held(x, m, u, kf, at))))

def value.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), +v: Fl.Val, +u: Cd.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +m: Nat, h: S.Within(Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs}, S.Env.names(R.Cx.env(x)), p), d: R.Is(D.Val.den(R.Cx.env(x), v), u), tu: R.True(Ks.Val.is_term(u)),
  b: N.Below(R.Cx.env(x), False{}, fs, kf), at: {R.Cx.at(x, m) == Cd.Step.next{runs(u, kf)} : Cd.Step}) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs}), p, x, m, 0n):
  +env = {Fl.Val.con{v, Fl.Val.nil{}} : Fl.Val}
  eval.goes(p, x, has, env, Fl.Atom.loc{0n}, fs, u, kf, m, 0n, names.of(Fl.Code.eval{Fl.Atom.loc{0n}}, env, fs, x, p, h), tu, b, runs.gets(x, m, u, kf, at), (v, ({==}, d)))

def evals.right(+p: Fs.Prog, +x: R.Cx, has: S.Has(p, R.Cx.env(x)), -s: Fl.State, h: S.Within(s, S.Env.names(R.Cx.env(x)), p), +m: Nat, r: S.Evals.at(s, x, m)) -> S.Step.right(Fl.State.step(Fs.Prog.blocks(p), s), p, x, m, 0n):
  (+v, (+u, (+fs, (+kf, (e0, (d, (tu, (b, at)))))))) = r
  +e = {e0 : {s == Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs} : Fl.State}}
  %Equal.sym(Fl.State, s, Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs}, e) : S.Step.right(Fl.State.step(Fs.Prog.blocks(p), _), p, x, m, 0n)
  value.right(p, x, has, v, u, fs, kf, m, (%e : S.Within(_, S.Env.names(R.Cx.env(x)), p); h), d, tu, b, at)

def S.eval.step(p, x, has, real, s, h, m, r):
  evals.right(p, x, has, s, h, m, r)

def B.evals.words(x, s, m, r):
  (+v, (+u, (+fs, (+kf, (e, (d, (_, (b, at)))))))) = r
  +w = Nat.add(Fs.Val.words(v, False{}), Fs.Frames.words(fs))
  %Equal.sym(Fl.State, s, Fl.State{Fl.Code.eval{Fl.Atom.loc{0n}}, Fl.Val.con{v, Fl.Val.nil{}}, fs}, e) : R.Ever(x, Fs.State.words(_))
  Rk.held.ever(x, 1n+m, 0n, w, {==}, Rk.held.le(x, 1n+m, 0n, w, R.Hands(u, kf), Wo.hands.words(R.Cx.env(x), Fs.Val.words(v, False{}), False{}, fs, u, kf, V.val.words(R.Cx.env(x), v, u, d), b), runs.held(x, m, u, kf, at)))
