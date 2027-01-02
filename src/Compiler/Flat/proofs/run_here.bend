# flat: a block starts where K is at its code
# ============================================

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Drive/impl.bend as Dr
import ../../Drive/proofs/den.bend as D
import ../../Drive/proofs/rel.bend as R
import ../../Drive/proofs/run.bend as N
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_shapes.bend as Sh
import ./run_begin.bend as Be
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/divide.bend as Dv
import ./run_step_bind.bend as Srun_st
import ../../Drive/proofs/terms.bend as Te

# What E says of a block
# ----------------------

# the block g gets the values ns that it captured, and a list if l; it ends with a list if e
def Said(-E: D.Env, -g: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -e: Bool) -> Data:
  K1.P3({D.Spec.at(E, g) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, g) == l : D.Fit}, {N.Fn.gives(E, g) == e : Bool})

# K is at the place that l and t say, and the frames take what the block ends with
def start.at(-g: Nt.Fn, -t: Dr.Tpl, +x: R.Cx, -n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -l: D.Fit, -e: Bool, eg: {D.Fn.gets(R.Cx.env(x), g) == l : D.Fit}, ev: {N.Fn.gives(R.Cx.env(x), g) == e : Bool},
  b: N.Begins(g, t, x, n, env, fs, kf)) -> K1.P2({D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf)):
  (_, (bl, ((at, _), _))) = b
  ((%eg : {D.Tpl.pos.if(_, t, R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}; at), (%ev : N.Below(R.Cx.env(x), _, fs, kf); bl))

def here.mk(-f: Cd.Code, -ls: List<&2, Ps.Lv>, -m: Nat, -e: Bool, +x: R.Cx, +n: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +X: Cd.Val, +kf: List<&2, Cd.Frame>, s: {Te.next.State(f, X, kf) == R.Cx.at(x, n) : Cd.Step},
  a: Re.Lvs.are(ls, R.Cx.env(x), env, X), l: {Fl.Val.length(env) == m : Nat}, b: N.Below(R.Cx.env(x), e, fs, kf)) -> C.Here(f, ls, m, e, x, n, env, fs):
  (n, (X, (kf, (K1.le.refl(n), (Equal.sym(Cd.Step, Te.next.State(f, X, kf), R.Cx.at(x, n), s), (a, (l, b)))))))

def pushed.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -m: Nat, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, +d: R.is.den(x, env, ys), hc: Sh.Caught(xs, 1n),
  t: K1.Yes(D.Vals.fit.of(Con{Dv.one(l), Ps.Held.sizes(xs)}, ys)), ln: {Fl.Val.length(env) == m : Nat}, h: Be.Pushed(f, Ps.Syms.of(xs), D.Env.defs(R.Cx.env(x)), D.Rho.of(ys), kf, R.Cx.at(x, n)), b: N.Below(R.Cx.env(x), e, fs, kf)) ->
  C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), m, e, x, n, env, fs):
  (+X, (+y, (a, (+c, s)))) = h
  +E = R.Cx.env(x)
  here.mk(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), m, e, x, n, env, fs, Cd.Val.snoc(X, y), kf, s,
    {\{Tuple: t3 => g => Srun_st.snoc.are(xs, Ps.Lv.first(l), X, y, E, env, Be.caught.are(xs, 1n, E, env, ys, X, d, g, hc, a), By.bool(l, l2 => @t2: K1.Yes(D.Val.fits(Dv.one(l2), y)) -> Re.Lv.is(Ps.Lv.first(l2), E, env, y), t2 => (Be.den.at(ys, env, 0n, E, y, d, c), t2), t2 => (Be.den.at(ys, env, 0n, E, y, d, c), t2))(t3)); \{}} : @h2: K1.P2(K1.Yes(D.Val.fits(Dv.one(l), y)), K1.Yes(D.Vals.fit.of(Ps.Held.sizes(xs), Be.drop(1n, ys)))) -> Re.Lvs.are(Ps.Lvs.append(xs, [Ps.Lv.first(l)]), E, env, Cd.Val.snoc(X, y))}(Be.loc.step(Dv.one(l), Ps.Held.sizes(xs), 0n, 0n, ys, y, {==}, c, Be.fit.first(ys, Dv.one(l), Ps.Held.sizes(xs), t))), ln, b)

# LEMMA: a frame, which waits for a list (l) or a term
def frame.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), Ps.of.sizes(l, xs), e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), x, n, env, fs, kf)) -> C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  +t3: Dr.Body = Dr.Body.frs{[Dr.Fr{f, Ps.Syms.of(xs), Dr.Mark.one{}}]}
  +t2: D.Fit = D.Fit.of{False{}, Con{Dv.one(l), Ps.Held.sizes(xs)}}
  -t1 = C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), e, x, n, env, fs)
  {\{Tuple: at => b2 => {\{Tuple: +ys => \{Tuple: d => \{Tuple: t => \{Tuple: ln => p => (+kd = D.Env.defs(R.Cx.env(x)); +r = D.Rho.of(ys); pushed.here(l, f, xs, 1n+Ps.Held.count(xs), e, x, n, env, fs, kf, ys, d, hc, t, ln, Be.frame.pos(D.Syms.den(kd, r, Ps.Syms.of(xs)), D.Rho.at(r, 0n), f, Ps.Syms.of(xs), kd, r, kf, R.Cx.at(x, n), {==}, {==}, p), b2)); \{}}; \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Cd.Val, ys2 => Be.Began(t2, t3, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), ys2)> -> t1}(Be.began.at(t2, t3, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at)); \{}} : @h3: K1.P2({D.Tpl.pos.if(Ps.of.sizes(l, xs), Ps.Way.tpl(Fl.Way.frame{}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf)) -> t1}(start.at(g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), x, n, env, fs, kf, Ps.of.sizes(l, xs), e, eg, ev, b))

# LEMMA: a function
def fun.here(+q: Bool, +l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), Ps.of.sizes(l, xs), e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), x, n, env, fs, kf)) -> C.Here(f, Ps.append.first(xs), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  -t1 = C.Here(f, Ps.append.first(xs), 1n+Ps.Held.count(xs), e, x, n, env, fs)
  {\{Tuple: at => b2 => {\{Tuple: +ys => \{Tuple: d => \{Tuple: t => \{Tuple: ln => p => (+kd = D.Env.defs(R.Cx.env(x)); +r = D.Rho.of(ys); pushed.here(False{}, f, xs, 1n+Ps.Held.count(xs), e, x, n, env, fs, kf, ys, d, hc, t, ln, Be.fun.pos(D.Syms.den(kd, r, Ps.Syms.of(xs)), D.Rho.at(r, 0n), f, Ps.Syms.of(xs), kd, r, kf, R.Cx.at(x, n), {==}, {==}, p), b2)); \{}}; \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Cd.Val, ys2 => Be.Began(D.Fit.of{False{}, Con{0n, Ps.Held.sizes(xs)}}, Dr.Body.fun{f, Ps.Syms.of(xs)}, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), ys2)> -> t1}(Be.began.at(D.Fit.of{False{}, Con{0n, Ps.Held.sizes(xs)}}, Dr.Body.fun{f, Ps.Syms.of(xs)}, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at)); \{}} : @h3: K1.P2({D.Tpl.pos.if(Ps.of.sizes(l, xs), Ps.Way.tpl(Fl.Way.fun{q}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf)) -> t1}(start.at(g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), x, n, env, fs, kf, Ps.of.sizes(l, xs), e, eg, ev, b))

# Other blocks
# ------------

def go.end(+f: Cd.Code, +xs: List<&2, Ps.Lv>, -m: Nat, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, +d: R.is.den(x, env, ys), hc: Sh.Caught(xs, 0n), t: K1.Yes(D.Vals.fit.of(Ps.Held.sizes(xs), ys)),
  ln: {Fl.Val.length(env) == m : Nat}, b: N.Below(R.Cx.env(x), e, fs, kf),
  h: Sigma<&2, &2, Cd.Val, X => K1.P2(R.Is(D.Syms.den(D.Env.defs(R.Cx.env(x)), D.Rho.of(ys), Ps.Syms.of(xs)), X), {Te.next.State(f, X, kf) == R.Cx.at(x, n) : Cd.Step})>) -> C.Here(f, xs, m, e, x, n, env, fs):
  (+X, (a, s)) = h
  here.mk(f, xs, m, e, x, n, env, fs, X, kf, s, Be.caught.are(xs, 0n, R.Cx.env(x), env, ys, X, d, t, hc, a), ln, b)

def go.began(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n), b: N.Below(R.Cx.env(x), e, fs, kf),
  h: Sigma<&2, &2, Cd.Val, ys => Be.Began(Ps.of.sizes(l, xs), Dr.Body.go{f, Ps.Syms.of(xs), Nil{}, Ps.Held.count(xs)}, Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), ys)>) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (+ys, (+d, (t, (ln, p)))) = h
  +kd = D.Env.defs(R.Cx.env(x))
  +r = D.Rho.of(ys)
  go.end(f, xs, Ps.Held.count(xs), e, x, n, env, fs, kf, ys, d, hc, t, ln, b, Be.go.pos(D.Syms.den(kd, r, Ps.Syms.of(xs)), f, Ps.Syms.of(xs), kd, r, kf, R.Cx.at(x, n), {==}, p))

# LEMMA: a thunk
def exp.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), Ps.of.sizes(l, xs), e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), x, n, env, fs, kf)) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  {\{Tuple: at => b2 => go.began(l, f, xs, e, x, n, env, fs, kf, hc, b2, Be.began.at(Ps.of.sizes(l, xs), Dr.Body.go{f, Ps.Syms.of(xs), Nil{}, Ps.Held.count(xs)}, Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at)); \{}} : @h2: K1.P2({D.Tpl.pos.if(Ps.of.sizes(l, xs), Ps.Way.tpl(Fl.Way.exp{}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf)) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs)}(start.at(g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), x, n, env, fs, kf, Ps.of.sizes(l, xs), e, eg, ev, b))

# LEMMA: the first block of a tree side, and of a program
def run.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.run{}, f, xs), Ps.of.sizes(l, xs), e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.run{}, f, xs), x, n, env, fs, kf)) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  {\{Tuple: at => b2 => go.began(l, f, xs, e, x, n, env, fs, kf, hc, b2, Be.began.at(Ps.of.sizes(l, xs), Dr.Body.go{f, Ps.Syms.of(xs), Nil{}, Ps.Held.count(xs)}, Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at)); \{}} : @h2: K1.P2({D.Tpl.pos.if(Ps.of.sizes(l, xs), Ps.Way.tpl(Fl.Way.run{}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf)) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs)}(start.at(g, Ps.Way.tpl(Fl.Way.run{}, f, xs), x, n, env, fs, kf, Ps.of.sizes(l, xs), e, eg, ev, b))

# The calls of a def that is no function
# --------------------------------------

# the list of its arguments is nil
def none.levels() -> List<&2, Ps.Lv>:
  [Ps.Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}]

# LEMMA: the block of its calls
def none.here(+f: Cd.Code, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Dr.Def.entry(Nil{}, f), D.Fit.terms{}, e), b: N.Begins(g, Dr.Def.entry(Nil{}, f), x, n, env, fs, kf)) -> C.Here(f, none.levels(), 0n, e, x, n, env, fs):
  (_, (eg, ev)) = s
  +t2: Dr.Body = Dr.Body.go{f, [Dr.Sym.imm{Fl.Val.nil{}}], Nil{}, 0n}
  -t1 = C.Here(f, none.levels(), 0n, e, x, n, env, fs)
  {\{Tuple: at => b2 => {\{Tuple: ys => \{Tuple: _ => \{Tuple: _ => \{Tuple: ln => p => here.mk(f, none.levels(), 0n, e, x, n, env, fs, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}, kf, K1.some.inj(Cd.Step, Cd.Step.next{Cd.State{f, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}, kf}}, R.Cx.at(x, n), p), ((({==}, {==}), {==}), Unit{}), ln, b2); \{}}; \{}}; \{}}; \{}} : @h2: Sigma<&2, &2, Cd.Val, ys2 => Be.Began(D.Fit.terms{}, t2, 0n, R.Cx.env(x), env, kf, R.Cx.at(x, n), ys2)> -> t1}(Be.began.at(D.Fit.terms{}, t2, 0n, R.Cx.env(x), env, kf, R.Cx.at(x, n), at)); \{}} : @h3: K1.P2({D.Tpl.pos.if(D.Fit.terms{}, Dr.Def.entry(Nil{}, f), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf)) -> t1}(start.at(g, Dr.Def.entry(Nil{}, f), x, n, env, fs, kf, D.Fit.terms{}, e, eg, ev, b))
