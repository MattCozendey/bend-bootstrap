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
import ../../Drive/proofs/tab_kit.bend as B
import ../../Drive/proofs/tab_nat.bend as W
import ./specs.bend as Ps
import ./run_kind.bend as K
import ./run_env.bend as Re
import ./run_code.bend as C
import ./run_shapes.bend as Sh
import ./run_begin.bend as Be

# What E says of a block
# ----------------------

# the block g gets the values ns that it captured, and a list if l; it ends with a list if e
def Said(-E: D.Env, -g: Nt.Fn, -t: Dr.Tpl, -l: D.Fit, -e: Bool) -> Data:
  R.P3({D.Spec.at(E, g) == Some{t} : Maybe<&2, Dr.Tpl>}, {D.Fn.gets(E, g) == l : D.Fit}, {N.Fn.gives(E, g) == e : Bool})

# K is at the place that l and t say, and the frames take what the block ends with
def start.at(-g: Nt.Fn, -t: Dr.Tpl, +x: R.Cx, -n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -l: D.Fit, -e: Bool, eg: {D.Fn.gets(R.Cx.env(x), g) == l : D.Fit}, ev: {N.Fn.gives(R.Cx.env(x), g) == e : Bool},
  b: N.Begins(g, t, x, n, env, fs, kf)) -> R.P2({D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf)):
  (_, (bl, ((at, _), _))) = b
  ((%eg : {D.Tpl.pos.if(_, t, R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}; at), (%ev : N.Below(R.Cx.env(x), _, fs, kf); bl))

def here.mk(-f: Cd.Code, -ls: List<&2, Ps.Lv>, -m: Nat, -e: Bool, +x: R.Cx, +n: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +X: Cd.Val, +kf: List<&2, Cd.Frame>, s: {Cd.Step.next{Cd.State{f, X, kf}} == R.Cx.at(x, n) : Cd.Step},
  a: Re.Lvs.are(ls, R.Cx.env(x), env, X), l: {Fl.Val.length(env) == m : Nat}, b: N.Below(R.Cx.env(x), e, fs, kf)) -> C.Here(f, ls, m, e, x, n, env, fs):
  (n, (X, (kf, (W.le.refl(n), (Equal.sym(Cd.Step, Cd.Step.next{Cd.State{f, X, kf}}, R.Cx.at(x, n), s), (a, (l, b)))))))

# Frames and functions
# --------------------

def first.is(l: Bool, +E: D.Env, +env: Fl.Val, +ys: Cd.Val, +y: Cd.Val, d: R.Is(D.Val.den(E, env), ys), a: R.Is(D.Rho.at(D.Rho.of(ys), 0n), y), t: R.True(D.Val.fits(D.Fit.sort(l), y))) -> Re.Lv.is(Ps.Lv.first(l), E, env, y):
  match l:
    case True{}:
      (Be.den.at(ys, env, 0n, E, y, d, a), t)
    case False{}:
      (Be.den.at(ys, env, 0n, E, y, d, a), t)

# the values X that the block captured, then the one that it waited for, y
def pushed.are(+l: Bool, +xs: List<&2, Ps.Lv>, +E: D.Env, +env: Fl.Val, +ys: Cd.Val, +X: Cd.Val, +y: Cd.Val, +d: R.Is(D.Val.den(E, env), ys), hc: Sh.Caught(xs, 1n), a: R.Is(D.Syms.den(D.Env.defs(E), D.Rho.of(ys), Ps.Syms.of(xs)), X), +c: R.Is(D.Rho.at(D.Rho.of(ys), 0n), y),
  h: R.P2(R.True(D.Val.fits(D.Fit.sort(l), y)), R.True(D.Vals.fit.of(Ps.Held.sizes(xs), Be.drop(1n, ys))))) -> Re.Lvs.are(Ps.Lvs.append(xs, [Ps.Lv.first(l)]), E, env, Cd.Val.snoc(X, y)):
  (t, g) = h
  Be.snoc.are(xs, Ps.Lv.first(l), E, env, X, y, Be.caught.are(xs, 1n, E, env, ys, X, d, g, hc, a), first.is(l, E, env, ys, y, d, c, t))

def pushed.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -m: Nat, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, +d: R.Is(D.Val.den(R.Cx.env(x), env), ys), hc: Sh.Caught(xs, 1n),
  t: R.True(D.Vals.fit.of(Con{D.Fit.sort(l), Ps.Held.sizes(xs)}, ys)), ln: {Fl.Val.length(env) == m : Nat}, h: Be.Pushed(f, Ps.Syms.of(xs), D.Env.defs(R.Cx.env(x)), D.Rho.of(ys), kf, R.Cx.at(x, n)), b: N.Below(R.Cx.env(x), e, fs, kf)) ->
  C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), m, e, x, n, env, fs):
  (+X, (+y, (a, (+c, s)))) = h
  +E = R.Cx.env(x)
  here.mk(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), m, e, x, n, env, fs, Cd.Val.snoc(X, y), kf, s,
    pushed.are(l, xs, E, env, ys, X, y, d, hc, a, c, Be.loc.step(D.Fit.sort(l), Ps.Held.sizes(xs), 0n, 0n, ys, y, {==}, c, Be.fit.first(ys, D.Fit.sort(l), Ps.Held.sizes(xs), t))), ln, b)

def frame.began(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n), b: N.Below(R.Cx.env(x), e, fs, kf),
  h: Sigma<&2, &2, Cd.Val, ys => Be.Began(D.Fit.of{False{}, Con{D.Fit.sort(l), Ps.Held.sizes(xs)}}, Dr.Body.frs{[Dr.Fr{f, Ps.Syms.of(xs), Dr.Mark.one{}}]}, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), ys)>) ->
  C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (+ys, (+d, (t, (ln, p)))) = h
  +kd = D.Env.defs(R.Cx.env(x))
  +r = D.Rho.of(ys)
  pushed.here(l, f, xs, 1n+Ps.Held.count(xs), e, x, n, env, fs, kf, ys, d, hc, t, ln, Be.frame.pos(D.Syms.den(kd, r, Ps.Syms.of(xs)), D.Rho.at(r, 0n), f, Ps.Syms.of(xs), kd, r, kf, R.Cx.at(x, n), {==}, {==}, p), b)

def fun.began(+f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n), b: N.Below(R.Cx.env(x), e, fs, kf),
  h: Sigma<&2, &2, Cd.Val, ys => Be.Began(D.Fit.of{False{}, Con{0n, Ps.Held.sizes(xs)}}, Dr.Body.fun{f, Ps.Syms.of(xs)}, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), ys)>) ->
  C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (+ys, (+d, (t, (ln, p)))) = h
  +kd = D.Env.defs(R.Cx.env(x))
  +r = D.Rho.of(ys)
  pushed.here(False{}, f, xs, 1n+Ps.Held.count(xs), e, x, n, env, fs, kf, ys, d, hc, t, ln, Be.fun.pos(D.Syms.den(kd, r, Ps.Syms.of(xs)), D.Rho.at(r, 0n), f, Ps.Syms.of(xs), kd, r, kf, R.Cx.at(x, n), {==}, {==}, p), b)

def frame.to(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n),
  h: R.P2({D.Tpl.pos.if(D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Way.tpl(Fl.Way.frame{}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf))) -> C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (at, b) = h
  frame.began(l, f, xs, e, x, n, env, fs, kf, hc, b, Be.began.at(D.Fit.of{False{}, Con{D.Fit.sort(l), Ps.Held.sizes(xs)}}, Dr.Body.frs{[Dr.Fr{f, Ps.Syms.of(xs), Dr.Mark.one{}}]}, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at))

# LEMMA: a frame, which waits for a list (l) or a term
def frame.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), x, n, env, fs, kf)) -> C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(l)]), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  frame.to(l, f, xs, e, x, n, env, fs, kf, hc, start.at(g, Ps.Way.tpl(Fl.Way.frame{}, f, xs), x, n, env, fs, kf, D.Fit.of{l, Ps.Held.sizes(xs)}, e, eg, ev, b))

def fun.to(+q: Bool, +l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n),
  h: R.P2({D.Tpl.pos.if(D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf))) -> C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (at, b) = h
  fun.began(f, xs, e, x, n, env, fs, kf, hc, b, Be.began.at(D.Fit.of{False{}, Con{0n, Ps.Held.sizes(xs)}}, Dr.Body.fun{f, Ps.Syms.of(xs)}, 1n+Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at))

# LEMMA: a function
def fun.here(+q: Bool, +l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 1n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), x, n, env, fs, kf)) -> C.Here(f, Ps.Lvs.append(xs, [Ps.Lv.first(False{})]), 1n+Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  fun.to(q, l, f, xs, e, x, n, env, fs, kf, hc, start.at(g, Ps.Way.tpl(Fl.Way.fun{q}, f, xs), x, n, env, fs, kf, D.Fit.of{l, Ps.Held.sizes(xs)}, e, eg, ev, b))

# Other blocks
# ------------

def go.end(+f: Cd.Code, +xs: List<&2, Ps.Lv>, -m: Nat, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +ys: Cd.Val, +d: R.Is(D.Val.den(R.Cx.env(x), env), ys), hc: Sh.Caught(xs, 0n), t: R.True(D.Vals.fit.of(Ps.Held.sizes(xs), ys)),
  ln: {Fl.Val.length(env) == m : Nat}, b: N.Below(R.Cx.env(x), e, fs, kf),
  h: Sigma<&2, &2, Cd.Val, X => R.P2(R.Is(D.Syms.den(D.Env.defs(R.Cx.env(x)), D.Rho.of(ys), Ps.Syms.of(xs)), X), {Cd.Step.next{Cd.State{f, X, kf}} == R.Cx.at(x, n) : Cd.Step})>) -> C.Here(f, xs, m, e, x, n, env, fs):
  (+X, (a, s)) = h
  here.mk(f, xs, m, e, x, n, env, fs, X, kf, s, Be.caught.are(xs, 0n, R.Cx.env(x), env, ys, X, d, t, hc, a), ln, b)

def go.began(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n), b: N.Below(R.Cx.env(x), e, fs, kf),
  h: Sigma<&2, &2, Cd.Val, ys => Be.Began(D.Fit.of{l, Ps.Held.sizes(xs)}, Dr.Body.go{f, Ps.Syms.of(xs), Nil{}, Ps.Held.count(xs)}, Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), ys)>) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (+ys, (+d, (t, (ln, p)))) = h
  +kd = D.Env.defs(R.Cx.env(x))
  +r = D.Rho.of(ys)
  go.end(f, xs, Ps.Held.count(xs), e, x, n, env, fs, kf, ys, d, hc, t, ln, b, Be.go.pos(D.Syms.den(kd, r, Ps.Syms.of(xs)), f, Ps.Syms.of(xs), kd, r, kf, R.Cx.at(x, n), {==}, p))

def exp.to(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n),
  h: R.P2({D.Tpl.pos.if(D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Way.tpl(Fl.Way.exp{}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf))) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (at, b) = h
  go.began(l, f, xs, e, x, n, env, fs, kf, hc, b, Be.began.at(D.Fit.of{l, Ps.Held.sizes(xs)}, Dr.Body.go{f, Ps.Syms.of(xs), Nil{}, Ps.Held.count(xs)}, Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at))

# LEMMA: a thunk
def exp.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), x, n, env, fs, kf)) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  exp.to(l, f, xs, e, x, n, env, fs, kf, hc, start.at(g, Ps.Way.tpl(Fl.Way.exp{}, f, xs), x, n, env, fs, kf, D.Fit.of{l, Ps.Held.sizes(xs)}, e, eg, ev, b))

def run.to(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n),
  h: R.P2({D.Tpl.pos.if(D.Fit.of{l, Ps.Held.sizes(xs)}, Ps.Way.tpl(Fl.Way.run{}, f, xs), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf))) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (at, b) = h
  go.began(l, f, xs, e, x, n, env, fs, kf, hc, b, Be.began.at(D.Fit.of{l, Ps.Held.sizes(xs)}, Dr.Body.go{f, Ps.Syms.of(xs), Nil{}, Ps.Held.count(xs)}, Ps.Held.count(xs), R.Cx.env(x), env, kf, R.Cx.at(x, n), at))

# LEMMA: the first block of a tree side, and of a program
def run.here(+l: Bool, +f: Cd.Code, +xs: List<&2, Ps.Lv>, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, hc: Sh.Caught(xs, 0n), +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Ps.Way.tpl(Fl.Way.run{}, f, xs), D.Fit.of{l, Ps.Held.sizes(xs)}, e), b: N.Begins(g, Ps.Way.tpl(Fl.Way.run{}, f, xs), x, n, env, fs, kf)) -> C.Here(f, xs, Ps.Held.count(xs), e, x, n, env, fs):
  (_, (eg, ev)) = s
  run.to(l, f, xs, e, x, n, env, fs, kf, hc, start.at(g, Ps.Way.tpl(Fl.Way.run{}, f, xs), x, n, env, fs, kf, D.Fit.of{l, Ps.Held.sizes(xs)}, e, eg, ev, b))

# The calls of a def that is no function
# --------------------------------------

# the list of its arguments is nil
def none.levels() -> List<&2, Ps.Lv>:
  [Ps.Lv.list{Fl.Atom.imm{Fl.Val.nil{}}, 0n}]

def none.end(+f: Cd.Code, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, b: N.Below(R.Cx.env(x), e, fs, kf),
  h: Sigma<&2, &2, Cd.Val, ys => Be.Began(D.Fit.terms{}, Dr.Body.go{f, [Dr.Sym.imm{Fl.Val.nil{}}], Nil{}, 0n}, 0n, R.Cx.env(x), env, kf, R.Cx.at(x, n), ys)>) -> C.Here(f, none.levels(), 0n, e, x, n, env, fs):
  (+ys, (_, (_, (ln, p)))) = h
  here.mk(f, none.levels(), 0n, e, x, n, env, fs, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}, kf, B.some.inj(Cd.Step, Cd.Step.next{Cd.State{f, Cd.Val.con{Cd.Val.nil{}, Cd.Val.nil{}}, kf}}, R.Cx.at(x, n), p), ((({==}, {==}), {==}), Unit{}), ln, b)

def none.to(+f: Cd.Code, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>,
  h: R.P2({D.Tpl.pos.if(D.Fit.terms{}, Dr.Def.entry(Nil{}, f), R.Cx.env(x), env, kf) == Some{R.Cx.at(x, n)} : Maybe<&2, Cd.Step>}, N.Below(R.Cx.env(x), e, fs, kf))) -> C.Here(f, none.levels(), 0n, e, x, n, env, fs):
  (at, b) = h
  none.end(f, e, x, n, env, fs, kf, b, Be.began.at(D.Fit.terms{}, Dr.Body.go{f, [Dr.Sym.imm{Fl.Val.nil{}}], Nil{}, 0n}, 0n, R.Cx.env(x), env, kf, R.Cx.at(x, n), at))

# LEMMA: the block of its calls
def none.here(+f: Cd.Code, -e: Bool, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, +g: Nt.Fn,
  s: Said(R.Cx.env(x), g, Dr.Def.entry(Nil{}, f), D.Fit.terms{}, e), b: N.Begins(g, Dr.Def.entry(Nil{}, f), x, n, env, fs, kf)) -> C.Here(f, none.levels(), 0n, e, x, n, env, fs):
  (_, (eg, ev)) = s
  none.to(f, e, x, n, env, fs, kf, start.at(g, Dr.Def.entry(Nil{}, f), x, n, env, fs, kf, D.Fit.terms{}, e, eg, ev, b))
