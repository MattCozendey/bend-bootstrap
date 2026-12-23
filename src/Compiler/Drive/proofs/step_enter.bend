# Drive: a block starts
# =====================
#
# The program has the block of each template (run_spec.bend: Has), and the block takes as many
# values as its template says. So the program goes on with its code, and the start is right
# when K is at the place of the template.

import Base
import ../../Code/impl.bend as Cd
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

# Places
# ------

def Found(-p: Fs.Prog, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}>

def found(+p: Fs.Prog, +E: D.Env, has: S.Has(p, E), +f: Nt.Fn, +t: Dr.Tpl, h: R.True(H.Fn.in(f, S.Env.names(E), S.Prog.parts(p))), e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Found(p, f, t):
  has(f, t, K.and.i(H.Fn.in(f, S.Env.names(E), S.Prog.parts(p)), True{}, h, {==}), e)

def held.one(-x: R.Cx, -m: Nat, -w: Nat, h: R.Held(x, m, 4n, w)) -> R.Held(x, m, 5n, 1n+w):
  h

# K is at the place p, where a block of the template t starts; it held w words but for 4
def place.mk(-l: D.Fit, +t: Dr.Tpl, +x: R.Cx, -m: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +w: Nat, -p: Cd.Step, at: {R.Cx.at(x, m) == p : Cd.Step}, pos: {D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf) == Some{p} : Maybe<&2, Cd.Step>}, fit: T.Fits(t, R.Cx.env(x), env, kf, w),
  +h: R.Held(x, m, 4n, w)) -> N.Place(l, t, x, m, env, kf):
  (a, (+ys, (d, b))) = fit
  ((%Equal.sym(Cd.Step, R.Cx.at(x, m), p, at) : {D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf) == Some{_} : Maybe<&2, Cd.Step>}; pos),
    (Rk.held.le(x, m, 4n, D.Tpl.words(t, R.Cx.env(x), env, kf), w, a, h), (ys, (d, Rk.held.le(x, m, 5n, R.Gives(ys, kf), 1n+w, b, held.one(x, m, w, h))))))

def later.mk(-n: Nat, -m: Nat, -q: Nat, -r: Nat, h: R.True(Nat.is_lt(n, m))) -> R.True(N.Later(n, m, q, r)):
  %Equal.sym(Bool, Nat.is_lt(n, m), True{}, h) : R.True(Bool.or(_, Bool.and(Nat.is_eq(n, m), Nat.is_lt(r, q))))
  {==}

# K is at a block after m steps: later than n steps, or at once at the start of a turn, whose
# rank 8 is above that of each block
def Soon(-n: Nat, -m: Nat, -q: Nat) -> Data:
  N.Alt(R.True(Nat.is_lt(n, m)), R.P2({n == m : Nat}, {q == 8n : Nat}))

def way.rank(w: Fl.Way) -> W.Le(N.Way.rank(w), 4n):
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}
    case Fl.Way.fun{_}:
      {==}

def fn.rank(f: Nt.Fn) -> W.Le(N.Fn.rank(f), 2n):
  match f:
    case Nt.Fn.rt{_}:
      {==}
    case Nt.Fn.def{Nt.Side.call{}, _, 0n}:
      {==}
    case Nt.Fn.def{Nt.Side.call{}, _, 1n+_}:
      {==}
    case Nt.Fn.def{Nt.Side.value{}, _, _}:
      {==}
    case Nt.Fn.def{Nt.Side.tree{}, _, _}:
      {==}

def slow.rank(sl: Bool) -> W.Le(N.Slow.rank(sl), 1n):
  match sl:
    case True{}:
      {==}
    case False{}:
      {==}

def lt.of(a: Nat, b: Nat, h: W.Le(a, b)) -> R.True(Nat.is_lt(a, 1n+b)):
  match a b:
    case 0n _:
      {==}
    case 1n+a0 0n:
      K.ff(R.True(Nat.is_lt(1n+a0, 1n)), h)
    case 1n+a0 1n+b0:
      lt.of(a0, b0, h)

def rank.lt(+f: Nt.Fn, t: Dr.Tpl) -> R.True(Nat.is_lt(N.Rank.of(f, t), 8n)):
  match t:
    case Dr.Tpl{+w, _, _, +sl}:
      lt.of(Nat.add(N.Way.rank(w), Nat.add(N.Fn.rank(f), N.Slow.rank(sl))), 7n,
        W.le.add(N.Way.rank(w), 4n, Nat.add(N.Fn.rank(f), N.Slow.rank(sl)), 3n, way.rank(w), W.le.add(N.Fn.rank(f), 2n, N.Slow.rank(sl), 1n, fn.rank(f), slow.rank(sl))))

def or.r(a: Bool, -b: Bool, h: R.True(b)) -> R.True(Bool.or(a, b)):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def soon.if(b: Bool, +n: Nat, -m: Nat, -q: Nat, +f: Nt.Fn, +t: Dr.Tpl, h: R.Data.if(b, R.True(Nat.is_lt(n, m)), R.P2({n == m : Nat}, {q == 8n : Nat}))) -> R.True(N.Later(n, m, q, N.Rank.of(f, t))):
  match b:
    case True{}:
      later.mk(n, m, q, N.Rank.of(f, t), h)
    case False{}:
      (e, i) = h
      %e : R.True(N.Later(n, _, q, N.Rank.of(f, t)))
      %Equal.sym(Nat, q, 8n, i) : R.True(N.Later(n, n, _, N.Rank.of(f, t)))
      or.r(Nat.is_lt(n, n), Bool.and(Nat.is_eq(n, n), Nat.is_lt(N.Rank.of(f, t), 8n)), K.and.i(Nat.is_eq(n, n), Nat.is_lt(N.Rank.of(f, t), 8n), P.nat.same(n), rank.lt(f, t)))

def soon.later(+n: Nat, -m: Nat, -q: Nat, +f: Nt.Fn, +t: Dr.Tpl, h: Soon(n, m, q)) -> R.True(N.Later(n, m, q, N.Rank.of(f, t))):
  (b, k) = h
  soon.if(b, n, m, q, f, t, k)

# Blocks
# ------

def dead.same(d: Bool) -> {Nt.Bool.is_eq(d, d) == True{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def dead.not(d: Bool) -> {Nt.Bool.is_eq(Bool.not(d), d) == False{} : Bool}:
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

def way.same(w: Fl.Way) -> {Fl.Way.is_eq(w, w) == True{} : Bool}:
  match w:
    case Fl.Way.run{}:
      {==}
    case Fl.Way.exp{}:
      {==}
    case Fl.Way.frame{}:
      {==}
    case Fl.Way.fun{d}:
      dead.same(d)

# the code c of the block f starts with the values env
def start.right(+p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +t: Dr.Tpl, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -n: Nat, +m: Nat, -q: Nat, find: {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>},
  l: R.True(N.Later(n, m, q, N.Rank.of(f, t))), b: N.Begins(f, t, x, m, env, fs, kf)) -> S.Step.right(Fl.Step.next{Fl.State{c, env, fs}}, p, x, n, q):
  (m, (N.Rank.of(f, t), (l, (True{}, (f, (t, (c, (env, (fs, (kf, ({==}, (find, ({==}, b)))))))))))))

def start.if(-ok: Bool, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -n: Nat, -q: Nat, e: {ok == True{} : Bool}, h: S.Step.right(Fl.Step.next{Fl.State{c, env, fs}}, p, x, n, q)) -> S.Step.right(Fl.Step.start(ok, c, env, fs), p, x, n, q):
  %Equal.sym(Bool, ok, True{}, e) : S.Step.right(Fl.Step.start(_, c, env, fs), p, x, n, q)
  h

def takes.eq(+w: Fl.Way, -w2: Fl.Way, +a: Nat, -b: Nat, e: {w2 == w : Fl.Way}, c: {b == a : Nat}) -> {Bool.and(Fl.Way.is_eq(w2, w), Nat.is_eq(a, b)) == True{} : Bool}:
  %Equal.sym(Fl.Way, w2, w, e) : {Bool.and(Fl.Way.is_eq(_, w), Nat.is_eq(a, b)) == True{} : Bool}
  %Equal.sym(Nat, b, a, c) : {Bool.and(Fl.Way.is_eq(w, w), Nat.is_eq(a, _)) == True{} : Bool}
  K.and.i(Fl.Way.is_eq(w, w), Nat.is_eq(a, a), way.same(w), P.nat.same(a))

def enter.tpl(t: Dr.Tpl, +p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +w: Fl.Way, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -n: Nat, +m: Nat, -q: Nat, find: {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>},
  way: {R.Tpl.way(t) == w : Fl.Way}, count: {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, l: R.True(N.Later(n, m, q, N.Rank.of(f, t))), b: N.Begins(f, t, x, m, env, fs, kf)) -> S.Step.right(Fl.Step.enter(Some{Dr.Tpl.block(t, f, c)}, w, env, fs), p, x, n, q):
  match t:
    case Dr.Tpl{+w2, +b2, +t2, +sl}:
      start.if(Bool.and(Fl.Way.is_eq(w2, w), Nat.is_eq(Dr.Tab.vals(t2), Fl.Val.length(env))), p, x, c, env, fs, n, q, takes.eq(w, w2, Dr.Tab.vals(t2), Fl.Val.length(env), way, count),
        start.right(p, x, f, Dr.Tpl{w2, b2, t2, sl}, c, env, fs, kf, n, m, q, find, l, b))

# the block f, of the template t, gets the values env in its way w
def enter.right(+p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +t: Dr.Tpl, +w: Fl.Way, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -n: Nat, +m: Nat, -q: Nat, h: Found(p, f, t),
  way: {R.Tpl.way(t) == w : Fl.Way}, count: {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, l: R.True(N.Later(n, m, q, N.Rank.of(f, t))), b: N.Begins(f, t, x, m, env, fs, kf)) -> S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), w, env, fs), p, x, n, q):
  (+c, find0) = h
  +find = {find0 : {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}}
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fs.Prog.blocks(p), f), Some{Dr.Tpl.block(t, f, c)}, find) : S.Step.right(Fl.Step.enter(_, w, env, fs), p, x, n, q)
  enter.tpl(t, p, x, f, w, c, env, fs, kf, n, m, q, find, way, count, l, b)
