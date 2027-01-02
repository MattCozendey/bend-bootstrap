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
import ./tab_nat.bend as W
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./prog_homes.bend as H
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/bools.bend as Bo
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/shared.bend as Sd
import ../../Select/proofs/terms.bend as Te

# Places
# ------

def Found(-p: Fs.Prog, -f: Nt.Fn, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}>

def found(+p: Fs.Prog, +E: D.Env, has: S.Has(p, E), +f: Nt.Fn, +t: Dr.Tpl, h: K1.Yes(H.Fn.in(f, S.Env.names(E), S.Prog.parts(p))), e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>}) -> Found(p, f, t):
  has(f, t, K1.and.i(H.Fn.in(f, S.Env.names(E), S.Prog.parts(p)), True{}, h, {==}), e)

# K is at the place p, where a block of the template t starts; it held w words but for 4
def place.mk(-l: D.Fit, +t: Dr.Tpl, +x: R.Cx, -m: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, +w: Nat, -p: Cd.Step, at: {R.Cx.at(x, m) == p : Cd.Step}, pos: {D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf) == Some{p} : Maybe<&2, Cd.Step>}, fit: T.Fits(t, R.Cx.env(x), env, kf, w),
  +h: R.Held(x, m, 4n, w)) -> N.Place(l, t, x, m, env, kf):
  (a, (+ys, (d, b))) = fit
  ((%Equal.sym(Cd.Step, R.Cx.at(x, m), p, at) : {D.Tpl.pos.if(l, t, R.Cx.env(x), env, kf) == Some{_} : Maybe<&2, Cd.Step>}; pos),
    (Rk.held.le(x, m, 4n, D.Tpl.words(t, R.Cx.env(x), env, kf), w, a, h), (ys, (d, Rk.held.le(x, m, 5n, R.Gives(ys, kf), 1n+w, b, h)))))

# K is at a block after m steps: later than n steps, or at once at the start of a turn, whose
# rank 8 is above that of each block
def Soon(-n: Nat, -m: Nat, -q: Nat) -> Data:
  K1.Alt(K1.Yes(Nat.is_lt(n, m)), K1.P2({n == m : Nat}, {q == 8n : Nat}))

def soon.later(+n: Nat, -m: Nat, -q: Nat, +f: Nt.Fn, +t: Dr.Tpl, h: Soon(n, m, q)) -> K1.Yes(N.Later(n, m, q, N.Rank.of(f, t))):
  (b, k) = h
  match b:
    case True{}:
      Bo.or.l(Cmp.is_lt(Nat.cmp(n, m)), Bool.and(Cmp.is_eq(Nat.cmp(n, m)), Cmp.is_lt(Nat.cmp(N.Rank.of(f, t), q))), k)
    case False{}:
      (e, i) = k
      %e : K1.Yes(N.Later(n, _, q, N.Rank.of(f, t)))
      %Equal.sym(Nat, q, 8n, i) : K1.Yes(N.Later(n, n, _, N.Rank.of(f, t)))
      By.bool(Nat.is_lt(n, n), a => K1.Yes(Bool.or(a, Bool.and(Nat.is_eq(n, n), Nat.is_lt(N.Rank.of(f, t), 8n)))), {==}, K1.and.i(Nat.is_eq(n, n), Nat.is_lt(N.Rank.of(f, t), 8n), K1.eq.refl(n), {\{Dr.Tpl: +w => _ => _ => +sl => K1.le.lt(Nat.add(N.Way.rank(w), Nat.add(N.Fn.rank(f), N.Slow.rank(sl))), 1n+7n, L.le.sum(N.Way.rank(w), 4n, Nat.add(N.Fn.rank(f), N.Slow.rank(sl)), 3n, {\{Fl.Way.run: {==}; \{Fl.Way.exp: {==}; \{Fl.Way.frame: {==}; \{Fl.Way.fun: _ => {==}; \{}}}}} : @w2: Fl.Way -> W.Le(N.Way.rank(w2), 4n)}(w), L.le.sum(N.Fn.rank(f), 2n, N.Slow.rank(sl), 1n, {\{Nt.Fn.rt: _ => {==}; \{Nt.Fn.def: \{Nt.Side.call: _ => \{Zero: {==}; \{Succ: _ => {==}; \{}}}; \{Nt.Side.value: _ => _ => {==}; \{Nt.Side.tree: _ => _ => {==}; \{}}}}; \{}}} : @f2: Nt.Fn -> W.Le(N.Fn.rank(f2), 2n)}(f), By.bool(sl, sl2 => W.Le(N.Slow.rank(sl2), 1n), {==}, {==})))); \{}} : @t2: Dr.Tpl -> K1.Yes(Nat.is_lt(N.Rank.of(f, t2), 8n))}(t)))

# Blocks
# ------

def dead.not(d: Bool) -> K1.No(Sd.Bool.is_eq(Bool.not(d), d)):
  match d:
    case True{}:
      {==}
    case False{}:
      {==}

# the code c of the block f starts with the values env
def start.right(+p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +t: Dr.Tpl, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -n: Nat, +m: Nat, -q: Nat, find: {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>},
  l: K1.Yes(N.Later(n, m, q, N.Rank.of(f, t))), b: N.Begins(f, t, x, m, env, fs, kf)) -> S.Step.right(Te.next.State2(c, env, fs), p, x, n, q):
  (m, (N.Rank.of(f, t), (l, (True{}, (f, (t, (c, (env, (fs, (kf, ({==}, (find, ({==}, b)))))))))))))

def start.if(-ok: Bool, +p: Fs.Prog, +x: R.Cx, +c: Fl.Code, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -n: Nat, -q: Nat, e: K1.Yes(ok), h: S.Step.right(Te.next.State2(c, env, fs), p, x, n, q)) -> S.Step.right(Fl.Step.start(ok, c, env, fs), p, x, n, q):
  %Equal.sym(Bool, ok, True{}, e) : S.Step.right(Fl.Step.start(_, c, env, fs), p, x, n, q)
  h

# the block f, of the template t, gets the values env in its way w
def enter.right(+p: Fs.Prog, +x: R.Cx, +f: Nt.Fn, +t: Dr.Tpl, +w: Fl.Way, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, -n: Nat, +m: Nat, -q: Nat, h: Found(p, f, t),
  way: {R.Tpl.way(t) == w : Fl.Way}, count: {Fl.Val.length(env) == Dr.Tpl.count(t) : Nat}, l: K1.Yes(N.Later(n, m, q, N.Rank.of(f, t))), b: N.Begins(f, t, x, m, env, fs, kf)) -> S.Step.right(Fl.Step.enter(Fl.Block.find(Fs.Prog.blocks(p), f), w, env, fs), p, x, n, q):
  (+c, find0) = h
  -t1 = Fl.Block.find(Fs.Prog.blocks(p), f)
  +find = {find0 : {t1 == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}}
  %Equal.sym(Maybe<&2, Fl.Block>, t1, Some{Dr.Tpl.block(t, f, c)}, find) : S.Step.right(Fl.Step.enter(_, w, env, fs), p, x, n, q)
  {\{Dr.Tpl: +w2 => b2 => +t2 => sl => find2 => way2 => count2 => l2 => b3 => (-t4 = Nat.is_eq(Dr.Tab.vals(t2), Fl.Val.length(env)); start.if(Bool.and(Fl.Way.is_eq(w2, w), t4), p, x, c, env, fs, n, q, (%Equal.sym(Fl.Way, w2, w, way2) : K1.Yes(Bool.and(Fl.Way.is_eq(_, w), t4)); %Equal.sym(Nat, Fl.Val.length(env), Dr.Tab.vals(t2), count2) : K1.Yes(Bool.and(Fl.Way.is_eq(w, w), Nat.is_eq(Dr.Tab.vals(t2), _))); K1.and.i(Fl.Way.is_eq(w, w), Nat.is_eq(Dr.Tab.vals(t2), Dr.Tab.vals(t2)), {\{Fl.Way.run: {==}; \{Fl.Way.exp: {==}; \{Fl.Way.frame: {==}; \{Fl.Way.fun: d => Bo.eq.same(d); \{}}}}} : @w3: Fl.Way -> K1.Yes(Fl.Way.is_eq(w3, w3))}(w), K1.eq.refl(Dr.Tab.vals(t2)))), start.right(p, x, f, Dr.Tpl{w2, b2, t2, sl}, c, env, fs, kf, n, m, q, find2, l2, b3))); \{}} : @t3: Dr.Tpl -> @find2: {t1 == Some{Dr.Tpl.block(t3, f, c)} : Maybe<&2, Fl.Block>} -> @way2: {R.Tpl.way(t3) == w : Fl.Way} -> @count2: {Fl.Val.length(env) == Dr.Tpl.count(t3) : Nat} -> @l2: K1.Yes(N.Later(n, m, q, N.Rank.of(f, t3))) -> @b3: N.Begins(f, t3, x, m, env, fs, kf) -> S.Step.right(Fl.Step.enter(Some{Dr.Tpl.block(t3, f, c)}, w, env, fs), p, x, n, q)}(t, find, way, count, l, b)
