# Drive: from one right step to the end of a turn
# ===============================================
#
# Each block comes to the next one (block.next). Here is the whole run of a turn. What the
# program ends with, K ends with, and on the way it holds at most 8 words more; and when K
# ends, so does the program. That p is the program of a book and E has its templates
# (Whole) is data, so a proof can use it at every step.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./act_spec.bend as A
import ./tab_kit.bend as K
import ./tab_nat.bend as T
import ./run.bend as N
import ./run_kit.bend as Rk
import ./run_spec.bend as S
import ./run_book.bend as B
import ./run_steps.bend as M
import ./run_pos.bend as Ps
import ./run_sane.bend as Sn
import ./prog_within.bend as W
import ./step_end.bend as Se
import ./step_next.bend as Sx
import ./run_prog_block.bend as Pb

# The program of a book
# ---------------------

# p is the program of a book with some homes, and E has the templates of its blocks
def Whole(~limits: Cfg.Limits, -p: Fs.Prog, -E: D.Env) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, List<&2, Bk.Def>, ds => Sigma<&2, &2, List<&2, Nt.Home>, hs =>
    R.P3({p == Bp.Book.prog(~limits, n, ds, hs) : Fs.Prog}, {E == B.Book.env(~limits, n, ds, hs) : D.Env}, Bp.Homes.are_ok(~limits, n, ds, hs))>>>

def whole.closed(~limits: Cfg.Limits, +p: Fs.Prog, +E: D.Env, w: Whole(~limits, p, E)) -> R.True(Bp.Prog.is_closed(p, S.Env.names(E))):
  (+n, (+ds, (+hs, (ep, (ee, ok))))) = w
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(~limits, n, ds, hs), ep) : R.True(Bp.Prog.is_closed(_, S.Env.names(E)))
  %Equal.sym(D.Env, E, B.Book.env(~limits, n, ds, hs), ee) : R.True(Bp.Prog.is_closed(Bp.Book.prog(~limits, n, ds, hs), S.Env.names(_)))
  K.and.r(Bp.Homes.are_once(hs), Bp.Prog.is_closed(Bp.Book.prog(~limits, n, ds, hs), Bd.Defs.of(ds)), ok)

def whole.has(~limits: Cfg.Limits, +p: Fs.Prog, +E: D.Env, w: Whole(~limits, p, E)) -> S.Has(p, E):
  (+n, (+ds, (+hs, (ep, (ee, ok))))) = w
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(~limits, n, ds, hs), ep) : S.Has(_, E)
  %Equal.sym(D.Env, E, B.Book.env(~limits, n, ds, hs), ee) : S.Has(Bp.Book.prog(~limits, n, ds, hs), _)
  B.book.has(~limits, n, ds, hs, ok)

def Blocky(-p: Fs.Prog, -E: D.Env) -> Type:
  @+f: Nt.Fn -> @+t: Dr.Tpl -> @+c: Fl.Code -> @h: {Fl.Block.find(Fs.Prog.blocks(p), f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>} -> @e: {D.Spec.at(E, f) == Some{t} : Maybe<&2, Dr.Tpl>} ->
    N.Block.right(p, E, f, t, c)

def whole.blocks(~limits: Cfg.Limits, +p: Fs.Prog, +E: D.Env, w: Whole(~limits, p, E)) -> Blocky(p, E):
  (+n, (+ds, (+hs, (ep, (ee, ok0))))) = w
  +ok = {ok0 : Bp.Homes.are_ok(~limits, n, ds, hs)}
  %Equal.sym(Fs.Prog, p, Bp.Book.prog(~limits, n, ds, hs), ep) : Blocky(_, E)
  %Equal.sym(D.Env, E, B.Book.env(~limits, n, ds, hs), ee) : Blocky(Bp.Book.prog(~limits, n, ds, hs), _)
  f => t => c => h => e => B.book.block(~limits, n, ds, hs, ok, f, t, c, h, e)

# Homes
# -----

# the step r names only what the program has
def In(r: Fl.Step, -E: D.Env, -p: Fs.Prog) -> Data:
  match r:
    case Fl.Step.next{t}:
      S.Within(t, S.Env.names(E), p)
    case Fl.Step.done{v}:
      R.True(Bp.Homes.within(Bp.Val.homes(v, Nil{}), S.Env.names(E), S.Prog.parts(p)))
    case _:
      Unit

def in.of(r: Fl.Step, +p: Fs.Prog, +E: D.Env, closed: R.True(Bp.Prog.is_closed(p, S.Env.names(E))), +s: Fl.State, h: S.Within(s, S.Env.names(E), p), e: {Fl.State.step(Fs.Prog.blocks(p), s) == r : Fl.Step}) -> In(r, E, p):
  match r:
    case Fl.Step.next{+t}:
      %e : S.Step.within(_, S.Env.names(E), p)
      S.step.within(p, S.Env.names(E), closed, s, h)
    case Fl.Step.done{+v}:
      W.done.within(p, S.Env.names(E), closed, s, h, v, e)
    case Fl.Step.stuck{}:
      Unit{}
    case Fl.Step.wrong{}:
      Unit{}

def in.step(~limits: Cfg.Limits, +p: Fs.Prog, +E: D.Env, w: Whole(~limits, p, E), +s: Fl.State, h: S.Within(s, S.Env.names(E), p)) -> In(Fl.State.step(Fs.Prog.blocks(p), s), E, p):
  in.of(Fl.State.step(Fs.Prog.blocks(p), s), p, E, whole.closed(~limits, p, E, w), s, h, {==})

def in.run(~limits: Cfg.Limits, j: Nat, r: Fl.Step, +p: Fs.Prog, +E: D.Env, +w: Whole(~limits, p, E), h: In(r, E, p)) -> In(Fl.State.run(j, Fs.Prog.blocks(p), r), E, p):
  match j r:
    case 0n _:
      h
    case 1n+i Fl.Step.next{+s}:
      in.run(~limits, i, Fl.State.step(Fs.Prog.blocks(p), s), p, E, w, in.step(~limits, p, E, w, s, h))
    case 1n+_ Fl.Step.done{_}:
      h
    case 1n+_ Fl.Step.stuck{}:
      h
    case 1n+_ Fl.Step.wrong{}:
      h

# Places
# ------

# the state s is the start of a block of the rank q, or a value that runs, and K is there
# after n steps
def Here(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat) -> Data:
  N.Alt(S.Starts.at(s, p, x, n, q), S.Evals.at(s, x, n))

# the same after m steps, later than a block of the rank q that started after n steps
def Found(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat) -> Data:
  Sigma<&2, &2, Nat, m => Sigma<&2, &2, Nat, r => R.P3(M.On(n, m, q, r), T.Le(r, 8n), Here(s, p, x, m, r))>>

def starts.rank(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -m: Nat, +r: Nat, h: S.Starts.at(s, p, x, m, r)) -> T.Le(r, 8n):
  (+f, (+t, (c, (env, (fs, (kf, (_, (_, (e, _))))))))) = h
  %Equal.sym(Nat, r, N.Rank.of(f, t), e) : T.Le(_, 8n)
  M.rank.le(f, t)

# a value that runs can have the rank 0
def found.side(b: Bool, -s: Fl.State, -p: Fs.Prog, -x: R.Cx, +n: Nat, +q: Nat, +m: Nat, +r: Nat, o: M.On(n, m, q, r), k: R.Data.if(b, S.Starts.at(s, p, x, m, r), S.Evals.at(s, x, m))) -> Found(s, p, x, n, q):
  match b:
    case True{}:
      +h = {k : S.Starts.at(s, p, x, m, r)}
      (m, (r, (o, (starts.rank(s, p, x, m, r, h), (True{}, h)))))
    case False{}:
      (m, (0n, (M.on.zero(n, m, q, r, o), (T.le.zero(8n), (False{}, k)))))

def found.of(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, +n: Nat, +q: Nat, h: S.Step.right(Fl.Step.next{s}, p, x, n, q)) -> Found(s, p, x, n, q):
  (+m, (+r, (l, (b, k)))) = h
  found.side(b, s, p, x, n, q, m, r, M.on.of(n, m, q, r, l), k)

# From place to place
# -------------------

# a step that is right after a block of the rank 0 is right after one of any rank
def right.more(r: Fl.Step, -p: Fs.Prog, -x: R.Cx, +n: Nat, +q: Nat, h: S.Step.right(r, p, x, n, 0n)) -> S.Step.right(r, p, x, n, q):
  match r:
    case Fl.Step.next{_}:
      (+m, (+t, (l, k))) = h
      (m, (t, (M.later.more(n, m, q, t, l), k)))
    case Fl.Step.done{_}:
      h
    case Fl.Step.stuck{}:
      h
    case Fl.Step.wrong{}:
      h

def begins.spec(-f: Nt.Fn, -t: Dr.Tpl, -x: R.Cx, -n: Nat, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -kf: List<&2, Cd.Frame>, h: N.Begins(f, t, x, n, env, fs, kf)) -> {D.Spec.at(R.Cx.env(x), f) == Some{t} : Maybe<&2, Dr.Tpl>}:
  (e, _) = h
  e

def goes.start(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +s: Fl.State, +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +n: Nat, +q: Nat, h: S.Starts.at(s, p, x, n, q)) -> S.Reaches(p, x, n, q, s):
  (+f, (+t, (+c, (+env, (+fs, (+kf, (+es, (eb, (eq, beg0))))))))) = h
  +beg = {beg0 : N.Begins(f, t, x, n, env, fs, kf)}
  %Equal.sym(Nat, q, N.Rank.of(f, t), eq) : S.Reaches(p, x, n, _, s)
  %Equal.sym(Fl.State, s, Fl.State{c, env, fs}, es) : S.Reaches(p, x, n, N.Rank.of(f, t), _)
  S.block.next(p, x, whole.closed(~limits, p, R.Cx.env(x), w), whole.has(~limits, p, R.Cx.env(x), w), real, f, t, c, whole.blocks(~limits, p, R.Cx.env(x), w, f, t, c, eb, begins.spec(f, t, x, n, env, fs, kf, beg)), n, env, fs, kf, beg,
    (%es : S.Within(_, S.Env.names(R.Cx.env(x)), p); i))

def goes.value(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), real: N.Real(x), +s: Fl.State, i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +n: Nat, +q: Nat, +h: S.Evals.at(s, x, n)) -> S.Reaches(p, x, n, q, s):
  (0n, (Fl.State.step(Fs.Prog.blocks(p), s), ({==}, (Rk.ever.max(x, Fs.State.words(s), 0n, B.evals.words(x, s, n, h), Rk.ever.zero(x)),
    right.more(Fl.State.step(Fs.Prog.blocks(p), s), p, x, n, q, S.eval.step(p, x, whole.has(~limits, p, R.Cx.env(x), w), real, s, i, n, h))))))

def goes.side(~limits: Cfg.Limits, b: Bool, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +s: Fl.State, +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +n: Nat, +q: Nat, h: R.Data.if(b, S.Starts.at(s, p, x, n, q), S.Evals.at(s, x, n))) -> S.Reaches(p, x, n, q, s):
  match b:
    case True{}:
      goes.start(~limits, p, x, w, real, s, i, n, q, h)
    case False{}:
      goes.value(~limits, p, x, w, real, s, i, n, q, h)

# from each place the program goes on to the next one
def here.goes(~limits: Cfg.Limits, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +s: Fl.State, +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +n: Nat, +q: Nat, h: Here(s, p, x, n, q)) -> S.Reaches(p, x, n, q, s):
  (b, k) = h
  goes.side(~limits, b, p, x, w, real, s, i, n, q, k)

# Any number of steps
# -------------------

# j steps after the step r the program is at a step that is right. On the way it holds at
# most 8 words more than K did
def Soon(-j: Nat, -r: Fl.Step, -p: Fs.Prog, -x: R.Cx) -> Data:
  Sigma<&2, &2, Nat, n => Sigma<&2, &2, Nat, q => R.P2(R.Ever(x, Fs.Run.words(j, Fs.Prog.blocks(p), r)), S.Step.right(Fl.State.run(j, Fs.Prog.blocks(p), r), p, x, n, q))>>

# the step r is no end, or the one that K comes to
def Final(r: Fl.Step, -p: Fs.Prog, -x: R.Cx) -> Data:
  match r:
    case Fl.Step.next{_}:
      Unit
    case r0:
      R.P2(S.Step.right(r0, p, x, 0n, 0n), In(r0, R.Cx.env(x), p))

def final.of(r: Fl.Step, -p: Fs.Prog, -x: R.Cx, -n: Nat, -q: Nat, h: S.Step.right(r, p, x, n, q), i: In(r, R.Cx.env(x), p)) -> Final(r, p, x):
  match r:
    case Fl.Step.next{_}:
      Unit{}
    case Fl.Step.done{_}:
      (h, i)
    case Fl.Step.stuck{}:
      (h, i)
    case Fl.Step.wrong{}:
      (h, i)

def final.end(+r: Fl.Step, +j: Nat, +p: Fs.Prog, -x: R.Cx, e: {Rk.is_next(r) == False{} : Bool}, i: In(r, R.Cx.env(x), p), h: Soon(j, r, p, x)) -> Final(r, p, x):
  (+n, (+q, (_, k))) = h
  final.of(r, p, x, n, q, (%M.run.end(j, Fs.Prog.blocks(p), r, e) : S.Step.right(_, p, x, n, q); k), i)

def final.now(r: Fl.Step, +j: Nat, +p: Fs.Prog, -x: R.Cx, i: In(r, R.Cx.env(x), p), h: Soon(j, r, p, x)) -> Final(r, p, x):
  match r:
    case Fl.Step.next{_}:
      Unit{}
    case Fl.Step.done{+v}:
      final.end(Fl.Step.done{v}, j, p, x, {==}, i, h)
    case Fl.Step.stuck{}:
      final.end(Fl.Step.stuck{}, j, p, x, {==}, i, h)
    case Fl.Step.wrong{}:
      final.end(Fl.Step.wrong{}, j, p, x, {==}, i, h)

# the next step that is right comes after a step or more
def Ahead(-s: Fl.State, -p: Fs.Prog, -x: R.Cx) -> Data:
  Sigma<&2, &2, Nat, j => Soon(1n+j, Fl.Step.next{s}, p, x)>

def ahead.reach(+s: Fl.State, +p: Fs.Prog, +x: R.Cx, +m: Nat, +r: Nat, h: S.Reaches(p, x, m, r, s)) -> Ahead(s, p, x):
  (+j, (+r0, (e, (w, k)))) = h
  (j, (m, (r, (w, (%Equal.sym(Fl.Step, Fl.State.run(1n+j, Fs.Prog.blocks(p), Fl.Step.next{s}), r0, e) : S.Step.right(_, p, x, m, r); k)))))

def ahead.found(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), -n: Nat, -q: Nat, f: Found(s, p, x, n, q)) -> Ahead(s, p, x):
  (+m, (+r, (_, (_, h)))) = f
  ahead.reach(s, p, x, m, r, here.goes(~limits, p, x, w, real, s, i, m, r, h))

def ahead.now(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), h: Soon(0n, Fl.Step.next{s}, p, x)) -> Ahead(s, p, x):
  (+n, (+q, (_, k))) = h
  ahead.found(~limits, s, p, x, w, real, i, n, q, found.of(s, p, x, n, q, k))

def ahead.of(~limits: Cfg.Limits, j: Nat, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), h: Soon(j, Fl.Step.next{s}, p, x)) -> Ahead(s, p, x):
  match j:
    case 0n:
      ahead.now(~limits, s, p, x, w, real, i, h)
    case 1n+(+j0):
      (j0, h)

def soon.step(+j: Nat, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, h: Soon(1n+j, Fl.Step.next{s}, p, x)) -> Soon(j, Fl.State.step(Fs.Prog.blocks(p), s), p, x):
  (+n, (+q, (w, k))) = h
  +b = Fs.Run.words(j, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), s))
  (n, (q, (Rk.ever.le(x, b, Nat.max(Fs.State.words(s), b), Rk.max.r(Fs.State.words(s), b), w), k)))

def soon.words(+j: Nat, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, h: Soon(1n+j, Fl.Step.next{s}, p, x)) -> R.Ever(x, Fs.State.words(s)):
  (_, (_, (w, _))) = h
  +b = Fs.Run.words(j, Fs.Prog.blocks(p), Fl.State.step(Fs.Prog.blocks(p), s))
  Rk.ever.le(x, Fs.State.words(s), Nat.max(Fs.State.words(s), b), Rk.max.l(Fs.State.words(s), b), w)

def ahead.use(-G: Type, -s: Fl.State, -p: Fs.Prog, -x: R.Cx, h: Ahead(s, p, x), k: @+j: Nat -> @+g: Soon(1n+j, Fl.Step.next{s}, p, x) -> G) -> G:
  (+j, g) = h
  k(j, g)

def words.join(-A: Data, +x: R.Cx, +a: Nat, +b: Nat, w: R.Ever(x, a), h: R.P2(A, R.Ever(x, b))) -> R.P2(A, R.Ever(x, Nat.max(a, b))):
  (f, v) = h
  (f, Rk.ever.max(x, a, b, w, v))

# m steps after r: the program is still running, or it has come to the end of K; and it
# holds at most 8 words more than K did
def sound.go(~limits: Cfg.Limits, m: Nat, r: Fl.Step, +j: Nat, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: In(r, R.Cx.env(x), p), h: Soon(j, r, p, x)) ->
  R.P2(Final(Fl.State.run(m, Fs.Prog.blocks(p), r), p, x), R.Ever(x, Fs.Run.words(m, Fs.Prog.blocks(p), r))):
  match m r:
    case 0n +r0:
      (final.now(r0, j, p, x, i, h), Rk.ever.zero(x))
    case 1n+(+m0) Fl.Step.next{+s}:
      +bs = Fs.Prog.blocks(p)
      +s2 = Fl.State.step(bs, s)
      ahead.use(R.P2(Final(Fl.State.run(m0, bs, s2), p, x), R.Ever(x, Nat.max(Fs.State.words(s), Fs.Run.words(m0, bs, s2)))), s, p, x, ahead.of(~limits, j, s, p, x, w, real, i, h),
        j1 => +g => words.join(Final(Fl.State.run(m0, bs, s2), p, x), x, Fs.State.words(s), Fs.Run.words(m0, bs, s2), soon.words(j1, s, p, x, g),
          sound.go(~limits, m0, s2, j1, p, x, w, real, in.step(~limits, p, R.Cx.env(x), w, s, i), soon.step(j1, s, p, x, g))))
    case 1n+_ Fl.Step.done{+v}:
      (final.now(Fl.Step.done{v}, j, p, x, i, h), Rk.ever.zero(x))
    case 1n+_ Fl.Step.stuck{}:
      (final.now(Fl.Step.stuck{}, j, p, x, i, h), Rk.ever.zero(x))
    case 1n+_ Fl.Step.wrong{}:
      (final.now(Fl.Step.wrong{}, j, p, x, i, h), Rk.ever.zero(x))

# K still runs where a block starts
# ---------------------------------

def place.next(+l: D.Fit, +t: Dr.Tpl, +x: R.Cx, +n: Nat, +env: Fl.Val, +kf: List<&2, Cd.Frame>, h: N.Place(l, t, x, n, env, kf), e: R.Fine(x, n)) -> R.True(M.k.is_next(R.Cx.at(x, n))):
  (a, _) = h
  Ps.pos.next(l, t, R.Cx.env(x), env, kf, R.Cx.at(x, n), a, e)

def begins.next(+f: Nt.Fn, +t: Dr.Tpl, +x: R.Cx, +n: Nat, +env: Fl.Val, -fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, h: N.Begins(f, t, x, n, env, fs, kf), e: R.Fine(x, n)) -> R.True(M.k.is_next(R.Cx.at(x, n))):
  (_, (_, (a, _))) = h
  place.next(D.Fn.gets(R.Cx.env(x), f), t, x, n, env, kf, a, e)

def here.next.side(b: Bool, -s: Fl.State, -p: Fs.Prog, +x: R.Cx, +n: Nat, -q: Nat, h: R.Data.if(b, S.Starts.at(s, p, x, n, q), S.Evals.at(s, x, n)), e: R.Fine(x, n)) -> R.True(M.k.is_next(R.Cx.at(x, n))):
  match b:
    case True{}:
      (+f, (+t, (c, (+env, (fs, (+kf, (_, (_, (_, a))))))))) = h
      begins.next(f, t, x, n, env, fs, kf, a, e)
    case False{}:
      (v, (+u, (fs, (+kf, (_, (_, (_, (_, a)))))))) = h
      %Equal.sym(Cd.Step, R.Cx.at(x, n), Cd.Step.next{Cd.State{Cd.Code.eval{Cd.Atom.loc{0n}}, Cd.Val.con{u, Cd.Val.nil{}}, kf}}, a) : R.True(M.k.is_next(_))
      {==}

def sane.fine(-x: R.Cx, -n: Nat, h: A.Sane(x, n)) -> R.Fine(x, n):
  (e, _) = h
  e

def here.next(-s: Fl.State, -p: Fs.Prog, +x: R.Cx, +n: Nat, -q: Nat, real: N.Real(x), h: Here(s, p, x, n, q)) -> R.True(M.k.is_next(R.Cx.at(x, n))):
  (b, k) = h
  here.next.side(b, s, p, x, n, q, k, sane.fine(x, n, S.run.sane(x, real, n)))

# When K has ended
# ----------------

# K has ended after N steps
def Over(-x: R.Cx, -N: Nat) -> Data:
  {M.k.is_next(R.Cx.at(x, N)) == False{} : Bool}

def over.stays(x: R.Cx, +N: Nat, +m: Nat, +o: Over(x, N), l: T.Le(N, m)) -> Over(x, m):
  match x:
    case R.Cx{+E, +s0, _, _, _, _}:
      %Equal.sym(Cd.Step, Cd.State.run(m, D.Env.defs(E), s0), Cd.State.run(N, D.Env.defs(E), s0), M.k.stays(N, m, D.Env.defs(E), s0, o, l)) : {M.k.is_next(_) == False{} : Bool}
      o

# the run from the step r on ends
def Ends(-r: Fl.Step, -p: Fs.Prog) -> Data:
  Sigma<&2, &2, Nat, m => {Rk.is_next(Fl.State.run(m, Fs.Prog.blocks(p), r)) == False{} : Bool}>

def ends.run(+j: Nat, +r: Fl.Step, +p: Fs.Prog, +r2: Fl.Step, e: {Fl.State.run(j, Fs.Prog.blocks(p), r) == r2 : Fl.Step}, h: Ends(r2, p)) -> Ends(r, p):
  (+m, k) = h
  +bs = Fs.Prog.blocks(p)
  (Nat.add(j, m), (%Equal.sym(Fl.Step, Fl.State.run(Nat.add(j, m), bs, r), Fl.State.run(m, bs, Fl.State.run(j, bs, r)), M.run.add(j, m, bs, r)) : {Rk.is_next(_) == False{} : Bool};
    (%Equal.sym(Fl.Step, Fl.State.run(j, bs, r), r2, e) : {Rk.is_next(Fl.State.run(m, bs, _)) == False{} : Bool}; k)))

def both(-G: Type, b: Bool, t: {b == True{} : Bool}, f: {b == False{} : Bool}) -> G:
  match b:
    case True{}:
      K.ft(G, f)
    case False{}:
      K.ff(G, t)

# no block starts once K has ended
def late.found(-G: Type, -s: Fl.State, -p: Fs.Prog, +x: R.Cx, real: N.Real(x), +n: Nat, -q: Nat, +N: Nat, o: Over(x, N), l: T.Le(N, n), f: Found(s, p, x, n, q)) -> G:
  (+m, (+r, (a, (_, h)))) = f
  both(G, M.k.is_next(R.Cx.at(x, m)), here.next(s, p, x, m, r, real, h), over.stays(x, N, m, o, T.le.trans(N, n, m, l, M.on.le(n, m, q, r, a))))

def late(-G: Type, -s: Fl.State, -p: Fs.Prog, +x: R.Cx, real: N.Real(x), +n: Nat, +q: Nat, +N: Nat, o: Over(x, N), l: T.Le(N, n), h: S.Step.right(Fl.Step.next{s}, p, x, n, q)) -> G:
  late.found(G, s, p, x, real, n, q, N, o, l, found.of(s, p, x, n, q, h))

# the block that starts in s comes to the step r2, later than a block of the rank t that
# started after m steps
def Next(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -m: Nat, -t: Nat) -> Data:
  Sigma<&2, &2, Nat, m2 => Sigma<&2, &2, Nat, t2 => Sigma<&2, &2, Nat, j => Sigma<&2, &2, Fl.Step, r2 =>
    R.P4(M.On(m, m2, t, t2), T.Le(t2, 8n), {Fl.State.run(1n+j, Fs.Prog.blocks(p), Fl.Step.next{s}) == r2 : Fl.Step}, S.Step.right(r2, p, x, m2, t2))>>>>

def next.reach(-s: Fl.State, -p: Fs.Prog, -x: R.Cx, -m: Nat, -t: Nat, +m2: Nat, +t2: Nat, o: M.On(m, m2, t, t2), l: T.Le(t2, 8n), h: S.Reaches(p, x, m2, t2, s)) -> Next(s, p, x, m, t):
  (+j, (+r2, (e, (_, k)))) = h
  (m2, (t2, (j, (r2, (o, (l, (e, k)))))))

def next.found(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), -m: Nat, -t: Nat, f: Found(s, p, x, m, t)) -> Next(s, p, x, m, t):
  (+m2, (+t2, (o, (l, h)))) = f
  next.reach(s, p, x, m, t, m2, t2, o, l, here.goes(~limits, p, x, w, real, s, i, m2, t2, h))

def next.of(~limits: Cfg.Limits, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p), +m: Nat, +t: Nat, h: S.Step.right(Fl.Step.next{s}, p, x, m, t)) -> Next(s, p, x, m, t):
  next.found(~limits, s, p, x, w, real, i, m, t, found.of(s, p, x, m, t, h))

def next.use(-G: Type, -s: Fl.State, -p: Fs.Prog, -x: R.Cx, -m: Nat, -t: Nat, h: Next(s, p, x, m, t),
  k: @+m2: Nat -> @+t2: Nat -> @+j: Nat -> @+r2: Fl.Step -> @+side: Bool -> @o: R.Data.if(side, T.Le(1n+m, m2), R.P2({m == m2 : Nat}, T.Le(1n+t2, t))) -> @l: T.Le(t2, 8n) ->
    @+e: {Fl.State.run(1n+j, Fs.Prog.blocks(p), Fl.Step.next{s}) == r2 : Fl.Step} -> @g: S.Step.right(r2, p, x, m2, t2) -> G) -> G:
  (+m2, (+t2, (+j, (+r2, ((+side, o), (l, (+e, g))))))) = h
  k(m2, t2, j, r2, side, o, l, e, g)

# each right step from which K has less than d steps to go ends
def Less(d: Nat, -p: Fs.Prog, -x: R.Cx, -N: Nat) -> Type:
  match d:
    case 0n:
      Unit
    case 1n+d0:
      @+r: Fl.Step -> @+n: Nat -> @+q: Nat -> @+i: In(r, R.Cx.env(x), p) -> @h: S.Step.right(r, p, x, n, q) -> @l: T.Le(N, Nat.add(n, d0)) -> @+k: T.Le(q, 8n) -> Ends(r, p)

def ends.later(d: Nat, +s: Fl.State, +p: Fs.Prog, +x: R.Cx, real: N.Real(x), +n: Nat, +m: Nat, +t: Nat, +N: Nat, less: Less(d, p, x, N), o: Over(x, N), a: T.Le(1n+n, m), lt: T.Le(t, 8n), +i: S.Within(s, S.Env.names(R.Cx.env(x)), p),
  h: S.Step.right(Fl.Step.next{s}, p, x, m, t), l: T.Le(N, Nat.add(n, d))) -> Ends(Fl.Step.next{s}, p):
  match d:
    case 0n:
      late(Ends(Fl.Step.next{s}, p), s, p, x, real, m, t, N, o, T.le.trans(N, n, m, T.le.to(N, Nat.add(n, 0n), n, l, Kt.add.zero(n)), T.le.trans(n, 1n+n, m, T.le.s(n, n, T.le.refl(n)), a)), h)
    case 1n+(+d0):
      less(Fl.Step.next{s}, m, t, i, h, T.le.trans(N, 1n+Nat.add(n, d0), Nat.add(m, d0), T.le.to(N, Nat.add(n, 1n+d0), 1n+Nat.add(n, d0), l, Kt.add.succ(n, d0)), T.le.add(1n+n, m, d0, d0, a, T.le.refl(d0))), lt)

# r: a step that is right, where K is after m steps, later than a block of the rank q that
# started after n steps (side: further on). b: more than the rank q
def ends.go(~limits: Cfg.Limits, b: Nat, side: Bool, r: Fl.Step, +n: Nat, +q: Nat, +m: Nat, +t: Nat, +d: Nat, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +N: Nat, less: Less(d, p, x, N), +o: Over(x, N),
  a: R.Data.if(side, T.Le(1n+n, m), R.P2({n == m : Nat}, T.Le(1n+t, q))), +lt: T.Le(t, 8n), +i: In(r, R.Cx.env(x), p), h: S.Step.right(r, p, x, m, t), l: T.Le(N, Nat.add(n, d)), kb: T.Le(q, b)) -> Ends(r, p):
  match b side r:
    case _ _ Fl.Step.done{_}:
      (0n, {==})
    case _ _ Fl.Step.stuck{}:
      (0n, {==})
    case _ _ Fl.Step.wrong{}:
      (0n, {==})
    case _ True{} Fl.Step.next{+s}:
      ends.later(d, s, p, x, real, n, m, t, N, less, o, a, lt, i, h, l)
    case 0n False{} Fl.Step.next{+s}:
      (_, a2) = a
      K.ff(Ends(Fl.Step.next{s}, p), T.le.trans(1n+t, q, 0n, a2, kb))
    case 1n+(+b0) False{} Fl.Step.next{+s}:
      (e1, a2) = a
      next.use(Ends(Fl.Step.next{s}, p), s, p, x, m, t, next.of(~limits, s, p, x, w, real, i, m, t, h),
        m2 => t2 => j => r2 => side2 => a3 => lt2 => +e => g => ends.run(1n+j, Fl.Step.next{s}, p, r2, e,
          ends.go(~limits, b0, side2, r2, m, t, m2, t2, d, p, x, w, real, N, less, o, a3, lt2, (%e : In(_, R.Cx.env(x), p); in.run(~limits, 1n+j, Fl.Step.next{s}, p, R.Cx.env(x), w, i)), g,
            (%e1 : T.Le(N, Nat.add(_, d)); l), T.le.trans(1n+t, q, 1n+b0, a2, kb))))

def ends.all(~limits: Cfg.Limits, d: Nat, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +N: Nat, +o: Over(x, N)) -> Less(1n+d, p, x, N):
  match d:
    case 0n:
      r => n => q => +i => h => l => +k => ends.go(~limits, 9n, False{}, r, n, 1n+q, n, q, 0n, p, x, w, real, N, Unit{}, o, ({==}, T.le.refl(1n+q)), k, i, h, l, k)
    case 1n+(+d0):
      r => n => q => +i => h => l => +k => ends.go(~limits, 9n, False{}, r, n, 1n+q, n, q, 1n+d0, p, x, w, real, N, ends.all(~limits, d0, p, x, w, real, N, o), o, ({==}, T.le.refl(1n+q)), k, i, h, l, k)

# when K ends, so does the program that is at a right step
def ends(~limits: Cfg.Limits, +r: Fl.Step, +p: Fs.Prog, +x: R.Cx, +w: Whole(~limits, p, R.Cx.env(x)), +real: N.Real(x), +N: Nat, +o: Over(x, N), +i: In(r, R.Cx.env(x), p), +q: Nat, h: S.Step.right(r, p, x, 0n, q), k: T.Le(q, 8n)) -> Ends(r, p):
  ends.all(~limits, N, p, x, w, real, N, o, r, 0n, q, i, h, T.le.refl(N), k)
