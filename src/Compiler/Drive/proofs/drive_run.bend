# Drive: the code of an act that is right does what K does
# ========================================================
#
# Law run.ok, by induction on the acts of a path. The lemmas on the single steps are in the
# files drive_does, drive_back, drive_hold and drive_end.

import Base
import ../../shared.bend as Cfg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./run_pos.bend as Ps
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./world_run.bend as Ru
import ./drive_recall.bend as Re
import ./drive_does.bend as Do
import ./drive_long.bend as Lo
import ./drive_plain.bend as Pn
import ./drive_back.bend as Ba
import ./drive_hold.bend as Hd
import ./drive_end.bend as En
# the laws of other packages that the proofs use are filled in these files
import ./run_sane.bend as Rs
import ./prog_ctx.bend as Pc
import ./code_ok.bend as Co

# The next act
# ------------

def Fine(r: Dr.Acted, -t: Dr.Tpl, -lo: Nat) -> Data:
  match r:
    case Dr.Acted{_, w}:
      W.World.fits(w, t, lo)

def next.fine(~limits: Cfg.Limits, w: Dr.World, -cx: Dr.Ctx, -s: Dr.St, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Fine(Dr.World.next(~limits, cx, s, w), t, lo):
  match w:
    case Dr.World{_, _, _, 0n, _}:
      f
    case Dr.World{_, _, _, 1n+_, _}:
      f

# the act of a state that is right is right (act.ok)
def next.right(~limits: Cfg.Limits, w: Dr.World, +cx: Dr.Ctx, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +real: N.Real(x), made: W.Ctx.made(~limits, cx, R.Cx.env(x)), h: R.Right(s, x, env)) -> Re.Acted.right(Dr.World.next(~limits, cx, s, w), x, env):
  match w:
    case Dr.World{_, _, _, 0n, _}:
      Unit{}
    case Dr.World{_, _, _, 1n+_, _}:
      (+r, (+n, ok)) = h
      A.act.ok(~limits, x, cx, W.ctx.made(~limits, cx, R.Cx.env(x), made), s, env, r, n, ok, W.run.sane(x, real, n), W.run.sane(x, real, 1n+n), W.run.sane(x, real, 2n+n))

def recall.fine(r: Dr.Acted, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, h: F.Acted.same(r, t, lo, w0)) -> Fine(r, t, lo):
  match r h:
    case Dr.Acted{_, _} Tuple{f, _}:
      f

# the world after the run of the state s
def went(~limits: Cfg.Limits, +p: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +s: Dr.St, +w: Dr.World, +c: Dr.Chooser, +lo: Nat, f: W.World.fits(w, t, lo)) -> Ru.Driven.fits(Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), c), t, lo, w):
  Ru.run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), c, lo, w, Ru.next.of(~limits, w, cx, s, t, lo, w, f, G.grows.refl(w)))

# What stays the same
# -------------------

# the block at hand has the template t, and started with the values env0 on the frames fs
def Here(~limits: Cfg.Limits, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  R.P6(N.Real(x), W.Ctx.made(~limits, cx, R.Cx.env(x)), R.True(W.Ctx.after(cx, lo)), {R.Cx.plain(x) == T.Tpl.has_plain(~limits, t) : Bool}, R.Starts(t, x, env0, fs), R.True(N.Stack.takes(R.Cx.env(x), fs, False{})))

def here.real(~limits: Cfg.Limits, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(~limits, cx, t, lo, x, env0, fs)) -> N.Real(x):
  match h:
    case Tuple{a, _}:
      a

def here.made(~limits: Cfg.Limits, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(~limits, cx, t, lo, x, env0, fs)) -> W.Ctx.made(~limits, cx, R.Cx.env(x)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def here.after(~limits: Cfg.Limits, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(~limits, cx, t, lo, x, env0, fs)) -> R.True(W.Ctx.after(cx, lo)):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def here.below(~limits: Cfg.Limits, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(~limits, cx, t, lo, x, env0, fs)) -> N.Below(R.Cx.env(x), False{}, fs, R.Cx.frames(x)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, b}}}}}:
      (a, b)

def here.starts(~limits: Cfg.Limits, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(~limits, cx, t, lo, x, env0, fs)) -> R.At(x, R.Cx.start(x), D.Tpl.pos(t, R.Cx.env(x), env0, R.Cx.frames(x))):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{a, _}}, _}}}}}:
      a

def sane.fine(-x: R.Cx, -n: Nat, h: A.Sane(x, n)) -> R.Fine(x, n):
  (e, _) = h
  e

# K had the frames of the block
def here.had(~limits: Cfg.Limits, -cx: Dr.Ctx, +t: Dr.Tpl, -lo: Nat, +x: R.Cx, +env0: Fl.Val, -fs: List<&2, Fl.Frame>, +h: Here(~limits, cx, t, lo, x, env0, fs)) -> R.Made(x, R.Cx.frames(x)):
  Ps.pos.made(D.Fit.terms{}, t, x, R.Cx.start(x), env0, R.Cx.frames(x), here.starts(~limits, cx, t, lo, x, env0, fs, h),
    sane.fine(x, R.Cx.start(x), W.run.sane(x, here.real(~limits, cx, t, lo, x, env0, fs, h), R.Cx.start(x))))

def here.stands(~limits: Cfg.Limits, -cx: Dr.Ctx, +t: Dr.Tpl, -lo: Nat, +x: R.Cx, +env0: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Here(~limits, cx, t, lo, x, env0, fs)) -> N.Stands(x, fs):
  Kt.stands.of(x, False{}, fs, R.Cx.frames(x), here.below(~limits, cx, t, lo, x, env0, fs, h), here.had(~limits, cx, t, lo, x, env0, fs, h))

# u: the block of the plain version of t in the world w
def back.runs(~limits: Cfg.Limits, +cx: Dr.Ctx, +t: Dr.Tpl, +lo: Nat, +x: R.Cx, +g: Nt.Fn, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: Here(~limits, cx, t, lo, x, env0, fs), m: T.Longer(env0, env), yes: R.True(R.Cx.plain(x)), +u: Nat, +w: Dr.World, f: W.World.fits(w, t, lo),
  +e: {W.Todos.find(W.World.todos(w), u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}, own: W.Todos.own(W.World.todos(w), cx, R.Cx.env(x))) -> N.Runs(p, x, R.Cx.start(x), N.Rank.of(g, t), Fl.State{Dr.Plain.code(cx, u, t), env, fs}):
  match h:
    case Tuple{_, Tuple{_, Tuple{after, Tuple{pl, Tuple{start, takes}}}}}:
      Kt.end(p, x, R.Cx.start(x), N.Rank.of(g, t), Fl.State{Dr.Plain.code(cx, u, t), env, fs},
        Pn.plain.end(~limits, t, cx, x, u, g, env0, env, fs, En.later.on(w, cx, t, lo, u, Dr.Tpl.plain(t), after, f, e), G.own.find(W.World.todos(w), u, Dr.Tpl.plain(t), cx, R.Cx.env(x), e, own), start, takes, m, pl, yes))

# Steps
# -----
#
# k: what the run does after the step, from a state that is right.

def bind.on(+b: Dr.Bind, d: Dr.Driven, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -s: Dr.St, i: R.Act.is(Dr.Act.bind{b, s}, x, env), +m: T.Longer(env0, env),
  hs: N.Stands(x, fs), k: @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+h: R.Right(s, x, env2) -> Do.Does(d, cx, x, q, p, env2, fs)) -> Do.Does(Dr.Driven.bind(b, d), cx, x, q, p, env, fs):
  match i:
    case Tuple{a, v}:
      Do.bind.does(R.Bind.ran(b, env), b, d, cx, x, q, p, env, fs, s, {==}, v, a, hs, env2 => e => h => k(env2)(Lo.bind.longer(b, env, env2, env0, m, e))(h))

# u: the block that has the template of the closure
def hold.at(~limits: Cfg.Limits, +u: Nat, +w: Dr.World, +h: Dr.Tpl, +as: List<&2, Fl.Atom>, +j: Nat, +nd: Dr.Node, +s: Dr.St, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +c: Dr.Chooser, +lo: Nat, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  +f: W.World.fits(w, t, lo), +e: {W.Todos.find(W.World.todos(w), u) == Some{h} : Maybe<&2, Dr.Tpl>}, +i: R.Hold.is(h, as, j, nd, s, x, env), +m: T.Longer(env0, env),
  k: @+w: Dr.World -> @+f: W.World.fits(w, t, lo) -> @+s2: Dr.St -> @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+r: R.Right(s2, x, env2) -> Do.Does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w), c), cx, x, q, p, env2, fs)) ->
  Do.Does(Dr.Held.then(Dr.Held.of(as, h, Dr.Ctx.fn(cx, u), j, nd, s, w), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c))), cx, x, q, p, env, fs):
  Do.early(Dr.Held.then(Dr.Held.of(as, h, Dr.Ctx.fn(cx, u), j, nd, s, w), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c))), t, lo, w, cx, x, q, p, env, fs,
    Ru.held.then(Dr.Held.of(as, h, Dr.Ctx.fn(cx, u), j, nd, s, w), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c)), t, lo, w, Ru.held.of(as, h, Dr.Ctx.fn(cx, u), j, nd, s, w, t, lo, w, (f, G.grows.refl(w))),
      b => s2 => w2 => f2 => g2 => Ru.driven.held(b, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c), t, lo, w, Ru.run.go(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c, lo, w, Ru.next.of(~limits, w2, cx, s2, t, lo, w, f2, g2)))),
    own => Hd.held.of(as, h, Dr.Ctx.fn(cx, u), j, nd, s, w, s2 => w2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c), cx, x, q, p, env0, env, fs, G.own.find(W.World.todos(w), u, h, cx, R.Cx.env(x), e, own), i, m, k(w)(f)))

def hold.on(~limits: Cfg.Limits, r: Dr.Placed, +h: Dr.Tpl, +as: List<&2, Fl.Atom>, +j: Nat, +nd: Dr.Node, +s: Dr.St, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +c: Dr.Chooser, +lo: Nat, -w0: Dr.World, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  d: F.Placed.fits(r, h, t, lo, w0), i: R.Hold.is(h, as, j, nd, s, x, env), m: T.Longer(env0, env),
  k: @+w: Dr.World -> @+f: W.World.fits(w, t, lo) -> @+s2: Dr.St -> @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+r: R.Right(s2, x, env2) -> Do.Does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w), c), cx, x, q, p, env2, fs)) ->
  Do.Does(Dr.Held.then(Dr.Placed.held(r, cx, h, as, j, nd, s), b => s2 => w2 => Dr.Driven.held(b, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c))), cx, x, q, p, env, fs):
  match r d:
    case Dr.Placed{+u, +w} Tuple{f, Tuple{_, e}}:
      hold.at(~limits, u, w, h, as, j, nd, s, n, cx, t, c, lo, x, q, p, env0, env, fs, f, e, i, m, k)

def guard.on(~limits: Cfg.Limits, +a: Nt.Num, +b: Fl.Atom, +s: Dr.St, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +c: Dr.Chooser, +lo: Nat, +w: Dr.World, +x: R.Cx, +g: Nt.Fn, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Here(~limits, cx, t, lo, x, env0, fs), +f: W.World.fits(w, t, lo),
  i: R.Act.is(Dr.Act.guard{a, b, s}, x, env), +m: T.Longer(env0, env), k: @+w: Dr.World -> @+f: W.World.fits(w, t, lo) -> @+r: R.Right(s, x, env) -> Do.Does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w), c), cx, x, N.Rank.of(g, t), p, env, fs)) ->
  Do.Does(Dr.Plain.jump(~limits, w, cx, t, o => w2 => Dr.Driven.guard(a, b, o, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w2), c))), cx, x, N.Rank.of(g, t), p, env, fs):
  match i:
    case Tuple{+yes, j}:
      Ba.plain.does(~limits, w, cx, t, o => w2 => Dr.Driven.guard(a, b, o, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w2), c)), lo, x, N.Rank.of(g, t), p, env, fs, f,
        u => w1 => f1 => e1 => Do.early(Dr.Driven.guard(a, b, Dr.Plain.code(cx, u, t), Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w1), c)), t, lo, w1, cx, x, N.Rank.of(g, t), p, env, fs,
          Ru.driven.guard(a, b, Dr.Plain.code(cx, u, t), Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w1), c), t, lo, w1, went(~limits, n, cx, t, s, w1, c, lo, f1)),
          own => Ba.guard.back(Fl.Atom.val(env, b), Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w1), c), a, b, Dr.Plain.code(cx, u, t), cx, x, N.Rank.of(g, t), p, env, fs, s, {==}, j,
            back.runs(~limits, cx, t, lo, x, g, p, env0, env, fs, h, m, yes, u, w1, f1, e1, own), k(w1)(f1))))

def ask.on(r: Dr.Chosen, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, -z: Nat, -y: List<&2, Word(8n)>, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, i: R.Act.is(Dr.Act.ask{z, y, yes, no}, x, env),
  k: @+s: Dr.St -> @+h: Dr.Chooser -> @r: R.Right(s, x, env) -> Do.Does(next(s, h), cx, x, q, p, env, fs)) -> Do.Does(Dr.Chosen.go(r, yes, no, next), cx, x, q, p, env, fs):
  match i:
    case Tuple{a, b}:
      Do.chosen.does(r, yes, no, next, cx, x, q, p, env, fs, a, b, k)

def fork.on(~limits: Cfg.Limits, +k: Dr.Fork, +s: Dr.St, +s2: Dr.St, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +c: Dr.Chooser, +lo: Nat, +w: Dr.World, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +f: W.World.fits(w, t, lo),
  +hs: N.Stands(x, fs), i: R.Act.is(Dr.Act.fork{k, s, s2}, x, env), m: T.Longer(env0, env), yes: @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+h: R.Right(s, x, env2) -> Do.Does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w), c), cx, x, q, p, env2, fs),
  no: @+h: R.Right(s2, x, env) -> @+w2: Dr.World -> @+c2: Dr.Chooser -> @f: W.World.fits(w2, t, lo) -> Do.Does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2), cx, x, q, p, env, fs)) ->
  Do.Does(Dr.Driven.fork(k, Fl.Code.stuck{}, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w), c), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2)), cx, x, q, p, env, fs):
  Do.fork.does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w), c), R.Fork.way(k, env), k, Fl.Code.stuck{}, w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2), t, lo, w, cx, x, q, p, env, fs, {==},
    went(~limits, n, cx, t, s, w, c, lo, f), w2 => c2 => f2 => went(~limits, n, cx, t, s2, w2, c2, lo, f2),
    Ba.way.paths(R.Fork.way(k, env), Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s, w), c), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2), t, lo, cx, x, q, p, env0, env, fs, s, s2, i, Lo.fork.going(k, env, env0, m), hs, yes, no), hs)

# the constructor k has j fields, or else the plain version goes on
def shape.at(~limits: Cfg.Limits, +j: Nat, +a: Fl.Atom, +k: List<&2, Word(8n)>, +v: Nat, +y: Nat, +z: Nat, +s: Dr.St, +s2: Dr.St, +n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +c: Dr.Chooser, +lo: Nat, +w: Dr.World, +x: R.Cx, +g: Nt.Fn, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  +h: Here(~limits, cx, t, lo, x, env0, fs), +f: W.World.fits(w, t, lo), +yes: R.True(R.Cx.plain(x)), +i: R.Shape.is(Fl.Atom.val(env, a), x, env, a, k, v, y, z, s, s2), +m: T.Longer(env0, env),
  hit: @+w: Dr.World -> @+f: W.World.fits(w, t, lo) -> @+env2: Fl.Val -> @+m: T.Longer(env0, env2) -> @+r: R.Right(Dr.St.shaped(s, a, k, v, y, z, j), x, env2) -> Do.Does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w), c), cx, x, N.Rank.of(g, t), p, env2, fs),
  miss: @+r: R.Right(s2, x, env) -> @+w: Dr.World -> @+c: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Do.Does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w), c), cx, x, N.Rank.of(g, t), p, env, fs)) ->
  Do.Does(Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, j}, o, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w1), c), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2))), cx, x, N.Rank.of(g, t), p, env, fs):
  Ba.plain.does(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, j}, o, Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w1), c), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2)), lo, x, N.Rank.of(g, t), p, env, fs, f,
    u => w1 => f1 => e1 => Do.early(Dr.Driven.fork(Dr.Fork.arm{a, k, j}, Dr.Plain.code(cx, u, t), Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w1), c), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2)), t, lo, w1, cx, x, N.Rank.of(g, t), p, env, fs,
      Ru.driven.fork(Dr.Fork.arm{a, k, j}, Dr.Plain.code(cx, u, t), Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w1), c), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2), t, lo, w1, went(~limits, n, cx, t, Dr.St.shaped(s, a, k, v, y, z, j), w1, c, lo, f1),
        w2 => c2 => f2 => g2 => Ru.run.go(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2, lo, w1, Ru.next.of(~limits, w2, cx, s2, t, lo, w1, f2, g2))),
      own => Do.fork.does(Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w1), c), R.Fork.way(Dr.Fork.arm{a, k, j}, env), Dr.Fork.arm{a, k, j}, Dr.Plain.code(cx, u, t), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2), t, lo, w1, cx, x, N.Rank.of(g, t), p, env, fs, {==},
        went(~limits, n, cx, t, Dr.St.shaped(s, a, k, v, y, z, j), w1, c, lo, f1), w2 => c2 => f2 => went(~limits, n, cx, t, s2, w2, c2, lo, f2),
        Ba.arm.paths(Fl.Atom.val(env, a), Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w1), c), w2 => c2 => Dr.Drive.run(~limits, n, cx, t, Dr.World.next(~limits, cx, s2, w2), c2), Dr.Plain.code(cx, u, t), t, lo, cx, x, N.Rank.of(g, t), p, env0, env, fs, a, k, v, y, z, s, s2, j, i, m,
          back.runs(~limits, cx, t, lo, x, g, p, env0, env, fs, h, m, yes, u, w1, f1, e1, own), hit(w1)(f1), miss), here.stands(~limits, cx, t, lo, x, env0, fs, h))))

# The run
# -------

# r: the next act, and the world. The block g has the template t
def run.go(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, r: Dr.Acted, +c: Dr.Chooser, +lo: Nat, +x: R.Cx, +g: Nt.Fn, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Here(~limits, cx, t, lo, x, env0, fs), +m: T.Longer(env0, env), +f: Fine(r, t, lo), +i: Re.Acted.right(r, x, env)) ->
  Do.Does(Dr.Drive.run(~limits, n, cx, t, r, c), cx, x, N.Rank.of(g, t), p, env, fs):
  match n r:
    case 0n Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      En.act.does(~limits, c, e, ps, cx, w, t, lo, here.after(~limits, cx, t, lo, x, env0, fs, h), x, N.Rank.of(g, t), p, env, fs, f, here.below(~limits, cx, t, lo, x, env0, fs, h), here.had(~limits, cx, t, lo, x, env0, fs, h), here.real(~limits, cx, t, lo, x, env0, fs, h), i)
    case 1n+_ Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      En.act.does(~limits, c, e, ps, cx, w, t, lo, here.after(~limits, cx, t, lo, x, env0, fs, h), x, N.Rank.of(g, t), p, env, fs, f, here.below(~limits, cx, t, lo, x, env0, fs, h), here.had(~limits, cx, t, lo, x, env0, fs, h), here.real(~limits, cx, t, lo, x, env0, fs, h), i)
    case 0n Dr.Acted{Dr.Act.step{_}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.bind{_, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.hold{_, _, _, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.fork{_, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.guard{_, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.shape{_, _, _, _, _, _, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.ask{_, _, _, _}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.memo{_}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.fields{_}, _}:
      Unit{}
    case 0n Dr.Acted{Dr.Act.fail{}, _}:
      Unit{}
    case 1n+_ Dr.Acted{Dr.Act.fields{_}, _}:
      Unit{}
    case 1n+_ Dr.Acted{Dr.Act.fail{}, _}:
      Unit{}
    case 1n+(+n0) Dr.Acted{Dr.Act.step{+s}, +w}:
      run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s, w), c, lo, x, g, p, env0, env, fs, h, m, next.fine(~limits, w, cx, s, t, lo, f), next.right(~limits, w, cx, s, x, env, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), i))
    case 1n+(+n0) Dr.Acted{Dr.Act.bind{+b, +s}, +w}:
      bind.on(b, Dr.Drive.run(~limits, n0, cx, t, Dr.World.next(~limits, cx, s, w), c), cx, x, N.Rank.of(g, t), p, env0, env, fs, s, i, m, here.stands(~limits, cx, t, lo, x, env0, fs, h),
        env2 => m2 => r2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s, w), c, lo, x, g, p, env0, env2, fs, h, m2, next.fine(~limits, w, cx, s, t, lo, f), next.right(~limits, w, cx, s, x, env2, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2)))
    case 1n+(+n0) Dr.Acted{Dr.Act.hold{+k, +as, +j, +nd, +s}, +w}:
      hold.on(~limits, Dr.World.place(~limits, w, k), k, as, j, nd, s, n0, cx, t, c, lo, w, x, N.Rank.of(g, t), p, env0, env, fs, F.place.go(~limits, w, k, t, lo, f), i, m,
        w2 => f2 => s2 => env2 => m2 => r2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s2, w2), c, lo, x, g, p, env0, env2, fs, h, m2, next.fine(~limits, w2, cx, s2, t, lo, f2), next.right(~limits, w2, cx, s2, x, env2, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2)))
    case 1n+(+n0) Dr.Acted{Dr.Act.guard{+a, +b, +s}, +w}:
      guard.on(~limits, a, b, s, n0, cx, t, c, lo, w, x, g, p, env0, env, fs, h, f, i, m,
        w2 => f2 => r2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s, w2), c, lo, x, g, p, env0, env, fs, h, m, next.fine(~limits, w2, cx, s, t, lo, f2), next.right(~limits, w2, cx, s, x, env, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2)))
    case 1n+(+n0) Dr.Acted{Dr.Act.ask{+z, +k, +yes, +no}, +w}:
      ask.on(Dr.Chooser.ask(c, z, k), yes, no, s => c2 => Dr.Drive.run(~limits, n0, cx, t, Dr.World.next(~limits, cx, s, w), c2), z, k, cx, x, N.Rank.of(g, t), p, env, fs, i,
        s => c2 => r2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s, w), c2, lo, x, g, p, env0, env, fs, h, m, next.fine(~limits, w, cx, s, t, lo, f), next.right(~limits, w, cx, s, x, env, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2)))
    case 1n+(+n0) Dr.Acted{Dr.Act.memo{+s}, +w}:
      run.go(~limits, n0, cx, t, Dr.World.recall(~limits, s, w), c, lo, x, g, p, env0, env, fs, h, m, recall.fine(Dr.World.recall(~limits, s, w), t, lo, w, F.recall.go(~limits, s, w, t, lo, f)), Re.recall.of(~limits, Dr.World.has(w, Dr.St.hash(Dr.St.topped(~limits, s))), s, w, x, env, i))
    case 1n+(+n0) Dr.Acted{Dr.Act.fork{+k, +s, +s2}, +w}:
      fork.on(~limits, k, s, s2, n0, cx, t, c, lo, w, x, N.Rank.of(g, t), p, env0, env, fs, f, here.stands(~limits, cx, t, lo, x, env0, fs, h), i, m,
        env2 => m2 => r2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s, w), c, lo, x, g, p, env0, env2, fs, h, m2, next.fine(~limits, w, cx, s, t, lo, f), next.right(~limits, w, cx, s, x, env2, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2)),
        r2 => w2 => c2 => f2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s2, w2), c2, lo, x, g, p, env0, env, fs, h, m, next.fine(~limits, w2, cx, s2, t, lo, f2), next.right(~limits, w2, cx, s2, x, env, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2)))
    case 1n+(+n0) Dr.Acted{Dr.Act.shape{+a, +k, +v, +y, +z, +s, +s2, +s3}, +w}:
      Ki.p3.use(R.True(R.Cx.plain(x)), R.Shape.is(Fl.Atom.val(env, a), x, env, a, k, v, y, z, s, s2), R.Right(s3, x, env), Do.Does(Dr.Drive.run(~limits, 1n+n0, cx, t, Dr.Acted{Dr.Act.shape{a, k, v, y, z, s, s2, s3}, w}, c), cx, x, N.Rank.of(g, t), p, env, fs), i,
        yes => i2 => r3 => Do.shape.does(Dr.Drive.guess(~limits, Cfg.limit(~Dr.Guess.limit(limits)), cx, Dr.St.act(~limits, cx, Dr.St.opened(s, y, z, k))),
          j => Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, j}, o, Dr.Drive.run(~limits, n0, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w1), c), w2 => c2 => Dr.Drive.run(~limits, n0, cx, t, Dr.World.next(~limits, cx, s2, w2), c2))),
          _ => Dr.Drive.run(~limits, n0, cx, t, Dr.World.next(~limits, cx, s3, w), c), cx, x, N.Rank.of(g, t), p, env, fs,
          j => shape.at(~limits, j, a, k, v, y, z, s, s2, n0, cx, t, c, lo, w, x, g, p, env0, env, fs, h, f, yes, i2, m,
            w2 => f2 => env2 => m2 => r2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, v, y, z, j), w2), c, lo, x, g, p, env0, env2, fs, h, m2, next.fine(~limits, w2, cx, Dr.St.shaped(s, a, k, v, y, z, j), t, lo, f2),
              next.right(~limits, w2, cx, Dr.St.shaped(s, a, k, v, y, z, j), x, env2, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2)),
            r2 => w2 => c2 => f2 => run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s2, w2), c2, lo, x, g, p, env0, env, fs, h, m, next.fine(~limits, w2, cx, s2, t, lo, f2), next.right(~limits, w2, cx, s2, x, env, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r2))),
          run.go(~limits, n0, cx, t, Dr.World.next(~limits, cx, s3, w), c, lo, x, g, p, env0, env, fs, h, m, next.fine(~limits, w, cx, s3, t, lo, f), next.right(~limits, w, cx, s3, x, env, here.real(~limits, cx, t, lo, x, env0, fs, h), here.made(~limits, cx, t, lo, x, env0, fs, h), r3))))

# what the code c of the run r does
def driven.use(-r: Dr.Driven, +c: Fl.Code, +w2: Dr.World, +h2: Dr.Chooser, +cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, e: W.Driven.is(r, c, w2, h2), h: Do.Does(r, cx, x, q, p, env, fs)) -> Do.Code.does(c, w2, cx, x, q, p, env, fs):
  %e : Do.Does(_, cx, x, q, p, env, fs)
  h

def W.run.ok(limits, n, cx, t, a, w, h, lo, after, f, c, w2, h2, e, x, real, made, own, calls, pl, env0, fs, start, takes, env, more, right, g, p):
  driven.use(Dr.Drive.run(~limits, n, cx, t, Dr.Acted{a, w}, h), c, w2, h2, cx, x, N.Rank.of(g, t), p, env, fs, e, run.go(~limits, n, cx, t, Dr.Acted{a, w}, h, lo, x, g, p, env0, env, fs, (real, (made, (after, (pl, (start, takes))))), more, f, right))(own)(calls)
