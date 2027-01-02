# Drive: the block of a template does what K does
# ===============================================
#
# Law tpl.ok. The optimizer starts with the state of the template (Dr.Tpl.start), which is
# right where the block starts; the run from there does what K does (drive_run.bend).

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./tab_spec.bend as T
import ./run.bend as N
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./drive_does.bend as Do
import ./drive_long.bend as Lo
import ./drive_move.bend as Mo
import ./drive_run.bend as Rn
# the law start.ok is filled in this file
import ./tab_begin.bend as Tb
import ./fast_run.bend as Fr
import ../../../Shared/proofs/split.bend as By

# an environment starts with all its values
def longer.refl(env: Fl.Val) -> T.Longer(env, env):
  match env:
    case Fl.Val.con{+a, +b}:
      {\{Tuple: +vs => e => (vs, Lo.append.con(a, b, Fl.Val.append(b, vs), e)); \{}} : @h2: T.Longer(b, b) -> T.Longer(Fl.Val.con{a, b}, Fl.Val.con{a, b})}(longer.refl(b))
    case Fl.Val.lab{+a}:
      (env, {==})
    case Fl.Val.rfl{}:
      (env, {==})
    case Fl.Val.opq{}:
      (env, {==})
    case Fl.Val.tup{+a, +b, +c}:
      (env, {==})
    case Fl.Val.ctor{+a, +b}:
      (env, {==})
    case Fl.Val.nat{+a}:
      (env, {==})
    case Fl.Val.u32{+a}:
      (env, {==})
    case Fl.Val.word{+a, +b}:
      (env, {==})
    case Fl.Val.odd{+a}:
      (env, {==})
    case Fl.Val.fun{+a, +b}:
      (env, {==})
    case Fl.Val.exp{+a, +b}:
      (env, {==})
    case Fl.Val.nil{}:
      (env, {==})

# the frames fs are kf in K, and the values env are at the start of the block g of x
def Begun(-t: Dr.Tpl, -x: R.Cx, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  R.P2(R.Starts(t, x, env, fs), R.True(N.Stack.takes(R.Cx.env(x), fs, False{})))

# x: the run of K. The block g of the template t starts in it after n steps
def block.does(x: R.Cx, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, +after: R.True(W.Ctx.after(cx, lo)), +f: W.World.fits(Dr.World.plain(w, None{}), t, lo), +c: Fl.Code, +w2: Dr.World, +h2: Dr.Chooser, +e: W.Driven.is(Dr.Tpl.drive(t, cx, w, h), c, w2, h2),
  +made: W.Ctx.made(cx, R.Cx.env(x)), +own: W.Todos.own(W.World.todos(w2), cx, R.Cx.env(x)), calls: W.Entries(R.Cx.env(x)), +g: Nt.Fn, +mine: W.Own(R.Cx.env(x), g, t), +p: Fs.Prog, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>,
  +b: N.Begins(g, t, x, n, env, fs, kf), +r: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(g, t), Fl.State{c, env, fs}):
  match x:
    case R.Cx{+E, +s0, +w0, +nb, +kf0, +pl}:
      +y = {R.Cx{E, s0, w0, n, kf, T.Tpl.has_plain(t)} : R.Cx}
      +k = {{\{Tuple: _ => \{Tuple: o2 => \{Tuple: _ => o4 => \{Tuple: _ => \{Tuple: \{Tuple: s2 => k2 => \{Tuple: pc => _ => ((s2, Mo.place.move(E, s0, w0, nb, n, kf0, kf, pl, T.Tpl.has_plain(t), D.Fit.terms{}, t, n, env, kf, (%o2 : N.Place(_, t, R.Cx{E, s0, w0, nb, kf0, pl}, n, env, kf); pc))), (%o4 : R.True(N.Stack.takes(E, fs, _)); k2)); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @mine2: W.Own(E, g, t) -> @b2: N.Begins(g, t, R.Cx{E, s0, w0, nb, kf0, pl}, n, env, fs, kf) -> Begun(t, R.Cx{E, s0, w0, n, kf, T.Tpl.has_plain(t)}, env, fs)}(mine, b) : Begun(t, y, env, fs)}
      +start = {Ki.fst(R.Starts(t, y, env, fs), R.True(N.Stack.takes(E, fs, False{})), k) : R.Starts(t, y, env, fs)}
      +takes = {Ki.snd(R.Starts(t, y, env, fs), R.True(N.Stack.takes(E, fs, False{})), k) : R.True(N.Stack.takes(E, fs, False{}))}
      Mo.runs.move(E, s0, w0, n, nb, kf, kf0, T.Tpl.has_plain(t), pl, p, n, N.Rank.of(g, t), Fl.State{c, env, fs},
        Rn.driven.use(Dr.Tpl.drive(t, cx, w, h), c, w2, h2, cx, y, N.Rank.of(g, t), p, env, fs, e,
          By.maybe.of(Dr.St, Dr.Tpl.start(t, cx), s => Do.Does(Dr.Tpl.drive.of(s, cx, t, w, h), cx, y, N.Rank.of(g, t), p, env, fs), e2 => Unit{}, +s02 => e2 => (%Equal.sym(Dr.Driven, Dr.Tpl.drive.of(Some{s02}, cx, t, w, h), Dr.Drive.run(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s02, Dr.World.plain(w, None{})), h), Fr.drive.of(s02, cx, t, w, h)) : Do.Does(_, cx, y, N.Rank.of(g, t), p, env, fs); Rn.run.go(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s02, Dr.World.plain(w, None{})), h, lo, y, g, p, env, env, fs, (r, (made, (after, ({==}, (start, takes))))), longer.refl(env), Rn.next.fine(Dr.World.plain(w, None{}), cx, s02, t, lo, f), Rn.next.right(Dr.World.plain(w, None{}), cx, s02, y, env, Rn.here.real(cx, t, lo, y, env, fs, (r, (made, (after, ({==}, (start, takes)))))), Rn.here.made(cx, t, lo, y, env, fs, (r, (made, (after, ({==}, (start, takes)))))), T.start.ok(t, y, {==}, env, fs, start, cx, W.ctx.made(cx, R.Cx.env(y), Rn.here.made(cx, t, lo, y, env, fs, (r, (made, (after, ({==}, (start, takes))))))), s02, e2))))))(own)(calls))

# the same for the names of E
def block.at(+x: R.Cx, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, +after: R.True(W.Ctx.after(cx, lo)), +f: W.World.fits(Dr.World.plain(w, None{}), t, lo), +c: Fl.Code, +w2: Dr.World, +h2: Dr.Chooser, +e: W.Driven.is(Dr.Tpl.drive(t, cx, w, h), c, w2, h2), +E: D.Env,
  +q: {R.Cx.env(x) == E : D.Env}, made: W.Ctx.made(cx, E), own: W.Todos.own(W.World.todos(w2), cx, E), calls: W.Entries(E), +g: Nt.Fn, mine: W.Own(E, g, t), +p: Fs.Prog, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, b: N.Begins(g, t, x, n, env, fs, kf), r: N.Real(x)) ->
  N.Runs(p, x, n, N.Rank.of(g, t), Fl.State{c, env, fs}):
  +k = {Equal.sym(D.Env, R.Cx.env(x), E, q) : {E == R.Cx.env(x) : D.Env}}
  block.does(x, t, cx, w, h, lo, after, f, c, w2, h2, e, (%k : W.Ctx.made(cx, _); made), (%k : W.Todos.own(W.World.todos(w2), cx, _); own), (%k : W.Entries(_); calls), g, (%k : W.Own(_, g, t); mine), p, n, env, fs, kf, b, r)

def W.tpl.ok(t, cx, w, h, lo, after, f, c, w2, h2, e, E, made, own, calls, g, mine, p):
  x => n => env => fs => kf => q => b => r => block.at(x, t, cx, w, h, lo, after, f, c, w2, h2, e, E, q, made, own, calls, g, mine, p, n, env, fs, kf, b, r)
