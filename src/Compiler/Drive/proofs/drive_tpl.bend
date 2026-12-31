# Drive: the block of a template does what K does
# ===============================================
#
# Law tpl.ok. The optimizer starts with the state of the template (Dr.Tpl.start), which is
# right where the block starts; the run from there does what K does (drive_run.bend).

import Base
import ../../shared.bend as Cfg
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

def longer.con(+a: Fl.Val, +b: Fl.Val, h: T.Longer(b, b)) -> T.Longer(Fl.Val.con{a, b}, Fl.Val.con{a, b}):
  match h:
    case Tuple{+vs, e}:
      (vs, Lo.append.con(a, b, Fl.Val.append(b, vs), e))

# an environment starts with all its values
def longer.refl(env: Fl.Val) -> T.Longer(env, env):
  match env:
    case Fl.Val.con{+a, +b}:
      longer.con(a, b, longer.refl(b))
    case Fl.Val.lab{+a}:
      (Fl.Val.lab{a}, {==})
    case Fl.Val.rfl{}:
      (Fl.Val.rfl{}, {==})
    case Fl.Val.opq{}:
      (Fl.Val.opq{}, {==})
    case Fl.Val.tup{+a, +b, +c}:
      (Fl.Val.tup{a, b, c}, {==})
    case Fl.Val.ctor{+a, +b}:
      (Fl.Val.ctor{a, b}, {==})
    case Fl.Val.nat{+a}:
      (Fl.Val.nat{a}, {==})
    case Fl.Val.u32{+a}:
      (Fl.Val.u32{a}, {==})
    case Fl.Val.word{+a, +b}:
      (Fl.Val.word{a, b}, {==})
    case Fl.Val.odd{+a}:
      (Fl.Val.odd{a}, {==})
    case Fl.Val.fun{+a, +b}:
      (Fl.Val.fun{a, b}, {==})
    case Fl.Val.exp{+a, +b}:
      (Fl.Val.exp{a, b}, {==})
    case Fl.Val.nil{}:
      (Fl.Val.nil{}, {==})

# s: the state of the template t, if it has one
def drive.does(~limits: Cfg.Limits, s: Maybe<&2, Dr.St>, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +c: Dr.Chooser, +lo: Nat, +f: W.World.fits(Dr.World.plain(w, None{}), t, lo), +x: R.Cx, +g: Nt.Fn, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Rn.Here(~limits, cx, t, lo, x, env, fs),
  +pl: {R.Cx.plain(x) == T.Tpl.has_plain(~limits, t) : Bool}, +start: R.Starts(t, x, env, fs), e: {Dr.Tpl.start(~limits, t, cx) == s : Maybe<&2, Dr.St>}) -> Do.Does(Dr.Tpl.drive.of(~limits, s, cx, t, w, c), cx, x, N.Rank.of(g, t), p, env, fs):
  match s:
    case Some{+s0}:
      %Equal.sym(Dr.Driven, Dr.Tpl.drive.of(~limits, Some{s0}, cx, t, w, c), Dr.Drive.run(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), c), Fr.drive.of(~limits, s0, cx, t, w, c)) : Do.Does(_, cx, x, N.Rank.of(g, t), p, env, fs)
      Rn.run.go(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), c, lo, x, g, p, env, env, fs, h, longer.refl(env), Rn.next.fine(~limits, Dr.World.plain(w, None{}), cx, s0, t, lo, f),
        Rn.next.right(~limits, Dr.World.plain(w, None{}), cx, s0, x, env, Rn.here.real(~limits, cx, t, lo, x, env, fs, h), Rn.here.made(~limits, cx, t, lo, x, env, fs, h),
          T.start.ok(~limits, t, x, pl, env, fs, start, cx, W.ctx.made(~limits, cx, R.Cx.env(x), Rn.here.made(~limits, cx, t, lo, x, env, fs, h)), s0, e)))
    case None{}:
      Unit{}

# the frames fs are kf in K, and the values env are at the start of the block g of x
def Begun(-t: Dr.Tpl, -x: R.Cx, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  R.P2(R.Starts(t, x, env, fs), R.True(N.Stack.takes(R.Cx.env(x), fs, False{})))

def begun.of(+E: D.Env, -s0: Cd.Step, -w0: Nat, -nb: Nat, -kf0: List<&2, Cd.Frame>, -pl: Bool, -pl2: Bool, +t: Dr.Tpl, +g: Nt.Fn, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, mine: W.Own(E, g, t),
  b: N.Begins(g, t, R.Cx{E, s0, w0, nb, kf0, pl}, n, env, fs, kf)) -> Begun(t, R.Cx{E, s0, w0, n, kf, pl2}, env, fs):
  match mine b:
    case Tuple{_, Tuple{o2, Tuple{_, o4}}} Tuple{_, Tuple{Tuple{s, k}, Tuple{pc, _}}}:
      ((s, Mo.place.move(E, s0, w0, nb, n, kf0, kf, pl, pl2, D.Fit.terms{}, t, n, env, kf, (%o2 : N.Place(_, t, R.Cx{E, s0, w0, nb, kf0, pl}, n, env, kf); pc))),
        (%o4 : R.True(N.Stack.takes(E, fs, _)); k))

# x: the run of K. The block g of the template t starts in it after n steps
def block.does(~limits: Cfg.Limits, x: R.Cx, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, +after: R.True(W.Ctx.after(cx, lo)), +f: W.World.fits(Dr.World.plain(w, None{}), t, lo), +c: Fl.Code, +w2: Dr.World, +h2: Dr.Chooser, +e: W.Driven.is(Dr.Tpl.drive(~limits, t, cx, w, h), c, w2, h2),
  +made: W.Ctx.made(~limits, cx, R.Cx.env(x)), +own: W.Todos.own(W.World.todos(w2), cx, R.Cx.env(x)), calls: W.Entries(R.Cx.env(x)), +g: Nt.Fn, +mine: W.Own(R.Cx.env(x), g, t), +p: Fs.Prog, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>,
  +b: N.Begins(g, t, x, n, env, fs, kf), +r: N.Real(x)) -> N.Runs(p, x, n, N.Rank.of(g, t), Fl.State{c, env, fs}):
  match x:
    case R.Cx{+E, +s0, +w0, +nb, +kf0, +pl}:
      +y = {R.Cx{E, s0, w0, n, kf, T.Tpl.has_plain(~limits, t)} : R.Cx}
      +k = {begun.of(E, s0, w0, nb, kf0, pl, T.Tpl.has_plain(~limits, t), t, g, n, env, fs, kf, mine, b) : Begun(t, y, env, fs)}
      +start = {Ki.fst(R.Starts(t, y, env, fs), R.True(N.Stack.takes(E, fs, False{})), k) : R.Starts(t, y, env, fs)}
      +takes = {Ki.snd(R.Starts(t, y, env, fs), R.True(N.Stack.takes(E, fs, False{})), k) : R.True(N.Stack.takes(E, fs, False{}))}
      Mo.runs.move(E, s0, w0, n, nb, kf, kf0, T.Tpl.has_plain(~limits, t), pl, p, n, N.Rank.of(g, t), Fl.State{c, env, fs},
        Rn.driven.use(Dr.Tpl.drive(~limits, t, cx, w, h), c, w2, h2, cx, y, N.Rank.of(g, t), p, env, fs, e,
          drive.does(~limits, Dr.Tpl.start(~limits, t, cx), t, cx, w, h, lo, f, y, g, p, env, fs, (r, (made, (after, ({==}, (start, takes))))), {==}, start, {==}))(own)(calls))

# the same for the names of E
def block.at(~limits: Cfg.Limits, +x: R.Cx, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, +after: R.True(W.Ctx.after(cx, lo)), +f: W.World.fits(Dr.World.plain(w, None{}), t, lo), +c: Fl.Code, +w2: Dr.World, +h2: Dr.Chooser, +e: W.Driven.is(Dr.Tpl.drive(~limits, t, cx, w, h), c, w2, h2), +E: D.Env,
  +q: {R.Cx.env(x) == E : D.Env}, made: W.Ctx.made(~limits, cx, E), own: W.Todos.own(W.World.todos(w2), cx, E), calls: W.Entries(E), +g: Nt.Fn, mine: W.Own(E, g, t), +p: Fs.Prog, +n: Nat, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +kf: List<&2, Cd.Frame>, b: N.Begins(g, t, x, n, env, fs, kf), r: N.Real(x)) ->
  N.Runs(p, x, n, N.Rank.of(g, t), Fl.State{c, env, fs}):
  +k = {Equal.sym(D.Env, R.Cx.env(x), E, q) : {E == R.Cx.env(x) : D.Env}}
  block.does(~limits, x, t, cx, w, h, lo, after, f, c, w2, h2, e, (%k : W.Ctx.made(~limits, cx, _); made), (%k : W.Todos.own(W.World.todos(w2), cx, _); own), (%k : W.Entries(_); calls), g, (%k : W.Own(_, g, t); mine), p, n, env, fs, kf, b, r)

def W.tpl.ok(limits, t, cx, w, h, lo, after, f, c, w2, h2, e, E, made, own, calls, g, mine, p):
  x => n => env => fs => kf => q => b => r => block.at(~limits, x, t, cx, w, h, lo, after, f, c, w2, h2, e, E, q, made, own, calls, g, mine, p, n, env, fs, kf, b, r)
