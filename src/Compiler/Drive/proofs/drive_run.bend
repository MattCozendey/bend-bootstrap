# Drive: the code of an act that is right does what K does
# ========================================================
#
# Law run.ok, by induction on the acts of a path. The lemmas on the single steps are in the
# files drive_does, drive_back, drive_hold and drive_end.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./rel.bend as R
import ./tab_spec.bend as T
import ./act_spec.bend as A
import ./code_kit.bend as Ki
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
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
import ../../../Shared/proofs/kit.bend as Kq
import ../../../Shared/shared.bend as Sha
import ../../Code/impl.bend as Imp
import ../../../Shared/proofs/split.bend as Spl
import ./terms.bend as Te
import ../../Select/proofs/terms.bend as Te2

# The next act
# ------------

def Fine(r: Dr.Acted, -t: Dr.Tpl, -lo: Nat) -> Data:
  match r:
    case Dr.Acted{_, w}:
      W.World.fits(w, t, lo)

def next.fine(w: Dr.World, -cx: Dr.Ctx, -s: Dr.St, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Fine(Dr.World.next(cx, s, w), t, lo):
  match w:
    case Dr.World{_, _, _, 0n, _}:
      f
    case Dr.World{_, _, _, 1n+_, _}:
      f

# the act of a state that is right is right (act.ok)
def next.right(w: Dr.World, +cx: Dr.Ctx, +s: Dr.St, +x: R.Cx, +env: Fl.Val, +real: N.Real(x), made: W.Ctx.made(cx, R.Cx.env(x)), h: R.Right(s, x, env)) -> Re.Acted.right(Dr.World.next(cx, s, w), x, env):
  match w:
    case Dr.World{_, _, _, 0n, _}:
      Unit{}
    case Dr.World{_, _, _, 1n+_, _}:
      (+r, (+n, ok)) = h
      A.act.ok(x, cx, W.ctx.made(cx, R.Cx.env(x), made), s, env, r, n, ok, W.run.sane(x, real, n), W.run.sane(x, real, 1n+n), W.run.sane(x, real, 2n+n))

# the world after the run of the state s
def went(+p: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, +s: Dr.St, +w: Dr.World, +c: Dr.Chooser, +lo: Nat, f: W.World.fits(w, t, lo)) -> Ru.Driven.fits(Te.run.next(p, cx, t, s, w, c), t, lo, w):
  Ru.run.go(p, cx, t, Dr.World.next(cx, s, w), c, lo, w, Ru.next.of(w, cx, s, t, lo, w, f, G.grows.refl(w)))

# What stays the same
# -------------------

# the block at hand has the template t, and started with the values env0 on the frames fs
def Here(-cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>) -> Data:
  R.P6(N.Real(x), W.Ctx.made(cx, R.Cx.env(x)), Kq.Yes(W.Ctx.after(cx, lo)), {R.Cx.plain(x) == T.Tpl.has_plain(t) : Bool}, R.Starts(t, x, env0, fs), Kq.Yes(N.Stack.takes(R.Cx.env(x), fs, False{})))

def here.real(-cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(cx, t, lo, x, env0, fs)) -> N.Real(x):
  match h:
    case Tuple{a, _}:
      a

def here.made(-cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(cx, t, lo, x, env0, fs)) -> W.Ctx.made(cx, R.Cx.env(x)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

def here.after(-cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(cx, t, lo, x, env0, fs)) -> Kq.Yes(W.Ctx.after(cx, lo)):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def here.below(-cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -x: R.Cx, -env0: Fl.Val, -fs: List<&2, Fl.Frame>, h: Here(cx, t, lo, x, env0, fs)) -> N.Below(R.Cx.env(x), False{}, fs, R.Cx.frames(x)):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, _}, b}}}}}:
      (a, b)

# u: the block of the plain version of t in the world w
def back.runs(+cx: Dr.Ctx, +t: Dr.Tpl, +lo: Nat, +x: R.Cx, +g: Nt.Fn, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, h: Here(cx, t, lo, x, env0, fs), m: T.Longer(env0, env), yes: Kq.Yes(R.Cx.plain(x)), +u: Nat, +w: Dr.World, f: W.World.fits(w, t, lo),
  +e: {W.find.todos(w, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}, own: W.Todos.own(W.World.todos(w), cx, R.Cx.env(x))) -> N.Runs(p, x, R.Cx.start(x), N.Rank.of(g, t), Fl.State{Dr.Plain.code(cx, u, t), env, fs}):
  match h:
    case Tuple{_, Tuple{_, Tuple{after, Tuple{pl, Tuple{start, takes}}}}}:
      Kt.end(p, x, R.Cx.start(x), N.Rank.of(g, t), Fl.State{Dr.Plain.code(cx, u, t), env, fs},
        Pn.plain.end(t, cx, x, u, g, env0, env, fs, En.later.on(w, cx, t, lo, u, Dr.Tpl.plain(t), after, f, e), G.own.find(W.World.todos(w), u, Dr.Tpl.plain(t), cx, R.Cx.env(x), e, own), start, takes, m, pl, yes))

# The run
# -------

# r: the next act, and the world. The block g has the template t
def run.go(n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, r: Dr.Acted, +c: Dr.Chooser, +lo: Nat, +x: R.Cx, +g: Nt.Fn, +p: Fs.Prog, +env0: Fl.Val, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +h: Here(cx, t, lo, x, env0, fs), +m: T.Longer(env0, env), +f: Fine(r, t, lo), +i: Re.Acted.right(r, x, env)) ->
  Do.Does(Dr.Drive.run(n, cx, t, r, c), cx, x, N.Rank.of(g, t), p, env, fs):
  match n r:
    case _ Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      En.act.does(c, e, ps, cx, w, t, lo, here.after(cx, t, lo, x, env0, fs, h), x, N.Rank.of(g, t), p, env, fs, f, here.below(cx, t, lo, x, env0, fs, h), i)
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
    case _ Dr.Acted{Dr.Act.fields{_}, _}:
      Unit{}
    case _ Dr.Acted{Dr.Act.fail{}, _}:
      Unit{}
    case 1n+(+n0) Dr.Acted{Dr.Act.step{+s}, +w}:
      run.go(n0, cx, t, Dr.World.next(cx, s, w), c, lo, x, g, p, env0, env, fs, h, m, next.fine(w, cx, s, t, lo, f), next.right(w, cx, s, x, env, here.real(cx, t, lo, x, env0, fs, h), here.made(cx, t, lo, x, env0, fs, h), i))
    case 1n+(+n0) Dr.Acted{Dr.Act.bind{+b, +s}, +w}:
      match i:
        case Tuple{a2, v2}:
          +t1: Fl.Code = Fl.Code.stuck{}
          Do.bind.does(R.Bind.ran(b, env), b, Te.run.next(n0, cx, t, s, w, c), cx, x, N.Rank.of(g, t), p, env, fs, s, {==}, v2, a2, env22 => e2 => h3 => (-t4 = T.Longer(env0, env22); run.go(n0, cx, t, Dr.World.next(cx, s, w), c, lo, x, g, p, env0, env22, fs, h, {\{Fl.Step.next: \{Fl.State: _ => +env3 => _ => h2 => e22 => (%(Equal.cong(R.Ran, Fl.Val, r => Lo.ran.env(r, env3), R.Ran.ok{env3}, R.Ran.ok{env22}, e22)) : T.Longer(env0, _); h2); \{}}; \{Fl.Step.stuck: h2 => e22 => Lo.no.ok(t4, R.Ran.stuck{}, env22, {==}, e22); \{Fl.Step.wrong: h2 => e22 => Lo.no.ok(t4, R.Ran.wrong{}, env22, {==}, e22); \{Fl.Step.done: _ => h2 => e22 => Lo.no.ok(t4, R.Ran.wrong{}, env22, {==}, e22); \{}}}}} : @s2: Fl.Step -> @h2: Lo.After(s2, env0) -> @e22: {R.Ran.step(s2) == R.Ran.ok{env22} : R.Ran} -> t4}(Fl.State.step(Nil{}, Fl.State{Dr.Bind.code(b, t1), env, Nil{}}), {\{Dr.Bind.op: +o => Lo.after.fine(Fl.Op.is_fine(o, env), Fl.State{Fl.Code.op{o, t1}, env, Nil{}}, env0, Lo.after.with(Fl.Op.run(o, env), v => Fl.Step.next{Fl.State{t1, Fl.Val.snoc(env, v), Nil{}}}, env0, v => Lo.longer.snoc(env0, env, v, m))); \{Dr.Bind.split: +d => +a => Lo.after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.split{d, a, t1}, env, Nil{}}, env0, Lo.after.with(Fl.Atom.val(env, a), v => Fl.Step.split(d, Fl.Val.two(v), t1, env, Nil{}), env0, v => {\{Some: \{Fl.Two: q => +a2 => +b2 => Lo.after.if(Te.is_eq.is_dead(d, q), t1, Te2.snoc.snoc(env, a2, b2), env0, Lo.longer.snoc(env0, Fl.Val.snoc(env, a2), b2, Lo.longer.snoc(env0, env, a2, m))); \{}}; \{None: Unit{}; \{}}} : @t2: Maybe<&2, Fl.Two> -> Lo.After(Fl.Step.split(d, t2, t1, env, Nil{}), env0)}(Fl.Val.two(v)))); \{Dr.Bind.unpair: +a => Lo.after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.unpair{a, t1}, env, Nil{}}, env0, Lo.after.with(Fl.Atom.val(env, a), v => Fl.Step.unpair(Fl.Val.two(v), t1, env, Nil{}), env0, v => {\{Some: \{Fl.Two: q2 => +a3 => b3 => (+l = {Te2.lab.quan(q2) : Fl.Val}; Lo.longer.snoc(env0, Te2.snoc.snoc(env, l, a3), b3, Lo.longer.snoc(env0, Fl.Val.snoc(env, l), a3, Lo.longer.snoc(env0, env, l, m)))); \{}}; \{None: Unit{}; \{}}} : @t3: Maybe<&2, Fl.Two> -> Lo.After(Fl.Step.unpair(t3, t1, env, Nil{}), env0)}(Fl.Val.two(v)))); \{Dr.Bind.data: +a => Lo.after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.data{a, t1}, env, Nil{}}, env0, Lo.after.with(Fl.Atom.val(env, a), v => Fl.Step.if(Fl.Val.is_data(v), Te.State.stuck(env)), env0, v => Lo.after.if(Fl.Val.is_data(v), t1, env, env0, m))); \{Dr.Bind.rfl: +a => Lo.after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.rfl{a, t1}, env, Nil{}}, env0, Lo.after.with(Fl.Atom.val(env, a), v => Fl.Step.rfl(v, Te.State.stuck(env)), env0, v => {\{Fl.Val.rfl: m; \{Fl.Val.lab: _ => Unit{}; \{Fl.Val.opq: Unit{}; \{Fl.Val.tup: _ => _ => _ => Unit{}; \{Fl.Val.ctor: _ => _ => Unit{}; \{Fl.Val.nat: _ => Unit{}; \{Fl.Val.u32: _ => Unit{}; \{Fl.Val.word: _ => _ => Unit{}; \{Fl.Val.odd: _ => Unit{}; \{Fl.Val.fun: _ => _ => Unit{}; \{Fl.Val.exp: _ => _ => Unit{}; \{Fl.Val.nil: Unit{}; \{Fl.Val.con: _ => _ => Unit{}; \{}}}}}}}}}}}}}} : @v3: Fl.Val -> Lo.After(Fl.Step.rfl(v3, Te.State.stuck(env)), env0)}(v))); \{Dr.Bind.norm: +a => Lo.after.fine(Fl.Atom.is_term(env, a), Fl.State{Fl.Code.norm{a, t1}, env, Nil{}}, env0, Lo.after.with(Fl.Atom.val(env, a), v => Fl.Step.bind(Fl.Val.norm(v), t1, env, Nil{}), env0, v => Spl.maybe(Fl.Val, Fl.Val.norm(v), t => Lo.After(Fl.Step.bind(t, t1, env, Nil{}), env0), Unit{}, v2 => Lo.longer.snoc(env0, env, v2, m)))); \{}}}}}}} : @b4: Dr.Bind -> Lo.After(Fl.State.step(Nil{}, Fl.State{Dr.Bind.code(b4, t1), env, Nil{}}), env0)}(b), e2), next.fine(w, cx, s, t, lo, f), next.right(w, cx, s, x, env22, here.real(cx, t, lo, x, env0, fs, h), here.made(cx, t, lo, x, env0, fs, h), h3))))
    case 1n+(+n0) Dr.Acted{Dr.Act.hold{+k, +as, +j, +nd, +s}, +w}:
      {\{Dr.Placed: +u => +w3 => (+t5 = Dr.Held.of(as, k, Dr.Ctx.fn(cx, u), j, nd, s, w3); \{Tuple: +f4 => \{Tuple: _ => e3 => k2 => Do.early(Dr.Held.then(t5, b2 => s22 => w22 => Dr.Driven.held(b2, Te.run.next(n0, cx, t, s22, w22, c))), t, lo, w3, cx, x, N.Rank.of(g, t), p, env, fs, Ru.held.then(t5, b2 => s22 => w22 => Dr.Driven.held(b2, Te.run.next(n0, cx, t, s22, w22, c)), t, lo, w3, Ru.held.of(as, k, Dr.Ctx.fn(cx, u), j, nd, s, w3, t, lo, w3, (f4, G.grows.refl(w3))), b2 => s22 => w22 => f22 => g2 => Ru.driven.held(b2, Te.run.next(n0, cx, t, s22, w22, c), t, lo, w3, Ru.run.go(n0, cx, t, Dr.World.next(cx, s22, w22), c, lo, w3, Ru.next.of(w22, cx, s22, t, lo, w3, f22, g2)))), own => Hd.held.of(as, k, Dr.Ctx.fn(cx, u), j, nd, s, w3, s22 => w22 => Te.run.next(n0, cx, t, s22, w22, c), cx, x, N.Rank.of(g, t), p, env0, env, fs, G.own.find(W.World.todos(w3), u, k, cx, R.Cx.env(x), e3, own), i, m, k2(w3)(f4))); \{}}; \{}}); \{}} : @r5: Dr.Placed -> @d2: F.Placed.fits(r5, k, t, lo, w) -> @k2: (@+w4: Dr.World -> @+f5: W.World.fits(w4, t, lo) -> @+s24: Dr.St -> @+env23: Fl.Val -> @+m3: T.Longer(env0, env23) -> @+r5: R.Right(s24, x, env23) -> Do.Does(Te.run.next(n0, cx, t, s24, w4, c), cx, x, N.Rank.of(g, t), p, env23, fs)) -> Do.Does(Dr.Held.then(Dr.Placed.held(r5, cx, k, as, j, nd, s), b4 => s24 => w24 => Dr.Driven.held(b4, Te.run.next(n0, cx, t, s24, w24, c))), cx, x, N.Rank.of(g, t), p, env, fs)}(Dr.World.place(w, k), F.place.go(w, k, t, lo, f), w2 => f2 => s2 => env2 => m2 => r2 => run.go(n0, cx, t, Dr.World.next(cx, s2, w2), c, lo, x, g, p, env0, env2, fs, h, m2, next.fine(w2, cx, s2, t, lo, f2), next.right(w2, cx, s2, x, env2, here.real(cx, t, lo, x, env0, fs, h), here.made(cx, t, lo, x, env0, fs, h), r2)))
    case 1n+(+n0) Dr.Acted{Dr.Act.guard{+a, +b, +s}, +w}:
      match i:
        case Tuple{+yes2, j2}:
          Ba.plain.does(w, cx, t, o2 => w23 => Dr.Driven.guard(a, b, o2, Te.run.next(n0, cx, t, s, w23, c)), lo, x, N.Rank.of(g, t), p, env, fs, f,
            u2 => w12 => f1 => e1 => Do.early(Dr.Driven.guard(a, b, Dr.Plain.code(cx, u2, t), Te.run.next(n0, cx, t, s, w12, c)), t, lo, w12, cx, x, N.Rank.of(g, t), p, env, fs,
              Ru.driven.guard(a, b, Dr.Plain.code(cx, u2, t), Te.run.next(n0, cx, t, s, w12, c), t, lo, w12, went(n0, cx, t, s, w12, c, lo, f1)),
              own2 => Ba.guard.back(Fl.Atom.val(env, b), Te.run.next(n0, cx, t, s, w12, c), a, b, Dr.Plain.code(cx, u2, t), cx, x, N.Rank.of(g, t), p, env, fs, s, {==}, j2,
                back.runs(cx, t, lo, x, g, p, env0, env, fs, h, m, yes2, u2, w12, f1, e1, own2), (r2 => run.go(n0, cx, t, Dr.World.next(cx, s, w12), c, lo, x, g, p, env0, env, fs, h, m, next.fine(w12, cx, s, t, lo, f1), next.right(w12, cx, s, x, env, here.real(cx, t, lo, x, env0, fs, h), here.made(cx, t, lo, x, env0, fs, h), r2))))))
    case 1n+(+n0) Dr.Acted{Dr.Act.ask{+z, +k, +yes, +no}, +w}:
      match i:
        case Tuple{a3, b3}:
          Do.chosen.does(Dr.Chooser.ask(c, z, k), yes, no, s => c2 => Te.run.next(n0, cx, t, s, w, c2), cx, x, N.Rank.of(g, t), p, env, fs, a3, b3, s => c2 => r2 => run.go(n0, cx, t, Dr.World.next(cx, s, w), c2, lo, x, g, p, env0, env, fs, h, m, next.fine(w, cx, s, t, lo, f), next.right(w, cx, s, x, env, here.real(cx, t, lo, x, env0, fs, h), here.made(cx, t, lo, x, env0, fs, h), r2)))
    case 1n+(+n0) Dr.Acted{Dr.Act.memo{+s}, +w}:
      run.go(n0, cx, t, Dr.World.recall(s, w), c, lo, x, g, p, env0, env, fs, h, m, {\{Dr.Acted: _ => _ => \{Tuple: f3 => _ => f3; \{}}; \{}} : @r4: Dr.Acted -> @h2: F.Acted.same(r4, t, lo, w) -> Fine(r4, t, lo)}(Dr.World.recall(s, w), F.recall.go(s, w, t, lo, f)), Re.recall.of(Dr.World.has(w, Dr.St.hash(Dr.St.topped(s))), s, w, x, env, i))
    case 1n+(+n0) Dr.Acted{Dr.Act.fork{+k, +s, +s2}, +w}:
      Do.fork.does(Te.run.next(n0, cx, t, s, w, c), R.Fork.way(k, env), k, Fl.Code.stuck{}, w25 => c22 => Te.run.next(n0, cx, t, s2, w25, c22), t, lo, w, cx, x, N.Rank.of(g, t), p, env, fs, {==}, went(n0, cx, t, s, w, c, lo, f), w25 => c22 => f23 => went(n0, cx, t, s2, w25, c22, lo, f23), Ba.way.paths(R.Fork.way(k, env), Te.run.next(n0, cx, t, s, w, c), w25 => c22 => Te.run.next(n0, cx, t, s2, w25, c22), t, lo, cx, x, N.Rank.of(g, t), p, env0, env, fs, s, s2, i, Lo.fork.going(k, env, env0, m), env2 => m2 => r2 => run.go(n0, cx, t, Dr.World.next(cx, s, w), c, lo, x, g, p, env0, env2, fs, h, m2, next.fine(w, cx, s, t, lo, f), next.right(w, cx, s, x, env2, here.real(cx, t, lo, x, env0, fs, h), here.made(cx, t, lo, x, env0, fs, h), r2)), r2 => w2 => c2 => f2 => run.go(n0, cx, t, Dr.World.next(cx, s2, w2), c2, lo, x, g, p, env0, env, fs, h, m, next.fine(w2, cx, s2, t, lo, f2), next.right(w2, cx, s2, x, env, here.real(cx, t, lo, x, env0, fs, h), here.made(cx, t, lo, x, env0, fs, h), r2))))
    case 1n+(+n0) Dr.Acted{Dr.Act.shape{+a, +k, +v, +y, +z, +s, +s2, +s3}, +w}:
      +t8 = here.made(cx, t, lo, x, env0, fs, h)
      +t7 = here.real(cx, t, lo, x, env0, fs, h)
      Ki.p3.use(Kq.Yes(R.Cx.plain(x)), R.Shape.is(Fl.Atom.val(env, a), x, env, a, k, v, y, z, s, s2), R.Right(s3, x, env), Do.Does(Dr.Drive.run(1n+n0, cx, t, Dr.Acted{Dr.Act.shape{a, k, v, y, z, s, s2, s3}, w}, c), cx, x, N.Rank.of(g, t), p, env, fs), i,
        yes => i2 => r3 => Do.shape.does(Dr.Drive.guess(U32.to_nat(400), cx, Dr.St.act(cx, Dr.St.opened(s, y, z, k))),
          j => Dr.Plain.jump(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, j}, o, Te.run.shaped(n0, cx, t, s, a, k, v, y, z, j, w1, c), w2 => c2 => Te.run.next(n0, cx, t, s2, w2, c2))),
          _ => Te.run.next(n0, cx, t, s3, w, c), cx, x, N.Rank.of(g, t), p, env, fs,
          +j => (+t9: Dr.Fork = Dr.Fork.arm{a, k, j}; (+t6 = Dr.St.shaped(s, a, k, v, y, z, j); Ba.plain.does(w, cx, t, o3 => w13 => Dr.Driven.fork(t9, o3, Te.run.shaped(n0, cx, t, s, a, k, v, y, z, j, w13, c), w26 => c23 => Te.run.next(n0, cx, t, s2, w26, c23)), lo, x, N.Rank.of(g, t), p, env, fs, f, u3 => w13 => f12 => e12 => Do.early(Dr.Driven.fork(t9, Dr.Plain.code(cx, u3, t), Te.run.shaped(n0, cx, t, s, a, k, v, y, z, j, w13, c), w26 => c23 => Te.run.next(n0, cx, t, s2, w26, c23)), t, lo, w13, cx, x, N.Rank.of(g, t), p, env, fs, Ru.driven.fork(t9, Dr.Plain.code(cx, u3, t), Te.run.shaped(n0, cx, t, s, a, k, v, y, z, j, w13, c), w26 => c23 => Te.run.next(n0, cx, t, s2, w26, c23), t, lo, w13, went(n0, cx, t, t6, w13, c, lo, f12), w26 => c23 => f24 => g22 => Ru.run.go(n0, cx, t, Dr.World.next(cx, s2, w26), c23, lo, w13, Ru.next.of(w26, cx, s2, t, lo, w13, f24, g22))), own3 => Do.fork.does(Te.run.shaped(n0, cx, t, s, a, k, v, y, z, j, w13, c), R.Fork.way(t9, env), t9, Dr.Plain.code(cx, u3, t), w26 => c23 => Te.run.next(n0, cx, t, s2, w26, c23), t, lo, w13, cx, x, N.Rank.of(g, t), p, env, fs, {==}, went(n0, cx, t, t6, w13, c, lo, f12), w26 => c23 => f24 => went(n0, cx, t, s2, w26, c23, lo, f24), Ba.arm.paths(Fl.Atom.val(env, a), Te.run.shaped(n0, cx, t, s, a, k, v, y, z, j, w13, c), w26 => c23 => Te.run.next(n0, cx, t, s2, w26, c23), Dr.Plain.code(cx, u3, t), t, lo, cx, x, N.Rank.of(g, t), p, env0, env, fs, a, k, v, y, z, s, s2, j, i2, m, back.runs(cx, t, lo, x, g, p, env0, env, fs, h, m, yes, u3, w13, f12, e12, own3), (env2 => m2 => r2 => run.go(n0, cx, t, Dr.World.next(cx, t6, w13), c, lo, x, g, p, env0, env2, fs, h, m2, next.fine(w13, cx, t6, t, lo, f12), next.right(w13, cx, t6, x, env2, t7, t8, r2))), r2 => w2 => c2 => f2 => run.go(n0, cx, t, Dr.World.next(cx, s2, w2), c2, lo, x, g, p, env0, env, fs, h, m, next.fine(w2, cx, s2, t, lo, f2), next.right(w2, cx, s2, x, env, t7, t8, r2)))))))),
          run.go(n0, cx, t, Dr.World.next(cx, s3, w), c, lo, x, g, p, env0, env, fs, h, m, next.fine(w, cx, s3, t, lo, f), next.right(w, cx, s3, x, env, t7, t8, r3))))

# what the code c of the run r does
def driven.use(-r: Dr.Driven, +c: Fl.Code, +w2: Dr.World, +h2: Dr.Chooser, +cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, e: W.Driven.is(r, c, w2, h2), h: Do.Does(r, cx, x, q, p, env, fs)) -> Do.Code.does(c, w2, cx, x, q, p, env, fs):
  %e : Do.Does(_, cx, x, q, p, env, fs)
  h

def W.run.ok(n, cx, t, a, w, h, lo, after, f, c, w2, h2, e, x, real, made, own, calls, pl, env0, fs, start, takes, env, more, right, g, p):
  driven.use(Dr.Drive.run(n, cx, t, Dr.Acted{a, w}, h), c, w2, h2, cx, x, N.Rank.of(g, t), p, env, fs, e, run.go(n, cx, t, Dr.Acted{a, w}, h, lo, x, g, p, env0, env, fs, (real, (made, (after, (pl, (start, takes))))), more, f, right))(own)(calls)
