# Drive: what the code of a run does
# ==================================
#
# One lemma for each step of Drive.run, as in world_run.bend: what the code that the step
# writes does, from what the code after it does. The program has the blocks of the last
# world of the run, so it has those of each world before.

import Base
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./run_kit.bend as Kt
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_run.bend as Ru
import ./drive_ops.bend as Op
import ../../../Shared/proofs/nums.bend as Nu

# from the values env and the frames fs on, the code c, written on the way to the world w,
# does what K does in a block of the rank q that started where x does
def Code.does(-c: Fl.Code, -w: Dr.World, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Type:
  @+own: W.Todos.own(W.World.todos(w), cx, R.Cx.env(x)) -> @calls: W.Entries(R.Cx.env(x)) -> N.Runs(p, x, R.Cx.start(x), q, Fl.State{c, env, fs})

def Does(r: Dr.Driven, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Type:
  match r:
    case Dr.Driven{Some{c}, w, _}:
      Code.does(c, w, cx, x, q, p, env, fs)
    case Dr.Driven{None{}, _, _}:
      Unit

# what r does may rest on the blocks of a world w0 before it
def early(r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, +w0: Dr.World, +cx: Dr.Ctx, +x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, g: Ru.Driven.fits(r, t, lo, w0),
  k: @+o: W.Todos.own(W.World.todos(w0), cx, R.Cx.env(x)) -> Does(r, cx, x, q, p, env, fs)) -> Does(r, cx, x, q, p, env, fs):
  match r:
    case Dr.Driven{Some{+c}, +w, _}:
      own => calls => k(G.own.less(w0, w, cx, R.Cx.env(x), Ki.snd(W.World.fits(w, t, lo), W.World.grows(w0, w), g), own))(own)(calls)
    case Dr.Driven{None{}, _, _}:
      Unit{}

# Binds
# -----

def bind.stop(b: Dr.Bind, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -x: R.Cx, -n: Nat, -q: Nat, e: {Fl.State.step(Nil{}, Fl.State{Dr.Bind.code(b, c), env, fs}) == Fl.Step.stuck{} : Fl.Step}, k: N.Halts(x, fs)) ->
  N.End.right(Fl.State{Dr.Bind.code(b, c), env, fs}, x, n, q):
  match b:
    case Dr.Bind.op{_}:
      (e, k)
    case Dr.Bind.split{_, _}:
      (e, k)
    case Dr.Bind.unpair{_}:
      (e, k)
    case Dr.Bind.data{_}:
      (e, k)
    case Dr.Bind.rfl{_}:
      (e, k)
    case Dr.Bind.norm{_}:
      (e, k)

# K is stuck, and so is the bind
def bind.stuck(+b: Dr.Bind, r: Dr.Driven, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, -p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {R.Bind.ran(b, env) == R.Ran.stuck{} : R.Ran}, +k: N.Halts(x, fs)) -> Does(Dr.Driven.bind(b, r), cx, x, q, p, env, fs):
  match r:
    case Dr.Driven{Some{+c}, _, _}:
      own => calls => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Dr.Bind.code(b, c), env, fs}, bind.stop(b, c, env, fs, x, R.Cx.start(x), q, Op.bind.then(b, c, env, fs, Nil{}, R.Ran.stuck{}, e), k))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def bind.stays(b: Dr.Bind, -c: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> R.True(N.State.stays(Fl.State{Dr.Bind.code(b, c), env, fs})):
  match b:
    case Dr.Bind.op{_}:
      {==}
    case Dr.Bind.split{_, _}:
      {==}
    case Dr.Bind.unpair{_}:
      {==}
    case Dr.Bind.data{_}:
      {==}
    case Dr.Bind.rfl{_}:
      {==}
    case Dr.Bind.norm{_}:
      {==}

def bind.next(+b: Dr.Bind, r: Dr.Driven, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +env2: Fl.Val, +fs: List<&2, Fl.Frame>, +e: {R.Bind.ran(b, env) == R.Ran.ok{env2} : R.Ran},
  +v: R.Ever(x, Fs.State.words(Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}})), h: Does(r, cx, x, q, p, env2, fs)) -> Does(Dr.Driven.bind(b, r), cx, x, q, p, env, fs):
  match r:
    case Dr.Driven{Some{+c}, _, _}:
      own => calls => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Dr.Bind.code(b, c), env, fs}, Fl.State{c, env2, fs}, Op.bind.then(b, c, env, fs, Fs.Prog.blocks(p), R.Ran.ok{env2}, e), bind.stays(b, c, env, fs),
        (%Op.bind.words(b, c, env, fs) : R.Ever(x, _); v), h(own)(calls))
    case Dr.Driven{None{}, _, _}:
      Unit{}

# r: what the bind b does alone. The code after it goes on with the state s
def bind.does(r: R.Ran, +b: Dr.Bind, d: Dr.Driven, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, -s: Dr.St, +e: {R.Bind.ran(b, env) == r : R.Ran},
  +v: R.Ever(x, Fs.State.words(Fl.State{Dr.Bind.code(b, Fl.Code.stuck{}), env, Nil{}})), i: R.Ran.is(r, x, s),
  hs: N.Stands(x, fs), k: @+env2: Fl.Val -> @+e: {R.Bind.ran(b, env) == R.Ran.ok{env2} : R.Ran} -> @+h: R.Right(s, x, env2) -> Does(d, cx, x, q, p, env2, fs)) -> Does(Dr.Driven.bind(b, d), cx, x, q, p, env, fs):
  match r:
    case R.Ran.ok{+env2}:
      bind.next(b, d, cx, x, q, p, env, env2, fs, e, v, k(env2)(e)(i))
    case R.Ran.stuck{}:
      bind.stuck(b, d, cx, x, q, p, env, fs, e, (i, hs))
    case R.Ran.wrong{}:
      Empty.absurd(Does(Dr.Driven.bind(b, d), cx, x, q, p, env, fs), i)

# Tests of numbers
# ----------------

def If(b: Bool, A: Type, B: Type) -> Type:
  match b:
    case True{}:
      A
    case False{}:
      B

# u: the value of a. The code no comes when it is no number of the kind t
def guard.does(yes: Bool, r: Dr.Driven, +t: Nt.Num, +a: Fl.Atom, +no: Fl.Code, -cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>, +u: Fl.Val, +e: {Fl.Atom.val(env, a) == Some{u} : Maybe<&2, Fl.Val>}, +k: R.True(Fl.Val.is_term(u)),
  +y: {Fl.Val.is_num(t, u) == yes : Bool}, h: If(yes, Does(r, cx, x, q, p, env, fs), N.Runs(p, x, R.Cx.start(x), q, Fl.State{no, env, fs}))) -> Does(Dr.Driven.guard(t, a, no, r), cx, x, q, p, env, fs):
  match yes r:
    case True{} Dr.Driven{Some{+c}, _, _}:
      own => calls => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.num{t, a, c, no}, env, fs}, Fl.State{c, env, fs},
        Equal.trans(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.num{t, a, c, no}, env, fs}), Fl.Step.pick(Fl.Val.is_num(t, u), c, no, env, fs), Fl.Step.pick(True{}, c, no, env, fs),
          Op.num.then(t, a, c, no, env, fs, Fs.Prog.blocks(p), u, e, k), Equal.cong(Bool, Fl.Step, b => Fl.Step.pick(b, c, no, env, fs), Fl.Val.is_num(t, u), True{}, y)), {==}, Kt.ever.zero(x), h(own)(calls))
    case False{} Dr.Driven{Some{+c}, _, _}:
      own => calls => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Fl.Code.num{t, a, c, no}, env, fs}, Fl.State{no, env, fs},
        Equal.trans(Fl.Step, Fl.State.step(Fs.Prog.blocks(p), Fl.State{Fl.Code.num{t, a, c, no}, env, fs}), Fl.Step.pick(Fl.Val.is_num(t, u), c, no, env, fs), Fl.Step.pick(False{}, c, no, env, fs),
          Op.num.then(t, a, c, no, env, fs, Fs.Prog.blocks(p), u, e, k), Equal.cong(Bool, Fl.Step, b => Fl.Step.pick(b, c, no, env, fs), Fl.Val.is_num(t, u), False{}, y)), {==}, Kt.ever.zero(x), h)
    case _ Dr.Driven{None{}, _, _}:
      Unit{}

# Forks
# -----

# what the code does on the way w of a fork: r and r2 are its two branches, and o the code
# for a constructor with other fields
def Ways(w: R.Way, r: Dr.Driven, r2: Dr.Driven, -o: Fl.Code, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Type:
  match w:
    case R.Way.yes{env2}:
      Does(r, cx, x, q, p, env2, fs)
    case R.Way.no{}:
      Does(r2, cx, x, q, p, env, fs)
    case R.Way.other{}:
      N.Runs(p, x, R.Cx.start(x), q, Fl.State{o, env, fs})
    case R.Way.stuck{}:
      R.Stuck(x)
    case R.Way.wrong{}:
      Empty

def fork.stop(f: Dr.Fork, -o: Fl.Code, -c: Fl.Code, -d: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>, -x: R.Cx, -n: Nat, -q: Nat, e: {Fl.State.step(Nil{}, Fl.State{Dr.Fork.code(f, o, c, d), env, fs}) == Fl.Step.stuck{} : Fl.Step}, k: N.Halts(x, fs)) ->
  N.End.right(Fl.State{Dr.Fork.code(f, o, c, d), env, fs}, x, n, q):
  match f:
    case Dr.Fork.test{_, _, _}:
      (e, k)
    case Dr.Fork.mat{_, _}:
      (e, k)
    case Dr.Fork.arm{_, _, _}:
      (e, k)
    case Dr.Fork.num{_, _}:
      (e, k)

def fork.stays(f: Dr.Fork, -o: Fl.Code, -c: Fl.Code, -d: Fl.Code, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> R.True(N.State.stays(Fl.State{Dr.Fork.code(f, o, c, d), env, fs})):
  match f:
    case Dr.Fork.test{_, _, _}:
      {==}
    case Dr.Fork.mat{_, _}:
      {==}
    case Dr.Fork.arm{_, _, _}:
      {==}
    case Dr.Fork.num{_, _}:
      {==}

# w1, h1: the world and the choices after the first branch
def fork.of(w: R.Way, r2: Dr.Driven, +f: Dr.Fork, +o: Fl.Code, +c: Fl.Code, +w1: Dr.World, -h1: Dr.Chooser, -t: Dr.Tpl, -lo: Nat, +cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  +e: {R.Fork.way(f, env) == w : R.Way}, g: Ru.Driven.fits(r2, t, lo, w1), i: Ways(w, Dr.Driven{Some{c}, w1, h1}, r2, o, cx, x, q, p, env, fs), hs: N.Stands(x, fs)) -> Does(Dr.Driven.fork.of(f, o, c, r2), cx, x, q, p, env, fs):
  match w r2:
    case R.Way.yes{+env2} Dr.Driven{Some{+d}, +w2, _}:
      own => calls => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Dr.Fork.code(f, o, c, d), env, fs}, Fl.State{c, env2, fs}, Op.fork.then(f, o, c, d, env, fs, Fs.Prog.blocks(p), R.Way.yes{env2}, e), fork.stays(f, o, c, d, env, fs),
        (%Op.fork.words(f, o, c, d, env, fs) : R.Ever(x, _); Kt.ever.zero(x)), i(G.own.less(w1, w2, cx, R.Cx.env(x), Ki.snd(W.World.fits(w2, t, lo), W.World.grows(w1, w2), g), own))(calls))
    case R.Way.no{} Dr.Driven{Some{+d}, +w2, _}:
      own => calls => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Dr.Fork.code(f, o, c, d), env, fs}, Fl.State{d, env, fs}, Op.fork.then(f, o, c, d, env, fs, Fs.Prog.blocks(p), R.Way.no{}, e), fork.stays(f, o, c, d, env, fs),
        (%Op.fork.words(f, o, c, d, env, fs) : R.Ever(x, _); Kt.ever.zero(x)), i(own)(calls))
    case R.Way.other{} Dr.Driven{Some{+d}, +w2, _}:
      own => calls => Kt.step(p, x, R.Cx.start(x), q, Fl.State{Dr.Fork.code(f, o, c, d), env, fs}, Fl.State{o, env, fs}, Op.fork.then(f, o, c, d, env, fs, Fs.Prog.blocks(p), R.Way.other{}, e), fork.stays(f, o, c, d, env, fs),
        (%Op.fork.words(f, o, c, d, env, fs) : R.Ever(x, _); Kt.ever.zero(x)), i)
    case R.Way.stuck{} Dr.Driven{Some{+d}, +w2, _}:
      own => calls => Kt.end(p, x, R.Cx.start(x), q, Fl.State{Dr.Fork.code(f, o, c, d), env, fs}, fork.stop(f, o, c, d, env, fs, x, R.Cx.start(x), q, Op.fork.then(f, o, c, d, env, fs, Nil{}, R.Way.stuck{}, e), (i, hs)))
    case R.Way.wrong{} Dr.Driven{Some{+d}, +w2, +h2}:
      Empty.absurd(Does(Dr.Driven{Some{Dr.Fork.code(f, o, c, d)}, w2, h2}, cx, x, q, p, env, fs), i)
    case _ Dr.Driven{None{}, _, _}:
      Unit{}

# the same, before the second branch is written: next
def Paths(w: R.Way, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -o: Fl.Code, -t: Dr.Tpl, -lo: Nat, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>) -> Type:
  match w:
    case R.Way.yes{env2}:
      Does(r, cx, x, q, p, env2, fs)
    case R.Way.no{}:
      @+w: Dr.World -> @+h: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Does(next(w, h), cx, x, q, p, env, fs)
    case R.Way.other{}:
      N.Runs(p, x, R.Cx.start(x), q, Fl.State{o, env, fs})
    case R.Way.stuck{}:
      R.Stuck(x)
    case R.Way.wrong{}:
      Empty

def paths.ways(w: R.Way, -r: Dr.Driven, -next: Dr.World -> Dr.Chooser -> Dr.Driven, -o: Fl.Code, -t: Dr.Tpl, -lo: Nat, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, +w1: Dr.World, +h1: Dr.Chooser, f: W.World.fits(w1, t, lo),
  i: Paths(w, r, next, o, t, lo, cx, x, q, p, env, fs)) -> Ways(w, r, next(w1, h1), o, cx, x, q, p, env, fs):
  match w:
    case R.Way.yes{_}:
      i
    case R.Way.no{}:
      i(w1)(h1)(f)
    case R.Way.other{}:
      i
    case R.Way.stuck{}:
      i
    case R.Way.wrong{}:
      i

def fork.does(r: Dr.Driven, +w: R.Way, +f: Dr.Fork, +o: Fl.Code, next: Dr.World -> Dr.Chooser -> Dr.Driven, +t: Dr.Tpl, +lo: Nat, -w0: Dr.World, +cx: Dr.Ctx, +x: R.Cx, -q: Nat, +p: Fs.Prog, +env: Fl.Val, +fs: List<&2, Fl.Frame>,
  +e: {R.Fork.way(f, env) == w : R.Way}, g: Ru.Driven.fits(r, t, lo, w0), g2: @+w: Dr.World -> @+h: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Ru.Driven.fits(next(w, h), t, lo, w),
  i: Paths(w, r, next, o, t, lo, cx, x, q, p, env, fs), hs: N.Stands(x, fs)) -> Does(Dr.Driven.fork(f, o, r, next), cx, x, q, p, env, fs):
  match r:
    case Dr.Driven{Some{+c}, +w1, +h1}:
      (+f1, _) = g
      fork.of(w, next(w1, h1), f, o, c, w1, h1, t, lo, cx, x, q, p, env, fs, e, g2(w1)(h1)(f1), paths.ways(w, Dr.Driven{Some{c}, w1, h1}, next, o, t, lo, cx, x, q, p, env, fs, w1, h1, f1, i), hs)
    case Dr.Driven{None{}, _, _}:
      Unit{}

# Other steps
# -----------

def chosen.does(r: Dr.Chosen, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, h: R.Right(yes, x, env), g: R.Right(no, x, env),
  k: @+s: Dr.St -> @+h: Dr.Chooser -> @r: R.Right(s, x, env) -> Does(next(s, h), cx, x, q, p, env, fs)) -> Does(Dr.Chosen.go(r, yes, no, next), cx, x, q, p, env, fs):
  match r:
    case Dr.Chosen{True{}, +h1}:
      k(yes)(h1)(h)
    case Dr.Chosen{False{}, +h1}:
      k(no)(h1)(g)

def shape.if(small: Bool, +n: Nat, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, h: @+n: Nat -> Does(yes(n), cx, x, q, p, env, fs), g: Does(no(Unit{}), cx, x, q, p, env, fs)) ->
  Does(Dr.Shape.if(small, n, yes, no), cx, x, q, p, env, fs):
  match small:
    case True{}:
      h(n)
    case False{}:
      g

def shape.does(r: Maybe<&2, Nat>, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, -cx: Dr.Ctx, -x: R.Cx, -q: Nat, -p: Fs.Prog, -env: Fl.Val, -fs: List<&2, Fl.Frame>, h: @+n: Nat -> Does(yes(n), cx, x, q, p, env, fs), g: Does(no(Unit{}), cx, x, q, p, env, fs)) ->
  Does(Dr.Shape.then(r, yes, no), cx, x, q, p, env, fs):
  match r:
    case Some{+n}:
      shape.if(Nat.is_lt(n, Nu.n16()), n, yes, no, cx, x, q, p, env, fs, h, g)
    case None{}:
      g
