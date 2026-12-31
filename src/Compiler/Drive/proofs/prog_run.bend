# Programs: the jumps that the optimizer writes
# =============================================
#
# Each jump in the code of a block goes to a block that the World has, or to the calls of a
# def of which the optimizer knows; and it gives as many values as this block takes. A frame has
# a block of the World too, and one value less than this block takes. One lemma for each step of Drive.run. w0: the world before the run.

import Base
import ../../shared.bend as Cfg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./world_run.bend as U
import ./val_num.bend as Nu
import ./act_push.bend as Pu
import ../../../Shared/proofs/nums.bend as Nms

# Jumps
# -----

# a jump to f with the values as
def Jump.to(-f: Nt.Fn, -as: List<&2, Fl.Atom>, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  N.Alt(Sigma<&2, &2, Nat, u => Sigma<&2, &2, Dr.Tpl, h => R.P3({f == Dr.Ctx.fn(cx, u) : Nt.Fn}, {W.Todos.find(td, u) == Some{h} : Maybe<&2, Dr.Tpl>}, R.True(Dr.Tpl.takes(h, as)))>>,
    Sigma<&2, &2, List<&2, Word(8n)>, k => R.P2({f == Nt.Fn.call(k) : Nt.Fn}, R.True(Dr.Info.takes(Dr.Ctx.info(cx, k), as)))>)

# a frame of f with the values as
def Push.to(-f: Nt.Fn, -as: List<&2, Fl.Atom>, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  Sigma<&2, &2, Nat, u => Sigma<&2, &2, Dr.Tpl, h => R.P3({f == Dr.Ctx.fn(cx, u) : Nt.Fn}, {W.Todos.find(td, u) == Some{h} : Maybe<&2, Dr.Tpl>}, Pu.Fine(h, as))>>

# all jumps and frames of c. td: the blocks of the world
def Code.to(c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  match c:
    case Fl.Code.op{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.push{f, as, d}:
      R.P2(Push.to(f, as, cx, td), Code.to(d, cx, td))
    case Fl.Code.open{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.split{_, _, d}:
      Code.to(d, cx, td)
    case Fl.Code.unpair{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.pair{_, _, d}:
      Code.to(d, cx, td)
    case Fl.Code.data{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.rfl{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.mat{_, _, h, m}:
      R.P2(Code.to(h, cx, td), Code.to(m, cx, td))
    case Fl.Code.norm{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.arm{_, _, _, h, o, m}:
      R.P3(Code.to(h, cx, td), Code.to(o, cx, td), Code.to(m, cx, td))
    case Fl.Code.more{_, h, m}:
      R.P2(Code.to(h, cx, td), Code.to(m, cx, td))
    case Fl.Code.num{_, _, h, m}:
      R.P2(Code.to(h, cx, td), Code.to(m, cx, td))
    case Fl.Code.test{_, _, _, h, m}:
      R.P2(Code.to(h, cx, td), Code.to(m, cx, td))
    case Fl.Code.len{_, h, m}:
      R.P2(Code.to(h, cx, td), Code.to(m, cx, td))
    case Fl.Code.at{_, _, _, h, m}:
      R.P2(Code.to(h, cx, td), Code.to(m, cx, td))
    case Fl.Code.put{_, _, _, _, h, m}:
      R.P2(Code.to(h, cx, td), Code.to(m, cx, td))
    case Fl.Code.jump{f, as}:
      Jump.to(f, as, cx, td)
    case _:
      Unit

# w2 has the blocks of w, and its numbers go down
def More(-w: Dr.World, -w2: Dr.World, -lo: Nat) -> Data:
  R.P2(W.World.grows(w, w2), R.True(W.Todos.go_down(W.World.todos(w2), Dr.World.count(w2), lo)))

def jump.own(+w: Dr.World, +w2: Dr.World, +lo: Nat, +m: More(w, w2, lo), -f: Nt.Fn, -as: List<&2, Fl.Atom>, -cx: Dr.Ctx,
  h: Sigma<&2, &2, Nat, u => Sigma<&2, &2, Dr.Tpl, h => R.P3({f == Dr.Ctx.fn(cx, u) : Nt.Fn}, {W.Todos.find(W.World.todos(w), u) == Some{h} : Maybe<&2, Dr.Tpl>}, R.True(Dr.Tpl.takes(h, as)))>>) -> Jump.to(f, as, cx, W.World.todos(w2)):
  (g, d) = m
  match h:
    case (+u, (+t, (a, (b, c)))):
      (True{}, (u, (t, (a, (G.find.more(w, w2, lo, u, t, g, d, b), c)))))

def jump.more(+w: Dr.World, +w2: Dr.World, +lo: Nat, +m: More(w, w2, lo), -f: Nt.Fn, -as: List<&2, Fl.Atom>, -cx: Dr.Ctx, h: Jump.to(f, as, cx, W.World.todos(w))) -> Jump.to(f, as, cx, W.World.todos(w2)):
  match h:
    case (True{}, a):
      jump.own(w, w2, lo, m, f, as, cx, a)
    case (False{}, a):
      (False{}, a)

def push.more(+w: Dr.World, +w2: Dr.World, +lo: Nat, +m: More(w, w2, lo), -f: Nt.Fn, -as: List<&2, Fl.Atom>, -cx: Dr.Ctx, h: Push.to(f, as, cx, W.World.todos(w))) -> Push.to(f, as, cx, W.World.todos(w2)):
  (g, d) = m
  match h:
    case (+u, (+t, (a, (b, c)))):
      (u, (t, (a, (G.find.more(w, w2, lo, u, t, g, d, b), c))))

# what is true of the jumps and the frames stays so when the world grows
def code.more(c: Fl.Code, +w: Dr.World, +w2: Dr.World, +lo: Nat, +m: More(w, w2, lo), -cx: Dr.Ctx, h: Code.to(c, cx, W.World.todos(w))) -> Code.to(c, cx, W.World.todos(w2)):
  match c:
    case Fl.Code.op{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.push{f, as, d}:
      (i, j) = h
      (push.more(w, w2, lo, m, f, as, cx, i), code.more(d, w, w2, lo, m, cx, j))
    case Fl.Code.open{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.split{_, _, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.unpair{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.pair{_, _, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.data{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.rfl{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.norm{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.mat{_, _, a, b}:
      (i, j) = h
      (code.more(a, w, w2, lo, m, cx, i), code.more(b, w, w2, lo, m, cx, j))
    case Fl.Code.more{_, a, b}:
      (i, j) = h
      (code.more(a, w, w2, lo, m, cx, i), code.more(b, w, w2, lo, m, cx, j))
    case Fl.Code.num{_, _, a, b}:
      (i, j) = h
      (code.more(a, w, w2, lo, m, cx, i), code.more(b, w, w2, lo, m, cx, j))
    case Fl.Code.test{_, _, _, a, b}:
      (i, j) = h
      (code.more(a, w, w2, lo, m, cx, i), code.more(b, w, w2, lo, m, cx, j))
    case Fl.Code.len{_, a, b}:
      (i, j) = h
      (code.more(a, w, w2, lo, m, cx, i), code.more(b, w, w2, lo, m, cx, j))
    case Fl.Code.at{_, _, _, a, b}:
      (i, j) = h
      (code.more(a, w, w2, lo, m, cx, i), code.more(b, w, w2, lo, m, cx, j))
    case Fl.Code.put{_, _, _, _, a, b}:
      (i, j) = h
      (code.more(a, w, w2, lo, m, cx, i), code.more(b, w, w2, lo, m, cx, j))
    case Fl.Code.arm{_, _, _, a, o, b}:
      (i, (l, j)) = h
      (code.more(a, w, w2, lo, m, cx, i), (code.more(o, w, w2, lo, m, cx, l), code.more(b, w, w2, lo, m, cx, j)))
    case Fl.Code.jump{f, as}:
      jump.more(w, w2, lo, m, f, as, cx, h)
    case Fl.Code.ret{_}:
      Unit{}
    case Fl.Code.eval{_}:
      Unit{}
    case Fl.Code.app{_, _, _}:
      Unit{}
    case Fl.Code.apply{_, _, _}:
      Unit{}
    case Fl.Code.min{_, _}:
      Unit{}
    case Fl.Code.stuck{}:
      Unit{}

# What each step gives
# --------------------

# the code c, written on the way to the world w. w0: the world before
def Good(-c: Fl.Code, -w: Dr.World, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  R.P3(W.World.fits(w, t, lo), W.World.grows(w0, w), Code.to(c, cx, W.World.todos(w)))

def Coded.good(r: Dr.Coded, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Coded{Some{c}, w}:
      Good(c, w, cx, t, lo, w0)
    case Dr.Coded{None{}, _}:
      Unit

def Driven.good(r: Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Driven{Some{c}, w, _}:
      Good(c, w, cx, t, lo, w0)
    case Dr.Driven{None{}, _, _}:
      Unit

# the numbers of a world that fits go down
def fits.down(w: Dr.World, -t: Dr.Tpl, -lo: Nat, h: W.World.fits(w, t, lo)) -> R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)):
  match w:
    case Dr.World{_, _, _, _, _}:
      (a, _) = h
      a

def more.of(+w: Dr.World, +w2: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w2, t, lo), g: W.World.grows(w, w2)) -> More(w, w2, lo):
  (g, fits.down(w2, t, lo, f))

# more facts of a world before are true of one before that
def good.from(-c: Fl.Code, -w: Dr.World, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -a: Dr.World, -b: Dr.World, g: W.World.grows(a, b), h: Good(c, w, cx, t, lo, b)) -> Good(c, w, cx, t, lo, a):
  (x, (y, z)) = h
  (x, (G.grows.trans(a, b, w, g, y), z))

def coded.from(r: Dr.Coded, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -a: Dr.World, -b: Dr.World, g: W.World.grows(a, b), h: Coded.good(r, cx, t, lo, b)) -> Coded.good(r, cx, t, lo, a):
  match r:
    case Dr.Coded{Some{c}, w}:
      good.from(c, w, cx, t, lo, a, b, g, h)
    case Dr.Coded{None{}, _}:
      Unit{}

def driven.from(r: Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -a: Dr.World, -b: Dr.World, g: W.World.grows(a, b), h: Driven.good(r, cx, t, lo, b)) -> Driven.good(r, cx, t, lo, a):
  match r:
    case Dr.Driven{Some{c}, w, _}:
      good.from(c, w, cx, t, lo, a, b, g, h)
    case Dr.Driven{None{}, _, _}:
      Unit{}

# Templates
# ---------

# go on once the template h has a number
def placed.then(r: Dr.Placed, +cx: Dr.Ctx, next: Nt.Fn -> Dr.World -> Dr.Coded, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, +w: Dr.World, p: F.Placed.fits(r, h, t, lo, w),
  k: @+u: Nat -> @+w2: Dr.World -> @+f: W.World.fits(w2, t, lo) -> @+g: W.World.grows(w, w2) -> @+e: {W.Todos.find(W.World.todos(w2), u) == Some{h} : Maybe<&2, Dr.Tpl>} -> Coded.good(next(Dr.Ctx.fn(cx, u), w2), cx, t, lo, w2)) ->
  Coded.good(Dr.Placed.then(r, cx, next), cx, t, lo, w):
  match r:
    case Dr.Placed{+u, +w2}:
      match p:
        case (+f, (+g, e)):
          coded.from(next(Dr.Ctx.fn(cx, u), w2), cx, t, lo, w, w2, g, k(u, w2, f, g, e))

# Ends
# ----

def push.codes(~limits: Cfg.Limits, ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +c: Fl.Code, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +q: Pu.Pushes.all(ps), +f: W.World.fits(w, t, lo), +j: Code.to(c, cx, W.World.todos(w))) -> Coded.good(Dr.Push.codes(~limits, ps, cx, c, w), cx, t, lo, w):
  match ps:
    case Nil{}:
      (f, (G.grows.refl(w), j))
    case Con{Dr.Push{+h, +as}, +rest}:
      Ki.p2.use(Pu.Fine(h, as), Pu.Pushes.all(rest), Coded.good(Dr.Push.codes(~limits, Con{Dr.Push{h, as}, rest}, cx, c, w), cx, t, lo, w), q, +q1 => +q2 =>
        placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, rest, cx, Fl.Code.push{u, as, c}, w2), h, t, lo, w, F.place.go(~limits, w, h, t, lo, f),
          u => w2 => f2 => g2 => e => push.codes(~limits, rest, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, c}, w2, t, lo, q2, f2, ((u, (h, ({==}, (e, q1)))), code.more(c, w, w2, lo, more.of(w, w2, t, lo, f2, g2), cx, j)))))

def coded.if(ok: Bool, -w: Dr.World, -next: Dr.World -> Dr.Coded, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: R.True(ok) -> Coded.good(next(w), cx, t, lo, w0)) -> Coded.good(Dr.Coded.if(ok, w, next), cx, t, lo, w0):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      k({==})

def end.code(~limits: Cfg.Limits, e: Dr.End, +ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +q: Pu.Pushes.all(ps), +qe: Pu.End.fine(e), +f: W.World.fits(w, t, lo)) -> Coded.good(Dr.End.code(~limits, e, ps, cx, w), cx, t, lo, w):
  match e:
    case Dr.End.ret{+a}:
      push.codes(~limits, ps, cx, Fl.Code.ret{a}, w, t, lo, q, f, Unit{})
    case Dr.End.eval{+a}:
      push.codes(~limits, ps, cx, Fl.Code.eval{a}, w, t, lo, q, f, Unit{})
    case Dr.End.app{+d, +g, +x}:
      push.codes(~limits, ps, cx, Fl.Code.app{d, g, x}, w, t, lo, q, f, Unit{})
    case Dr.End.min{+a, +b}:
      push.codes(~limits, ps, cx, Fl.Code.min{a, b}, w, t, lo, q, f, Unit{})
    case Dr.End.call{+k, +as}:
      coded.if(Dr.Info.takes(Dr.Ctx.info(cx, k), as), w, w1 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w1), cx, t, lo, w,
        ok => push.codes(~limits, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w, t, lo, q, f, (False{}, (k, ({==}, ok)))))
    case Dr.End.goto{+h, +as}:
      coded.if(Dr.Tpl.takes(h, as), w, w1 => Dr.Placed.then(Dr.World.place(~limits, w1, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2)), cx, t, lo, w,
        +ok => placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2), h, t, lo, w, F.place.go(~limits, w, h, t, lo, f),
          u => w2 => f2 => g2 => e2 => push.codes(~limits, ps, cx, Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, w2, t, lo, q, f2, (True{}, (u, (h, ({==}, (e2, ok))))))))
    case Dr.End.box{+h, +as}:
      placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.push{u, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2), h, t, lo, w, F.place.go(~limits, w, h, t, lo, f),
        u => w2 => f2 => g2 => e2 => push.codes(~limits, ps, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2, t, lo, q, f2, ((u, (h, ({==}, (e2, qe)))), Unit{})))
    case Dr.End.stuck{}:
      (f, (G.grows.refl(w), Unit{}))
    case Dr.End.none{}:
      Unit{}

def coded.driven(r: Dr.Coded, -h: Dr.Chooser, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Coded.good(r, cx, t, lo, w0)) -> Driven.good(Dr.Coded.driven(r, h), cx, t, lo, w0):
  match r:
    case Dr.Coded{Some{_}, _}:
      k
    case Dr.Coded{None{}, _}:
      Unit{}

# Codes around codes
# ------------------

def bind.to(b: Dr.Bind, -c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, h: Code.to(c, cx, td)) -> Code.to(Dr.Bind.code(b, c), cx, td):
  match b:
    case Dr.Bind.op{_}:
      h
    case Dr.Bind.split{_, _}:
      h
    case Dr.Bind.unpair{_}:
      h
    case Dr.Bind.data{_}:
      h
    case Dr.Bind.rfl{_}:
      h
    case Dr.Bind.norm{_}:
      h

def driven.bind(+b: Dr.Bind, r: Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Driven.good(r, cx, t, lo, w0)) -> Driven.good(Dr.Driven.bind(b, r), cx, t, lo, w0):
  match r:
    case Dr.Driven{Some{c}, w, _}:
      (f, (g, j)) = k
      (f, (g, bind.to(b, c, cx, W.World.todos(w), j)))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def driven.held(b: Maybe<&2, Dr.Bind>, r: Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Driven.good(r, cx, t, lo, w0)) -> Driven.good(Dr.Driven.held(b, r), cx, t, lo, w0):
  match b:
    case None{}:
      k
    case Some{+o}:
      driven.bind(o, r, cx, t, lo, w0, k)

# no: the code that goes to the plain version, written at the world w1
def driven.guard(-u: Nt.Num, -a: Fl.Atom, +no: Fl.Code, r: Dr.Driven, -cx: Dr.Ctx, +t: Dr.Tpl, +lo: Nat, +w1: Dr.World, j: Code.to(no, cx, W.World.todos(w1)), k: Driven.good(r, cx, t, lo, w1)) -> Driven.good(Dr.Driven.guard(u, a, no, r), cx, t, lo, w1):
  match r:
    case Dr.Driven{Some{c}, +w, _}:
      (+f, (+g, i)) = k
      (f, (g, (i, code.more(no, w1, w, lo, more.of(w1, w, t, lo, f, g), cx, j))))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def fork.to(f: Dr.Fork, -o: Fl.Code, -h: Fl.Code, -m: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, a: Code.to(o, cx, td), b: Code.to(h, cx, td), c: Code.to(m, cx, td)) -> Code.to(Dr.Fork.code(f, o, h, m), cx, td):
  match f:
    case Dr.Fork.test{_, _, _}:
      (b, c)
    case Dr.Fork.mat{_, _}:
      (b, c)
    case Dr.Fork.arm{_, _, _}:
      (b, (a, c))
    case Dr.Fork.num{_, _}:
      (b, c)

# the second way, after the first one gave the code c at the world w
def fork.of(+f: Dr.Fork, +o: Fl.Code, +c: Fl.Code, r: Dr.Driven, -cx: Dr.Ctx, +t: Dr.Tpl, +lo: Nat, -w0: Dr.World, +w: Dr.World, y: W.World.grows(w0, w), a: Code.to(o, cx, W.World.todos(w)), b: Code.to(c, cx, W.World.todos(w)), k: Driven.good(r, cx, t, lo, w)) ->
  Driven.good(Dr.Driven.fork.of(f, o, c, r), cx, t, lo, w0):
  match r:
    case Dr.Driven{Some{+d}, +w2, _}:
      (+g, (+q, j)) = k
      (g, (G.grows.trans(w0, w, w2, y, q), fork.to(f, o, c, d, cx, W.World.todos(w2), code.more(o, w, w2, lo, more.of(w, w2, t, lo, g, q), cx, a), code.more(c, w, w2, lo, more.of(w, w2, t, lo, g, q), cx, b), j)))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def driven.fork(+f: Dr.Fork, +o: Fl.Code, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -cx: Dr.Ctx, +t: Dr.Tpl, +lo: Nat, +w0: Dr.World, a: Code.to(o, cx, W.World.todos(w0)), h: Driven.good(r, cx, t, lo, w0),
  k: @+w: Dr.World -> @+h: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Driven.good(next(w, h), cx, t, lo, w)) -> Driven.good(Dr.Driven.fork(f, o, r, next), cx, t, lo, w0):
  match r:
    case Dr.Driven{Some{+c}, +w, +h1}:
      (+x, (+y, z)) = h
      fork.of(f, o, c, next(w, h1), cx, t, lo, w0, w, y, code.more(o, w0, w, lo, more.of(w0, w, t, lo, x, y), cx, a), z, k(w, h1, x))
    case Dr.Driven{None{}, _, _}:
      Unit{}

# The plain version of a block
# ----------------------------

def levels.length(n: Nat, +i: Nat) -> {List.length(&2, Fl.Atom, Dr.Levels.of(n, i)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Fl.Atom, Dr.Levels.of(p, 1n+i)), p, levels.length(p, 1n+i))

def plain.vals(t: Dr.Tab) -> {Dr.Tab.vals(t) == Dr.Tab.vals(Dr.Tab.plain(t)) : Nat}:
  match t:
    case Dr.Tab{_, _, _}:
      {==}

def plain.takes.of(w: Fl.Way, b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +as: List<&2, Fl.Atom>, h: R.True(Nat.is_eq(List.length(&2, Fl.Atom, as), Dr.Tab.vals(Dr.Tab.plain(t2))))) -> R.True(Dr.Tpl.takes(Dr.Tpl.plain(Dr.Tpl{w, b, t2, sl}), as)):
  match w b:
    case Fl.Way.frame{} Dr.Body.go{_, _, _, _}:
      h
    case Fl.Way.frame{} Dr.Body.fun{_, _}:
      h
    case Fl.Way.frame{} Dr.Body.pap{_, _, _}:
      h
    case Fl.Way.frame{} Dr.Body.args{_, _}:
      h
    case Fl.Way.frame{} Dr.Body.frs{_}:
      h
    case Fl.Way.run{} _:
      h
    case Fl.Way.fun{_} _:
      h
    case Fl.Way.exp{} _:
      h

def plain.takes(t: Dr.Tpl) -> R.True(Dr.Tpl.takes(Dr.Tpl.plain(t), Dr.Levels.of(Dr.Tpl.count(t), 0n))):
  match t:
    case Dr.Tpl{+w, +b, +t2, +sl}:
      plain.takes.of(w, b, t2, sl, Dr.Levels.of(Dr.Tab.vals(t2), 0n),
        (%plain.vals(t2) : R.True(Nat.is_eq(List.length(&2, Fl.Atom, Dr.Levels.of(Dr.Tab.vals(t2), 0n)), _));
          %Equal.sym(Nat, List.length(&2, Fl.Atom, Dr.Levels.of(Dr.Tab.vals(t2), 0n)), Dr.Tab.vals(t2), levels.length(Dr.Tab.vals(t2), 0n)) : R.True(Nat.is_eq(_, Dr.Tab.vals(t2))); Nu.nat.same(Dr.Tab.vals(t2))))

# the jump to the plain version of t, which is the block u
def plain.to(-cx: Dr.Ctx, +u: Nat, +t: Dr.Tpl, -td: List<&2, Dr.Todo>, e: {W.Todos.find(td, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}) -> Code.to(Dr.Plain.code(cx, u, t), cx, td):
  (True{}, (u, (Dr.Tpl.plain(t), ({==}, (e, plain.takes(t))))))

# go on at the world with the plain version of t, which is the block u
def plain.at(+cx: Dr.Ctx, +t: Dr.Tpl, next: Fl.Code -> Dr.World -> Dr.Driven, -lo: Nat, -w0: Dr.World, +v: Nat, +ms: Dr.Memos, +td: List<&2, Dr.Todo>, +z: Nat, +u: Nat,
  f: R.True(W.Todos.go_down(td, v, lo)), m: W.Memos.fit(ms, td), +e: {W.Todos.find(td, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}, g: W.World.grows(w0, Dr.World{v, ms, td, z, Some{u}}),
  k: @+c: Fl.Code -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @j: Code.to(c, cx, W.World.todos(w)) -> Driven.good(next(c, w), cx, t, lo, w)) -> Driven.good(next(Dr.Plain.code(cx, u, t), Dr.World{v, ms, td, z, Some{u}}), cx, t, lo, w0):
  driven.from(next(Dr.Plain.code(cx, u, t), Dr.World{v, ms, td, z, Some{u}}), cx, t, lo, w0, Dr.World{v, ms, td, z, Some{u}}, g, k(Dr.Plain.code(cx, u, t), Dr.World{v, ms, td, z, Some{u}}, (f, (m, e)), plain.to(cx, u, t, td, e)))

def plain.new(r: Dr.Placed, +cx: Dr.Ctx, +t: Dr.Tpl, next: Fl.Code -> Dr.World -> Dr.Driven, -lo: Nat, -w0: Dr.World, p: F.Placed.fits(r, Dr.Tpl.plain(t), t, lo, w0),
  k: @+c: Fl.Code -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @j: Code.to(c, cx, W.World.todos(w)) -> Driven.good(next(c, w), cx, t, lo, w)) -> Driven.good(Dr.Plain.new(r, cx, t, next), cx, t, lo, w0):
  match r:
    case Dr.Placed{+u, Dr.World{+v, +ms, +td, +z, pl}}:
      match p:
        case ((a, (b, _)), (g, e)):
          plain.at(cx, t, next, lo, w0, v, ms, td, z, u, a, b, e, g, k)

def plain.jump(~limits: Cfg.Limits, w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, next: Fl.Code -> Dr.World -> Dr.Driven, +lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w),
  k: @+c: Fl.Code -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @j: Code.to(c, cx, W.World.todos(w)) -> Driven.good(next(c, w), cx, t, lo, w)) -> Driven.good(Dr.Plain.jump(~limits, w, cx, t, next), cx, t, lo, w0):
  match w:
    case Dr.World{+u, +ms, +td, +z, Some{+p}}:
      (a, (b, e)) = f
      plain.at(cx, t, next, lo, w0, u, ms, td, z, p, a, b, e, g, k)
    case Dr.World{+u, +ms, +td, +z, None{}}:
      plain.new(Dr.World.place(~limits, Dr.World{u, ms, td, z, None{}}, Dr.Tpl.plain(t)), cx, t, next, lo, w0, U.place(~limits, Dr.World{u, ms, td, z, None{}}, Dr.Tpl.plain(t), t, lo, w0, f, g), k)

# Steps
# -----

def held.then(r: Dr.Held, -next: Maybe<&2, Dr.Bind> -> Dr.St -> Dr.World -> Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, h: U.Held.fits(r, t, lo, w0),
  k: @+b: Maybe<&2, Dr.Bind> -> @+s: Dr.St -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @g: W.World.grows(w0, w) -> Driven.good(next(b, s, w), cx, t, lo, w0)) -> Driven.good(Dr.Held.then(r, next), cx, t, lo, w0):
  match r:
    case Dr.Held{+b, +s, +w}:
      (f, g) = h
      k(b, s, w, f, g)

def chosen.go(r: Dr.Chosen, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World,
  k: @+s: Dr.St -> @+h: Dr.Chooser -> Driven.good(next(s, h), cx, t, lo, w0)) -> Driven.good(Dr.Chosen.go(r, yes, no, next), cx, t, lo, w0):
  match r:
    case Dr.Chosen{False{}, +h}:
      k(no, h)
    case Dr.Chosen{True{}, +h}:
      k(yes, h)

def shape.if(small: Bool, +n: Nat, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, y: @+n: Nat -> Driven.good(yes(n), cx, t, lo, w0), z: Driven.good(no(Unit{}), cx, t, lo, w0)) ->
  Driven.good(Dr.Shape.if(small, n, yes, no), cx, t, lo, w0):
  match small:
    case False{}:
      z
    case True{}:
      y(n)

def shape.then(r: Maybe<&2, Nat>, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, y: @+n: Nat -> Driven.good(yes(n), cx, t, lo, w0), z: Driven.good(no(Unit{}), cx, t, lo, w0)) ->
  Driven.good(Dr.Shape.then(r, yes, no), cx, t, lo, w0):
  match r:
    case None{}:
      z
    case Some{+n}:
      shape.if(Nat.is_lt(n, Nms.n16()), n, yes, no, cx, t, lo, w0, y, z)

# The run
# -------

def run.go(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, r: Dr.Acted, +h: Dr.Chooser, +lo: Nat, +w0: Dr.World, f: U.Acted.fits(r, t, lo, w0), +q: Pu.Acted.fine(r)) -> Driven.good(Dr.Drive.run(~limits, n, cx, t, r, h), cx, t, lo, w0):
  match n r:
    case 0n Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      (a, b) = f
      Ki.p2.use(Pu.Pushes.all(ps), Pu.End.fine(e), Driven.good(Dr.Coded.driven(Dr.End.code(~limits, e, ps, cx, w), h), cx, t, lo, w0), q, +q1 => +q2 =>
        coded.driven(Dr.End.code(~limits, e, ps, cx, w), h, cx, t, lo, w0, coded.from(Dr.End.code(~limits, e, ps, cx, w), cx, t, lo, w0, w, b, end.code(~limits, e, ps, cx, w, t, lo, q1, q2, a))))
    case 1n+p Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      (a, b) = f
      Ki.p2.use(Pu.Pushes.all(ps), Pu.End.fine(e), Driven.good(Dr.Coded.driven(Dr.End.code(~limits, e, ps, cx, w), h), cx, t, lo, w0), q, +q1 => +q2 =>
        coded.driven(Dr.End.code(~limits, e, ps, cx, w), h, cx, t, lo, w0, coded.from(Dr.End.code(~limits, e, ps, cx, w), cx, t, lo, w0, w, b, end.code(~limits, e, ps, cx, w, t, lo, q1, q2, a))))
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
    case 1n+(+p) Dr.Acted{Dr.Act.step{+s}, +w}:
      (a, b) = f
      run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h, lo, w0, U.next.of(~limits, w, cx, s, t, lo, w0, a, b), Pu.ok.World.next(~limits, cx, s, w))
    case 1n+(+p) Dr.Acted{Dr.Act.bind{+o, +s}, +w}:
      (a, b) = f
      driven.bind(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), cx, t, lo, w0, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h, lo, w0, U.next.of(~limits, w, cx, s, t, lo, w0, a, b), Pu.ok.World.next(~limits, cx, s, w)))
    case 1n+(+p) Dr.Acted{Dr.Act.hold{+k, +as, +i, +nd, +s}, +w}:
      (a, b) = f
      held.then(Dr.Placed.held(Dr.World.place(~limits, w, k), cx, k, as, i, nd, s), o => s2 => w2 => Dr.Driven.held(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h)), cx, t, lo, w0,
        U.placed.held(Dr.World.place(~limits, w, k), cx, k, as, i, nd, s, t, lo, w0, U.place(~limits, w, k, t, lo, w0, a, b)),
        o => s2 => w2 => f2 => g2 => driven.held(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h), cx, t, lo, w0, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h, lo, w0, U.next.of(~limits, w2, cx, s2, t, lo, w0, f2, g2), Pu.ok.World.next(~limits, cx, s2, w2))))
    case 1n+(+p) Dr.Acted{Dr.Act.guard{+u, +x, +s}, +w}:
      (a, b) = f
      plain.jump(~limits, w, cx, t, c => w2 => Dr.Driven.guard(u, x, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h)), lo, w0, a, b,
        c => w2 => f2 => j => driven.guard(u, x, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h), cx, t, lo, w2, j, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h, lo, w2, U.next.of(~limits, w2, cx, s, t, lo, w2, f2, G.grows.refl(w2)), Pu.ok.World.next(~limits, cx, s, w2))))
    case 1n+(+p) Dr.Acted{Dr.Act.ask{+z, +k, +yes, +no}, +w}:
      (a, b) = f
      chosen.go(Dr.Chooser.ask(h, z, k), yes, no, s => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h2), cx, t, lo, w0, s => h2 => run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h2, lo, w0, U.next.of(~limits, w, cx, s, t, lo, w0, a, b), Pu.ok.World.next(~limits, cx, s, w)))
    case 1n+(+p) Dr.Acted{Dr.Act.memo{+s}, +w}:
      (a, b) = f
      run.go(~limits, p, cx, t, Dr.World.recall(~limits, s, w), h, lo, w0, U.recalled(~limits, s, w, t, lo, w0, a, b), Pu.ok.World.recall(~limits, s, w))
    case 1n+(+p) Dr.Acted{Dr.Act.fork{+k, +s, +m}, +w}:
      (a, b) = f
      driven.fork(k, Fl.Code.stuck{}, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2), cx, t, lo, w0, Unit{},
        run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h, lo, w0, U.next.of(~limits, w, cx, s, t, lo, w0, a, b), Pu.ok.World.next(~limits, cx, s, w)),
        w2 => h2 => f2 => run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2, lo, w2, U.next.of(~limits, w2, cx, m, t, lo, w2, f2, G.grows.refl(w2)), Pu.ok.World.next(~limits, cx, m, w2)))
    case 1n+(+p) Dr.Acted{Dr.Act.shape{+a, +k, +x, +y, +z, +s, +m, +g}, +w}:
      Ki.p2.use(W.World.fits(w, t, lo), W.World.grows(w0, w), Driven.good(Dr.Drive.run(~limits, 1n+p, cx, t, Dr.Acted{Dr.Act.shape{a, k, x, y, z, s, m, g}, w}, h), cx, t, lo, w0), f,
        f1 => g1 => shape.then(Dr.Drive.guess(~limits, Cfg.limit(~Dr.Guess.limit(limits)), cx, Dr.St.act(~limits, cx, Dr.St.opened(s, y, z, k))),
          q => Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2))),
          u => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), h), cx, t, lo, w0,
          q => plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2)), lo, w0, f1, g1,
            o => w1 => f2 => j => driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2), cx, t, lo, w1, j,
              run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h, lo, w1, U.next.of(~limits, w1, cx, Dr.St.shaped(s, a, k, x, y, z, q), t, lo, w1, f2, G.grows.refl(w1)), Pu.ok.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1)),
              w2 => h2 => f3 => run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2, lo, w2, U.next.of(~limits, w2, cx, m, t, lo, w2, f3, G.grows.refl(w2)), Pu.ok.World.next(~limits, cx, m, w2)))),
          run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), h, lo, w0, U.next.of(~limits, w, cx, g, t, lo, w0, f1, g1), Pu.ok.World.next(~limits, cx, g, w))))
