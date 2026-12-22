# Programs: the jumps that the optimizer writes
# =============================================
#
# Each jump in the code of a block goes to a block that the World has, or to the calls of a
# def of which the optimizer knows; and it gives as many values as this block takes. One
# lemma for each step of Drive.run. w0: the world before the run.

import Base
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

# Jumps
# -----

# a jump to f with the values as
def Jump.to(-f: Nt.Fn, -as: List<&2, Fl.Atom>, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  N.Alt(Sigma<&2, &2, Nat, u => Sigma<&2, &2, Dr.Tpl, h => R.P3({f == Dr.Ctx.fn(cx, u) : Nt.Fn}, {W.Todos.find(td, u) == Some{h} : Maybe<&2, Dr.Tpl>}, R.True(Dr.Tpl.takes(h, as)))>>,
    Sigma<&2, &2, List<&2, Word(8n)>, k => R.P2({f == Nt.Fn.call(k) : Nt.Fn}, R.True(Dr.Info.takes(Dr.Ctx.info(cx, k), as)))>)

# all jumps of c. td: the blocks of the world
def Code.to(c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  match c:
    case Fl.Code.op{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.push{_, _, d}:
      Code.to(d, cx, td)
    case Fl.Code.open{_, d}:
      Code.to(d, cx, td)
    case Fl.Code.split{_, _, d}:
      Code.to(d, cx, td)
    case Fl.Code.unpair{_, d}:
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

# what is true of the jumps stays so when the world grows
def code.more(c: Fl.Code, +w: Dr.World, +w2: Dr.World, +lo: Nat, +m: More(w, w2, lo), -cx: Dr.Ctx, h: Code.to(c, cx, W.World.todos(w))) -> Code.to(c, cx, W.World.todos(w2)):
  match c:
    case Fl.Code.op{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.push{_, _, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.open{_, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.split{_, _, d}:
      code.more(d, w, w2, lo, m, cx, h)
    case Fl.Code.unpair{_, d}:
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
def placed.then(r: Dr.Placed, +cx: Dr.Ctx, -next: Nt.Fn -> Dr.World -> Dr.Coded, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, +w: Dr.World, p: F.Placed.fits(r, h, t, lo, w),
  k: @+u: Nat -> @+w2: Dr.World -> @+f: W.World.fits(w2, t, lo) -> @+g: W.World.grows(w, w2) -> @+e: {W.Todos.find(W.World.todos(w2), u) == Some{h} : Maybe<&2, Dr.Tpl>} -> Coded.good(next(Dr.Ctx.fn(cx, u), w2), cx, t, lo, w2)) ->
  Coded.good(Dr.Placed.then(r, cx, next), cx, t, lo, w):
  match r:
    case Dr.Placed{+u, +w2}:
      match p:
        case (+f, (+g, e)):
          coded.from(next(Dr.Ctx.fn(cx, u), w2), cx, t, lo, w, w2, g, k(u, w2, f, g, e))

# Ends
# ----

def push.codes(ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +c: Fl.Code, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +f: W.World.fits(w, t, lo), +j: Code.to(c, cx, W.World.todos(w))) -> Coded.good(Dr.Push.codes(ps, cx, c, w), cx, t, lo, w):
  match ps:
    case Nil{}:
      (f, (G.grows.refl(w), j))
    case Con{Dr.Push{+h, +as}, +rest}:
      placed.then(Dr.World.place(w, h), cx, u => w2 => Dr.Push.codes(rest, cx, Fl.Code.push{u, as, c}, w2), h, t, lo, w, F.place.go(w, h, t, lo, f),
        u => w2 => f2 => g2 => e => push.codes(rest, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, c}, w2, t, lo, f2, code.more(c, w, w2, lo, more.of(w, w2, t, lo, f2, g2), cx, j)))

def coded.if(ok: Bool, -w: Dr.World, -next: Dr.World -> Dr.Coded, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: R.True(ok) -> Coded.good(next(w), cx, t, lo, w0)) -> Coded.good(Dr.Coded.if(ok, w, next), cx, t, lo, w0):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      k({==})

def end.code(e: Dr.End, +ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, +f: W.World.fits(w, t, lo)) -> Coded.good(Dr.End.code(e, ps, cx, w), cx, t, lo, w):
  match e:
    case Dr.End.ret{+a}:
      push.codes(ps, cx, Fl.Code.ret{a}, w, t, lo, f, Unit{})
    case Dr.End.eval{+a}:
      push.codes(ps, cx, Fl.Code.eval{a}, w, t, lo, f, Unit{})
    case Dr.End.app{+d, +g, +x}:
      push.codes(ps, cx, Fl.Code.app{d, g, x}, w, t, lo, f, Unit{})
    case Dr.End.min{+a, +b}:
      push.codes(ps, cx, Fl.Code.min{a, b}, w, t, lo, f, Unit{})
    case Dr.End.call{+k, +as}:
      coded.if(Dr.Info.takes(Dr.Ctx.info(cx, k), as), w, w1 => Dr.Push.codes(ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w1), cx, t, lo, w,
        ok => push.codes(ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w, t, lo, f, (False{}, (k, ({==}, ok)))))
    case Dr.End.goto{+h, +as}:
      coded.if(Dr.Tpl.takes(h, as), w, w1 => Dr.Placed.then(Dr.World.place(w1, h), cx, u => w2 => Dr.Push.codes(ps, cx, Fl.Code.jump{u, as}, w2)), cx, t, lo, w,
        +ok => placed.then(Dr.World.place(w, h), cx, u => w2 => Dr.Push.codes(ps, cx, Fl.Code.jump{u, as}, w2), h, t, lo, w, F.place.go(w, h, t, lo, f),
          u => w2 => f2 => g2 => e2 => push.codes(ps, cx, Fl.Code.jump{Dr.Ctx.fn(cx, u), as}, w2, t, lo, f2, (True{}, (u, (h, ({==}, (e2, ok))))))))
    case Dr.End.box{+h, +as}:
      placed.then(Dr.World.place(w, h), cx, u => w2 => Dr.Push.codes(ps, cx, Fl.Code.push{u, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2), h, t, lo, w, F.place.go(w, h, t, lo, f),
        u => w2 => f2 => g2 => e2 => push.codes(ps, cx, Fl.Code.push{Dr.Ctx.fn(cx, u), as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2, t, lo, f2, Unit{}))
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
