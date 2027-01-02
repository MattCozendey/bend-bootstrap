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
import ./val_num.bend as Nu
import ../../../Shared/proofs/split.bend as By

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

def jump.more(+w: Dr.World, +w2: Dr.World, +lo: Nat, +m: More(w, w2, lo), -f: Nt.Fn, -as: List<&2, Fl.Atom>, -cx: Dr.Ctx, h: Jump.to(f, as, cx, W.World.todos(w))) -> Jump.to(f, as, cx, W.World.todos(w2)):
  match h:
    case (True{}, a):
      {\{Tuple: g => d => \{Tuple: +u => \{Tuple: +t => \{Tuple: a2 => \{Tuple: b => c => (True{}, (u, (t, (a2, (G.find.more(w, w2, lo, u, t, g, d, b), c))))); \{}}; \{}}; \{}}; \{}}; \{}} : @+m2: More(w, w2, lo) -> @h2: Sigma<&2, &2, Nat, u2 => Sigma<&2, &2, Dr.Tpl, h2 => R.P3({f == Dr.Ctx.fn(cx, u2) : Nt.Fn}, {W.Todos.find(W.World.todos(w), u2) == Some{h2} : Maybe<&2, Dr.Tpl>}, R.True(Dr.Tpl.takes(h2, as)))>> -> Jump.to(f, as, cx, W.World.todos(w2))}(m, a)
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

def driven.bind(+b: Dr.Bind, r: Dr.Driven, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Driven.good(r, cx, t, lo, w0)) -> Driven.good(Dr.Driven.bind(b, r), cx, t, lo, w0):
  match r:
    case Dr.Driven{Some{c}, w, _}:
      (f, (g, j)) = k
      (f, (g, {\{Dr.Bind.op: _ => j; \{Dr.Bind.split: _ => _ => j; \{Dr.Bind.unpair: _ => j; \{Dr.Bind.data: _ => j; \{Dr.Bind.rfl: _ => j; \{Dr.Bind.norm: _ => j; \{}}}}}}} : @b2: Dr.Bind -> Code.to(Dr.Bind.code(b2, c), cx, W.World.todos(w))}(b)))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def driven.fork(+f: Dr.Fork, +o: Fl.Code, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -cx: Dr.Ctx, +t: Dr.Tpl, +lo: Nat, +w0: Dr.World, a: Code.to(o, cx, W.World.todos(w0)), h: Driven.good(r, cx, t, lo, w0),
  k: @+w: Dr.World -> @+h: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> Driven.good(next(w, h), cx, t, lo, w)) -> Driven.good(Dr.Driven.fork(f, o, r, next), cx, t, lo, w0):
  match r:
    case Dr.Driven{Some{+c}, +w, +h1}:
      (+x, (+y, z)) = h
      {\{Dr.Driven: \{Some: +d => +w2 => _ => \{Tuple: +g => \{Tuple: +q => j => (g, (G.grows.trans(w0, w, w2, y, q), {\{Dr.Fork.test: _ => _ => _ => (code.more(c, w, w2, lo, more.of(w, w2, t, lo, g, q), cx, z), j); \{Dr.Fork.mat: _ => _ => (code.more(c, w, w2, lo, more.of(w, w2, t, lo, g, q), cx, z), j); \{Dr.Fork.arm: _ => _ => _ => (code.more(c, w, w2, lo, more.of(w, w2, t, lo, g, q), cx, z), (code.more(o, w, w2, lo, more.of(w, w2, t, lo, g, q), cx, code.more(o, w0, w, lo, more.of(w0, w, t, lo, x, y), cx, a)), j)); \{Dr.Fork.num: _ => _ => (code.more(c, w, w2, lo, more.of(w, w2, t, lo, g, q), cx, z), j); \{}}}}} : @f2: Dr.Fork -> Code.to(Dr.Fork.code(f2, o, c, d), cx, W.World.todos(w2))}(f))); \{}}; \{}}; \{None: _ => _ => k2 => Unit{}; \{}}}; \{}} : @r2: Dr.Driven -> @k2: Driven.good(r2, cx, t, lo, w) -> Driven.good(Dr.Driven.fork.of(f, o, c, r2), cx, t, lo, w0)}(next(w, h1), k(w, h1, x))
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

# go on at the world with the plain version of t, which is the block u
def plain.at(+cx: Dr.Ctx, +t: Dr.Tpl, next: Fl.Code -> Dr.World -> Dr.Driven, -lo: Nat, -w0: Dr.World, +v: Nat, +ms: Dr.Memos, +td: List<&2, Dr.Todo>, +z: Nat, +u: Nat,
  f: R.True(W.Todos.go_down(td, v, lo)), m: W.Memos.fit(ms, td), +e: {W.Todos.find(td, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}, g: W.World.grows(w0, Dr.World{v, ms, td, z, Some{u}}),
  k: @+c: Fl.Code -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @j: Code.to(c, cx, W.World.todos(w)) -> Driven.good(next(c, w), cx, t, lo, w)) -> Driven.good(next(Dr.Plain.code(cx, u, t), Dr.World{v, ms, td, z, Some{u}}), cx, t, lo, w0):
  {\{Dr.Driven: \{Some: c2 => w2 => _ => h2 => good.from(c2, w2, cx, t, lo, w0, Dr.World{v, ms, td, z, Some{u}}, g, h2); \{None: _ => _ => h2 => Unit{}; \{}}}; \{}} : @r2: Dr.Driven -> @h2: Driven.good(r2, cx, t, lo, Dr.World{v, ms, td, z, Some{u}}) -> Driven.good(r2, cx, t, lo, w0)}(next(Dr.Plain.code(cx, u, t), Dr.World{v, ms, td, z, Some{u}}), k(Dr.Plain.code(cx, u, t), Dr.World{v, ms, td, z, Some{u}}, (f, (m, e)), (True{}, (u, (Dr.Tpl.plain(t), ({==}, (e, {\{Dr.Tpl: +w3 => +b => +t2 => +sl => plain.takes.of(w3, b, t2, sl, Dr.Levels.of(Dr.Tab.vals(t2), 0n), (%{\{Dr.Tab: _ => _ => _ => {==}; \{}} : @t3: Dr.Tab -> {Dr.Tab.vals(t3) == Dr.Tab.vals(Dr.Tab.plain(t3)) : Nat}}(t2) : R.True(Nat.is_eq(List.length(&2, Fl.Atom, Dr.Levels.of(Dr.Tab.vals(t2), 0n)), _)); %Equal.sym(Nat, List.length(&2, Fl.Atom, Dr.Levels.of(Dr.Tab.vals(t2), 0n)), Dr.Tab.vals(t2), levels.length(Dr.Tab.vals(t2), 0n)) : R.True(Nat.is_eq(_, Dr.Tab.vals(t2))); Nu.nat.same(Dr.Tab.vals(t2)))); \{}} : @t4: Dr.Tpl -> R.True(Dr.Tpl.takes(Dr.Tpl.plain(t4), Dr.Levels.of(Dr.Tpl.count(t4), 0n)))}(t))))))))

def plain.jump(w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, next: Fl.Code -> Dr.World -> Dr.Driven, +lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w),
  k: @+c: Fl.Code -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @j: Code.to(c, cx, W.World.todos(w)) -> Driven.good(next(c, w), cx, t, lo, w)) -> Driven.good(Dr.Plain.jump(w, cx, t, next), cx, t, lo, w0):
  match w:
    case Dr.World{+u, +ms, +td, +z, Some{+p}}:
      (a, (b, e)) = f
      plain.at(cx, t, next, lo, w0, u, ms, td, z, p, a, b, e, g, k)
    case Dr.World{+u, +ms, +td, +z, None{}}:
      {\{Dr.Placed: +u2 => \{Dr.World: +v => +ms2 => +td2 => +z2 => _ => \{Tuple: \{Tuple: a2 => \{Tuple: b2 => _ => \{Tuple: g2 => e2 => plain.at(cx, t, next, lo, w0, v, ms2, td2, z2, u2, a2, b2, e2, g2, k); \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @r2: Dr.Placed -> @p2: F.Placed.fits(r2, Dr.Tpl.plain(t), t, lo, w0) -> Driven.good(Dr.Plain.new(r2, cx, t, next), cx, t, lo, w0)}(Dr.World.place(w, Dr.Tpl.plain(t)), U.place(w, Dr.Tpl.plain(t), t, lo, w0, f, g))

# The run
# -------

def run.go(n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, r: Dr.Acted, +h: Dr.Chooser, +lo: Nat, +w0: Dr.World, f: U.Acted.fits(r, t, lo, w0)) -> Driven.good(Dr.Drive.run(n, cx, t, r, h), cx, t, lo, w0):
  match n r:
    case 0n Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      (+a, b) = f
      coded.driven(Dr.End.code(e, ps, cx, w), h, cx, t, lo, w0, coded.from(Dr.End.code(e, ps, cx, w), cx, t, lo, w0, w, b, end.code(e, ps, cx, w, t, lo, a)))
    case 1n+p Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      (+a, b) = f
      coded.driven(Dr.End.code(e, ps, cx, w), h, cx, t, lo, w0, coded.from(Dr.End.code(e, ps, cx, w), cx, t, lo, w0, w, b, end.code(e, ps, cx, w, t, lo, a)))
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
      (+a, b) = f
      run.go(p, cx, t, Dr.World.next(cx, s, w), h, lo, w0, U.next.of(w, cx, s, t, lo, w0, a, b))
    case 1n+(+p) Dr.Acted{Dr.Act.bind{+o, +s}, +w}:
      (+a, b) = f
      driven.bind(o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), cx, t, lo, w0, run.go(p, cx, t, Dr.World.next(cx, s, w), h, lo, w0, U.next.of(w, cx, s, t, lo, w0, a, b)))
    case 1n+(+p) Dr.Acted{Dr.Act.hold{+k, +as, +i, +nd, +s}, +w}:
      (+a, b) = f
      {\{Dr.Held: +b3 => +s3 => +w4 => \{Tuple: +f5 => +g4 => By.maybe(Dr.Bind, b3, b2 => Driven.good(Dr.Driven.held(b2, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s3, w4), h)), cx, t, lo, w0), run.go(p, cx, t, Dr.World.next(cx, s3, w4), h, lo, w0, U.next.of(w4, cx, s3, t, lo, w0, f5, g4)), +o2 => driven.bind(o2, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s3, w4), h), cx, t, lo, w0, run.go(p, cx, t, Dr.World.next(cx, s3, w4), h, lo, w0, U.next.of(w4, cx, s3, t, lo, w0, f5, g4)))); \{}}; \{}} : @r4: Dr.Held -> @h3: U.Held.fits(r4, t, lo, w0) -> Driven.good(Dr.Held.then(r4, o => s2 => w2 => Dr.Driven.held(o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s2, w2), h))), cx, t, lo, w0)}(Dr.Placed.held(Dr.World.place(w, k), cx, k, as, i, nd, s), U.placed.held(Dr.World.place(w, k), cx, k, as, i, nd, s, t, lo, w0, U.place(w, k, t, lo, w0, a, b)))
    case 1n+(+p) Dr.Acted{Dr.Act.guard{+u, +x, +s}, +w}:
      (+a, b) = f
      plain.jump(w, cx, t, c => w2 => Dr.Driven.guard(u, x, c, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), h)), lo, w0, a, b,
        +c => +w2 => f2 => j => {\{Dr.Driven: \{Some: _ => +w3 => _ => \{Tuple: +f4 => \{Tuple: +g3 => i2 => (f4, (g3, (i2, code.more(c, w2, w3, lo, more.of(w2, w3, t, lo, f4, g3), cx, j)))); \{}}; \{}}; \{None: _ => _ => k2 => Unit{}; \{}}}; \{}} : @r3: Dr.Driven -> @k2: Driven.good(r3, cx, t, lo, w2) -> Driven.good(Dr.Driven.guard(u, x, c, r3), cx, t, lo, w2)}(Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w2), h), run.go(p, cx, t, Dr.World.next(cx, s, w2), h, lo, w2, U.next.of(w2, cx, s, t, lo, w2, f2, G.grows.refl(w2)))))
    case 1n+(+p) Dr.Acted{Dr.Act.ask{+z, +k, +yes, +no}, +w}:
      (+a, b) = f
      {\{Dr.Chosen: \{False: +h4 => run.go(p, cx, t, Dr.World.next(cx, no, w), h4, lo, w0, U.next.of(w, cx, no, t, lo, w0, a, b)); \{True: +h4 => run.go(p, cx, t, Dr.World.next(cx, yes, w), h4, lo, w0, U.next.of(w, cx, yes, t, lo, w0, a, b)); \{}}}; \{}} : @r5: Dr.Chosen -> Driven.good(Dr.Chosen.go(r5, yes, no, s => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h2)), cx, t, lo, w0)}(Dr.Chooser.ask(h, z, k))
    case 1n+(+p) Dr.Acted{Dr.Act.memo{+s}, +w}:
      (+a, b) = f
      run.go(p, cx, t, Dr.World.recall(s, w), h, lo, w0, U.recalled(s, w, t, lo, w0, a, b))
    case 1n+(+p) Dr.Acted{Dr.Act.fork{+k, +s, +m}, +w}:
      (+a, b) = f
      driven.fork(k, Fl.Code.stuck{}, Dr.Drive.run(p, cx, t, Dr.World.next(cx, s, w), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2), cx, t, lo, w0, Unit{},
        run.go(p, cx, t, Dr.World.next(cx, s, w), h, lo, w0, U.next.of(w, cx, s, t, lo, w0, a, b)),
        +w2 => h2 => f2 => run.go(p, cx, t, Dr.World.next(cx, m, w2), h2, lo, w2, U.next.of(w2, cx, m, t, lo, w2, f2, G.grows.refl(w2))))
    case 1n+(+p) Dr.Acted{Dr.Act.shape{+a, +k, +x, +y, +z, +s, +m, +g}, +w}:
      Ki.p2.use(W.World.fits(w, t, lo), W.World.grows(w0, w), Driven.good(Dr.Drive.run(1n+p, cx, t, Dr.Acted{Dr.Act.shape{a, k, x, y, z, s, m, g}, w}, h), cx, t, lo, w0), f,
        +f1 => +g1 => By.maybe(Nat, Dr.Drive.guess(U32.to_nat(400), cx, Dr.St.act(cx, Dr.St.opened(s, y, z, k))), r2 => Driven.good(Dr.Shape.then(r2, +q => Dr.Plain.jump(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2))), u => Dr.Drive.run(p, cx, t, Dr.World.next(cx, g, w), h)), cx, t, lo, w0), run.go(p, cx, t, Dr.World.next(cx, g, w), h, lo, w0, U.next.of(w, cx, g, t, lo, w0, f1, g1)), +n2 => By.bool(Nat.is_lt(n2, 16n), small => Driven.good(Dr.Shape.if(small, n2, +q => Dr.Plain.jump(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2))), u => Dr.Drive.run(p, cx, t, Dr.World.next(cx, g, w), h)), cx, t, lo, w0), plain.jump(w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, n2}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, n2), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2)), lo, w0, f1, g1, o => +w1 => f2 => j => driven.fork(Dr.Fork.arm{a, k, n2}, o, Dr.Drive.run(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, n2), w1), h), w2 => h2 => Dr.Drive.run(p, cx, t, Dr.World.next(cx, m, w2), h2), cx, t, lo, w1, j, run.go(p, cx, t, Dr.World.next(cx, Dr.St.shaped(s, a, k, x, y, z, n2), w1), h, lo, w1, U.next.of(w1, cx, Dr.St.shaped(s, a, k, x, y, z, n2), t, lo, w1, f2, G.grows.refl(w1))), +w2 => h2 => f3 => run.go(p, cx, t, Dr.World.next(cx, m, w2), h2, lo, w2, U.next.of(w2, cx, m, t, lo, w2, f3, G.grows.refl(w2))))), run.go(p, cx, t, Dr.World.next(cx, g, w), h, lo, w0, U.next.of(w, cx, g, t, lo, w0, f1, g1)))))
