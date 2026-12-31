# Drive: a run keeps the World true
# =================================
#
# Law run.fits, one lemma for each step of Drive.run. w0: the world before the run; each
# world of the run has its blocks.

import Base
import ../../shared.bend as Cfg
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_fits.bend as F
import ../../../Shared/proofs/nums.bend as Nu

# What each step gives
# --------------------

def Fits(-w: Dr.World, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  R.P2(W.World.fits(w, t, lo), W.World.grows(w0, w))

def Acted.fits(r: Dr.Acted, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Acted{_, w}:
      Fits(w, t, lo, w0)

def Held.fits(r: Dr.Held, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Held{_, _, w}:
      Fits(w, t, lo, w0)

def Coded.fits(r: Dr.Coded, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Coded{Some{_}, w}:
      Fits(w, t, lo, w0)
    case Dr.Coded{None{}, _}:
      Unit

# the code of r, if it has one, was made on the way to a true world
def Driven.fits(r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World) -> Data:
  match r:
    case Dr.Driven{Some{_}, w, _}:
      Fits(w, t, lo, w0)
    case Dr.Driven{None{}, _, _}:
      Unit

# Templates
# ---------

def placed.from(r: Dr.Placed, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, -a: Dr.World, -b: Dr.World, g: W.World.grows(a, b), p: F.Placed.fits(r, h, t, lo, b)) -> F.Placed.fits(r, h, t, lo, a):
  match r:
    case Dr.Placed{u, w}:
      {\{Tuple: p1 => p2 => {\{Tuple: p21 => p22 => Tuple{p1, Tuple{G.grows.trans(a, b, w, g, p21), p22}}} : R.P2(W.World.grows(b, w), {W.Todos.find(W.World.todos(w), u) == Some{h} : Maybe<&2, Dr.Tpl>}) -> F.Placed.fits(Dr.Placed{u, w}, h, t, lo, a)}(p2)} : F.Placed.fits(Dr.Placed{u, w}, h, t, lo, b) -> F.Placed.fits(Dr.Placed{u, w}, h, t, lo, a)}(p)

def place(~limits: Cfg.Limits, +w: Dr.World, +h: Dr.Tpl, +t: Dr.Tpl, +lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w)) -> F.Placed.fits(Dr.World.place(~limits, w, h), h, t, lo, w0):
  placed.from(Dr.World.place(~limits, w, h), h, t, lo, w0, w, g, F.place.go(~limits, w, h, t, lo, f))

def placed.then(r: Dr.Placed, +cx: Dr.Ctx, -next: Nt.Fn -> Dr.World -> Dr.Coded, -h: Dr.Tpl, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, p: F.Placed.fits(r, h, t, lo, w0),
  k: @+g: Nt.Fn -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @q: W.World.grows(w0, w) -> Coded.fits(next(g, w), t, lo, w0)) -> Coded.fits(Dr.Placed.then(r, cx, next), t, lo, w0):
  match r:
    case Dr.Placed{u, w}:
      match p:
        case Tuple{fst, snd}:
          match snd:
            case Tuple{fst1, snd1}:
              k(Dr.Ctx.fn(cx, u))(w)(fst)(fst1)

# Ends
# ----

def push.codes(~limits: Cfg.Limits, ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +c: Fl.Code, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w)) -> Coded.fits(Dr.Push.codes(~limits, ps, cx, c, w), t, lo, w0):
  match ps:
    case Nil{}:
      (f, g)
    case Con{Dr.Push{+h, +as}, +rest}:
      placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, rest, cx, Fl.Code.push{u, as, c}, w2), h, t, lo, w0, place(~limits, w, h, t, lo, w0, f, g),
        u => w2 => f2 => g2 => push.codes(~limits, rest, cx, Fl.Code.push{u, as, c}, w2, t, lo, w0, f2, g2))

def coded.if(ok: Bool, -w: Dr.World, -next: Dr.World -> Dr.Coded, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Coded.fits(next(w), t, lo, w0)) -> Coded.fits(Dr.Coded.if(ok, w, next), t, lo, w0):
  match ok:
    case False{}:
      Unit{}
    case True{}:
      k

def end.code(~limits: Cfg.Limits, e: Dr.End, +ps: List<&2, Dr.Push>, +cx: Dr.Ctx, +w: Dr.World, +t: Dr.Tpl, +lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w)) -> Coded.fits(Dr.End.code(~limits, e, ps, cx, w), t, lo, w0):
  match e:
    case Dr.End.ret{+a}:
      push.codes(~limits, ps, cx, Fl.Code.ret{a}, w, t, lo, w0, f, g)
    case Dr.End.eval{+a}:
      push.codes(~limits, ps, cx, Fl.Code.eval{a}, w, t, lo, w0, f, g)
    case Dr.End.app{+d, +f0, +x}:
      push.codes(~limits, ps, cx, Fl.Code.app{d, f0, x}, w, t, lo, w0, f, g)
    case Dr.End.min{+a, +b}:
      push.codes(~limits, ps, cx, Fl.Code.min{a, b}, w, t, lo, w0, f, g)
    case Dr.End.call{+k, +as}:
      coded.if(Dr.Info.takes(Dr.Ctx.info(cx, k), as), w, w1 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w1), t, lo, w0, push.codes(~limits, ps, cx, Fl.Code.jump{Nt.Fn.call(k), as}, w, t, lo, w0, f, g))
    case Dr.End.goto{+h, +as}:
      coded.if(Dr.Tpl.takes(h, as), w, w1 => Dr.Placed.then(Dr.World.place(~limits, w1, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2)), t, lo, w0,
        placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2), h, t, lo, w0, place(~limits, w, h, t, lo, w0, f, g), u => w2 => f2 => g2 => push.codes(~limits, ps, cx, Fl.Code.jump{u, as}, w2, t, lo, w0, f2, g2)))
    case Dr.End.box{+h, +as}:
      placed.then(Dr.World.place(~limits, w, h), cx, u => w2 => Dr.Push.codes(~limits, ps, cx, Fl.Code.push{u, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2), h, t, lo, w0, place(~limits, w, h, t, lo, w0, f, g),
        u => w2 => f2 => g2 => push.codes(~limits, ps, cx, Fl.Code.push{u, as, Fl.Code.ret{Fl.Atom.imm{Fl.Val.rfl{}}}}, w2, t, lo, w0, f2, g2))
    case Dr.End.stuck{}:
      (f, g)
    case Dr.End.none{}:
      Unit{}

def coded.driven(r: Dr.Coded, -h: Dr.Chooser, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Coded.fits(r, t, lo, w0)) -> Driven.fits(Dr.Coded.driven(r, h), t, lo, w0):
  match r:
    case Dr.Coded{c, w}:
      match c:
        case None{}:
          Unit{}
        case Some{value}:
          k

# Codes around codes
# ------------------

def driven.bind(-b: Dr.Bind, r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Driven.fits(r, t, lo, w0)) -> Driven.fits(Dr.Driven.bind(b, r), t, lo, w0):
  match r:
    case Dr.Driven{c, w, h}:
      match c:
        case None{}:
          Unit{}
        case Some{value}:
          k

def driven.held(b: Maybe<&2, Dr.Bind>, r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Driven.fits(r, t, lo, w0)) -> Driven.fits(Dr.Driven.held(b, r), t, lo, w0):
  match b:
    case None{}:
      k
    case Some{value}:
      driven.bind(value, r, t, lo, w0, k)

def driven.guard(-u: Nt.Num, -a: Fl.Atom, -no: Fl.Code, r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Driven.fits(r, t, lo, w0)) -> Driven.fits(Dr.Driven.guard(u, a, no, r), t, lo, w0):
  match r:
    case Dr.Driven{c, w, h}:
      match c:
        case None{}:
          Unit{}
        case Some{value}:
          k

def fork.of(-f: Dr.Fork, -o: Fl.Code, -c: Fl.Code, r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Driven.fits(r, t, lo, w0)) -> Driven.fits(Dr.Driven.fork.of(f, o, c, r), t, lo, w0):
  match r:
    case Dr.Driven{c1, w, h}:
      match c1:
        case None{}:
          Unit{}
        case Some{value}:
          k

def driven.fork(-f: Dr.Fork, -o: Fl.Code, r: Dr.Driven, next: Dr.World -> Dr.Chooser -> Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, h: Driven.fits(r, t, lo, w0),
  k: @+w: Dr.World -> @+h: Dr.Chooser -> @f: W.World.fits(w, t, lo) -> @g: W.World.grows(w0, w) -> Driven.fits(next(w, h), t, lo, w0)) -> Driven.fits(Dr.Driven.fork(f, o, r, next), t, lo, w0):
  match r:
    case Dr.Driven{c, w, h1}:
      match c:
        case None{}:
          Unit{}
        case Some{value}:
          +w = w
          +h1 = h1
          fork.of(f, o, value, next(w, h1), t, lo, w0, {\{Tuple: h11 => h2 => k(w)(h1)(h11)(h2)} : Driven.fits(Dr.Driven{Some{value}, w, h1}, t, lo, w0) -> Driven.fits(next(w, h1), t, lo, w0)}(h))

# Steps
# -----

# one act less changes nothing of what the world says
def next.of(~limits: Cfg.Limits, w: Dr.World, -cx: Dr.Ctx, -s: Dr.St, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w)) -> Acted.fits(Dr.World.next(~limits, cx, s, w), t, lo, w0):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      match z:
        case 0n:
          Tuple{f, g}
        case 1n+zp:
          Tuple{f, g}

def recalled.of(r: Dr.Acted, -w: Dr.World, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, h: F.Acted.same(r, t, lo, w), g: W.World.grows(w0, w)) -> Acted.fits(r, t, lo, w0):
  match r:
    case Dr.Acted{_, +w2}:
      (f, e) = h
      (+td, e0) = g
      (f, (td, Equal.trans(List<&2, Dr.Todo>, W.World.todos(w2), W.World.todos(w), List.append(&2, Dr.Todo, td, W.World.todos(w0)), e, e0)))

def recalled(~limits: Cfg.Limits, +s: Dr.St, +w: Dr.World, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w)) -> Acted.fits(Dr.World.recall(~limits, s, w), t, lo, w0):
  recalled.of(Dr.World.recall(~limits, s, w), w, t, lo, w0, F.recall.go(~limits, s, w, t, lo, f), g)

def plain.new(r: Dr.Placed, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Driven, -lo: Nat, -w0: Dr.World, p: F.Placed.fits(r, Dr.Tpl.plain(t), t, lo, w0),
  k: @+c: Fl.Code -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @g: W.World.grows(w0, w) -> Driven.fits(next(c, w), t, lo, w0)) -> Driven.fits(Dr.Plain.new(r, cx, t, next), t, lo, w0):
  match r:
    case Dr.Placed{u, w}:
      match w:
        case Dr.World{u1, ms, td, z, pl}:
          match p:
            case Tuple{fst, snd}:
              +u = u
              +snd = snd
              k(Dr.Plain.code(cx, u, t))(Dr.World.plain(Dr.World{u1, ms, td, z, pl}, Some{u}))({\{Tuple: snd1 => snd2 => {\{Tuple: snd11 => snd12 => {\{Tuple: fst1 => fst2 => {\{Tuple: fst21 => fst22 => Tuple{fst1, Tuple{fst21, snd2}}} : Sigma<&2, &2, W.Memos.fit(ms, td), v1 => W.Plain.fits(pl, td, t)> -> W.World.fits(Dr.World.plain(Dr.World{u1, ms, td, z, pl}, Some{u}), t, lo)}(fst2)} : Sigma<&2, &2, {W.Todos.go_down(td, u1, lo) == True{} : Bool}, v => Sigma<&2, &2, W.Memos.fit(ms, td), v1 => W.Plain.fits(pl, td, t)>> -> W.World.fits(Dr.World.plain(Dr.World{u1, ms, td, z, pl}, Some{u}), t, lo)}(fst)} : Sigma<&2, &2, List<&2, Dr.Todo>, td1 => {W.World.todos(Dr.World{u1, ms, td, z, pl}) == List.append(&2, Dr.Todo, td1, W.World.todos(w0)) : List<&2, Dr.Todo>}> -> W.World.fits(Dr.World.plain(Dr.World{u1, ms, td, z, pl}, Some{u}), t, lo)}(snd1)} : Sigma<&2, &2, Sigma<&2, &2, List<&2, Dr.Todo>, td1 => {W.World.todos(Dr.World{u1, ms, td, z, pl}) == List.append(&2, Dr.Todo, td1, W.World.todos(w0)) : List<&2, Dr.Todo>}>, v => {W.Todos.find(td, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}> -> W.World.fits(Dr.World.plain(Dr.World{u1, ms, td, z, pl}, Some{u}), t, lo)}(snd))({\{Tuple: snd1 => snd2 => snd1} : Sigma<&2, &2, Sigma<&2, &2, List<&2, Dr.Todo>, td1 => {W.World.todos(Dr.World{u1, ms, td, z, pl}) == List.append(&2, Dr.Todo, td1, W.World.todos(w0)) : List<&2, Dr.Todo>}>, v => {W.Todos.find(td, u) == Some{Dr.Tpl.plain(t)} : Maybe<&2, Dr.Tpl>}> -> W.World.grows(w0, Dr.World.plain(Dr.World{u1, ms, td, z, pl}, Some{u}))}(snd))

def plain.jump(~limits: Cfg.Limits, w: Dr.World, +cx: Dr.Ctx, +t: Dr.Tpl, -next: Fl.Code -> Dr.World -> Dr.Driven, +lo: Nat, -w0: Dr.World, f: W.World.fits(w, t, lo), g: W.World.grows(w0, w),
  k: @+c: Fl.Code -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @g: W.World.grows(w0, w) -> Driven.fits(next(c, w), t, lo, w0)) -> Driven.fits(Dr.Plain.jump(~limits, w, cx, t, next), t, lo, w0):
  match w:
    case Dr.World{+u, +ms, +td, +z, Some{+p}}:
      k(Dr.Plain.code(cx, p, t), Dr.World{u, ms, td, z, Some{p}}, f, g)
    case Dr.World{+u, +ms, +td, +z, None{}}:
      plain.new(Dr.World.place(~limits, Dr.World{u, ms, td, z, None{}}, Dr.Tpl.plain(t)), cx, t, next, lo, w0, place(~limits, Dr.World{u, ms, td, z, None{}}, Dr.Tpl.plain(t), t, lo, w0, f, g), k)

def held.of(as: List<&2, Fl.Atom>, -h: Dr.Tpl, -g: Nt.Fn, -i: Nat, -nd: Dr.Node, -s: Dr.St, -w: Dr.World, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, k: Fits(w, t, lo, w0)) -> Held.fits(Dr.Held.of(as, h, g, i, nd, s, w), t, lo, w0):
  match as:
    case Nil{}:
      k
    case Con{head, tail}:
      k

def placed.held(r: Dr.Placed, -cx: Dr.Ctx, -h: Dr.Tpl, as: List<&2, Fl.Atom>, -i: Nat, -nd: Dr.Node, -s: Dr.St, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, p: F.Placed.fits(r, h, t, lo, w0)) -> Held.fits(Dr.Placed.held(r, cx, h, as, i, nd, s), t, lo, w0):
  match r:
    case Dr.Placed{u, w}:
      {\{Tuple: p1 => p2 => {\{Tuple: p21 => p22 => held.of(as, h, Dr.Ctx.fn(cx, u), i, nd, s, w, t, lo, w0, Tuple{p1, p21})} : R.P2(W.World.grows(w0, w), {W.Todos.find(W.World.todos(w), u) == Some{h} : Maybe<&2, Dr.Tpl>}) -> Held.fits(Dr.Placed.held(Dr.Placed{u, w}, cx, h, as, i, nd, s), t, lo, w0)}(p2)} : F.Placed.fits(Dr.Placed{u, w}, h, t, lo, w0) -> Held.fits(Dr.Placed.held(Dr.Placed{u, w}, cx, h, as, i, nd, s), t, lo, w0)}(p)

def held.then(r: Dr.Held, -next: Maybe<&2, Dr.Bind> -> Dr.St -> Dr.World -> Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, h: Held.fits(r, t, lo, w0),
  k: @+b: Maybe<&2, Dr.Bind> -> @+s: Dr.St -> @+w: Dr.World -> @f: W.World.fits(w, t, lo) -> @g: W.World.grows(w0, w) -> Driven.fits(next(b, s, w), t, lo, w0)) -> Driven.fits(Dr.Held.then(r, next), t, lo, w0):
  match r:
    case Dr.Held{b, s, w}:
      match h:
        case Tuple{fst, snd}:
          k(b)(s)(w)(fst)(snd)

def chosen.go(r: Dr.Chosen, +yes: Dr.St, +no: Dr.St, -next: Dr.St -> Dr.Chooser -> Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World,
  k: @+s: Dr.St -> @+h: Dr.Chooser -> Driven.fits(next(s, h), t, lo, w0)) -> Driven.fits(Dr.Chosen.go(r, yes, no, next), t, lo, w0):
  match r:
    case Dr.Chosen{yes1, h}:
      match yes1:
        case False{}:
          k(no)(h)
        case True{}:
          k(yes)(h)

def shape.if(small: Bool, +n: Nat, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, y: @+n: Nat -> Driven.fits(yes(n), t, lo, w0), z: Driven.fits(no(Unit{}), t, lo, w0)) ->
  Driven.fits(Dr.Shape.if(small, n, yes, no), t, lo, w0):
  match small:
    case False{}:
      z
    case True{}:
      y(n)

def shape.then(r: Maybe<&2, Nat>, -yes: Nat -> Dr.Driven, -no: Unit -> Dr.Driven, -t: Dr.Tpl, -lo: Nat, -w0: Dr.World, y: @+n: Nat -> Driven.fits(yes(n), t, lo, w0), z: Driven.fits(no(Unit{}), t, lo, w0)) ->
  Driven.fits(Dr.Shape.then(r, yes, no), t, lo, w0):
  match r:
    case None{}:
      z
    case Some{value}:
      +value = value
      shape.if(Cmp.is_lt(Nat.cmp(value, Nu.n16())), value, yes, no, t, lo, w0, y, z)

# The run
# -------

def run.go(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +t: Dr.Tpl, r: Dr.Acted, +h: Dr.Chooser, +lo: Nat, -w0: Dr.World, f: Acted.fits(r, t, lo, w0)) -> Driven.fits(Dr.Drive.run(~limits, n, cx, t, r, h), t, lo, w0):
  match n r:
    case 0n Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      (a, b) = f
      coded.driven(Dr.End.code(~limits, e, ps, cx, w), h, t, lo, w0, end.code(~limits, e, ps, cx, w, t, lo, w0, a, b))
    case 1n+p Dr.Acted{Dr.Act.end{+ps, +e}, +w}:
      (a, b) = f
      coded.driven(Dr.End.code(~limits, e, ps, cx, w), h, t, lo, w0, end.code(~limits, e, ps, cx, w, t, lo, w0, a, b))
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
      run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h, lo, w0, next.of(~limits, w, cx, s, t, lo, w0, a, b))
    case 1n+(+p) Dr.Acted{Dr.Act.bind{+o, +s}, +w}:
      (a, b) = f
      driven.bind(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), t, lo, w0, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h, lo, w0, next.of(~limits, w, cx, s, t, lo, w0, a, b)))
    case 1n+(+p) Dr.Acted{Dr.Act.hold{+k, +as, +i, +nd, +s}, +w}:
      (a, b) = f
      held.then(Dr.Placed.held(Dr.World.place(~limits, w, k), cx, k, as, i, nd, s), o => s2 => w2 => Dr.Driven.held(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h)), t, lo, w0,
        placed.held(Dr.World.place(~limits, w, k), cx, k, as, i, nd, s, t, lo, w0, place(~limits, w, k, t, lo, w0, a, b)),
        o => s2 => w2 => f2 => g2 => driven.held(o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h), t, lo, w0, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s2, w2), h, lo, w0, next.of(~limits, w2, cx, s2, t, lo, w0, f2, g2))))
    case 1n+(+p) Dr.Acted{Dr.Act.guard{+u, +x, +s}, +w}:
      (a, b) = f
      plain.jump(~limits, w, cx, t, c => w2 => Dr.Driven.guard(u, x, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h)), lo, w0, a, b,
        c => w2 => f2 => g2 => driven.guard(u, x, c, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h), t, lo, w0, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w2), h, lo, w0, next.of(~limits, w2, cx, s, t, lo, w0, f2, g2))))
    case 1n+(+p) Dr.Acted{Dr.Act.ask{+z, +k, +yes, +no}, +w}:
      (a, b) = f
      chosen.go(Dr.Chooser.ask(h, z, k), yes, no, s => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h2), t, lo, w0, s => h2 => run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h2, lo, w0, next.of(~limits, w, cx, s, t, lo, w0, a, b)))
    case 1n+(+p) Dr.Acted{Dr.Act.memo{+s}, +w}:
      (a, b) = f
      run.go(~limits, p, cx, t, Dr.World.recall(~limits, s, w), h, lo, w0, recalled(~limits, s, w, t, lo, w0, a, b))
    case 1n+(+p) Dr.Acted{Dr.Act.fork{+k, +s, +m}, +w}:
      (a, b) = f
      driven.fork(k, Fl.Code.stuck{}, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2), t, lo, w0, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, s, w), h, lo, w0, next.of(~limits, w, cx, s, t, lo, w0, a, b)),
        w2 => h2 => f2 => g2 => run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2, lo, w0, next.of(~limits, w2, cx, m, t, lo, w0, f2, g2)))
    case 1n+(+p) Dr.Acted{Dr.Act.shape{+a, +k, +x, +y, +z, +s, +m, +g}, +w}:
      Ki.p2.use(W.World.fits(w, t, lo), W.World.grows(w0, w), Driven.fits(Dr.Drive.run(~limits, 1n+p, cx, t, Dr.Acted{Dr.Act.shape{a, k, x, y, z, s, m, g}, w}, h), t, lo, w0), f,
        f1 => g1 => shape.then(Dr.Drive.guess(~limits, Cfg.limit(~Dr.Guess.limit(limits)), cx, Dr.St.act(~limits, cx, Dr.St.opened(s, y, z, k))),
          q => Dr.Plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2))), u => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), h), t, lo, w0,
          q => plain.jump(~limits, w, cx, t, o => w1 => Dr.Driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2)), lo, w0, f1, g1,
            o => w1 => f2 => g2 => driven.fork(Dr.Fork.arm{a, k, q}, o, Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h), w2 => h2 => Dr.Drive.run(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2), t, lo, w0, run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, Dr.St.shaped(s, a, k, x, y, z, q), w1), h, lo, w0, next.of(~limits, w1, cx, Dr.St.shaped(s, a, k, x, y, z, q), t, lo, w0, f2, g2)),
              w2 => h2 => f3 => g3 => run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, m, w2), h2, lo, w0, next.of(~limits, w2, cx, m, t, lo, w0, f3, g3)))),
          run.go(~limits, p, cx, t, Dr.World.next(~limits, cx, g, w), h, lo, w0, next.of(~limits, w, cx, g, t, lo, w0, f1, g1))))

def W.run.fits(limits, n, cx, t, a, w, h, lo, f, c, w2, h2, e):
  %e : Driven.fits(_, t, lo, w)
  run.go(~limits, n, cx, t, Dr.Acted{a, w}, h, lo, w, (f, G.grows.refl(w)))
