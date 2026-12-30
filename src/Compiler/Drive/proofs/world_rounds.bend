# Drive: at the end of the rounds each template has its block
# ===========================================================
#
# Law rounds.made. A round writes the blocks of the templates that the last one asked for
# (fresh). done: the templates that have their block.

import Base
import ../../shared.bend as Cfg
import ../../../Shared/proofs/kit.bend as Kt
import ../../Flow/impl.bend as Fl
import ../../Naive/proofs/kit.bend as K
import ../impl.bend as Dr
import ./rel.bend as R
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_run.bend as Ru
import ./fast_run.bend as Fr

# Numbers
# -------

def le.self(n: Nat) -> R.True(Nat.is_le(n, n)):
  Ki.le.refl(n)

def le.up(u: Nat, v: Nat, h: R.True(Nat.is_le(u, v))) -> R.True(Nat.is_le(u, 1n+v)):
  Ki.le.up(u, v, h)

def le.lt(u: Nat, v: Nat, h: R.True(Nat.is_le(u, v))) -> R.True(Nat.is_lt(u, 1n+v)):
  Ki.lt.of(u, 1n+v, h)

def sub.self(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+np:
      sub.self(np)

def sub.up(u: Nat, v: Nat, h: R.True(Nat.is_le(u, v))) -> {Nat.sub(1n+v, u) == 1n+Nat.sub(v, u) : Nat}:
  match u:
    case 0n:
      match v:
        case 0n:
          {==}
        case 1n+vp:
          {==}
    case 1n+up:
      match v:
        case 0n:
          Empty.absurd({Nat.sub(1n, 1n+up) == 1n+Nat.sub(0n, 1n+up) : Nat}, {(%h : {\{False: Unit; \{True: Empty; \{}}} : Bool -> Type}(_); Unit{}) : Empty})
        case 1n+vp:
          sub.up(up, vp, h)

# Lists of templates
# ------------------

def append.nil(td: List<&2, Dr.Todo>) -> {td == List.append(&2, Dr.Todo, td, Nil{}) : List<&2, Dr.Todo>}:
  match td:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %append.nil(tail) :
        {head <> tail == head <> _ : List<&2, Dr.Todo>}
      {==}

def rev.append(a: List<&2, Dr.Todo>, +b: List<&2, Dr.Todo>, +c: List<&2, Dr.Todo>) -> {Dr.Todos.rev(Dr.Todos.rev(a, b), c) == Dr.Todos.rev(b, List.append(&2, Dr.Todo, a, c)) : List<&2, Dr.Todo>}:
  match a:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(List<&2, Dr.Todo>, Dr.Todos.rev(Dr.Todos.rev(tail, head <> b), c), Dr.Todos.rev(head <> b, List.append(&2, Dr.Todo, tail, c)), rev.append(tail, head <> b, c)) :
        {_ == Dr.Todos.rev(b, List.append(&2, Dr.Todo, head <> tail, c)) : List<&2, Dr.Todo>}
      {==}

def take.none(td: List<&2, Dr.Todo>) -> {List.take(&2, Dr.Todo, td, 0n) == Nil{} : List<&2, Dr.Todo>}:
  match td:
    case Nil{}:
      {==}
    case Con{head, tail}:
      {==}

def down.le(td: List<&2, Dr.Todo>, +v: Nat, +u: Nat, +d: R.True(W.Todos.go_down(td, v, u))) -> R.True(Nat.is_le(u, v)):
  match td:
    case Nil{}:
      %G.nat.eq(v, u, d) : R.True(Nat.is_le(_, v))
      le.self(v)
    case Con{Dr.Todo{+w, _}, +rest}:
      %Equal.sym(Nat, v, 1n+w, G.nat.eq(v, 1n+w, K.and.l(Nat.is_eq(v, 1n+w), W.Todos.go_down(rest, w, u), d))) : R.True(Nat.is_le(u, _))
      le.up(u, w, down.le(rest, w, u, K.and.r(Nat.is_eq(v, 1n+w), W.Todos.go_down(rest, w, u), d)))

# as many templates as there are numbers
def take.fresh(fresh: List<&2, Dr.Todo>, +done: List<&2, Dr.Todo>, +m: Nat, +u: Nat, +d: R.True(W.Todos.go_down(fresh, m, u))) ->
  {List.take(&2, Dr.Todo, List.append(&2, Dr.Todo, fresh, done), Nat.sub(m, u)) == fresh : List<&2, Dr.Todo>}:
  match fresh:
    case Nil{}:
      %G.nat.eq(m, u, d) : {List.take(&2, Dr.Todo, done, Nat.sub(m, _)) == Nil{} : List<&2, Dr.Todo>}
      %Equal.sym(Nat, Nat.sub(m, m), 0n, sub.self(m)) : {List.take(&2, Dr.Todo, done, _) == Nil{} : List<&2, Dr.Todo>}
      take.none(done)
    case Con{Dr.Todo{+v, +t}, +rest}:
      +d2 = K.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d)
      %Equal.sym(Nat, m, 1n+v, G.nat.eq(m, 1n+v, K.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d))) : {List.take(&2, Dr.Todo, Con{Dr.Todo{v, t}, List.append(&2, Dr.Todo, rest, done)}, Nat.sub(_, u)) == Con{Dr.Todo{v, t}, rest} : List<&2, Dr.Todo>}
      %Equal.sym(Nat, Nat.sub(1n+v, u), 1n+Nat.sub(v, u), sub.up(u, v, down.le(rest, v, u, d2))) : {List.take(&2, Dr.Todo, Con{Dr.Todo{v, t}, List.append(&2, Dr.Todo, rest, done)}, _) == Con{Dr.Todo{v, t}, rest} : List<&2, Dr.Todo>}
      Equal.cong(List<&2, Dr.Todo>, List<&2, Dr.Todo>, z => Con{Dr.Todo{v, t}, z}, List.take(&2, Dr.Todo, List.append(&2, Dr.Todo, rest, done), Nat.sub(v, u)), rest, take.fresh(rest, done, v, u, d2))

def down.same(td: List<&2, Dr.Todo>, +m: Nat, +n: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(td, m, lo)), +e: R.True(W.Todos.go_down(td, n, lo))) -> {m == n : Nat}:
  match td:
    case Nil{}:
      Equal.trans(Nat, m, lo, n, G.nat.eq(m, lo, d), Equal.sym(Nat, n, lo, G.nat.eq(n, lo, e)))
    case Con{Dr.Todo{+v, _}, +rest}:
      Equal.trans(Nat, m, 1n+v, n, G.nat.eq(m, 1n+v, K.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, lo), d)), Equal.sym(Nat, n, 1n+v, G.nat.eq(n, 1n+v, K.and.l(Nat.is_eq(n, 1n+v), W.Todos.go_down(rest, v, lo), e))))

def down.diff(new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +m: Nat, +n: Nat, +lo: Nat, +d: R.True(W.Todos.go_down(List.append(&2, Dr.Todo, new, td), m, lo)), +e: R.True(W.Todos.go_down(td, n, lo))) -> R.True(W.Todos.go_down(new, m, n)):
  match new:
    case Nil{}:
      %down.same(td, m, n, lo, d, e) : R.True(Nat.is_eq(m, _))
      Kt.eq.refl(m)
    case Con{Dr.Todo{+v, _}, +rest}:
      K.and.i(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, n), K.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(List.append(&2, Dr.Todo, rest, td), v, lo), d),
        down.diff(rest, td, v, n, lo, K.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(List.append(&2, Dr.Todo, rest, td), v, lo), d), e))

def down.end(fresh: List<&2, Dr.Todo>, -done: List<&2, Dr.Todo>, +m: Nat, +u: Nat, +d: R.True(W.Todos.go_down(fresh, m, u)), +q: {Nat.is_lt(u, m) == False{} : Bool}) -> {List.append(&2, Dr.Todo, fresh, done) == done : List<&2, Dr.Todo>}:
  match fresh:
    case Nil{}:
      {==}
    case Con{Dr.Todo{+v, +t}, +rest}:
      K.ft({List.append(&2, Dr.Todo, Con{Dr.Todo{v, t}, rest}, done) == done : List<&2, Dr.Todo>}, Equal.trans(Bool, True{}, Nat.is_lt(u, m), False{},
        (%Equal.sym(Nat, m, 1n+v, G.nat.eq(m, 1n+v, K.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d))) : {True{} == Nat.is_lt(u, _) : Bool}; Equal.sym(Bool, Nat.is_lt(u, 1n+v), True{}, le.lt(u, v, down.le(rest, v, u, K.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d))))), q))

# Blocks in a world that grows
# ----------------------------

def block.more(~limits: Cfg.Limits, -b: Fl.Block, -u: Nat, -t: Dr.Tpl, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, -w2: Dr.World, g: W.World.grows(w, w2), h: W.Block.made(~limits, b, u, t, cx, lo, w)) -> W.Block.made(~limits, b, u, t, cx, lo, w2):
  (+c, h1) = h
  (+w1, h2) = h1
  (+o1, h3) = h2
  (+w3, h4) = h3
  (+o2, h5) = h4
  (e, h6) = h5
  (f, h7) = h6
  (d, g0) = h7
  (c, (w1, (o1, (w3, (o2, (e, (f, (d, G.grows.trans(w3, w, w2, g0, g)))))))))

def blocks.more(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, -w2: Dr.World, +g: W.World.grows(w, w2), h: W.Blocks.made(~limits, bs, td, cx, lo, w)) -> W.Blocks.made(~limits, bs, td, cx, lo, w2):
  match bs td:
    case Nil{} Nil{}:
      Unit{}
    case Con{+b, +bs2} Con{Dr.Todo{+u, +t}, +td2}:
      (a, k) = h
      (block.more(~limits, b, u, t, cx, lo, w, w2, g, a), blocks.more(~limits, bs2, td2, cx, lo, w, w2, g, k))
    case Nil{} Con{_, _}:
      Empty.absurd(Empty, h)
    case Con{_, _} Nil{}:
      Empty.absurd(Empty, h)

# Worlds between two blocks
# -------------------------

# what w says is true for the next block, which has no plain version yet; the template t
# does not matter then
def Good(w: Dr.World, -t: Dr.Tpl, -lo: Nat) -> Data:
  W.World.fits(Dr.World.plain(w, None{}), t, lo)

def good.any(w: Dr.World, -t: Dr.Tpl, -t2: Dr.Tpl, -lo: Nat, f: Good(w, t, lo)) -> Good(w, t2, lo):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      f

def good.of(w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Good(w, t, lo):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      {\{Tuple: f1 => f2 => {\{Tuple: f21 => f22 => Tuple{f1, Tuple{f21, Unit{}}}} : R.P2(W.Memos.fit(ms, td), W.Plain.fits(pl, td, t)) -> Good(Dr.World{u, ms, td, z, pl}, t, lo)}(f2)} : W.World.fits(Dr.World{u, ms, td, z, pl}, t, lo) -> Good(Dr.World{u, ms, td, z, pl}, t, lo)}(f)

def good.down(w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: Good(w, t, lo)) -> R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      (d, _) = f
      d

def plain.grows(w: Dr.World, -w2: Dr.World, g: W.World.grows(Dr.World.plain(w, None{}), w2)) -> W.World.grows(w, w2):
  match w:
    case Dr.World{u, ms, td, z, pl}:
      g

def driven.plain(r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, +w: Dr.World, h: Ru.Driven.fits(r, t, lo, Dr.World.plain(w, None{}))) -> Ru.Driven.fits(r, t, lo, w):
  match r:
    case Dr.Driven{c, w1, h1}:
      match c:
        case None{}:
          Unit{}
        case Some{value}:
          match h:
            case Tuple{fst, snd}:
              Tuple{fst, plain.grows(w, w1, snd)}

# The code of a template
# ----------------------

def drive.of(~limits: Cfg.Limits, s: Maybe<&2, Dr.St>, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, f: Good(w, t, lo)) -> Ru.Driven.fits(Dr.Tpl.drive.of(~limits, s, cx, t, w, h), t, lo, w):
  match s:
    case Some{+s0}:
      %Equal.sym(Dr.Driven, Dr.Tpl.drive.of(~limits, Some{s0}, cx, t, w, h), Dr.Drive.run(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), h), Fr.drive.of(~limits, s0, cx, t, w, h)) : Ru.Driven.fits(_, t, lo, w)
      driven.plain(Dr.Drive.run(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), h), t, lo, w,
        Ru.run.go(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), h, lo, Dr.World.plain(w, None{}),
          Ru.next.of(~limits, Dr.World.plain(w, None{}), cx, s0, t, lo, Dr.World.plain(w, None{}), f, G.grows.refl(Dr.World.plain(w, None{})))))
    case None{}:
      Unit{}

def drive.fits(~limits: Cfg.Limits, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, f: Good(w, t, lo)) -> Ru.Driven.fits(Dr.Tpl.drive(~limits, t, cx, w, h), t, lo, w):
  drive.of(~limits, Dr.Tpl.start(~limits, t, cx), cx, t, w, h, lo, f)

# A round
# -------

# the blocks bs are those of the templates done, then bs0
def Made.at(~limits: Cfg.Limits, -bs: List<&2, Fl.Block>, -done: List<&2, Dr.Todo>, -w: Dr.World, -cx: Dr.Ctx, -lo: Nat, -bs0: List<&2, Fl.Block>) -> Data:
  Sigma<&2, &2, List<&2, Fl.Block>, new => R.P2({bs == List.append(&2, Fl.Block, new, bs0) : List<&2, Fl.Block>}, W.Blocks.made(~limits, new, done, cx, lo, w))>

# r, if no block failed, has the blocks of done, and its world is true and grew from wb
def Step.fits(~limits: Cfg.Limits, r: Dr.Blocks, -done: List<&2, Dr.Todo>, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -wb: Dr.World, -bs0: List<&2, Fl.Block>) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      R.P3(Good(w, t, lo), W.World.grows(wb, w), Made.at(~limits, bs, done, w, cx, lo, bs0))
    case Dr.Blocks{None{}, _, _}:
      Unit

def made.next(~limits: Cfg.Limits, +b: Fl.Block, -u: Nat, -t: Dr.Tpl, -bs: List<&2, Fl.Block>, +done: List<&2, Dr.Todo>, -w: Dr.World, -w2: Dr.World, -cx: Dr.Ctx, -lo: Nat, +bs0: List<&2, Fl.Block>, +g: W.World.grows(w, w2), h: W.Block.made(~limits, b, u, t, cx, lo, w2),
  m: Made.at(~limits, bs, done, w, cx, lo, bs0)) -> Made.at(~limits, Con{b, bs}, Con{Dr.Todo{u, t}, done}, w2, cx, lo, bs0):
  (+new, q) = m
  (e, k) = q
  (Con{b, new}, (Equal.cong(List<&2, Fl.Block>, List<&2, Fl.Block>, z => Con{b, z}, bs, List.append(&2, Fl.Block, new, bs0), e), (h, blocks.more(~limits, new, done, cx, lo, w, w2, g, k))))

# r: what the template t of the block u gives
def block.step(~limits: Cfg.Limits, r: Dr.Driven, +cx: Dr.Ctx, +u: Nat, +t: Dr.Tpl, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, -t0: Dr.Tpl, -wb: Dr.World, +bs0: List<&2, Fl.Block>, +done: List<&2, Dr.Todo>, -last: List<&2, Dr.Todo>,
  -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, e: {Dr.Tpl.drive(~limits, t, cx, w, h) == r : Dr.Driven}, f: Good(w, t0, lo), g: W.World.grows(wb, w), m: Made.at(~limits, bs, done, w, cx, lo, bs0), d: Ru.Driven.fits(r, t, lo, w),
  k: @+bs2: List<&2, Fl.Block> -> @+w2: Dr.World -> @+h2: Dr.Chooser -> @f: Good(w2, t0, lo) -> @g: W.World.grows(wb, w2) -> @m: Made.at(~limits, bs2, Con{Dr.Todo{u, t}, done}, w2, cx, lo, bs0) -> Step.fits(~limits, next(bs2, w2, h2), last, cx, lo, t0, wb, bs0)) ->
  Step.fits(~limits, Dr.Driven.block(r, c => Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c), bs, next), last, cx, lo, t0, wb, bs0):
  match r:
    case Dr.Driven{Some{+c}, +w2, +h2}:
      Ki.p2.use(W.World.fits(w2, t, lo), W.World.grows(w, w2), Step.fits(~limits, next(Con{Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c), bs}, w2, h2), last, cx, lo, t0, wb, bs0), d,
        f2 => g2 => k(Con{Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c), bs}, w2, h2, good.any(w2, t, t0, lo, good.of(w2, t, lo, f2)), G.grows.trans(wb, w, w2, g, g2),
          made.next(~limits, Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c), u, t, bs, done, w, w2, cx, lo, bs0, g2, (c, (w, (h, (w2, (h2, ({==}, (good.any(w, t0, t, lo, f), (e, G.grows.refl(w2))))))))), m)))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def todos.run(~limits: Cfg.Limits, todo: List<&2, Dr.Todo>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, -t0: Dr.Tpl, -wb: Dr.World, +bs0: List<&2, Fl.Block>, +done: List<&2, Dr.Todo>, +f: Good(w, t0, lo), g: W.World.grows(wb, w),
  m: Made.at(~limits, bs, done, w, cx, lo, bs0)) -> Step.fits(~limits, Dr.Todos.run(~limits, todo, cx, bs, w, h), Dr.Todos.rev(todo, done), cx, lo, t0, wb, bs0):
  match todo:
    case Nil{}:
      (f, (g, m))
    case Con{Dr.Todo{+u, +t}, +rest}:
      block.step(~limits, Dr.Tpl.drive(~limits, t, cx, w, h), cx, u, t, bs, w, h, lo, t0, wb, bs0, done, Dr.Todos.rev(rest, Con{Dr.Todo{u, t}, done}), bs2 => w2 => h2 => Dr.Todos.run(~limits, rest, cx, bs2, w2, h2), {==}, f, g, m,
        drive.fits(~limits, t, cx, w, h, lo, good.any(w, t0, t, lo, f)), bs2 => w2 => h2 => f2 => g2 => m2 => todos.run(~limits, rest, cx, bs2, w2, h2, lo, t0, wb, bs0, Con{Dr.Todo{u, t}, done}, f2, g2, m2))

# the templates that a round writes, then the older ones
def new.rev(w: Dr.World, +u: Nat, +fresh: List<&2, Dr.Todo>, +done: List<&2, Dr.Todo>, +e: {W.World.todos(w) == List.append(&2, Dr.Todo, fresh, done) : List<&2, Dr.Todo>}, +d: R.True(W.Todos.go_down(fresh, Dr.World.count(w), u))) ->
  {Dr.Todos.rev(Dr.Todos.new(w, u), done) == W.World.todos(w) : List<&2, Dr.Todo>}:
  match w:
    case Dr.World{+m, +ms, +td, +z, +pl}:
      %Equal.sym(List<&2, Dr.Todo>, td, List.append(&2, Dr.Todo, fresh, done), e) : {Dr.Todos.rev(Dr.Todos.rev(List.take(&2, Dr.Todo, _, Nat.sub(m, u)), Nil{}), done) == _ : List<&2, Dr.Todo>}
      %Equal.sym(List<&2, Dr.Todo>, List.take(&2, Dr.Todo, List.append(&2, Dr.Todo, fresh, done), Nat.sub(m, u)), fresh, take.fresh(fresh, done, m, u, d)) :
        {Dr.Todos.rev(Dr.Todos.rev(_, Nil{}), done) == List.append(&2, Dr.Todo, fresh, done) : List<&2, Dr.Todo>}
      rev.append(fresh, Nil{}, done)

# All rounds
# ----------

# r, if no block failed: the templates of its world are fresh, whose numbers start at u,
# and done; and those have their block
def Round.fits(~limits: Cfg.Limits, r: Dr.Blocks, -u: Nat, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, List<&2, Dr.Todo>, fresh => Sigma<&2, &2, List<&2, Dr.Todo>, done =>
        R.P5({W.World.todos(w) == List.append(&2, Dr.Todo, fresh, done) : List<&2, Dr.Todo>}, R.True(W.Todos.go_down(fresh, Dr.World.count(w), u)), Good(w, t, lo), W.World.grows(w0, w), Made.at(~limits, bs, done, w, cx, lo, bs0))>>
    case Dr.Blocks{None{}, _, _}:
      Unit

# r, if no block failed, has the blocks of all templates of its world
def All.fits(~limits: Cfg.Limits, r: Dr.Blocks, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      R.P3(Good(w, t, lo), W.World.grows(w0, w), Made.at(~limits, bs, W.World.todos(w), w, cx, lo, bs0))
    case Dr.Blocks{None{}, _, _}:
      Unit

def next.down(+fresh: List<&2, Dr.Todo>, +w: Dr.World, +w2: Dr.World, +lo: Nat, e: {W.World.todos(w2) == List.append(&2, Dr.Todo, fresh, W.World.todos(w)) : List<&2, Dr.Todo>},
  d2: R.True(W.Todos.go_down(W.World.todos(w2), Dr.World.count(w2), lo)), d: R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo))) -> R.True(W.Todos.go_down(fresh, Dr.World.count(w2), Dr.World.count(w))):
  down.diff(fresh, W.World.todos(w), Dr.World.count(w2), Dr.World.count(w), lo, (%e : R.True(W.Todos.go_down(_, Dr.World.count(w2), lo)); d2), d)

# w: the world before the round
def round.next(~limits: Cfg.Limits, r: Dr.Blocks, +w: Dr.World, -cx: Dr.Ctx, +lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>, f: Good(w, t, lo), g: W.World.grows(w0, w), h: Step.fits(~limits, r, W.World.todos(w), cx, lo, t, w, bs0)) ->
  Round.fits(~limits, r, Dr.World.count(w), cx, lo, t, w0, bs0):
  match r:
    case Dr.Blocks{Some{+bs}, +w2, _}:
      (+f2, h1) = h
      (g2, m) = h1
      Ki.sig.use(List<&2, Dr.Todo>, p => {W.World.todos(w2) == List.append(&2, Dr.Todo, p, W.World.todos(w)) : List<&2, Dr.Todo>}, Round.fits(~limits, Dr.Blocks{Some{bs}, w2, Dr.Chooser{Dr.Oracle.bad{}, Nil{}}}, Dr.World.count(w), cx, lo, t, w0, bs0), g2,
        fresh => e => (fresh, (W.World.todos(w), (e, (next.down(fresh, w, w2, lo, e, good.down(w2, t, lo, f2), good.down(w, t, lo, f)), (f2, (G.grows.trans(w0, w, w2, g, (fresh, e)), m)))))))
    case Dr.Blocks{None{}, _, _}:
      Unit{}

def round.of(~limits: Cfg.Limits, more: Bool, +p: Nat, +cx: Dr.Ctx, +u: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, -t: Dr.Tpl, -w0: Dr.World, +bs0: List<&2, Fl.Block>, +fresh: List<&2, Dr.Todo>, +done: List<&2, Dr.Todo>,
  +e: {W.World.todos(w) == List.append(&2, Dr.Todo, fresh, done) : List<&2, Dr.Todo>}, +d: R.True(W.Todos.go_down(fresh, Dr.World.count(w), u)), +f: Good(w, t, lo), g: W.World.grows(w0, w), m: Made.at(~limits, bs, done, w, cx, lo, bs0),
  q: {Nat.is_lt(u, Dr.World.count(w)) == more : Bool}, ih: @+r: Dr.Blocks -> @h: Round.fits(~limits, r, Dr.World.count(w), cx, lo, t, w0, bs0) -> All.fits(~limits, Dr.Rounds.run(~limits, p, cx, Dr.World.count(w), r), cx, lo, t, w0, bs0)) ->
  All.fits(~limits, Dr.Rounds.if(more, bs, w, h, bs2 => +w2 => h2 => Dr.Rounds.run(~limits, p, cx, Dr.World.count(w2), Dr.Todos.run(~limits, Dr.Todos.new(w2, u), cx, bs2, w2, h2))), cx, lo, t, w0, bs0):
  match more:
    case True{}:
      ih(Dr.Todos.run(~limits, Dr.Todos.new(w, u), cx, bs, w, h), round.next(~limits, Dr.Todos.run(~limits, Dr.Todos.new(w, u), cx, bs, w, h), w, cx, lo, t, w0, bs0, f, g,
        (%new.rev(w, u, fresh, done, e, d) : Step.fits(~limits, Dr.Todos.run(~limits, Dr.Todos.new(w, u), cx, bs, w, h), _, cx, lo, t, w, bs0); todos.run(~limits, Dr.Todos.new(w, u), cx, bs, w, h, lo, t, w, bs0, done, f, G.grows.refl(w), m))))
    case False{}:
      (f, (g, (%Equal.sym(List<&2, Dr.Todo>, W.World.todos(w), done, Equal.trans(List<&2, Dr.Todo>, W.World.todos(w), List.append(&2, Dr.Todo, fresh, done), done, e, down.end(fresh, done, Dr.World.count(w), u, d, q))) :
        Made.at(~limits, bs, _, w, cx, lo, bs0); m)))

def rounds.go(~limits: Cfg.Limits, n: Nat, +cx: Dr.Ctx, +u: Nat, r: Dr.Blocks, +lo: Nat, -t: Dr.Tpl, -w0: Dr.World, +bs0: List<&2, Fl.Block>, h: Round.fits(~limits, r, u, cx, lo, t, w0, bs0)) -> All.fits(~limits, Dr.Rounds.run(~limits, n, cx, u, r), cx, lo, t, w0, bs0):
  match n r:
    case 0n Dr.Blocks{Some{_}, _, _}:
      Unit{}
    case 0n Dr.Blocks{None{}, _, _}:
      Unit{}
    case 1n+_ Dr.Blocks{None{}, _, _}:
      Unit{}
    case 1n+(+p) Dr.Blocks{Some{+bs}, +w, +c}:
      (+fresh, h1) = h
      (+done, h2) = h1
      (+e, h3) = h2
      (+d, h4) = h3
      (+f, h5) = h4
      (g, m) = h5
      round.of(~limits, Nat.is_lt(u, Dr.World.count(w)), p, cx, u, bs, w, c, lo, t, w0, bs0, fresh, done, e, d, f, g, m, {==}, r2 => k => rounds.go(~limits, p, cx, Dr.World.count(w), r2, lo, t, w0, bs0, k))

# The law
# -------

def rounds.all(~limits: Cfg.Limits, +n: Nat, +cx: Dr.Ctx, +lo: Nat, +bs0: List<&2, Fl.Block>, +w0: Dr.World, +h0: Dr.Chooser, -t: Dr.Tpl, +f: Good(w0, t, lo)) -> All.fits(~limits, Dr.Rounds.run(~limits, n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}), cx, lo, t, w0, bs0):
  rounds.go(~limits, n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}, lo, t, w0, bs0, (W.World.todos(w0), (Nil{}, (append.nil(W.World.todos(w0)), (good.down(w0, t, lo, f), (f, (G.grows.refl(w0), (Nil{}, ({==}, Unit{})))))))))

# what the last world says is true
def rounds.fits(~limits: Cfg.Limits, +n: Nat, +cx: Dr.Ctx, +lo: Nat, +bs0: List<&2, Fl.Block>, +w0: Dr.World, +h0: Dr.Chooser, +t: Dr.Tpl, f: W.World.fits(Dr.World.plain(w0, None{}), t, lo), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  e: {Dr.Rounds.run(~limits, n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}) -> W.World.fits(Dr.World.plain(w, None{}), t, lo):
  Ki.fst(Good(w, t, lo), R.P2(W.World.grows(w0, w), Made.at(~limits, bs, W.World.todos(w), w, cx, lo, bs0)), (%e : All.fits(~limits, _, cx, lo, t, w0, bs0); rounds.all(~limits, n, cx, lo, bs0, w0, h0, t, f)))

# so its numbers go down to lo
def rounds.down(~limits: Cfg.Limits, +n: Nat, +cx: Dr.Ctx, +lo: Nat, +bs0: List<&2, Fl.Block>, +w0: Dr.World, +h0: Dr.Chooser, +t: Dr.Tpl, f: W.World.fits(Dr.World.plain(w0, None{}), t, lo), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  e: {Dr.Rounds.run(~limits, n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}) -> R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)):
  good.down(w, t, lo, rounds.fits(~limits, n, cx, lo, bs0, w0, h0, t, f, bs, w, h, e))

def rounds.out(~limits: Cfg.Limits, -bs: List<&2, Fl.Block>, -w: Dr.World, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>, h: R.P3(Good(w, t, lo), W.World.grows(w0, w), Made.at(~limits, bs, W.World.todos(w), w, cx, lo, bs0))) ->
  &new: List<&2, Fl.Block> -> R.P3({bs == List.append(&2, Fl.Block, new, bs0) : List<&2, Fl.Block>}, W.World.grows(w0, w), W.Blocks.made(~limits, new, W.World.todos(w), cx, lo, w)):
  (_, h1) = h
  (g, m) = h1
  (new, q) = m
  (e, k) = q
  (new, (e, (g, k)))

def W.rounds.made(limits, n, cx, lo, bs0, w0, h0, t, f, bs, w, h, e):
  rounds.out(~limits, bs, w, cx, lo, t, w0, bs0, (%e : All.fits(~limits, _, cx, lo, t, w0, bs0); rounds.all(~limits, n, cx, lo, bs0, w0, h0, t, f)))
