# Drive: at the end of the rounds each template has its block
# ===========================================================
#
# Law rounds.made. A round writes the blocks of the templates that the last one asked for
# (fresh). done: the templates that have their block.

import Base
import ../../Flow/impl.bend as Fl
import ../impl.bend as Dr
import ./rel.bend as R
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_run.bend as Ru
import ./fast_run.bend as Fr
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ../../../Shared/proofs/arith.bend as A1
import ./terms.bend as Te
import ../../Naive/proofs/kit.bend as K

# Numbers
# -------

def sub.up(u: Nat, v: Nat, h: K1.Yes(Nat.is_le(u, v))) -> {Nat.sub(1n+v, u) == 1n+Nat.sub(v, u) : Nat}:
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

def rev.append(a: List<&2, Dr.Todo>, +b: List<&2, Dr.Todo>, +c: List<&2, Dr.Todo>) -> {Dr.Todos.rev(Dr.Todos.rev(a, b), c) == Dr.Todos.rev(b, Te.append.of3(a, c)) : List<&2, Dr.Todo>}:
  match a:
    case Nil{}:
      {==}
    case Con{head, tail}:
      %Equal.sym(List<&2, Dr.Todo>, Dr.Todos.rev(Dr.Todos.rev(tail, head <> b), c), Dr.Todos.rev(head <> b, Te.append.of3(tail, c)), rev.append(tail, head <> b, c)) :
        {_ == Dr.Todos.rev(b, List.append(&2, Dr.Todo, head <> tail, c)) : List<&2, Dr.Todo>}
      {==}

def down.le(td: List<&2, Dr.Todo>, +v: Nat, +u: Nat, +d: K1.Yes(W.Todos.go_down(td, v, u))) -> K1.Yes(Nat.is_le(u, v)):
  match td:
    case Nil{}:
      %K1.eq.nat(v, u, d) : K1.Yes(Nat.is_le(_, v))
      K1.le.refl(v)
    case Con{Dr.Todo{+w, _}, +rest}:
      %Equal.sym(Nat, v, 1n+w, K1.eq.nat(v, 1n+w, K1.and.l(Nat.is_eq(v, 1n+w), W.Todos.go_down(rest, w, u), d))) : K1.Yes(Nat.is_le(u, _))
      K1.le.succ(u, w, down.le(rest, w, u, K1.and.r(Nat.is_eq(v, 1n+w), W.Todos.go_down(rest, w, u), d)))

# as many templates as there are numbers
def take.fresh(fresh: List<&2, Dr.Todo>, +done: List<&2, Dr.Todo>, +m: Nat, +u: Nat, +d: K1.Yes(W.Todos.go_down(fresh, m, u))) ->
  {List.take(&2, Dr.Todo, Te.append.of3(fresh, done), Nat.sub(m, u)) == fresh : List<&2, Dr.Todo>}:
  match fresh:
    case Nil{}:
      %K1.eq.nat(m, u, d) : {List.take(&2, Dr.Todo, done, Nat.sub(m, _)) == Nil{} : List<&2, Dr.Todo>}
      %Equal.sym(Nat, Nat.sub(m, m), 0n, A1.sub.same(m)) : {List.take(&2, Dr.Todo, done, _) == Nil{} : List<&2, Dr.Todo>}
      {\{Nil: {==}; \{Con: _ => _ => {==}; \{}}} : @td2: List<&2, Dr.Todo> -> {List.take(&2, Dr.Todo, td2, 0n) == Nil{} : List<&2, Dr.Todo>}}(done)
    case Con{Dr.Todo{+v, +t}, +rest}:
      -t1 = Te.append.of3(rest, done)
      +d2 = K1.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d)
      %Equal.sym(Nat, m, 1n+v, K1.eq.nat(m, 1n+v, K1.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d))) : {List.take(&2, Dr.Todo, Con{Dr.Todo{v, t}, t1}, Nat.sub(_, u)) == fresh : List<&2, Dr.Todo>}
      %Equal.sym(Nat, Nat.sub(1n+v, u), 1n+Nat.sub(v, u), sub.up(u, v, down.le(rest, v, u, d2))) : {List.take(&2, Dr.Todo, Con{Dr.Todo{v, t}, t1}, _) == fresh : List<&2, Dr.Todo>}
      %take.fresh(rest, done, v, u, d2) : {Con{Dr.Todo{v, t}, List.take(&2, Dr.Todo, t1, Nat.sub(v, u))} == Con{Dr.Todo{v, t}, _} : List<&2, Dr.Todo>}
      {==}

def down.diff(new: List<&2, Dr.Todo>, +td: List<&2, Dr.Todo>, +m: Nat, +n: Nat, +lo: Nat, +d: K1.Yes(W.Todos.go_down(Te.append.of3(new, td), m, lo)), +e: K1.Yes(W.Todos.go_down(td, n, lo))) -> K1.Yes(W.Todos.go_down(new, m, n)):
  match new:
    case Nil{}:
      %{\{Nil: d2 => e2 => (%Equal.sym(Nat, n, lo, K1.eq.nat(n, lo, e2)) : {m == _ : Nat}; K1.eq.nat(m, lo, d2)); \{Con: \{Dr.Todo: +v2 => _ => +rest2 => d2 => e2 => (%Equal.sym(Nat, n, 1n+v2, K1.eq.nat(n, 1n+v2, K1.and.l(Nat.is_eq(n, 1n+v2), W.Todos.go_down(rest2, v2, lo), e2))) : {m == _ : Nat}; K1.eq.nat(m, 1n+v2, K1.and.l(Nat.is_eq(m, 1n+v2), W.Todos.go_down(rest2, v2, lo), d2))); \{}}; \{}}} : @td2: List<&2, Dr.Todo> -> @+d2: K1.Yes(W.Todos.go_down(td2, m, lo)) -> @+e2: K1.Yes(W.Todos.go_down(td2, n, lo)) -> {m == n : Nat}}(td, d, e) : K1.Yes(Nat.is_eq(m, _))
      K1.eq.refl(m)
    case Con{Dr.Todo{+v, _}, +rest}:
      -t1 = W.Todos.go_down(Te.append.of3(rest, td), v, lo)
      K1.and.i(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, n), K1.and.l(Nat.is_eq(m, 1n+v), t1, d), down.diff(rest, td, v, n, lo, K1.and.r(Nat.is_eq(m, 1n+v), t1, d), e))

# Blocks in a world that grows
# ----------------------------

def block.more(-b: Fl.Block, -u: Nat, -t: Dr.Tpl, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, -w2: Dr.World, g: W.World.grows(w, w2), h: W.Block.made(b, u, t, cx, lo, w)) -> W.Block.made(b, u, t, cx, lo, w2):
  (+c, h1) = h
  (+w1, h2) = h1
  (+o1, h3) = h2
  (+w3, h4) = h3
  (+o2, h5) = h4
  (e, h6) = h5
  (f, h7) = h6
  (d, g0) = h7
  (c, (w1, (o1, (w3, (o2, (e, (f, (d, G.grows.trans(w3, w, w2, g0, g)))))))))

def blocks.more(bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, -w2: Dr.World, +g: W.World.grows(w, w2), h: W.Blocks.made(bs, td, cx, lo, w)) -> W.Blocks.made(bs, td, cx, lo, w2):
  match bs td:
    case Nil{} Nil{}:
      Unit{}
    case Con{+b, +bs2} Con{Dr.Todo{+u, +t}, +td2}:
      (a, k) = h
      (block.more(b, u, t, cx, lo, w, w2, g, a), blocks.more(bs2, td2, cx, lo, w, w2, g, k))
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
    case Dr.World{_, _, _, _, _}:
      f

def good.of(w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: W.World.fits(w, t, lo)) -> Good(w, t, lo):
  match w:
    case Dr.World{_, ms, td, _, pl}:
      {\{Tuple: f1 => f2 => {\{Tuple: f21 => f22 => Tuple{f1, Tuple{f21, Unit{}}}} : K1.P2(W.Memos.fit(ms, td), W.Plain.fits(pl, td, t)) -> Good(w, t, lo)}(f2)} : W.World.fits(w, t, lo) -> Good(w, t, lo)}(f)

def good.down(w: Dr.World, -t: Dr.Tpl, -lo: Nat, f: Good(w, t, lo)) -> W.Yes.go_down(w, lo):
  match w:
    case Dr.World{_, _, _, _, _}:
      (d, _) = f
      d

def plain.grows(w: Dr.World, -w2: Dr.World, g: W.World.grows(Dr.World.plain(w, None{}), w2)) -> W.World.grows(w, w2):
  match w:
    case Dr.World{_, _, _, _, _}:
      g

def driven.plain(r: Dr.Driven, -t: Dr.Tpl, -lo: Nat, +w: Dr.World, h: Ru.Driven.fits(r, t, lo, Dr.World.plain(w, None{}))) -> Ru.Driven.fits(r, t, lo, w):
  match r:
    case Dr.Driven{c, w1, _}:
      match c:
        case None{}:
          Unit{}
        case Some{_}:
          match h:
            case Tuple{fst, snd}:
              Tuple{fst, plain.grows(w, w1, snd)}

def drive.fits(+t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, f: Good(w, t, lo)) -> Ru.Driven.fits(Dr.Tpl.drive(t, cx, w, h), t, lo, w):
  +t1 = Dr.World.plain(w, None{})
  By.maybe(Dr.St, Dr.Tpl.start(t, cx), s => Ru.Driven.fits(Dr.Tpl.drive.of(s, cx, t, w, h), t, lo, w), Unit{}, +s0 => (+t2 = Dr.Drive.run(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s0, t1), h); (%Equal.sym(Dr.Driven, Dr.Tpl.drive.of(Some{s0}, cx, t, w, h), t2, Fr.drive.of(s0, cx, t, w, h)) : Ru.Driven.fits(_, t, lo, w); driven.plain(t2, t, lo, w, Ru.run.go(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s0, t1), h, lo, t1, Ru.next.of(t1, cx, s0, t, lo, t1, f, G.grows.refl(t1)))))))

# A round
# -------

# the blocks bs are those of the templates done, then bs0
def Made.at(-bs: List<&2, Fl.Block>, -done: List<&2, Dr.Todo>, -w: Dr.World, -cx: Dr.Ctx, -lo: Nat, -bs0: List<&2, Fl.Block>) -> Data:
  Sigma<&2, &2, List<&2, Fl.Block>, new => K1.P2({bs == Te.append.of2(new, bs0) : List<&2, Fl.Block>}, W.Blocks.made(new, done, cx, lo, w))>

# r, if no block failed, has the blocks of done, and its world is true and grew from wb
def Step.fits(r: Dr.Blocks, -done: List<&2, Dr.Todo>, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -wb: Dr.World, -bs0: List<&2, Fl.Block>) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      K1.P3(Good(w, t, lo), W.World.grows(wb, w), Made.at(bs, done, w, cx, lo, bs0))
    case Dr.Blocks{None{}, _, _}:
      Unit

def todos.run(todo: List<&2, Dr.Todo>, +cx: Dr.Ctx, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, -t0: Dr.Tpl, -wb: Dr.World, +bs0: List<&2, Fl.Block>, +done: List<&2, Dr.Todo>, +f: Good(w, t0, lo), g: W.World.grows(wb, w),
  m: Made.at(bs, done, w, cx, lo, bs0)) -> Step.fits(Dr.Todos.run(todo, cx, bs, w, h), Dr.Todos.rev(todo, done), cx, lo, t0, wb, bs0):
  match todo:
    case Nil{}:
      (f, (g, m))
    case Con{Dr.Todo{+u, +t}, +rest}:
      -t2 = Dr.Todos.rev(rest, Con{Dr.Todo{u, t}, done})
      {\{Dr.Driven: \{Some: +c => +w22 => +h22 => e3 => d2 => (+t1 = Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c); K1.both(W.World.fits(w22, t, lo), W.World.grows(w, w22), Step.fits(Dr.Todos.run(rest, cx, Con{t1, bs}, w22, h22), t2, cx, lo, t0, wb, bs0), d2, f22 => g22 => todos.run(rest, cx, Con{t1, bs}, w22, h22, lo, t0, wb, bs0, Con{Dr.Todo{u, t}, done}, good.any(w22, t, t0, lo, good.of(w22, t, lo, f22)), G.grows.trans(wb, w, w22, g, g22), {\{Tuple: +new => \{Tuple: e2 => k2 => (Con{t1, new}, (Equal.cong(List<&2, Fl.Block>, List<&2, Fl.Block>, z => Con{t1, z}, bs, Te.append.of2(new, bs0), e2), ((c, (w, (h, (w22, (h22, ({==}, (good.any(w, t0, t, lo, f), (e3, G.grows.refl(w22))))))))), blocks.more(new, done, cx, lo, w, w22, g22, k2)))); \{}}; \{}} : @m22: Made.at(bs, done, w, cx, lo, bs0) -> Made.at(Con{t1, bs}, Con{Dr.Todo{u, t}, done}, w22, cx, lo, bs0)}(m)))); \{None: _ => _ => e3 => d2 => Unit{}; \{}}}; \{}} : @r2: Dr.Driven -> @e3: {Dr.Tpl.drive(t, cx, w, h) == r2 : Dr.Driven} -> @d2: Ru.Driven.fits(r2, t, lo, w) -> Step.fits(Dr.Driven.block(r2, c2 => Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c2), bs, bs2 => w2 => h2 => Dr.Todos.run(rest, cx, bs2, w2, h2)), t2, cx, lo, t0, wb, bs0)}(Dr.Tpl.drive(t, cx, w, h), {==}, drive.fits(t, cx, w, h, lo, good.any(w, t0, t, lo, f)))

# All rounds
# ----------

# r, if no block failed: the templates of its world are fresh, whose numbers start at u,
# and done; and those have their block
def Round.fits(r: Dr.Blocks, -u: Nat, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, List<&2, Dr.Todo>, fresh => Sigma<&2, &2, List<&2, Dr.Todo>, done =>
        R.P5({W.World.todos(w) == Te.append.of3(fresh, done) : List<&2, Dr.Todo>}, K1.Yes(W.Todos.go_down(fresh, Dr.World.count(w), u)), Good(w, t, lo), W.World.grows(w0, w), Made.at(bs, done, w, cx, lo, bs0))>>
    case Dr.Blocks{None{}, _, _}:
      Unit

# r, if no block failed, has the blocks of all templates of its world
def All.fits(r: Dr.Blocks, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      K1.P3(Good(w, t, lo), W.World.grows(w0, w), Made.at(bs, W.World.todos(w), w, cx, lo, bs0))
    case Dr.Blocks{None{}, _, _}:
      Unit

def le.lt(u: Nat, v: Nat, h: R.True(Nat.is_le(u, v))) -> R.True(Nat.is_lt(u, 1n+v)):
  Ki.lt.of(u, 1n+v, h)

def down.end(fresh: List<&2, Dr.Todo>, -done: List<&2, Dr.Todo>, +m: Nat, +u: Nat, +d: R.True(W.Todos.go_down(fresh, m, u)), +q: {Nat.is_lt(u, m) == False{} : Bool}) -> {List.append(&2, Dr.Todo, fresh, done) == done : List<&2, Dr.Todo>}:
  match fresh:
    case Nil{}:
      {==}
    case Con{Dr.Todo{+v, _}, +rest}:
      K.ft({List.append(&2, Dr.Todo, fresh, done) == done : List<&2, Dr.Todo>}, Equal.trans(Bool, True{}, Nat.is_lt(u, m), False{},
        (%Equal.sym(Nat, m, 1n+v, G.nat.eq(m, 1n+v, K.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d))) : {True{} == Nat.is_lt(u, _) : Bool}; Equal.sym(Bool, Nat.is_lt(u, 1n+v), True{}, le.lt(u, v, down.le(rest, v, u, K.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(rest, v, u), d))))), q))

# the templates that a round writes, then the older ones
def new.rev(w: Dr.World, +u: Nat, +fresh: List<&2, Dr.Todo>, +done: List<&2, Dr.Todo>, +e: {W.World.todos(w) == List.append(&2, Dr.Todo, fresh, done) : List<&2, Dr.Todo>}, +d: R.True(W.Todos.go_down(fresh, Dr.World.count(w), u))) ->
  {Dr.Todos.rev(Dr.Todos.new(w, u), done) == W.World.todos(w) : List<&2, Dr.Todo>}:
  match w:
    case Dr.World{+m, _, +td, _, _}:
      %Equal.sym(List<&2, Dr.Todo>, td, List.append(&2, Dr.Todo, fresh, done), e) : {Dr.Todos.rev(Dr.Todos.rev(List.take(&2, Dr.Todo, _, Nat.sub(m, u)), Nil{}), done) == _ : List<&2, Dr.Todo>}
      %Equal.sym(List<&2, Dr.Todo>, List.take(&2, Dr.Todo, List.append(&2, Dr.Todo, fresh, done), Nat.sub(m, u)), fresh, take.fresh(fresh, done, m, u, d)) :
        {Dr.Todos.rev(Dr.Todos.rev(_, Nil{}), done) == List.append(&2, Dr.Todo, fresh, done) : List<&2, Dr.Todo>}
      rev.append(fresh, Nil{}, done)

def next.down(+fresh: List<&2, Dr.Todo>, +w: Dr.World, +w2: Dr.World, +lo: Nat, e: {W.World.todos(w2) == List.append(&2, Dr.Todo, fresh, W.World.todos(w)) : List<&2, Dr.Todo>},
  d2: R.True(W.Todos.go_down(W.World.todos(w2), Dr.World.count(w2), lo)), d: R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo))) -> R.True(W.Todos.go_down(fresh, Dr.World.count(w2), Dr.World.count(w))):
  down.diff(fresh, W.World.todos(w), Dr.World.count(w2), Dr.World.count(w), lo, (%e : R.True(W.Todos.go_down(_, Dr.World.count(w2), lo)); d2), d)

# w: the world before the round
def round.next(r: Dr.Blocks, +w: Dr.World, -cx: Dr.Ctx, +lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>, f: Good(w, t, lo), g: W.World.grows(w0, w), h: Step.fits(r, W.World.todos(w), cx, lo, t, w, bs0)) ->
  Round.fits(r, Dr.World.count(w), cx, lo, t, w0, bs0):
  match r:
    case Dr.Blocks{Some{+bs}, +w2, _}:
      (+f2, h1) = h
      (g2, m) = h1
      Ki.sig.use(List<&2, Dr.Todo>, p => {W.World.todos(w2) == List.append(&2, Dr.Todo, p, W.World.todos(w)) : List<&2, Dr.Todo>}, Round.fits(Dr.Blocks{Some{bs}, w2, Dr.Chooser{Dr.Oracle.bad{}, Nil{}}}, Dr.World.count(w), cx, lo, t, w0, bs0), g2,
        fresh => e => (fresh, (W.World.todos(w), (e, (next.down(fresh, w, w2, lo, e, good.down(w2, t, lo, f2), good.down(w, t, lo, f)), (f2, (G.grows.trans(w0, w, w2, g, (fresh, e)), m)))))))
    case Dr.Blocks{None{}, _, _}:
      Unit{}

def round.of(more: Bool, +p: Nat, +cx: Dr.Ctx, +u: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, -t: Dr.Tpl, -w0: Dr.World, +bs0: List<&2, Fl.Block>, +fresh: List<&2, Dr.Todo>, +done: List<&2, Dr.Todo>,
  +e: {W.World.todos(w) == List.append(&2, Dr.Todo, fresh, done) : List<&2, Dr.Todo>}, +d: R.True(W.Todos.go_down(fresh, Dr.World.count(w), u)), +f: Good(w, t, lo), g: W.World.grows(w0, w), m: Made.at(bs, done, w, cx, lo, bs0),
  q: {Nat.is_lt(u, Dr.World.count(w)) == more : Bool}, ih: @+r: Dr.Blocks -> @h: Round.fits(r, Dr.World.count(w), cx, lo, t, w0, bs0) -> All.fits(Dr.Rounds.run(p, cx, Dr.World.count(w), r), cx, lo, t, w0, bs0)) ->
  All.fits(Dr.Rounds.if(more, bs, w, h, bs2 => +w2 => h2 => Dr.Rounds.run(p, cx, Dr.World.count(w2), Dr.Todos.run(Dr.Todos.new(w2, u), cx, bs2, w2, h2))), cx, lo, t, w0, bs0):
  match more:
    case True{}:
      ih(Dr.Todos.run(Dr.Todos.new(w, u), cx, bs, w, h), round.next(Dr.Todos.run(Dr.Todos.new(w, u), cx, bs, w, h), w, cx, lo, t, w0, bs0, f, g,
        (%new.rev(w, u, fresh, done, e, d) : Step.fits(Dr.Todos.run(Dr.Todos.new(w, u), cx, bs, w, h), _, cx, lo, t, w, bs0); todos.run(Dr.Todos.new(w, u), cx, bs, w, h, lo, t, w, bs0, done, f, G.grows.refl(w), m))))
    case False{}:
      (f, (g, (%Equal.sym(List<&2, Dr.Todo>, W.World.todos(w), done, Equal.trans(List<&2, Dr.Todo>, W.World.todos(w), List.append(&2, Dr.Todo, fresh, done), done, e, down.end(fresh, done, Dr.World.count(w), u, d, q))) :
        Made.at(bs, _, w, cx, lo, bs0); m)))

def rounds.go(n: Nat, +cx: Dr.Ctx, +u: Nat, r: Dr.Blocks, +lo: Nat, -t: Dr.Tpl, -w0: Dr.World, +bs0: List<&2, Fl.Block>, h: Round.fits(r, u, cx, lo, t, w0, bs0)) -> All.fits(Dr.Rounds.run(n, cx, u, r), cx, lo, t, w0, bs0):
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
      round.of(Nat.is_lt(u, Dr.World.count(w)), p, cx, u, bs, w, c, lo, t, w0, bs0, fresh, done, e, d, f, g, m, {==}, r2 => k => rounds.go(p, cx, Dr.World.count(w), r2, lo, t, w0, bs0, k))

# The law
# -------

def rounds.all(+n: Nat, +cx: Dr.Ctx, +lo: Nat, +bs0: List<&2, Fl.Block>, +w0: Dr.World, +h0: Dr.Chooser, -t: Dr.Tpl, +f: Good(w0, t, lo)) -> All.fits(Dr.Rounds.run(n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}), cx, lo, t, w0, bs0):
  rounds.go(n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}, lo, t, w0, bs0, (W.World.todos(w0), (Nil{}, (append.nil(W.World.todos(w0)), (good.down(w0, t, lo, f), (f, (G.grows.refl(w0), (Nil{}, ({==}, Unit{})))))))))

# so its numbers go down to lo
def rounds.down(+n: Nat, +cx: Dr.Ctx, +lo: Nat, +bs0: List<&2, Fl.Block>, +w0: Dr.World, +h0: Dr.Chooser, +t: Dr.Tpl, f: W.World.fits(Dr.World.plain(w0, None{}), t, lo), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  e: {Dr.Rounds.run(n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}) -> W.Yes.go_down(w, lo):
  good.down(w, t, lo, K1.p2.fst(Good(w, t, lo), K1.P2(W.World.grows(w0, w), Made.at(bs, W.World.todos(w), w, cx, lo, bs0)), (%e : All.fits(_, cx, lo, t, w0, bs0); rounds.all(n, cx, lo, bs0, w0, h0, t, f))))

def rounds.out(-bs: List<&2, Fl.Block>, -w: Dr.World, -cx: Dr.Ctx, -lo: Nat, -t: Dr.Tpl, -w0: Dr.World, -bs0: List<&2, Fl.Block>, h: K1.P3(Good(w, t, lo), W.World.grows(w0, w), Made.at(bs, W.World.todos(w), w, cx, lo, bs0))) ->
  &new: List<&2, Fl.Block> -> K1.P3({bs == Te.append.of2(new, bs0) : List<&2, Fl.Block>}, W.World.grows(w0, w), W.Blocks.made(new, W.World.todos(w), cx, lo, w)):
  (_, h1) = h
  (g, m) = h1
  (new, q) = m
  (e, k) = q
  (new, (e, (g, k)))

def W.rounds.made(n, cx, lo, bs0, w0, h0, t, f, bs, w, h, e):
  rounds.out(bs, w, cx, lo, t, w0, bs0, (%e : All.fits(_, cx, lo, t, w0, bs0); rounds.all(n, cx, lo, bs0, w0, h0, t, f)))
