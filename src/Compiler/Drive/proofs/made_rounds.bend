# Drive: each block of the rounds does what K does
# ================================================
#
# Law rounds.made says how each block was made. Here is, for the block of a number, for
# which template that was; and law tpl.ok says then that the block is right.

import Base
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
import ./world_grows.bend as G
import ./world_rounds.bend as Wr
import ./made_list.bend as L
# the law tpl.ok is filled in this file
import ./drive_tpl.bend as Tp
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te

# The template of a block
# -----------------------

# the block b of the number u is one of the first ones bs0; or it was made for the
# template that the blocks td have for u
def Found(-bs0: List<&2, Fl.Block>, -td: List<&2, Dr.Todo>, +u: Nat, -b: Fl.Block, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  K1.Alt({L.at(bs0, u) == Some{b} : Maybe<&2, Fl.Block>}, Sigma<&2, &2, Dr.Tpl, t => K1.P2(W.Block.made(b, u, t, cx, lo, w), {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>})>)

def made.length(new: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, +lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +m: Nat, h: W.Blocks.made(new, td, cx, lo, w), +d: K1.Yes(W.Todos.go_down(td, m, lo)), +l: {Te.length.of4(bs0) == lo : Nat}) ->
  {List.length(&2, Fl.Block, Te.append.of2(new, bs0)) == m : Nat}:
  match new td:
    case Nil{} Nil{}:
      %Equal.sym(Nat, m, lo, K1.eq.nat(m, lo, d)) : {Te.length.of4(bs0) == _ : Nat}
      l
    case Con{_, +new2} Con{Dr.Todo{+v, _}, +td2}:
      (_, k) = h
      -t1 = List.length(&2, Fl.Block, Te.append.of2(new2, bs0))
      %Equal.sym(Nat, m, 1n+v, K1.eq.nat(m, 1n+v, K1.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(td2, v, lo), d))) : {1n+t1 == _ : Nat}
      %made.length(new2, td2, cx, lo, w, bs0, v, k, K1.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(td2, v, lo), d), l) : {1n+t1 == 1n+_ : Nat}
      {==}
    case Nil{} Con{_, _}:
      Empty.absurd({Te.length.of4(bs0) == m : Nat}, h)
    case Con{_, +new2} Nil{}:
      Empty.absurd({1n+List.length(&2, Fl.Block, Te.append.of2(new2, bs0)) == m : Nat}, h)

def found.next(left: Bool, -bs0: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +v: Nat, +t: Dr.Tpl, +u: Nat, -b: Fl.Block, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, +q: K1.No(Nat.is_eq(v, u)),
  h: K1.Data.if(left, {L.at(bs0, u) == Some{b} : Maybe<&2, Fl.Block>}, Sigma<&2, &2, Dr.Tpl, t => K1.P2(W.Block.made(b, u, t, cx, lo, w), {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>})>)) -> Found(bs0, Con{Dr.Todo{v, t}, td}, u, b, cx, lo, w):
  match left:
    case True{}:
      (left, h)
    case False{}:
      (+t2, k) = h
      (a, e) = k
      (left, (t2, (a, (%Equal.sym(Bool, Nat.is_eq(v, u), left, q) : {W.Todos.find.if(_, t, z => W.Todos.find(td, u)) == Some{t2} : Maybe<&2, Dr.Tpl>}; e))))

def found(new: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, +lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +m: Nat, +u: Nat, +b: Fl.Block, +h: W.Blocks.made(new, td, cx, lo, w), +d: K1.Yes(W.Todos.go_down(td, m, lo)), +l: {Te.length.of4(bs0) == lo : Nat},
  +e: {L.at(Te.append.of2(new, bs0), u) == Some{b} : Maybe<&2, Fl.Block>}) -> Found(bs0, td, u, b, cx, lo, w):
  match new td:
    case Nil{} Nil{}:
      (True{}, e)
    case Con{+x, +new2} Con{Dr.Todo{+v, +t}, +td2}:
      -t2 = Found(bs0, Con{Dr.Todo{v, t}, td2}, u, b, cx, lo, w)
      -t1 = L.at(Te.append.of2(new2, bs0), u)
      +d2 = K1.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(td2, v, lo), d)
      K1.both(W.Block.made(x, v, t, cx, lo, w), W.Blocks.made(new2, td2, cx, lo, w), Found(bs0, td, u, b, cx, lo, w), h, a => k => {\{True: +q2 => e3 => ih2 => (False{}, (t, ((%K1.some.inj(Fl.Block, x, b, e3) : W.Block.made(_, u, t, cx, lo, w); %K1.eq.nat(v, u, q2) : W.Block.made(x, _, t, cx, lo, w); a), (%Equal.sym(Bool, Nat.is_eq(v, u), True{}, q2) : {W.Todos.find.if(_, t, z2 => W.Todos.find(td2, u)) == Some{t} : Maybe<&2, Dr.Tpl>}; {==})))); \{False: q2 => e3 => ih2 => {\{Tuple: left => k2 => found.next(left, bs0, td2, v, t, u, b, cx, lo, w, q2, k2); \{}} : @h2: Found(bs0, td2, u, b, cx, lo, w) -> t2}(ih2(e3)); \{}}} : @hit2: Bool -> @+q2: {Nat.is_eq(v, u) == hit2 : Bool} -> @e3: {L.at.if(hit2, x, z3 => t1) == Some{b} : Maybe<&2, Fl.Block>} -> @ih2: (@e3: {t1 == Some{b} : Maybe<&2, Fl.Block>} -> Found(bs0, td2, u, b, cx, lo, w)) -> t2}(Nat.is_eq(v, u), {==}, (%made.length(new2, td2, cx, lo, w, bs0, v, k, d2, l) : {L.at.if(Nat.is_eq(_, u), x, z => t1) == Some{b} : Maybe<&2, Fl.Block>}; e), e2 => found(new2, td2, cx, lo, w, bs0, v, u, b, k, d2, l, e2)))
    case Nil{} Con{_, _}:
      Empty.absurd(Found(bs0, td, u, b, cx, lo, w), h)
    case Con{_, _} Nil{}:
      Empty.absurd(Found(bs0, td, u, b, cx, lo, w), h)

# Blocks that are right
# ---------------------

# the block b was made for the template t, which E has for it
def made.done(+b: Fl.Block, +u: Nat, +t: Dr.Tpl, +cx: Dr.Ctx, +lo: Nat, +w: Dr.World, +E: D.Env, h: W.Block.made(b, u, t, cx, lo, w), after: K1.Yes(W.Ctx.after(cx, lo)), ctx: W.Ctx.made(cx, E), own: W.Todos.own(W.World.todos(w), cx, E),
  calls: W.Entries(E), +mine: W.Own(E, Dr.Ctx.fn(cx, u), t), +p: Fs.Prog) -> W.Block.done(p, E, Dr.Ctx.fn(cx, u), b):
  (+c, h1) = h
  (+w1, h2) = h1
  (+o1, h3) = h2
  (+w2, h4) = h3
  (+o2, h5) = h4
  (eq, h6) = h5
  (f, h7) = h6
  (e, g) = h7
  (t, (c, ((mine, eq), W.tpl.ok(t, cx, w1, o1, lo, after, f, c, w2, o2, e, E, ctx, G.own.less(w2, w, cx, E, g, own), calls, Dr.Ctx.fn(cx, u), mine, p))))

def rounds.end(-bs0: List<&2, Fl.Block>, -w0: Dr.World, +u: Nat, +b: Fl.Block, +cx: Dr.Ctx, +lo: Nat, +w: Dr.World, h: K1.P2(W.World.grows(w0, w), Found(bs0, W.World.todos(w), u, b, cx, lo, w)), +E: D.Env, after: K1.Yes(W.Ctx.after(cx, lo)), ctx: W.Ctx.made(cx, E),
  +own: W.Todos.own(W.World.todos(w), cx, E), calls: W.Entries(E), +p: Fs.Prog,
  first: @g: W.World.grows(w0, w) -> @e: {L.at(bs0, u) == Some{b} : Maybe<&2, Fl.Block>} -> @calls: W.Entries(E) -> W.Block.done(p, E, Dr.Ctx.fn(cx, u), b)) -> W.Block.done(p, E, Dr.Ctx.fn(cx, u), b):
  (g, k) = h
  (left, j) = k
  match left:
    case True{}:
      first(g)(j, calls)
    case False{}:
      (+t, q) = j
      (a, e2) = q
      made.done(b, u, t, cx, lo, w, E, a, after, ctx, own, calls, G.own.find(W.World.todos(w), u, t, cx, E, e2, own), p)

# LEMMA: at the end of the rounds each block is right, when the first ones are. w0: the
# world after these; t0: any template
def rounds.done(+n: Nat, +cx: Dr.Ctx, +lo: Nat, +bs0: List<&2, Fl.Block>, +w0: Dr.World, +h0: Dr.Chooser, +t0: Dr.Tpl, +f: W.World.fits(Dr.World.plain(w0, None{}), t0, lo), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Rounds.run(n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +l: {Te.length.of4(bs0) == lo : Nat}, +E: D.Env, after: K1.Yes(W.Ctx.after(cx, lo)), ctx: W.Ctx.made(cx, E),
  +own: W.Todos.own(W.World.todos(w), cx, E), calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b),
  first: @g: W.World.grows(w0, w) -> @e: {L.at(bs0, u) == Some{b} : Maybe<&2, Fl.Block>} -> @calls: W.Entries(E) -> W.Block.done(p, E, Dr.Ctx.fn(cx, u), b)) -> W.Block.done(p, E, Dr.Ctx.fn(cx, u), b):
  rounds.end(bs0, w0, u, b, cx, lo, w, {\{Tuple: new => \{Tuple: eq => \{Tuple: g2 => made => (g2, found(new, W.World.todos(w), cx, lo, w, bs0, Dr.World.count(w), u, b, made, Wr.rounds.down(n, cx, lo, bs0, w0, h0, t0, f, bs, w, h, e), l, (%eq : {L.at(_, u) == Some{b} : Maybe<&2, Fl.Block>}; L.in.none(bs, u, b, L.get.in(bs, Nil{}, u, b, has))))); \{}}; \{}}; \{}} : @h2: (&new2: List<&2, Fl.Block> -> K1.P3({bs == Te.append.of2(new2, bs0) : List<&2, Fl.Block>}, W.World.grows(w0, w), W.Blocks.made(new2, W.World.todos(w), cx, lo, w))) -> K1.P2(W.World.grows(w0, w), Found(bs0, W.World.todos(w), u, b, cx, lo, w))}(W.rounds.made(n, cx, lo, bs0, w0, h0, t0, f, bs, w, h, e)),
    E, after, ctx, own, calls, p, first)
