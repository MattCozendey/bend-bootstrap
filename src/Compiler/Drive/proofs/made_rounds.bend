# Drive: each block of the rounds does what K does
# ================================================
#
# Law rounds.made says how each block was made. Here is, for the block of a number, for
# which template that was; and law tpl.ok says then that the block is right.

import Base
import ../../Naive/proofs/kit.bend as K
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_rounds.bend as Wr
import ./made_list.bend as L
# the law tpl.ok is filled in this file
import ./drive_tpl.bend as Tp

# The template of a block
# -----------------------

# the block b of the number u is one of the first ones bs0; or it was made for the
# template that the blocks td have for u
def Found(-bs0: List<&2, Fl.Block>, -td: List<&2, Dr.Todo>, +u: Nat, -b: Fl.Block, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World) -> Data:
  N.Alt({L.at(bs0, u) == Some{b} : Maybe<&2, Fl.Block>}, Sigma<&2, &2, Dr.Tpl, t => R.P2(W.Block.made(b, u, t, cx, lo, w), {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>})>)

def made.length(new: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, +lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +m: Nat, h: W.Blocks.made(new, td, cx, lo, w), +d: R.True(W.Todos.go_down(td, m, lo)), +l: {List.length(&2, Fl.Block, bs0) == lo : Nat}) ->
  {List.length(&2, Fl.Block, List.append(&2, Fl.Block, new, bs0)) == m : Nat}:
  match new td:
    case Nil{} Nil{}:
      Equal.trans(Nat, List.length(&2, Fl.Block, bs0), lo, m, l, Equal.sym(Nat, m, lo, G.nat.eq(m, lo, d)))
    case Con{_, +new2} Con{Dr.Todo{+v, _}, +td2}:
      (_, k) = h
      Equal.trans(Nat, 1n+List.length(&2, Fl.Block, List.append(&2, Fl.Block, new2, bs0)), 1n+v, m,
        Equal.cong(Nat, Nat, n => 1n+n, List.length(&2, Fl.Block, List.append(&2, Fl.Block, new2, bs0)), v, made.length(new2, td2, cx, lo, w, bs0, v, k, K.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(td2, v, lo), d), l)),
        Equal.sym(Nat, m, 1n+v, G.nat.eq(m, 1n+v, K.and.l(Nat.is_eq(m, 1n+v), W.Todos.go_down(td2, v, lo), d))))
    case Nil{} Con{_, _}:
      Empty.absurd({List.length(&2, Fl.Block, bs0) == m : Nat}, h)
    case Con{_, +new2} Nil{}:
      Empty.absurd({1n+List.length(&2, Fl.Block, List.append(&2, Fl.Block, new2, bs0)) == m : Nat}, h)

def found.next(left: Bool, -bs0: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +v: Nat, +t: Dr.Tpl, +u: Nat, -b: Fl.Block, -cx: Dr.Ctx, -lo: Nat, -w: Dr.World, +q: {Nat.is_eq(v, u) == False{} : Bool},
  h: R.Data.if(left, {L.at(bs0, u) == Some{b} : Maybe<&2, Fl.Block>}, Sigma<&2, &2, Dr.Tpl, t => R.P2(W.Block.made(b, u, t, cx, lo, w), {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>})>)) -> Found(bs0, Con{Dr.Todo{v, t}, td}, u, b, cx, lo, w):
  match left:
    case True{}:
      (left, h)
    case False{}:
      (+t2, k) = h
      (a, e) = k
      (left, (t2, (a, (%Equal.sym(Bool, Nat.is_eq(v, u), left, q) : {W.Todos.find.if(_, t, z => W.Todos.find(td, u)) == Some{t2} : Maybe<&2, Dr.Tpl>}; e))))

def found(new: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, -cx: Dr.Ctx, +lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +m: Nat, +u: Nat, +b: Fl.Block, +h: W.Blocks.made(new, td, cx, lo, w), +d: R.True(W.Todos.go_down(td, m, lo)), +l: {List.length(&2, Fl.Block, bs0) == lo : Nat},
  +e: {L.at(List.append(&2, Fl.Block, new, bs0), u) == Some{b} : Maybe<&2, Fl.Block>}) -> Found(bs0, td, u, b, cx, lo, w):
  match new td:
    case Nil{} Nil{}:
      (True{}, e)
    case Con{+x, +new2} Con{Dr.Todo{+v, +t}, +td2}:
      +d2 = K.and.r(Nat.is_eq(m, 1n+v), W.Todos.go_down(td2, v, lo), d)
      Ki.p2.use(W.Block.made(x, v, t, cx, lo, w), W.Blocks.made(new2, td2, cx, lo, w), Found(bs0, td, u, b, cx, lo, w), h,
        a => k => {\{True: +q2 => e3 => ih2 => (False{}, (t, ((%Ki.some.inj(Fl.Block, x, b, e3) : W.Block.made(_, u, t, cx, lo, w); %G.nat.eq(v, u, q2) : W.Block.made(x, _, t, cx, lo, w); a), (%Equal.sym(Bool, Nat.is_eq(v, u), True{}, q2) : {W.Todos.find.if(_, t, z2 => W.Todos.find(td2, u)) == Some{t} : Maybe<&2, Dr.Tpl>}; {==})))); \{False: +q2 => e3 => ih2 => {\{Tuple: left => k2 => found.next(left, bs0, td2, v, t, u, b, cx, lo, w, q2, k2); \{}} : @h2: Found(bs0, td2, u, b, cx, lo, w) -> Found(bs0, Con{Dr.Todo{v, t}, td2}, u, b, cx, lo, w)}(ih2(e3)); \{}}} : @hit2: Bool -> @+q2: {Nat.is_eq(v, u) == hit2 : Bool} -> @e3: {L.at.if(hit2, x, z3 => L.at(List.append(&2, Fl.Block, new2, bs0), u)) == Some{b} : Maybe<&2, Fl.Block>} -> @ih2: (@e3: {L.at(List.append(&2, Fl.Block, new2, bs0), u) == Some{b} : Maybe<&2, Fl.Block>} -> Found(bs0, td2, u, b, cx, lo, w)) -> Found(bs0, Con{Dr.Todo{v, t}, td2}, u, b, cx, lo, w)}(Nat.is_eq(v, u), {==}, (%made.length(new2, td2, cx, lo, w, bs0, v, k, d2, l) : {L.at.if(Nat.is_eq(_, u), x, z => L.at(List.append(&2, Fl.Block, new2, bs0), u)) == Some{b} : Maybe<&2, Fl.Block>}; e), e2 => found(new2, td2, cx, lo, w, bs0, v, u, b, k, d2, l, e2)))
    case Nil{} Con{_, _}:
      Empty.absurd(Found(bs0, td, u, b, cx, lo, w), h)
    case Con{_, _} Nil{}:
      Empty.absurd(Found(bs0, td, u, b, cx, lo, w), h)

# Blocks that are right
# ---------------------

# the block b was made for the template t, which E has for it
def made.done(+b: Fl.Block, +u: Nat, +t: Dr.Tpl, +cx: Dr.Ctx, +lo: Nat, +w: Dr.World, +E: D.Env, h: W.Block.made(b, u, t, cx, lo, w), after: R.True(W.Ctx.after(cx, lo)), ctx: W.Ctx.made(cx, E), own: W.Todos.own(W.World.todos(w), cx, E),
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

def rounds.end(-bs0: List<&2, Fl.Block>, -w0: Dr.World, +u: Nat, +b: Fl.Block, +cx: Dr.Ctx, +lo: Nat, +w: Dr.World, h: R.P2(W.World.grows(w0, w), Found(bs0, W.World.todos(w), u, b, cx, lo, w)), +E: D.Env, after: R.True(W.Ctx.after(cx, lo)), ctx: W.Ctx.made(cx, E),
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
  +e: {Dr.Rounds.run(n, cx, lo, Dr.Blocks{Some{bs0}, w0, h0}) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +l: {List.length(&2, Fl.Block, bs0) == lo : Nat}, +E: D.Env, after: R.True(W.Ctx.after(cx, lo)), ctx: W.Ctx.made(cx, E),
  +own: W.Todos.own(W.World.todos(w), cx, E), calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b),
  first: @g: W.World.grows(w0, w) -> @e: {L.at(bs0, u) == Some{b} : Maybe<&2, Fl.Block>} -> @calls: W.Entries(E) -> W.Block.done(p, E, Dr.Ctx.fn(cx, u), b)) -> W.Block.done(p, E, Dr.Ctx.fn(cx, u), b):
  rounds.end(bs0, w0, u, b, cx, lo, w, {\{Tuple: +new => \{Tuple: +eq => \{Tuple: g2 => made => (g2, found(new, W.World.todos(w), cx, lo, w, bs0, Dr.World.count(w), u, b, made, Wr.rounds.down(n, cx, lo, bs0, w0, h0, t0, f, bs, w, h, e), l, (%eq : {L.at(_, u) == Some{b} : Maybe<&2, Fl.Block>}; L.get.at(bs, u, b, has)))); \{}}; \{}}; \{}} : @h2: (&new2: List<&2, Fl.Block> -> R.P3({bs == List.append(&2, Fl.Block, new2, bs0) : List<&2, Fl.Block>}, W.World.grows(w0, w), W.Blocks.made(new2, W.World.todos(w), cx, lo, w))) -> R.P2(W.World.grows(w0, w), Found(bs0, W.World.todos(w), u, b, cx, lo, w))}(W.rounds.made(n, cx, lo, bs0, w0, h0, t0, f, bs, w, h, e)),
    E, after, ctx, own, calls, p, first)
