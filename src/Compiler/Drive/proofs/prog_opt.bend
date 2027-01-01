# Programs: the blocks that the optimizer makes
# =============================================
#
# The optimizer writes first blocks for the calls or the value of a def, and then those
# that they ask for, round after round (../impl.bend, world_rounds.bend). At the end the
# blocks have the names of their places, and each jump goes where it may (prog_land.bend).

import Base
import ../../shared.bend as Cfg
import ../../../Shared/tree.bend as Tr
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as Kt
import ../../Native/impl.bend as Nt
import ../../Native/proofs/same.bend as Same
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Flow/proof.bend as Fp
import ../../Face/impl.bend as Fc
import ../../Flat/impl.bend as Fa
import ../../Flat/proofs/plain.bend as Pl
import ../../Build/impl.bend as Bd
import ../../Build/program.bend as Bp
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
import ./val_kit.bend as K
import ./val_num.bend as Nu
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./world_run.bend as U
import ./world_rounds.bend as O
import ./prog_find.bend as P
import ./prog_list.bend as L
import ./prog_run.bend as J
import ./prog_land.bend as A
import ./act_push.bend as Pu
import ./fast_run.bend as Fr

# The jumps of blocks
# -------------------

# the jumps of the block b, in an object with the templates td
def Block.to(b: Fl.Block, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  match b:
    case Fl.Block{_, _, _, c}: J.Code.to(c, cx, td)

def Blocks.to(bs: List<&2, Fl.Block>, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  match bs:
    case Nil{}: Unit
    case Con{b, rest}: R.P2(Block.to(b, cx, td), Blocks.to(rest, cx, td))

def block.more(b: Fl.Block, +w: Dr.World, +w2: Dr.World, +lo: Nat, +m: J.More(w, w2, lo), -cx: Dr.Ctx, h: Block.to(b, cx, W.World.todos(w))) -> Block.to(b, cx, W.World.todos(w2)):
  match b:
    case Fl.Block{_, _, _, c}: J.code.more(c, w, w2, lo, m, cx, h)

def blocks.more(bs: List<&2, Fl.Block>, +w: Dr.World, +w2: Dr.World, +lo: Nat, +m: J.More(w, w2, lo), -cx: Dr.Ctx, h: Blocks.to(bs, cx, W.World.todos(w))) -> Blocks.to(bs, cx, W.World.todos(w2)):
  match bs:
    case Nil{}: Unit{}
    case Con{b, rest}:
      (a, r) = h
      (block.more(b, w, w2, lo, m, cx, a), blocks.more(rest, w, w2, lo, m, cx, r))

def tpl.to(t: Dr.Tpl, -f: Nt.Fn, -c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, h: J.Code.to(c, cx, td)) -> Block.to(Dr.Tpl.block(t, f, c), cx, td):
  match t:
    case Dr.Tpl{_, _, _, _}: h

# The code of a template
# ----------------------

def drive.of(~limits: Cfg.Limits, s: Maybe<&2, Dr.St>, +cx: Dr.Ctx, +t: Dr.Tpl, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, f: W.World.fits(Dr.World.plain(w, None{}), t, lo)) -> J.Driven.good(Dr.Tpl.drive.of(~limits, s, cx, t, w, h), cx, t, lo, Dr.World.plain(w, None{})):
  match s:
    case Some{+s0}:
      %Equal.sym(Dr.Driven, Dr.Tpl.drive.of(~limits, Some{s0}, cx, t, w, h), Dr.Drive.run(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), h), Fr.drive.of(~limits, s0, cx, t, w, h)) : J.Driven.good(_, cx, t, lo, Dr.World.plain(w, None{}))
      J.run.go(~limits, Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(~limits, cx, s0, Dr.World.plain(w, None{})), h, lo, Dr.World.plain(w, None{}),
        U.next.of(~limits, Dr.World.plain(w, None{}), cx, s0, t, lo, Dr.World.plain(w, None{}), f, G.grows.refl(Dr.World.plain(w, None{}))), Pu.ok.World.next(~limits, cx, s0, Dr.World.plain(w, None{})))
    case None{}: Unit{}

def drive.good(~limits: Cfg.Limits, +t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, f: W.World.fits(Dr.World.plain(w, None{}), t, lo)) -> J.Driven.good(Dr.Tpl.drive(~limits, t, cx, w, h), cx, t, lo, Dr.World.plain(w, None{})):
  drive.of(~limits, Dr.Tpl.start(~limits, t, cx), cx, t, w, h, lo, f)

# the block of a template, made on the way to the world w
def made.one(~limits: Cfg.Limits, -b: Fl.Block, +t: Dr.Tpl, +f: Nt.Fn, +c: Fl.Code, +cx: Dr.Ctx, +lo: Nat, +w1: Dr.World, +h1: Dr.Chooser, +w2: Dr.World, -h2: Dr.Chooser, +w: Dr.World, +d: R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)),
  e: {b == Dr.Tpl.block(t, f, c) : Fl.Block}, k: W.World.fits(Dr.World.plain(w1, None{}), t, lo), i: W.Driven.is(Dr.Tpl.drive(~limits, t, cx, w1, h1), c, w2, h2), g: W.World.grows(w2, w)) -> Block.to(b, cx, W.World.todos(w)):
  %Equal.sym(Fl.Block, b, Dr.Tpl.block(t, f, c), e) : Block.to(_, cx, W.World.todos(w))
  tpl.to(t, f, c, cx, W.World.todos(w), J.code.more(c, w2, w, lo, (g, d), cx,
    Ki.snd(W.World.grows(Dr.World.plain(w1, None{}), w2), J.Code.to(c, cx, W.World.todos(w2)), Ki.snd(W.World.fits(w2, t, lo), R.P2(W.World.grows(Dr.World.plain(w1, None{}), w2), J.Code.to(c, cx, W.World.todos(w2))),
      (%i : J.Driven.good(_, cx, t, lo, Dr.World.plain(w1, None{})); drive.good(~limits, t, cx, w1, h1, lo, k))))))

def made.to(~limits: Cfg.Limits, -b: Fl.Block, +u: Nat, +t: Dr.Tpl, +cx: Dr.Ctx, +lo: Nat, +w: Dr.World, +d: R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)), m: W.Block.made(~limits, b, u, t, cx, lo, w)) -> Block.to(b, cx, W.World.todos(w)):
  match m:
    case (+c, (+w1, (+h1, (+w2, (h2, (e, (k, (i, g)))))))):
      made.one(~limits, b, t, Dr.Ctx.fn(cx, u), c, cx, lo, w1, h1, w2, h2, w, d, e, k, i, g)

# the blocks of the templates td, then bs0
def all.to(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +bs0: List<&2, Fl.Block>, +cx: Dr.Ctx, +lo: Nat, +w: Dr.World, +d: R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)), m: W.Blocks.made(~limits, bs, td, cx, lo, w), h: Blocks.to(bs0, cx, W.World.todos(w))) ->
  Blocks.to(List.append(&2, Fl.Block, bs, bs0), cx, W.World.todos(w)):
  match bs td:
    case Nil{} Nil{}: h
    case Con{b, bs2} Con{Dr.Todo{+u, +t}, td2}:
      (a, r) = m
      (made.to(~limits, b, u, t, cx, lo, w, d, a), all.to(~limits, bs2, td2, bs0, cx, lo, w, d, r, h))
    case Nil{} Con{_, _}: Empty.absurd(Blocks.to(bs0, cx, W.World.todos(w)), m)
    case Con{+b, +bs2} Nil{}: Empty.absurd(Blocks.to(List.append(&2, Fl.Block, Con{b, bs2}, bs0), cx, W.World.todos(w)), m)

# Names
# -----

def tpl.at(t: Dr.Tpl, +f: Nt.Fn, -c: Fl.Code) -> R.True(Fl.Block.is_at(Dr.Tpl.block(t, f, c), f)):
  match t:
    case Dr.Tpl{_, _, _, _}: Same.fn.refl(f)

def made.at(~limits: Cfg.Limits, -b: Fl.Block, +u: Nat, +t: Dr.Tpl, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, m: W.Block.made(~limits, b, u, t, Dr.Ctx{o, d, ns}, lo, w)) -> R.True(Fl.Block.is_at(b, Nt.Home.fn(o, u))):
  match m:
    case (c, (_, (_, (_, (_, (e, _)))))):
      %Equal.sym(Fl.Block, b, Dr.Tpl.block(t, Nt.Home.fn(o, u), c), e) : R.True(Fl.Block.is_at(_, Nt.Home.fn(o, u)))
      tpl.at(t, Nt.Home.fn(o, u), c)

def down.end(m: Nat, lo: Nat, -bs0: List<&2, Fl.Block>, -o: Nt.Home, h: L.Down(bs0, o, lo), g: R.True(Nat.is_eq(m, lo))) -> L.Down(bs0, o, m):
  %Equal.sym(Nat, m, lo, Nu.eq.nat(m, lo, g)) : L.Down(bs0, o, _)
  h

# the blocks of the templates td have the numbers of these, and bs0 the ones below
def made.down(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +bs0: List<&2, Fl.Block>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +lo: Nat, -w: Dr.World, +n: Nat, m: W.Blocks.made(~limits, bs, td, Dr.Ctx{o, d, ns}, lo, w), +g: R.True(W.Todos.go_down(td, n, lo)), h: L.Down(bs0, o, lo)) ->
  L.Down(List.append(&2, Fl.Block, bs, bs0), o, n):
  match bs td:
    case Nil{} Nil{}: down.end(n, lo, bs0, o, h, g)
    case Con{+b, +bs2} Con{Dr.Todo{+v, +t}, +td2}:
      (a, r) = m
      %Equal.sym(Nat, n, 1n+v, Nu.eq.nat(n, 1n+v, K.and.l(Nat.is_eq(n, 1n+v), W.Todos.go_down(td2, v, lo), g))) : L.Down(Con{b, List.append(&2, Fl.Block, bs2, bs0)}, o, _)
      (made.at(~limits, b, v, t, o, d, ns, lo, w, a), made.down(~limits, bs2, td2, bs0, o, d, ns, lo, w, v, r, K.and.r(Nat.is_eq(n, 1n+v), W.Todos.go_down(td2, v, lo), g), h))
    case Nil{} Con{_, _}: Empty.absurd(L.Down(bs0, o, n), m)
    case Con{+b, +bs2} Nil{}: Empty.absurd(L.Down(List.append(&2, Fl.Block, Con{b, bs2}, bs0), o, n), m)

# The block of a template
# -----------------------

# the blocks bs have the block fn(o, u) of the template t
def Tpl.there(-bs: List<&2, Fl.Block>, -o: Nt.Home, -u: Nat, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Fl.Block.find(bs, Nt.Home.fn(o, u)) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)} : Maybe<&2, Fl.Block>}>

def there.first(-b: Fl.Block, +t: Dr.Tpl, -rest: List<&2, Fl.Block>, +f: Nt.Fn, +c: Fl.Code, e: {b == Dr.Tpl.block(t, f, c) : Fl.Block}) -> {Fl.Block.find(Con{b, rest}, f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}:
  %Equal.sym(Fl.Block, b, Dr.Tpl.block(t, f, c), e) : {Fl.Block.find(Con{_, rest}, f) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}
  %Equal.sym(Bool, Fl.Block.is_at(Dr.Tpl.block(t, f, c), f), True{}, tpl.at(t, f, c)) : {Fl.Block.find.if(_, Dr.Tpl.block(t, f, c), u => Fl.Block.find(rest, f)) == Some{Dr.Tpl.block(t, f, c)} : Maybe<&2, Fl.Block>}
  {==}

def there.next(-b: Fl.Block, -rest: List<&2, Fl.Block>, -o: Nt.Home, -u: Nat, -t: Dr.Tpl, e: {Fl.Block.is_at(b, Nt.Home.fn(o, u)) == False{} : Bool}, h: Tpl.there(rest, o, u, t)) -> Tpl.there(Con{b, rest}, o, u, t):
  (c, g) = h
  (c, (%Equal.sym(Bool, Fl.Block.is_at(b, Nt.Home.fn(o, u)), False{}, e) : {Fl.Block.find.if(_, b, z => Fl.Block.find(rest, Nt.Home.fn(o, u))) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)} : Maybe<&2, Fl.Block>}; g))

def there.one(~limits: Cfg.Limits, -b: Fl.Block, +v: Nat, +t: Dr.Tpl, -rest: List<&2, Fl.Block>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, m: W.Block.made(~limits, b, v, t, Dr.Ctx{o, d, ns}, lo, w)) -> Tpl.there(Con{b, rest}, o, v, t):
  match m:
    case (+c, (_, (_, (_, (_, (e, _)))))): (c, there.first(b, t, rest, Nt.Home.fn(o, v), c, e))

# the first template has the number v, which is u (hit) or not
def there.if(~limits: Cfg.Limits, hit: Bool, +b: Fl.Block, +rest: List<&2, Fl.Block>, +v: Nat, +t1: Dr.Tpl, -td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, +u: Nat, +t: Dr.Tpl, +q: {Nat.is_eq(v, u) == hit : Bool}, +m: W.Block.made(~limits, b, v, t1, Dr.Ctx{o, d, ns}, lo, w),
  e: {W.Todos.find.if(hit, t1, z => W.Todos.find(td, u)) == Some{t} : Maybe<&2, Dr.Tpl>}, k: {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>} -> Tpl.there(rest, o, u, t)) -> Tpl.there(Con{b, rest}, o, u, t):
  match hit:
    case True{}:
      %Nu.eq.nat(v, u, q) : Tpl.there(Con{b, rest}, o, _, t)
      %K.some.inj(Dr.Tpl, t1, t, e) : Tpl.there(Con{b, rest}, o, v, _)
      there.one(~limits, b, v, t1, rest, o, d, ns, lo, w, m)
    case False{}:
      there.next(b, rest, o, u, t, Equal.trans(Bool, Fl.Block.is_at(b, Nt.Home.fn(o, u)), Nt.Fn.is_eq(Nt.Home.fn(o, v), Nt.Home.fn(o, u)), False{}, P.at.name(b, Nt.Home.fn(o, v), Nt.Home.fn(o, u), made.at(~limits, b, v, t1, o, d, ns, lo, w, m)), L.home.other(o, v, u, q)), k(e))

def there.go(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +bs0: List<&2, Fl.Block>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, +u: Nat, +t: Dr.Tpl, m: W.Blocks.made(~limits, bs, td, Dr.Ctx{o, d, ns}, lo, w), e: {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Tpl.there(List.append(&2, Fl.Block, bs, bs0), o, u, t):
  match bs td:
    case Nil{} Nil{}: K.none.some(Dr.Tpl, Tpl.there(bs0, o, u, t), t, e)
    case Con{+b, +bs2} Con{Dr.Todo{+v, +t1}, +td2}:
      (a, r) = m
      there.if(~limits, Nat.is_eq(v, u), b, List.append(&2, Fl.Block, bs2, bs0), v, t1, td2, o, d, ns, lo, w, u, t, {==}, a, e, z => there.go(~limits, bs2, td2, bs0, o, d, ns, lo, w, u, t, r, z))
    case Nil{} Con{+x, +td2}: Empty.absurd(Tpl.there(bs0, o, u, t), m)
    case Con{+b, +bs2} Nil{}: Empty.absurd(Tpl.there(List.append(&2, Fl.Block, Con{b, bs2}, bs0), o, u, t), m)

# Where the jumps go
# ------------------

# what the last world says of the blocks bs, which came from the last one to the first one
def Known.blocks(~limits: Cfg.Limits, -bs: List<&2, Fl.Block>, -td: List<&2, Dr.Todo>, -o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, -bs0: List<&2, Fl.Block>, -n: Nat) -> Data:
  R.P2(O.Made.at(~limits, bs, td, w, Dr.Ctx{o, d, ns}, lo, bs0), L.Down(bs, o, n))

def eq.sym(+a: Nat, +b: Nat, h: R.True(Nat.is_eq(a, b))) -> R.True(Nat.is_eq(b, a)):
  %Nu.eq.nat(a, b, h) : R.True(Nat.is_eq(_, a))
  Nu.nat.same(a)

# a block takes what its template says
def tpl.takes(t: Dr.Tpl, -f: Nt.Fn, -c: Fl.Code, +as: List<&2, Fl.Atom>, h: R.True(Dr.Tpl.takes(t, as))) -> R.True(Fs.Block.takes(Some{Dr.Tpl.block(t, f, c)}, List.length(&2, Fl.Atom, as))):
  match t:
    case Dr.Tpl{Fl.Way.run{}, _, +t2, _}: eq.sym(List.length(&2, Fl.Atom, as), Dr.Tab.vals(t2), h)
    case Dr.Tpl{Fl.Way.fun{_}, _, +t2, _}: K.ff(R.True(False{}), h)
    case Dr.Tpl{Fl.Way.exp{}, _, +t2, _}: K.ff(R.True(False{}), h)
    case Dr.Tpl{Fl.Way.frame{}, _, +t2, _}: K.ff(R.True(False{}), h)

def there.takes(-bs: List<&2, Fl.Block>, -o: Nt.Home, -u: Nat, +t: Dr.Tpl, +as: List<&2, Fl.Atom>, h: R.True(Dr.Tpl.takes(t, as)), g: Tpl.there(bs, o, u, t)) -> R.True(Fs.Block.takes(Fl.Block.find(bs, Nt.Home.fn(o, u)), List.length(&2, Fl.Atom, as))):
  (+c, e) = g
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, Nt.Home.fn(o, u)), Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)}, e) : R.True(Fs.Block.takes(_, List.length(&2, Fl.Atom, as)))
  tpl.takes(t, Nt.Home.fn(o, u), c, as, h)

def there.back(+bs: List<&2, Fl.Block>, +o: Nt.Home, +n: Nat, +u: Nat, -t: Dr.Tpl, g: L.Down(bs, o, n), h: Tpl.there(bs, o, u, t)) -> Tpl.there(Fa.Blocks.rev(bs, Nil{}), o, u, t):
  (c, e) = h
  (c, Equal.trans(Maybe<&2, Fl.Block>, Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), Nt.Home.fn(o, u)), Fl.Block.find(bs, Nt.Home.fn(o, u)), Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)}, L.rev.same(bs, o, n, Nt.Home.fn(o, u), g), e))

# the turned list has the block of each template too
def there.rev(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat, k: Known.blocks(~limits, bs, td, o, d, ns, lo, w, bs0, n), +u: Nat, +t: Dr.Tpl, e: {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Tpl.there(Fa.Blocks.rev(bs, Nil{}), o, u, t):
  match k:
    case ((+new, (q, m)), g):
      there.back(bs, o, n, u, t, g, (%Equal.sym(List<&2, Fl.Block>, bs, List.append(&2, Fl.Block, new, bs0), q) : Tpl.there(_, o, u, t); there.go(~limits, new, td, bs0, o, d, ns, lo, w, u, t, m, e)))

def own.lands(~limits: Cfg.Limits, -f: Nt.Fn, +as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat, k: Known.blocks(~limits, bs, td, o, d, ns, lo, w, bs0, n),
  h: Sigma<&2, &2, Nat, u => Sigma<&2, &2, Dr.Tpl, t => R.P3({f == Nt.Home.fn(o, u) : Nt.Fn}, {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}, R.True(Dr.Tpl.takes(t, as)))>>) -> R.True(Fs.Block.takes(Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), f), List.length(&2, Fl.Atom, as))):
  match h:
    case (+u, (+t, (a, (b, c)))):
      %Equal.sym(Nt.Fn, f, Nt.Home.fn(o, u), a) : R.True(Fs.Block.takes(Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), _), List.length(&2, Fl.Atom, as)))
      there.takes(Fa.Blocks.rev(bs, Nil{}), o, u, t, as, c, there.rev(~limits, bs, td, o, d, ns, lo, w, bs0, n, k, u, t, b))

# the block of a frame takes what the frame captures, and a value more
def tpl.waits(t: Dr.Tpl, -f: Nt.Fn, -c: Fl.Code, +as: List<&2, Fl.Atom>, h: Pu.Fine(t, as)) -> R.True(A.Block.waits(Some{Dr.Tpl.block(t, f, c)}, List.length(&2, Fl.Atom, as))):
  match t:
    case Dr.Tpl{Fl.Way.run{}, _, +t2, _}: h
    case Dr.Tpl{Fl.Way.fun{_}, _, +t2, _}: h
    case Dr.Tpl{Fl.Way.exp{}, _, +t2, _}: h
    case Dr.Tpl{Fl.Way.frame{}, _, +t2, _}:
      %Equal.sym(Nat, Dr.Tab.vals(t2), 1n+List.length(&2, Fl.Atom, as), h) : R.True(Nat.is_eq(_, 1n+List.length(&2, Fl.Atom, as)))
      Nu.nat.same(1n+List.length(&2, Fl.Atom, as))

def there.waits(-bs: List<&2, Fl.Block>, -o: Nt.Home, -u: Nat, +t: Dr.Tpl, +as: List<&2, Fl.Atom>, h: Pu.Fine(t, as), g: Tpl.there(bs, o, u, t)) -> R.True(A.Block.waits(Fl.Block.find(bs, Nt.Home.fn(o, u)), List.length(&2, Fl.Atom, as))):
  (+c, e) = g
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(bs, Nt.Home.fn(o, u)), Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)}, e) : R.True(A.Block.waits(_, List.length(&2, Fl.Atom, as)))
  tpl.waits(t, Nt.Home.fn(o, u), c, as, h)

def own.waits(~limits: Cfg.Limits, -f: Nt.Fn, +as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat, k: Known.blocks(~limits, bs, td, o, d, ns, lo, w, bs0, n),
  h: J.Push.to(f, as, Dr.Ctx{o, d, ns}, td)) -> R.True(A.Block.waits(Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), f), List.length(&2, Fl.Atom, as))):
  match h:
    case (+u, (+t, (a, (b, c)))):
      %Equal.sym(Nt.Fn, f, Nt.Home.fn(o, u), a) : R.True(A.Block.waits(Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), _), List.length(&2, Fl.Atom, as)))
      there.waits(Fa.Blocks.rev(bs, Nil{}), o, u, t, as, c, there.rev(~limits, bs, td, o, d, ns, lo, w, bs0, n, k, u, t, b))

def info.takes(i: Maybe<&2, Fc.Info>, +as: List<&2, Fl.Atom>, h: R.True(Dr.Info.takes(i, as))) -> R.True(Pl.Info.takes(i, List.length(&2, Fl.Atom, as))):
  match i:
    case Some{Fc.Info{+ds, _, _, _, +il}}: eq.sym(List.length(&2, Fl.Atom, as), List.length(&2, Bool, ds), h)
    case None{}: h

def lands(~limits: Cfg.Limits, -f: Nt.Fn, +as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat,
  +k: Known.blocks(~limits, bs, td, o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}, lo, w, bs0, n), h: J.Jump.to(f, as, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, td)) -> A.Lands(~limits, f, List.length(&2, Fl.Atom, as), Fa.Blocks.rev(bs, Nil{}), ds):
  match h:
    case (True{}, a):
      (True{}, own.lands(~limits, f, as, bs, td, o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}, lo, w, bs0, n, k, a))
    case (False{}, (+j, (a, b))):
      (False{}, (True{}, (j, (a, A.part.takes(Nm.Trie.get(Fc.Info, j, A.Known.infos(~limits, ow, js, ds)), D.Info.of(~limits, ds, j), List.length(&2, Fl.Atom, as), A.infos.ok(~limits, ow, js, ds, i, j), info.takes(Nm.Trie.get(Fc.Info, j, A.Known.infos(~limits, ow, js, ds)), as, b))))))

def opt.code(~limits: Cfg.Limits, c: Fl.Code, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat,
  +k: Known.blocks(~limits, bs, td, o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}, lo, w, bs0, n), h: J.Code.to(c, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, td)) -> A.Code.land(~limits, c, Fa.Blocks.rev(bs, Nil{}), ds):
  match c:
    case Fl.Code.op{_, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.push{f, +as, c2}:
      (x, y) = h
      (own.waits(~limits, f, as, bs, td, o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}, lo, w, bs0, n, k, x), opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.open{_, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.split{_, _, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.unpair{_, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.pair{_, _, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.data{_, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.rfl{_, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.norm{_, c2}: opt.code(~limits, c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.mat{_, _, a, b}:
      (x, y) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.more{_, a, b}:
      (x, y) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.num{_, _, a, b}:
      (x, y) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.test{_, _, _, a, b}:
      (x, y) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.len{_, a, b}:
      (x, y) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.at{_, _, _, a, b}:
      (x, y) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.put{_, _, _, _, a, b}:
      (x, y) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.arm{_, _, _, a, l, b}:
      (x, (z, y)) = h
      (opt.code(~limits, a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), (opt.code(~limits, l, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, z), opt.code(~limits, b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y)))
    case Fl.Code.jump{f, +as}: lands(~limits, f, as, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.ret{_}: Unit{}
    case Fl.Code.eval{_}: Unit{}
    case Fl.Code.app{_, _, _}: Unit{}
    case Fl.Code.apply{_, _, _}: Unit{}
    case Fl.Code.min{_, _}: Unit{}
    case Fl.Code.stuck{}: Unit{}

def opt.blocks(~limits: Cfg.Limits, cs: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat,
  +k: Known.blocks(~limits, bs, td, o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}, lo, w, bs0, n), h: Blocks.to(cs, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, td)) -> A.Blocks.land(~limits, cs, Fa.Blocks.rev(bs, Nil{}), ds):
  match cs:
    case Nil{}: Unit{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      (x, y) = h
      (opt.code(~limits, c, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.blocks(~limits, rest, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))

# First blocks
# ------------

# the first blocks of an object, those with a number below lo, and what the world says
def First.good(r: Dr.Blocks, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -o: Nt.Home) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}: R.P3(W.World.fits(Dr.World.plain(w, None{}), t, lo), L.Down(bs, o, lo), Blocks.to(bs, cx, W.World.todos(w)))
    case Dr.Blocks{None{}, _, _}: Unit

def plain.more(+w: Dr.World, +w2: Dr.World, -lo: Nat, g: W.World.grows(Dr.World.plain(w, None{}), w2), d: R.True(W.Todos.go_down(W.World.todos(w2), Dr.World.count(w2), lo))) -> J.More(w, w2, lo):
  (O.plain.grows(w, w2, g), d)

# the block fn(o, i) of the template t, after the blocks bs
def drive.first(r: Dr.Driven, +t: Dr.Tpl, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +i: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, -t0: Dr.Tpl, +lo: Nat,
  g: J.Driven.good(r, Dr.Ctx{o, d, ns}, t, lo, Dr.World.plain(w, None{})), h: L.Down(bs, o, i), j: Blocks.to(bs, Dr.Ctx{o, d, ns}, W.World.todos(w)),
  k: @+bs2: List<&2, Fl.Block> -> @+w2: Dr.World -> @+h2: Dr.Chooser -> @f: W.World.fits(Dr.World.plain(w2, None{}), t0, lo) -> @h: L.Down(bs2, o, 1n+i) -> @j: Blocks.to(bs2, Dr.Ctx{o, d, ns}, W.World.todos(w2)) -> First.good(next(bs2, w2, h2), Dr.Ctx{o, d, ns}, t0, lo, o)) ->
  First.good(Dr.Driven.block(r, c => Dr.Tpl.block(t, Dr.Ctx.fn(Dr.Ctx{o, d, ns}, i), c), bs, next), Dr.Ctx{o, d, ns}, t0, lo, o):
  match r:
    case Dr.Driven{None{}, _, _}: Unit{}
    case Dr.Driven{Some{+c}, +w2, +h2}:
      match g:
        case (+f, (+q, c2)):
          k(Con{Dr.Tpl.block(t, Nt.Home.fn(o, i), c), bs}, w2, h2, O.good.any(w2, t, t0, lo, O.good.of(w2, t, lo, f)), (tpl.at(t, Nt.Home.fn(o, i), c), h),
            (tpl.to(t, Nt.Home.fn(o, i), c, Dr.Ctx{o, d, ns}, W.World.todos(w2), c2), blocks.more(bs, w, w2, lo, plain.more(w, w2, lo, q, J.fits.down(w2, t, lo, f)), Dr.Ctx{o, d, ns}, j)))

# Calls
# -----

def news.vals(r: Nat, t: Dr.Tab, +so: Dr.Sort, +up: Maybe<&2, Nat>) -> {Dr.Tab.vals(Dr.Tab.news(r, t, so, up)) == Nat.add(r, Dr.Tab.vals(t)) : Nat}:
  match r t:
    case 0n _: {==}
    case 1n+(+p) Dr.Tab{+es, +m, +n}:
      Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.news(p, Dr.Tab.new(Dr.Tab{es, m, n}, Dr.Node.any{}, so, up), so, up)), Nat.add(p, 1n+n), 1n+Nat.add(p, n), news.vals(p, Dr.Tab.new(Dr.Tab{es, m, n}, Dr.Node.any{}, so, up), so, up), Kt.add_succ(p, n))

def does.to(c: Fc.Does, +n: Nat, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> J.Code.to(Dr.Does.code(c, n), cx, td):
  match c:
    case Fc.Does.prim{_}: Unit{}
    case Fc.Does.rel{_, _, _}: Unit{}
    case Fc.Does.cmp{}: Unit{}
    case Fc.Does.zero{}: Unit{}
    case Fc.Does.max{}: Unit{}
    case Fc.Does.min{}: Unit{}
    case Fc.Does.divmod{}: Unit{}

def guards.to(ts: List<&2, Nt.Num>, +i: Nat, +no: Fl.Code, -c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, +a: J.Code.to(no, cx, td), b: J.Code.to(c, cx, td)) -> J.Code.to(Dr.Guards.code(ts, i, no, c), cx, td):
  match ts:
    case Nil{}: b
    case Con{_, +rest}: (guards.to(rest, 1n+i, no, c, cx, td, a, b), a)

# the first block, if there is one, takes n values from a jump
def Entry.good(r: Dr.Blocks, -o: Nt.Home, -n: Nat) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, _, _}: R.True(Fs.Block.takes(Fl.Block.find(bs, Nt.Home.fn(o, 0n)), n))
    case Dr.Blocks{None{}, _, _}: Unit

def entry.one(+f: Nt.Fn, +n: Nat, -c: Fl.Code, +m: Nat, e: {n == m : Nat}) -> R.True(Fs.Block.takes(Fl.Block.find([Fl.Block{f, Fl.Way.run{}, n, c}], f), m)):
  %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, Same.fn.refl(f)) : R.True(Fs.Block.takes(Fl.Block.find.if(_, Fl.Block{f, Fl.Way.run{}, n, c}, u => None{}), m))
  %e : R.True(Nat.is_eq(n, _))
  Nu.nat.same(n)

def entry.drive(r: Dr.Driven, -b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +m: Nat, e: {Dr.Tab.vals(t2) == m : Nat}) ->
  Entry.good(Dr.Driven.block(r, c => Dr.Tpl.block(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx.fn(Dr.Ctx{o, d, ns}, 0n), c), Nil{}, bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}), o, m):
  match r:
    case Dr.Driven{Some{c}, _, _}: entry.one(Nt.Home.fn(o, 0n), Dr.Tab.vals(t2), c, m, e)
    case Dr.Driven{None{}, _, _}: Unit{}

# the block that starts a def takes the arguments of its calls
def entry.vals(+ds: List<&2, Bool>) -> {Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, ds))) == List.length(&2, Bool, ds) : Nat}:
  Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.args(List.length(&2, Bool, ds))), Nat.add(List.length(&2, Bool, ds), 0n), List.length(&2, Bool, ds), news.vals(List.length(&2, Bool, ds), Dr.Tab{Tr.Tree.none{}, 0n, 0n}, Dr.Sort.any{}, None{}), Kt.add_zero(List.length(&2, Bool, ds)))

def levels.takes(-b: Dr.Body, +t2: Dr.Tab, -sl: Bool) -> R.True(Dr.Tpl.takes(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Levels.of(Dr.Tab.vals(t2), 0n))):
  %Equal.sym(Nat, List.length(&2, Fl.Atom, Dr.Levels.of(Dr.Tab.vals(t2), 0n)), Dr.Tab.vals(t2), J.levels.length(Dr.Tab.vals(t2), 0n)) : R.True(Nat.is_eq(_, Dr.Tab.vals(t2)))
  Nu.nat.same(Dr.Tab.vals(t2))

# a def that is some arithmetic: its first block tests the numbers
def arith.good(r: Dr.Placed, +ts: List<&2, Nt.Num>, +c: Fc.Does, +b: Dr.Body, +t2: Dr.Tab, +sl: Bool, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -h: Dr.Chooser, -t0: Dr.Tpl, -w0: Dr.World, p: F.Placed.fits(r, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, t0, 1n, w0)) ->
  First.good(Dr.Arith.worker(r, ts, c, Dr.Ctx{o, d, ns}, Dr.Tab.vals(t2), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  match r:
    case Dr.Placed{+u, +w}:
      match p:
        case (f, (_, e)):
          (O.good.of(w, t0, 1n, f), ((Same.fn.refl(Nt.Home.fn(o, 0n)), Unit{}), (guards.to(ts, 0n, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(Dr.Tab.vals(t2), 0n)}, Dr.Does.code(c, Dr.Tab.vals(t2)), Dr.Ctx{o, d, ns}, W.World.todos(w),
            (True{}, (u, (Dr.Tpl{Fl.Way.run{}, b, t2, sl}, ({==}, (e, levels.takes(b, t2, sl)))))), does.to(c, Dr.Tab.vals(t2), Dr.Ctx{o, d, ns}, W.World.todos(w))), Unit{})))

def arith.entry(r: Dr.Placed, -ts: List<&2, Nt.Num>, -c: Fc.Does, +n: Nat, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -h: Dr.Chooser, +m: Nat, e: {n == m : Nat}) -> Entry.good(Dr.Arith.worker(r, ts, c, Dr.Ctx{o, d, ns}, n, h), o, m):
  match r:
    case Dr.Placed{u, _}: entry.one(Nt.Home.fn(o, 0n), n, Dr.Guards.code(ts, 0n, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(n, 0n)}, Dr.Does.code(c, n)), m, e)

# Loops
# -----

def kinds.vals(ks: Dr.Kinds(), t: Dr.Tab) -> {Dr.Tab.vals(Dr.Tab.kinds(ks, t)) == Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), Dr.Tab.vals(t)) : Nat}:
  match ks t:
    case Nil{} _: {==}
    case Con{+k, +rest} Dr.Tab{+es, +m, +n}:
      Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.kinds(rest, Dr.Tab.new(Dr.Tab{es, m, n}, Dr.Node.any{}, Dr.Kind.sort(k), None{}))), Nat.add(List.length(&2, Maybe<&2, Nt.Num>, rest), 1n+n), 1n+Nat.add(List.length(&2, Maybe<&2, Nt.Num>, rest), n),
        kinds.vals(rest, Dr.Tab.new(Dr.Tab{es, m, n}, Dr.Node.any{}, Dr.Kind.sort(k), None{})), Kt.add_succ(List.length(&2, Maybe<&2, Nt.Num>, rest), n))

def kinds.to(ks: Dr.Kinds(), +i: Nat, +no: Fl.Code, -c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, +a: J.Code.to(no, cx, td), b: J.Code.to(c, cx, td)) -> J.Code.to(Dr.Kinds.code(ks, i, no, c), cx, td):
  match ks:
    case Nil{}: b
    case Con{Some{_}, +rest}: (kinds.to(rest, 1n+i, no, c, cx, td, a, b), a)
    case Con{None{}, +rest}: kinds.to(rest, 1n+i, no, c, cx, td, a, b)

def takes.vals(-b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +n: Nat, e: {Dr.Tab.vals(t2) == n : Nat}) -> R.True(Dr.Tpl.takes(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Levels.of(n, 0n))):
  %Equal.sym(Nat, Dr.Tab.vals(t2), n, e) : R.True(Nat.is_eq(List.length(&2, Fl.Atom, Dr.Levels.of(n, 0n)), _))
  %Equal.sym(Nat, List.length(&2, Fl.Atom, Dr.Levels.of(n, 0n)), n, J.levels.length(n, 0n)) : R.True(Nat.is_eq(_, n))
  Nu.nat.same(n)

# the block of a loop that knows the kinds ks, one for each of the n arguments
def tpl.takes.n(-k: List<&2, Word(8n)>, -as: List<&2, Bool>, +ks: Dr.Kinds(), +n: Nat, e: {List.length(&2, Maybe<&2, Nt.Num>, ks) == n : Nat}) -> R.True(Dr.Tpl.takes(Dr.Loop.tpl(k, as, ks), Dr.Levels.of(n, 0n))):
  takes.vals(Dr.Body.args{k, Dr.Args.zip(as, Dr.Sym.nams(List.length(&2, Bool, as), 0n))}, Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), False{}, n,
    Equal.trans(Nat, Dr.Tab.vals(Dr.Tab.kinds(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n})), Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), 0n), n, kinds.vals(ks, Dr.Tab{Tr.Tree.none{}, 0n, 0n}), Equal.trans(Nat, Nat.add(List.length(&2, Maybe<&2, Nt.Num>, ks), 0n), List.length(&2, Maybe<&2, Nt.Num>, ks), n, Kt.add_zero(List.length(&2, Maybe<&2, Nt.Num>, ks)), e)))

def loop.block(r2: Dr.Placed, +u: Nat, +k: List<&2, Word(8n)>, +as: List<&2, Bool>, +ks: Dr.Kinds(), +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -h: Dr.Chooser, -t0: Dr.Tpl, +w1: Dr.World, +e: {List.length(&2, Maybe<&2, Nt.Num>, ks) == List.length(&2, Bool, as) : Nat},
  +eu: {W.Todos.find(W.World.todos(w1), u) == Some{Dr.Loop.tpl(k, as, ks)} : Maybe<&2, Dr.Tpl>}, p: F.Placed.fits(r2, Dr.Loop.plain(k, as), t0, 1n, w1)) -> First.good(Dr.Loop.block(r2, u, ks, Dr.Ctx{o, d, ns}, List.length(&2, Bool, as), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  match r2:
    case Dr.Placed{+v, +w}:
      match p:
        case (+f, (g, ev)):
          +n = List.length(&2, Bool, as)
          +e2 = {G.find.more(w1, w, 1n, u, Dr.Loop.tpl(k, as, ks), g, O.good.down(w, t0, 1n, O.good.of(w, t0, 1n, f)), eu) : {W.Todos.find(W.World.todos(w), u) == Some{Dr.Loop.tpl(k, as, ks)} : Maybe<&2, Dr.Tpl>}}
          (O.good.of(w, t0, 1n, f), ((Same.fn.refl(Nt.Home.fn(o, 0n)), Unit{}), (kinds.to(ks, 0n, Fl.Code.jump{Nt.Home.fn(o, v), Dr.Levels.of(n, 0n)}, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(n, 0n)}, Dr.Ctx{o, d, ns}, W.World.todos(w),
            (True{}, (v, (Dr.Loop.plain(k, as), ({==}, (ev, takes.vals(Dr.Body.args{k, Dr.Args.zip(as, Dr.Sym.nams(n, 0n))}, Dr.Tab.args(n), True{}, n, entry.vals(as))))))),
            (True{}, (u, (Dr.Loop.tpl(k, as, ks), ({==}, (e2, tpl.takes.n(k, as, ks, n, e))))))), Unit{})))

def loop.placed(~limits: Cfg.Limits, r1: Dr.Placed, +k: List<&2, Word(8n)>, +as: List<&2, Bool>, +ks: Dr.Kinds(), +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -h: Dr.Chooser, +t0: Dr.Tpl, -w0: Dr.World, +e: {List.length(&2, Maybe<&2, Nt.Num>, ks) == List.length(&2, Bool, as) : Nat},
  p: F.Placed.fits(r1, Dr.Loop.tpl(k, as, ks), t0, 1n, w0)) -> First.good(Dr.Loop.placed(~limits, r1, Dr.Loop.plain(k, as), ks, Dr.Ctx{o, d, ns}, List.length(&2, Bool, as), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  match r1:
    case Dr.Placed{+u, +w}:
      match p:
        case (f, (_, e0)):
          +eu = {e0 : {W.Todos.find(W.World.todos(w), u) == Some{Dr.Loop.tpl(k, as, ks)} : Maybe<&2, Dr.Tpl>}}
          loop.block(Dr.World.place(~limits, w, Dr.Loop.plain(k, as)), u, k, as, ks, o, d, ns, h, t0, w, e, eu, F.place.go(~limits, w, Dr.Loop.plain(k, as), t0, 1n, f))

# the world before the blocks of a def, which counts from lo on
def world.fits(+lo: Nat, -z: Nat, -t: Dr.Tpl) -> W.World.fits(Dr.Def.world(lo, z), t, lo):
  (Nu.nat.same(lo), (Unit{}, Unit{}))

def tpl.first(~limits: Cfg.Limits, +t: Dr.Tpl, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +z: Nat, +h: Dr.Chooser, -t0: Dr.Tpl) -> First.good(Dr.Tpl.first(~limits, t, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  drive.first(Dr.Tpl.drive(~limits, t, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), t, o, d, ns, 0n, Nil{}, Dr.Def.world(1n, z), bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}, t0, 1n,
    drive.good(~limits, t, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h, 1n, world.fits(1n, z, t)), Unit{}, Unit{}, bs2 => w2 => h2 => f => g => j => (f, (g, j)))

# the first block of the calls of a def
def worker.good(~limits: Cfg.Limits, i: Fc.Info, +b: Dr.Body, +t2: Dr.Tab, +sl: Bool, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +z: Nat, +h: Dr.Chooser, +t0: Dr.Tpl) -> First.good(Dr.Worker.run(~limits, i, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{+ts, +c}}, _}:
      arith.good(Dr.World.place(~limits, Dr.Def.world(1n, z), Dr.Tpl{Fl.Way.run{}, b, t2, sl}), ts, c, b, t2, sl, o, d, ns, h, t0, Dr.Def.world(1n, z), F.place.go(~limits, Dr.Def.world(1n, z), Dr.Tpl{Fl.Way.run{}, b, t2, sl}, t0, 1n, world.fits(1n, z, t0)))
    case Fc.Info{_, _, _, Some{Fc.Arith.word{_}}, _}: tpl.first(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)
    case Fc.Info{_, _, _, Some{Fc.Arith.nat{}}, _}: tpl.first(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)
    case Fc.Info{_, _, _, Some{Fc.Arith.form{_}}, _}: tpl.first(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)
    case Fc.Info{_, _, _, None{}, _}: tpl.first(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)

def worker.entry(~limits: Cfg.Limits, i: Fc.Info, +b: Dr.Body, +t2: Dr.Tab, +sl: Bool, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +w: Dr.World, +h: Dr.Chooser, +m: Nat, e: {Dr.Tab.vals(t2) == m : Nat}) -> Entry.good(Dr.Worker.run(~limits, i, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), o, m):
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{+ts, +c}}, _}: arith.entry(Dr.World.place(~limits, w, Dr.Tpl{Fl.Way.run{}, b, t2, sl}), ts, c, Dr.Tab.vals(t2), o, d, ns, h, m, e)
    case Fc.Info{_, _, _, Some{Fc.Arith.word{_}}, _}: entry.drive(Dr.Tpl.drive(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)
    case Fc.Info{_, _, _, Some{Fc.Arith.nat{}}, _}: entry.drive(Dr.Tpl.drive(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)
    case Fc.Info{_, _, _, Some{Fc.Arith.form{_}}, _}: entry.drive(Dr.Tpl.drive(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)
    case Fc.Info{_, _, _, None{}, _}: entry.drive(Dr.Tpl.drive(~limits, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)

# the first block of a loop
def loop.good(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +as: List<&2, Bool>, +ks: Dr.Kinds(), +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +z: Nat, -h: Dr.Chooser, +t0: Dr.Tpl, +e: {List.length(&2, Maybe<&2, Nt.Num>, ks) == List.length(&2, Bool, as) : Nat}) ->
  First.good(Dr.Loop.first(~limits, k, as, ks, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  loop.placed(~limits, Dr.World.place(~limits, Dr.Def.world(1n, z), Dr.Loop.tpl(k, as, ks)), k, as, ks, o, d, ns, h, t0, Dr.Def.world(1n, z), e, F.place.go(~limits, Dr.Def.world(1n, z), Dr.Loop.tpl(k, as, ks), t0, 1n, world.fits(1n, z, t0)))

def loop.takes.of(r2: Dr.Placed, -u: Nat, +ks: Dr.Kinds(), +n: Nat, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -h: Dr.Chooser) -> Entry.good(Dr.Loop.block(r2, u, ks, Dr.Ctx{o, d, ns}, n, h), o, n):
  match r2:
    case Dr.Placed{v, _}: entry.one(Nt.Home.fn(o, 0n), n, Dr.Kinds.code(ks, 0n, Fl.Code.jump{Nt.Home.fn(o, v), Dr.Levels.of(n, 0n)}, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(n, 0n)}), n, {==})

def loop.takes(~limits: Cfg.Limits, r1: Dr.Placed, +t: Dr.Tpl, +ks: Dr.Kinds(), +n: Nat, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -h: Dr.Chooser) -> Entry.good(Dr.Loop.placed(~limits, r1, t, ks, Dr.Ctx{o, d, ns}, n, h), o, n):
  match r1:
    case Dr.Placed{+u, +w}: loop.takes.of(Dr.World.place(~limits, w, t), u, ks, n, o, d, ns, h)

def fits.length(as: List<&2, Bool>, +ks: Dr.Kinds(), e: {Dr.Loop.fits(Some{ks}, as) == True{} : Bool}) -> {List.length(&2, Maybe<&2, Nt.Num>, ks) == List.length(&2, Bool, as) : Nat}:
  match as:
    case Con{_, +r}: Nu.eq.nat(List.length(&2, Maybe<&2, Nt.Num>, ks), 1n+List.length(&2, Bool, r), e)
    case Nil{}: K.ff({List.length(&2, Maybe<&2, Nt.Num>, ks) == 0n : Nat}, e)

# Objects
# -------

# the blocks cs are a good object of the home o: they have the names of their places, and
# their jumps go where they may
def Object.good(~limits: Cfg.Limits, -cs: List<&2, Fl.Block>, -o: Nt.Home, -ds: List<&2, Bk.Def>) -> Data:
  R.P2(R.True(Fs.Blocks.are_of(cs, o, 0n)), A.Blocks.land(~limits, cs, cs, ds))

# Select can write the blocks cs
def Object.fit(-cs: List<&2, Fl.Block>) -> Data:
  R.True(Pl.Blocks.fit(cs, Fs.Room.most()))

def rev.land(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, r: List<&2, Fl.Block>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>, h: A.Blocks.land(~limits, bs, cs, ds), g: A.Blocks.land(~limits, r, cs, ds)) -> A.Blocks.land(~limits, Fa.Blocks.rev(bs, r), cs, ds):
  match bs:
    case Nil{}: g
    case Con{Fl.Block{f, w, n, c}, rest}:
      (a, b) = h
      rev.land(~limits, rest, Con{Fl.Block{f, w, n, c}, r}, cs, ds, b, (a, g))

def rev.fit(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: R.True(Dr.Blocks.fit(bs)), g: R.True(Pl.Blocks.fit(r, Fs.Room.most()))) -> R.True(Pl.Blocks.fit(Fa.Blocks.rev(bs, r), Fs.Room.most())):
  match bs:
    case Nil{}: g
    case Con{+b, +rest}:
      rev.fit(rest, Con{b, r}, K.and.r(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h),
        K.and.i(Fl.Block.fits(b, Fs.Room.most()), Pl.Blocks.fit(r, Fs.Room.most()), Fs.a_block_fits_in_more(b, Dr.Room.limit(), Fs.Room.most(), K.and.l(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h), {==}), g))

# all blocks at the end of the rounds. n: how many there are
def end.good(~limits: Cfg.Limits, +bs: List<&2, Fl.Block>, +w: Dr.World, +n: Nat, +o: Nt.Home, +d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), -lo: Nat, +bs0: List<&2, Fl.Block>, m: O.Made.at(~limits, bs, W.World.todos(w), w, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, bs0),
  +g: L.Down(bs, o, n), h: Blocks.to(bs, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, W.World.todos(w))) -> Object.good(~limits, Fa.Blocks.rev(bs, Nil{}), o, ds):
  (L.rev.names(bs, Nil{}, o, n, g, {==}), rev.land(~limits, bs, Nil{}, Fa.Blocks.rev(bs, Nil{}), ds, opt.blocks(~limits, bs, bs, W.World.todos(w), o, d, ow, lp, js, ds, i, lo, w, bs0, n, (m, g), h), Unit{}))

def made.good(~limits: Cfg.Limits, +new: List<&2, Fl.Block>, +w: Dr.World, +o: Nt.Home, +d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), +lo: Nat, +bs0: List<&2, Fl.Block>, +w0: Dr.World, +g: W.World.grows(w0, w),
  +u: R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), lo)), +m: W.Blocks.made(~limits, new, W.World.todos(w), Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, w), h: L.Down(bs0, o, lo), j: Blocks.to(bs0, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, W.World.todos(w0))) ->
  Object.good(~limits, Fa.Blocks.rev(List.append(&2, Fl.Block, new, bs0), Nil{}), o, ds):
  end.good(~limits, List.append(&2, Fl.Block, new, bs0), w, Dr.World.count(w), o, d, ow, lp, js, ds, i, lo, bs0, (new, ({==}, m)), made.down(~limits, new, W.World.todos(w), bs0, o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}, lo, w, Dr.World.count(w), m, u, h),
    all.to(~limits, new, W.World.todos(w), bs0, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, w, u, m, blocks.more(bs0, w0, w, lo, (g, u), Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, j)))

# what the optimizer keeps: its own blocks when they fit, else the plain ones
def kept.good(~limits: Cfg.Limits, fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, +w: Dr.World, +o: Nt.Home, +d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), +lo: Nat, -t0: Dr.Tpl, +w0: Dr.World, +bs0: List<&2, Fl.Block>,
  a: R.P3(O.Good(w, t0, lo), W.World.grows(w0, w), O.Made.at(~limits, bs, W.World.todos(w), w, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, bs0)), h: L.Down(bs0, o, lo), j: Blocks.to(bs0, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, W.World.todos(w0)),
  k: Object.good(~limits, flat(Unit{}), o, ds)) -> Object.good(~limits, Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), o, ds):
  match fit:
    case False{}: k
    case True{}:
      match a:
        case (f, (g, (+new, (q, m)))):
          %Equal.sym(List<&2, Fl.Block>, bs, List.append(&2, Fl.Block, new, bs0), q) : Object.good(~limits, Fa.Blocks.rev(_, Nil{}), o, ds)
          made.good(~limits, new, w, o, d, ow, lp, js, ds, i, lo, bs0, w0, g, O.good.down(w, t0, lo, f), m, h, j)

def opt.good(~limits: Cfg.Limits, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), +lo: Nat, -t0: Dr.Tpl, +w0: Dr.World, +bs0: List<&2, Fl.Block>,
  a: O.All.fits(~limits, r, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, t0, w0, bs0), h: L.Down(bs0, o, lo), j: Blocks.to(bs0, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, W.World.todos(w0)), k: Object.good(~limits, flat(Unit{}), o, ds)) -> Object.good(~limits, Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), o, ds):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{_, lg}}: kept.good(~limits, Dr.Blocks.fit(bs), bs, lg, flat, w, o, d, ow, lp, js, ds, i, lo, t0, w0, bs0, a, h, j, k)
    case Dr.Blocks{None{}, _, _}: k

# the rounds after the first blocks r
def rounds.good(~limits: Cfg.Limits, n: Nat, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(~limits, ow, ds), +lo: Nat, +t0: Dr.Tpl, a: First.good(r, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, t0, lo, o), k: Object.good(~limits, flat(Unit{}), o, ds)) ->
  Object.good(~limits, Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(~limits, n, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, r), flat)), o, ds):
  match n r:
    case 0n Dr.Blocks{None{}, _, _}: k
    case 1n+_ Dr.Blocks{None{}, _, _}: k
    case 0n Dr.Blocks{Some{_}, _, _}: k
    case 1n+(+p) Dr.Blocks{Some{+bs0}, +w0, +h0}:
      match a:
        case (f, (h, j)):
          opt.good(~limits, Dr.Rounds.run(~limits, 1n+p, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, Dr.Blocks{Some{bs0}, w0, h0}), flat, o, d, ow, lp, js, ds, i, lo, t0, w0, bs0, O.rounds.all(~limits, 1n+p, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(~limits, ow, js, ds), lp}}, lo, bs0, w0, h0, t0, f), h, j, k)

# Sizes
# -----

# the optimizer keeps only blocks that fit
def kept.fit(fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, e: {Dr.Blocks.fit(bs) == fit : Bool}, k: Object.fit(flat(Unit{}))) -> Object.fit(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat))):
  match fit:
    case False{}: k
    case True{}: rev.fit(bs, Nil{}, e, {==})

def opt.fit(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, k: Object.fit(flat(Unit{}))) -> Object.fit(Bp.Opt.blocks(Dr.Blocks.opt(r, flat))):
  match r:
    case Dr.Blocks{Some{+bs}, _, Dr.Chooser{_, lg}}: kept.fit(Dr.Blocks.fit(bs), bs, lg, flat, {==}, k)
    case Dr.Blocks{None{}, _, _}: k

# what the optimizer does when it may put defs in place of calls
def call.eq(~limits: Cfg.Limits, +p: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def) -> {Dr.Call.opt(~limits, 1n+p, ns, i, d) == Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)) : Dr.Opt}:
  {==}

def value.eq(~limits: Cfg.Limits, +p: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def) -> {Dr.Value.opt(~limits, 1n+p, ns, i, d) == Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)) : Dr.Opt}:
  {==}

def call.fit(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Object.fit(Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d))) -> Object.fit(Bp.Opt.blocks(Dr.Call.opt(~limits, n, ns, i, d))):
  match n:
    case 0n: k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)), call.eq(~limits, p, ns, i, d)) : Object.fit(Bp.Opt.blocks(_))
      opt.fit(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d), k)

def value.fit(~limits: Cfg.Limits, n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Object.fit(Fa.Def.value(Dr.Info.ds(i), d))) -> Object.fit(Bp.Opt.blocks(Dr.Value.opt(~limits, n, ns, i, d))):
  match n:
    case 0n: k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), value.eq(~limits, p, ns, i, d)) : Object.fit(Bp.Opt.blocks(_))
      opt.fit(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d), k)

# The first block of the calls
# ----------------------------

def eq.more(v: Nat, u: Nat, h: Ki.Le(1n+u, v)) -> {Nat.is_eq(v, u) == False{} : Bool}:
  match v u:
    case 0n 0n: K.ff({True{} == False{} : Bool}, h)
    case 0n 1n+_: {==}
    case 1n+_ 0n: {==}
    case 1n+(+p) 1n+(+q): eq.more(p, q, h)

# the blocks of the rounds have the numbers from lo on, so they are not the block u
def made.none(~limits: Cfg.Limits, bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +lo: Nat, -w: Dr.World, +n: Nat, +u: Nat, m: W.Blocks.made(~limits, bs, td, Dr.Ctx{o, d, ns}, lo, w), +g: R.True(W.Todos.go_down(td, n, lo)), +l: Ki.Le(1n+u, lo)) ->
  {Fl.Block.find(bs, Nt.Home.fn(o, u)) == None{} : Maybe<&2, Fl.Block>}:
  match bs td:
    case Nil{} Nil{}: {==}
    case Con{+b, +bs2} Con{Dr.Todo{+v, +t}, +td2}:
      (a, r) = m
      P.none.if(Fl.Block.is_at(b, Nt.Home.fn(o, u)), b, Fl.Block.find(bs2, Nt.Home.fn(o, u)),
        Equal.trans(Bool, Fl.Block.is_at(b, Nt.Home.fn(o, u)), Nt.Fn.is_eq(Nt.Home.fn(o, v), Nt.Home.fn(o, u)), False{}, P.at.name(b, Nt.Home.fn(o, v), Nt.Home.fn(o, u), made.at(~limits, b, v, t, o, d, ns, lo, w, a)),
          L.home.other(o, v, u, eq.more(v, u, Ki.le.trans(1n+u, lo, v, l, O.down.le(td2, v, lo, K.and.r(Nat.is_eq(n, 1n+v), W.Todos.go_down(td2, v, lo), g)))))),
        made.none(~limits, bs2, td2, o, d, ns, lo, w, v, u, r, K.and.r(Nat.is_eq(n, 1n+v), W.Todos.go_down(td2, v, lo), g), l))
    case Nil{} Con{_, _}: {==}
    case Con{+b, +bs2} Nil{}: Empty.absurd({Fl.Block.find(Con{b, bs2}, Nt.Home.fn(o, u)) == None{} : Maybe<&2, Fl.Block>}, m)

# the block f of the object cs takes n values from a jump
def Takes(-cs: List<&2, Fl.Block>, -f: Nt.Fn, -n: Nat) -> Data:
  R.True(Fs.Block.takes(Fl.Block.find(cs, f), n))

def made.entry(~limits: Cfg.Limits, +new: List<&2, Fl.Block>, +w: Dr.World, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +bs0: List<&2, Fl.Block>, +u: R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), 1n)), +m: W.Blocks.made(~limits, new, W.World.todos(w), Dr.Ctx{o, d, ns}, 1n, w),
  h: L.Down(bs0, o, 1n), -n: Nat, e: Takes(bs0, Nt.Home.fn(o, 0n), n)) -> Takes(Fa.Blocks.rev(List.append(&2, Fl.Block, new, bs0), Nil{}), Nt.Home.fn(o, 0n), n):
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fa.Blocks.rev(List.append(&2, Fl.Block, new, bs0), Nil{}), Nt.Home.fn(o, 0n)), Fl.Block.find(List.append(&2, Fl.Block, new, bs0), Nt.Home.fn(o, 0n)),
      L.rev.same(List.append(&2, Fl.Block, new, bs0), o, Dr.World.count(w), Nt.Home.fn(o, 0n), made.down(~limits, new, W.World.todos(w), bs0, o, d, ns, 1n, w, Dr.World.count(w), m, u, h))) : R.True(Fs.Block.takes(_, n))
  %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(List.append(&2, Fl.Block, new, bs0), Nt.Home.fn(o, 0n)), Fl.Block.find(bs0, Nt.Home.fn(o, 0n)), P.find.skip(new, bs0, Nt.Home.fn(o, 0n), made.none(~limits, new, W.World.todos(w), o, d, ns, 1n, w, Dr.World.count(w), 0n, m, u, {==}))) :
    R.True(Fs.Block.takes(_, n))
  e

def kept.entry(~limits: Cfg.Limits, fit: Bool, +bs: List<&2, Fl.Block>, -lg: List<&2, Dr.Choice>, -flat: Unit -> List<&2, Fl.Block>, +w: Dr.World, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -t0: Dr.Tpl, -w0: Dr.World, +bs0: List<&2, Fl.Block>,
  a: R.P3(O.Good(w, t0, 1n), W.World.grows(w0, w), O.Made.at(~limits, bs, W.World.todos(w), w, Dr.Ctx{o, d, ns}, 1n, bs0)), h: L.Down(bs0, o, 1n), -n: Nat, e: Takes(bs0, Nt.Home.fn(o, 0n), n), k: Takes(flat(Unit{}), Nt.Home.fn(o, 0n), n)) ->
  Takes(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat)), Nt.Home.fn(o, 0n), n):
  match fit:
    case False{}: k
    case True{}:
      match a:
        case (f, (_, (+new, (q, m)))):
          %Equal.sym(List<&2, Fl.Block>, bs, List.append(&2, Fl.Block, new, bs0), q) : Takes(Fa.Blocks.rev(_, Nil{}), Nt.Home.fn(o, 0n), n)
          made.entry(~limits, new, w, o, d, ns, bs0, O.good.down(w, t0, 1n, f), m, h, n, e)

def opt.entry(~limits: Cfg.Limits, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -t0: Dr.Tpl, -w0: Dr.World, +bs0: List<&2, Fl.Block>, a: O.All.fits(~limits, r, Dr.Ctx{o, d, ns}, 1n, t0, w0, bs0), h: L.Down(bs0, o, 1n), -n: Nat, e: Takes(bs0, Nt.Home.fn(o, 0n), n),
  k: Takes(flat(Unit{}), Nt.Home.fn(o, 0n), n)) -> Takes(Bp.Opt.blocks(Dr.Blocks.opt(r, flat)), Nt.Home.fn(o, 0n), n):
  match r:
    case Dr.Blocks{Some{+bs}, +w, Dr.Chooser{_, lg}}: kept.entry(~limits, Dr.Blocks.fit(bs), bs, lg, flat, w, o, d, ns, t0, w0, bs0, a, h, n, e, k)
    case Dr.Blocks{None{}, _, _}: k

def rounds.entry(~limits: Cfg.Limits, m: Nat, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +t0: Dr.Tpl, a: First.good(r, Dr.Ctx{o, d, ns}, t0, 1n, o), -n: Nat, e: Entry.good(r, o, n), k: Takes(flat(Unit{}), Nt.Home.fn(o, 0n), n)) ->
  Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(~limits, m, Dr.Ctx{o, d, ns}, 1n, r), flat)), Nt.Home.fn(o, 0n), n):
  match m r:
    case 0n Dr.Blocks{None{}, _, _}: k
    case 1n+_ Dr.Blocks{None{}, _, _}: k
    case 0n Dr.Blocks{Some{_}, _, _}: k
    case 1n+(+p) Dr.Blocks{Some{+bs0}, +w0, +h0}:
      match a:
        case (f, (h, j)):
          opt.entry(~limits, Dr.Rounds.run(~limits, 1n+p, Dr.Ctx{o, d, ns}, 1n, Dr.Blocks{Some{bs0}, w0, h0}), flat, o, d, ns, t0, w0, bs0, O.rounds.all(~limits, 1n+p, Dr.Ctx{o, d, ns}, 1n, bs0, w0, h0, t0, f), h, n, e, k)

# The calls of a def
# ------------------

# what the optimizer knows of the def d itself, and of the names js; l: of d as a loop
def Call.infos(~limits: Cfg.Limits, +d: Cd.Def, i: Fc.Info, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, l: Dr.Loop) -> Dr.Infos:
  Dr.Infos{A.Known.infos(~limits, Some{A.Own{Cd.Def.name(d), i}}, js, ds), l}

# the state of the names before the first block of the calls
def Call.body(+d: Cd.Def, +i: Fc.Info) -> Dr.Body:
  Dr.Body.go{Dr.Def.code(d), [Dr.Args.zip(Dr.Info.ds(i), Dr.Sym.nams(List.length(&2, Bool, Dr.Info.ds(i)), 0n))], Nil{}, List.length(&2, Bool, Dr.Info.ds(i))}

def calls.plain(~limits: Cfg.Limits, +or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, -flat: Unit -> List<&2, Fl.Block>, +e: {D.Info.of(~limits, ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(~limits, flat(Unit{}), Dr.Def.home(d), ds)) ->
  Object.good(~limits, Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(~limits, Dr.Drive.depth(z), Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, 1n, Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}})), flat)), Dr.Def.home(d), ds):
  rounds.good(~limits, Dr.Drive.depth(z), Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), flat, Dr.Def.home(d), d, Some{A.Own{Cd.Def.name(d), i}}, l, js, ds, e, 1n,
    Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), worker.good(~limits, i, Call.body(d, i), Dr.Tab.args(List.length(&2, Bool, Dr.Info.ds(i))), False{}, Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l), z, Dr.Chooser{or, Nil{}}, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d))), k)

def calls.if(~limits: Cfg.Limits, fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, -flat: Unit -> List<&2, Fl.Block>, +e: {D.Info.of(~limits, ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>},
  q: {Dr.Loop.fits(ks, Dr.Info.ds(i)) == fits : Bool}, k: Object.good(~limits, flat(Unit{}), Dr.Def.home(d), ds)) -> Object.good(~limits, Bp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(~limits, fits, ks, d, i, Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, or, z), flat)), Dr.Def.home(d), ds):
  match fits ks:
    case True{} Some{+ms}:
      rounds.good(~limits, Dr.Drive.depth(z), Dr.Loop.first(~limits, Cd.Def.name(d), Dr.Info.ds(i), ms, Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, Dr.Loop.at{ms})}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), flat, Dr.Def.home(d), d, Some{A.Own{Cd.Def.name(d), i}}, Dr.Loop.at{ms}, js, ds, e, 1n,
        Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), loop.good(~limits, Cd.Def.name(d), Dr.Info.ds(i), ms, Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, Dr.Loop.at{ms}), z, Dr.Chooser{or, Nil{}}, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), fits.length(Dr.Info.ds(i), ms, q)), k)
    case True{} None{}: calls.plain(~limits, or, z, i, d, js, ds, l, flat, e, k)
    case False{} _: calls.plain(~limits, or, z, i, d, js, ds, l, flat, e, k)

def calls.good(~limits: Cfg.Limits, +or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, -flat: Unit -> List<&2, Fl.Block>, +e: {D.Info.of(~limits, ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(~limits, flat(Unit{}), Dr.Def.home(d), ds)) ->
  Object.good(~limits, Bp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, or, z), flat)), Dr.Def.home(d), ds):
  +ks = Dr.Loop.find(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l)})
  calls.if(~limits, Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, or, z, i, d, js, ds, l, flat, e, {==}, k)

def entry.plain(~limits: Cfg.Limits, +or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +ns: Dr.Infos, -flat: Unit -> List<&2, Fl.Block>, k: Takes(flat(Unit{}), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i)))) ->
  Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(~limits, Dr.Drive.depth(z), Dr.Ctx{Dr.Def.home(d), d, ns}, 1n, Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}})), flat)), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i))):
  rounds.entry(~limits, Dr.Drive.depth(z), Dr.Worker.run(~limits, i, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), flat, Dr.Def.home(d), d, ns, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)),
    worker.good(~limits, i, Call.body(d, i), Dr.Tab.args(List.length(&2, Bool, Dr.Info.ds(i))), False{}, Dr.Def.home(d), d, ns, z, Dr.Chooser{or, Nil{}}, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d))), List.length(&2, Bool, Dr.Info.ds(i)),
    worker.entry(~limits, i, Call.body(d, i), Dr.Tab.args(List.length(&2, Bool, Dr.Info.ds(i))), False{}, Dr.Def.home(d), d, ns, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}, List.length(&2, Bool, Dr.Info.ds(i)), entry.vals(Dr.Info.ds(i))), k)

def entry.if(~limits: Cfg.Limits, fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +t: Nm.Trie<Fc.Info>, +l: Dr.Loop, -flat: Unit -> List<&2, Fl.Block>, q: {Dr.Loop.fits(ks, Dr.Info.ds(i)) == fits : Bool}, k: Takes(flat(Unit{}), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i)))) ->
  Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(~limits, fits, ks, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Infos{t, l}}, or, z), flat)), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i))):
  match fits ks:
    case True{} Some{+ms}:
      rounds.entry(~limits, Dr.Drive.depth(z), Dr.Loop.first(~limits, Cd.Def.name(d), Dr.Info.ds(i), ms, Dr.Ctx{Dr.Def.home(d), d, Dr.Infos{t, Dr.Loop.at{ms}}}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), flat, Dr.Def.home(d), d, Dr.Infos{t, Dr.Loop.at{ms}}, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)),
        loop.good(~limits, Cd.Def.name(d), Dr.Info.ds(i), ms, Dr.Def.home(d), d, Dr.Infos{t, Dr.Loop.at{ms}}, z, Dr.Chooser{or, Nil{}}, Dr.Def.entry(Dr.Info.ds(i), Dr.Def.code(d)), fits.length(Dr.Info.ds(i), ms, q)), List.length(&2, Bool, Dr.Info.ds(i)),
        loop.takes(~limits, Dr.World.place(~limits, Dr.Def.world(1n, z), Dr.Loop.tpl(Cd.Def.name(d), Dr.Info.ds(i), ms)), Dr.Loop.plain(Cd.Def.name(d), Dr.Info.ds(i)), ms, List.length(&2, Bool, Dr.Info.ds(i)), Dr.Def.home(d), d, Dr.Infos{t, Dr.Loop.at{ms}}, Dr.Chooser{or, Nil{}}), k)
    case True{} None{}: entry.plain(~limits, or, z, i, d, Dr.Infos{t, l}, flat, k)
    case False{} _: entry.plain(~limits, or, z, i, d, Dr.Infos{t, l}, flat, k)

def calls.entry(~limits: Cfg.Limits, +or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, ns: Dr.Infos, -flat: Unit -> List<&2, Fl.Block>, k: Takes(flat(Unit{}), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i)))) ->
  Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, or, z), flat)), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i))):
  match ns:
    case Dr.Infos{+t, +l}:
      +ks = Dr.Loop.find(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Dr.Infos{t, l}})
      entry.if(~limits, Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, or, z, i, d, t, l, flat, {==}, k)

def call.good(~limits: Cfg.Limits, n: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, +e: {D.Info.of(~limits, ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(~limits, Fa.Def.call(Dr.Infos.defs(Call.infos(~limits, d, i, js, ds, l)), Dr.Info.ds(i), d), Dr.Def.home(d), ds)) ->
  Object.good(~limits, Bp.Opt.blocks(Dr.Call.opt(~limits, n, Call.infos(~limits, d, i, js, ds, l), i, d)), Dr.Def.home(d), ds):
  match n:
    case 0n: k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, Call.infos(~limits, d, i, js, ds, l), i, d), Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(Call.infos(~limits, d, i, js, ds, l)), Dr.Info.ds(i), d)),
        call.eq(~limits, p, Call.infos(~limits, d, i, js, ds, l), i, d)) : Object.good(~limits, Bp.Opt.blocks(_), Dr.Def.home(d), ds)
      calls.good(~limits, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d)), i, d, js, ds, l, u => Fa.Def.call(Dr.Infos.defs(Call.infos(~limits, d, i, js, ds, l)), Dr.Info.ds(i), d), e, k)

def call.entry(~limits: Cfg.Limits, n: Nat, +i: Fc.Info, +d: Cd.Def, +ns: Dr.Infos, k: Takes(Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i)))) ->
  Takes(Bp.Opt.blocks(Dr.Call.opt(~limits, n, ns, i, d)), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i))):
  match n:
    case 0n: k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(~limits, 1n+p, ns, i, d), Dr.Blocks.opt(Dr.Def.calls(~limits, d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d)), call.eq(~limits, p, ns, i, d)) : Takes(Bp.Opt.blocks(_), Nt.Home.fn(Dr.Def.home(d), 0n), List.length(&2, Bool, Dr.Info.ds(i)))
      calls.entry(~limits, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d)), i, d, ns, u => Fa.Def.call(Dr.Infos.defs(ns), Dr.Info.ds(i), d), k)

# The value of a def
# ------------------

def levels.length(n: Nat, +i: Nat) -> {List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, Fa.Atoms.levels(n, i), [Fl.Atom.loc{0n}])) == 1n+n : Nat}:
  match n:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, m => 1n+m, List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, Fa.Atoms.levels(p, 1n+i), [Fl.Atom.loc{0n}])), 1n+p, levels.length(p, 1n+i))

# the calls of the def k take as many values as it has arguments
def own.takes(-cx: Dr.Ctx, -k: List<&2, Word(8n)>, i: Fc.Info, +as: List<&2, Fl.Atom>, -lo: Nat, e: {Dr.Ctx.info(cx, k) == Some{i} : Maybe<&2, Fc.Info>}, g: {List.length(&2, Bool, Dr.Info.ds(i)) == lo : Nat}, h: {List.length(&2, Fl.Atom, as) == lo : Nat}) ->
  R.True(Dr.Info.takes(Dr.Ctx.info(cx, k), as)):
  match i:
    case Fc.Info{+ds, +a, +b, +c, +il}:
      %Equal.sym(Maybe<&2, Fc.Info>, Dr.Ctx.info(cx, k), Some{Fc.Info{ds, a, b, c, il}}, e) : R.True(Dr.Info.takes(_, as))
      %Equal.trans(Nat, List.length(&2, Fl.Atom, as), lo, List.length(&2, Bool, ds), h, Equal.sym(Nat, List.length(&2, Bool, ds), lo, g)) : R.True(Nat.is_eq(List.length(&2, Fl.Atom, as), _))
      Nu.nat.same(List.length(&2, Fl.Atom, as))

# the last function goes to the calls of the def with all arguments
def last.good(+x: Bool, +i: Nat, +k: List<&2, Word(8n)>, +d: Cd.Def, +ns: Dr.Infos, +bs: List<&2, Fl.Block>, -w: Dr.World, -h: Dr.Chooser, -t0: Dr.Tpl, -lo: Nat, +j: Fc.Info, +e: {1n+i == lo : Nat}, a: {Dr.Ctx.info(Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, k) == Some{j} : Maybe<&2, Fc.Info>},
  b: {List.length(&2, Bool, Dr.Info.ds(j)) == lo : Nat}, f: W.World.fits(Dr.World.plain(w, None{}), t0, lo), g: L.Down(bs, Nt.Home.def{Nt.Side.value{}, k}, i), c: Blocks.to(bs, Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, W.World.todos(w))) ->
  First.good(Dr.Blocks{Some{Con{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}, bs}}, w, h}, Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, t0, lo, Nt.Home.def{Nt.Side.value{}, k}):
  (f, ((%e : L.Down(Con{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}, bs}, Nt.Home.def{Nt.Side.value{}, k}, _); (Same.fn.refl(Nt.Fn.value(k, i)), g)),
    ((False{}, (k, ({==}, own.takes(Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, k, j, Fa.Vals.atoms(i), lo, a, b, Equal.trans(Nat, List.length(&2, Fl.Atom, Fa.Vals.atoms(i)), 1n+i, lo, levels.length(i, 1n), e))))), c)))

# the functions that the def k is with its first arguments, from the first i ones on
def vals.good(~limits: Cfg.Limits, xs: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +d: Cd.Def, +ns: Dr.Infos, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +t0: Dr.Tpl, +lo: Nat, +j: Fc.Info, e: {Nat.add(List.length(&2, Bool, xs), i) == lo : Nat},
  +a: {Dr.Ctx.info(Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, k) == Some{j} : Maybe<&2, Fc.Info>}, +b: {List.length(&2, Bool, Dr.Info.ds(j)) == lo : Nat}, +f: W.World.fits(Dr.World.plain(w, None{}), t0, lo), g: L.Down(bs, Nt.Home.def{Nt.Side.value{}, k}, i),
  c: Blocks.to(bs, Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, W.World.todos(w))) -> First.good(Dr.Vals.run(~limits, xs, i, k, all, Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, bs, w, h), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, t0, lo, Nt.Home.def{Nt.Side.value{}, k}):
  match xs:
    case Nil{}: Unit{}
    case Con{+x, Nil{}}: last.good(x, i, k, d, ns, bs, w, h, t0, lo, j, e, a, b, f, g, c)
    case Con{+x, Con{+y, +rest}}:
      drive.first(Dr.Tpl.drive(~limits, Dr.Def.part(k, x, i, all), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, w, h), Dr.Def.part(k, x, i, all), Nt.Home.def{Nt.Side.value{}, k}, d, ns, i, bs, w,
        bs2 => w2 => h2 => Dr.Vals.run(~limits, Con{y, rest}, 1n+i, k, all, Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, bs2, w2, h2), t0, lo,
        drive.good(~limits, Dr.Def.part(k, x, i, all), Dr.Ctx{Nt.Home.def{Nt.Side.value{}, k}, d, ns}, w, h, lo, O.good.any(w, t0, Dr.Def.part(k, x, i, all), lo, f)), g, c,
        bs2 => w2 => h2 => f2 => g2 => c2 => vals.good(~limits, Con{y, rest}, 1n+i, k, all, d, ns, bs2, w2, h2, t0, lo, j, Equal.trans(Nat, Nat.add(1n+List.length(&2, Bool, rest), 1n+i), 1n+Nat.add(1n+List.length(&2, Bool, rest), i), lo, Kt.add_succ(1n+List.length(&2, Bool, rest), i), e), a, b, f2, g2, c2))

def none.tpl() -> Dr.Tpl:
  Dr.Tpl{Fl.Way.run{}, Dr.Body.frs{Nil{}}, Dr.Tab.args(0n), False{}}

def values.good(~limits: Cfg.Limits, +or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, -flat: Unit -> List<&2, Fl.Block>, +e: {D.Info.of(~limits, ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(~limits, flat(Unit{}), Dr.Val.home(d), ds)) ->
  Object.good(~limits, Bp.Opt.blocks(Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, or, z), flat)), Dr.Val.home(d), ds):
  +lo = List.length(&2, Bool, Dr.Info.ds(i))
  +ns = Call.infos(~limits, d, i, js, ds, l)
  rounds.good(~limits, Dr.Drive.depth(z), Dr.Vals.run(~limits, Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, Dr.Def.world(lo, z), Dr.Chooser{or, Nil{}}), flat, Dr.Val.home(d), d, Some{A.Own{Cd.Def.name(d), i}}, l, js, ds, e, lo, none.tpl(),
    vals.good(~limits, Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), d, ns, Nil{}, Dr.Def.world(lo, z), Dr.Chooser{or, Nil{}}, none.tpl(), lo, i, Kt.add_zero(lo),
      Np.get.same(Fc.Info, Cd.Def.name(d), Some{i}, Bd.Scope.infos(Bd.Scope.of(~limits, js, W.Defs.ifaces(~limits, ds)))), {==}, world.fits(lo, z, none.tpl()), Unit{}, Unit{}), k)

def value.good(~limits: Cfg.Limits, n: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, +e: {D.Info.of(~limits, ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(~limits, Fa.Def.value(Dr.Info.ds(i), d), Dr.Val.home(d), ds)) ->
  Object.good(~limits, Bp.Opt.blocks(Dr.Value.opt(~limits, n, Call.infos(~limits, d, i, js, ds, l), i, d)), Dr.Val.home(d), ds):
  match n:
    case 0n: k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(~limits, 1n+p, Call.infos(~limits, d, i, js, ds, l), i, d), Dr.Blocks.opt(Dr.Def.values(~limits, d, i, Dr.Ctx{Dr.Val.home(d), d, Call.infos(~limits, d, i, js, ds, l)}, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d))), u => Fa.Def.value(Dr.Info.ds(i), d)), value.eq(~limits, p, Call.infos(~limits, d, i, js, ds, l), i, d)) : Object.good(~limits, Bp.Opt.blocks(_), Dr.Val.home(d), ds)
      values.good(~limits, Dr.Oracle.of(~limits, 1n+p, Fc.Def.size(d)), Dr.Acts.of(~limits, Fc.Def.size(d)), i, d, js, ds, l, u => Fa.Def.value(Dr.Info.ds(i), d), e, k)
