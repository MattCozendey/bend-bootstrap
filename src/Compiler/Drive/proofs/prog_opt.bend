# Programs: the blocks that the optimizer makes
# =============================================
#
# The optimizer writes first blocks for the calls or the value of a def, and then those
# that they ask for, round after round (../impl.bend, world_rounds.bend). At the end the
# blocks have the names of their places, and each jump goes where it may (prog_land.bend).

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Names/proof.bend as Np
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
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
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_fits.bend as F
import ./world_run.bend as U
import ./world_rounds.bend as O
import ./prog_find.bend as P
import ./prog_list.bend as L
import ./prog_run.bend as J
import ./prog_land.bend as A
import ./fast_run.bend as Fr
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
import ../../Select/proofs/terms.bend as Te2

# The jumps of blocks
# -------------------

# the jumps of the block b, in an object with the templates td
def Block.to(b: Fl.Block, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  match b:
    case Fl.Block{_, _, _, c}:
      J.Code.to(c, cx, td)

def Blocks.to(bs: List<&2, Fl.Block>, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{b, rest}:
      K1.P2(Block.to(b, cx, td), Blocks.to(rest, cx, td))

def blocks.more(bs: List<&2, Fl.Block>, +w: Dr.World, +w2: Dr.World, +lo: Nat, +m: J.More(w, w2, lo), -cx: Dr.Ctx, h: Blocks.to(bs, cx, W.World.todos(w))) -> Blocks.to(bs, cx, W.World.todos(w2)):
  match bs:
    case Nil{}:
      Unit{}
    case Con{b, rest}:
      (a, r) = h
      ({\{Fl.Block: _ => _ => _ => c => h2 => J.code.more(c, w, w2, lo, m, cx, h2); \{}} : @b2: Fl.Block -> @h2: Block.to(b2, cx, W.World.todos(w)) -> Block.to(b2, cx, W.World.todos(w2))}(b, a), blocks.more(rest, w, w2, lo, m, cx, r))

def tpl.to(t: Dr.Tpl, -f: Nt.Fn, -c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, h: J.Code.to(c, cx, td)) -> Block.to(Dr.Tpl.block(t, f, c), cx, td):
  match t:
    case Dr.Tpl{_, _, _, _}:
      h

def drive.good(+t: Dr.Tpl, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, +lo: Nat, f: W.World.fits(Dr.World.plain(w, None{}), t, lo)) -> J.Driven.good(Dr.Tpl.drive(t, cx, w, h), cx, t, lo, Dr.World.plain(w, None{})):
  +t1 = Dr.World.plain(w, None{})
  By.maybe(Dr.St, Dr.Tpl.start(t, cx), s => J.Driven.good(Dr.Tpl.drive.of(s, cx, t, w, h), cx, t, lo, t1), Unit{}, +s0 => (%Equal.sym(Dr.Driven, Dr.Tpl.drive.of(Some{s0}, cx, t, w, h), Dr.Drive.run(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s0, t1), h), Fr.drive.of(s0, cx, t, w, h)) : J.Driven.good(_, cx, t, lo, t1); J.run.go(Dr.Drive.depth(Dr.World.left(w)), cx, t, Dr.World.next(cx, s0, t1), h, lo, t1, U.next.of(t1, cx, s0, t, lo, t1, f, G.grows.refl(t1)))))

# the blocks of the templates td, then bs0
def all.to(bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +bs0: List<&2, Fl.Block>, +cx: Dr.Ctx, +lo: Nat, +w: Dr.World, +d: W.Yes.go_down(w, lo), m: W.Blocks.made(bs, td, cx, lo, w), h: Blocks.to(bs0, cx, W.World.todos(w))) ->
  Blocks.to(Te.append.of2(bs, bs0), cx, W.World.todos(w)):
  match bs td:
    case Nil{} Nil{}:
      h
    case Con{b, bs2} Con{Dr.Todo{+u, +t}, td2}:
      (a, r) = m
      ({\{Tuple: +c => \{Tuple: +w1 => (-t1 = Dr.World.plain(w1, None{}); \{Tuple: h1 => \{Tuple: +w2 => \{Tuple: h2 => \{Tuple: e => \{Tuple: k => \{Tuple: i => g => (%Equal.sym(Fl.Block, b, Dr.Tpl.block(t, Dr.Ctx.fn(cx, u), c), e) : Block.to(_, cx, W.World.todos(w)); tpl.to(t, Dr.Ctx.fn(cx, u), c, cx, W.World.todos(w), J.code.more(c, w2, w, lo, (g, d), cx, K1.p2.snd(W.World.grows(t1, w2), J.Code.to(c, cx, W.World.todos(w2)), K1.p2.snd(W.World.fits(w2, t, lo), K1.P2(W.World.grows(t1, w2), J.Code.to(c, cx, W.World.todos(w2))), (%i : J.Driven.good(_, cx, t, lo, t1); drive.good(t, cx, w1, h1, lo, k))))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}); \{}}; \{}} : @m2: W.Block.made(b, u, t, cx, lo, w) -> Block.to(b, cx, W.World.todos(w))}(a), all.to(bs2, td2, bs0, cx, lo, w, d, r, h))
    case Nil{} Con{_, _}:
      Empty.absurd(Blocks.to(bs0, cx, W.World.todos(w)), m)
    case Con{_, _} Nil{}:
      Empty.absurd(Blocks.to(Te.append.of2(bs, bs0), cx, W.World.todos(w)), m)

# Names
# -----

def side.refl(s: Nt.Side) -> K1.Yes(Nt.Side.is_eq(s, s)):
  match s:
    case Nt.Side.call{}:
      {==}
    case Nt.Side.value{}:
      {==}
    case Nt.Side.tree{}:
      {==}

def fn.refl(f: Nt.Fn) -> K1.Yes(Nt.Fn.is_eq(f, f)):
  match f:
    case Nt.Fn.def{+s, +k, +i}:
      K1.and.i(Bool.and(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k)), Nat.is_eq(i, i), K1.and.i(Nt.Side.is_eq(s, s), Sd.Name.is_eq(k, k), side.refl(s), Np.name.refl(k)), K1.eq.refl(i))
    case Nt.Fn.rt{+i}:
      K1.eq.refl(i)

def tpl.at(t: Dr.Tpl, +f: Nt.Fn, -c: Fl.Code) -> K1.Yes(Fl.Block.is_at(Dr.Tpl.block(t, f, c), f)):
  match t:
    case Dr.Tpl{_, _, _, _}:
      fn.refl(f)

def made.at(-b: Fl.Block, +u: Nat, +t: Dr.Tpl, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, m: W.Block.made(b, u, t, Dr.Ctx{o, d, ns}, lo, w)) -> K1.Yes(Te.is_at.fn(b, o, u)):
  match m:
    case (c, (_, (_, (_, (_, (e, _)))))):
      %Equal.sym(Fl.Block, b, Dr.Tpl.block(t, Nt.Home.fn(o, u), c), e) : K1.Yes(Fl.Block.is_at(_, Nt.Home.fn(o, u)))
      tpl.at(t, Nt.Home.fn(o, u), c)

# the blocks of the templates td have the numbers of these, and bs0 the ones below
def made.down(bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +bs0: List<&2, Fl.Block>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +lo: Nat, -w: Dr.World, +n: Nat, m: W.Blocks.made(bs, td, Dr.Ctx{o, d, ns}, lo, w), +g: K1.Yes(W.Todos.go_down(td, n, lo)), h: L.Down(bs0, o, lo)) ->
  L.Down(Te.append.of2(bs, bs0), o, n):
  match bs td:
    case Nil{} Nil{}:
      %Equal.sym(Nat, n, lo, K1.eq.nat(n, lo, g)) : L.Down(bs0, o, _)
      h
    case Con{+b, +bs2} Con{Dr.Todo{+v, +t}, +td2}:
      (a, r) = m
      %Equal.sym(Nat, n, 1n+v, K1.eq.nat(n, 1n+v, K1.and.l(Nat.is_eq(n, 1n+v), W.Todos.go_down(td2, v, lo), g))) : L.Down(Con{b, Te.append.of2(bs2, bs0)}, o, _)
      (made.at(b, v, t, o, d, ns, lo, w, a), made.down(bs2, td2, bs0, o, d, ns, lo, w, v, r, K1.and.r(Nat.is_eq(n, 1n+v), W.Todos.go_down(td2, v, lo), g), h))
    case Nil{} Con{_, _}:
      Empty.absurd(L.Down(bs0, o, n), m)
    case Con{_, _} Nil{}:
      Empty.absurd(L.Down(Te.append.of2(bs, bs0), o, n), m)

# The block of a template
# -----------------------

# the blocks bs have the block fn(o, u) of the template t
def Tpl.there(-bs: List<&2, Fl.Block>, -o: Nt.Home, -u: Nat, -t: Dr.Tpl) -> Data:
  Sigma<&2, &2, Fl.Code, c => {Te.find.fn(bs, o, u) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)} : Maybe<&2, Fl.Block>}>

def there.go(bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +bs0: List<&2, Fl.Block>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, +u: Nat, +t: Dr.Tpl, m: W.Blocks.made(bs, td, Dr.Ctx{o, d, ns}, lo, w), e: {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Tpl.there(Te.append.of2(bs, bs0), o, u, t):
  match bs td:
    case Nil{} Nil{}:
      K1.none.some(Dr.Tpl, Tpl.there(bs0, o, u, t), t, e)
    case Con{+b, +bs2} Con{Dr.Todo{+v, +t1}, +td2}:
      (+a, r) = m
      +t4 = Nt.Home.fn(o, v)
      -t2 = Te.append.of2(bs2, bs0)
      By.bool.of(Nat.is_eq(v, u), hit => @e2: {W.Todos.find.if(hit, t1, z => W.Todos.find(td2, u)) == Some{t} : Maybe<&2, Dr.Tpl>} -> Tpl.there(Con{b, t2}, o, u, t), +q => e2 => (%K1.eq.nat(v, u, q) : Tpl.there(Con{b, t2}, o, _, t); %K1.some.inj(Dr.Tpl, t1, t, e2) : Tpl.there(Con{b, t2}, o, v, _); {\{Tuple: +c2 => (-t3 = Dr.Tpl.block(t1, t4, c2); \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: _ => \{Tuple: e3 => _ => (c2, (%Equal.sym(Fl.Block, b, t3, e3) : {Fl.Block.find(Con{_, t2}, t4) == Some{t3} : Maybe<&2, Fl.Block>}; %Equal.sym(Bool, Fl.Block.is_at(t3, t4), True{}, tpl.at(t1, t4, c2)) : {Fl.Block.find.if(_, t3, u2 => Fl.Block.find(t2, t4)) == Some{t3} : Maybe<&2, Fl.Block>}; {==})); \{}}; \{}}; \{}}; \{}}; \{}}); \{}} : @m2: W.Block.made(b, v, t1, Dr.Ctx{o, d, ns}, lo, w) -> Tpl.there(Con{b, t2}, o, v, t1)}(a)), q => e2 => {\{Tuple: c => g => (c, (%Equal.sym(Bool, Te.is_at.fn(b, o, u), False{}, (%L.home.other(o, v, u, q) : {Te.is_at.fn(b, o, u) == _ : Bool}; P.at.name(b, t4, Nt.Home.fn(o, u), made.at(b, v, t1, o, d, ns, lo, w, a)))) : {Fl.Block.find.if(_, b, z2 => Fl.Block.find(t2, Nt.Home.fn(o, u))) == Some{Dr.Tpl.block(t, Nt.Home.fn(o, u), c)} : Maybe<&2, Fl.Block>}; g)); \{}} : @h2: Tpl.there(t2, o, u, t) -> Tpl.there(Con{b, t2}, o, u, t)}(there.go(bs2, td2, bs0, o, d, ns, lo, w, u, t, r, e2)))(e)
    case Nil{} Con{_, _}:
      Empty.absurd(Tpl.there(bs0, o, u, t), m)
    case Con{_, _} Nil{}:
      Empty.absurd(Tpl.there(Te.append.of2(bs, bs0), o, u, t), m)

# Where the jumps go
# ------------------

# what the last world says of the blocks bs, which came from the last one to the first one
def Known.blocks(-bs: List<&2, Fl.Block>, -td: List<&2, Dr.Todo>, -o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, -bs0: List<&2, Fl.Block>, -n: Nat) -> Data:
  K1.P2(O.Made.at(bs, td, w, Dr.Ctx{o, d, ns}, lo, bs0), L.Down(bs, o, n))

def eq.sym(+a: Nat, +b: Nat, h: K1.Yes(Nat.is_eq(a, b))) -> K1.Yes(Nat.is_eq(b, a)):
  %K1.eq.nat(a, b, h) : K1.Yes(Nat.is_eq(_, a))
  K1.eq.refl(a)

# the turned list has the block of each template too
def there.rev(+bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat, k: Known.blocks(bs, td, o, d, ns, lo, w, bs0, n), +u: Nat, +t: Dr.Tpl, e: {W.Todos.find(td, u) == Some{t} : Maybe<&2, Dr.Tpl>}) ->
  Tpl.there(Fa.Blocks.rev(bs, Nil{}), o, u, t):
  match k:
    case ((+new, (q, m)), g):
      {\{Tuple: c => e2 => (c, (%e2 : {Fl.Block.find(Fa.Blocks.rev(bs, Nil{}), Nt.Home.fn(o, u)) == _ : Maybe<&2, Fl.Block>}; L.rev.same(bs, o, n, Nt.Home.fn(o, u), g))); \{}} : @h2: Tpl.there(bs, o, u, t) -> Tpl.there(Fa.Blocks.rev(bs, Nil{}), o, u, t)}((%Equal.sym(List<&2, Fl.Block>, bs, Te.append.of2(new, bs0), q) : Tpl.there(_, o, u, t); there.go(new, td, bs0, o, d, ns, lo, w, u, t, m, e)))

def lands(-f: Nt.Fn, +as: List<&2, Fl.Atom>, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(ow, ds), -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat,
  +k: Known.blocks(bs, td, o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}, lo, w, bs0, n), h: J.Jump.to(f, as, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}}, td)) -> A.Lands(f, List.length(&2, Fl.Atom, as), Fa.Blocks.rev(bs, Nil{}), ds):
  match h:
    case (True{}, a):
      -t1 = Fa.Blocks.rev(bs, Nil{})
      (True{}, {\{Tuple: +u => (-t5 = Nt.Home.fn(o, u); \{Tuple: +t => \{Tuple: a2 => \{Tuple: b2 => c => (%Equal.sym(Nt.Fn, f, t5, a2) : K1.Yes(Fs.Block.takes(Fl.Block.find(t1, _), List.length(&2, Fl.Atom, as))); {\{Tuple: +c2 => e => (%Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(t1, t5), Some{Dr.Tpl.block(t, t5, c2)}, e) : K1.Yes(Fs.Block.takes(_, List.length(&2, Fl.Atom, as))); {\{Dr.Tpl: \{Fl.Way.run: _ => t2 => _ => h2 => eq.sym(List.length(&2, Fl.Atom, as), Dr.Tab.vals(t2), h2); \{Fl.Way.fun: _ => _ => _ => _ => h2 => K1.ff(K1.Yes(False{}), h2); \{Fl.Way.exp: _ => _ => _ => h2 => K1.ff(K1.Yes(False{}), h2); \{Fl.Way.frame: _ => _ => _ => h2 => K1.ff(K1.Yes(False{}), h2); \{}}}}}; \{}} : @t3: Dr.Tpl -> @h2: K1.Yes(Dr.Tpl.takes(t3, as)) -> K1.Yes(Fs.Block.takes(Some{Dr.Tpl.block(t3, t5, c2)}, List.length(&2, Fl.Atom, as)))}(t, c)); \{}} : @g2: Tpl.there(t1, o, u, t) -> K1.Yes(Fs.Block.takes(Fl.Block.find(t1, t5), List.length(&2, Fl.Atom, as)))}(there.rev(bs, td, o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}, lo, w, bs0, n, k, u, t, b2))); \{}}; \{}}; \{}}); \{}} : @h3: Sigma<&2, &2, Nat, u2 => Sigma<&2, &2, Dr.Tpl, t4 => K1.P3({f == Nt.Home.fn(o, u2) : Nt.Fn}, {W.Todos.find(td, u2) == Some{t4} : Maybe<&2, Dr.Tpl>}, K1.Yes(Dr.Tpl.takes(t4, as)))>> -> K1.Yes(Fs.Block.takes(Fl.Block.find(t1, f), List.length(&2, Fl.Atom, as)))}(a))
    case (False{}, (+j, (a, b))):
      +t6 = Nm.Trie.get(Fc.Info, j, A.Known.infos(ow, js, ds))
      (False{}, (True{}, (j, (a, A.part.takes(t6, D.Info.of(ds, j), List.length(&2, Fl.Atom, as), A.infos.ok(ow, js, ds, i, j), {\{Some: \{Fc.Info: ds2 => _ => _ => _ => _ => h4 => eq.sym(List.length(&2, Fl.Atom, as), List.length(&2, Bool, ds2), h4); \{}}; \{None: h4 => h4; \{}}} : @i2: Maybe<&2, Fc.Info> -> @h4: K1.Yes(Dr.Info.takes(i2, as)) -> K1.Yes(Pl.Info.takes(i2, List.length(&2, Fl.Atom, as)))}(t6, b))))))

def opt.code(c: Fl.Code, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(ow, ds), -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat,
  +k: Known.blocks(bs, td, o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}, lo, w, bs0, n), h: J.Code.to(c, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}}, td)) -> A.Code.land(c, Fa.Blocks.rev(bs, Nil{}), ds):
  match c:
    case Fl.Code.op{_, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.push{_, _, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.open{_, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.split{_, _, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.unpair{_, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.pair{_, _, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.data{_, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.rfl{_, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.norm{_, c2}:
      opt.code(c2, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
    case Fl.Code.mat{_, _, a, b}:
      (x, y) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.more{_, a, b}:
      (x, y) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.num{_, _, a, b}:
      (x, y) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.test{_, _, _, a, b}:
      (x, y) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.len{_, a, b}:
      (x, y) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.at{_, _, _, a, b}:
      (x, y) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.put{_, _, _, _, a, b}:
      (x, y) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))
    case Fl.Code.arm{_, _, _, a, l, b}:
      (x, (z, y)) = h
      (opt.code(a, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), (opt.code(l, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, z), opt.code(b, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y)))
    case Fl.Code.jump{f, +as}:
      lands(f, as, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, h)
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

def opt.blocks(cs: List<&2, Fl.Block>, +bs: List<&2, Fl.Block>, +td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(ow, ds), -lo: Nat, -w: Dr.World, +bs0: List<&2, Fl.Block>, +n: Nat,
  +k: Known.blocks(bs, td, o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}, lo, w, bs0, n), h: Blocks.to(cs, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}}, td)) -> A.Blocks.land(cs, Fa.Blocks.rev(bs, Nil{}), ds):
  match cs:
    case Nil{}:
      Unit{}
    case Con{Fl.Block{_, _, _, c}, rest}:
      (x, y) = h
      (opt.code(c, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, x), opt.blocks(rest, bs, td, o, d, ow, lp, js, ds, i, lo, w, bs0, n, k, y))

# First blocks
# ------------

# the first blocks of an object, those with a number below lo, and what the world says
def First.good(r: Dr.Blocks, -cx: Dr.Ctx, -t: Dr.Tpl, -lo: Nat, -o: Nt.Home) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      K1.P3(W.World.fits(Dr.World.plain(w, None{}), t, lo), L.Down(bs, o, lo), Blocks.to(bs, cx, W.World.todos(w)))
    case Dr.Blocks{None{}, _, _}:
      Unit

# the block fn(o, i) of the template t, after the blocks bs
def drive.first(r: Dr.Driven, +t: Dr.Tpl, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +i: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, -next: List<&2, Fl.Block> -> Dr.World -> Dr.Chooser -> Dr.Blocks, -t0: Dr.Tpl, +lo: Nat,
  g: J.Driven.good(r, Dr.Ctx{o, d, ns}, t, lo, Dr.World.plain(w, None{})), h: L.Down(bs, o, i), j: Blocks.to(bs, Dr.Ctx{o, d, ns}, W.World.todos(w)),
  k: @+bs2: List<&2, Fl.Block> -> @+w2: Dr.World -> @+h2: Dr.Chooser -> @f: W.World.fits(Dr.World.plain(w2, None{}), t0, lo) -> @h: L.Down(bs2, o, 1n+i) -> @j: Blocks.to(bs2, Dr.Ctx{o, d, ns}, W.World.todos(w2)) -> First.good(next(bs2, w2, h2), Dr.Ctx{o, d, ns}, t0, lo, o)) ->
  First.good(Dr.Driven.block(r, c => Dr.Tpl.block(t, Dr.Ctx.fn(Dr.Ctx{o, d, ns}, i), c), bs, next), Dr.Ctx{o, d, ns}, t0, lo, o):
  match r:
    case Dr.Driven{None{}, _, _}:
      Unit{}
    case Dr.Driven{Some{+c}, +w2, +h2}:
      match g:
        case (+f, (+q, c2)):
          k(Con{Dr.Tpl.block(t, Nt.Home.fn(o, i), c), bs}, w2, h2, O.good.any(w2, t, t0, lo, O.good.of(w2, t, lo, f)), (tpl.at(t, Nt.Home.fn(o, i), c), h),
            (tpl.to(t, Nt.Home.fn(o, i), c, Dr.Ctx{o, d, ns}, W.World.todos(w2), c2), blocks.more(bs, w, w2, lo, (O.plain.grows(w, w2, q), J.fits.down(w2, t, lo, f)), Dr.Ctx{o, d, ns}, j)))

# Calls
# -----

def news.vals(r: Nat, t: Dr.Tab, +so: Dr.Sort, +up: Maybe<&2, Nat>) -> {Dr.Tab.vals(Dr.Tab.news(r, t, so, up)) == Nat.add(r, Dr.Tab.vals(t)) : Nat}:
  match r t:
    case 0n _:
      {==}
    case 1n+(+p) Dr.Tab{+es, +m, +n}:
      %K1.add.succ(p, n) : {Dr.Tab.vals(Dr.Tab.news(p, Dr.Tab.new(t, Dr.Node.any{}, so, up), so, up)) == _ : Nat}
      news.vals(p, Dr.Tab.new(t, Dr.Node.any{}, so, up), so, up)

def guards.to(ts: List<&2, Nt.Num>, +i: Nat, +no: Fl.Code, -c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, +a: J.Code.to(no, cx, td), b: J.Code.to(c, cx, td)) -> J.Code.to(Dr.Guards.code(ts, i, no, c), cx, td):
  match ts:
    case Nil{}:
      b
    case Con{_, +rest}:
      (guards.to(rest, 1n+i, no, c, cx, td, a, b), a)

# the first block, if there is one, takes n values from a jump
def Entry.good(r: Dr.Blocks, -o: Nt.Home, -n: Nat) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, _, _}:
      K1.Yes(Fs.Block.takes(Fl.Block.find(bs, Nt.Home.fn(o, 0n)), n))
    case Dr.Blocks{None{}, _, _}:
      Unit

def entry.one(+f: Nt.Fn, +n: Nat, -c: Fl.Code, +m: Nat, e: {n == m : Nat}) -> K1.Yes(Fs.Block.takes(Fl.Block.find([Fl.Block{f, Fl.Way.run{}, n, c}], f), m)):
  %Equal.sym(Bool, Nt.Fn.is_eq(f, f), True{}, fn.refl(f)) : K1.Yes(Fs.Block.takes(Fl.Block.find.if(_, Fl.Block{f, Fl.Way.run{}, n, c}, u => None{}), m))
  %e : K1.Yes(Nat.is_eq(n, _))
  K1.eq.refl(n)

def entry.drive(r: Dr.Driven, -b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +m: Nat, e: {Dr.Tab.vals(t2) == m : Nat}) ->
  Entry.good(Dr.Driven.block(r, c => Dr.Tpl.block(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx.fn(Dr.Ctx{o, d, ns}, 0n), c), Nil{}, bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}), o, m):
  match r:
    case Dr.Driven{Some{c}, _, _}:
      entry.one(Nt.Home.fn(o, 0n), Dr.Tab.vals(t2), c, m, e)
    case Dr.Driven{None{}, _, _}:
      Unit{}

# the block that starts a def takes the arguments of its calls
def entry.vals(+ds: List<&2, Bool>) -> {Te.vals.args(ds) == List.length(&2, Bool, ds) : Nat}:
  %K1.add.zero(List.length(&2, Bool, ds)) : {Te.vals.args(ds) == _ : Nat}
  news.vals(List.length(&2, Bool, ds), Dr.Tab{Dr.Ix.tip{}, 0n, 0n}, Dr.Sort.any{}, None{})

# Loops
# -----

def kinds.vals(ks: Dr.Kinds(), t: Dr.Tab) -> {Dr.Tab.vals(Dr.Tab.kinds(ks, t)) == Nat.add(Te.length.of2(ks), Dr.Tab.vals(t)) : Nat}:
  match ks t:
    case Nil{} _:
      {==}
    case Con{+k, +rest} Dr.Tab{+es, +m, +n}:
      %K1.add.succ(Te.length.of2(rest), n) : {Dr.Tab.vals(Dr.Tab.kinds(rest, Dr.Tab.new(t, Dr.Node.any{}, Dr.Kind.sort(k), None{}))) == _ : Nat}
      kinds.vals(rest, Dr.Tab.new(t, Dr.Node.any{}, Dr.Kind.sort(k), None{}))

def kinds.to(ks: Dr.Kinds(), +i: Nat, +no: Fl.Code, -c: Fl.Code, -cx: Dr.Ctx, -td: List<&2, Dr.Todo>, +a: J.Code.to(no, cx, td), b: J.Code.to(c, cx, td)) -> J.Code.to(Dr.Kinds.code(ks, i, no, c), cx, td):
  match ks:
    case Nil{}:
      b
    case Con{Some{_}, +rest}:
      (kinds.to(rest, 1n+i, no, c, cx, td, a, b), a)
    case Con{None{}, +rest}:
      kinds.to(rest, 1n+i, no, c, cx, td, a, b)

def takes.vals(-b: Dr.Body, +t2: Dr.Tab, -sl: Bool, +n: Nat, e: {Dr.Tab.vals(t2) == n : Nat}) -> K1.Yes(Dr.Tpl.takes(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Levels.of(n, 0n))):
  -t1 = List.length(&2, Fl.Atom, Dr.Levels.of(n, 0n))
  %Equal.sym(Nat, Dr.Tab.vals(t2), n, e) : K1.Yes(Nat.is_eq(t1, _))
  %Equal.sym(Nat, t1, n, J.levels.length(n, 0n)) : K1.Yes(Nat.is_eq(_, n))
  K1.eq.refl(n)

# the world before the blocks of a def, which counts from lo on
def world.fits(+lo: Nat, -z: Nat, -t: Dr.Tpl) -> W.World.fits(Dr.Def.world(lo, z), t, lo):
  (K1.eq.refl(lo), (Unit{}, Unit{}))

def tpl.first(+t: Dr.Tpl, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +z: Nat, +h: Dr.Chooser, -t0: Dr.Tpl) -> First.good(Dr.Tpl.first(t, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  drive.first(Dr.Tpl.drive(t, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), t, o, d, ns, 0n, Nil{}, Dr.Def.world(1n, z), bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}, t0, 1n,
    drive.good(t, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h, 1n, world.fits(1n, z, t)), Unit{}, Unit{}, bs2 => w2 => h2 => f => g => j => (f, (g, j)))

# the first block of the calls of a def
def worker.good(i: Fc.Info, +b: Dr.Body, +t2: Dr.Tab, +sl: Bool, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +z: Nat, +h: Dr.Chooser, +t0: Dr.Tpl) -> First.good(Dr.Worker.run(i, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{+ts, +c}}, _}:
      +t1: Dr.Tpl = Dr.Tpl{Fl.Way.run{}, b, t2, sl}
      {\{Dr.Placed: +u => +w => \{Tuple: f => \{Tuple: _ => e => (O.good.of(w, t0, 1n, f), ((fn.refl(Nt.Home.fn(o, 0n)), Unit{}), (guards.to(ts, 0n, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(Dr.Tab.vals(t2), 0n)}, Dr.Does.code(c, Dr.Tab.vals(t2)), Dr.Ctx{o, d, ns}, W.World.todos(w), (True{}, (u, (t1, ({==}, (e, (%Equal.sym(Nat, List.length(&2, Fl.Atom, Dr.Levels.of(Dr.Tab.vals(t2), 0n)), Dr.Tab.vals(t2), J.levels.length(Dr.Tab.vals(t2), 0n)) : K1.Yes(Nat.is_eq(_, Dr.Tab.vals(t2))); K1.eq.refl(Dr.Tab.vals(t2)))))))), {\{Fc.Does.prim: _ => Unit{}; \{Fc.Does.rel: _ => _ => _ => Unit{}; \{Fc.Does.cmp: Unit{}; \{Fc.Does.zero: Unit{}; \{Fc.Does.max: Unit{}; \{Fc.Does.min: Unit{}; \{Fc.Does.divmod: Unit{}; \{}}}}}}}} : @c2: Fc.Does -> J.Code.to(Dr.Does.code(c2, Dr.Tab.vals(t2)), Dr.Ctx{o, d, ns}, W.World.todos(w))}(c)), Unit{}))); \{}}; \{}}; \{}} : @r2: Dr.Placed -> @p2: F.Placed.fits(r2, t1, t0, 1n, Dr.Def.world(1n, z)) -> First.good(Dr.Arith.worker(r2, ts, c, Dr.Ctx{o, d, ns}, Dr.Tab.vals(t2), h), Dr.Ctx{o, d, ns}, t0, 1n, o)}(Dr.World.place(Dr.Def.world(1n, z), t1), F.place.go(Dr.Def.world(1n, z), t1, t0, 1n, world.fits(1n, z, t0)))
    case Fc.Info{_, _, _, Some{Fc.Arith.word{_}}, _}:
      tpl.first(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)
    case Fc.Info{_, _, _, Some{Fc.Arith.nat{}}, _}:
      tpl.first(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)
    case Fc.Info{_, _, _, Some{Fc.Arith.form{_}}, _}:
      tpl.first(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)
    case Fc.Info{_, _, _, None{}, _}:
      tpl.first(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, o, d, ns, z, h, t0)

def worker.entry(i: Fc.Info, +b: Dr.Body, +t2: Dr.Tab, +sl: Bool, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +w: Dr.World, +h: Dr.Chooser, +m: Nat, e: {Dr.Tab.vals(t2) == m : Nat}) -> Entry.good(Dr.Worker.run(i, Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), o, m):
  match i:
    case Fc.Info{_, _, _, Some{Fc.Arith{+ts, +c}}, _}:
      {\{Dr.Placed: u => _ => entry.one(Nt.Home.fn(o, 0n), Dr.Tab.vals(t2), Dr.Guards.code(ts, 0n, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(Dr.Tab.vals(t2), 0n)}, Dr.Does.code(c, Dr.Tab.vals(t2))), m, e); \{}} : @r2: Dr.Placed -> Entry.good(Dr.Arith.worker(r2, ts, c, Dr.Ctx{o, d, ns}, Dr.Tab.vals(t2), h), o, m)}(Dr.World.place(w, Dr.Tpl{Fl.Way.run{}, b, t2, sl}))
    case Fc.Info{_, _, _, Some{Fc.Arith.word{_}}, _}:
      entry.drive(Dr.Tpl.drive(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)
    case Fc.Info{_, _, _, Some{Fc.Arith.nat{}}, _}:
      entry.drive(Dr.Tpl.drive(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)
    case Fc.Info{_, _, _, Some{Fc.Arith.form{_}}, _}:
      entry.drive(Dr.Tpl.drive(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)
    case Fc.Info{_, _, _, None{}, _}:
      entry.drive(Dr.Tpl.drive(Dr.Tpl{Fl.Way.run{}, b, t2, sl}, Dr.Ctx{o, d, ns}, w, h), b, t2, sl, o, d, ns, m, e)

# the first block of a loop
def loop.good(+k: List<&2, Word(8n)>, +as: List<&2, Bool>, +ks: Dr.Kinds(), +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +z: Nat, -h: Dr.Chooser, +t0: Dr.Tpl, +e: {Te.length.of2(ks) == List.length(&2, Bool, as) : Nat}) ->
  First.good(Dr.Loop.first(k, as, ks, Dr.Ctx{o, d, ns}, Dr.Def.world(1n, z), h), Dr.Ctx{o, d, ns}, t0, 1n, o):
  -t3: Dr.Ctx = Dr.Ctx{o, d, ns}
  +t2 = Dr.Loop.plain(k, as)
  +t1 = Dr.Loop.tpl(k, as, ks)
  {\{Dr.Placed: +u => +w => \{Tuple: f => \{Tuple: _ => e0 => (+eu = {e0 : {W.find.todos(w, u) == Some{t1} : Maybe<&2, Dr.Tpl>}}; {\{Dr.Placed: +v => +w2 => \{Tuple: +f2 => \{Tuple: g => ev => (+n = List.length(&2, Bool, as); +e2 = {G.find.more(w, w2, 1n, u, t1, g, O.good.down(w2, t0, 1n, O.good.of(w2, t0, 1n, f2)), eu) : {W.find.todos(w2, u) == Some{t1} : Maybe<&2, Dr.Tpl>}}; (O.good.of(w2, t0, 1n, f2), ((fn.refl(Nt.Home.fn(o, 0n)), Unit{}), (kinds.to(ks, 0n, Fl.Code.jump{Nt.Home.fn(o, v), Dr.Levels.of(n, 0n)}, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(n, 0n)}, t3, W.World.todos(w2), (True{}, (v, (t2, ({==}, (ev, takes.vals(Dr.Body.args{k, Dr.Args.zip(as, Dr.Sym.nams(n, 0n))}, Dr.Tab.args(n), True{}, n, entry.vals(as))))))), (True{}, (u, (t1, ({==}, (e2, takes.vals(Dr.Body.args{k, Dr.Args.zip(as, Dr.Sym.nams(List.length(&2, Bool, as), 0n))}, Te.kinds.Tab(ks), False{}, n, (%e : {Dr.Tab.vals(Te.kinds.Tab(ks)) == _ : Nat}; %K1.add.zero(Te.length.of2(ks)) : {Dr.Tab.vals(Te.kinds.Tab(ks)) == _ : Nat}; kinds.vals(ks, Dr.Tab{Dr.Ix.tip{}, 0n, 0n}))))))))), Unit{})))); \{}}; \{}}; \{}} : @r22: Dr.Placed -> @p2: F.Placed.fits(r22, t2, t0, 1n, w) -> First.good(Dr.Loop.block(r22, u, ks, t3, List.length(&2, Bool, as), h), t3, t0, 1n, o)}(Dr.World.place(w, t2), F.place.go(w, t2, t0, 1n, f))); \{}}; \{}}; \{}} : @r12: Dr.Placed -> @p3: F.Placed.fits(r12, t1, t0, 1n, Dr.Def.world(1n, z)) -> First.good(Dr.Loop.placed(r12, t2, ks, t3, List.length(&2, Bool, as), h), t3, t0, 1n, o)}(Dr.World.place(Dr.Def.world(1n, z), t1), F.place.go(Dr.Def.world(1n, z), t1, t0, 1n, world.fits(1n, z, t0)))

def loop.takes(r1: Dr.Placed, +t: Dr.Tpl, +ks: Dr.Kinds(), +n: Nat, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, -h: Dr.Chooser) -> Entry.good(Dr.Loop.placed(r1, t, ks, Dr.Ctx{o, d, ns}, n, h), o, n):
  match r1:
    case Dr.Placed{+u, +w}:
      {\{Dr.Placed: v => _ => entry.one(Nt.Home.fn(o, 0n), n, Dr.Kinds.code(ks, 0n, Fl.Code.jump{Nt.Home.fn(o, v), Dr.Levels.of(n, 0n)}, Fl.Code.jump{Nt.Home.fn(o, u), Dr.Levels.of(n, 0n)}), n, {==}); \{}} : @r22: Dr.Placed -> Entry.good(Dr.Loop.block(r22, u, ks, Dr.Ctx{o, d, ns}, n, h), o, n)}(Dr.World.place(w, t))

def fits.length(as: List<&2, Bool>, +ks: Dr.Kinds(), e: K1.Yes(Dr.Loop.fits(Some{ks}, as))) -> {Te.length.of2(ks) == List.length(&2, Bool, as) : Nat}:
  match as:
    case Con{_, +r}:
      K1.eq.nat(Te.length.of2(ks), 1n+List.length(&2, Bool, r), e)
    case Nil{}:
      K1.ff({Te.length.of2(ks) == 0n : Nat}, e)

# Objects
# -------

# the blocks cs are a good object of the home o: they have the names of their places, and
# their jumps go where they may
def Object.good(-cs: List<&2, Fl.Block>, -o: Nt.Home, -ds: List<&2, Bk.Def>) -> Data:
  K1.P2(K1.Yes(Fs.Blocks.are_of(cs, o, 0n)), A.Blocks.land(cs, cs, ds))

# Select can write the blocks cs
def Object.fit(-cs: List<&2, Fl.Block>) -> Data:
  K1.Yes(Pl.Blocks.fit(cs, Fs.Room.most()))

def rev.land(bs: List<&2, Fl.Block>, r: List<&2, Fl.Block>, -cs: List<&2, Fl.Block>, -ds: List<&2, Bk.Def>, h: A.Blocks.land(bs, cs, ds), g: A.Blocks.land(r, cs, ds)) -> A.Blocks.land(Fa.Blocks.rev(bs, r), cs, ds):
  match bs:
    case Nil{}:
      g
    case Con{Fl.Block{f, w, n, c}, rest}:
      (a, b) = h
      rev.land(rest, Con{Fl.Block{f, w, n, c}, r}, cs, ds, b, (a, g))

def rev.fit(bs: List<&2, Fl.Block>, +r: List<&2, Fl.Block>, +h: K1.Yes(Dr.Blocks.fit(bs)), g: K1.Yes(Pl.Blocks.fit(r, Fs.Room.most()))) -> K1.Yes(Pl.Blocks.fit(Fa.Blocks.rev(bs, r), Fs.Room.most())):
  match bs:
    case Nil{}:
      g
    case Con{+b, +rest}:
      rev.fit(rest, Con{b, r}, K1.and.r(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h),
        K1.and.i(Te2.fits.most(b), Pl.Blocks.fit(r, Fs.Room.most()), Fs.a_block_fits_in_more(b, Dr.Room.limit(), Fs.Room.most(), K1.and.l(Fl.Block.fits(b, Dr.Room.limit()), Dr.Blocks.fit(rest), h), {==}), g))

# the rounds after the first blocks r
def rounds.good(n: Nat, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ow: Maybe<&2, A.Own>, +lp: Dr.Loop, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +i: A.Own.is(ow, ds), +lo: Nat, +t0: Dr.Tpl, a: First.good(r, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}}, t0, lo, o), k: Object.good(flat(Unit{}), o, ds)) ->
  Object.good(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(n, Dr.Ctx{o, d, Dr.Infos{A.Known.infos(ow, js, ds), lp}}, lo, r), flat)), o, ds):
  match n r:
    case _ Dr.Blocks{None{}, _, _}:
      k
    case 0n Dr.Blocks{Some{_}, _, _}:
      k
    case 1n+(+p) Dr.Blocks{Some{+bs0}, +w0, +h0}:
      match a:
        case (f, (+h, j)):
          +t1: Dr.Infos = Dr.Infos{A.Known.infos(ow, js, ds), lp}
          +t4: Dr.Ctx = Dr.Ctx{o, d, t1}
          {\{Dr.Blocks: \{Some: +bs => +w => (+t6 = W.World.todos(w); \{Dr.Chooser: _ => lg => a3 => {\{False: a2 => k; \{True: \{Tuple: +f2 => (+t5 = O.good.down(w, t0, lo, f2); \{Tuple: g => \{Tuple: +new => (+t2 = Te.append.of2(new, bs0); \{Tuple: q => +m => (+t3 = made.down(new, t6, bs0, o, d, t1, lo, w, Dr.World.count(w), m, t5, h); (%Equal.sym(List<&2, Fl.Block>, bs, t2, q) : Object.good(Fa.Blocks.rev(_, Nil{}), o, ds); (L.rev.names(t2, Nil{}, o, Dr.World.count(w), t3, {==}), rev.land(t2, Nil{}, Fa.Blocks.rev(t2, Nil{}), ds, opt.blocks(t2, t2, t6, o, d, ow, lp, js, ds, i, lo, w, bs0, Dr.World.count(w), ((new, ({==}, m)), t3), all.to(new, t6, bs0, t4, lo, w, t5, m, blocks.more(bs0, w0, w, lo, (g, t5), t4, j))), Unit{})))); \{}}); \{}}; \{}}); \{}}; \{}}} : @fit2: Bool -> @a2: K1.P3(O.Good(w, t0, lo), W.World.grows(w0, w), O.Made.at(bs, t6, w, t4, lo, bs0)) -> Object.good(Bp.Opt.blocks(Dr.Opt.if(fit2, bs, lg, flat)), o, ds)}(Dr.Blocks.fit(bs), a3); \{}}); \{None: _ => _ => a3 => k; \{}}}; \{}} : @r2: Dr.Blocks -> @a3: O.All.fits(r2, t4, lo, t0, w0, bs0) -> Object.good(Bp.Opt.blocks(Dr.Blocks.opt(r2, flat)), o, ds)}(Dr.Rounds.run(1n+p, t4, lo, r), O.rounds.all(1n+p, t4, lo, bs0, w0, h0, t0, f))

def opt.fit(r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, k: Object.fit(flat(Unit{}))) -> Object.fit(Bp.Opt.blocks(Dr.Blocks.opt(r, flat))):
  match r:
    case Dr.Blocks{Some{+bs}, _, Dr.Chooser{_, lg}}:
      By.bool.of(Dr.Blocks.fit(bs), fit => Object.fit(Bp.Opt.blocks(Dr.Opt.if(fit, bs, lg, flat))), e => rev.fit(bs, Nil{}, e, {==}), e => k)
    case Dr.Blocks{None{}, _, _}:
      k

# what the optimizer does when it may put defs in place of calls
def call.eq(+p: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def) -> {Dr.Call.opt(1n+p, ns, i, d) == Te.opt.calls(d, i, ns, p) : Dr.Opt}:
  {==}

def value.eq(+p: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def) -> {Dr.Value.opt(1n+p, ns, i, d) == Dr.Blocks.opt(Te.values.Ctx(d, i, ns, p), u => Te.value.ds(i, d)) : Dr.Opt}:
  {==}

def call.fit(n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Object.fit(Te.call.defs(ns, i, d))) -> Object.fit(Bp.Opt.blocks(Dr.Call.opt(n, ns, i, d))):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, ns, i, d), Te.opt.calls(d, i, ns, p), call.eq(p, ns, i, d)) : Object.fit(Bp.Opt.blocks(_))
      opt.fit(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, Te.of.size(p, d), Dr.Acts.of(Fc.Def.size(d))), u => Te.call.defs(ns, i, d), k)

def value.fit(n: Nat, +ns: Dr.Infos, +i: Fc.Info, +d: Cd.Def, k: Object.fit(Te.value.ds(i, d))) -> Object.fit(Bp.Opt.blocks(Dr.Value.opt(n, ns, i, d))):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, ns, i, d), Dr.Blocks.opt(Te.values.Ctx(d, i, ns, p), u => Te.value.ds(i, d)), value.eq(p, ns, i, d)) : Object.fit(Bp.Opt.blocks(_))
      opt.fit(Te.values.Ctx(d, i, ns, p), u => Te.value.ds(i, d), k)

# The first block of the calls
# ----------------------------

def eq.more(v: Nat, u: Nat, h: Ki.Le(1n+u, v)) -> K1.No(Nat.is_eq(v, u)):
  match v u:
    case 0n 0n:
      K1.ff(K1.No(True{}), h)
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+(+p) 1n+(+q):
      eq.more(p, q, h)

# the blocks of the rounds have the numbers from lo on, so they are not the block u
def made.none(bs: List<&2, Fl.Block>, td: List<&2, Dr.Todo>, +o: Nt.Home, -d: Cd.Def, -ns: Dr.Infos, +lo: Nat, -w: Dr.World, +n: Nat, +u: Nat, m: W.Blocks.made(bs, td, Dr.Ctx{o, d, ns}, lo, w), +g: K1.Yes(W.Todos.go_down(td, n, lo)), +l: Ki.Le(1n+u, lo)) ->
  {Te.find.fn(bs, o, u) == None{} : Maybe<&2, Fl.Block>}:
  match bs td:
    case Nil{} _:
      {==}
    case Con{+b, +bs2} Con{Dr.Todo{+v, +t}, +td2}:
      (a, r) = m
      +t1 = K1.and.r(Nat.is_eq(n, 1n+v), W.Todos.go_down(td2, v, lo), g)
      P.none.if(Te.is_at.fn(b, o, u), b, Te.find.fn(bs2, o, u),
        (%L.home.other(o, v, u, eq.more(v, u, K1.le.trans(1n+u, lo, v, l, O.down.le(td2, v, lo, t1)))) : {Te.is_at.fn(b, o, u) == _ : Bool}; P.at.name(b, Nt.Home.fn(o, v), Nt.Home.fn(o, u), made.at(b, v, t, o, d, ns, lo, w, a))),
        made.none(bs2, td2, o, d, ns, lo, w, v, u, r, t1, l))
    case Con{_, _} Nil{}:
      Empty.absurd({Te.find.fn(bs, o, u) == None{} : Maybe<&2, Fl.Block>}, m)

# the block f of the object cs takes n values from a jump
def Takes(-cs: List<&2, Fl.Block>, -f: Nt.Fn, -n: Nat) -> Data:
  K1.Yes(Fs.Block.takes(Fl.Block.find(cs, f), n))

def rounds.entry(m: Nat, r: Dr.Blocks, -flat: Unit -> List<&2, Fl.Block>, +o: Nt.Home, +d: Cd.Def, +ns: Dr.Infos, +t0: Dr.Tpl, a: First.good(r, Dr.Ctx{o, d, ns}, t0, 1n, o), -n: Nat, e: Entry.good(r, o, n), k: Takes(flat(Unit{}), Nt.Home.fn(o, 0n), n)) ->
  Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(m, Dr.Ctx{o, d, ns}, 1n, r), flat)), Nt.Home.fn(o, 0n), n):
  match m r:
    case _ Dr.Blocks{None{}, _, _}:
      k
    case 0n Dr.Blocks{Some{_}, _, _}:
      k
    case 1n+(+p) Dr.Blocks{Some{+bs0}, +w0, +h0}:
      match a:
        case (f, (h, _)):
          +t1 = Nt.Home.fn(o, 0n)
          {\{Dr.Blocks: \{Some: +bs => +w => \{Dr.Chooser: _ => lg => a3 => {\{False: a2 => k; \{True: \{Tuple: +f2 => \{Tuple: _ => \{Tuple: +new => (+t2 = Te.append.of2(new, bs0); \{Tuple: q => +m2 => (%Equal.sym(List<&2, Fl.Block>, bs, t2, q) : Takes(Fa.Blocks.rev(_, Nil{}), t1, n); %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(Fa.Blocks.rev(t2, Nil{}), t1), Fl.Block.find(t2, t1), L.rev.same(t2, o, Dr.World.count(w), t1, made.down(new, W.World.todos(w), bs0, o, d, ns, 1n, w, Dr.World.count(w), m2, O.good.down(w, t0, 1n, f2), h))) : K1.Yes(Fs.Block.takes(_, n)); %Equal.sym(Maybe<&2, Fl.Block>, Fl.Block.find(t2, t1), Fl.Block.find(bs0, t1), P.find.skip(new, bs0, t1, made.none(new, W.World.todos(w), o, d, ns, 1n, w, Dr.World.count(w), 0n, m2, O.good.down(w, t0, 1n, f2), {==}))) : K1.Yes(Fs.Block.takes(_, n)); e); \{}}); \{}}; \{}}; \{}}; \{}}} : @fit2: Bool -> @a2: K1.P3(O.Good(w, t0, 1n), W.World.grows(w0, w), O.Made.at(bs, W.World.todos(w), w, Dr.Ctx{o, d, ns}, 1n, bs0)) -> Takes(Bp.Opt.blocks(Dr.Opt.if(fit2, bs, lg, flat)), t1, n)}(Dr.Blocks.fit(bs), a3); \{}}; \{None: _ => _ => a3 => k; \{}}}; \{}} : @r2: Dr.Blocks -> @a3: O.All.fits(r2, Dr.Ctx{o, d, ns}, 1n, t0, w0, bs0) -> Takes(Bp.Opt.blocks(Dr.Blocks.opt(r2, flat)), t1, n)}(Dr.Rounds.run(1n+p, Dr.Ctx{o, d, ns}, 1n, r), O.rounds.all(1n+p, Dr.Ctx{o, d, ns}, 1n, bs0, w0, h0, t0, f))

# The calls of a def
# ------------------

# what the optimizer knows of the def d itself, and of the names js; l: of d as a loop
def Call.infos(+d: Cd.Def, i: Fc.Info, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, l: Dr.Loop) -> Dr.Infos:
  Dr.Infos{A.Known.infos(Some{A.Own{Cd.Def.name(d), i}}, js, ds), l}

# the state of the names before the first block of the calls
def Call.body(+d: Cd.Def, +i: Fc.Info) -> Dr.Body:
  Dr.Body.go{Dr.Def.code(d), [Dr.Args.zip(Dr.Info.ds(i), Dr.Sym.nams(Te.length.of3(i), 0n))], Nil{}, Te.length.of3(i)}

def calls.plain(+or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, -flat: Unit -> List<&2, Fl.Block>, +e: {D.Info.of(ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(flat(Unit{}), Dr.Def.home(d), ds)) ->
  Object.good(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(Dr.Drive.depth(z), Dr.Ctx{Dr.Def.home(d), d, Call.infos(d, i, js, ds, l)}, 1n, Dr.Worker.run(i, Te.entry.ds(i, d), Dr.Ctx{Dr.Def.home(d), d, Call.infos(d, i, js, ds, l)}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}})), flat)), Dr.Def.home(d), ds):
  rounds.good(Dr.Drive.depth(z), Dr.Worker.run(i, Te.entry.ds(i, d), Dr.Ctx{Dr.Def.home(d), d, Call.infos(d, i, js, ds, l)}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), flat, Dr.Def.home(d), d, Some{A.Own{Cd.Def.name(d), i}}, l, js, ds, e, 1n,
    Te.entry.ds(i, d), worker.good(i, Call.body(d, i), Dr.Tab.args(Te.length.of3(i)), False{}, Dr.Def.home(d), d, Call.infos(d, i, js, ds, l), z, Dr.Chooser{or, Nil{}}, Te.entry.ds(i, d)), k)

def entry.plain(+or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, +ns: Dr.Infos, -flat: Unit -> List<&2, Fl.Block>, k: Takes(flat(Unit{}), Nt.Home.fn(Dr.Def.home(d), 0n), Te.length.of3(i))) ->
  Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Rounds.run(Dr.Drive.depth(z), Dr.Ctx{Dr.Def.home(d), d, ns}, 1n, Dr.Worker.run(i, Te.entry.ds(i, d), Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}})), flat)), Nt.Home.fn(Dr.Def.home(d), 0n), Te.length.of3(i)):
  rounds.entry(Dr.Drive.depth(z), Dr.Worker.run(i, Te.entry.ds(i, d), Dr.Ctx{Dr.Def.home(d), d, ns}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), flat, Dr.Def.home(d), d, ns, Te.entry.ds(i, d),
    worker.good(i, Call.body(d, i), Dr.Tab.args(Te.length.of3(i)), False{}, Dr.Def.home(d), d, ns, z, Dr.Chooser{or, Nil{}}, Te.entry.ds(i, d)), Te.length.of3(i),
    worker.entry(i, Call.body(d, i), Dr.Tab.args(Te.length.of3(i)), False{}, Dr.Def.home(d), d, ns, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}, Te.length.of3(i), entry.vals(Dr.Info.ds(i))), k)

def calls.entry(+or: Dr.Oracle, +z: Nat, +i: Fc.Info, +d: Cd.Def, ns: Dr.Infos, -flat: Unit -> List<&2, Fl.Block>, k: Takes(flat(Unit{}), Nt.Home.fn(Dr.Def.home(d), 0n), Te.length.of3(i))) ->
  Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{Dr.Def.home(d), d, ns}, or, z), flat)), Nt.Home.fn(Dr.Def.home(d), 0n), Te.length.of3(i)):
  match ns:
    case Dr.Infos{+t, +l}:
      +t1 = Dr.Def.home(d)
      +ks = Dr.Loop.find(d, i, Dr.Ctx{t1, d, ns})
      {\{True: \{Some: +ms => q2 => (+t2: Dr.Infos = Dr.Infos{t, Dr.Loop.at{ms}}; rounds.entry(Dr.Drive.depth(z), Dr.Loop.first(Cd.Def.name(d), Dr.Info.ds(i), ms, Dr.Ctx{t1, d, t2}, Dr.Def.world(1n, z), Dr.Chooser{or, Nil{}}), flat, t1, d, t2, Te.entry.ds(i, d), loop.good(Cd.Def.name(d), Dr.Info.ds(i), ms, t1, d, t2, z, Dr.Chooser{or, Nil{}}, Te.entry.ds(i, d), fits.length(Dr.Info.ds(i), ms, q2)), Te.length.of3(i), loop.takes(Dr.World.place(Dr.Def.world(1n, z), Dr.Loop.tpl(Cd.Def.name(d), Dr.Info.ds(i), ms)), Dr.Loop.plain(Cd.Def.name(d), Dr.Info.ds(i)), ms, Te.length.of3(i), t1, d, t2, Dr.Chooser{or, Nil{}}), k)); \{None: q2 => entry.plain(or, z, i, d, Dr.Infos{t, l}, flat, k); \{}}}; \{False: _ => q2 => entry.plain(or, z, i, d, Dr.Infos{t, l}, flat, k); \{}}} : @fits2: Bool -> @ks2: Maybe<&2, Dr.Kinds()> -> @q2: {Dr.Loop.fits(ks2, Dr.Info.ds(i)) == fits2 : Bool} -> Takes(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(fits2, ks2, d, i, Dr.Ctx{t1, d, Dr.Infos{t, l}}, or, z), flat)), Nt.Home.fn(t1, 0n), Te.length.of3(i))}(Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, {==})

def call.good(n: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, +e: {D.Info.of(ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(Fa.Def.call(Dr.Infos.defs(Call.infos(d, i, js, ds, l)), Dr.Info.ds(i), d), Dr.Def.home(d), ds)) ->
  Object.good(Bp.Opt.blocks(Dr.Call.opt(n, Call.infos(d, i, js, ds, l), i, d)), Dr.Def.home(d), ds):
  match n:
    case 0n:
      k
    case 1n+(+p):
      +t4 = Te.of.size(p, d)
      +t3 = Dr.Def.home(d)
      +t2 = Call.infos(d, i, js, ds, l)
      -t1 = Fa.Def.call(Dr.Infos.defs(t2), Dr.Info.ds(i), d)
      %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, t2, i, d), Dr.Blocks.opt(Dr.Def.calls(d, i, Dr.Ctx{t3, d, t2}, t4, Dr.Acts.of(Fc.Def.size(d))), u => t1),
        call.eq(p, t2, i, d)) : Object.good(Bp.Opt.blocks(_), t3, ds)
      (+ks = Dr.Loop.find(d, i, Dr.Ctx{t3, d, t2}); {\{True: \{Some: +ms => q2 => (+t5 = Call.infos(d, i, js, ds, Dr.Loop.at{ms}); rounds.good(Dr.Drive.depth(Dr.Acts.of(Fc.Def.size(d))), Dr.Loop.first(Cd.Def.name(d), Dr.Info.ds(i), ms, Dr.Ctx{t3, d, t5}, Dr.Def.world(1n, Dr.Acts.of(Fc.Def.size(d))), Dr.Chooser{t4, Nil{}}), u => t1, t3, d, Some{A.Own{Cd.Def.name(d), i}}, Dr.Loop.at{ms}, js, ds, e, 1n, Te.entry.ds(i, d), loop.good(Cd.Def.name(d), Dr.Info.ds(i), ms, t3, d, t5, Dr.Acts.of(Fc.Def.size(d)), Dr.Chooser{t4, Nil{}}, Te.entry.ds(i, d), fits.length(Dr.Info.ds(i), ms, q2)), k)); \{None: q2 => calls.plain(t4, Dr.Acts.of(Fc.Def.size(d)), i, d, js, ds, l, u => t1, e, k); \{}}}; \{False: _ => q2 => calls.plain(t4, Dr.Acts.of(Fc.Def.size(d)), i, d, js, ds, l, u => t1, e, k); \{}}} : @fits2: Bool -> @ks2: Maybe<&2, Dr.Kinds()> -> @q2: {Dr.Loop.fits(ks2, Dr.Info.ds(i)) == fits2 : Bool} -> Object.good(Bp.Opt.blocks(Dr.Blocks.opt(Dr.Loop.calls(fits2, ks2, d, i, Dr.Ctx{t3, d, t2}, t4, Dr.Acts.of(Fc.Def.size(d))), u => t1)), t3, ds)}(Dr.Loop.fits(ks, Dr.Info.ds(i)), ks, {==}))

def call.entry(n: Nat, +i: Fc.Info, +d: Cd.Def, +ns: Dr.Infos, k: Takes(Te.call.defs(ns, i, d), Nt.Home.fn(Dr.Def.home(d), 0n), Te.length.of3(i))) ->
  Takes(Bp.Opt.blocks(Dr.Call.opt(n, ns, i, d)), Nt.Home.fn(Dr.Def.home(d), 0n), Te.length.of3(i)):
  match n:
    case 0n:
      k
    case 1n+(+p):
      %Equal.sym(Dr.Opt, Dr.Call.opt(1n+p, ns, i, d), Te.opt.calls(d, i, ns, p), call.eq(p, ns, i, d)) : Takes(Bp.Opt.blocks(_), Nt.Home.fn(Dr.Def.home(d), 0n), Te.length.of3(i))
      calls.entry(Te.of.size(p, d), Dr.Acts.of(Fc.Def.size(d)), i, d, ns, u => Te.call.defs(ns, i, d), k)

# The value of a def
# ------------------

def levels.length(n: Nat, +i: Nat) -> {List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, Fa.Atoms.levels(n, i), [Fl.Atom.loc{0n}])) == 1n+n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %levels.length(p, 1n+i) : {1n+List.length(&2, Fl.Atom, List.append(&2, Fl.Atom, Fa.Atoms.levels(p, 1n+i), [Fl.Atom.loc{0n}])) == 1n+_ : Nat}
      {==}

# the functions that the def k is with its first arguments, from the first i ones on
def vals.good(xs: List<&2, Bool>, +i: Nat, +k: List<&2, Word(8n)>, +all: List<&2, Bool>, +d: Cd.Def, +ns: Dr.Infos, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +t0: Dr.Tpl, +lo: Nat, +j: Fc.Info, +e: {Nat.add(List.length(&2, Bool, xs), i) == lo : Nat},
  +a: {Dr.Ctx.info(Dr.Ctx{Te.def.value(k), d, ns}, k) == Some{j} : Maybe<&2, Fc.Info>}, +b: {Te.length.of3(j) == lo : Nat}, +f: W.World.fits(Dr.World.plain(w, None{}), t0, lo), g: L.Down(bs, Te.def.value(k), i),
  c: Blocks.to(bs, Dr.Ctx{Te.def.value(k), d, ns}, W.World.todos(w))) -> First.good(Dr.Vals.run(xs, i, k, all, Dr.Ctx{Te.def.value(k), d, ns}, bs, w, h), Dr.Ctx{Te.def.value(k), d, ns}, t0, lo, Te.def.value(k)):
  match xs:
    case Nil{}:
      Unit{}
    case Con{+x, Nil{}}:
      -t1 = Dr.Ctx.info(Dr.Ctx{Te.def.value(k), d, ns}, k)
      (f, ((%e : L.Down(Con{Fl.Block{Nt.Fn.value(k, i), Fl.Way.fun{x}, 1n+i, Fa.Val.code(True{}, k, i, Nil{})}, bs}, Te.def.value(k), _); (fn.refl(Nt.Fn.value(k, i)), g)), ((False{}, (k, ({==}, {\{Fc.Info: +ds => a2 => b2 => c22 => il => e2 => g22 => (%Equal.sym(Maybe<&2, Fc.Info>, t1, Some{Fc.Info{ds, a2, b2, c22, il}}, e2) : K1.Yes(Dr.Info.takes(_, Fa.Vals.atoms(i))); %Equal.trans(Nat, Te.length.of5(i), lo, List.length(&2, Bool, ds), (%e : {Te.length.of5(i) == _ : Nat}; levels.length(i, 1n)), Equal.sym(Nat, List.length(&2, Bool, ds), lo, g22)) : K1.Yes(Nat.is_eq(Te.length.of5(i), _)); K1.eq.refl(Te.length.of5(i))); \{}} : @i2: Fc.Info -> @e2: {t1 == Some{i2} : Maybe<&2, Fc.Info>} -> @g22: {Te.length.of3(i2) == lo : Nat} -> K1.Yes(Dr.Info.takes(t1, Fa.Vals.atoms(i)))}(j, a, b)))), c)))
    case Con{+x, Con{+y, +rest}}:
      +t3: Dr.Ctx = Dr.Ctx{Te.def.value(k), d, ns}
      +t2 = Dr.Def.part(k, x, i, all)
      drive.first(Dr.Tpl.drive(t2, t3, w, h), t2, Te.def.value(k), d, ns, i, bs, w,
        bs2 => w2 => h2 => Dr.Vals.run(Con{y, rest}, 1n+i, k, all, t3, bs2, w2, h2), t0, lo,
        drive.good(t2, t3, w, h, lo, O.good.any(w, t0, t2, lo, f)), g, c,
        bs2 => w2 => h2 => f2 => g2 => c2 => vals.good(Con{y, rest}, 1n+i, k, all, d, ns, bs2, w2, h2, t0, lo, j, (%e : {Nat.add(1n+List.length(&2, Bool, rest), 1n+i) == _ : Nat}; K1.add.succ(1n+List.length(&2, Bool, rest), i)), a, b, f2, g2, c2))

def none.tpl() -> Dr.Tpl:
  Dr.Tpl{Fl.Way.run{}, Dr.Body.frs{Nil{}}, Dr.Tab.args(0n), False{}}

def value.good(n: Nat, +i: Fc.Info, +d: Cd.Def, +js: List<&2, List<&2, Word(8n)>>, +ds: List<&2, Bk.Def>, +l: Dr.Loop, +e: {D.Info.of(ds, Cd.Def.name(d)) == Some{i} : Maybe<&2, Fc.Info>}, k: Object.good(Te.value.ds(i, d), Dr.Val.home(d), ds)) ->
  Object.good(Bp.Opt.blocks(Dr.Value.opt(n, Call.infos(d, i, js, ds, l), i, d)), Dr.Val.home(d), ds):
  match n:
    case 0n:
      k
    case 1n+(+p):
      +t1 = Call.infos(d, i, js, ds, l)
      %Equal.sym(Dr.Opt, Dr.Value.opt(1n+p, t1, i, d), Dr.Blocks.opt(Dr.Def.values(d, i, Dr.Ctx{Dr.Val.home(d), d, t1}, Te.of.size(p, d), Dr.Acts.of(Fc.Def.size(d))), u => Te.value.ds(i, d)), value.eq(p, t1, i, d)) : Object.good(Bp.Opt.blocks(_), Dr.Val.home(d), ds)
      +lo = Te.length.of3(i)
      +t2 = Dr.Def.world(lo, Dr.Acts.of(Fc.Def.size(d)))
      +ns = t1
      rounds.good(Dr.Drive.depth(Dr.Acts.of(Fc.Def.size(d))), Dr.Vals.run(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), Dr.Ctx{Dr.Val.home(d), d, ns}, Nil{}, t2, Dr.Chooser{Te.of.size(p, d), Nil{}}), u => Te.value.ds(i, d), Dr.Val.home(d), d, Some{A.Own{Cd.Def.name(d), i}}, l, js, ds, e, lo, none.tpl(), vals.good(Dr.Info.ds(i), 0n, Cd.Def.name(d), Dr.Info.ds(i), d, ns, Nil{}, t2, Dr.Chooser{Te.of.size(p, d), Nil{}}, none.tpl(), lo, i, K1.add.zero(lo), Np.get.same(Fc.Info, Cd.Def.name(d), Some{i}, Bd.Scope.infos(Bd.Scope.of(js, W.Defs.ifaces(ds)))), {==}, world.fits(lo, Dr.Acts.of(Fc.Def.size(d)), none.tpl()), Unit{}, Unit{}), k)
