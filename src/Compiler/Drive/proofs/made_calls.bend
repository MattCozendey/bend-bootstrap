# Drive: law calls.ok
# ===================
#
# Block 0 has the def's own code, or it is arithmetic (made_arith.bend) and the def's own
# code is block 1. All other blocks come from the rounds (made_rounds.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./code_kit.bend as Ki
import ./world_grows.bend as G
import ./world_run.bend as Ru
import ./world_rounds.bend as Wr
import ./call_arith.bend as Ar
import ./made_list.bend as L
import ./made_names.bend as Na
import ./made_rounds.bend as Mr
import ./made_arith.bend as Ma

# The first block
# ---------------

# the first block b, where w is the world after it: the code of t, or arithmetic
def First(-b: Fl.Block, -k: List<&2, Word(8n)>, -i: Fc.Info, -d: Cd.Def, -cx: Dr.Ctx, -w: Dr.World) -> Data:
  N.Alt(W.Block.made(b, 0n, Ma.entry(i, d), cx, 1n, w),
    Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z =>
      R.P3({Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(i, d)), Ma.code(k, i, d, ts, z, 1n)} : Fl.Block},
        {W.Todos.find(W.World.todos(w), 1n) == Some{Ma.entry(i, d)} : Maybe<&2, Dr.Tpl>})>>)

# r: the blocks before the rounds
def Start(r: Dr.Blocks, -k: List<&2, Word(8n)>, -i: Fc.Info, -d: Cd.Def, -cx: Dr.Ctx) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, Fl.Block, b => R.P3({bs == [b] : List<&2, Fl.Block>}, W.World.fits(Dr.World.plain(w, None{}), Ma.entry(i, d), 1n), First(b, k, i, d, cx, w))>
    case Dr.Blocks{None{}, _, _}:
      Unit

# r: what the template of the entry gives
def tpl.start(r: Dr.Driven, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, f: W.World.fits(Dr.World.plain(w, None{}), Ma.entry(i, d), 1n), e: {Dr.Tpl.drive(Ma.entry(i, d), cx, w, h) == r : Dr.Driven},
  g: Ru.Driven.fits(r, Ma.entry(i, d), 1n, w)) -> Start(Dr.Driven.block(r, c => Dr.Tpl.block(Ma.entry(i, d), Dr.Ctx.fn(cx, 0n), c), Nil{}, bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}), k, i, d, cx):
  match r:
    case Dr.Driven{Some{+c}, +w2, +h2}:
      (f2, _) = g
      (Dr.Tpl.block(Ma.entry(i, d), Dr.Ctx.fn(cx, 0n), c), ({==}, (Wr.good.of(w2, Ma.entry(i, d), 1n, f2), (True{}, (c, (w, (h, (w2, (h2, ({==}, (f, (e, G.grows.refl(w2)))))))))))))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def first.start(+k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +cx: Dr.Ctx, +z: Nat, +h: Dr.Chooser) -> Start(Dr.Tpl.first(Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx):
  tpl.start(Dr.Tpl.drive(Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx, Dr.Def.world(1n, z), h, ({==}, (Unit{}, Unit{})), {==}, Wr.drive.fits(Ma.entry(i, d), cx, Dr.Def.world(1n, z), h, 1n, ({==}, (Unit{}, Unit{}))))

def worker.start(i: Fc.Info, +k: List<&2, Word(8n)>, +d: Cd.Def, +cx: Dr.Ctx, +z: Nat, +h: Dr.Chooser, +n: {Dr.Ctx.fn(cx, 1n) == Nt.Fn.def{Nt.Side.call{}, k, 1n} : Nt.Fn}) -> Start(Dr.Worker.run(i, Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx):
  match i:
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith{+ts, +o}}}:
      (Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}}, d)),
        Dr.Guards.code(ts, 0n, Fl.Code.jump{Dr.Ctx.fn(cx, 1n), Dr.Levels.of(Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}}, d)), 0n)}, Dr.Does.code(o, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}}, d))))},
        ({==}, (({==}, ((({==}, Unit{}), (Unit{}, Unit{})), Unit{})), (False{}, (ts, (o, ({==}, (Equal.cong(Nt.Fn, Fl.Block, g => Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}}, d)),
          Dr.Guards.code(ts, 0n, Fl.Code.jump{g, Dr.Levels.of(Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}}, d)), 0n)}, Dr.Does.code(o, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}}, d))))},
          Dr.Ctx.fn(cx, 1n), Nt.Fn.def{Nt.Side.call{}, k, 1n}, n), {==}))))))))
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.word{+o}}}:
      first.start(k, Fc.Info{ds, w, b, Some{Fc.Arith.word{o}}}, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.nat{}}}:
      first.start(k, Fc.Info{ds, w, b, Some{Fc.Arith.nat{}}}, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.form{+p0}}}:
      first.start(k, Fc.Info{ds, w, b, Some{Fc.Arith.form{p0}}}, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, None{}}:
      first.start(k, Fc.Info{ds, w, b, None{}}, d, cx, z, h)

# The def
# -------
#
# name: the def's name, as its code says it. The names of the blocks have it.

def name(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Word(8n)>:
  Cd.Def.name(W.Def.code(ds, d))

def ctx(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Ctx:
  W.Def.ctx(ds, Nt.Side.call{}, d)

# what the first block needs of the last world w, and of E
def Last(+ds: List<&2, Bk.Def>, +d: Bk.Def, -w0: Dr.World, -w: Dr.World, -E: D.Env) -> Data:
  R.P5(W.World.grows(w0, w), R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), 1n)), W.Todos.own(W.World.todos(w), ctx(ds, d), E),
    W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(ds, d)),
    R.P2({D.Info.of(D.Env.book(E), name(ds, d)) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}))

def first.if(left: Bool, +ds: List<&2, Bk.Def>, +d: Bk.Def, +w0: Dr.World, +w: Dr.World, +E: D.Env, +b: Fl.Block, +p: Fs.Prog,
  h: R.Data.if(left, W.Block.made(b, 0n, W.Call.entry(ds, d), ctx(ds, d), 1n, w0),
    Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z =>
      R.P3({Ar.Info.arith(W.Def.info(ds, d)) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{Dr.Ctx.fn(ctx(ds, d), 0n), Fl.Way.run{}, Dr.Tpl.count(W.Call.entry(ds, d)), Ma.code(name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ts, z, 1n)} : Fl.Block},
        {W.Todos.find(W.World.todos(w0), 1n) == Some{W.Call.entry(ds, d)} : Maybe<&2, Dr.Tpl>})>>),
  l: Last(ds, d, w0, w, E), cm: W.Ctx.made(ctx(ds, d), E), calls: W.Entries(E)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b):
  match left:
    case True{}:
      (g, l1) = l
      (_, l2) = l1
      (own, l3) = l2
      (mine, _) = l3
      Mr.made.done(b, 0n, W.Call.entry(ds, d), ctx(ds, d), 1n, w, E, Wr.block.more(b, 0n, W.Call.entry(ds, d), ctx(ds, d), 1n, w0, w, g, h), {==}, cm, own, calls, mine, p)
    case False{}:
      (+ts, q) = h
      (+z, q1) = q
      (ha, q2) = q1
      (eb, find) = q2
      (g, l1) = l
      (dn, l2) = l1
      (own, l3) = l2
      (+mine, l4) = l3
      (hi, hd) = l4
      (W.Call.entry(ds, d), (Ma.code(name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ts, z, 1n), ((mine, eb), Ma.block.right(E, name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ts, z, p, hi, hd, ha, mine,
        G.own.find(W.World.todos(w), 1n, W.Call.entry(ds, d), ctx(ds, d), E, G.find.more(w0, w, 1n, 1n, W.Call.entry(ds, d), g, dn, find), own)))))

def first.split(+ds: List<&2, Bk.Def>, +d: Bk.Def, +w0: Dr.World, +w: Dr.World, +E: D.Env, +b: Fl.Block, +p: Fs.Prog, l: Last(ds, d, w0, w, E), cm: W.Ctx.made(ctx(ds, d), E), calls: W.Entries(E),
  h: First(b, name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ctx(ds, d), w0)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b):
  (left, q) = h
  first.if(left, ds, d, w0, w, E, b, p, q, l, cm, calls)

# there is one first block
def one.if(hit: Bool, -b0: Fl.Block, +b: Fl.Block, +u: Nat, q: {Nat.is_eq(0n, u) == hit : Bool}, e: {L.at.if(hit, b0, z => None{}) == Some{b} : Maybe<&2, Fl.Block>}) -> R.P2({0n == u : Nat}, {b0 == b : Fl.Block}):
  match hit:
    case True{}:
      (G.nat.eq(0n, u, q), Ki.some.inj(Fl.Block, b0, b, e))
    case False{}:
      Ki.none.some(Fl.Block, R.P2({0n == u : Nat}, {b0 == b : Fl.Block}), b, e)

def first.at(+ds: List<&2, Bk.Def>, +d: Bk.Def, +w0: Dr.World, +w: Dr.World, +E: D.Env, -b0: Fl.Block, +b: Fl.Block, +u: Nat, +p: Fs.Prog, l: Last(ds, d, w0, w, E), cm: W.Ctx.made(ctx(ds, d), E), calls: W.Entries(E),
  h: First(b0, name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ctx(ds, d), w0), q: R.P2({0n == u : Nat}, {b0 == b : Fl.Block})) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b):
  (eu, eb) = q
  %eu : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), _}, b)
  first.split(ds, d, w0, w, E, b, p, l, cm, calls, (%eb : First(_, name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ctx(ds, d), w0); h))

# The law
# -------

def is_made(r: Dr.Blocks) -> Bool:
  match r:
    case Dr.Blocks{Some{_}, _, _}:
      True{}
    case Dr.Blocks{None{}, _, _}:
      False{}

def blocks.no(-G: Type, -w0: Dr.World, -h0: Dr.Chooser, -bs: List<&2, Fl.Block>, -w: Dr.World, -h: Dr.Chooser, e: {Dr.Blocks{None{}, w0, h0} == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}) -> G:
  K.ff(G, Equal.cong(Dr.Blocks, Bool, r => is_made(r), Dr.Blocks{None{}, w0, h0}, Dr.Blocks{Some{bs}, w, h}, e))

# r: the blocks before the rounds
def calls.of(r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d: Bk.Def, +z: Nat, q: Start(r, name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ctx(ds, d)), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Rounds.run(Dr.Drive.depth(z), ctx(ds, d), 1n, r) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env, +cm: W.Ctx.made(ctx(ds, d), E), +own: W.Todos.own(W.World.todos(w), ctx(ds, d), E),
  +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(ds, d)), +hi: {D.Info.of(D.Env.book(E), name(ds, d)) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>},
  +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs0}, +w0, +h0}:
      (+b0, q1) = q
      (+eb, q2) = q1
      (+f, first) = q2
      Mr.rounds.done(Dr.Drive.depth(z), ctx(ds, d), 1n, bs0, w0, h0, W.Call.entry(ds, d), f, bs, w, h, e, (%Equal.sym(List<&2, Fl.Block>, bs0, [b0], eb) : {List.length(&2, Fl.Block, _) == 1n : Nat}; {==}), E, {==}, cm, own, calls, p, u, b, has,
        g => e2 => calls2 => first.at(ds, d, w0, w, E, b0, b, u, p, (g, (Wr.rounds.down(Dr.Drive.depth(z), ctx(ds, d), 1n, bs0, w0, h0, W.Call.entry(ds, d), f, bs, w, h, e), (own, (mine, (hi, hd))))), cm, calls2, first,
          one.if(Nat.is_eq(0n, u), b0, b, u, {==}, (%eb : {L.at(_, u) == Some{b} : Maybe<&2, Fl.Block>}; e2))))
    case Dr.Blocks{None{}, +w0, +h0}:
      blocks.no(W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b), w0, h0, bs, w, h, e)

def calls.known(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, kn: R.P2(W.Def.at(ds, k, d), Na.Known(ds, k, d)), +o: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Def.calls(W.Def.code(ds, d), W.Def.info(ds, d), ctx(ds, d), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env, +book: {D.Env.book(E) == ds : List<&2, Bk.Def>}, own: W.Todos.own(W.World.todos(w), ctx(ds, d), E),
  first: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, W.Call.entry(ds, d)), calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u}, b):
  (at, kn1) = kn
  (+n, kn2) = kn1
  (hi, hd) = kn2
  +sb = Equal.sym(List<&2, Bk.Def>, D.Env.book(E), ds, book)
  %Equal.sym(List<&2, Word(8n)>, k, name(ds, d), n) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, _, u}, b)
  calls.of(Dr.Worker.run(W.Def.info(ds, d), W.Call.entry(ds, d), ctx(ds, d), Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), ds, d, z, worker.start(W.Def.info(ds, d), name(ds, d), W.Def.code(ds, d), ctx(ds, d), z, Dr.Chooser{o, Nil{}}, {==}), bs, w, h, e, E,
    (k, (d, (Nt.Side.call{}, ((%sb : W.Def.at(_, k, d); at), Equal.cong(List<&2, Bk.Def>, Dr.Ctx, y => W.Def.ctx(y, Nt.Side.call{}, d), ds, D.Env.book(E), sb))))), own,
    (%n : W.Own(E, Nt.Fn.def{Nt.Side.call{}, _, 0n}, W.Call.entry(ds, d)); first),
    (%n : {D.Info.of(D.Env.book(E), _) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}; (%sb : {D.Info.of(_, k) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}; hi)),
    (%n : {Cd.Def.find(D.Env.defs(E), _) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}; (%sb : {Cd.Def.find(Nv.Book.code(_), k) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}; hd)), calls, p, u, b, has)

def W.calls.ok(ds, k, d, at, o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has):
  calls.known(ds, k, d, Na.known.at(ds, k, d, at), o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has)
