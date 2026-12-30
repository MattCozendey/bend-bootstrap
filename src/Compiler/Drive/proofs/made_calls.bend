# Drive: law calls.ok
# ===================
#
# Block 0 has the def's own code, or it is arithmetic (made_arith.bend) and the def's own
# code is block 1, or it is the first block of a loop (loop_first.bend). All other blocks come
# from the rounds (made_rounds.bend).

import Base
import ../../shared.bend as Cfg
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Naive/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/impl.bend as Bd
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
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
import ./call_few.bend as F
import ./loop_first.bend as Lf
import ./loop_made.bend as Lm

# The def
# -------
#
# name: the def's name, as its code says it. The names of the blocks have it.

def name(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Word(8n)>:
  Cd.Def.name(W.Def.code(ds, d))

# l: what the optimizer knows of the def as a loop
def ctx(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def, l: Dr.Loop) -> Dr.Ctx:
  Dr.Ctx.with(W.Def.ctx(~limits, ds, Nt.Side.call{}, d), l)

# what is known of the names in the scope of the def
def scope.with(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def, l: Dr.Loop) -> Dr.Infos:
  Dr.Infos{Nm.Trie.set(Fc.Info, name(ds, d), Some{W.Def.info(~limits, ds, d)}, Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(d), W.Defs.ifaces(~limits, ds)))), l}

# The first block
# ---------------

# the first block b, where w is the world after it: the code of t, or arithmetic
def First(~limits: Cfg.Limits, -b: Fl.Block, -k: List<&2, Word(8n)>, -i: Fc.Info, -d: Cd.Def, -cx: Dr.Ctx, -w: Dr.World) -> Data:
  N.Alt(W.Block.made(~limits, b, 0n, Ma.entry(i, d), cx, 1n, w), N.Alt(
    Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z =>
      R.P3({Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(i, d)), Ma.code(k, i, d, ts, z, 1n)} : Fl.Block},
        {W.Todos.find(W.World.todos(w), 1n) == Some{Ma.entry(i, d)} : Maybe<&2, Dr.Tpl>})>>,
    Lm.Loops(b, k, Dr.Info.ds(i), Dr.Ctx.fn(cx, 0n), w)))

# r: the blocks before the rounds
def Start(~limits: Cfg.Limits, r: Dr.Blocks, -k: List<&2, Word(8n)>, -i: Fc.Info, -d: Cd.Def, -cx: Dr.Ctx) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, Fl.Block, b => R.P3({bs == [b] : List<&2, Fl.Block>}, W.World.fits(Dr.World.plain(w, None{}), Ma.entry(i, d), 1n), First(~limits, b, k, i, d, cx, w))>
    case Dr.Blocks{None{}, _, _}:
      Unit

# r: what the template of the entry gives
def tpl.start(~limits: Cfg.Limits, r: Dr.Driven, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +cx: Dr.Ctx, +w: Dr.World, +h: Dr.Chooser, f: W.World.fits(Dr.World.plain(w, None{}), Ma.entry(i, d), 1n), e: {Dr.Tpl.drive(~limits, Ma.entry(i, d), cx, w, h) == r : Dr.Driven},
  g: Ru.Driven.fits(r, Ma.entry(i, d), 1n, w)) -> Start(~limits, Dr.Driven.block(r, c => Dr.Tpl.block(Ma.entry(i, d), Dr.Ctx.fn(cx, 0n), c), Nil{}, bs => w2 => h2 => Dr.Blocks{Some{bs}, w2, h2}), k, i, d, cx):
  match r:
    case Dr.Driven{Some{+c}, +w2, +h2}:
      (f2, _) = g
      (Dr.Tpl.block(Ma.entry(i, d), Dr.Ctx.fn(cx, 0n), c), ({==}, (Wr.good.of(w2, Ma.entry(i, d), 1n, f2), (True{}, (c, (w, (h, (w2, (h2, ({==}, (f, (e, G.grows.refl(w2)))))))))))))
    case Dr.Driven{None{}, _, _}:
      Unit{}

def first.start(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +cx: Dr.Ctx, +z: Nat, +h: Dr.Chooser) -> Start(~limits, Dr.Tpl.first(~limits, Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx):
  tpl.start(~limits, Dr.Tpl.drive(~limits, Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx, Dr.Def.world(1n, z), h, ({==}, (Unit{}, Unit{})), {==}, Wr.drive.fits(~limits, Ma.entry(i, d), cx, Dr.Def.world(1n, z), h, 1n, ({==}, (Unit{}, Unit{}))))

def worker.start(~limits: Cfg.Limits, i: Fc.Info, +k: List<&2, Word(8n)>, +d: Cd.Def, +cx: Dr.Ctx, +z: Nat, +h: Dr.Chooser, +n: {Dr.Ctx.fn(cx, 1n) == Nt.Fn.def{Nt.Side.call{}, k, 1n} : Nt.Fn}) -> Start(~limits, Dr.Worker.run(~limits, i, Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx):
  match i:
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith{+ts, +o}}, +il}:
      (Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}, il}, d)),
        Dr.Guards.code(ts, 0n, Fl.Code.jump{Dr.Ctx.fn(cx, 1n), Dr.Levels.of(Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}, il}, d)), 0n)}, Dr.Does.code(o, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}, il}, d))))},
        ({==}, (({==}, ((({==}, Unit{}), (Unit{}, Unit{})), Unit{})), (False{}, (True{}, (ts, (o, ({==}, (Equal.cong(Nt.Fn, Fl.Block, g => Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}, il}, d)),
          Dr.Guards.code(ts, 0n, Fl.Code.jump{g, Dr.Levels.of(Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}, il}, d)), 0n)}, Dr.Does.code(o, Dr.Tpl.count(Ma.entry(Fc.Info{ds, w, b, Some{Fc.Arith{ts, o}}, il}, d))))},
          Dr.Ctx.fn(cx, 1n), Nt.Fn.def{Nt.Side.call{}, k, 1n}, n), {==})))))))))
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.word{+o}}, +il}:
      first.start(~limits, k, Fc.Info{ds, w, b, Some{Fc.Arith.word{o}}, il}, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.nat{}}, +il}:
      first.start(~limits, k, Fc.Info{ds, w, b, Some{Fc.Arith.nat{}}, il}, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.form{+p0}}, +il}:
      first.start(~limits, k, Fc.Info{ds, w, b, Some{Fc.Arith.form{p0}}, il}, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, None{}, +il}:
      first.start(~limits, k, Fc.Info{ds, w, b, None{}, il}, d, cx, z, h)

# what the first block needs of the last world w, and of E
def Last(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def, -l: Dr.Loop, -w0: Dr.World, -w: Dr.World, -E: D.Env) -> Data:
  R.P5(W.World.grows(w0, w), R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), 1n)), W.Todos.own(W.World.todos(w), ctx(~limits, ds, d, l), E),
    W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(~limits, ds, d)),
    R.P2({D.Info.of(~limits, D.Env.book(E), name(ds, d)) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}))

def first.arith(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +w0: Dr.World, +w: Dr.World, +E: D.Env, +b: Fl.Block, +p: Fs.Prog,
  h: Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z =>
      R.P3({Ar.Info.arith(W.Def.info(~limits, ds, d)) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{Dr.Ctx.fn(ctx(~limits, ds, d, l), 0n), Fl.Way.run{}, Dr.Tpl.count(W.Call.entry(~limits, ds, d)), Ma.code(name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ts, z, 1n)} : Fl.Block},
        {W.Todos.find(W.World.todos(w0), 1n) == Some{W.Call.entry(~limits, ds, d)} : Maybe<&2, Dr.Tpl>})>>, q0: Last(~limits, ds, d, l, w0, w, E)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b):
  (+ts, q) = h
  (+z, q1) = q
  (ha, q2) = q1
  (eb, find) = q2
  (g, l1) = q0
  (dn, l2) = l1
  (own, l3) = l2
  (+mine, l4) = l3
  (hi, hd) = l4
  (W.Call.entry(~limits, ds, d), (Ma.code(name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ts, z, 1n), ((mine, eb), Ma.block.right(~limits, E, name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ts, z, p, hi, hd, ha, mine,
    G.own.find(W.World.todos(w), 1n, W.Call.entry(~limits, ds, d), ctx(~limits, ds, d, l), E, G.find.more(w0, w, 1n, 1n, W.Call.entry(~limits, ds, d), g, dn, find), own)))))

# the first block of a loop. as: the arguments of the def
def first.loop(~limits: Cfg.Limits, +as: List<&2, Bool>, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +w0: Dr.World, +w: Dr.World, +E: D.Env, +b: Fl.Block, +p: Fs.Prog, +ea: {Dr.Info.ds(W.Def.info(~limits, ds, d)) == as : List<&2, Bool>}, h: Lm.Loops(b, name(ds, d), as, Dr.Ctx.fn(ctx(~limits, ds, d, l), 0n), w0), q0: Last(~limits, ds, d, l, w0, w, E)) ->
  W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b):
  (+e, h1) = h
  (+r, h2) = h1
  (+ks, h3) = h2
  (+u, h4) = h3
  (+v, h5) = h4
  (+er, h6) = h5
  (+eb, h7) = h6
  (+lk, h8) = h7
  (+fu, fv) = h8
  (+g, l1) = q0
  (+dn, l2) = l1
  (+own, l3) = l2
  (+mine, l4) = l3
  (hi, hd) = l4
  +k = name(ds, d)
  +c = Dr.Def.code(W.Def.code(ds, d))
  +en = {Equal.trans(List<&2, Bool>, Dr.Info.ds(W.Def.info(~limits, ds, d)), as, Con{e, r}, ea, er) : {Dr.Info.ds(W.Def.info(~limits, ds, d)) == Con{e, r} : List<&2, Bool>}}
  %Equal.sym(Fl.Block, b, Fl.Block{Nt.Fn.def{Nt.Side.call{}, k, 0n}, Fl.Way.run{}, F.len(as), Lf.code(k, as, ks, u, v)}, eb) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, _)
  %Equal.sym(List<&2, Bool>, as, Con{e, r}, er) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, Fl.Block{Nt.Fn.def{Nt.Side.call{}, k, 0n}, Fl.Way.run{}, F.len(_), Lf.code(k, _, ks, u, v)})
  (Dr.Def.entry(Con{e, r}, c), (Lf.code(k, Con{e, r}, ks, u, v),
    (((%en : W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, Dr.Def.entry(_, c)); mine), Equal.cong(Nat, Fl.Block, n => Fl.Block{Nt.Fn.def{Nt.Side.call{}, k, 0n}, Fl.Way.run{}, n, Lf.code(k, Con{e, r}, ks, u, v)}, F.len(Con{e, r}), Dr.Tpl.count(Dr.Def.entry(Con{e, r}, c)), Equal.sym(Nat, Dr.Tpl.count(Dr.Def.entry(Con{e, r}, c)), F.len(Con{e, r}), Lf.count.is(Con{e, r}, c)))),
      Lf.block.right(~limits, E, k, W.Def.code(ds, d), e, r, ks, u, v, p, hd,
        Equal.trans(List<&2, Bool>, Fc.Info.args(D.Info.of(~limits, D.Env.book(E), k)), Fc.Info.args(Some{W.Def.info(~limits, ds, d)}), Con{e, r}, Equal.cong(Maybe<&2, Fc.Info>, List<&2, Bool>, m => Fc.Info.args(m), D.Info.of(~limits, D.Env.book(E), k), Some{W.Def.info(~limits, ds, d)}, hi),
          Equal.trans(List<&2, Bool>, Fc.Info.args(Some{W.Def.info(~limits, ds, d)}), Dr.Info.ds(W.Def.info(~limits, ds, d)), Con{e, r}, Ma.ds.args(W.Def.info(~limits, ds, d)), en)),
        (%er : {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(_) : Nat}; lk), (%en : W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, Dr.Def.entry(_, c)); mine),
        (%er : W.Own(E, Lf.fu(k, u), Dr.Loop.tpl(k, _, ks)); G.own.find(W.World.todos(w), 1n+u, Dr.Loop.tpl(k, as, ks), ctx(~limits, ds, d, l), E, G.find.more(w0, w, 1n, 1n+u, Dr.Loop.tpl(k, as, ks), g, dn, fu), own)),
        (%er : W.Own(E, Lf.fu(k, v), Dr.Loop.plain(k, _)); G.own.find(W.World.todos(w), 1n+v, Dr.Loop.plain(k, as), ctx(~limits, ds, d, l), E, G.find.more(w0, w, 1n, 1n+v, Dr.Loop.plain(k, as), g, dn, fv), own))))))

def first.other(~limits: Cfg.Limits, arith: Bool, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +w0: Dr.World, +w: Dr.World, +E: D.Env, +b: Fl.Block, +p: Fs.Prog,
  h: R.Data.if(arith,
    Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z =>
      R.P3({Ar.Info.arith(W.Def.info(~limits, ds, d)) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{Dr.Ctx.fn(ctx(~limits, ds, d, l), 0n), Fl.Way.run{}, Dr.Tpl.count(W.Call.entry(~limits, ds, d)), Ma.code(name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ts, z, 1n)} : Fl.Block},
        {W.Todos.find(W.World.todos(w0), 1n) == Some{W.Call.entry(~limits, ds, d)} : Maybe<&2, Dr.Tpl>})>>, Lm.Loops(b, name(ds, d), Dr.Info.ds(W.Def.info(~limits, ds, d)), Dr.Ctx.fn(ctx(~limits, ds, d, l), 0n), w0)), q0: Last(~limits, ds, d, l, w0, w, E)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b):
  match arith:
    case True{}:
      first.arith(~limits, ds, d, l, w0, w, E, b, p, h, q0)
    case False{}:
      first.loop(~limits, Dr.Info.ds(W.Def.info(~limits, ds, d)), ds, d, l, w0, w, E, b, p, {==}, h, q0)

def first.if(~limits: Cfg.Limits, left: Bool, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +w0: Dr.World, +w: Dr.World, +E: D.Env, +b: Fl.Block, +p: Fs.Prog,
  h: R.Data.if(left, W.Block.made(~limits, b, 0n, W.Call.entry(~limits, ds, d), ctx(~limits, ds, d, l), 1n, w0), N.Alt(
    Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z =>
      R.P3({Ar.Info.arith(W.Def.info(~limits, ds, d)) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{Dr.Ctx.fn(ctx(~limits, ds, d, l), 0n), Fl.Way.run{}, Dr.Tpl.count(W.Call.entry(~limits, ds, d)), Ma.code(name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ts, z, 1n)} : Fl.Block},
        {W.Todos.find(W.World.todos(w0), 1n) == Some{W.Call.entry(~limits, ds, d)} : Maybe<&2, Dr.Tpl>})>>, Lm.Loops(b, name(ds, d), Dr.Info.ds(W.Def.info(~limits, ds, d)), Dr.Ctx.fn(ctx(~limits, ds, d, l), 0n), w0))),
  q0: Last(~limits, ds, d, l, w0, w, E), cm: W.Ctx.made(~limits, ctx(~limits, ds, d, l), E), calls: W.Entries(E)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b):
  match left:
    case True{}:
      (g, l1) = q0
      (_, l2) = l1
      (own, l3) = l2
      (mine, _) = l3
      Mr.made.done(~limits, b, 0n, W.Call.entry(~limits, ds, d), ctx(~limits, ds, d, l), 1n, w, E, Wr.block.more(~limits, b, 0n, W.Call.entry(~limits, ds, d), ctx(~limits, ds, d, l), 1n, w0, w, g, h), {==}, cm, own, calls, mine, p)
    case False{}:
      (arith, q) = h
      first.other(~limits, arith, ds, d, l, w0, w, E, b, p, q, q0)

def first.split(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +w0: Dr.World, +w: Dr.World, +E: D.Env, +b: Fl.Block, +p: Fs.Prog, q0: Last(~limits, ds, d, l, w0, w, E), cm: W.Ctx.made(~limits, ctx(~limits, ds, d, l), E), calls: W.Entries(E),
  h: First(~limits, b, name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ctx(~limits, ds, d, l), w0)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b):
  (left, q) = h
  first.if(~limits, left, ds, d, l, w0, w, E, b, p, q, q0, cm, calls)

# there is one first block
def one.if(hit: Bool, -b0: Fl.Block, +b: Fl.Block, +u: Nat, q: {Nat.is_eq(0n, u) == hit : Bool}, e: {L.at.if(hit, b0, z => None{}) == Some{b} : Maybe<&2, Fl.Block>}) -> R.P2({0n == u : Nat}, {b0 == b : Fl.Block}):
  match hit:
    case True{}:
      (G.nat.eq(0n, u, q), Ki.some.inj(Fl.Block, b0, b, e))
    case False{}:
      Ki.none.some(Fl.Block, R.P2({0n == u : Nat}, {b0 == b : Fl.Block}), b, e)

def first.at(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +w0: Dr.World, +w: Dr.World, +E: D.Env, -b0: Fl.Block, +b: Fl.Block, +u: Nat, +p: Fs.Prog, q0: Last(~limits, ds, d, l, w0, w, E), cm: W.Ctx.made(~limits, ctx(~limits, ds, d, l), E), calls: W.Entries(E),
  h: First(~limits, b0, name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ctx(~limits, ds, d, l), w0), q: R.P2({0n == u : Nat}, {b0 == b : Fl.Block})) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b):
  (eu, eb) = q
  %eu : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), _}, b)
  first.split(~limits, ds, d, l, w0, w, E, b, p, q0, cm, calls, (%eb : First(~limits, _, name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ctx(~limits, ds, d, l), w0); h))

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
def calls.of(~limits: Cfg.Limits, r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +z: Nat, q: Start(~limits, r, name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ctx(~limits, ds, d, l)), +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Rounds.run(~limits, Dr.Drive.depth(z), ctx(~limits, ds, d, l), 1n, r) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env, +cm: W.Ctx.made(~limits, ctx(~limits, ds, d, l), E), +own: W.Todos.own(W.World.todos(w), ctx(~limits, ds, d, l), E),
  +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(~limits, ds, d)), +hi: {D.Info.of(~limits, D.Env.book(E), name(ds, d)) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>},
  +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b):
  match r:
    case Dr.Blocks{Some{+bs0}, +w0, +h0}:
      (+b0, q1) = q
      (+eb, q2) = q1
      (+f, first) = q2
      Mr.rounds.done(~limits, Dr.Drive.depth(z), ctx(~limits, ds, d, l), 1n, bs0, w0, h0, W.Call.entry(~limits, ds, d), f, bs, w, h, e, (%Equal.sym(List<&2, Fl.Block>, bs0, [b0], eb) : {List.length(&2, Fl.Block, _) == 1n : Nat}; {==}), E, {==}, cm, own, calls, p, u, b, has,
        g => e2 => calls2 => first.at(~limits, ds, d, l, w0, w, E, b0, b, u, p, (g, (Wr.rounds.down(~limits, Dr.Drive.depth(z), ctx(~limits, ds, d, l), 1n, bs0, w0, h0, W.Call.entry(~limits, ds, d), f, bs, w, h, e), (own, (mine, (hi, hd))))), cm, calls2, first,
          one.if(Nat.is_eq(0n, u), b0, b, u, {==}, (%eb : {L.at(_, u) == Some{b} : Maybe<&2, Fl.Block>}; e2))))
    case Dr.Blocks{None{}, +w0, +h0}:
      blocks.no(W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b), w0, h0, bs, w, h, e)

# the blocks td have the same names when the def is a loop
def own.with(~limits: Cfg.Limits, td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +E: D.Env, h: W.Todos.own(td, W.Def.ctx(~limits, ds, Nt.Side.call{}, d), E)) -> W.Todos.own(td, ctx(~limits, ds, d, l), E):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{+u, +t}, +rest}:
      (a, b) = h
      (a, own.with(~limits, rest, ds, d, l, E, b))

def loop.start(~limits: Cfg.Limits, r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, h: Lm.Started(r, name(ds, d), Dr.Info.ds(W.Def.info(~limits, ds, d)), Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(~limits, ds, d))) -> Start(~limits, r, name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ctx(~limits, ds, d, l)):
  match r:
    case Dr.Blocks{Some{+bs}, +w, _}:
      (+b, h1) = h
      (e, h2) = h1
      (f, g) = h2
      (b, (e, (f, (False{}, (False{}, g)))))
    case Dr.Blocks{None{}, _, _}:
      Unit{}

# what the law says, for the first blocks r
def Ends(~limits: Cfg.Limits, -r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +z: Nat, -E: D.Env, -p: Fs.Prog) -> Type:
  @+bs: List<&2, Fl.Block> -> @+w: Dr.World -> @+h: Dr.Chooser -> @+e: {Dr.Rounds.run(~limits, Dr.Drive.depth(z), ctx(~limits, ds, d, l), 1n, r) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks} -> @+own: W.Todos.own(W.World.todos(w), W.Def.ctx(~limits, ds, Nt.Side.call{}, d), E) ->
    @+u: Nat -> @+b: Fl.Block -> @has: W.Block.at(bs, u, b) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b)

# the arguments as of the def, for which the loop has the kinds js
def loop.first(~limits: Cfg.Limits, as: List<&2, Bool>, +js: Dr.Kinds(), +ds: List<&2, Bk.Def>, +d: Bk.Def, +z: Nat, +h: Dr.Chooser, +t0: Dr.Tpl, e: {Dr.Loop.fits(Some{js}, as) == True{} : Bool}) ->
  Lm.Started(Dr.Loop.first(~limits, name(ds, d), as, js, ctx(~limits, ds, d, Dr.Loop.at{js}), Dr.Def.world(1n, z), h), name(ds, d), as, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, t0):
  match as:
    case Con{+x, +r}:
      Lm.first.start(~limits, name(ds, d), x, r, js, W.Def.code(ds, d), scope.with(~limits, ds, d, Dr.Loop.at{js}), z, h, t0, G.nat.eq(List.length(&2, Maybe<&2, Nt.Num>, js), 1n+List.length(&2, Bool, r), e))
    case Nil{}:
      K.ff(Lm.Started(Dr.Loop.first(~limits, name(ds, d), Nil{}, js, ctx(~limits, ds, d, Dr.Loop.at{js}), Dr.Def.world(1n, z), h), name(ds, d), Nil{}, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, t0), e)

def calls.at(~limits: Cfg.Limits, r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +z: Nat, q: Start(~limits, r, name(ds, d), W.Def.info(~limits, ds, d), W.Def.code(ds, d), ctx(~limits, ds, d, l)), +E: D.Env, +cm: W.Ctx.made(~limits, ctx(~limits, ds, d, l), E), +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(~limits, ds, d)),
  +hi: {D.Info.of(~limits, D.Env.book(E), name(ds, d)) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog) -> Ends(~limits, r, ds, d, l, z, E, p):
  bs => w => h => e => own => u => b => has => calls.of(~limits, r, ds, d, l, z, q, bs, w, h, e, E, cm, own.with(~limits, W.World.todos(w), ds, d, l, E, own), mine, hi, hd, calls, p, u, b, has)

def ctx.of(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +l: Dr.Loop, +E: D.Env, at: W.Def.at(ds, k, d), +sb: {ds == D.Env.book(E) : List<&2, Bk.Def>}) -> W.Ctx.made(~limits, ctx(~limits, ds, d, l), E):
  (k, (d, (Nt.Side.call{}, (l, ((%sb : W.Def.at(_, k, d); at), Equal.cong(List<&2, Bk.Def>, Dr.Ctx, y => Dr.Ctx.with(W.Def.ctx(~limits, y, Nt.Side.call{}, d), l), ds, D.Env.book(E), sb))))))

# what the scope of the def says of its own name
def own.loop(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Loop:
  Dr.Loop.of(Nm.Trie.get(Fc.Info, name(ds, d), Bd.Scope.infos(Bd.Scope.of(~limits, Bd.Def.names(d), W.Defs.ifaces(~limits, ds)))))

# without a loop
def calls.plain(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +d: Bk.Def, +o: Dr.Oracle, +z: Nat, +E: D.Env, cm: W.Ctx.made(~limits, ctx(~limits, ds, d, own.loop(~limits, ds, d)), E), +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(~limits, ds, d)),
  +hi: {D.Info.of(~limits, D.Env.book(E), name(ds, d)) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog) ->
  Ends(~limits, Dr.Worker.run(~limits, W.Def.info(~limits, ds, d), W.Call.entry(~limits, ds, d), ctx(~limits, ds, d, own.loop(~limits, ds, d)), Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), ds, d, own.loop(~limits, ds, d), z, E, p):
  calls.at(~limits, Dr.Worker.run(~limits, W.Def.info(~limits, ds, d), W.Call.entry(~limits, ds, d), ctx(~limits, ds, d, own.loop(~limits, ds, d)), Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), ds, d, own.loop(~limits, ds, d), z,
    worker.start(~limits, W.Def.info(~limits, ds, d), name(ds, d), W.Def.code(ds, d), ctx(~limits, ds, d, own.loop(~limits, ds, d)), z, Dr.Chooser{o, Nil{}}, {==}), E, cm, mine, hi, hd, calls, p)

def calls.split(~limits: Cfg.Limits, fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +o: Dr.Oracle, +z: Nat, +E: D.Env, at: W.Def.at(ds, k, d), +sb: {ds == D.Env.book(E) : List<&2, Bk.Def>}, +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(~limits, ds, d)),
  +hi: {D.Info.of(~limits, D.Env.book(E), name(ds, d)) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog, q: {Dr.Loop.fits(ks, Dr.Info.ds(W.Def.info(~limits, ds, d))) == fits : Bool},
  +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +e: {Dr.Loop.calls(~limits, fits, ks, W.Def.code(ds, d), W.Def.info(~limits, ds, d), W.Def.ctx(~limits, ds, Nt.Side.call{}, d), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +own: W.Todos.own(W.World.todos(w), W.Def.ctx(~limits, ds, Nt.Side.call{}, d), E),
  +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b):
  match fits ks:
    case True{} Some{+js}:
      calls.at(~limits, Dr.Loop.first(~limits, name(ds, d), Dr.Info.ds(W.Def.info(~limits, ds, d)), js, ctx(~limits, ds, d, Dr.Loop.at{js}), Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), ds, d, Dr.Loop.at{js}, z,
        loop.start(~limits, Dr.Loop.first(~limits, name(ds, d), Dr.Info.ds(W.Def.info(~limits, ds, d)), js, ctx(~limits, ds, d, Dr.Loop.at{js}), Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), ds, d, Dr.Loop.at{js}, loop.first(~limits, Dr.Info.ds(W.Def.info(~limits, ds, d)), js, ds, d, z, Dr.Chooser{o, Nil{}}, W.Call.entry(~limits, ds, d), q)),
        E, ctx.of(~limits, ds, k, d, Dr.Loop.at{js}, E, at, sb), mine, hi, hd, calls, p)(bs)(w)(h)(e)(own)(u)(b)(has)
    case True{} None{}:
      calls.plain(~limits, ds, d, o, z, E, ctx.of(~limits, ds, k, d, own.loop(~limits, ds, d), E, at, sb), mine, hi, hd, calls, p)(bs)(w)(h)(e)(own)(u)(b)(has)
    case False{} _:
      calls.plain(~limits, ds, d, o, z, E, ctx.of(~limits, ds, k, d, own.loop(~limits, ds, d), E, at, sb), mine, hi, hd, calls, p)(bs)(w)(h)(e)(own)(u)(b)(has)

def calls.known(~limits: Cfg.Limits, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, kn: R.P2(W.Def.at(ds, k, d), Na.Known(~limits, ds, k, d)), +o: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Def.calls(~limits, W.Def.code(ds, d), W.Def.info(~limits, ds, d), W.Def.ctx(~limits, ds, Nt.Side.call{}, d), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env, +book: {D.Env.book(E) == ds : List<&2, Bk.Def>}, own: W.Todos.own(W.World.todos(w), W.Def.ctx(~limits, ds, Nt.Side.call{}, d), E),
  first: W.Own(E, Nt.Fn.def{Nt.Side.call{}, k, 0n}, W.Call.entry(~limits, ds, d)), calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u}, b):
  (at, kn1) = kn
  (+n, kn2) = kn1
  (hi, hd) = kn2
  +sb = Equal.sym(List<&2, Bk.Def>, D.Env.book(E), ds, book)
  +ks = Dr.Loop.find(~limits, W.Def.code(ds, d), W.Def.info(~limits, ds, d), W.Def.ctx(~limits, ds, Nt.Side.call{}, d))
  %Equal.sym(List<&2, Word(8n)>, k, name(ds, d), n) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, _, u}, b)
  calls.split(~limits, Dr.Loop.fits(ks, Dr.Info.ds(W.Def.info(~limits, ds, d))), ks, ds, k, d, o, z, E, at, sb,
    (%n : W.Own(E, Nt.Fn.def{Nt.Side.call{}, _, 0n}, W.Call.entry(~limits, ds, d)); first),
    (%n : {D.Info.of(~limits, D.Env.book(E), _) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}; (%sb : {D.Info.of(~limits, _, k) == Some{W.Def.info(~limits, ds, d)} : Maybe<&2, Fc.Info>}; hi)),
    (%n : {Cd.Def.find(D.Env.defs(E), _) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}; (%sb : {Cd.Def.find(Bw.Book.made(_), k) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}; hd)), calls, p, {==}, bs, w, h, e, own, u, b, has)

def W.calls.ok(limits, ds, k, d, at, o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has):
  calls.known(~limits, ds, k, d, Na.known.at(~limits, ds, k, d, at), o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has)
