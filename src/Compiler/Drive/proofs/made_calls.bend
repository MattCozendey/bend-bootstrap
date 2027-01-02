# Drive: law calls.ok
# ===================
#
# Block 0 has the def's own code, or it is arithmetic (made_arith.bend) and the def's own
# code is block 1, or it is the first block of a loop (loop_first.bend). All other blocks come
# from the rounds (made_rounds.bend).

import Base
import ../../../Book/impl.bend as Bk
import ../../Names/impl.bend as Nm
import ../../Code/impl.bend as Cd
import ../../Naive/impl.bend as Nv
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Build/impl.bend as Bd
import ../impl.bend as Dr
import ../../Build/proofs/whole.bend as Bw
import ./den.bend as D
import ./rel.bend as R
import ./run_spec.bend as W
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
import ../../../Shared/proofs/split.bend as By
import ../../../Shared/proofs/kit.bend as K1
import ./drive_plain.bend as Dri
import ./world_fits.bend as Wor
import ./made_size.bend as Mad
import ./run.bend as Run
import ./made_vals.bend as Mad2
import ./val_spec.bend as Val
import ./call_take.bend as Cal
import ./code_sym.bend as Cod
import ../../Code/spec.bend as Spe
import ./made_does.bend as Mad3
import ./terms.bend as Te

# The def
# -------
#
# name: the def's name, as its code says it. The names of the blocks have it.

def name(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> List<&2, Word(8n)>:
  W.name.code(ds, d)

# l: what the optimizer knows of the def as a loop
def ctx(+ds: List<&2, Bk.Def>, +d: Bk.Def, l: Dr.Loop) -> Dr.Ctx:
  Dr.Ctx.with(W.ctx.call(ds, d), l)

# The first block
# ---------------

# the first block b, where w is the world after it: the code of t, or arithmetic
def First(-b: Fl.Block, -k: List<&2, Word(8n)>, -i: Fc.Info, -d: Cd.Def, -cx: Dr.Ctx, -w: Dr.World) -> Data:
  K1.Alt(W.Block.made(b, 0n, Ma.entry(i, d), cx, 1n, w), K1.Alt(Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z =>
      K1.P3({Ar.Info.arith(i) == Some{Fc.Arith{ts, z}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(i, d)), Ma.code(k, i, d, ts, z, 1n)} : Fl.Block}, {W.Todos.find(W.World.todos(w), 1n) == Some{Ma.entry(i, d)} : Maybe<&2, Dr.Tpl>})>>, Lm.Loops(b, k, Dr.Info.ds(i), Dr.Ctx.fn(cx, 0n), w)))

# r: the blocks before the rounds
def Start(r: Dr.Blocks, -k: List<&2, Word(8n)>, -i: Fc.Info, -d: Cd.Def, -cx: Dr.Ctx) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, Fl.Block, b => K1.P3({bs == [b] : List<&2, Fl.Block>}, W.World.fits(Dr.World.plain(w, None{}), Ma.entry(i, d), 1n), First(b, k, i, d, cx, w))>
    case Dr.Blocks{None{}, _, _}:
      Unit

def first.start(+k: List<&2, Word(8n)>, +i: Fc.Info, +d: Cd.Def, +cx: Dr.Ctx, +z: Nat, +h: Dr.Chooser) -> Start(Dr.Tpl.first(Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx):
  +t2 = Dr.Def.world(1n, z)
  +t1 = Ma.entry(i, d)
  {\{Dr.Driven: \{Some: +c => +w2 => h2 => e2 => \{Tuple: f2 => _ => (Dr.Tpl.block(t1, Dr.Ctx.fn(cx, 0n), c), ({==}, (Wr.good.of(w2, t1, 1n, f2), (True{}, (c, (t2, (h, (w2, (h2, ({==}, (({==}, (Unit{}, Unit{})), (e2, G.grows.refl(w2))))))))))))); \{}}; \{None: _ => _ => e2 => g2 => Unit{}; \{}}}; \{}} : @r2: Dr.Driven -> @e2: {Dr.Tpl.drive(t1, cx, t2, h) == r2 : Dr.Driven} -> @g2: Ru.Driven.fits(r2, t1, 1n, t2) -> Start(Dr.Driven.block(r2, c2 => Dr.Tpl.block(t1, Dr.Ctx.fn(cx, 0n), c2), Nil{}, bs => w22 => h22 => Dr.Blocks{Some{bs}, w22, h22}), k, i, d, cx)}(Dr.Tpl.drive(t1, cx, t2, h), {==}, Wr.drive.fits(t1, cx, t2, h, 1n, ({==}, (Unit{}, Unit{}))))

def worker.start(i: Fc.Info, +k: List<&2, Word(8n)>, +d: Cd.Def, +cx: Dr.Ctx, +z: Nat, +h: Dr.Chooser, +n: {Dr.Ctx.fn(cx, 1n) == Nt.Fn.def{Nt.Side.call{}, k, 1n} : Nt.Fn}) -> Start(Dr.Worker.run(i, Ma.entry(i, d), cx, Dr.Def.world(1n, z), h), k, i, d, cx):
  match i:
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith{+ts, +o}}, +il}:
      (Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(i, d)),
        Dr.Guards.code(ts, 0n, Fl.Code.jump{Dr.Ctx.fn(cx, 1n), Dr.Levels.of(Dr.Tpl.count(Ma.entry(i, d)), 0n)}, Dr.Does.code(o, Dr.Tpl.count(Ma.entry(i, d))))},
        ({==}, (({==}, ((({==}, Unit{}), (Unit{}, Unit{})), Unit{})), (False{}, (True{}, (ts, (o, ({==}, (Equal.cong(Nt.Fn, Fl.Block, g => Fl.Block{Dr.Ctx.fn(cx, 0n), Fl.Way.run{}, Dr.Tpl.count(Ma.entry(i, d)),
          Dr.Guards.code(ts, 0n, Fl.Code.jump{g, Dr.Levels.of(Dr.Tpl.count(Ma.entry(i, d)), 0n)}, Dr.Does.code(o, Dr.Tpl.count(Ma.entry(i, d))))},
          Dr.Ctx.fn(cx, 1n), Nt.Fn.def{Nt.Side.call{}, k, 1n}, n), {==})))))))))
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.word{+o}}, +il}:
      first.start(k, i, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.nat{}}, +il}:
      first.start(k, i, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, Some{Fc.Arith.form{+p0}}, +il}:
      first.start(k, i, d, cx, z, h)
    case Fc.Info{+ds, +w, +b, None{}, +il}:
      first.start(k, i, d, cx, z, h)

# what the first block needs of the last world w, and of E
def Last(+ds: List<&2, Bk.Def>, +d: Bk.Def, -l: Dr.Loop, -w0: Dr.World, -w: Dr.World, -E: D.Env) -> Data:
  R.P5(W.World.grows(w0, w), K1.Yes(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), 1n)), W.Todos.own(W.World.todos(w), ctx(ds, d, l), E),
    W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(ds, d)),
    K1.P2({D.Info.of(D.Env.book(E), name(ds, d)) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}))

def blocks.no(-G: Type, -w0: Dr.World, -h0: Dr.Chooser, -bs: List<&2, Fl.Block>, -w: Dr.World, -h: Dr.Chooser, e: {Dr.Blocks{None{}, w0, h0} == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}) -> G:
  K1.ff(G, Equal.cong(Dr.Blocks, Bool, r => {\{Dr.Blocks: \{Some: _ => _ => _ => True{}; \{None: _ => _ => False{}; \{}}}; \{}} : @r2: Dr.Blocks -> Bool}(r), Dr.Blocks{None{}, w0, h0}, Dr.Blocks{Some{bs}, w, h}, e))

# the blocks td have the same names when the def is a loop
def own.with(td: List<&2, Dr.Todo>, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +E: D.Env, h: W.Todos.own(td, W.ctx.call(ds, d), E)) -> W.Todos.own(td, ctx(ds, d, l), E):
  match td:
    case Nil{}:
      Unit{}
    case Con{Dr.Todo{_, _}, +rest}:
      (a, b) = h
      (a, own.with(rest, ds, d, l, E, b))

# what the law says, for the first blocks r
def Ends(-r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +z: Nat, -E: D.Env, -p: Fs.Prog) -> Type:
  @+bs: List<&2, Fl.Block> -> @+w: Dr.World -> @+h: Dr.Chooser -> @+e: {Dr.Rounds.run(Dr.Drive.depth(z), ctx(ds, d, l), 1n, r) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks} -> @+own: W.Todos.own(W.World.todos(w), W.ctx.call(ds, d), E) ->
    @+u: Nat -> @+b: Fl.Block -> @has: W.Block.at(bs, u, b) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b)

def calls.at(r: Dr.Blocks, +ds: List<&2, Bk.Def>, +d: Bk.Def, +l: Dr.Loop, +z: Nat, q: Start(r, name(ds, d), W.Def.info(ds, d), W.Def.code(ds, d), ctx(ds, d, l)), +E: D.Env, +cm: W.Ctx.made(ctx(ds, d, l), E), +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(ds, d)),
  +hi: {D.Info.of(D.Env.book(E), name(ds, d)) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog) -> Ends(r, ds, d, l, z, E, p):
  -t9 = Dr.Ctx.fn(ctx(ds, d, l), 0n)
  +t4 = W.Def.code(ds, d)
  +t3 = W.Call.entry(ds, d)
  +t1 = W.Def.info(ds, d)
  +t7 = Dr.Info.ds(t1)
  +bs => +w => +h => e => +own => +u => +b => has => (+t13 = W.World.todos(w); (-t6 = W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b); (-t2 = W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, b); {\{Dr.Blocks: \{Some: +bs0 => +w0 => +h0 => (-t15 = Last(ds, d, l, w0, w, E); (-t12 = W.Todos.find(W.World.todos(w0), 1n); (-t5 = Lm.Loops(b, name(ds, d), t7, t9, w0); \{Tuple: +b0 => (-t8 = K1.P2({0n == u : Nat}, {b0 == b : Fl.Block}); \{Tuple: +eb => \{Tuple: +f => first => +e5 => Mr.rounds.done(Dr.Drive.depth(z), ctx(ds, d, l), 1n, bs0, w0, h0, t3, f, bs, w, h, e5, (%Equal.sym(List<&2, Fl.Block>, bs0, [b0], eb) : {List.length(&2, Fl.Block, _) == 1n : Nat}; {==}), E, {==}, cm, own.with(t13, ds, d, l, E, own), calls, p, u, b, has, g => e2 => calls2 => {\{Tuple: eu => eb4 => (%eu : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), _}, b); {\{Tuple: left => q32 => {\{True: h4 => \{Tuple: g4 => \{Tuple: _ => \{Tuple: own4 => \{Tuple: mine4 => _ => Mr.made.done(b, 0n, t3, ctx(ds, d, l), 1n, w, E, Wr.block.more(b, 0n, t3, ctx(ds, d, l), 1n, w0, w, g4, h4), {==}, cm, own4, calls2, mine4, p); \{}}; \{}}; \{}}; \{}}; \{False: \{Tuple: arith => q22 => +q04 => By.bool(arith, arith2 => @h2: K1.Data.if(arith2, Sigma<&2, &2, List<&2, Nt.Num>, ts => Sigma<&2, &2, Fc.Does, z5 => K1.P3({Ar.Info.arith(t1) == Some{Fc.Arith{ts, z5}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{t9, Fl.Way.run{}, Dr.Tpl.count(t3), Ma.code(name(ds, d), t1, t4, ts, z5, 1n)} : Fl.Block}, {t12 == Some{t3} : Maybe<&2, Dr.Tpl>})>>, t5) -> t2, h2 => {\{Tuple: +ts2 => \{Tuple: +z2 => \{Tuple: ha => \{Tuple: eb3 => find => \{Tuple: g2 => \{Tuple: dn => \{Tuple: own2 => \{Tuple: +mine2 => \{Tuple: hi3 => hd3 => (t3, (Ma.code(name(ds, d), t1, t4, ts2, z2, 1n), ((mine2, eb3), Ma.block.right(E, name(ds, d), t1, t4, ts2, z2, p, hi3, hd3, ha, mine2, G.own.find(t13, 1n, t3, ctx(ds, d, l), E, G.find.more(w0, w, 1n, 1n, t3, g2, dn, find), own2))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h3: Sigma<&2, &2, List<&2, Nt.Num>, ts3 => Sigma<&2, &2, Fc.Does, z3 => K1.P3({Ar.Info.arith(t1) == Some{Fc.Arith{ts3, z3}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{t9, Fl.Way.run{}, Dr.Tpl.count(t3), Ma.code(name(ds, d), t1, t4, ts3, z3, 1n)} : Fl.Block}, {t12 == Some{t3} : Maybe<&2, Dr.Tpl>})>> -> @q02: t15 -> t2}(h2, q04), h2 => {\{Tuple: +e4 => \{Tuple: +r2 => \{Tuple: +ks => \{Tuple: +u2 => \{Tuple: +v => \{Tuple: +er => \{Tuple: eb2 => \{Tuple: lk => \{Tuple: fu => fv => \{Tuple: +g3 => \{Tuple: +dn2 => \{Tuple: +own3 => \{Tuple: +mine3 => \{Tuple: hi2 => hd2 => (+k = name(ds, d); -t11 = Te.def.call(k); -t10 = Fc.Info.args(D.Info.of(D.Env.book(E), k)); +c = Dr.Def.code(t4); +t14 = Dr.Def.entry(Con{e4, r2}, c); +en = {Equal.trans(List<&2, Bool>, t7, t7, Con{e4, r2}, {==}, er) : {t7 == Con{e4, r2} : List<&2, Bool>}}; %Equal.sym(Fl.Block, b, Fl.Block{t11, Fl.Way.run{}, F.len(t7), Lf.code(k, t7, ks, u2, v)}, eb2) : W.Block.done(p, E, t11, _); %Equal.sym(List<&2, Bool>, t7, Con{e4, r2}, er) : W.Block.done(p, E, t11, Fl.Block{t11, Fl.Way.run{}, F.len(_), Lf.code(k, _, ks, u2, v)}); (t14, (Lf.code(k, Con{e4, r2}, ks, u2, v), (((%en : W.Own(E, t11, Dr.Def.entry(_, c)); mine3), Equal.cong(Nat, Fl.Block, n => Fl.Block{t11, Fl.Way.run{}, n, Lf.code(k, Con{e4, r2}, ks, u2, v)}, F.len(Con{e4, r2}), Dr.Tpl.count(t14), Equal.sym(Nat, Dr.Tpl.count(t14), F.len(Con{e4, r2}), Lf.count.is(Con{e4, r2}, c)))), +x => n => env => fs => kf => q => b => real => (+s = Equal.sym(D.Env, R.Cx.env(x), E, q); Lf.block.at(k, t4, e4, r2, ks, u2, v, p, x, n, env, fs, kf, (%s : {Cd.Def.find(D.Env.defs(_), k) == Some{t4} : Maybe<&2, Cd.Def>}; hd2), (%s : {Fc.Info.args(D.Info.of(D.Env.book(_), k)) == Con{e4, r2} : List<&2, Bool>}; (%en : {t10 == _ : List<&2, Bool>}; %Ma.ds.args(t1) : {t10 == _ : List<&2, Bool>}; %hi2 : {t10 == Fc.Info.args(_) : List<&2, Bool>}; {==})), (%er : {Te.length.of2(ks) == F.len(_) : Nat}; lk), (%s : W.Own(_, Lf.f0(k), Dr.Def.entry(Con{e4, r2}, Dr.Def.code(t4))); (%en : W.Own(E, t11, Dr.Def.entry(_, c)); mine3)), (%s : W.Own(_, Lf.fu(k, u2), Dr.Loop.tpl(k, Con{e4, r2}, ks)); (%er : W.Own(E, Lf.fu(k, u2), Dr.Loop.tpl(k, _, ks)); G.own.find(t13, 1n+u2, Dr.Loop.tpl(k, t7, ks), ctx(ds, d, l), E, G.find.more(w0, w, 1n, 1n+u2, Dr.Loop.tpl(k, t7, ks), g3, dn2, fu), own3))), (%s : W.Own(_, Lf.fu(k, v), Dr.Loop.plain(k, Con{e4, r2})); (%er : W.Own(E, Lf.fu(k, v), Dr.Loop.plain(k, _)); G.own.find(t13, 1n+v, Dr.Loop.plain(k, t7), ctx(ds, d, l), E, G.find.more(w0, w, 1n, 1n+v, Dr.Loop.plain(k, t7), g3, dn2, fv), own3))), b)))))); \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}}; \{}} : @h9: t5 -> @q03: t15 -> t2}(h2, q04))(q22); \{}}; \{}}} : @left2: Bool -> @h4: K1.Data.if(left2, W.Block.made(b, 0n, t3, ctx(ds, d, l), 1n, w0), K1.Alt(Sigma<&2, &2, List<&2, Nt.Num>, ts4 => Sigma<&2, &2, Fc.Does, z4 => K1.P3({Ar.Info.arith(t1) == Some{Fc.Arith{ts4, z4}} : Maybe<&2, Fc.Arith>}, {b == Fl.Block{t9, Fl.Way.run{}, Dr.Tpl.count(t3), Ma.code(name(ds, d), t1, t4, ts4, z4, 1n)} : Fl.Block}, {t12 == Some{t3} : Maybe<&2, Dr.Tpl>})>>, t5)) -> @+q04: t15 -> t2}(left, q32, (g, (Wr.rounds.down(Dr.Drive.depth(z), ctx(ds, d, l), 1n, bs0, w0, h0, t3, f, bs, w, h, e5), (own.with(t13, ds, d, l, E, own), (mine, (hi, hd)))))); \{}} : @h5: First(b, name(ds, d), t1, t4, ctx(ds, d, l), w0) -> t2}((%eb4 : First(_, name(ds, d), t1, t4, ctx(ds, d, l), w0); first))); \{}} : @q4: t8 -> t6}(By.bool.of(Nat.is_eq(0n, u), hit => @e3: {L.at.if(hit, b0, z6 => None{}) == Some{b} : Maybe<&2, Fl.Block>} -> t8, q3 => e3 => (K1.eq.nat(0n, u, q3), K1.some.inj(Fl.Block, b0, b, e3)), q3 => e3 => K1.none.some(Fl.Block, t8, b, e3))((%eb : {L.at(_, u) == Some{b} : Maybe<&2, Fl.Block>}; e2)))); \{}}; \{}}); \{}}))); \{None: w0 => h0 => q5 => e5 => blocks.no(t6, w0, h0, bs, w, h, e5); \{}}}; \{}} : @r3: Dr.Blocks -> @q5: Start(r3, name(ds, d), t1, t4, ctx(ds, d, l)) -> @+e5: {Dr.Rounds.run(Dr.Drive.depth(z), ctx(ds, d, l), 1n, r3) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks} -> t6}(r, q, e))))

def ctx.of(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +l: Dr.Loop, +E: D.Env, at: W.Def.at(ds, k, d), +sb: {ds == D.Env.book(E) : List<&2, Bk.Def>}) -> W.Ctx.made(ctx(ds, d, l), E):
  (k, (d, (Nt.Side.call{}, (l, ((%sb : W.Def.at(_, k, d); at), Equal.cong(List<&2, Bk.Def>, Dr.Ctx, y => Dr.Ctx.with(W.ctx.call(y, d), l), ds, D.Env.book(E), sb))))))

# what the scope of the def says of its own name
def own.loop(+ds: List<&2, Bk.Def>, +d: Bk.Def) -> Dr.Loop:
  Dr.Loop.of(Nm.Trie.get(Fc.Info, name(ds, d), Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), W.Defs.ifaces(ds)))))

# without a loop
def calls.plain(+ds: List<&2, Bk.Def>, +d: Bk.Def, +o: Dr.Oracle, +z: Nat, +E: D.Env, cm: W.Ctx.made(ctx(ds, d, own.loop(ds, d)), E), +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(ds, d)),
  +hi: {D.Info.of(D.Env.book(E), name(ds, d)) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog) ->
  Ends(Dr.Worker.run(W.Def.info(ds, d), W.Call.entry(ds, d), ctx(ds, d, own.loop(ds, d)), Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), ds, d, own.loop(ds, d), z, E, p):
  calls.at(Dr.Worker.run(W.Def.info(ds, d), W.Call.entry(ds, d), ctx(ds, d, own.loop(ds, d)), Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), ds, d, own.loop(ds, d), z,
    worker.start(W.Def.info(ds, d), name(ds, d), W.Def.code(ds, d), ctx(ds, d, own.loop(ds, d)), z, Dr.Chooser{o, Nil{}}, {==}), E, cm, mine, hi, hd, calls, p)

def calls.split(fits: Bool, ks: Maybe<&2, Dr.Kinds()>, +ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, +o: Dr.Oracle, +z: Nat, +E: D.Env, at: W.Def.at(ds, k, d), +sb: {ds == D.Env.book(E) : List<&2, Bk.Def>}, +mine: W.Own(E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}, W.Call.entry(ds, d)),
  +hi: {D.Info.of(D.Env.book(E), name(ds, d)) == Some{W.Def.info(ds, d)} : Maybe<&2, Fc.Info>}, +hd: {Cd.Def.find(D.Env.defs(E), name(ds, d)) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}, calls: W.Entries(E), +p: Fs.Prog, q: {Dr.Loop.fits(ks, Dr.Info.ds(W.Def.info(ds, d))) == fits : Bool},
  +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser, +e: {Dr.Loop.calls(fits, ks, W.Def.code(ds, d), W.Def.info(ds, d), W.ctx.call(ds, d), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +own: W.Todos.own(W.World.todos(w), W.ctx.call(ds, d), E),
  +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, name(ds, d), u}, b):
  match fits ks:
    case True{} Some{+js}:
      +t5 = W.Call.entry(ds, d)
      +t4 = W.Def.info(ds, d)
      -t3: Nt.Fn = Nt.Fn.def{Nt.Side.call{}, name(ds, d), 0n}
      +t2 = ctx(ds, d, Dr.Loop.at{js})
      +t1 = Dr.Loop.first(name(ds, d), Dr.Info.ds(t4), js, t2, Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}})
      calls.at(t1, ds, d, Dr.Loop.at{js}, z,
        {\{Dr.Blocks: \{Some: _ => _ => _ => \{Tuple: b2 => \{Tuple: e2 => \{Tuple: f => g => (b2, (e2, (f, (False{}, (False{}, g))))); \{}}; \{}}; \{}}; \{None: _ => _ => h3 => Unit{}; \{}}}; \{}} : @r2: Dr.Blocks -> @h3: Lm.Started(r2, name(ds, d), Dr.Info.ds(t4), t3, t5) -> Start(r2, name(ds, d), t4, W.Def.code(ds, d), t2)}(t1, {\{Con: x => +r => e3 => Lm.first.start(name(ds, d), x, r, js, W.Def.code(ds, d), Dr.Infos{Nm.Trie.set(Fc.Info, name(ds, d), Some{t4}, Bd.Scope.infos(Bd.Scope.of(Bd.Def.names(d), W.Defs.ifaces(ds)))), Dr.Loop.at{js}}, z, Dr.Chooser{o, Nil{}}, t5, K1.eq.nat(Te.length.of2(js), 1n+List.length(&2, Bool, r), e3)); \{Nil: e3 => K1.ff(Lm.Started(Dr.Loop.first(name(ds, d), Nil{}, js, t2, Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), name(ds, d), Nil{}, t3, t5), e3); \{}}} : @as2: List<&2, Bool> -> @e3: K1.Yes(Dr.Loop.fits(Some{js}, as2)) -> Lm.Started(Dr.Loop.first(name(ds, d), as2, js, t2, Dr.Def.world(1n, z), Dr.Chooser{o, Nil{}}), name(ds, d), as2, t3, t5)}(Dr.Info.ds(t4), q)),
        E, ctx.of(ds, k, d, Dr.Loop.at{js}, E, at, sb), mine, hi, hd, calls, p)(bs)(w)(h)(e)(own)(u)(b)(has)
    case True{} None{}:
      calls.plain(ds, d, o, z, E, ctx.of(ds, k, d, own.loop(ds, d), E, at, sb), mine, hi, hd, calls, p)(bs)(w)(h)(e)(own)(u)(b)(has)
    case False{} _:
      calls.plain(ds, d, o, z, E, ctx.of(ds, k, d, own.loop(ds, d), E, at, sb), mine, hi, hd, calls, p)(bs)(w)(h)(e)(own)(u)(b)(has)

def calls.known(+ds: List<&2, Bk.Def>, +k: List<&2, Word(8n)>, +d: Bk.Def, kn: K1.P2(W.Def.at(ds, k, d), Na.Known(ds, k, d)), +o: Dr.Oracle, +z: Nat, +bs: List<&2, Fl.Block>, +w: Dr.World, +h: Dr.Chooser,
  +e: {Dr.Def.calls(W.Def.code(ds, d), W.Def.info(ds, d), W.ctx.call(ds, d), o, z) == Dr.Blocks{Some{bs}, w, h} : Dr.Blocks}, +E: D.Env, +book: {D.Env.book(E) == ds : List<&2, Bk.Def>}, own: W.Todos.own(W.World.todos(w), W.ctx.call(ds, d), E),
  first: W.Own(E, Te.def.call(k), W.Call.entry(ds, d)), calls: W.Entries(E), +p: Fs.Prog, +u: Nat, +b: Fl.Block, has: W.Block.at(bs, u, b)) -> W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, k, u}, b):
  (at, kn1) = kn
  (+n, kn2) = kn1
  (hi, hd) = kn2
  +t1 = W.Def.info(ds, d)
  +sb = Equal.sym(List<&2, Bk.Def>, D.Env.book(E), ds, book)
  +ks = Dr.Loop.find(W.Def.code(ds, d), t1, W.ctx.call(ds, d))
  %Equal.sym(List<&2, Word(8n)>, k, name(ds, d), n) : W.Block.done(p, E, Nt.Fn.def{Nt.Side.call{}, _, u}, b)
  calls.split(Dr.Loop.fits(ks, Dr.Info.ds(t1)), ks, ds, k, d, o, z, E, at, sb,
    (%n : W.Own(E, Nt.Fn.def{Nt.Side.call{}, _, 0n}, W.Call.entry(ds, d)); first),
    (%n : {D.Info.of(D.Env.book(E), _) == Some{t1} : Maybe<&2, Fc.Info>}; (%sb : {D.Info.of(_, k) == Some{t1} : Maybe<&2, Fc.Info>}; hi)),
    (%n : {Cd.Def.find(D.Env.defs(E), _) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}; (%sb : {Cd.Def.find(Bw.Book.made(_), k) == Some{W.Def.code(ds, d)} : Maybe<&2, Cd.Def>}; hd)), calls, p, {==}, bs, w, h, e, own, u, b, has)

def W.calls.ok(ds, k, d, at, o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has):
  calls.known(ds, k, d, Na.known.at(ds, k, d, at), o, z, bs, w, h, e, E, book, own, first, calls, p, u, b, has)
