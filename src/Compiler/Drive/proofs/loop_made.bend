# Drive: the first block of a loop, as the optimizer makes it
# ===========================================================
#
# It is there before the rounds, with the templates of the two blocks that it goes to.

import Base
import ../../Code/impl.bend as Cd
import ../../Native/impl.bend as Nt
import ../../Face/impl.bend as Fc
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../impl.bend as Dr
import ./den.bend as D
import ./rel.bend as R
import ./run.bend as N
import ./run_spec.bend as W
import ./call_few.bend as F
import ./call_goes.bend as Go
import ./world_grows.bend as G
import ./world_fits.bend as Wf
import ./world_rounds.bend as Wr
import ./drive_plain.bend as Pn
import ./made_arith.bend as Ma
import ./loop_first.bend as Lf
import ../../../Shared/proofs/kit.bend as K1
import ./terms.bend as Te
import ../../Flat/proofs/terms.bend as Te2

# the block b, where w is the world after it, of the def k with the arguments ds
def Loops(-b: Fl.Block, -k: List<&2, Word(8n)>, -ds: List<&2, Bool>, -f: Nt.Fn, -w: Dr.World) -> Data:
  Sigma<&2, &2, Bool, e => Sigma<&2, &2, List<&2, Bool>, r => Sigma<&2, &2, Dr.Kinds(), ks => Sigma<&2, &2, Nat, u => Sigma<&2, &2, Nat, v =>
    R.P5({ds == Con{e, r} : List<&2, Bool>}, {b == Fl.Block{f, Fl.Way.run{}, F.len(ds), Lf.code(k, ds, ks, u, v)} : Fl.Block}, {Te.length.of2(ks) == F.len(ds) : Nat},
      {W.Todos.find(W.World.todos(w), 1n+u) == Some{Dr.Loop.tpl(k, ds, ks)} : Maybe<&2, Dr.Tpl>}, {W.Todos.find(W.World.todos(w), 1n+v) == Some{Dr.Loop.plain(k, ds)} : Maybe<&2, Dr.Tpl>})>>>>>

# r: the blocks before the rounds
def Started(r: Dr.Blocks, -k: List<&2, Word(8n)>, -ds: List<&2, Bool>, -f: Nt.Fn, -t0: Dr.Tpl) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, Fl.Block, b => K1.P3({bs == [b] : List<&2, Fl.Block>}, W.World.fits(Dr.World.plain(w, None{}), t0, 1n), Loops(b, k, ds, f, w))>
    case Dr.Blocks{None{}, _, _}:
      Unit

def two.start(u: Nat, v: Nat, +w: Dr.World, +k: List<&2, Word(8n)>, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), -d: Cd.Def, -ns: Dr.Infos, +h: Dr.Chooser, -t0: Dr.Tpl, +lk: {Te.length.of2(ks) == F.len(Con{e, r}) : Nat}, f: W.World.fits(w, t0, 1n),
  +eu: {W.find.todos(w, u) == Some{Dr.Loop.tpl(k, Con{e, r}, ks)} : Maybe<&2, Dr.Tpl>}, +ev: {W.find.todos(w, v) == Some{Dr.Loop.plain(k, Con{e, r})} : Maybe<&2, Dr.Tpl>}, lu: K1.Yes(Nat.is_le(1n, u)), lv: K1.Yes(Nat.is_le(1n, v))) ->
  Started(Dr.Loop.block(Dr.Placed{v, w}, u, ks, Dr.Ctx{Te2.def.call(k), d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Te.def.call(k), t0):
  match u v:
    case 1n+(+a) 1n+(+b):
      (Fl.Block{Te.def.call(k), Fl.Way.run{}, F.len(Con{e, r}), Lf.code(k, Con{e, r}, ks, a, b)}, ({==}, (Wr.good.of(w, t0, 1n, f), (e, (r, (ks, (a, (b, ({==}, ({==}, (lk, (eu, ev))))))))))))
    case 0n _:
      K1.ff(Started(Dr.Loop.block(Dr.Placed{v, w}, 0n, ks, Dr.Ctx{Te2.def.call(k), d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Te.def.call(k), t0), lu)
    case 1n+a 0n:
      K1.ff(Started(Dr.Loop.block(Dr.Placed{0n, w}, 1n+a, ks, Dr.Ctx{Te2.def.call(k), d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Te.def.call(k), t0), lv)

# LEMMA: the first block of a loop is this one
def first.start(+k: List<&2, Word(8n)>, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), -d: Cd.Def, -ns: Dr.Infos, +z: Nat, +h: Dr.Chooser, +t0: Dr.Tpl, +lk: {Te.length.of2(ks) == F.len(Con{e, r}) : Nat}) ->
  Started(Dr.Loop.first(k, Con{e, r}, ks, Dr.Ctx{Te2.def.call(k), d, ns}, Dr.Def.world(1n, z), h), k, Con{e, r}, Te.def.call(k), t0):
  +t2 = Dr.Loop.plain(k, Con{e, r})
  +t1 = Dr.Loop.tpl(k, Con{e, r}, ks)
  {\{Dr.Placed: +u => +w => \{Tuple: f => \{Tuple: _ => e0 => (+eu = {e0 : {W.find.todos(w, u) == Some{t1} : Maybe<&2, Dr.Tpl>}}; {\{Dr.Placed: +v => +w2 => \{Tuple: +f2 => \{Tuple: g => e02 => (+ev = {e02 : {W.find.todos(w2, v) == Some{t2} : Maybe<&2, Dr.Tpl>}}; +dn = {Wr.good.down(w2, t0, 1n, Wr.good.of(w2, t0, 1n, f2)) : K1.Yes(W.Todos.go_down(W.World.todos(w2), Dr.World.count(w2), 1n))}; +e2 = {G.find.more(w, w2, 1n, u, t1, g, dn, eu) : {W.find.todos(w2, u) == Some{t1} : Maybe<&2, Dr.Tpl>}}; two.start(u, v, w2, k, e, r, ks, d, ns, h, t0, lk, f2, e2, ev, Pn.find.from(W.World.todos(w2), Dr.World.count(w2), 1n, u, t1, dn, e2), Pn.find.from(W.World.todos(w2), Dr.World.count(w2), 1n, v, t2, dn, ev))); \{}}; \{}}; \{}} : @r22: Dr.Placed -> @p2: Wf.Placed.fits(r22, t2, t0, 1n, w) -> Started(Dr.Loop.block(r22, u, ks, Dr.Ctx{Te2.def.call(k), d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Te.def.call(k), t0)}(Dr.World.place(w, t2), Wf.place.go(w, t2, t0, 1n, f))); \{}}; \{}}; \{}} : @r12: Dr.Placed -> @p3: Wf.Placed.fits(r12, t1, t0, 1n, Dr.Def.world(1n, z)) -> Started(Dr.Loop.placed(r12, t2, ks, Dr.Ctx{Te2.def.call(k), d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Te.def.call(k), t0)}(Dr.World.place(Dr.Def.world(1n, z), t1), Wf.place.go(Dr.Def.world(1n, z), t1, t0, 1n, ({==}, (Unit{}, Unit{}))))
