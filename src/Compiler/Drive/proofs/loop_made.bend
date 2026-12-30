# Drive: the first block of a loop, as the optimizer makes it
# ===========================================================
#
# It is there before the rounds, with the templates of the two blocks that it goes to.

import Base
import ../../shared.bend as Cfg
import ../../Code/impl.bend as Cd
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
import ./call_few.bend as F
import ./call_goes.bend as Go
import ./world_grows.bend as G
import ./world_fits.bend as Wf
import ./world_rounds.bend as Wr
import ./drive_plain.bend as Pn
import ./made_arith.bend as Ma
import ./loop_first.bend as Lf

# the block b, where w is the world after it, of the def k with the arguments ds
def Loops(-b: Fl.Block, -k: List<&2, Word(8n)>, -ds: List<&2, Bool>, -f: Nt.Fn, -w: Dr.World) -> Data:
  Sigma<&2, &2, Bool, e => Sigma<&2, &2, List<&2, Bool>, r => Sigma<&2, &2, Dr.Kinds(), ks => Sigma<&2, &2, Nat, u => Sigma<&2, &2, Nat, v =>
    R.P5({ds == Con{e, r} : List<&2, Bool>}, {b == Fl.Block{f, Fl.Way.run{}, F.len(ds), Lf.code(k, ds, ks, u, v)} : Fl.Block}, {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(ds) : Nat},
      {W.Todos.find(W.World.todos(w), 1n+u) == Some{Dr.Loop.tpl(k, ds, ks)} : Maybe<&2, Dr.Tpl>}, {W.Todos.find(W.World.todos(w), 1n+v) == Some{Dr.Loop.plain(k, ds)} : Maybe<&2, Dr.Tpl>})>>>>>

# r: the blocks before the rounds
def Started(r: Dr.Blocks, -k: List<&2, Word(8n)>, -ds: List<&2, Bool>, -f: Nt.Fn, -t0: Dr.Tpl) -> Data:
  match r:
    case Dr.Blocks{Some{bs}, w, _}:
      Sigma<&2, &2, Fl.Block, b => R.P3({bs == [b] : List<&2, Fl.Block>}, W.World.fits(Dr.World.plain(w, None{}), t0, 1n), Loops(b, k, ds, f, w))>
    case Dr.Blocks{None{}, _, _}:
      Unit

def two.start(u: Nat, v: Nat, +w: Dr.World, +k: List<&2, Word(8n)>, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), -d: Cd.Def, -ns: Dr.Infos, +h: Dr.Chooser, -t0: Dr.Tpl, +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(Con{e, r}) : Nat}, f: W.World.fits(w, t0, 1n),
  +eu: {W.Todos.find(W.World.todos(w), u) == Some{Dr.Loop.tpl(k, Con{e, r}, ks)} : Maybe<&2, Dr.Tpl>}, +ev: {W.Todos.find(W.World.todos(w), v) == Some{Dr.Loop.plain(k, Con{e, r})} : Maybe<&2, Dr.Tpl>}, lu: R.True(Nat.is_le(1n, u)), lv: R.True(Nat.is_le(1n, v))) ->
  Started(Dr.Loop.block(Dr.Placed{v, w}, u, ks, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, t0):
  match u v:
    case 1n+(+a) 1n+(+b):
      (Fl.Block{Nt.Fn.def{Nt.Side.call{}, k, 0n}, Fl.Way.run{}, F.len(Con{e, r}), Lf.code(k, Con{e, r}, ks, a, b)}, ({==}, (Wr.good.of(w, t0, 1n, f), (e, (r, (ks, (a, (b, ({==}, ({==}, (lk, (eu, ev))))))))))))
    case 0n _:
      K.ff(Started(Dr.Loop.block(Dr.Placed{v, w}, 0n, ks, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, t0), lu)
    case 1n+a 0n:
      K.ff(Started(Dr.Loop.block(Dr.Placed{0n, w}, 1n+a, ks, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, t0), lv)

# r: where the plain version is, u: where the block is that knows the kinds
def block.start(r2: Dr.Placed, +u: Nat, +w1: Dr.World, +k: List<&2, Word(8n)>, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), -d: Cd.Def, -ns: Dr.Infos, +h: Dr.Chooser, +t0: Dr.Tpl, +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(Con{e, r}) : Nat},
  +eu: {W.Todos.find(W.World.todos(w1), u) == Some{Dr.Loop.tpl(k, Con{e, r}, ks)} : Maybe<&2, Dr.Tpl>}, p: Wf.Placed.fits(r2, Dr.Loop.plain(k, Con{e, r}), t0, 1n, w1)) ->
  Started(Dr.Loop.block(r2, u, ks, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, t0):
  match r2:
    case Dr.Placed{+v, +w}:
      match p:
        case (+f, (g, e0)):
          +ev = {e0 : {W.Todos.find(W.World.todos(w), v) == Some{Dr.Loop.plain(k, Con{e, r})} : Maybe<&2, Dr.Tpl>}}
          +dn = {Wr.good.down(w, t0, 1n, Wr.good.of(w, t0, 1n, f)) : R.True(W.Todos.go_down(W.World.todos(w), Dr.World.count(w), 1n))}
          +e2 = {G.find.more(w1, w, 1n, u, Dr.Loop.tpl(k, Con{e, r}, ks), g, dn, eu) : {W.Todos.find(W.World.todos(w), u) == Some{Dr.Loop.tpl(k, Con{e, r}, ks)} : Maybe<&2, Dr.Tpl>}}
          two.start(u, v, w, k, e, r, ks, d, ns, h, t0, lk, f, e2, ev, Pn.find.from(W.World.todos(w), Dr.World.count(w), 1n, u, Dr.Loop.tpl(k, Con{e, r}, ks), dn, e2), Pn.find.from(W.World.todos(w), Dr.World.count(w), 1n, v, Dr.Loop.plain(k, Con{e, r}), dn, ev))

def placed.start(~limits: Cfg.Limits, r1: Dr.Placed, -w0: Dr.World, +k: List<&2, Word(8n)>, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), -d: Cd.Def, -ns: Dr.Infos, +h: Dr.Chooser, +t0: Dr.Tpl, +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(Con{e, r}) : Nat}, p: Wf.Placed.fits(r1, Dr.Loop.tpl(k, Con{e, r}, ks), t0, 1n, w0)) ->
  Started(Dr.Loop.placed(~limits, r1, Dr.Loop.plain(k, Con{e, r}), ks, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}, F.len(Con{e, r}), h), k, Con{e, r}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, t0):
  match r1:
    case Dr.Placed{+u, +w}:
      match p:
        case (f, (_, e0)):
          +eu = {e0 : {W.Todos.find(W.World.todos(w), u) == Some{Dr.Loop.tpl(k, Con{e, r}, ks)} : Maybe<&2, Dr.Tpl>}}
          block.start(Dr.World.place(~limits, w, Dr.Loop.plain(k, Con{e, r})), u, w, k, e, r, ks, d, ns, h, t0, lk, eu, Wf.place.go(~limits, w, Dr.Loop.plain(k, Con{e, r}), t0, 1n, f))

# LEMMA: the first block of a loop is this one
def first.start(~limits: Cfg.Limits, +k: List<&2, Word(8n)>, +e: Bool, +r: List<&2, Bool>, +ks: Dr.Kinds(), -d: Cd.Def, -ns: Dr.Infos, +z: Nat, +h: Dr.Chooser, +t0: Dr.Tpl, +lk: {List.length(&2, Maybe<&2, Nt.Num>, ks) == F.len(Con{e, r}) : Nat}) ->
  Started(Dr.Loop.first(~limits, k, Con{e, r}, ks, Dr.Ctx{Nt.Home.def{Nt.Side.call{}, k}, d, ns}, Dr.Def.world(1n, z), h), k, Con{e, r}, Nt.Fn.def{Nt.Side.call{}, k, 0n}, t0):
  placed.start(~limits, Dr.World.place(~limits, Dr.Def.world(1n, z), Dr.Loop.tpl(k, Con{e, r}, ks)), Dr.Def.world(1n, z), k, e, r, ks, d, ns, h, t0, lk, Wf.place.go(~limits, Dr.Def.world(1n, z), Dr.Loop.tpl(k, Con{e, r}, ks), t0, 1n, ({==}, (Unit{}, Unit{}))))
