# sim_heap.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ./sim_spec.bend as SsQ
import ../../../Runtime/impl.bend as Rt
import ../../../Flow/impl.bend as Fl
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../sim_spec.bend as Ss
import ../../../Native/impl.bend as Nt
import ../../../Flow/spec.bend as Fs
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_alive.bend as Al
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../sim_heap.bend as Me9
import ../../../Runtime/proofs/arr_alive.bend as Aa
import ../../../Native/proofs/view.bend as Nv

def live.out(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: SsQ.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Al.Alive(y, q, max, r, g, new, old):
  ((a, b), _) = live
  (a, b)

def live.flats(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: SsQ.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old})) -> Ah.Flats(m, max):
  (_, (+ds, f)) = live
  (ds, f)

def live.in(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -st: List<&2, Fl.Block>, -ps: List<&2, Fs.Part>, -m: List<&2, Nt.Wd>, -r: Gc.Regs, -g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>,
  live: Al.Alive(y, q, max, r, g, new, old), flats: Ah.Flats(m, max)) -> SsQ.Here.live(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}):
  (a, b) = live
  (+ds, f) = flats
  ((a, b), (ds, f))

def tight.live(-x: Ss.Fix, -h: Ss.Here, t: SsQ.Here.tight(x, h)) -> SsQ.Here.live(x, h):
  (live, _) = t
  live

def load.cell(x: Ss.Fix, fine: SsQ.Fix.fine(x), h: Ss.Here, live: SsQ.Here.live(x, h), +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Me9.Here.cell(h, t, d, zs, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Me9.Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Nt.Exp.run(e, ls, m, Gc.Regs.words(r), Hp.Eng.pages(g)), Some{w}, has) :
        Hp.Ex(Nt.Wd, v => Gc.And({Nt.Exp.load.run(m, Hp.Eng.pages(g), _, i) == Some{v} : Maybe<&2, Nt.Wd>}, Ah.Holds(z, m, new, old, v)))
      Me9.load.of(z, m, new, old, t, Nt.Mem.load(m, Hp.Eng.pages(g), w, i), value,
        Aa.load(y, layout, q, max, m, r, g, new, old, live.out(y, q, max, st, ps, m, r, g, new, old, live), t, d, zs, w, holds, i, z, at))

def load(x: Ss.Fix, fine: SsQ.Fix.fine(x), +h: Ss.Here, live: SsQ.Here.live(x, h), +t: Nt.Cell, no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Ss.Here.holds(h, Gc.Tree.cell{t, d, zs}, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Me9.Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Nt.State.exp(Ss.Here.state(h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Nt.State.exp(Ss.Here.state(h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, Ss.Here.holds(h, z, v))):
  load.cell(x, fine, h, live, t, d, zs, w, Me9.solid(h, t, no, d, zs, w, holds), i, z, at, value, e, ls, has)

def Made.here(+x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, k => Gc.And({Nt.State.cell(Ss.Here.state(h), t, ws) == Nt.Made{w, Ss.Here.state(k)} : Nt.Made},
    Gc.And(SsQ.Here.live(x, k), Gc.And(Ss.Here.after(Nv.Wds.length(ws), h, k), Ss.Here.holds(k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w))))))

def made.live(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +ws: List<&2, Nt.Wd>,
  live: Al.Alive(y, q, max, Hp.Regs.at(r, Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r))), g, Hp.New.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new),
    Hp.Old.add(Hp.Regs.is_small(y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old)), flats: Ah.Flats(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), max)) -> SsQ.Here.live(Ss.Fix{y, q, max, st, ps}, Me9.Here.made(y, m, r, g, new, old, ws)):
  (a, b) = live
  (+ds, f) = flats
  ((a, b), (ds, f))

def cell.of(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, flats: Ah.Flats(Nt.Mem.put(ws, m, Gc.Regs.hp(r)), max), made: Aa.Cell.made(y, q, max, m, r, g, new, old, t, ws, zs)) -> Made.here(Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, t, ws, zs):
  (e, (live, (keeps, holds))) = made
  +d = Nt.Cell.is_data(t, ws)
  (Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, (Me9.Here.made(y, m, r, g, new, old, ws),
    (Me9.made.state(y, m, r, g, new, old, t, ws, e), (made.live(y, q, max, st, ps, m, r, g, new, old, ws, live, flats), (Me9.made.after(y, m, r, g, new, old, ws, keeps),
      Me9.made.holds(y, m, r, g, new, old, ws, Gc.Tree.cell{t, d, zs}, Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, holds))))))

def cell(x: Ss.Fix, fine: SsQ.Fix.fine(x), h: Ss.Here, +live: SsQ.Here.live(x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: Ss.Here.all(h, zs, ws), +shape: Hp.Cell.shape(t, ws),
  +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Made.here(x, h, t, ws, zs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      cell.of(y, q, max, st, ps, m, r, g, new, old, t, ws, zs, Ah.flats.put(ws, m, Gc.Regs.hp(r), max, Aa.low.hp(y, layout, q, max, r, g, new, old, live.out(y, q, max, st, ps, m, r, g, new, old, live)), live.flats(y, q, max, st, ps, m, r, g, new, old, live)), Aa.cell(y, layout, q, max, m, r, g, new, old, live.out(y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, holds, shape, Me9.cell.most(y, r, Nv.Wds.length(ws), room)))
