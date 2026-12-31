# sim_heap.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as Me0
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Flow/impl.bend as Fl
import ../../../../../Compiler/Flow/spec.bend as Fs

def load.cell(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: Me0.Here.cell(own9, h, t, d, zs, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Me9.Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v))):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      %Equal.sym(Maybe<&2, Nt.Wd>, Gv9.Exp.run(own9, e, ls, m, Ow.regs(own9, r), Hp.Eng.pages(g)), Some{w}, has) :
        Hp.Ex(Nt.Wd, v => Gc.And({Gv9.Exp.load.run(own9, m, Hp.Eng.pages(g), _, i) == Some{v} : Maybe<&2, Nt.Wd>}, Ow.Holds(own9, z, m, new, old, v)))
      Me0.load.of(own9, z, m, new, old, t, Gv9.Mem.load(own9, m, Hp.Eng.pages(g), w, i), value,
        Gv9.load(own9, y, layout, q, max, m, r, g, new, old, Me0.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, d, zs, w, holds, i, z, at))

def load(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, no: {Ah.Cell.is_solid(t) == True{} : Bool}, +d: Bool, +zs: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, Gc.Tree.cell{t, d, zs}, w), +i: Nat, +z: Gc.Tree,
  at: {Hp.Tree.at(zs, i) == Some{z} : Maybe<&2, Gc.Tree>}, value: Ss.T(Me9.Is.value(z)), +e: Nt.Exp, +ls: List<&2, Nt.Wd>, has: {Gv9.State.exp(own9, SsQ.Here.state(own9, h), e, ls) == Some{w} : Maybe<&2, Nt.Wd>}) ->
  Hp.Ex(Nt.Wd, v => Gc.And({Gv9.State.exp(own9, SsQ.Here.state(own9, h), Nt.Exp.load{e, i}, ls) == Some{v} : Maybe<&2, Nt.Wd>}, SsQ.Here.holds(own9, h, z, v))):
  load.cell(own9, x, fine, h, live, t, d, zs, w, Me0.solid(own9, h, t, no, d, zs, w, holds), i, z, at, value, e, ls, has)

def Made.here(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree) -> Data:
  Hp.Ex(Nt.Wd, w => Hp.Ex(Ss.Here, k => Gc.And({Gv9.State.cell(own9, SsQ.Here.state(own9, h), t, ws) == Nt.Made{w, SsQ.Here.state(own9, k)} : Nt.Made},
    Gc.And(SsQ.Here.live(own9, x, k), Gc.And(SsQ.Here.after(own9, Nv.Wds.length(ws), h, k), SsQ.Here.holds(own9, k, Gc.Tree.cell{t, Nt.Cell.is_data(t, ws), zs}, w))))))

def made.state(+own9: Ow.Own, +y: Rt.Layout, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +t: Nt.Cell, +ws: List<&2, Nt.Wd>,
  e: {Gv9.State.cell(own9, Ow.state(own9, m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Gc.Regs.hp(r), True{}}, Ow.state(own9, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.Regs.at(r, Nat.add(Nv.Wds.length(ws), Gc.Regs.hp(r))), g)} : Nt.Made}) ->
  {Gv9.State.cell(own9, SsQ.Here.state(own9, Ss.Here{m, r, g, new, old}), t, ws) == Nt.Made{Nt.Wd.ptr{t, Nt.Cell.is_data(t, ws), Gc.Regs.hp(r), True{}}, SsQ.Here.state(own9, Me0.Here.made(own9, y, m, r, g, new, old, ws))} : Nt.Made}:
  e

def cell.of(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>,
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +low: Gc.Le(4n, Gc.Regs.hp(r)), +flats: Ow.Flats(own9, m, max), made: Gv9.Cell.made(own9, y, q, max, m, r, g, new, old, t, ws, zs)) -> Made.here(own9, Ss.Fix{y, q, max, st, ps}, Ss.Here{m, r, g, new, old}, t, ws, zs):
  (e, (live, (+keeps, holds))) = made
  +d = Nt.Cell.is_data(t, ws)
  (Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, (Me0.Here.made(own9, y, m, r, g, new, old, ws),
    (made.state(own9, y, m, r, g, new, old, t, ws, e), (Me0.made.live(own9, y, q, max, st, ps, m, r, g, new, old, ws, live, Ow.flats.next(own9, m, new, old, Nt.Mem.put(ws, m, Gc.Regs.hp(r)), Hp.New.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, new), Hp.Old.add(Ow.small(own9, y, r), Gc.Spot{Gc.Regs.hp(r), Nv.Wds.length(ws)}, old), max, keeps, flats, Ah.flats.put(ws, m, Gc.Regs.hp(r), max, low, Ow.flats.arr(own9, m, max, flats)))), (Me0.made.after(own9, y, m, r, g, new, old, ws, keeps),
      Me0.made.holds(own9, y, m, r, g, new, old, ws, Gc.Tree.cell{t, d, zs}, Nt.Wd.ptr{t, d, Gc.Regs.hp(r), True{}}, holds))))))

def cell(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +zs: Gc.Tree, +holds: SsQ.Here.all(own9, h, zs, ws), +fr9: Ow.Fresh(own9, t, zs), +shape: Hp.Cell.shape(t, ws),
  +room: Ss.Here.room(h, Nv.Wds.length(ws))) -> Made.here(own9, x, h, t, ws, zs):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      cell.of(own9, y, q, max, st, ps, m, r, g, new, old, t, ws, zs, Ow.low.of(own9, y, layout, q, max, r, g, new, old, Me0.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live)), Me0.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live), Gv9.cell(own9, y, layout, q, max, m, r, g, new, old, Me0.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), t, ws, zs, holds, fr9, shape, Me9.cell.most(y, r, Nv.Wds.length(ws), room)))
