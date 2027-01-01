# gc_heap.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/told/told_gc_spec.bend as SpTzc
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv

def Live(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +r: Sp.Regs, +g: MeTz.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>) -> Data:
  Sp.And(Sp.Heap(y, MeTz.State.of(Nil{}, r, g), r, new, old), Sp.And(SpTzc.Lim.fits(y, q, MeTz.State.of(Nil{}, r, g), r), {MeTz.Eng.max(g) == max : Nat}))

law load:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: MeTz.Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +t: Nt.Cell
  for +d: Bool
  for +xs: Sp.Tree
  for +w: Nt.Wd
  for +holds: Sp.Holds(Sp.Tree.cell{t, d, xs}, m, new, old, w)
  for +i: Nat
  for +x: Sp.Tree
  for +at: {MeTz.Tree.at(xs, i) == Some{x} : Maybe<&2, Sp.Tree>}
  exs v: Nt.Wd
  Sp.And({Nt.Mem.load(m, MeTz.Eng.pages(g), w, i) == Some{v} : Maybe<&2, Nt.Wd>},
    Sp.Alt(Sp.Holds(x, m, new, old, v), Sp.And({t == Nt.Cell.frame{} : Nt.Cell}, {x == Sp.Tree.leaf{v} : Sp.Tree})))

law up:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +r: Sp.Regs
  for +g: MeTz.Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +a: Nat
  for +past: Sp.Le(Sp.Regs.hp(r), a)
  for +room: Sp.Le(a, MeTz.Regs.most(y, r))
  Live(y, q, max, MeTz.Regs.at(r, a), g, new, old)

law up.cell:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +r: Sp.Regs
  for +g: MeTz.Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +n: Nat
  for +some: Sp.Le(1n, n)
  for +a: Nat
  for +past: Sp.Le(Nat.add(n, Sp.Regs.hp(r)), a)
  for +room: Sp.Le(a, MeTz.Regs.most(y, r))
  Live(y, q, max, MeTz.Regs.at(r, a), g, MeTz.New.add(MeTz.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, new), MeTz.Old.add(MeTz.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), n}, old))

law up.holds:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: MeTz.Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +t: Nt.Cell
  for +d: Bool
  for +xs: Sp.Tree
  for +holds: Sp.Holds.list(xs, m, new, old, Sp.Regs.hp(r))
  for +size: {Nt.Op.size.of(t, Nt.Mem.get(m, Sp.Regs.hp(r))) == Some{Nt.Wd.num{Sp.Tree.count(xs)}} : Maybe<&2, Nt.Wd>}
  for +some: Sp.Le(1n, Sp.Tree.count(xs))
  for +u: Bool
  Sp.Holds(Sp.Tree.cell{t, d, xs}, m, MeTz.New.add(MeTz.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, new),
    MeTz.Old.add(MeTz.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Sp.Tree.count(xs)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), u})

def Cell.made(+y: Rt.Layout, +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: MeTz.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>,
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree) -> Data:
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +small = MeTz.Regs.is_small(y, r)
  +new2 = MeTz.New.add(small, Sp.Spot{a, n}, new)
  +old2 = MeTz.Old.add(small, Sp.Spot{a, n}, old)
  +m2 = Nt.Mem.put(ws, m, a)
  +r2 = MeTz.Regs.at(r, Nat.add(n, a))
  +d = Nt.Cell.is_data(t, ws)
  Sp.And({Nt.State.cell(MeTz.State.of(m, r, g), t, ws) == Nt.Made{Nt.Wd.ptr{t, d, a, True{}}, MeTz.State.of(m2, r2, g)} : Nt.Made},
    Sp.And(Live(y, q, max, r2, g, new2, old2), Sp.And(MeTz.Keeps(m, new, old, m2, new2, old2),
      Sp.Holds(Sp.Tree.cell{t, d, xs}, m2, new2, old2, Nt.Wd.ptr{t, d, a, True{}}))))

law cell:
  for +y: Rt.Layout
  for +fine: Sp.Layout.fine(y)
  for +q: Sp.Lim
  for +max: Nat
  for +m: List<&2, Nt.Wd>
  for +r: Sp.Regs
  for +g: MeTz.Eng
  for +new: List<&2, Sp.Spot>
  for +old: List<&2, Sp.Spot>
  for +live: Live(y, q, max, r, g, new, old)
  for +t: Nt.Cell
  for +ws: List<&2, Nt.Wd>
  for +xs: Sp.Tree
  for +holds: Sp.Holds.all(xs, m, new, old, ws)
  for +shape: MeTz.Cell.shape(t, ws)
  for +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), MeTz.Regs.most(y, r))
  Cell.made(y, q, max, m, r, g, new, old, t, ws, xs)
