# gc_new.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_gc_heap.bend as HpTz
import ../../../../../Compiler/Runtime/proofs/gc_new.bend as MeTz
import ./told_gc_write.bend as WrTz
import ./told_gc_cells.bend as CeTz
import ../../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Sp
import ../../../../../Compiler/Runtime/proofs/gc_size.bend as Z
import ../../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp

def cell.test(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +holds: Sp.Holds.all(xs, m, new, old, ws), +shape: Hp.Cell.shape(t, ws), +room: Sp.Le(Nat.add(Nv.Wds.length(ws), Sp.Regs.hp(r)), Hp.Regs.most(y, r))) ->
  {MeTz.Cell.test(r, g, t, ws) == True{} : Bool}:
  +n = Nv.Wds.length(ws)
  +fit = WrTz.live.fit(y, q, max, r, g, new, old, live)
  +a = Nat.is_lt(Nt.Flat.at(), Sp.Regs.hp(r))
  +b = Nat.is_le(Nat.add(n, Sp.Regs.hp(r)), Nat.mul(Hp.Eng.pages(g), Nt.Page.words()))
  K.and.i(Bool.and(a, b), Nt.Cell.fits(t, n, ws),
    K.and.i(a, b, K.le.lt(Nt.Flat.at(), Sp.Regs.hp(r), K.le.trans(2n, 4n, Sp.Regs.hp(r), {==}, Ce.low.of(y, fine, r, new, old, fit))),
      (%CeTz.ended(y, q, max, r, g, new, old, live) : {Nat.is_le(Nat.add(n, Sp.Regs.hp(r)), _) == True{} : Bool};
        K.le.trans(Nat.add(n, Sp.Regs.hp(r)), Hp.Regs.most(y, r), Sp.Regs.end(r), room, L.snd(Sp.Le(4n, Sp.Regs.end(r)), Sp.Le(Hp.Regs.most(y, r), Sp.Regs.end(r)), Ce.end.of(y, fine, r, new, old, fit)))
        : {b == True{} : Bool})),
    Z.shape.fits(t, ws, Z.all.flagged(xs, m, new, old, ws, holds), shape))

def cell.holds(+y: Rt.Layout, +fine: Sp.Layout.fine(y), +q: Sp.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Sp.Regs, +g: Hp.Eng, +new: List<&2, Sp.Spot>, +old: List<&2, Sp.Spot>, +live: HpTz.Live(y, q, max, r, g, new, old),
  +t: Nt.Cell, +d: Bool, +ws: List<&2, Nt.Wd>, +xs: Sp.Tree, +held: Sp.Holds.all(xs, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), new, old, ws), sized: Z.Sized(t, Z.len(ws), Z.first(ws)),
  +cnt: {Nv.Wds.length(ws) == Sp.Tree.count(xs) : Nat}) ->
  Sp.Holds(Sp.Tree.cell{t, d, xs}, Nt.Mem.put(ws, m, Sp.Regs.hp(r)), Hp.New.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, new),
    Hp.Old.add(Hp.Regs.is_small(y, r), Sp.Spot{Sp.Regs.hp(r), Nv.Wds.length(ws)}, old), Nt.Wd.ptr{t, d, Sp.Regs.hp(r), True{}}):
  (+some, size) = sized
  +a = Sp.Regs.hp(r)
  +m2 = Nt.Mem.put(ws, m, a)
  +small = Hp.Regs.is_small(y, r)
  %Equal.sym(Nat, Nv.Wds.length(ws), Sp.Tree.count(xs), cnt) : Sp.Holds(Sp.Tree.cell{t, d, xs}, m2, Hp.New.add(small, Sp.Spot{a, _}, new), Hp.Old.add(small, Sp.Spot{a, _}, old), Nt.Wd.ptr{t, d, a, True{}})
  HpTz.up.holds(y, fine, q, max, m2, r, g, new, old, live, t, d, xs, MeTz.cell.list(m, new, old, ws, xs, a, cnt, held), MeTz.cell.size(t, m, ws, Sp.Tree.count(xs), a, cnt, some, size),
    MeTz.cell.some(Sp.Tree.count(xs), Nv.Wds.length(ws), cnt, some), True{})

def HpTz.cell(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, holds, shape, room):
  +a = Sp.Regs.hp(r)
  +n = Nv.Wds.length(ws)
  +m2 = Nt.Mem.put(ws, m, a)
  +small = Hp.Regs.is_small(y, r)
  +p = {Sp.Spot{a, n} : Sp.Spot}
  +fit = WrTz.live.fit(y, q, max, r, g, new, old, live)
  +k1 = MeTz.cell.keeps(y, fine, m, r, new, old, fit, ws, room)
  +sized = Z.shape.size(t, ws, shape)
  +some = L.fst(Sp.Le(1n, n), {Nt.Op.size.of(t, Z.first(ws)) == Some{Nt.Wd.num{Z.len(ws)}} : Maybe<&2, Nt.Wd>}, sized)
  (MeTz.cell.run(m, r, g, t, ws, cell.test(y, fine, q, max, m, r, g, new, old, live, t, ws, xs, holds, shape, room)),
    (HpTz.up.cell(y, fine, q, max, r, g, new, old, live, n, some, Nat.add(n, a), K.le.refl(Nat.add(n, a)), room),
      (Hp.keeps.trans(m, new, old, m2, new, old, m2, Hp.New.add(small, p, new), Hp.Old.add(small, p, old), k1, Ce.keeps.add(small, p, m2, new, old)),
        cell.holds(y, fine, q, max, m, r, g, new, old, live, t, Nt.Cell.is_data(t, ws), ws, xs, Hp.keep.all(xs, m, new, old, m2, new, old, k1, ws, holds), sized, Hp.holds.count(xs, m, new, old, ws, holds)))))

def HpTz.load(y, fine, q, max, m, r, g, new, old, live, t, d, xs, w, holds, i, x, at):
  MeTz.load.of(y, fine, m, r, Hp.Eng.pages(g), new, old, WrTz.live.fit(y, q, max, r, g, new, old, live), CeTz.ended(y, q, max, r, g, new, old, live), t, d, xs, w, Kp.cell.inv(t, d, xs, m, new, old, w, holds), i, x, at)
