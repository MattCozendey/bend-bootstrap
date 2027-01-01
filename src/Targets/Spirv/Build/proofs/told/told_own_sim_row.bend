# sim_row.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_heap.bend as OwTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_row.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Select/proofs/sim_row.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/impl.bend as Sl
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_sim_heap.bend as ShQTz
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ

def live.pages(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: OwTz.Live(own9, y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  Ow.pages.most(g, OwTz.engine(own9, y, q, max, r, g, new, old, live))

def roomy.of(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: OwTz.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Sl.Row.most())) -> Ace.Roomy(Ow.state(own9, m, r, g)):
  MeTz.roomy.regs(own9, m, r, g, Me9.cap.of(Hp.Eng.pages(g), live.pages(own9, y, q, max, r, g, new, old, live)), Me9.lo.of(Gc.Regs.hp(r), OwTz.low.of(own9, y, fine, q, max, r, g, new, old, live)),
    Me9.end.of(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g)), Ow.Top(g), Ow.pages(g), K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Ow.Top(g), Me9.room.most(y, r, room), L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), OwTz.top.of(own9, y, fine, q, max, r, g, new, old, live)))))

def roomy(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most())) -> Ace.Roomy(SsQ.Here.state(own9, h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +e = {{==} : {Ow.state(own9, m, r, g) == SsQ.Here.state(own9, Ss.Here{m, r, g, new, old}) : Nt.State}}
      %e : Ace.Roomy(_)
      roomy.of(own9, y, layout, q, max, m, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), room)

def reads.cell(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +zs: Gc.Tree, +w: Nt.Wd, +u: Nt.State, +d: {Nt.Cell.is_data(t, v) == True{} : Bool}, +le: Gc.Le(Nv.Wds.length(v), Sl.Row.most()),
  +c: {Nt.State.cell(SsQ.Here.state(own9, h), t, v) == Nt.Made{w, u} : Nt.Made}, m: ShQTz.Made.here(own9, x, h, t, v, zs)) -> SsQTz.Gives(own9, x, Sl.Row.most(), h, Gc.Tree.cell{t, True{}, zs}, Nt.Res.ret{w, u}):
  (+b, (+i, (e, (live, (after, holds))))) = m
  +q = {Equal.trans(Nt.Made, Nt.Made{w, u}, Nt.State.cell(SsQ.Here.state(own9, h), t, v), Nt.Made{b, SsQ.Here.state(own9, i)}, Equal.sym(Nt.Made, Nt.State.cell(SsQ.Here.state(own9, h), t, v), Nt.Made{w, u}, c), e) : {Nt.Made{w, u} == Nt.Made{b, SsQ.Here.state(own9, i)} : Nt.Made}}
  (b, (i, (Equal.cong(Nt.Made, Nt.Res, y => Nt.Res.ret{Me9.made.word(y), Me9.made.state(y)}, Nt.Made{w, u}, Nt.Made{b, SsQ.Here.state(own9, i)}, q), (live, (MeTz.after.up(own9, Sl.Row.most(), h, i, Nv.Wds.length(v), le, after),
    (%d : SsQ.Here.holds(own9, i, Gc.Tree.cell{t, _, zs}, b); holds))))))

def row.make(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), row: A.Row.is(r, v)) ->
  ShQTz.Made.here(own9, x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v)):
  (+lo, +hi) = sh
  (+len, +each) = row
  +e = {Equal.sym(Nat, Nv.Wds.length(v), r, len) : {r == Nv.Wds.length(v) : Nat}}
  +n = Nv.Wds.length(v)
  +hi2 = {(%e : Gc.Le(_, Sl.Row.most()); hi) : Gc.Le(n, Sl.Row.most())}
  ShQTz.cell(own9, x, fine, h, live, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), MeTz.row.all(own9, h, v, each), Unit{}, (e, ((%e : Gc.Le(1n, _); lo), K.le.trans(n, Sl.Row.most(), 15n, hi2, {==}))), Me9.room.down(h, Sl.Row.most(), n, hi2, room))

def reads.row(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, +sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), +row: A.Row.is(r, v), +o: Nt.Res, reads: Ace.Reads(A.Sh{k, r, True{}}, v, SsQ.Here.state(own9, h), o)) ->
  SsQTz.Gives(own9, x, Sl.Row.most(), h, A.Row.tree(A.Sh{k, r, True{}}, v), o):
  (_, +hi) = sh
  (+len, +each) = row
  (+w, (+u, (+c, er))) = reads
  %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : SsQTz.Gives(own9, x, Sl.Row.most(), h, Gc.Tree.cell{Nt.Cell.ctor{k, r}, True{}, A.Row.leaves(v)}, _)
  reads.cell(own9, x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), w, u, Equal.trans(Bool, Nt.Cell.is_data(Nt.Cell.ctor{k, r}, v), Nt.Wd.all_data(v), True{}, Ace.data.ctor(k, r, v), Me9.row.data(v, each)), (%Equal.sym(Nat, Nv.Wds.length(v), r, len) : Gc.Le(_, Sl.Row.most()); hi), c,
    row.make(own9, x, fine, h, live, room, k, r, v, sh, row))

def reads(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), +row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, SsQ.Here.state(own9, h), o)) -> SsQTz.Gives(own9, x, Sl.Row.most(), h, A.Row.tree(t, v), o):
  match t:
    case A.Sh{+k, +n, False{}}:
      +w = A.Row.head(v)
      (w, (h, (r, (live, (MeTz.after.up(own9, Sl.Row.most(), h, h, 0n, {==}, ShQ.after.refl(own9, h)), MeTz.leaf.holds(own9, h, w, Me9.scalar.plain(w, Me9.head.fine(n, v, Me9.one.some(k, n, False{}, sh), row))))))))
    case A.Sh{+k, +n, True{}}:
      reads.row(own9, x, fine, h, live, room, k, n, v, Me9.row.shape(k, n, sh), row, o, r)
