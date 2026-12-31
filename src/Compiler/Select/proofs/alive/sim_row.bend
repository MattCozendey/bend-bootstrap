# sim_row.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Runtime/proofs/gc_lin.bend as L
import ../../../Runtime/proofs/gc_alive.bend as Al
import ../sim_row.bend as Me9
import ../../impl.bend as Sl
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/arr_cell.bend as Ace
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ../sim_spec.bend as Ss
import ../../../Native/proofs/view.bend as Nv
import ../../../Runtime/proofs/arr_spec.bend as A
import ../sim_heap.bend as Sh

def live.pages(-y: Rt.Layout, -q: Gc.Lim, -max: Nat, -r: Gc.Regs, +g: Hp.Eng, -new: List<&2, Gc.Spot>, -old: List<&2, Gc.Spot>, live: Al.Alive(y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  (_, ((a, b), _)) = live
  L.tr(Hp.Eng.pages(g), Hp.Eng.max(g), U32.to_nat(Gc.Pages.most()), a, Ft.upto.le(Hp.Eng.max(g), Gc.Pages.most(), b))

def roomy.of(+y: Rt.Layout, +fine: Al.Fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Al.Alive(y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Sl.Row.most())) -> Ace.Roomy(Hp.State.of(m, r, g)):
  +fit = Al.fit(y, q, max, r, g, new, old, live)
  Me9.roomy.regs(m, r, g, Me9.cap.of(Hp.Eng.pages(g), live.pages(y, q, max, r, g, new, old, live)), Me9.lo.of(Gc.Regs.hp(r), Al.low.of(y, Al.Top(g), fine, r, new, old, fit)),
    Me9.end.of(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g)), Al.Top(g), Al.pages(y, q, max, r, g, new, old, live), K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Al.Top(g), Me9.room.most(y, r, room), L.snd(Gc.Le(4n, Al.Top(g)), Gc.Le(Hp.Regs.most(y, r), Al.Top(g)), Al.top.of(y, Al.Top(g), fine, r, new, old, fit)))))

def roomy(x: Ss.Fix, fine: SsQ.Fix.fine(x), h: Ss.Here, live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most())) -> Ace.Roomy(Ss.Here.state(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +e = {{==} : {Hp.State.of(m, r, g) == Ss.Here.state(Ss.Here{m, r, g, new, old}) : Nt.State}}
      %e : Ace.Roomy(_)
      roomy.of(y, layout, q, max, m, r, g, new, old, ShQ.live.out(y, q, max, st, ps, m, r, g, new, old, live), room)

def reads.cell(+x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +zs: Gc.Tree, +w: Nt.Wd, +u: Nt.State, +d: {Nt.Cell.is_data(t, v) == True{} : Bool}, +le: Gc.Le(Nv.Wds.length(v), Sl.Row.most()),
  +c: {Nt.State.cell(Ss.Here.state(h), t, v) == Nt.Made{w, u} : Nt.Made}, m: ShQ.Made.here(x, h, t, v, zs)) -> SsQ.Gives(x, Sl.Row.most(), h, Gc.Tree.cell{t, True{}, zs}, Nt.Res.ret{w, u}):
  (+b, (+i, (e, (live, (after, holds))))) = m
  +q = {Equal.trans(Nt.Made, Nt.Made{w, u}, Nt.State.cell(Ss.Here.state(h), t, v), Nt.Made{b, Ss.Here.state(i)}, Equal.sym(Nt.Made, Nt.State.cell(Ss.Here.state(h), t, v), Nt.Made{w, u}, c), e) : {Nt.Made{w, u} == Nt.Made{b, Ss.Here.state(i)} : Nt.Made}}
  (b, (i, (Equal.cong(Nt.Made, Nt.Res, y => Nt.Res.ret{Me9.made.word(y), Me9.made.state(y)}, Nt.Made{w, u}, Nt.Made{b, Ss.Here.state(i)}, q), (live, (Me9.after.up(Sl.Row.most(), h, i, Nv.Wds.length(v), le, after),
    (%d : Ss.Here.holds(i, Gc.Tree.cell{t, _, zs}, b); holds))))))

def row.make(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), row: A.Row.is(r, v)) ->
  ShQ.Made.here(x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v)):
  (+lo, +hi) = sh
  (+len, +each) = row
  +e = {Equal.sym(Nat, Nv.Wds.length(v), r, len) : {r == Nv.Wds.length(v) : Nat}}
  +n = Nv.Wds.length(v)
  +hi2 = {(%e : Gc.Le(_, Sl.Row.most()); hi) : Gc.Le(n, Sl.Row.most())}
  ShQ.cell(x, fine, h, live, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), Me9.row.all(h, v, each), (e, ((%e : Gc.Le(1n, _); lo), K.le.trans(n, Sl.Row.most(), 15n, hi2, {==}))), Me9.room.down(h, Sl.Row.most(), n, hi2, room))

def reads.row(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, +sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), +row: A.Row.is(r, v), +o: Nt.Res, reads: Ace.Reads(A.Sh{k, r, True{}}, v, Ss.Here.state(h), o)) ->
  SsQ.Gives(x, Sl.Row.most(), h, A.Row.tree(A.Sh{k, r, True{}}, v), o):
  (_, +hi) = sh
  (+len, +each) = row
  (+w, (+u, (+c, er))) = reads
  %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : SsQ.Gives(x, Sl.Row.most(), h, Gc.Tree.cell{Nt.Cell.ctor{k, r}, True{}, A.Row.leaves(v)}, _)
  reads.cell(x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), w, u, Equal.trans(Bool, Nt.Cell.is_data(Nt.Cell.ctor{k, r}, v), Nt.Wd.all_data(v), True{}, Ace.data.ctor(k, r, v), Me9.row.data(v, each)), (%Equal.sym(Nat, Nv.Wds.length(v), r, len) : Gc.Le(_, Sl.Row.most()); hi), c,
    row.make(x, fine, h, live, room, k, r, v, sh, row))

def reads(+x: Ss.Fix, +fine: SsQ.Fix.fine(x), +h: Ss.Here, +live: SsQ.Here.live(x, h), +room: Ss.Here.room(h, Sl.Row.most()), t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), +row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, Ss.Here.state(h), o)) -> SsQ.Gives(x, Sl.Row.most(), h, A.Row.tree(t, v), o):
  match t:
    case A.Sh{+k, +n, False{}}:
      +w = A.Row.head(v)
      (w, (h, (r, (live, (Me9.after.up(Sl.Row.most(), h, h, 0n, {==}, Sh.after.refl(h)), Me9.leaf.holds(h, w, Me9.scalar.plain(w, Me9.head.fine(n, v, Me9.one.some(k, n, False{}, sh), row))))))))
    case A.Sh{+k, +n, True{}}:
      reads.row(x, fine, h, live, room, k, n, v, Me9.row.shape(k, n, sh), row, o, r)
