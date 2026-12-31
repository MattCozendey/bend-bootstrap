# sim_row.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ./plain_arr_cell.bend as Ace0
import ../../../../../Compiler/Runtime/proofs/arr_cell.bend as Ace
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ../../../../../Compiler/Select/proofs/own/sim_row.bend as Me0
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Select/proofs/sim_row.bend as Me9
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/proofs/own/sim_heap.bend as ShQ
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ./own_sim_heap.bend as ShQ0
import ../../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../../Compiler/Runtime/proofs/arr_spec.bend as A

def roomy.regs(+own9: Ow.Own, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, cap: Ft.Cap(Gc.Pages.most(), Ace.Words(Hp.Eng.pages(g))), lo: Gc.Le(2n, Gc.Regs.hp(r)), hi: Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g))), ok: {Gv9.Puts.ok(own9, Gc.Regs.hp(r), Sl.Row.most()) == True{} : Bool}) -> Ace0.Roomy(own9, Ow.state(own9, m, r, g)):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      (cap, (hp, (List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Ow.us(own9)), ({==}, (lo, (hi, ok))))))

def roomy.of(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Sl.Row.most())) -> Ace0.Roomy(own9, Ow.state(own9, m, r, g)):
  roomy.regs(own9, m, r, g, Me9.cap.of(Hp.Eng.pages(g), Me0.live.pages(own9, y, q, max, r, g, new, old, live)), Me9.lo.of(Gc.Regs.hp(r), Ow.low.of(own9, y, fine, q, max, r, g, new, old, live)),
    Me9.end.of(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g)), Ow.Top(g), Ow.pages(g), K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Ow.Top(g), Me9.room.most(y, r, room), L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(own9, y, fine, q, max, r, g, new, old, live)))), Gv9.room(own9, y, q, max, r, g, new, old, live, Sl.Row.most(), Me9.room.most(y, r, room)))

def roomy(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most())) -> Ace0.Roomy(own9, SsQ.Here.state(own9, h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +e = {{==} : {Ow.state(own9, m, r, g) == SsQ.Here.state(own9, Ss.Here{m, r, g, new, old}) : Nt.State}}
      %e : Ace0.Roomy(own9, _)
      roomy.of(own9, y, layout, q, max, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), room)

def reads.cell(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +zs: Gc.Tree, +w: Nt.Wd, +u: Nt.State, +d: {Nt.Cell.is_data(t, v) == True{} : Bool}, +le: Gc.Le(Nv.Wds.length(v), Sl.Row.most()),
  +c: {Gv9.State.cell(own9, SsQ.Here.state(own9, h), t, v) == Nt.Made{w, u} : Nt.Made}, m: ShQ0.Made.here(own9, x, h, t, v, zs)) -> SsQ.Gives(own9, x, Sl.Row.most(), h, Gc.Tree.cell{t, True{}, zs}, Nt.Res.ret{w, u}):
  (+b, (+i, (e, (live, (after, holds))))) = m
  +q = {Equal.trans(Nt.Made, Nt.Made{w, u}, Gv9.State.cell(own9, SsQ.Here.state(own9, h), t, v), Nt.Made{b, SsQ.Here.state(own9, i)}, Equal.sym(Nt.Made, Gv9.State.cell(own9, SsQ.Here.state(own9, h), t, v), Nt.Made{w, u}, c), e) : {Nt.Made{w, u} == Nt.Made{b, SsQ.Here.state(own9, i)} : Nt.Made}}
  (b, (i, (Equal.cong(Nt.Made, Nt.Res, y => Nt.Res.ret{Me9.made.word(y), Me9.made.state(y)}, Nt.Made{w, u}, Nt.Made{b, SsQ.Here.state(own9, i)}, q), (live, (Me0.after.up(own9, Sl.Row.most(), h, i, Nv.Wds.length(v), le, after),
    (%d : SsQ.Here.holds(own9, i, Gc.Tree.cell{t, _, zs}, b); holds))))))

def row.make(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), row: A.Row.is(r, v)) ->
  ShQ0.Made.here(own9, x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v)):
  (+lo, +hi) = sh
  (+len, +each) = row
  +e = {Equal.sym(Nat, Nv.Wds.length(v), r, len) : {r == Nv.Wds.length(v) : Nat}}
  +n = Nv.Wds.length(v)
  +hi2 = {(%e : Gc.Le(_, Sl.Row.most()); hi) : Gc.Le(n, Sl.Row.most())}
  ShQ0.cell(own9, x, fine, h, live, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), Me0.row.all(own9, h, v, each), Unit{}, (e, ((%e : Gc.Le(1n, _); lo), K.le.trans(n, Sl.Row.most(), 15n, hi2, {==}))), Me9.room.down(h, Sl.Row.most(), n, hi2, room))

def reads.row(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, +sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), +row: A.Row.is(r, v), +o: Nt.Res, reads: Ace0.Reads(own9, A.Sh{k, r, True{}}, v, SsQ.Here.state(own9, h), o)) ->
  SsQ.Gives(own9, x, Sl.Row.most(), h, A.Row.tree(A.Sh{k, r, True{}}, v), o):
  (_, +hi) = sh
  (+len, +each) = row
  (+w, (+u, (+c, er))) = reads
  %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : SsQ.Gives(own9, x, Sl.Row.most(), h, Gc.Tree.cell{Nt.Cell.ctor{k, r}, True{}, A.Row.leaves(v)}, _)
  reads.cell(own9, x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), w, u, Equal.trans(Bool, Nt.Cell.is_data(Nt.Cell.ctor{k, r}, v), Nt.Wd.all_data(v), True{}, Ace.data.ctor(k, r, v), Me9.row.data(v, each)), (%Equal.sym(Nat, Nv.Wds.length(v), r, len) : Gc.Le(_, Sl.Row.most()); hi), c,
    row.make(own9, x, fine, h, live, room, k, r, v, sh, row))

def reads(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), +row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace0.Reads(own9, t, v, SsQ.Here.state(own9, h), o)) -> SsQ.Gives(own9, x, Sl.Row.most(), h, A.Row.tree(t, v), o):
  match t:
    case A.Sh{+k, +n, False{}}:
      +w = A.Row.head(v)
      (w, (h, (r, (live, (Me0.after.up(own9, Sl.Row.most(), h, h, 0n, {==}, ShQ.after.refl(own9, h)), Me0.leaf.holds(own9, h, w, Me9.scalar.plain(w, Me9.head.fine(n, v, Me9.one.some(k, n, False{}, sh), row))))))))
    case A.Sh{+k, +n, True{}}:
      reads.row(own9, x, fine, h, live, room, k, n, v, Me9.row.shape(k, n, sh), row, o, r)
