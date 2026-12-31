# sim_row.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/impl.bend as Rt
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/arr_cell.bend as Ace
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ../../../Native/impl.bend as Nt
import ../../impl.bend as Sl
import ../sim_row.bend as Me9
import ../../../../Shared/proofs/kit.bend as K
import ../../../Runtime/proofs/gc_lin.bend as L
import ./sim_spec.bend as SsQ
import ./sim_heap.bend as ShQ
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/arr_spec.bend as A
import ../../../Native/proofs/view.bend as Nv

def live.pages(+own9: Ow.Own, +y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, live: Ow.Live(own9, y, q, max, r, g, new, old)) -> Gc.Le(Hp.Eng.pages(g), U32.to_nat(Gc.Pages.most())):
  Ow.pages.most(g, Ow.engine(own9, y, q, max, r, g, new, old, live))

def roomy.regs(+own9: Ow.Own, +m: List<&2, Nt.Wd>, r: Gc.Regs, +g: Hp.Eng, cap: Ft.Cap(Gc.Pages.most(), Ace.Words(Hp.Eng.pages(g))), lo: Gc.Le(2n, Gc.Regs.hp(r)), hi: Gc.Le(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g)))) -> Ace.Roomy(Ow.state(own9, m, r, g)):
  match r:
    case Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}:
      (cap, (hp, (List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], Ow.us(own9)), ({==}, (lo, hi)))))

def roomy.of(+own9: Ow.Own, +y: Rt.Layout, +fine: Gc.Layout.fine(y), +q: Gc.Lim, +max: Nat, +m: List<&2, Nt.Wd>, +r: Gc.Regs, +g: Hp.Eng, +new: List<&2, Gc.Spot>, +old: List<&2, Gc.Spot>, +live: Ow.Live(own9, y, q, max, r, g, new, old), +room: Gc.Regs.room(r, Sl.Row.most())) -> Ace.Roomy(Ow.state(own9, m, r, g)):
  roomy.regs(own9, m, r, g, Me9.cap.of(Hp.Eng.pages(g), live.pages(own9, y, q, max, r, g, new, old, live)), Me9.lo.of(Gc.Regs.hp(r), Ow.low.of(own9, y, fine, q, max, r, g, new, old, live)),
    Me9.end.of(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Ace.Words(Hp.Eng.pages(g)), Ow.Top(g), Ow.pages(g), K.le.trans(Nat.add(Sl.Row.most(), Gc.Regs.hp(r)), Hp.Regs.most(y, r), Ow.Top(g), Me9.room.most(y, r, room), L.snd(Gc.Le(4n, Ow.Top(g)), Gc.Le(Hp.Regs.most(y, r), Ow.Top(g)), Ow.top.of(own9, y, fine, q, max, r, g, new, old, live)))))

def roomy(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most())) -> Ace.Roomy(SsQ.Here.state(own9, h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +e = {{==} : {Ow.state(own9, m, r, g) == SsQ.Here.state(own9, Ss.Here{m, r, g, new, old}) : Nt.State}}
      %e : Ace.Roomy(_)
      roomy.of(own9, y, layout, q, max, m, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), room)

def leaf.holds(+own9: Ow.Own, h: Ss.Here, +v: Nt.Wd, plain: Ss.T(Gc.Wd.is_plain(v))) -> SsQ.Here.holds(own9, h, Gc.Tree.leaf{v}, v):
  match h:
    case Ss.Here{+m9, _, _, +new9, +old9}:
      Ow.leaf.holds(own9, v, m9, new9, old9, plain)

def all.nil(+own9: Ow.Own, h: Ss.Here) -> SsQ.Here.all(own9, h, Gc.Tree.nil{}, Nil{}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      Unit{}

def all.con(+own9: Ow.Own, h: Ss.Here, -x: Gc.Tree, -xs: Gc.Tree, -v: Nt.Wd, -ws: List<&2, Nt.Wd>, a: SsQ.Here.holds(own9, h, x, v), b: SsQ.Here.all(own9, h, xs, ws)) -> SsQ.Here.all(own9, h, Gc.Tree.con{x, xs}, Con{v, ws}):
  match h:
    case Ss.Here{_, _, _, _, _}:
      (a, b)

def row.all(+own9: Ow.Own, +h: Ss.Here, v: List<&2, Nt.Wd>, fine: A.Row.fine(v)) -> SsQ.Here.all(own9, h, A.Row.leaves(v), v):
  match v fine:
    case Nil{} _:
      all.nil(own9, h)
    case Con{+w, +rest} Tuple{one, more}:
      all.con(own9, h, Gc.Tree.leaf{w}, A.Row.leaves(rest), w, rest, leaf.holds(own9, h, w, Me9.scalar.plain(w, one)), row.all(own9, h, rest, more))

def after.up(+own9: Ow.Own, +a: Nat, h: Ss.Here, k: Ss.Here, +b: Nat, +le: Gc.Le(b, a), one: SsQ.Here.after(own9, b, h, k)) -> SsQ.Here.after(own9, a, h, k):
  match h k one:
    case Ss.Here{+m, +r, +g, +new, +old} Ss.Here{+n, +s, +i, +new2, +old2} Tuple{p, Tuple{c, Tuple{+d, Tuple{e, l}}}}:
      (p, (c, (d, (e, K.le.trans(d, Nat.add(b, Gc.Regs.hp(r)), Nat.add(a, Gc.Regs.hp(r)), l, Me9.le.right(b, a, Gc.Regs.hp(r), le))))))

def reads.cell(+own9: Ow.Own, +x: Ss.Fix, +h: Ss.Here, +t: Nt.Cell, +v: List<&2, Nt.Wd>, +zs: Gc.Tree, +w: Nt.Wd, +u: Nt.State, +d: {Nt.Cell.is_data(t, v) == True{} : Bool}, +le: Gc.Le(Nv.Wds.length(v), Sl.Row.most()),
  +c: {Nt.State.cell(SsQ.Here.state(own9, h), t, v) == Nt.Made{w, u} : Nt.Made}, m: ShQ.Made.here(own9, x, h, t, v, zs)) -> SsQ.Gives(own9, x, Sl.Row.most(), h, Gc.Tree.cell{t, True{}, zs}, Nt.Res.ret{w, u}):
  (+b, (+i, (e, (live, (after, holds))))) = m
  +q = {Equal.trans(Nt.Made, Nt.Made{w, u}, Nt.State.cell(SsQ.Here.state(own9, h), t, v), Nt.Made{b, SsQ.Here.state(own9, i)}, Equal.sym(Nt.Made, Nt.State.cell(SsQ.Here.state(own9, h), t, v), Nt.Made{w, u}, c), e) : {Nt.Made{w, u} == Nt.Made{b, SsQ.Here.state(own9, i)} : Nt.Made}}
  (b, (i, (Equal.cong(Nt.Made, Nt.Res, y => Nt.Res.ret{Me9.made.word(y), Me9.made.state(y)}, Nt.Made{w, u}, Nt.Made{b, SsQ.Here.state(own9, i)}, q), (live, (after.up(own9, Sl.Row.most(), h, i, Nv.Wds.length(v), le, after),
    (%d : SsQ.Here.holds(own9, i, Gc.Tree.cell{t, _, zs}, b); holds))))))

def row.make(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), row: A.Row.is(r, v)) ->
  ShQ.Made.here(own9, x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v)):
  (+lo, +hi) = sh
  (+len, +each) = row
  +e = {Equal.sym(Nat, Nv.Wds.length(v), r, len) : {r == Nv.Wds.length(v) : Nat}}
  +n = Nv.Wds.length(v)
  +hi2 = {(%e : Gc.Le(_, Sl.Row.most()); hi) : Gc.Le(n, Sl.Row.most())}
  ShQ.cell(own9, x, fine, h, live, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), row.all(own9, h, v, each), Unit{}, (e, ((%e : Gc.Le(1n, _); lo), K.le.trans(n, Sl.Row.most(), 15n, hi2, {==}))), Me9.room.down(h, Sl.Row.most(), n, hi2, room))

def reads.row(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), +k: List<&2, Word(8n)>, +r: Nat, +v: List<&2, Nt.Wd>, +sh: Gc.And(Gc.Le(1n, r), Gc.Le(r, Sl.Row.most())), +row: A.Row.is(r, v), +o: Nt.Res, reads: Ace.Reads(A.Sh{k, r, True{}}, v, SsQ.Here.state(own9, h), o)) ->
  SsQ.Gives(own9, x, Sl.Row.most(), h, A.Row.tree(A.Sh{k, r, True{}}, v), o):
  (_, +hi) = sh
  (+len, +each) = row
  (+w, (+u, (+c, er))) = reads
  %Equal.sym(Nt.Res, o, Nt.Res.ret{w, u}, er) : SsQ.Gives(own9, x, Sl.Row.most(), h, Gc.Tree.cell{Nt.Cell.ctor{k, r}, True{}, A.Row.leaves(v)}, _)
  reads.cell(own9, x, h, Nt.Cell.ctor{k, r}, v, A.Row.leaves(v), w, u, Equal.trans(Bool, Nt.Cell.is_data(Nt.Cell.ctor{k, r}, v), Nt.Wd.all_data(v), True{}, Ace.data.ctor(k, r, v), Me9.row.data(v, each)), (%Equal.sym(Nat, Nv.Wds.length(v), r, len) : Gc.Le(_, Sl.Row.most()); hi), c,
    row.make(own9, x, fine, h, live, room, k, r, v, sh, row))

def reads(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, Sl.Row.most()), t: A.Sh, +v: List<&2, Nt.Wd>, sh: A.Sh.fine(t), +row: A.Row.is(A.Sh.r(t), v), +o: Nt.Res, r: Ace.Reads(t, v, SsQ.Here.state(own9, h), o)) -> SsQ.Gives(own9, x, Sl.Row.most(), h, A.Row.tree(t, v), o):
  match t:
    case A.Sh{+k, +n, False{}}:
      +w = A.Row.head(v)
      (w, (h, (r, (live, (after.up(own9, Sl.Row.most(), h, h, 0n, {==}, ShQ.after.refl(own9, h)), leaf.holds(own9, h, w, Me9.scalar.plain(w, Me9.head.fine(n, v, Me9.one.some(k, n, False{}, sh), row))))))))
    case A.Sh{+k, +n, True{}}:
      reads.row(own9, x, fine, h, live, room, k, n, v, Me9.row.shape(k, n, sh), row, o, r)
