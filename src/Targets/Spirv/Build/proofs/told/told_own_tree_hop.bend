# tree_hop.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_sim_heap.bend as ShQTz
import ./told_own_heap.bend as OwTz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Select/proofs/tree_hop.bend as Me9
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_heap.bend as Sh
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/own/tree_hop.bend as MeTz
import ../../../../../Compiler/Runtime/proofs/arr_write.bend as Aw
import ../../../../../Compiler/Select/proofs/rt_kit.bend as Rk

def hop.live(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n)) -> SsQTz.Here.live(own9, x, Me9.Hop(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      ShQTz.live.in(own9, y, q, max, st, ps, m, Hp.Regs.at(r, 8n+Gc.Regs.hp(r)), g, new, old,
        OwTz.up(own9, y, layout, q, max, r, g, new, old, ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), 8n+Gc.Regs.hp(r), L.le.up(8n, Gc.Regs.hp(r)), Sh.cell.most(y, r, 8n, room)), ShQTz.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live))

def hp.fits(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n)) -> {Nt.Nat.fits(8n+Me9.Here.hp(h)) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +live0 = {ShQTz.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live) : OwTz.Live(own9, y, q, max, r, g, new, old)}
      +end = Ow.Top(g)
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), OwTz.top.of(own9, y, layout, q, max, r, g, new, old, live0))
      Ft.below(8n+Gc.Regs.hp(r), end, Ow.cap.of(g, end, OwTz.engine(own9, y, q, max, r, g, new, old, live0), Ow.pages(g)),
        K.le.trans(8n+Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Sh.cell.most(y, r, 8n, room), top))

def hop.run(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQTz.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>) ->
  {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)) == Nt.Ins.run(n, c, ls, SsQ.Here.state(own9, Me9.Hop(h)), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Nt.State.set(SsQ.Here.state(own9, h), Nt.Reg.hp(), Me9.Next.wd(h)), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, SsQ.Here.state(own9, Me9.Hop(h)), Ss.Fix.fs(x)),
    Rk.run.set(n, Nt.Reg.hp(), Aw.Next.exp(), c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.Next.wd(h), MeTz.next.of(own9, h, ls, hp.fits(own9, x, fine, h, live, room))),
    Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, c, ls, s, Ss.Fix.fs(x)), Nt.State.set(SsQ.Here.state(own9, h), Nt.Reg.hp(), Me9.Next.wd(h)), SsQ.Here.state(own9, Me9.Hop(h)), MeTz.set.of(own9, h)))
