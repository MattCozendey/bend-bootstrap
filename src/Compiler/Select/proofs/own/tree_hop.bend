# tree_hop.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ./sim_spec.bend as SsQ
import ../tree_hop.bend as Me9
import ./sim_heap.bend as ShQ
import ../../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Runtime/proofs/gc_heap.bend as Hp
import ../../../Runtime/proofs/gc_lin.bend as L
import ../sim_heap.bend as Sh
import ../sim_spec.bend as Ss
import ../../../Runtime/proofs/own_heap.bend as Ow
import ../../../Runtime/proofs/arr_hold.bend as Ah
import ../../../../Shared/proofs/kit.bend as K
import ../../../Native/impl.bend as Nt
import ../../../Runtime/proofs/gc_fits.bend as Ft
import ./rt_kit.bend as RkQ
import ./rt_norm.bend as RnQ
import ../../../Runtime/proofs/arr_write.bend as Aw
import ../../../Runtime/proofs/gc_ops.bend as O
import ../../../Runtime/impl.bend as Rt
import ../rt_kit.bend as Rk

def hop.live(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n)) -> SsQ.Here.live(own9, x, Me9.Hop(h)):
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      ShQ.live.in(own9, y, q, max, st, ps, m, Hp.Regs.at(r, 8n+Gc.Regs.hp(r)), g, new, old,
        Ow.up(own9, y, layout, q, max, r, g, new, old, ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live), 8n+Gc.Regs.hp(r), L.le.up(8n, Gc.Regs.hp(r)), Sh.cell.most(y, r, 8n, room)), ShQ.live.flats(own9, y, q, max, st, ps, m, r, g, new, old, live))

def hop.after(+own9: Ow.Own, h: Ss.Here) -> SsQ.Here.after(own9, 8n, h, Me9.Hop(h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      (Ow.keeps.refl(own9, m, new, old), (Ah.asked.refl(g), (8n+Gc.Regs.hp(r), ({==}, K.le.refl(8n+Gc.Regs.hp(r))))))

def hop.holds(+own9: Ow.Own, h: Ss.Here, +z: Gc.Tree, +w: Nt.Wd, holds: SsQ.Here.holds(own9, h, z, w)) -> SsQ.Here.holds(own9, Me9.Hop(h), z, w):
  match h:
    case Ss.Here{_, _, _, _, _}:
      holds

def hp.fits(+own9: Ow.Own, x: Ss.Fix, fine: SsQ.Fix.fine(own9, x), h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n)) -> {Nt.Nat.fits(8n+Me9.Here.hp(h)) == True{} : Bool}:
  match x fine h:
    case Ss.Fix{+y, +q, +max, +st, +ps} Tuple{+layout, _} Ss.Here{+m, +r, +g, +new, +old}:
      +live0 = {ShQ.live.out(own9, y, q, max, st, ps, m, r, g, new, old, live) : Ow.Live(own9, y, q, max, r, g, new, old)}
      +end = Ow.Top(g)
      +top = L.snd(Gc.Le(4n, end), Gc.Le(Hp.Regs.most(y, r), end), Ow.top.of(own9, y, layout, q, max, r, g, new, old, live0))
      Ft.below(8n+Gc.Regs.hp(r), end, Ow.cap.of(g, end, Ow.engine(own9, y, q, max, r, g, new, old, live0), Ow.pages(g)),
        K.le.trans(8n+Gc.Regs.hp(r), Hp.Regs.most(y, r), end, Sh.cell.most(y, r, 8n, room), top))

def next.of(+own9: Ow.Own, h: Ss.Here, +ls: List<&2, Nt.Wd>, f: {Nt.Nat.fits(8n+Me9.Here.hp(h)) == True{} : Bool}) -> Aw.Next.is(SsQ.Here.state(own9, h), ls, Me9.Next.wd(h)):
  match h:
    case Ss.Here{+m, +r, +g, +new, +old}:
      RkQ.exp.op(own9, Ss.Here{m, r, g, new, old}, Nt.Op.plus{}, Rt.Reg(Nt.Reg.hp()), Rt.N(8n), ls, Nt.Wd.adr{Gc.Regs.hp(r)}, Nt.Wd.num{8n}, Some{Nt.Wd.adr{8n+Gc.Regs.hp(r)}}, RnQ.reg.hp(own9, m, r, g, ls), RkQ.exp.imm(own9, Ss.Here{m, r, g, new, old}, Nt.Wd.num{8n}, ls), O.plus(Gc.Regs.hp(r), 8n, f))

def set.of(+own9: Ow.Own, h: Ss.Here) -> {Nt.State.set(SsQ.Here.state(own9, h), Nt.Reg.hp(), Me9.Next.wd(h)) == SsQ.Here.state(own9, Me9.Hop(h)) : Nt.State}:
  match h:
    case Ss.Here{+m, +r, +g, _, _}:
      Ow.set.hp(own9, m, r, g, 8n+Gc.Regs.hp(r))

def hop.run(+own9: Ow.Own, +x: Ss.Fix, +fine: SsQ.Fix.fine(own9, x), +h: Ss.Here, +live: SsQ.Here.live(own9, x, h), +room: Ss.Here.room(h, 8n), +n: Nat, +c: Nt.Ins, +ls: List<&2, Nt.Wd>) ->
  {Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)) == Nt.Ins.run(n, c, ls, SsQ.Here.state(own9, Me9.Hop(h)), Ss.Fix.fs(x)) : Nt.Res}:
  Equal.trans(Nt.Res, Nt.Ins.run(n, Nt.Ins.set{Nt.Reg.hp(), Aw.Next.exp(), c}, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, Nt.State.set(SsQ.Here.state(own9, h), Nt.Reg.hp(), Me9.Next.wd(h)), Ss.Fix.fs(x)), Nt.Ins.run(n, c, ls, SsQ.Here.state(own9, Me9.Hop(h)), Ss.Fix.fs(x)),
    Rk.run.set(n, Nt.Reg.hp(), Aw.Next.exp(), c, ls, SsQ.Here.state(own9, h), Ss.Fix.fs(x), Me9.Next.wd(h), next.of(own9, h, ls, hp.fits(own9, x, fine, h, live, room))),
    Equal.cong(Nt.State, Nt.Res, s => Nt.Ins.run(n, c, ls, s, Ss.Fix.fs(x)), Nt.State.set(SsQ.Here.state(own9, h), Nt.Reg.hp(), Me9.Next.wd(h)), SsQ.Here.state(own9, Me9.Hop(h)), set.of(own9, h)))
