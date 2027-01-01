# lane_new.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ../lane_new.bend as MeTz
import ./told_own_sim_spec.bend as SsQTz
import ../../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def cell(o: Ow.Own, x: Ss.Fix, h: Ss.Here, i: Ss.Here, +t: Nt.Cell, +ws: MeTz.Words(), +w: Nt.Wd, +some: Gc.Le(1n, List.length(&2, Nt.Wd, ws)), lh: SsQTz.Here.live(o, x, h), li: SsQTz.Here.live(o, x, i), e: {Nt.State.cell(SsQ.Here.state(o, h), t, ws) == Nt.Made{w, SsQ.Here.state(o, i)} : Nt.Made}) -> MeTz.Fresh(o, h, w):
  match o x h i lh li e:
    case Ow.Own.lane{+q, +ks, +ens, +r0, +m0, +us, +ts, +pg, +dp, +wb} Ss.Fix{+y, _, _, _, _} Ss.Here{+m, Gc.Regs{+hp, +lim, +from, +to, +top, +full, +end, +next}, +g, +new, +old} Ss.Here{+n, Gc.Regs{+hp2, +lim2, +from2, +to2, +top2, +full2, +end2, +next2}, +g2, +new2, +old2} Tuple{Tuple{+f, Tuple{Tuple{Tuple{+ap, Tuple{+le, _}}, _}, _}}, _} Tuple{Tuple{+f2, _}, _} +eq:
      +r = {Gc.Regs{hp, lim, from, to, top, full, end, next} : Gc.Regs}
      +r2 = {Gc.Regs{hp2, lim2, from2, to2, top2, full2, end2, next2} : Gc.Regs}
      +gs = {List.append(&2, Nt.Wd, [Nt.Wd.adr{lim}, from, to, Nt.Wd.adr{top}, Nt.Wd.adr{full}, Nt.Wd.adr{end}, next], us) : MeTz.Words()}
      +k = {List.length(&2, Nt.Wd, ws) : Nat}
      +own9 = {Ow.Own.lane{q, ks, ens, r0, m0, us, ts, pg, dp, wb} : Ow.Own}
      +fact = {MeTz.made.if(Nat.is_lt(Nt.Flat.at(), hp) && Nat.is_le(Nat.add(k, hp), Nat.mul(Hp.Eng.pages(g), Nt.Page.words())) && Nt.Cell.fits(t, k, ws), t, ws, hp, m, gs, Hp.Eng.pages(g), Hp.Eng.max(g), Hp.Eng.oks(g), w, Ow.state(own9, n, r2, g2), eq) :
        Gc.And({hp == Ck.Adr(w, 0n) : Nat}, Gc.And({Nat.add(k, hp) == hp2 : Nat}, {lim == lim2 : Nat}))}
      MeTz.cell.out(y, q, r, new, old, ks, ens, w, ap, le, f, k, hp2, lim2, some, Ow.lane.most(y, q, r2, new2, old2, f2), fact)
    case Ow.Own.all{} _ _ _ _ _ _:
      Unit{}
