# memory.bend, for an engine that may refuse. Made by handover/inside/told_alone.py

import Base
import ./told_own_sim_spec.bend as SsQTz
import ./told_own_heap.bend as OwTz
import ../lane/memory.bend as MeTz
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../shared/roles/proofs/any/memory.bend as Me9
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_memory.bend as Sm
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def end(+own9: Ow.Own, +gs: Cl.Funs(), +o: Hv.Output(gs), x: Ss.Fix, h: Ss.Here, fine: SsQ.Fix.fine(own9, x), live: SsQTz.Here.live(own9, x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, SsQ.Here.state(own9, h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  match x h fine live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+yf, _} Tuple{+lv, _}:
      +end0 = Ow.Top(g)
      +ee = L.fst(Gc.Le(4n, end0), Gc.Le(Hp.Regs.most(y, r), end0), OwTz.top.of(own9, y, yf, q, max, r, g, new, old, lv))
      +k = {Ss.Here{Nt.Wds.set(m, 0n, Sm.Slot()), r, g, new, old} : Ss.Here}
      +h0 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      (SsQ.Here.state(own9, k), Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, SsQ.Here.state(own9, h0), gs), MeTz.Runs(own9, gs, p, Dz.Nil.code(), Me9.Ls(), h0), Nt.Res.ret{Nt.Status.memory(), SsQ.Here.state(own9, k)}, MeTz.jump(own9, gs, p, ls, h0, o),
        MeTz.nil(own9, gs, p, h0, k, {==}, OwTz.store(own9, y, q, max, m, r, g, new, old, lv, 0n, Sm.Slot(), M.lt.of(0n, end0, K.le.trans(1n, 4n, end0, {==}, ee)), {==}))))
