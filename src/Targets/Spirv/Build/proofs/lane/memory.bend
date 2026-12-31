# memory.bend, for the heap of a program and for that of a lane (Compiler/Runtime/proofs/own_heap.bend). Made by handover/inside/own.py

import Base
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ
import ../../../../shared/roles/proofs/any/memory.bend as Me9
import ../../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/done_slot.bend as Dz
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Compiler/Select/proofs/sim_memory.bend as Sm
import ../../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../../Compiler/Runtime/proofs/gc_cells.bend as Ce
import ../../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../../Compiler/Runtime/proofs/gc_write.bend as Wr
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/proofs/own/rt_kit.bend as RkQ
import ../../../../../Compiler/Select/proofs/own/sim_test.bend as StQ

def end(+own9: Ow.Own, +gs: Cl.Funs(), +o: Hv.Output(gs), x: Ss.Fix, h: Ss.Here, fine: Ss.Fix.fine(x), live: SsQ.Here.live(own9, x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  match x h fine live:
    case Ss.Fix{+y, +q, +max, +st, +ps} Ss.Here{+m, +r, +g, +new, +old} Tuple{+yf, _} Tuple{+lv, _}:
      +fit = Wr.live.fit(y, q, max, r, g, new, old, lv)
      +end0 = Ow.Top(g)
      +ee = L.fst(Gc.Le(4n, end0), Gc.Le(Hp.Regs.most(y, r), end0), Ce.end.of(y, yf, r, new, old, fit))
      +k = {Ss.Here{Nt.Wds.set(m, 0n, Sm.Slot()), r, g, new, old} : Ss.Here}
      +h0 = {Ss.Here{m, r, g, new, old} : Ss.Here}
      (Ss.Here.state(k), Equal.trans(Nt.Res, Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h0), gs), Me9.Runs(gs, p, Dz.Nil.code(), Me9.Ls(), h0), Nt.Res.ret{Nt.Status.memory(), Ss.Here.state(k)}, Me9.jump(gs, p, ls, h0, o),
        Me9.nil(gs, p, h0, k, {==}, Ow.store(own9, y, q, max, m, r, g, new, old, lv, 0n, Sm.Slot(), M.lt.of(0n, end0, K.le.trans(1n, 4n, end0, {==}, ee)), {==}))))
