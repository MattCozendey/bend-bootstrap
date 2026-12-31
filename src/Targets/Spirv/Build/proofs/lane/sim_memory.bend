# sim_memory.bend, for a heap that is Alive (Compiler/Runtime/proofs/gc_alive.bend). Made by handover/inside/alive.py

import Base
import ../../../../../Compiler/Select/proofs/alive/sim_spec.bend as SsQ
import ./memory.bend as MmQ
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../shared/roles/proofs/any/fine.bend as Hv

def jump.memory(+gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix, h: Ss.Here, fine: SsQ.Fix.fine(x), live: SsQ.Here.live(x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  MmQ.end(gs, Hv.output(gs, ag), x, h, fine, live, p, ls)
