# sim_memory.bend, for runs that load only what the lane sees (Compiler/Runtime/proofs/own_seen.bend). Made by handover/inside/seen.py

import Base
import ../../../../../Compiler/Runtime/proofs/own_seen.bend as Gv9
import ./memory.bend as MmQ0
import ../../../../shared/roles/proofs/closed.bend as Cl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../shared/roles/proofs/any/fine.bend as Hv
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Runtime/proofs/own_heap.bend as Ow
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../../Compiler/Select/proofs/own/sim_spec.bend as SsQ

def jump.memory(+own9: Ow.Own, +gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix, h: Ss.Here, fine: SsQ.Fix.fine(own9, x), live: SsQ.Here.live(own9, x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Gv9.Ins.run(own9, 1n+p, Sl.Ins.memory(), ls, SsQ.Here.state(own9, h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  MmQ0.end(own9, gs, Hv.output(gs, ag), x, h, fine, live, p, ls)
