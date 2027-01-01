# sim_memory.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Native/impl.bend as Nt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../closed.bend as Cl
import ./fine.bend as Hv
import ./memory.bend as Mm

def jump.memory(+gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix, h: Ss.Here, fine: Ss.Fix.fine(x), live: Ss.Here.live(x, h), +p: Nat, +ls: List<&2, Nt.Wd>) ->
  Hp.Ex(Nt.State, s => {Nt.Ins.run(1n+p, Sl.Ins.memory(), ls, Ss.Here.state(h), gs) == Nt.Res.ret{Nt.Status.memory(), s} : Nt.Res}):
  Mm.end(gs, Hv.output(gs, ag), x, h, fine, live, p, ls)
