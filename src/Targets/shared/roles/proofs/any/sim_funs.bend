# sim_funs.bend of Compiler/Select/proofs, for each list gs of functions that has those of fine.bend. Made by a script

import Base
import ../../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../../Compiler/Select/impl.bend as Sl
import ../../../../../Compiler/Runtime/proofs/arr_node.bend as An
import ../../../../../Compiler/Runtime/proofs/arr_new.bend as Aw
import ../../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../closed.bend as Cl
import ./fine.bend as Hv

def found(+gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix) -> An.Node.found(gs):
  (Hv.at(gs, ag, Sl.Rt.node(), {==}), (Hv.at(gs, ag, Rt.Rt.array.join(), {==}), ((Hv.at(gs, ag, Rt.Rt.array.room(), {==}), (Hv.at(gs, ag, Rt.Rt.array.find.gap(), {==}), (Hv.at(gs, ag, Rt.Rt.tidy.next(), {==}), Hv.at(gs, ag, Rt.Rt.array.high(), {==})))), ((Hv.at(gs, ag, Rt.Rt.array.all(), {==}), ((Hv.at(gs, ag, Rt.Rt.array.find(), {==}), Hv.at(gs, ag, Rt.Rt.array.old(), {==})), Hv.at(gs, ag, Rt.Rt.array.move(), {==}))), (Hv.at(gs, ag, Rt.Rt.array.seal(), {==}), Hv.at(gs, ag, Rt.Rt.array.take(), {==}))))))

def leaf.found(+gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix) -> An.Leaf.found(gs):
  (Hv.at(gs, ag, Sl.Rt.leaf(), {==}), (Hv.at(gs, ag, Sl.Rt.array.get(), {==}), ((Hv.at(gs, ag, Rt.Rt.array.find(), {==}), Hv.at(gs, ag, Rt.Rt.array.old(), {==})), Hv.at(gs, ag, Rt.Rt.array.cell(), {==}))))

def new.found(+gs: Cl.Funs(), +ag: Hv.Fine(gs), x: Ss.Fix) -> Aw.New.found(gs):
  (Hv.at(gs, ag, Sl.Rt.array.new(), {==}), ((Hv.at(gs, ag, Rt.Rt.array.shape(), {==}), Hv.at(gs, ag, Rt.Rt.array.fine(), {==})), ((Hv.at(gs, ag, Rt.Rt.array.room(), {==}), (Hv.at(gs, ag, Rt.Rt.array.find.gap(), {==}), (Hv.at(gs, ag, Rt.Rt.tidy.next(), {==}), Hv.at(gs, ag, Rt.Rt.array.high(), {==})))), ((Hv.at(gs, ag, Rt.Rt.array.fill(), {==}), Hv.at(gs, ag, Rt.Rt.array.put(), {==})), (Hv.at(gs, ag, Rt.Rt.array.seal(), {==}), Hv.at(gs, ag, Rt.Rt.array.take(), {==}))))))
