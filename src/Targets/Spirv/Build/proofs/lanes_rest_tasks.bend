# What stays of the state: the tasks of the other lanes
# =====================================================
#
# UNFINISHED: statements, no proofs. See ./lanes_rest.bend: u and cs are before the turn of the lane l, w and cs2 after it.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_sees.bend as Se
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re

# LAW, open. It needs one more clause of the state: that the mode is not that of many lanes when the first lane is on its way back (N.Lane.comes). us: some tasks, of which only those that are not in the hand of l count. What the turn writes into a record of one of these tasks, or of one of their entries, is nothing new for the task (Recs.harmless)
def Tasks.law() -> Type:
  @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+us: Re.Tasks() -> @+o: Nat -> @+said: Re.Nats() -> Gc.Le(1n+l, o) -> Gc.Le(wd, 64n) -> S.Yes(U32.is_lt(r, 2)) -> Re.Back.fine(l, g, rs, gone, cs, u) -> N.Spaces.order(N.Cells.lanes(cs), N.Prog.layout(g)) -> N.Cells.real(N.Prog.layout(g), u, cs) ->
      Re.Recs.harmless(rs, List.append(&2, Nat, S.Tasks.owns(Re.Tasks.but(us, l)), S.Tasks.wants(Re.Tasks.but(us, l))), u) -> Re.Echo.over(g, l, ls, u) ->
        N.Tasks.now(Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs, u) -> N.Tasks.now(Re.Tasks.but(us, l), N.Turn{g, q, s, r, e, wd}, o, said, cs2, w)
