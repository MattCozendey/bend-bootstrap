# What stays of the state: the cells
# ==================================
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

# LAW, open. All places are in the memory
def Real.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    N.Cells.real(N.Prog.layout(g), u, cs) -> N.Cells.real(N.Prog.layout(g), w, cs2)

# the places that are new to tell: what the lane shows now and did not before with its new notes (js), and the records with a new word
def Fresh(+rs: Re.Recs(), +js: Re.Spots()) -> Re.Spots():
  List.append(&2, Gc.Spot, js, Re.Rec.spots(rs))

# LAW, open. The buffers have the words of the bottom frame, the shown cells and the notes. js: the new shown cells; ns: the new notes, and ks those that stay. That the buffers have the words of the places in Fresh comes from the owner
def Told.law() -> Type:
  @+g: N.Prog -> @+l: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers -> @+st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w) ->
    @+js: Re.Spots() -> @+ns: Re.Spots() -> @+ks: Re.Spots() -> {Se.Cells.shown(cs2) == List.append(&2, Gc.Spot, js, Se.Cells.shown(cs)) : Re.Spots()} -> {N.Cells.notes(cs2) == List.append(&2, Gc.Spot, ns, ks) : Re.Spots()} -> Re.All.had(ks, N.Cells.notes(cs)) -> N.Cells.real(N.Prog.layout(g), u, cs) -> Se.Spots.told(Fresh(rs, List.append(&2, Gc.Spot, js, ns)), N.Prog.nums(g), N.Prog.marks(g), S.Cells.mem(cs2), w) ->
      Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), u, cs) -> Se.Cells.told(N.Prog.nums(g), N.Prog.marks(g), w, cs2)
