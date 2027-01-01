# A jump that is sure, and that goes on with a frame
# ==================================================
#
# The kinds calls and notes have other jumps too: the jumps of the runtime, where the lane stays in its call. Firm asks the instruction that the lane fetched: N.Sure is not 0 on its variables, and the second word of the key is that of a
# frame. Deeds(q): the turn has the kind q, and its jump is such a one.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/group.bend as G
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_now.bend as N

# x: the lane before its turn
def Firm(+n: U32, +x: Me.St) -> Bool:
  L.Is(N.Sure(), n, Kd.Fetched(n, x)) && L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, Kd.Fetched(n, x)))

def Deeds(+q: L.Deed, +n: U32, +x: Me.St) -> Data:
  Gc.And({L.Deed.of(n, x) == q : L.Deed}, {Firm(n, x) == True{} : Bool})
