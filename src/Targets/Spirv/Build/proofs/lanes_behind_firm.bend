# A jump that is sure, and that goes on with a frame
# ==================================================
#
# The kinds calls and notes have other jumps too: the jumps of the runtime, where the lane stays in its call. Framed asks the instruction that the lane fetched: N.Sure is not 0 on its variables, and the second word of the key is that of a
# frame. Firm: and the turn notes no fork. Deeds(q): the turn has the kind q, and its jump is such a one.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_kinds.bend as Kd
import ./lanes_lane.bend as L
import ./lanes_now.bend as N

# x: the lane before its turn
def Framed(+n: U32, +x: Me.St) -> Bool:
  L.Is(N.Sure(), n, Kd.Fetched(n, x)) && L.Is(G.IsFrame(G.V(G.KH())), n, Kd.Keys(n, Kd.Fetched(n, x)))

# what Note of ../../Machine/group.bend asks before it notes the fork KL, and that the lane waits for no call beside. Then the lane has one entry more behind the turn
def Noting() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.Join()), G.K(0)), Ma.And(Ma.And(G.Flags(G.V(G.KL())), G.K(1)), Ma.And(Ma.Ne(G.V(G.KL()), G.V(G.Watch())), Ma.And(Ma.And(G.V(G.On()), Ma.Lt(G.K(G.Mode.off()), G.V(G.Mode()))), Ma.And(Ma.Lt(G.V(G.Ent()), G.K(G.Entries.most())), G.Choice())))))

def Still(q: L.Deed, +n: U32, +x: Me.St) -> Bool:
  match q:
    case L.Deed.notes{}:
      Bool.not(L.Is(Noting(), n, Kd.Keys(n, Kd.Fetched(n, x))))
    case _:
      True{}

def Firm(+n: U32, +x: Me.St) -> Bool:
  Framed(n, x) && Still(L.Deed.of(n, x), n, x)

def Deeds(+q: L.Deed, +n: U32, +x: Me.St) -> Data:
  Gc.And({L.Deed.of(n, x) == q : L.Deed}, {Firm(n, x) == True{} : Bool})

# LEMMAs
def framed(+n: U32, +x: Me.St, h: {Firm(n, x) == True{} : Bool}) -> {Framed(n, x) == True{} : Bool}:
  K.and.l(Framed(n, x), Still(L.Deed.of(n, x), n, x), h)

def still(+n: U32, +x: Me.St, h: {Firm(n, x) == True{} : Bool}) -> {Still(L.Deed.of(n, x), n, x) == True{} : Bool}:
  K.and.r(Framed(n, x), Still(L.Deed.of(n, x), n, x), h)

# for a kind that notes nothing
def of(+q: L.Deed, +n: U32, +x: Me.St, +e: {L.Deed.of(n, x) == q : L.Deed}, +s: {Still(q, n, x) == True{} : Bool}, +f: {Framed(n, x) == True{} : Bool}) -> {Firm(n, x) == True{} : Bool}:
  K.and.i(Framed(n, x), Still(L.Deed.of(n, x), n, x), f, (%Equal.sym(L.Deed, L.Deed.of(n, x), q, e) : {Still(_, n, x) == True{} : Bool}; s))
