import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../group.bend as G
import ./together.bend as T
import ./only_control.bend as Oc

# The lane shader writes nothing into the code of the program
# ===========================================================

def spares() -> {Oc.Shader.spares(G.Group.shader()) == True{} : Bool}:
  {==}

# LAW: a lane that comes to its end with control and the code of the program alone does the same with all buffers, and the memory and the arrays are the very same after it
def lane(+vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers, +s: Me.St, h: {T.Run(G.Group.shader(), vs, k, n, Oc.Only(m)) == Some{s} : Maybe<&2, Me.St>}) -> Oc.Gives(T.Run(G.Group.shader(), vs, k, n, m), s, m):
  Oc.lane(G.Group.shader(), vs, k, n, m, s, spares(), h)
