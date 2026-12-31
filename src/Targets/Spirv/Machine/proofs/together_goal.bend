import Base
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ./together.bend as T
import ./together_marks.bend as Ma

# The lanes of a dispatch, in each order
# ======================================
#
# What lemma M1 says. vs is what the variables are when the code of the shader begins (Vars of ./together.bend).

# What each lane of the module gives
# ----------------------------------

# when the shader means something on the lane n from m on: whatever is in the buffers u, which are as m on the words that the lane touches from m on, when it means something from u on too, the lane l of the model that is alone with u ends within r steps, and leaves that
def Alone(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +n: U32, +l: Ln.Lane, +m: Mm.Buffers) -> Type:
  @+u: Mm.Buffers -> @+z: Ma.View(T.Touched(s, vs, k, n, m), n, m, u) -> @+some: {Maybe.is_some(&2, Me.St, T.Run(s, vs, k, n, m)) == True{} : Bool} -> @+x: Me.St -> @+h: {T.Run(s, vs, k, n, Mm.Buffers.settle(u)) == Some{x} : Maybe<&2, Me.St>} -> L.Goes(r, c, T.St.buffers(x), l, Mm.Buffers.settle(u))

# From
#   apart    of the lanes 0 to w - 1, no two touch one word that one of them writes: Touches.apart of what they touch from m on
#   alone    T.Run gives something for each of them from m on
#   module   the lanes ls of the model have the code of the shader (Alone, and that no step touches more than T.Touched says)
# follows, for each order: the dispatch ends, within w times r steps, and leaves what Runs gives
def Goal(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +w: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, Mm.Buffers, t => Od.And({T.Runs(w, 0n, s, vs, k, Mm.Buffers.settle(m)) == Some{t} : Maybe<&2, Mm.Buffers>},
    Od.Done(Nat.mul(w, r), c, t, Ds.Run.on{ls, Mm.Buffers.settle(m)}, order))>
