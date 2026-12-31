import Base
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/dispatch.bend as Ds
import ../../Model/shared/proofs/order.bend as Od
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../group.bend as G
import ./together.bend as T
import ./together_marks.bend as Ma

# The lanes of a dispatch, in each order
# ======================================
#
# What is to prove (lemma M1), and the words that it needs. ./together.bend starts each variable at 0. But the module of a dispatch
# (Shader/impl.bend, Dispatch.start) has two variables more than its shader: the number of lanes, and the size of control.
# So here vs is what the variables are when the code of the shader begins.

# nothing.is: with the variables of ./together.bend alone, the lane machine means nothing on any lane
def nothing.is(-k: Nat, -n: U32, -m: Mm.Buffers) -> {S.Shader.run(G.Group.shader(), k, n, m) == None{} : Maybe<&2, Me.St>}:
  {==}

# the variables of a dispatch with w lanes, where control has size words
def Vars(s: Sh.Shader, w: U32, size: U32) -> List<&2, U32>:
  match s:
    case Sh.Shader{vars, _, _, _, _}:
      List.append(&2, U32, S.Zeros(U32.to_nat(vars)), [w, size])

def Run(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers) -> Maybe<&2, Me.St>:
  match s:
    case Sh.Shader{_, a, +t, +b, +c}:
      Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs))

def Touched(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +n: U32, +m: Mm.Buffers) -> T.Touches():
  match s:
    case Sh.Shader{_, +a, +t, +b, +c}:
      +x = Me.Code.run(a, n, 0, 0, vs, m)
      T.Both(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(x, ws => bs => T.Loop.touches(k, t, b, n, ws, bs)),
        T.After(Me.St.then(x, ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))))

# the lanes from the number l on, w of them, one after the other
def Runs(w: Nat, +l: Nat, +s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +m: Mm.Buffers) -> Maybe<&2, Mm.Buffers>:
  match w:
    case 0n:
      Some{m}
    case 1n++p:
      Maybe.bind(&2, Me.St, Mm.Buffers, Run(s, vs, k, Gr.U(l), m), x => Runs(p, 1n+l, s, vs, k, T.St.buffers(x)))

# What each lane of the module gives
# ----------------------------------

# whatever is in the buffers u, which have the sizes of m: when the shader means something on the lane n, the lane l of the model that is alone with u ends within r steps, and leaves that
def Alone(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +n: U32, +l: Ln.Lane, +m: Mm.Buffers) -> Type:
  @+u: Mm.Buffers -> @+z: {Ma.Sizes(m) == Ma.Sizes(u) : Tr.Tree<U32>} -> @+x: Me.St -> @+h: {Run(s, vs, k, n, Mm.Buffers.settle(u)) == Some{x} : Maybe<&2, Me.St>} -> L.Goes(r, c, T.St.buffers(x), l, Mm.Buffers.settle(u))

# TO PROVE. From
#   apart    of the lanes 0 to w - 1, no two touch one word that one of them writes: Touches.apart of what they touch from m on
#   alone    Run gives something for each of them from m on
#   module   the lanes ls of the model have the code of the shader (Alone, and that no step touches more than Touched says)
# follows, for each order: the dispatch ends, within w times r steps, and leaves what Runs gives
def Goal(+s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +c: Ln.Code, +r: Nat, +w: Nat, +ls: Od.Lanes(), +m: Mm.Buffers, +order: List<&2, Nat>) -> Type:
  Sigma<&2, &1, Mm.Buffers, t => Od.And({Runs(w, 0n, s, vs, k, Mm.Buffers.settle(m)) == Some{t} : Maybe<&2, Mm.Buffers>},
    Od.Done(Nat.mul(w, r), c, t, Ds.Run.on{ls, Mm.Buffers.settle(m)}, order))>
