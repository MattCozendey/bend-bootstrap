import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as Sr
import ../impl.bend as Ma
import ../group.bend as G
import ../peers.bend as Pr
import ./group.bend as Sl
import ./banks_text.bend as T

# How many lanes take part
# ========================
#
# The host starts n lanes. A power of two of them takes part, at most G.Lanes(), and each other one ends at once and changes nothing. Premises 1 and 2 of
# X1 (../../Build/proofs/lanes_main.bend): Wide is the one of that file, and Vars and Alone are T.Vars and T.Run of ./together.bend for this shader.

def Wide(+n: Nat) -> Nat:
  Nat.min(U32.to_nat(G.Lanes()), Nat.pow(2n, U32.log2(Gr.U(n))))

# the variables when the shader begins: after those of the shader, how many lanes the host starts, and how many words control has
def Vars(+n: Nat, +size: U32) -> List<&2, U32>:
  List.append(&2, U32, Sr.Zeros(U32.to_nat(G.Vars())), [Gr.U(n), size])

# control has a slice for each lane that there can be, and the counts after them
def Fits(+n: Nat, +size: U32, +two: Nat, +bs: Mm.Buffers) -> Type:
  Li.Le(1n, n) & {N.fits(Nu.n32(), n) == True{} : Bool} & Li.Le(Nat.add(Nat.mul(U32.to_nat(G.Lanes()), Sl.Slice.size(two)), U32.to_nat(G.Lanes())), U32.to_nat(size)) & {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}

# with On, and the lanes that take part in place of those that the host started
def Began(+n: Nat, +size: U32) -> List<&2, U32>:
  Me.With(U32, Me.With(U32, Vars(n, size), G.On(), 0, 1), G.Vars(), 0, Gr.U(Wide(n)))

def Body(+d: Sh.Code) -> Sh.Code:
  G.Seq(G.When(G.V(G.On()), Pr.Peer.begin(G.Width(), T.Clock(), Ma.End())), d)

# the shader knows w, and that there is room for the lanes. The lane l goes on when it is one of the w
def Widens() -> Type:
  @+n: Nat -> @+size: U32 -> @+two: Nat -> @+bs: Mm.Buffers -> @+l: Nat -> @+d: Sh.Code -> Li.Le(1n+l, n) -> Fits(n, size, two, bs) ->
    {Me.Code.run(G.Group.wide(d), Gr.U(l), 0, 0, Vars(n, size), bs) == Bool.pick(Maybe<&2, Me.St>, Nat.is_lt(l, Wide(n)), Me.Code.run(Body(d), Gr.U(l), 0, 0, Began(n, size), bs), Some{Me.St{Began(n, size), bs}}) : Maybe<&2, Me.St>}

# what a lane gives alone, with its loop in k turns at most
def Alone(s: Sh.Shader, +vs: List<&2, U32>, +k: Nat, +l: U32, +bs: Mm.Buffers) -> Maybe<&2, Me.St>:
  match s:
    case Sh.Shader{_, a, +t, +b, +c}:
      Me.St.then(Me.St.then(Me.Code.run(a, l, 0, 0, vs, bs), ws => cs => Lo.Loop.run(k, t, b, l, ws, cs)), ws => cs => Me.Code.run(c, l, 0, 0, ws, cs))

# a lane from w on changes nothing, whatever is in the buffers behind control
def Rests() -> Type:
  @+n: Nat -> @+size: U32 -> @+two: Nat -> @+bs: Mm.Buffers -> @+l: Nat -> @+k: Nat -> Li.Le(Wide(n), l) -> Li.Le(1n+l, n) -> Fits(n, size, two, bs) ->
    {Alone(G.Group.shader(), Vars(n, size), k, Gr.U(l), bs) == Some{Me.St{Began(n, size), bs}} : Maybe<&2, Me.St>}
