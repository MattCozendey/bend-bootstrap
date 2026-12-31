# How many passes of its loop a lane needs: the statement
# =======================================================
#
# W8 of handover/lemmas.txt. A lane reads the board in at most 8 passes and decides in one; the first one may take back its place, a quarter of two passes; then its turns, one more
# than the word of control says; and in one of them it may park its place, a quarter of two passes again.
# Only the number: that each pass has a meaning is what the lemmas on the lane say, pass by pass, and is a premise (Fine).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../impl.bend as Ma
import ../group.bend as G
import ./together.bend as T
import ./group.bend as Sl

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# there is an x, and f of it
def Then(-A: Data, m: Maybe<&2, A>, f: A -> Data) -> Data:
  match m:
    case None{}:
      Empty
    case Some{x}:
      f(x)

def When(b: Bool, f: Unit -> Data) -> Data:
  match b:
    case True{}:
      f(Unit{})
    case False{}:
      Unit

def After(s: Me.St, f: List<&2, U32> -> Mm.Buffers -> Data) -> Data:
  match s:
    case Me.St{vs, bs}:
      f(vs)(bs)

# each pass that the loop comes to has a meaning, up to k of them
def Fine(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> Data:
  match k:
    case 0n:
      Then(U32, Me.Exp.eval(t, n, vs, m), _ => Unit)
    case 1n+p:
      Then(U32, Me.Exp.eval(t, n, vs, m), x => When(U32.is_ne(x, 0), _ => Then(Me.St, Me.Code.run(b, n, 0, 0, vs, m), s => After(s, ws => ds => Fine(p, t, b, n, ws, ds)))))

# the first code, the test and a pass of the lane machine
def Start() -> Sh.Code:
  G.Group.wide(Ma.Let(G.Me(), Sh.Exp.lane{}, Ma.Let(G.Base(), Ma.Mul(Sh.Exp.lane{}, G.Group.pitch()), Ma.Let(G.Turns(), Sh.Exp.at{0, Ma.K(2)}, G.Group.slice(G.Group.start())))))

def Test() -> Sh.Exp:
  Ma.V(Ma.Run())

def Pass() -> Sh.Code:
  G.Group.slice(G.Group.pass())

def Most(+turns: U32, +two: Nat) -> Nat:
  Nat.add(U32.to_nat(turns), Nat.add(16n, Nat.double(two)))

# W8: the loop of the lane n ends in k passes when k is at least Most, from any buffers bs with so many turns, and control has a slice for each lane that there can be
def Ends.law() -> Type:
  @+n: U32 -> @+w: U32 -> @+size: U32 -> @+turns: U32 -> @+two: Nat -> @+k: Nat -> @+bs: Mm.Buffers -> @+vs: List<&2, U32> -> @+ds: Mm.Buffers ->
    {Me.Read(bs, 0, 2) == Some{turns} : Maybe<&2, U32>} -> {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>} -> Li.Le(Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size)) -> Li.Le(Most(turns, two), k) ->
      {Me.Code.run(Start(), n, 0, 0, T.Vars(G.Group.shader(), w, size), bs) == Some{Me.St{vs, ds}} : Maybe<&2, Me.St>} -> Fine(k, Test(), Pass(), n, vs, ds) -> Yes(Maybe.is_some(&2, Me.St, Lo.Loop.run(k, Test(), Pass(), n, vs, ds)))

# these are the parts of the shader of all lanes
def shader() -> {G.Group.shader() == Sh.Shader{G.Vars(), Start(), Test(), Pass(), G.When(Ma.Lt(Sh.Exp.lane{}, G.Width()), G.Group.slice(G.Group.end()))} : Sh.Shader}:
  {==}
