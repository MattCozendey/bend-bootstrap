import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/dispatch.bend as Ds
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/labels.bend as La
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma

# What the proof of a lane asks of the machine, by computation
# ============================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# words: how many the module has
def Tree(words: Nat) -> Sx.Module:
  Tt.Shader.module(words, Ma.Machine.shader())

def Code() -> Ln.Code:
  Ds.Code.of(Tree(0n))

def Ids() -> Sh.Ids:
  Tt.Shader.ids(Ma.Machine.shader())

# the number of the first variable in a function
def First() -> U32:
  1073741824

# the label of the first block; the ids below are for constants, buffers and variables
def Label() -> U32:
  Sh.Ids.var(Ids(), Ma.Vars.count())

# the lane with the number a, where the shader sees the number lane, and the buffers t at the end
def Fix(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Fix:
  F.Fix{Code(), a, 0n, Mm.Clock.new(), Ids(), Label(), S.Made.ss(28n, First()), S.Made.nx(28n, First()), lane, more, t}

def A(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, a, _, _, _}:
      a

def T(s: Sh.Shader) -> Sh.Exp:
  match s:
    case Sh.Shader{_, _, t, _, _}:
      t

def B(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, b, _}:
      b

def Z(s: Sh.Shader) -> Sh.Code:
  match s:
    case Sh.Shader{_, _, _, _, c}:
      c

# the lane is a variable here: no check looks at it
def ok(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) ->
  Yes(S.Shader.ok(A(Ma.Machine.shader()), T(Ma.Machine.shader()), B(Ma.Machine.shader()), Z(Ma.Machine.shader()), Fix(a, lane, more, t), Label())):
  {==}

# the labels are new
def fresh() -> Yes(La.Fresh(Tt.Shader.blocks(Ma.Machine.shader(), Ids(), Label()), Tr.Tree.none{})):
  {==}
