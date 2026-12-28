import Base
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/shader.bend as S
import ../impl.bend as Ma
import ./checks.bend as Ck

# What a lane of the machine has when its variables are made, by computation
# ==========================================================================

def Var0() -> U32:
  Sh.Ids.var(Ck.Ids(), 0)

# the pointers to the variables
def Vals() -> F.Vals():
  S.Made.vals(28n, Var0(), Ck.First(), Tr.Tree.none{})

# the number of the lane, as the shader reads it
def Number(lane: U32, more: List<&2, Sx.Val>) -> Sx.Val:
  Sx.Val.parts{Con{Sp.Lit(lane), more}}

def Input(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  Tr.Tree.set(Sx.Val, Tr.Tree.none{}, 12, Number(lane, more))

def Made(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  S.Made.vt(28n, Ck.First(), Input(lane, more))

def Clear(+lane: U32, more: List<&2, Sx.Val>) -> F.Vals():
  S.Cleared(S.Made.ss(28n, Ck.First()), Made(lane, more))

def ready(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> S.Ready(S.Made.ss(28n, Ck.First()), Var0(), Ck.Fix(a, lane, more, t), Vals(), Made(lane, more)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def slots(+lane: U32, +more: List<&2, Sx.Val>) -> E.Slots(S.Made.ss(28n, Ck.First()), S.Zeros(28n), Clear(lane, more)):
  ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))

def number(+lane: U32, +more: List<&2, Sx.Val>) -> {Tr.Tree.get(Sx.Val, Clear(lane, more), 12) == Some{Number(lane, more)} : Maybe<&2, Sx.Val>}:
  {==}

def consts(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Consts(F.Ids.ks(Ck.Ids()), Sh.Id.consts(), Ck.Fix(a, lane, more, t), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def vars(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Vars(S.Made.ss(28n, Ck.First()), 0, Ck.Fix(a, lane, more, t), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))))))))))))))))))))))))))

def bufs(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Bufs(4n, 0, Ck.Fix(a, lane, more, t), Vals()):
  (({==}, {==}), (({==}, {==}), (({==}, {==}), (({==}, {==}), Unit{}))))

def input(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Input(Ck.Fix(a, lane, more, t), Vals()):
  ({==}, {==})

def zero(+a: U32, +lane: U32, +more: List<&2, Sx.Val>, +t: Mm.Buffers) -> F.Has(Ck.Fix(a, lane, more, t), Vals(), Sh.Ids.const(Ck.Ids(), 0), Sp.Lit(0)):
  {==}
