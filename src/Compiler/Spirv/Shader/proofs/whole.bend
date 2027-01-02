import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./lane.bend as L
import ./steps.bend as Sp
import ./facts.bend as F
import ./env.bend as E
import ./exp.bend as X
import ./code.bend as C
import ./shader.bend as S

# A lane runs a shader alone, from its first step to its end
# ==========================================================
#
# For any shader: so a use of it does not unfold the shader.


# the first variable has the id `id` and the number nx, and vt is what is there before the first step
def Vals(n: Nat, +id: U32, +nx: U32) -> F.Vals():
  S.Made.vals(n, id, nx, Tr.Tree.none{})

# before the first step; l, the label of the first block
def Start(+f: F.Fix, +n: Nat, +first: Tt.Tail, +l: U32, +id: U32, zero: U32, nx: U32, vt: F.Vals(), turns: Nat) -> Ln.Lane:
  Ln.Lane{F.Fix.me(f), Tr.Tree.none{}, Ln.Vars{vt, nx}, Nil{}, l, Tt.Vars.make(n, id, Tt.Vars.clear(n, id, zero, Tt.Tail.code(first))), Tt.Tail.end(first), None{}, turns}

def count(n: Nat, +nx: U32) -> {S.Count(S.Made.ss(n, nx)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      %count(p, U32.inc(nx)) : {1n+S.Count(S.Made.ss(p, U32.inc(nx))) == 1n+_ : Nat}
      {==}
