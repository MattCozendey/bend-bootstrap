import Base
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/decode.bend as De
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma

def Funs(m: Maybe<&2, Sx.Module>) -> List<&2, Sx.Fun>:
  match m:
    case Some{Sx.Module{_, _, _, _, _, _, fs}}:
      fs
    case None{}:
      Nil{}

# The decoder gives the tree of the machine
def tree() -> {Funs(De.Module.decode(Ma.Machine.words(), [1852399981, 0])) == [Tt.Shader.main(Ma.Machine.shader())] : List<&2, Sx.Fun>}:
  {==}
