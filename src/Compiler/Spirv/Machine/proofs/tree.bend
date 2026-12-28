import Base
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/decode.bend as De
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma

# The decoder gives the tree of the machine
def tree() -> {De.Module.decode(Ma.Machine.words(), [1852399981, 0]) == Some{Tt.Shader.module(List.length(&2, U32, Ma.Machine.words()), Ma.Machine.shader())} : Maybe<&2, Sx.Module>}:
  {==}
