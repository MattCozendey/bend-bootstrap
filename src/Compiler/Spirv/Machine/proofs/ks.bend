import Base
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../impl.bend as Ma

# The constants of the machine shader, computed in small pieces
# =============================================================

# Constants
# ---------

def KS() -> List<&2, U32>:
  [0, 1, 2, 4, 7, 6, 64, 8, 9, 10, 4294967295, 3, 12, 255, 127, 32, 31, 16, 29, 4294967288, 4294967231, 8336, 128, 18, 8208, 656, 15, 13, 3344, 16777215, 2192, 16777216, 80, 71, 73, 72, 2147483648, 2147483647, 2139095040, 23, 8388607, 254, 2143289344, 1000, 75, 74, 24, 132, 126, 76, 873, 8388608, 4194304, 2097152, 1048576, 524288, 262144, 131072, 65536, 32768, 16384, 8192, 4096, 2048, 1024, 512, 256, 367, 79, 1258291200, 1065353216, 77, 150, 158]

def shader.ks() -> {Tt.Shader.ks(Ma.Machine.shader()) == KS() : List<&2, U32>}:
  {==}

def Ids0() -> Sh.Ids:
  Sh.Ids{KS(), 92}

def ids.of.ks() -> {Tt.Ids.of(KS()) == Ids0() : Sh.Ids}:
  {==}

def ids.open(+s: Sh.Shader) -> {Tt.Shader.ids(s) == Tt.Ids.of(Tt.Shader.ks(s)) : Sh.Ids}:
  {==}

def shader.ids() -> {Tt.Shader.ids(Ma.Machine.shader()) == Ids0() : Sh.Ids}:
  Equal.trans(Sh.Ids, Tt.Shader.ids(Ma.Machine.shader()), Tt.Ids.of(Tt.Shader.ks(Ma.Machine.shader())), Ids0(),
    ids.open(Ma.Machine.shader()),
    Equal.trans(Sh.Ids, Tt.Ids.of(Tt.Shader.ks(Ma.Machine.shader())), Tt.Ids.of(KS()), Ids0(),
      Equal.cong(List<&2, U32>, Sh.Ids, ks => Tt.Ids.of(ks), Tt.Shader.ks(Ma.Machine.shader()), KS(), shader.ks()),
      ids.of.ks()))
