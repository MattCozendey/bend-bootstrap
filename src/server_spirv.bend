# The SPIR-V compile server.
# ===========================

import Base
import ./Compiler/Build/impl.bend as Bd
import ./Targets/Spirv/impl.bend as C
import ./Targets/Spirv/Link/impl.bend as Lk
import ./Session/Server/spirv.bend as Sv

type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def main(i: List<&2, Word(8n)>) -> Live:
  Sv.Server.session(~Live, ~(r => k => Do{r, k}), ~End{}, U32.to_nat(4294967295),
    Sv.Server.open(Lk.Box{}, Bd.Own{}, C.Compiler.fuel()), i)
