import Base
import ./Demand/impl.bend as Dm
import ./Demand/spirv.bend as Spd

type Live is Type:
  Do{r: List<&2, Word(8n)>, k: List<&2, Word(8n)> -> Live}
  End{}

def main(i: List<&2, Word(8n)>) -> Live:
  Dm.Server.session(~Spd.Engine(), ~Spd.Server.step, ~Live, ~(r => k => Do{r, k}), ~End{}, U32.to_nat(4294967295),
    Dm.Demand.open(~Spd.Engine(), ~Spd.Engine.open), i)
