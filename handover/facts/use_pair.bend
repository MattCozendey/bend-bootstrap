import Base
import ./top_facts.bend as Fa
import ./top_state.bend as S
import ./top_pair.bend as Pr

def use(+c: S.Ctx) -> Fa.Facts(Pr.F(c)):
  Pr.facts(c)
