# The main of src/coordinator.bend, in the book of src/main.bend
# ===============================================================

import Base
import ../shared/target.bend as T
import ./steps.bend as St
import ./talk.bend as K

type Live<f: T.Bytes() -> Type> is Type:
  Do{r: T.Bytes(), k: @a: T.Bytes() -> f(a)}

def run(+i: T.Bytes()) -> K.Rest(~(f => Live<f>), ~St.State(), ~St.step, U32.to_nat(4294967295), St.step(St.start(), i)):
  K.talk(~(f => Live<f>), ~(f => q => k => Do{q, k}), ~St.State(), ~St.step, U32.to_nat(4294967295), St.step(St.start(), i))
