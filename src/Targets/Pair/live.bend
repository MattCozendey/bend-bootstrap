# The main of src/coordinator.bend, in the book of src/main.bend
# ===============================================================

import Base
import ../shared/target.bend as T
import ./steps.bend as St
import ./talk.bend as K

type Live is Type:
  Do{+r: T.Bytes(), k: T.Bytes() -> K.After(r, Live)}

def run(i: T.Bytes()) -> Live:
  K.talk(~Live, ~(q => k => Do{q, k}), ~St.State, ~St.step, U32.to_nat(4294967295), St.step(St.start(), i))
