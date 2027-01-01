# Never and Kinds.law, for both targets
# =====================================
#
# never_live.bend and kinds_live.bend prove them from Turns.live, and turns_live.bend proves this. So they have no premise here.

import Base
import ../../../Spirv/tuning.bend as Tus
import ../../../Wasm/tuning.bend as Tune
import ./kinds_live.bend as Kl
import ./never_live.bend as Nl
import ./never.bend as Nv
import ./steps.bend as Sp
import ./turns_live.bend as Tl

def wasm.never() -> Nv.Never(~Tune.limits()):
  Nl.wasm.never.law(Tl.wasm.turns(False{}))

def spirv.never() -> Nv.Never(~Tus.limits()):
  Nl.spirv.never.law(Tl.spirv.turns(False{}))

# FACT
def wasm.kinds() -> Sp.Kinds.law(~Tune.limits()):
  Kl.wasm.kinds(Tl.wasm.turns(True{}), Tl.wasm.turns(False{}), Tl.wasm.turns(True{}))

# FACT
def spirv.kinds() -> Sp.Kinds.law(~Tus.limits()):
  Kl.spirv.kinds(Tl.spirv.turns(True{}), Tl.spirv.turns(False{}), Tl.spirv.turns(True{}))
