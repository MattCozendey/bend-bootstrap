# The engine: what it takes from the WASM target
# ==============================================

import Base
import ../../../Compiler/Native/impl.bend as Nt
import ../../../Targets/Wasm/Object/impl.bend as Ob
import ../../../Targets/Wasm/Link/impl.bend as Lk
import ../impl.bend as En

# FACT: the start is no part of the empty program
def none.start(rt: Ob.Obj, -fs: List<&2, Nt.Fun>) -> {En.Link.none(Lk.Runtime.with(rt, fs)) == En.Link.none(rt) : Lk.Linked}:
  {==}
