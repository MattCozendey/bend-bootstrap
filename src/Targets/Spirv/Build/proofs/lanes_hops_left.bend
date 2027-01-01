# A turn with no turns left behind it
# ===================================
#
# FACT back: why Both of ./lanes_hops.bend asks that the turn begins with turns left (Alive). The state of ./lanes_sure_real.bend is one where there are none (Left is 0), and the turn is a return from a collection. Each jump stops a machine with no turns left, and Hop.halts of ../../Machine/proofs/host/rule.bend lets a jump
# be that stops the machine: so without Alive this turn was one inside its function.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_turns.bend as Tu
import ./lanes_sure_real.bend as Sr
import ./lanes_real_offer.bend as Ro

def none.left() -> S.Vars.has(Sr.W1(), Ma.Left(), 0):
  {==}

def back() -> Tu.Turn.back(N.Prog.two(Ro.Prog()), Sr.Mid(), Sr.V(305), Ro.Cpu(6), Sr.V(305), 1):
  (Sr.W1(), (Sr.W2(), (({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==})), (Sr.second(), (({==}, ({==}, ({==}, ({==}, {==})))), {==})))))
