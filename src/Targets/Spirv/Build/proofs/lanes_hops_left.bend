# A turn with no turns left behind it
# ===================================
#
# FACT inside, back: Inside of ./lanes_hops.bend does not say that the turn begins with turns left (Alive of ./lanes_hops_kind.bend). The state of ./lanes_sure_real.bend is one where there are none (Left is 0): the turn is a return from a collection, so it is not
# inside its function, and yet Inside holds of it. Each jump stops a machine with no turns left, and Hop.halts of ../../Machine/proofs/host/rule.bend lets a jump be that stops the machine.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ../../Model/shared/memory.bend as Mm
import ../../Machine/impl.bend as Ma
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_turns.bend as Tu
import ./lanes_hops.bend as Ho
import ./lanes_sure_real.bend as Sr
import ./lanes_real_offer.bend as Ro

def none.left() -> S.Vars.has(Sr.W1(), Ma.Left(), 0):
  {==}

def inside() -> Ho.Inside(Ck.Rule.all(), N.Prog.two(Ro.Prog()), Sr.Mid(), Sr.V(305), Ro.Cpu(6), Sr.V(305)):
  (Sr.W1(), (Sr.V(305), (Sr.W2(), (((({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==})), ({==}, ({==}, ({==}, ({==}, {==}))))), (((Sr.V(305), Sr.second()), Sr.second()), ({==}, ({==}, {==})))), {==}))))

def back() -> Tu.Turn.back(N.Prog.two(Ro.Prog()), Sr.Mid(), Sr.V(305), Ro.Cpu(6), Sr.V(305), 1):
  (Sr.W1(), (Sr.W2(), (({==}, (({==}, ({==}, ({==}, ({==}, {==})))), {==})), (Sr.second(), (({==}, ({==}, ({==}, ({==}, {==})))), {==})))))
