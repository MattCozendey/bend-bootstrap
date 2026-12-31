# roles: the numbers that steer the offers are small
# ==================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../Pair/tuning.bend as Tn
import ./main_mark.bend as Mm
import ./main_wait.bend as Wa

def small.is(+j: U32, h: {U32.is_le(j, Gc.Ask.most()) == True{} : Bool}) -> Mm.Small(U32.to_nat(j)):
  Wa.small.of(U32.to_nat(j), j, K.le.refl(U32.to_nat(j)), h)

# FACT: those of Pair/tuning.bend
def pays.fine() -> Mm.Pays.fine(Tn.pays()):
  (K.le.of_zero(U32.to_nat(Gc.Ask.most())), (small.is(16384, {==}), (small.is(33554432, {==}), {==})))
