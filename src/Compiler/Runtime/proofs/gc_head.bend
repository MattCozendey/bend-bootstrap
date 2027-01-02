# collector: Native's test of a cell with a header
# ================================================
#
# Bend does not count up to Cell.limit() here (K.Unfold).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt

def eq.cmp(+m: Nat, +x: Bool, +y: Bool) -> {Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), x), y) == Bool.and(Bool.and(Nat.is_eq(m, m), x), y) : Bool}:
  {==}
