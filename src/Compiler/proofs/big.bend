# compiler: the constant of the law
# =================================
#
# Program.need has 16777216 bytes for what every program needs. Bend and the kernel can
# only count to such a number, one unit after the other, and the kernel takes at most
# 400,000,000 steps for one def. So one def counts, once, as far as the proof needs.

import Base
import ../../Shared/shared.bend as Sd
import ../Drive/impl.bend as Dr
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../Runtime/proofs/gc_num.bend as N

# x has k times 64 units
def Has(k: Nat, x: Nat) -> Bool:
  match k x:
    case 0n _:
      True{}
    case 1n+j 64n+y:
      Has(j, y)
    case 1n+_ _:
      False{}

def counted() -> {Has(U32.to_nat(139600), 16777216n) == True{} : Bool}:
  {==}
