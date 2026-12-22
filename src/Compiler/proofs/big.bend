# compiler: the constant of the law
# =================================
#
# Program.need has 16777216 bytes for what every program needs. Bend can only count to such
# a number, one unit after the other, which takes some seconds: so one def does it (counted).
# `bend -o` writes the number as 4096 * 4096 + 0, and there the kernel has nothing to count.

import Base
import ../Naive/proofs/kit.bend as K
import ../Naive/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si

# x has k times 64 units
def Has(k: Nat, x: Nat) -> Bool:
  match k x:
    case 0n _:
      True{}
    case 1n+j 64n+y:
      Has(j, y)
    case 1n+_ _:
      False{}

# b times 4096 units are in a times 4096
def has.mul(b: Nat, a: Nat, h: Li.Le(b, a)) -> {Has(Nat.mul(b, 64n), Nat.add(Nat.mul(a, 4096n), 0n)) == True{} : Bool}:
  match b a:
    case 0n a0:
      {==}
    case 1n+p 1n+q:
      has.mul(p, q, h)
    case 1n+_ 0n:
      K.ff({False{} == True{} : Bool}, h)

def counted() -> {Has(Nat.mul(2181n, 64n), 16777216n) == True{} : Bool}:
  has.mul(2181n, 4096n, {==})
