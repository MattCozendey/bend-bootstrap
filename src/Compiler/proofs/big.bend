# compiler: the constant of the law
# =================================
#
# Program.need has 16777216 bytes for what every program needs. Bend can only count to such
# a number, one unit after the other, which takes half a minute: so one def does it (literal).
# `bend -o` writes the number as 4096 * 4096 + 0, and there the kernel has nothing to count.
# All else speaks of U32 numbers.

import Base
import ../Naive/proofs/lin.bend as Li
import ../Runtime/proofs/gc_num.bend as Nm

def literal() -> {Nat.add(Nat.mul(4096n, 4096n), 0n) == 16777216n : Nat}:
  {==}

def zero(n: Nat) -> {n == Nat.add(n, 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, p, Nat.add(p, 0n), zero(p))

# 4096 * 4096 is 4096 doubled twelve times
def square() -> {U32.to_nat(16777216) == Nat.mul(4096n, 4096n) : Nat}:
  Equal.trans(Nat, U32.to_nat(16777216), Nm.Nat.twice(12n, U32.to_nat(4096)), Nat.mul(4096n, 4096n), Nm.lit.twice(12n, 4096, {==}),
    Equal.trans(Nat, Nm.Nat.twice(12n, 4096n), Nm.Nat.twice(12n, Nat.mul(4096n, 1n)), Nat.mul(4096n, 4096n), {==}, Nm.mul.twice(12n, 4096n, 1n)))
