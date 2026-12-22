# compiler: the constant of the law
# =================================
#
# Program.need has 16777216 bytes for what every program needs. Bend can only count to such
# a number, one unit after the other, which takes half a minute: so one def does it (literal).
# `bend -o` writes the number as 4096 * 4096 + 0, and there the kernel has nothing to count.

import Base
import ../Naive/proofs/lin.bend as Li

def literal() -> {Nat.add(Nat.mul(4096n, 4096n), 0n) == 16777216n : Nat}:
  {==}

# the room that the optimizer allows for a block (Build/program.bend: prog.room)
def room() -> {Nat.mul(64n, 4096n) == U32.to_nat(262144) : Nat}:
  {==}

# the words that every run needs (Select/proofs/spec.bend: Need.words)
def fixed() -> {Nat.add(Nat.mul(256n, 4096n), 2424n) == U32.to_nat(1051000) : Nat}:
  {==}

# with x for 4096
def few(+x: Nat, +h: Li.Le(19584n, Nat.mul(5n, x))) -> Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, Nat.mul(64n, x)), Nat.add(Nat.mul(256n, x), 2424n)))), Nat.add(Nat.mul(4096n, x), 0n)):
  Li.lin([x], [Li.Hy{1n, Li.Ex.k{19584n}, Li.Ex.mul{5n, Li.Ex.v{0n}}}],
    Li.Ex.mul{8n, Li.Ex.add{Li.Ex.k{24n}, Li.Ex.add{Li.Ex.mul{2n, Li.Ex.mul{64n, Li.Ex.v{0n}}}, Li.Ex.add{Li.Ex.mul{256n, Li.Ex.v{0n}}, Li.Ex.k{2424n}}}}},
    Li.Ex.add{Li.Ex.mul{4096n, Li.Ex.v{0n}}, Li.Ex.k{0n}}, {==}, (h, {==}))

# what every run needs is in what every program gets
def enough() -> Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(1051000)))), 16777216n):
  %literal : Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(1051000)))), _)
  %room : Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, _), U32.to_nat(1051000)))), Nat.add(Nat.mul(4096n, 4096n), 0n))
  %fixed : Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, Nat.mul(64n, 4096n)), _))), Nat.add(Nat.mul(4096n, 4096n), 0n))
  few(4096n, {==})
