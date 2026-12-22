# compiler: the constant of the law
# =================================
#
# Program.need has 16777216 bytes for what every program needs. Bend can only count to such
# a number, one unit after the other, which takes half a minute: so one def does it (literal).
# `bend -o` writes the number as 4096 * 4096 + 0, and there the kernel has nothing to count.
# All else speaks of U32 numbers.

import Base
import ../Naive/proofs/lin.bend as Li
import ../shared/wasm/half.bend as H
import ../Runtime/proofs/gc_num.bend as Nm

def literal() -> {Nat.add(Nat.mul(4096n, 4096n), 0n) == 16777216n : Nat}:
  {==}

def zero(n: Nat) -> {n == Nat.add(n, 0n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, m => 1n+m, p, Nat.add(p, 0n), zero(p))

# 4096 * 4096 is 4096 doubled twelve times. n, x: 4096 as it is in the two numbers
def square.of(+n: Nat, +x: Nat, +y: Nat, e: {Nm.Nat.twice(12n, 1n) == x : Nat}, f: {y == Nm.Nat.twice(12n, n) : Nat}) -> {y == Nat.mul(n, x) : Nat}:
  %e : {y == Nat.mul(n, _) : Nat}
  Equal.trans(Nat, y, Nm.Nat.twice(12n, n), Nat.mul(n, Nm.Nat.twice(12n, 1n)), f,
    Equal.trans(Nat, Nm.Nat.twice(12n, n), Nm.Nat.twice(12n, Nat.mul(n, 1n)), Nat.mul(n, Nm.Nat.twice(12n, 1n)),
      Equal.cong(Nat, Nat, m => Nm.Nat.twice(12n, m), n, Nat.mul(n, 1n), Equal.sym(Nat, Nat.mul(n, 1n), n, Nm.mul.one(n))), Nm.mul.twice(12n, n, 1n)))

# m: 4096 * 4096, as a U32
def square.lit(+m: U32, +a: U32, +n: Nat, +x: Nat, fits: {Nm.Twice.fits(12n, a) == True{} : Bool}, e: {Nm.Twice(12n, a) == m : U32}, f: {U32.to_nat(a) == n : Nat}, g: {Nm.Nat.twice(12n, 1n) == x : Nat}) -> {U32.to_nat(m) == Nat.mul(n, x) : Nat}:
  %e : {U32.to_nat(_) == Nat.mul(n, x) : Nat}
  square.of(n, x, U32.to_nat(Nm.Twice(12n, a)), g, (%f : {U32.to_nat(Nm.Twice(12n, a)) == Nm.Nat.twice(12n, _) : Nat}; Nm.lit.twice(12n, a, fits) : {U32.to_nat(Nm.Twice(12n, a)) == Nm.Nat.twice(12n, n) : Nat}))

# eight times the sum of a, 2 r and k is at most m. n: a, as a Nat
def sum.le(+a: U32, +r: U32, +k: U32, +m: U32, +n: Nat, e: {U32.to_nat(a) == n : Nat}, +f1: {Nm.Times.fits(2n, r) == True{} : Bool}, +f2: {H.carry(Nm.Times(2n, r), k) == False{} : Bool}, +f3: {H.carry(a, U32.add(Nm.Times(2n, r), k)) == False{} : Bool},
  +f4: {Nm.Times.fits(8n, U32.add(a, U32.add(Nm.Times(2n, r), k))) == True{} : Bool}, +le: {U32.is_le(Nm.Times(8n, U32.add(a, U32.add(Nm.Times(2n, r), k))), m) == True{} : Bool}) ->
  Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), U32.to_nat(m)):
  +r2 = Nm.Times(2n, r)
  +s = U32.add(r2, k)
  +t = U32.add(a, s)
  %e : Li.Le(Nat.mul(8n, Nat.add(_, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), U32.to_nat(m))
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(r)), U32.to_nat(r2), Nm.lit.mul(2n, r, f1)) : Li.Le(Nat.mul(8n, Nat.add(U32.to_nat(a), Nat.add(_, U32.to_nat(k)))), U32.to_nat(m))
  %Equal.sym(Nat, Nat.add(U32.to_nat(r2), U32.to_nat(k)), U32.to_nat(s), Nm.lit.add(r2, k, f2)) : Li.Le(Nat.mul(8n, Nat.add(U32.to_nat(a), _)), U32.to_nat(m))
  %Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(s)), U32.to_nat(t), Nm.lit.add(a, s, f3)) : Li.Le(Nat.mul(8n, _), U32.to_nat(m))
  %Equal.sym(Nat, Nat.mul(8n, U32.to_nat(t)), U32.to_nat(Nm.Times(8n, t)), Nm.lit.mul(8n, t, f4)) : Li.Le(_, U32.to_nat(m))
  Nm.lit.le(Nm.Times(8n, t), m, le)

# the same, below a number c that is n4 * n4 + 0
def sum.under(+a: U32, +r: U32, +k: U32, +m: U32, +n: Nat, +x: Nat, +y: Nat, +c: Nat, e: {Nat.add(Nat.mul(x, y), 0n) == c : Nat}, q: {U32.to_nat(m) == Nat.mul(x, y) : Nat},
  h: Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), U32.to_nat(m))) -> Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), c):
  %e : Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), _)
  %zero(Nat.mul(x, y)) : Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), _)
  %q : Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), _)
  h

# what every run needs is in what every program gets. 262144: the room that the optimizer
# allows for a block (Build/program.bend: prog.room); 1051000: Select/proofs/spec.bend, Need.words
def enough() -> Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(1051000)))), 16777216n):
  sum.under(24, 262144, 1051000, 16777216, 24n, 4096n, 4096n, 16777216n, literal(), square.lit(16777216, 4096, 4096n, 4096n, {==}, {==}, {==}, {==}), sum.le(24, 262144, 1051000, 16777216, 24n, {==}, {==}, {==}, {==}, {==}, {==}))
