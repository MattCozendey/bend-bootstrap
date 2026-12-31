# roles: large numbers that are powers of two
# ==========================================
#
# {==} would count to 1,073,741,824 in ones, and the kernel in Lean stops at 400 million steps. Here a number is doubled as often as its bit says, as a word of 32
# bits is.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Mu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc

def Pow(k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+p: Nat.double(Pow(p))

def pow.add(a: Nat, +b: Nat) -> {Nat.mul(Pow(a), Pow(b)) == Pow(Nat.add(a, b)) : Nat}:
  match a:
    case 0n: K.add.zero(Pow(b))
    case 1n+(+p): Equal.trans(Nat, Nat.mul(Nat.double(Pow(p)), Pow(b)), Nat.double(Nat.mul(Pow(p), Pow(b))), Nat.double(Pow(Nat.add(p, b))), Su.mul.even(Pow(p), Pow(b)),
      Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(Pow(p), Pow(b)), Pow(Nat.add(p, b)), pow.add(p, b)))

# a product as the front end writes a large number: a * b + 0
def product(+i: Nat, +j: Nat, +a: Nat, +b: Nat, +ea: {Pow(i) == a : Nat}, +eb: {Pow(j) == b : Nat}) -> {Pow(Nat.add(i, j)) == Nat.add(Nat.mul(a, b), 0n) : Nat}:
  %ea : {Pow(Nat.add(i, j)) == Nat.add(Nat.mul(_, b), 0n) : Nat}
  %eb : {Pow(Nat.add(i, j)) == Nat.add(Nat.mul(Pow(i), _), 0n) : Nat}
  Equal.trans(Nat, Pow(Nat.add(i, j)), Nat.mul(Pow(i), Pow(j)), Nat.add(Nat.mul(Pow(i), Pow(j)), 0n), Equal.sym(Nat, Nat.mul(Pow(i), Pow(j)), Pow(Nat.add(i, j)), pow.add(i, j)),
    Equal.sym(Nat, Nat.add(Nat.mul(Pow(i), Pow(j)), 0n), Nat.mul(Pow(i), Pow(j)), K.add.zero(Nat.mul(Pow(i), Pow(j)))))

def twice.double(k: Nat, +n: Nat) -> {Mu.Nat.twice(k, Nat.double(n)) == Nat.double(Mu.Nat.twice(k, n)) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+p): twice.double(p, Nat.double(n))

def pow.twice(k: Nat) -> {Pow(k) == Mu.Nat.twice(k, 1n) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+p): Equal.trans(Nat, Nat.double(Pow(p)), Nat.double(Mu.Nat.twice(p, 1n)), Mu.Nat.twice(p, Nat.double(1n)), Equal.cong(Nat, Nat, x => Nat.double(x), Pow(p), Mu.Nat.twice(p, 1n), pow.twice(p)),
      Equal.sym(Nat, Mu.Nat.twice(p, Nat.double(1n)), Nat.double(Mu.Nat.twice(p, 1n)), twice.double(p, 1n)))

# w is the word with the bit k
def pow.word(+k: Nat, +w: U32, ew: {Mu.Twice(k, 1) == w : U32}, +h: {Mu.Twice.fits(k, 1) == True{} : Bool}) -> {Pow(k) == U32.to_nat(w) : Nat}:
  %ew : {Pow(k) == U32.to_nat(_) : Nat}
  Equal.trans(Nat, Pow(k), Mu.Nat.twice(k, 1n), U32.to_nat(Mu.Twice(k, 1)), pow.twice(k), Equal.sym(Nat, U32.to_nat(Mu.Twice(k, 1)), Mu.Nat.twice(k, 1n), Mu.lit.twice(k, 1, h)))

# FACT: a number is a word of 32 bits
def number(+n: Nat, +k: Nat, +w: U32, e: {Pow(k) == n : Nat}, ew: {Mu.Twice(k, 1) == w : U32}, +h: {Mu.Twice.fits(k, 1) == True{} : Bool}) -> {n == U32.to_nat(w) : Nat}:
  %e : {_ == U32.to_nat(w) : Nat}
  pow.word(k, w, ew, h)

# FACT: it is at most another
def number.le(+n: Nat, +k: Nat, +w: U32, +b: U32, e: {Pow(k) == n : Nat}, ew: {Mu.Twice(k, 1) == w : U32}, +h: {Mu.Twice.fits(k, 1) == True{} : Bool}, le: {U32.is_le(w, b) == True{} : Bool}) -> Gc.Le(n, U32.to_nat(b)):
  %Equal.sym(Nat, n, U32.to_nat(w), number(n, k, w, e, ew, h)) : Gc.Le(_, U32.to_nat(b))
  Mu.lit.le(w, b, le)

# FACT: so is twice the number
def double.le(+n: Nat, +k: Nat, +w: U32, +b: U32, e: {Pow(k) == n : Nat}, ew: {Mu.Twice(1n+k, 1) == w : U32}, +h: {Mu.Twice.fits(1n+k, 1) == True{} : Bool}, le: {U32.is_le(w, b) == True{} : Bool}) -> Gc.Le(Nat.add(n, n), U32.to_nat(b)):
  %e : Gc.Le(Nat.add(_, _), U32.to_nat(b))
  %Mu.double.add(Pow(k)) : Gc.Le(_, U32.to_nat(b))
  number.le(Nat.double(Pow(k)), 1n+k, w, b, {==}, ew, h, le)
