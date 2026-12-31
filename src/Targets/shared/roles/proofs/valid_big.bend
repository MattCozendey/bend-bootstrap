# roles: two large numbers have 32 bits
# =====================================
#
# {==} would count to 16,777,216 or 1,073,741,824 in ones, and the kernel in Lean stops at 400 million steps. Here the number is a power of two: a word with one
# bit has it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../Pair/tuning.bend as Tu
import ../pays.bend as Py
import ./valid_fine.bend as F

def Pow(k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+p: Nat.double(Pow(p))

# the word with the bit k
def Bit(k: Nat) -> Word(1n+k):
  match k:
    case 0n: WCon{True{}, WNil{}}
    case 1n+(+p): WCon{False{}, Bit(p)}

def bit.nat(k: Nat) -> {N.to(1n+k, Bit(k)) == Pow(k) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, x => Nat.double(x), N.to(1n+p, Bit(p)), Pow(p), bit.nat(p))

# a number with the bit k fits in more than k bits
def fits.wide(+k: Nat, +more: Nat) -> {N.fits(Nat.add(1n+k, more), Pow(k)) == True{} : Bool}:
  +w = {Sd.Word.pad(1n+k, more, Bit(k)) : Word(Nat.add(1n+k, more))}
  %Equal.trans(Nat, N.to(Nat.add(1n+k, more), w), N.to(1n+k, Bit(k)), Pow(k), N.to.pad(1n+k, more, Bit(k)), bit.nat(k)) : {N.fits(Nat.add(1n+k, more), _) == True{} : Bool}
  Db.fits.to(Nat.add(1n+k, more), w)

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

# n is the number with the bit k, and 32 bits hold it
def fits.of(+n: Nat, +k: Nat, +more: Nat, +w: {Nat.add(1n+k, more) == 32n : Nat}, +e: {Pow(k) == n : Nat}) -> F.Fits(n):
  Ft.fits.of(n, (%w : {N.fits(_, n) == True{} : Bool}; %e : {N.fits(Nat.add(1n+k, more), _) == True{} : Bool}; fits.wide(k, more)))

# the number, with its own name in place of the product
def named(+n: Nat, +m: Nat, +e: {n == m : Nat}, h: F.Fits(m)) -> F.Fits(n):
  %Equal.sym(Nat, n, m, e) : F.Fits(_)
  h

# FACT
def most() -> F.Fits(Py.Pays.most(Tu.pays())):
  named(Py.Pays.most(Tu.pays()), 16777216n, {==}, fits.of(16777216n, Nat.add(12n, 12n), 7n, {==}, product(12n, 12n, 4096n, 4096n, {==}, {==})))

# FACT: the number of the test of Collect.then (worker.bend)
def made() -> F.Fits(1073741824n):
  fits.of(1073741824n, Nat.add(Nat.add(6n, 12n), 12n), 1n, {==}, product(Nat.add(6n, 12n), 12n, 262144n, 4096n, product(6n, 12n, 64n, 4096n, {==}, {==}), {==}))
