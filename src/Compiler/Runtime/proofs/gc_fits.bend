# collector: numbers that a word holds
# ====================================
#
# An address is less than the words of 2^16 pages; a sum of two of them and of the
# words that a function may ask for has 32 bits.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../shared/wasm/num.bend as N
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_num.bend as M
import ./gc_lin.bend as L

def fits.of(+n: Nat, h: {N.fits(32n, n) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Nat.is_eq(U32.to_nat(_), n) == True{} : Bool}
  h

# a number that is at most k
def fits.le(+n: Nat, +k: U32, +h: Sp.Le(n, U32.to_nat(k))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  fits.of(n, N.fits.le(32n, n, U32.to_nat(k), h, M.lit.fits(k)))

# the most words of a memory, as a U32
def Top() -> U32:
  M.Twice(13n, Sp.Pages.most())

def Words() -> Nat:
  Nat.mul(U32.to_nat(Sp.Pages.most()), Nt.Page.words())

def words.eq(+k: U32, +h: {M.Twice.fits(13n, k) == True{} : Bool}) -> {U32.to_nat(M.Twice(13n, k)) == Nat.mul(U32.to_nat(k), Nt.Page.words()) : Nat}:
  Equal.trans(Nat, U32.to_nat(M.Twice(13n, k)), M.Nat.twice(13n, U32.to_nat(k)), Nat.mul(U32.to_nat(k), Nt.Page.words()), M.lit.twice(13n, k, h), M.pages.twice(U32.to_nat(k)))

# the words of a memory of at most n pages, which are at most k
def pages.le(+n: Nat, +k: Nat, +w: Nat, h: Sp.Le(n, k)) -> Sp.Le(Nat.mul(n, w), Nat.mul(k, w)):
  L.le.mul(n, k, w, h)

def sum.le(+n: Nat, +a: U32, +b: U32, +x: Nat, +e: {U32.to_nat(b) == x : Nat}, +t: {H.carry(b, b) == False{} : Bool}, +u: {H.carry(a, U32.add(b, b)) == False{} : Bool},
  +h: Sp.Le(n, Nat.add(U32.to_nat(a), Nat.add(x, x)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  fits.le(n, U32.add(a, U32.add(b, b)),
    (%M.lit.add(a, U32.add(b, b), u) : Sp.Le(n, _);
     %M.lit.add(b, b, t) : Sp.Le(n, Nat.add(U32.to_nat(a), _));
     %Equal.sym(Nat, U32.to_nat(b), x, e) : Sp.Le(n, Nat.add(U32.to_nat(a), Nat.add(_, _)));
     h : Sp.Le(n, U32.to_nat(U32.add(a, U32.add(b, b))))))
