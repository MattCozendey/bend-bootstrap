# Link: kinds in a range
# ======================
#
# The code of a test finds whether a kind is one of the m kinds from c on by one
# subtraction and one comparison of 64 bits (Range).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ./table.bend as Tb
import ./nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../Native/impl.bend as Im
import ./terms.bend as Te

def Range(+k: U32, +c: U32, m: U32) -> Bool:
  U321.Lt(H.minus(0, 0, U32.is_ge(k, c)), U32.sub(k, c), 0, m)

def and.Range(x: Im.Wd, hy: U32) -> Bool:
  Bool.and(Te.is_some.of2(x), Range(U32.shrn(hy, 7n), 18, 32))


# a kind from 64 on is past each range of kinds that ends before 64
def past(+x: U32, +c: Nat, +m: Nat, big: K.Yes(U32.is_le(64, x)), +hc: K.Yes(N.fits(32n, c)), +hm: K.Yes(N.fits(32n, m)), h: @r: Nat -> K.No(Bool.and(Nat.is_le(c, 64n+r), Nat.is_lt(Nat.sub(64n+r, c), m)))) ->
  K.No(Range(x, U.U(c), U.U(m))):
  +a = U32.to_nat(x)
  -t4 = U32.sub(U.U(a), U.U(c))
  -t3 = Nat.is_lt(Nat.sub(a, c), m)
  -t2 = Bool.and(Nat.is_le(c, a), t3)
  -t1 = U32.is_lt(t4, U.U(m))
  +r = Nat.sub(a, 64n)
  %U321.back(x) : K.No(Range(_, U.U(c), U.U(m)))
  %Equal.sym(Bool, Range(U.U(a), U.U(c), U.U(m)), t2, (%Equal.sym(Bool, U321.Lt(H.minus(0, 0, U32.is_ge(U.U(a), U.U(c))), t4, 0, U.U(m)), Bool.and(U32.is_ge(U.U(a), U.U(c)), t1), By.bool(U32.is_ge(U.U(a), U.U(c)), b => {U321.Lt(H.minus(0, 0, b), t4, 0, U.U(m)) == Bool.and(b, t1) : Bool}, {==}, {==})) : {_ == t2 : Bool}; %Equal.sym(Cmp, U32.cmp(U.U(a), U.U(c)), Nat.cmp(a, c), U.cmp(a, c, Dou.fits.u32(x), hc)) : {Bool.and(Cmp.is_ge(_), t1) == t2 : Bool}; %Equal.sym(Bool, Cmp.is_ge(Nat.cmp(a, c)), Nat.is_le(c, a), Dv.ge.le(a, c)) : {Bool.and(_, t1) == t2 : Bool}; By.bool.of(Nat.is_le(c, a), b2 => {Bool.and(b2, t1) == Bool.and(b2, t3) : Bool}, +e => (%Equal.sym(U32, t4, U.U(Nat.sub(a, c)), U.sub(a, c, e)) : {U32.is_lt(_, U.U(m)) == t3 : Bool}; %Equal.sym(Cmp, U32.cmp(U.U(Nat.sub(a, c)), U.U(m)), Nat.cmp(Nat.sub(a, c), m), U.cmp(Nat.sub(a, c), m, N.fits.part(c, 32n, Nat.sub(a, c), (%Equal.sym(Nat, Nat.add(c, Nat.sub(a, c)), a, K.le.sub(c, a, e)) : K.Yes(N.fits(32n, _)); Dou.fits.u32(x) : K.Yes(N.fits(32n, Nat.add(c, Nat.sub(a, c)))))), hm)) : {Cmp.is_lt(_) == t3 : Bool}; {==}), e => {==}))) : K.No(_)
  %K.le.sub(64n, a, Q.le.nat(64, x, big)) : K.No(Bool.and(Nat.is_le(c, _), Nat.is_lt(Nat.sub(_, c), m)))
  h(r)

# so is a label
def lab(+n: Nu.Nums, +k: Tb.Key(), +c: Nat, +m: Nat, md: Nu.Made(n), u: Nu.Used(n, k), +hc: K.Yes(N.fits(32n, c)), +hm: K.Yes(N.fits(32n, m)), h: @r: Nat -> K.No(Bool.and(Nat.is_le(c, 64n+r), Nat.is_lt(Nat.sub(64n+r, c), m)))) ->
  K.No(Range(Nu.Lab(n, k), U.U(c), U.U(m))):
  past(Nu.Lab(n, k), c, m, Nu.used(n, k, md, u), hc, hm, h)
