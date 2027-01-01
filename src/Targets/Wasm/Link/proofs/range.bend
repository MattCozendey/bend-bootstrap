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
import ../../../../Shared/proofs/nums.bend as Nms

def Range(+k: U32, +c: U32, m: U32) -> Bool:
  U321.Lt(H.minus(0, 0, U32.is_ge(k, c)), U32.sub(k, c), 0, m)

def range.of(b: Bool, +x: U32, +m: U32) -> {U321.Lt(H.minus(0, 0, b), x, 0, m) == Bool.and(b, U32.is_lt(x, m)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def cmp.nat(+a: Nat, +b: Nat, +ha: {N.fits(Nms.n32(), a) == True{} : Bool}, +hb: {N.fits(Nms.n32(), b) == True{} : Bool}) -> {U32.cmp(U.U(a), U.U(b)) == Nat.cmp(a, b) : Cmp}:
  U.cmp(a, b, ha, hb)

def range.if(b: Bool, +a: Nat, +c: Nat, +m: Nat, +ha: {N.fits(Nms.n32(), a) == True{} : Bool}, +hm: {N.fits(Nms.n32(), m) == True{} : Bool}, +e: {Nat.is_le(c, a) == b : Bool}) ->
  {Bool.and(b, U32.is_lt(U32.sub(U.U(a), U.U(c)), U.U(m))) == Bool.and(b, Nat.is_lt(Nat.sub(a, c), m)) : Bool}:
  match b:
    case True{}:
      %Equal.sym(U32, U32.sub(U.U(a), U.U(c)), U.U(Nat.sub(a, c)), U.sub(a, c, e)) : {U32.is_lt(_, U.U(m)) == Nat.is_lt(Nat.sub(a, c), m) : Bool}
      %Equal.sym(Cmp, U32.cmp(U.U(Nat.sub(a, c)), U.U(m)), Nat.cmp(Nat.sub(a, c), m), cmp.nat(Nat.sub(a, c), m, N.fits.part(c, Nms.n32(), Nat.sub(a, c), (%Equal.sym(Nat, Nat.add(c, Nat.sub(a, c)), a, K.le.sub(c, a, e)) : {N.fits(Nms.n32(), _) == True{} : Bool}; ha : {N.fits(Nms.n32(), Nat.add(c, Nat.sub(a, c))) == True{} : Bool})), hm)) :
        {Cmp.is_lt(_) == Nat.is_lt(Nat.sub(a, c), m) : Bool}
      {==}
    case False{}:
      {==}

def ge.le(a: Nat, b: Nat) -> {Cmp.is_ge(Nat.cmp(a, b)) == Nat.is_le(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      ge.le(p, q)

def range(+a: Nat, +c: Nat, +m: Nat, +ha: {N.fits(Nms.n32(), a) == True{} : Bool}, +hc: {N.fits(Nms.n32(), c) == True{} : Bool}, +hm: {N.fits(Nms.n32(), m) == True{} : Bool}) -> {Range(U.U(a), U.U(c), U.U(m)) == Bool.and(Nat.is_le(c, a), Nat.is_lt(Nat.sub(a, c), m)) : Bool}:
  %Equal.sym(Bool, U321.Lt(H.minus(0, 0, U32.is_ge(U.U(a), U.U(c))), U32.sub(U.U(a), U.U(c)), 0, U.U(m)), Bool.and(U32.is_ge(U.U(a), U.U(c)), U32.is_lt(U32.sub(U.U(a), U.U(c)), U.U(m))), range.of(U32.is_ge(U.U(a), U.U(c)), U32.sub(U.U(a), U.U(c)), U.U(m))) :
    {_ == Bool.and(Nat.is_le(c, a), Nat.is_lt(Nat.sub(a, c), m)) : Bool}
  %Equal.sym(Cmp, U32.cmp(U.U(a), U.U(c)), Nat.cmp(a, c), cmp.nat(a, c, ha, hc)) : {Bool.and(Cmp.is_ge(_), U32.is_lt(U32.sub(U.U(a), U.U(c)), U.U(m))) == Bool.and(Nat.is_le(c, a), Nat.is_lt(Nat.sub(a, c), m)) : Bool}
  %Equal.sym(Bool, Cmp.is_ge(Nat.cmp(a, c)), Nat.is_le(c, a), ge.le(a, c)) : {Bool.and(_, U32.is_lt(U32.sub(U.U(a), U.U(c)), U.U(m))) == Bool.and(Nat.is_le(c, a), Nat.is_lt(Nat.sub(a, c), m)) : Bool}
  range.if(Nat.is_le(c, a), a, c, m, ha, hm, {==})

# a kind from 64 on is past each range of kinds that ends before 64
def past(+x: U32, +c: Nat, +m: Nat, big: {U32.is_le(64, x) == True{} : Bool}, +hc: {N.fits(Nms.n32(), c) == True{} : Bool}, +hm: {N.fits(Nms.n32(), m) == True{} : Bool}, h: @r: Nat -> {Bool.and(Nat.is_le(c, 64n+r), Nat.is_lt(Nat.sub(64n+r, c), m)) == False{} : Bool}) ->
  {Range(x, U.U(c), U.U(m)) == False{} : Bool}:
  +a = U32.to_nat(x)
  +r = Nat.sub(a, Nms.n64())
  %U321.back(x) : {Range(_, U.U(c), U.U(m)) == False{} : Bool}
  %Equal.sym(Bool, Range(U.U(a), U.U(c), U.U(m)), Bool.and(Nat.is_le(c, a), Nat.is_lt(Nat.sub(a, c), m)), range(a, c, m, Dou.fits.u32(x), hc, hm)) : {_ == False{} : Bool}
  %K.le.sub(Nms.n64(), a, Q.le.nat(64, x, big)) : {Bool.and(Nat.is_le(c, _), Nat.is_lt(Nat.sub(_, c), m)) == False{} : Bool}
  h(r)

# so is a label
def lab(+n: Nu.Nums, +k: Tb.Key(), +c: Nat, +m: Nat, md: Nu.Made(n), u: Nu.Used(n, k), +hc: {N.fits(Nms.n32(), c) == True{} : Bool}, +hm: {N.fits(Nms.n32(), m) == True{} : Bool}, h: @r: Nat -> {Bool.and(Nat.is_le(c, 64n+r), Nat.is_lt(Nat.sub(64n+r, c), m)) == False{} : Bool}) ->
  {Range(Nu.Lab(n, k), U.U(c), U.U(m)) == False{} : Bool}:
  past(Nu.Lab(n, k), c, m, Nu.used(n, k, md, u), hc, hm, h)
