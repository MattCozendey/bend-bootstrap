# Link: a program with functions has pages
# ========================================
#
# This is so for fewer than 2^27 functions: Form.pages does not overflow then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../impl.bend as Lk
import ../../../../Shared/proofs/nat.bend as T
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/lin.bend as L

def half.le(a: Nat, n: Nat, h: K.Yes(Nat.is_le(Nat.double(a), n))) -> K.Yes(Nat.is_le(a, Q.half(n))):
  match a n:
    case 0n +m:
      K.le.of_zero(Q.half(m))
    case 1n+b 0n:
      h
    case 1n+b 1n+0n:
      h
    case 1n+b 1n+(1n+m):
      half.le(b, m, h)

# 2^k <= n: n halved k times is not 0
def halved.ge(k: Nat, +n: Nat, h: K.Yes(Nat.is_le(Q.times2(k, 1n), n))) -> K.Yes(Nat.is_le(1n, Q.halved(k, n))):
  match k:
    case 0n:
      h
    case 1n++j:
      halved.ge(j, Q.half(n), half.le(Q.times2(j, 1n), n, (%Equal.sym(Nat, Nat.double(Q.times2(j, 1n)), Q.times2(1n+j, 1n), Q.times2.out(j, 1n)) : K.Yes(Nat.is_le(_, n)); h)))

def mul.u32(+a: Nat, +b: Nat, +h: K.Yes(N.fits(32n, a))) -> {U32.mul(U32.from_nat(a), U32.from_nat(b)) == U32.from_nat(Nat.mul(a, b)) : U32}:
  -t1 = U32.from_nat(Nat.mul(a, b))
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.mul(_, U32.from_nat(b)) == t1 : U32}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.mul(U32{N.from(32n, a)}, _) == t1 : U32}
  %Equal.sym(U32, t1, U32{N.from(32n, Nat.mul(a, b))}, N.u32.from(Nat.mul(a, b))) : {U32.mul(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  %U.mul(32n, a, b, h) : {U32{Word.mul(32n, N.from(32n, a), N.from(32n, b))} == U32{_} : U32}
  {==}

# no overflow
def sum.fits(+n: Nat, +k: Nat, +hn: K.Yes(N.fits(27n, n)), +hk: K.Yes(N.fits(29n, k))) -> K.Yes(N.fits(32n, Nat.add(Nat.mul(n, 19n), k))):
  -t1 = Nat.add(Nat.mul(n, 16n), Nat.mul(n, 3n))
  %Equal.sym(Nat, Nat.mul(n, 19n), t1, L.mul.sum(n, 16n, 3n)) : K.Yes(N.fits(32n, Nat.add(_, k)))
  %Equal.sym(Nat, Nat.add(t1, k), Nat.add(Nat.mul(n, 16n), Nat.add(Nat.mul(n, 3n), k)), K.add.assoc(Nat.mul(n, 16n), Nat.mul(n, 3n), k)) : K.Yes(N.fits(32n, _))
  U.fits.sum(Nat.mul(n, 16n), Nat.add(Nat.mul(n, 3n), k), 31n, (%Equal.sym(Nat, Nat.mul(n, Q.times2(4n, 1n)), Q.times2(4n, n), Dou.mul.times2(4n, n)) : K.Yes(N.fits(31n, _)); Dou.fits.times2(4n, 27n, n, hn)), N.fits.more(30n, 1n, Nat.add(Nat.mul(n, 3n), k), U.fits.sum(Nat.mul(n, 3n), k, 29n, U.fits.mul(27n, 2n, n, 3n, hn, {==}), hk)))

# a number that has no bit from the bit k on
def zero.fits(k: Nat, +n: Nat, e: {Q.halved(k, n) == 0n : Nat}) -> K.Yes(N.fits(k, n)):
  match k:
    case 0n:
      %Equal.sym(Nat, n, 0n, e) : K.Yes(N.fits(0n, _))
      {==}
    case 1n++j:
      %Q.halves(n) : K.Yes(N.fits(1n+j, _))
      Q.fits.bit(Q.odd(n), Q.half(n), j, zero.fits(j, Q.half(n), e))

# whether there are fewer than 2^21 functions, as Form.of asks it
def Few(+n: Nat) -> Bool:
  U32.is_zero(U32.shrn(U32.from_nat(n), 21n))

def few.bits(+n: Nat, +hn: K.Yes(N.fits(27n, n)), h: K.Yes(Few(n))) -> K.Yes(N.fits(21n, n)):
  +h32 = N.fits.more(27n, 5n, n, hn)
  +q = Q.halved(21n, n)
  -t1 = U32.from_nat(q)
  +e = {Equal.trans(U32, t1, U32.shrn(U32.from_nat(n), 21n), 0, Equal.sym(U32, U32.shrn(U32.from_nat(n), 21n), t1, U321.shrn(21n, n, h32)), Q.eq.of(U32.shrn(U32.from_nat(n), 21n), 0, h)) : {t1 == 0 : U32}}
  zero.fits(21n, n, (%U321.to.from(q, N.fits.le(32n, q, n, Dou.halved.le(21n, n), h32)) : {_ == 0n : Nat}; Equal.cong(U32, Nat, x => U32.to_nat(x), t1, 0, e)))

# no overflow for few functions
def few.sum(+n: Nat, +k: Nat, +h: K.Yes(N.fits(21n, n)), +hk: K.Yes(N.fits(26n, k))) -> K.Yes(N.fits(27n, Nat.add(Nat.mul(n, 28n), k))):
  U.fits.sum(Nat.mul(n, 28n), k, 26n, U.fits.mul(21n, 5n, n, 28n, h, {==}), hk)

# 2^e pages of numbers: k is 2^e - 1, and i is 1 + j
def one.page(+m: Nat, +j: Nat, +i: U32, +k: Nat, +e: Nat, +c: U32, +w: Nat, ei: {i == U32.from_nat(1n+j) : U32}, ek: {1n+k == Q.times2(e, 1n) : Nat}, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat},
  +hm: K.Yes(N.fits(27n, 1n+m)), +hx: K.Yes(N.fits(32n, Nat.add(Nat.mul(1n+m, 1n+j), k)))) ->
  K.Yes(U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), i), c), Nat.add(4n, w)))):
  -t2 = U32.from_nat(k)
  -t1 = U32.from_nat(1n+m)
  +x = Nat.add(Nat.mul(1n+m, 1n+j), k)
  -t3 = U32.to_nat(U32.from_nat(Q.halved(e, x)))
  +ge = {(%ek : K.Yes(Nat.is_le(_, x)); (%K.add.comm(k, Nat.mul(1n+m, 1n+j)) : K.Yes(Nat.is_le(1n+k, _)); %Equal.sym(Nat, Nat.add(k, Nat.mul(1n+m, 1n+j)), 1n+Nat.add(k, Nat.add(j, Nat.mul(m, 1n+j))), K.add.succ(k, Nat.add(j, Nat.mul(m, 1n+j)))) : K.Yes(Nat.is_le(1n+k, _)); K.le.add(k, Nat.add(j, Nat.mul(m, 1n+j))))) : K.Yes(Nat.is_le(Q.times2(e, 1n), x))}
  %ew : K.Yes(U32.is_lt(0, U32.shrn(U32.add(U32.mul(t1, i), c), _)))
  %Equal.sym(U32, c, t2, ec) : K.Yes(U32.is_lt(0, U32.shrn(U32.add(U32.mul(t1, i), _), e)))
  %Equal.sym(U32, i, U32.from_nat(1n+j), ei) : K.Yes(U32.is_lt(0, U32.shrn(U32.add(U32.mul(t1, _), t2), e)))
  %Equal.sym(U32, U32.mul(t1, U32.from_nat(1n+j)), U32.from_nat(Nat.mul(1n+m, 1n+j)), mul.u32(1n+m, 1n+j, N.fits.more(27n, 5n, 1n+m, hm))) : K.Yes(U32.is_lt(0, U32.shrn(U32.add(_, t2), e)))
  %Equal.sym(U32, U32.add(U32.from_nat(Nat.mul(1n+m, 1n+j)), t2), U32.from_nat(x), U.add(Nat.mul(1n+m, 1n+j), k)) : K.Yes(U32.is_lt(0, U32.shrn(_, e)))
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), e), U32.from_nat(Q.halved(e, x)), U321.shrn(e, x, hx)) : K.Yes(U32.is_lt(0, _))
  %Equal.sym(Bool, U32.is_lt(0, U32.from_nat(Q.halved(e, x))), Nat.is_lt(0n, t3), T.lt.to(0, U32.from_nat(Q.halved(e, x)))) : K.Yes(_)
  %Equal.sym(Nat, t3, Q.halved(e, x), U321.to.from(Q.halved(e, x), N.fits.le(32n, Q.halved(e, x), x, Dou.halved.le(e, x), hx))) : K.Yes(Nat.is_lt(0n, _))
  K.le.lt(0n, Q.halved(e, x), halved.ge(e, x, ge))

# FACT: a program with a function has a page
def form.some(+m: Nat, +hm: K.Yes(N.fits(27n, 1n+m))) -> K.Yes(U32.is_lt(0, Lk.Form.count(Lk.Form.of(U32.from_nat(1n+m))))):
  By.bool.of(Few(1n+m), b => K.Yes(U32.is_lt(0, Lk.Form.count(Lk.Form.pick(b, U32.from_nat(1n+m))))), eb => one.page(m, 27n, 28, 511n, 9n, 511, 5n, {==}, {==}, {==}, {==}, hm, N.fits.more(27n, 5n, Nat.add(Nat.mul(1n+m, 28n), 511n), few.sum(1n+m, 511n, few.bits(1n+m, hm, eb), {==}))), eb => one.page(m, 18n, 19, 2047n, 11n, 2047, 7n, {==}, {==}, {==}, {==}, hm, sum.fits(1n+m, 2047n, hm, {==})))
