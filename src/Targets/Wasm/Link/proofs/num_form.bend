# Link: a program with functions has pages
# ========================================
#
# This is so for fewer than 2^27 functions: Form.pages does not overflow then.

import Base
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../impl.bend as Lk
import ../../../../Shared/proofs/nat.bend as T
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

def half.le(a: Nat, n: Nat, h: {Nat.is_le(Nat.double(a), n) == True{} : Bool}) -> {Nat.is_le(a, Q.half(n)) == True{} : Bool}:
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
def halved.ge(k: Nat, +n: Nat, h: {Nat.is_le(Q.times2(k, 1n), n) == True{} : Bool}) -> {Nat.is_le(1n, Q.halved(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      halved.ge(j, Q.half(n), half.le(Q.times2(j, 1n), n, (%Equal.sym(Nat, Nat.double(Q.times2(j, 1n)), Q.times2(1n+j, 1n), Q.times2.out(j, 1n)) : {Nat.is_le(_, n) == True{} : Bool}; h)))

def mul.u32(+a: Nat, +b: Nat, +h: {N.fits(Nu.n32(), a) == True{} : Bool}) -> {U32.mul(U32.from_nat(a), U32.from_nat(b)) == U32.from_nat(Nat.mul(a, b)) : U32}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(Nu.n32(), a)}, N.u32.from(a)) : {U32.mul(_, U32.from_nat(b)) == U32.from_nat(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(Nu.n32(), b)}, N.u32.from(b)) : {U32.mul(U32{N.from(Nu.n32(), a)}, _) == U32.from_nat(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.mul(a, b)), U32{N.from(Nu.n32(), Nat.mul(a, b))}, N.u32.from(Nat.mul(a, b))) : {U32.mul(U32{N.from(Nu.n32(), a)}, U32{N.from(Nu.n32(), b)}) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.mul(Nu.n32(), N.from(Nu.n32(), a), N.from(Nu.n32(), b)), N.from(Nu.n32(), Nat.mul(a, b)), U.mul(Nu.n32(), a, b, h))

def sixteen(+n: Nat, +h: {N.fits(Nu.n27(), n) == True{} : Bool}) -> {N.fits(Nu.n31(), Nat.mul(n, Nu.n16())) == True{} : Bool}:
  %Equal.sym(Nat, Nat.mul(n, Q.times2(4n, 1n)), Q.times2(4n, n), A.mul.times2(4n, n)) : {N.fits(Nu.n31(), _) == True{} : Bool}
  Dou.fits.times2(4n, Nu.n27(), n, h)

# no overflow
def sum.fits(+n: Nat, +k: Nat, +hn: {N.fits(Nu.n27(), n) == True{} : Bool}, +hk: {N.fits(Nu.n29(), k) == True{} : Bool}) -> {N.fits(Nu.n32(), Nat.add(Nat.mul(n, Nu.n19()), k)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.mul(n, Nu.n19()), Nat.add(Nat.mul(n, Nu.n16()), Nat.mul(n, 3n)), Li.mul.add.r(n, Nu.n16(), 3n)) : {N.fits(Nu.n32(), Nat.add(_, k)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(n, Nu.n16()), Nat.mul(n, 3n)), k), Nat.add(Nat.mul(n, Nu.n16()), Nat.add(Nat.mul(n, 3n), k)), K.add.assoc(Nat.mul(n, Nu.n16()), Nat.mul(n, 3n), k)) : {N.fits(Nu.n32(), _) == True{} : Bool}
  U.fits.sum(Nat.mul(n, Nu.n16()), Nat.add(Nat.mul(n, 3n), k), Nu.n31(), sixteen(n, hn), N.fits.more(Nu.n30(), 1n, Nat.add(Nat.mul(n, 3n), k), U.fits.sum(Nat.mul(n, 3n), k, Nu.n29(), U.fits.mul(Nu.n27(), 2n, n, 3n, hn, {==}), hk)))

def half.small(n: Nat) -> {Nat.is_le(Q.half(n), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+0n:
      {==}
    case 1n+(1n++m):
      K.le.succ(Q.half(m), m, half.small(m))

def halved.le(k: Nat, +n: Nat) -> {Nat.is_le(Q.halved(k, n), n) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++j:
      K.le.trans(Q.halved(j, Q.half(n)), Q.half(n), n, halved.le(j, Q.half(n)), half.small(n))

# a number that has no bit from the bit k on
def zero.fits(k: Nat, +n: Nat, e: {Q.halved(k, n) == 0n : Nat}) -> {N.fits(k, n) == True{} : Bool}:
  match k:
    case 0n:
      %Equal.sym(Nat, n, 0n, e) : {N.fits(0n, _) == True{} : Bool}
      {==}
    case 1n++j:
      %Q.halves(n) : {N.fits(1n+j, _) == True{} : Bool}
      Q.fits.bit(Q.odd(n), Q.half(n), j, zero.fits(j, Q.half(n), e))

# whether there are fewer than 2^21 functions, as Form.of asks it
def Few(+n: Nat) -> Bool:
  U32.is_zero(U32.shrn(U32.from_nat(n), Nu.n21()))

def few.bits(+n: Nat, +hn: {N.fits(Nu.n27(), n) == True{} : Bool}, h: {Few(n) == True{} : Bool}) -> {N.fits(Nu.n21(), n) == True{} : Bool}:
  +h32 = N.fits.more(Nu.n27(), 5n, n, hn)
  +q = Q.halved(Nu.n21(), n)
  +e = {Equal.trans(U32, U32.from_nat(q), U32.shrn(U32.from_nat(n), Nu.n21()), 0, Equal.sym(U32, U32.shrn(U32.from_nat(n), Nu.n21()), U32.from_nat(q), U321.shrn(Nu.n21(), n, h32)), U.zero.eq(U32.shrn(U32.from_nat(n), Nu.n21()), h)) : {U32.from_nat(q) == 0 : U32}}
  zero.fits(Nu.n21(), n, Equal.trans(Nat, q, U32.to_nat(U32.from_nat(q)), 0n,
    Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, U321.to.from(q, N.fits.le(Nu.n32(), q, n, halved.le(Nu.n21(), n), h32))), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(q), 0, e)))

# no overflow for few functions
def few.sum(+n: Nat, +k: Nat, +h: {N.fits(Nu.n21(), n) == True{} : Bool}, +hk: {N.fits(Nu.n26(), k) == True{} : Bool}) -> {N.fits(Nu.n27(), Nat.add(Nat.mul(n, Nu.n28()), k)) == True{} : Bool}:
  U.fits.sum(Nat.mul(n, Nu.n28()), k, Nu.n26(), U.fits.mul(Nu.n21(), 5n, n, Nu.n28(), h, {==}), hk)

def past(+k: Nat, +m: Nat, +j: Nat) -> {Nat.is_le(1n+k, Nat.add(Nat.mul(1n+m, 1n+j), k)) == True{} : Bool}:
  %K.add.comm(k, Nat.mul(1n+m, 1n+j)) : {Nat.is_le(1n+k, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(k, Nat.mul(1n+m, 1n+j)), 1n+Nat.add(k, Nat.add(j, Nat.mul(m, 1n+j))), K.add.succ(k, Nat.add(j, Nat.mul(m, 1n+j)))) : {Nat.is_le(1n+k, _) == True{} : Bool}
  K.le.add(k, Nat.add(j, Nat.mul(m, 1n+j)))

# 2^e pages of numbers: k is 2^e - 1, and i is 1 + j
def one.page(+m: Nat, +j: Nat, +i: U32, +k: Nat, +e: Nat, +c: U32, +w: Nat, ei: {i == U32.from_nat(1n+j) : U32}, ek: {1n+k == Q.times2(e, 1n) : Nat}, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat},
  +hm: {N.fits(Nu.n27(), 1n+m) == True{} : Bool}, +hx: {N.fits(Nu.n32(), Nat.add(Nat.mul(1n+m, 1n+j), k)) == True{} : Bool}) ->
  {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), i), c), Nat.add(4n, w))) == True{} : Bool}:
  +x = Nat.add(Nat.mul(1n+m, 1n+j), k)
  +ge = {(%ek : {Nat.is_le(_, x) == True{} : Bool}; past(k, m, j)) : {Nat.is_le(Q.times2(e, 1n), x) == True{} : Bool}}
  %ew : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), i), c), _)) == True{} : Bool}
  %Equal.sym(U32, c, U32.from_nat(k), ec) : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), i), _), e)) == True{} : Bool}
  %Equal.sym(U32, i, U32.from_nat(1n+j), ei) : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), _), U32.from_nat(k)), e)) == True{} : Bool}
  %Equal.sym(U32, U32.mul(U32.from_nat(1n+m), U32.from_nat(1n+j)), U32.from_nat(Nat.mul(1n+m, 1n+j)), mul.u32(1n+m, 1n+j, N.fits.more(Nu.n27(), 5n, 1n+m, hm))) : {U32.is_lt(0, U32.shrn(U32.add(_, U32.from_nat(k)), e)) == True{} : Bool}
  %Equal.sym(U32, U32.add(U32.from_nat(Nat.mul(1n+m, 1n+j)), U32.from_nat(k)), U32.from_nat(x), U.add(Nat.mul(1n+m, 1n+j), k)) : {U32.is_lt(0, U32.shrn(_, e)) == True{} : Bool}
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), e), U32.from_nat(Q.halved(e, x)), U321.shrn(e, x, hx)) : {U32.is_lt(0, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(0, U32.from_nat(Q.halved(e, x))), Nat.is_lt(0n, U32.to_nat(U32.from_nat(Q.halved(e, x)))), T.lt.to(0, U32.from_nat(Q.halved(e, x)))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Q.halved(e, x))), Q.halved(e, x), U321.to.from(Q.halved(e, x), N.fits.le(Nu.n32(), Q.halved(e, x), x, halved.le(e, x), hx))) : {Nat.is_lt(0n, _) == True{} : Bool}
  K.le.lt(0n, Q.halved(e, x), halved.ge(e, x, ge))

def form.if(b: Bool, +m: Nat, +hm: {N.fits(Nu.n27(), 1n+m) == True{} : Bool}, eb: {Few(1n+m) == b : Bool}) -> {U32.is_lt(0, Lk.Form.count(Lk.Form.pick(b, U32.from_nat(1n+m)))) == True{} : Bool}:
  match b:
    case True{}:
      one.page(m, Nu.n27(), 28, Nu.n511(), 9n, 511, 5n, {==}, {==}, {==}, {==}, hm, N.fits.more(Nu.n27(), 5n, Nat.add(Nat.mul(1n+m, Nu.n28()), Nu.n511()), few.sum(1n+m, Nu.n511(), few.bits(1n+m, hm, eb), {==})))
    case False{}:
      one.page(m, Nu.n18(), 19, Nu.n2047(), 11n, 2047, 7n, {==}, {==}, {==}, {==}, hm, sum.fits(1n+m, Nu.n2047(), hm, {==}))

# FACT: a program with a function has a page
def form.some(+m: Nat, +hm: {N.fits(Nu.n27(), 1n+m) == True{} : Bool}) -> {U32.is_lt(0, Lk.Form.count(Lk.Form.of(U32.from_nat(1n+m)))) == True{} : Bool}:
  form.if(Few(1n+m), m, hm, {==})
