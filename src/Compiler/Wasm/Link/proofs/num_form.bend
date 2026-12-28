# Link: a program with functions has pages
# ========================================
#
# This is so for fewer than 2^27 functions: Form.pages does not overflow then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../impl.bend as Lk
import ../../../../Shared/proofs/nat.bend as T
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321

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

def mul.u32(+a: Nat, +b: Nat, +h: {N.fits(32n, a) == True{} : Bool}) -> {U32.mul(U32.from_nat(a), U32.from_nat(b)) == U32.from_nat(Nat.mul(a, b)) : U32}:
  %Equal.sym(U32, U32.from_nat(a), U32{N.from(32n, a)}, N.u32.from(a)) : {U32.mul(_, U32.from_nat(b)) == U32.from_nat(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(b), U32{N.from(32n, b)}, N.u32.from(b)) : {U32.mul(U32{N.from(32n, a)}, _) == U32.from_nat(Nat.mul(a, b)) : U32}
  %Equal.sym(U32, U32.from_nat(Nat.mul(a, b)), U32{N.from(32n, Nat.mul(a, b))}, N.u32.from(Nat.mul(a, b))) : {U32.mul(U32{N.from(32n, a)}, U32{N.from(32n, b)}) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, N.from(32n, a), N.from(32n, b)), N.from(32n, Nat.mul(a, b)), U.mul(32n, a, b, h))

def mul.split(n: Nat, +a: Nat, +b: Nat) -> {Nat.mul(n, Nat.add(a, b)) == Nat.add(Nat.mul(n, a), Nat.mul(n, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, Nat.add(a, b)), Nat.add(Nat.mul(p, a), Nat.mul(p, b)), mul.split(p, a, b)) : {Nat.add(Nat.add(a, b), _) == Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))) : Nat}
      Equal.trans(Nat, Nat.add(Nat.add(a, b), Nat.add(Nat.mul(p, a), Nat.mul(p, b))), Nat.add(a, Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b)))), Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
        K.add.assoc(a, b, Nat.add(Nat.mul(p, a), Nat.mul(p, b))),
        Equal.trans(Nat, Nat.add(a, Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b)))), Nat.add(a, Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b)))), Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))),
          Equal.cong(Nat, Nat, m => Nat.add(a, m), Nat.add(b, Nat.add(Nat.mul(p, a), Nat.mul(p, b))), Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b))), K.add.swap(Nat.mul(p, a), b, Nat.mul(p, b))),
          Equal.sym(Nat, Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))), Nat.add(a, Nat.add(Nat.mul(p, a), Nat.add(b, Nat.mul(p, b)))), K.add.assoc(a, Nat.mul(p, a), Nat.add(b, Nat.mul(p, b))))))

def sixteen(+n: Nat, +h: {N.fits(27n, n) == True{} : Bool}) -> {N.fits(31n, Nat.mul(n, 16n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.mul(n, Q.times2(4n, 1n)), Q.times2(4n, n), A.mul.times2(4n, n)) : {N.fits(31n, _) == True{} : Bool}
  Dou.fits.times2(4n, 27n, n, h)

# no overflow
def sum.fits(+n: Nat, +k: Nat, +hn: {N.fits(27n, n) == True{} : Bool}, +hk: {N.fits(29n, k) == True{} : Bool}) -> {N.fits(32n, Nat.add(Nat.mul(n, 19n), k)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.mul(n, 19n), Nat.add(Nat.mul(n, 16n), Nat.mul(n, 3n)), mul.split(n, 16n, 3n)) : {N.fits(32n, Nat.add(_, k)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(n, 16n), Nat.mul(n, 3n)), k), Nat.add(Nat.mul(n, 16n), Nat.add(Nat.mul(n, 3n), k)), K.add.assoc(Nat.mul(n, 16n), Nat.mul(n, 3n), k)) : {N.fits(32n, _) == True{} : Bool}
  U.fits.sum(Nat.mul(n, 16n), Nat.add(Nat.mul(n, 3n), k), 31n, sixteen(n, hn), N.fits.more(30n, 1n, Nat.add(Nat.mul(n, 3n), k), U.fits.sum(Nat.mul(n, 3n), k, 29n, U.fits.mul(27n, 2n, n, 3n, hn, {==}), hk)))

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
  U32.is_zero(U32.shrn(U32.from_nat(n), 21n))

def few.bits(+n: Nat, +hn: {N.fits(27n, n) == True{} : Bool}, h: {Few(n) == True{} : Bool}) -> {N.fits(21n, n) == True{} : Bool}:
  +h32 = N.fits.more(27n, 5n, n, hn)
  +q = Q.halved(21n, n)
  +e = {Equal.trans(U32, U32.from_nat(q), U32.shrn(U32.from_nat(n), 21n), 0, Equal.sym(U32, U32.shrn(U32.from_nat(n), 21n), U32.from_nat(q), U321.shrn(21n, n, h32)), U.zero.eq(U32.shrn(U32.from_nat(n), 21n), h)) : {U32.from_nat(q) == 0 : U32}}
  zero.fits(21n, n, Equal.trans(Nat, q, U32.to_nat(U32.from_nat(q)), 0n,
    Equal.sym(Nat, U32.to_nat(U32.from_nat(q)), q, U321.to.from(q, N.fits.le(32n, q, n, halved.le(21n, n), h32))), Equal.cong(U32, Nat, x => U32.to_nat(x), U32.from_nat(q), 0, e)))

# no overflow for few functions
def few.sum(+n: Nat, +k: Nat, +h: {N.fits(21n, n) == True{} : Bool}, +hk: {N.fits(26n, k) == True{} : Bool}) -> {N.fits(27n, Nat.add(Nat.mul(n, 28n), k)) == True{} : Bool}:
  U.fits.sum(Nat.mul(n, 28n), k, 26n, U.fits.mul(21n, 5n, n, 28n, h, {==}), hk)

def past(+k: Nat, +m: Nat, +j: Nat) -> {Nat.is_le(1n+k, Nat.add(Nat.mul(1n+m, 1n+j), k)) == True{} : Bool}:
  %K.add.comm(k, Nat.mul(1n+m, 1n+j)) : {Nat.is_le(1n+k, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(k, Nat.mul(1n+m, 1n+j)), 1n+Nat.add(k, Nat.add(j, Nat.mul(m, 1n+j))), K.add.succ(k, Nat.add(j, Nat.mul(m, 1n+j)))) : {Nat.is_le(1n+k, _) == True{} : Bool}
  K.le.add(k, Nat.add(j, Nat.mul(m, 1n+j)))

# 2^e pages of numbers: k is 2^e - 1, and i is 1 + j
def one.page(+m: Nat, +j: Nat, +i: U32, +k: Nat, +e: Nat, +c: U32, +w: Nat, ei: {i == U32.from_nat(1n+j) : U32}, ek: {1n+k == Q.times2(e, 1n) : Nat}, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat},
  +hm: {N.fits(27n, 1n+m) == True{} : Bool}, +hx: {N.fits(32n, Nat.add(Nat.mul(1n+m, 1n+j), k)) == True{} : Bool}) ->
  {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), i), c), Nat.add(4n, w))) == True{} : Bool}:
  +x = Nat.add(Nat.mul(1n+m, 1n+j), k)
  +ge = {(%ek : {Nat.is_le(_, x) == True{} : Bool}; past(k, m, j)) : {Nat.is_le(Q.times2(e, 1n), x) == True{} : Bool}}
  %ew : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), i), c), _)) == True{} : Bool}
  %Equal.sym(U32, c, U32.from_nat(k), ec) : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), i), _), e)) == True{} : Bool}
  %Equal.sym(U32, i, U32.from_nat(1n+j), ei) : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), _), U32.from_nat(k)), e)) == True{} : Bool}
  %Equal.sym(U32, U32.mul(U32.from_nat(1n+m), U32.from_nat(1n+j)), U32.from_nat(Nat.mul(1n+m, 1n+j)), mul.u32(1n+m, 1n+j, N.fits.more(27n, 5n, 1n+m, hm))) : {U32.is_lt(0, U32.shrn(U32.add(_, U32.from_nat(k)), e)) == True{} : Bool}
  %Equal.sym(U32, U32.add(U32.from_nat(Nat.mul(1n+m, 1n+j)), U32.from_nat(k)), U32.from_nat(x), U.add(Nat.mul(1n+m, 1n+j), k)) : {U32.is_lt(0, U32.shrn(_, e)) == True{} : Bool}
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), e), U32.from_nat(Q.halved(e, x)), U321.shrn(e, x, hx)) : {U32.is_lt(0, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(0, U32.from_nat(Q.halved(e, x))), Nat.is_lt(0n, U32.to_nat(U32.from_nat(Q.halved(e, x)))), T.lt.to(0, U32.from_nat(Q.halved(e, x)))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Q.halved(e, x))), Q.halved(e, x), U321.to.from(Q.halved(e, x), N.fits.le(32n, Q.halved(e, x), x, halved.le(e, x), hx))) : {Nat.is_lt(0n, _) == True{} : Bool}
  K.le.lt(0n, Q.halved(e, x), halved.ge(e, x, ge))

def form.if(b: Bool, +m: Nat, +hm: {N.fits(27n, 1n+m) == True{} : Bool}, eb: {Few(1n+m) == b : Bool}) -> {U32.is_lt(0, Lk.Form.count(Lk.Form.pick(b, U32.from_nat(1n+m)))) == True{} : Bool}:
  match b:
    case True{}:
      one.page(m, 27n, 28, 511n, 9n, 511, 5n, {==}, {==}, {==}, {==}, hm, N.fits.more(27n, 5n, Nat.add(Nat.mul(1n+m, 28n), 511n), few.sum(1n+m, 511n, few.bits(1n+m, hm, eb), {==})))
    case False{}:
      one.page(m, 18n, 19, 2047n, 11n, 2047, 7n, {==}, {==}, {==}, {==}, hm, sum.fits(1n+m, 2047n, hm, {==}))

# FACT: a program with a function has a page
def form.some(+m: Nat, +hm: {N.fits(27n, 1n+m) == True{} : Bool}) -> {U32.is_lt(0, Lk.Form.count(Lk.Form.of(U32.from_nat(1n+m)))) == True{} : Bool}:
  form.if(Few(1n+m), m, hm, {==})
