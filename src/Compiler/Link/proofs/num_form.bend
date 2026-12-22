# Link: a program with functions has pages
# ========================================
#
# This is so for fewer than 2^27 functions: Form.pages does not overflow then.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/sums.bend as U
import ../../shared/wasm/index.bend as Ix
import ../../shared/wasm/host.bend as H
import ../../shared/wasm/access.bend as A
import ../impl.bend as Lk
import ./num_nat.bend as T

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
  A.fits.times2(4n, 27n, n, h)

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

def past(+k: Nat, +m: Nat) -> {Nat.is_le(1n+k, Nat.add(Nat.mul(1n+m, 19n), k)) == True{} : Bool}:
  %K.add.comm(k, Nat.mul(1n+m, 19n)) : {Nat.is_le(1n+k, _) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(k, Nat.mul(1n+m, 19n)), 1n+Nat.add(k, Nat.add(18n, Nat.mul(m, 19n))), K.add.succ(k, Nat.add(18n, Nat.mul(m, 19n)))) : {Nat.is_le(1n+k, _) == True{} : Bool}
  K.le.add(k, Nat.add(18n, Nat.mul(m, 19n)))

# 2^e pages of numbers: k is 2^e - 1
def one.page(+m: Nat, +k: Nat, +e: Nat, +c: U32, +w: Nat, ek: {1n+k == Q.times2(e, 1n) : Nat}, ec: {c == U32.from_nat(k) : U32}, ew: {e == Nat.add(4n, w) : Nat}, +hm: {N.fits(27n, 1n+m) == True{} : Bool}, +hk: {N.fits(29n, k) == True{} : Bool}) ->
  {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), 19), c), Nat.add(4n, w))) == True{} : Bool}:
  +x = Nat.add(Nat.mul(1n+m, 19n), k)
  +hx = sum.fits(1n+m, k, hm, hk)
  +ge = {(%ek : {Nat.is_le(_, x) == True{} : Bool}; past(k, m)) : {Nat.is_le(Q.times2(e, 1n), x) == True{} : Bool}}
  %ew : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), 19), c), _)) == True{} : Bool}
  %Equal.sym(U32, c, U32.from_nat(k), ec) : {U32.is_lt(0, U32.shrn(U32.add(U32.mul(U32.from_nat(1n+m), 19), _), e)) == True{} : Bool}
  %Equal.sym(U32, U32.mul(U32.from_nat(1n+m), U32.from_nat(19n)), U32.from_nat(Nat.mul(1n+m, 19n)), mul.u32(1n+m, 19n, N.fits.more(27n, 5n, 1n+m, hm))) : {U32.is_lt(0, U32.shrn(U32.add(_, U32.from_nat(k)), e)) == True{} : Bool}
  %Equal.sym(U32, U32.add(U32.from_nat(Nat.mul(1n+m, 19n)), U32.from_nat(k)), U32.from_nat(x), U.add(Nat.mul(1n+m, 19n), k)) : {U32.is_lt(0, U32.shrn(_, e)) == True{} : Bool}
  %Equal.sym(U32, U32.shrn(U32.from_nat(x), e), U32.from_nat(Q.halved(e, x)), H.shrn(e, x, hx)) : {U32.is_lt(0, _) == True{} : Bool}
  %Equal.sym(Bool, U32.is_lt(0, U32.from_nat(Q.halved(e, x))), Nat.is_lt(0n, U32.to_nat(U32.from_nat(Q.halved(e, x)))), T.lt.to(0, U32.from_nat(Q.halved(e, x)))) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Q.halved(e, x))), Q.halved(e, x), Ix.to.from(Q.halved(e, x), N.fits.le(32n, Q.halved(e, x), x, halved.le(e, x), hx))) : {Nat.is_lt(0n, _) == True{} : Bool}
  K.le.lt(0n, Q.halved(e, x), halved.ge(e, x, ge))

def form.if(a: Bool, b: Bool, c: Bool, +m: Nat, +hm: {N.fits(27n, 1n+m) == True{} : Bool}) -> {U32.is_lt(0, Lk.Form.count(Lk.Form.pick(a, b, c, U32.from_nat(1n+m)))) == True{} : Bool}:
  match a b c:
    case True{} _ _:
      one.page(m, 255n, 8n, 255, 4n, {==}, {==}, {==}, hm, {==})
    case False{} True{} _:
      one.page(m, 511n, 9n, 511, 5n, {==}, {==}, {==}, hm, {==})
    case False{} False{} True{}:
      one.page(m, 1023n, 10n, 1023, 6n, {==}, {==}, {==}, hm, {==})
    case False{} False{} False{}:
      one.page(m, 2047n, 11n, 2047, 7n, {==}, {==}, {==}, hm, {==})

# FACT: a program with a function has a page
def form.some(+m: Nat, +hm: {N.fits(27n, 1n+m) == True{} : Bool}) -> {U32.is_lt(0, Lk.Form.count(Lk.Form.of(U32.from_nat(1n+m)))) == True{} : Bool}:
  +n = U32.from_nat(1n+m)
  form.if(U32.is_lt(U32.from_nat(1n+m), 217), U32.is_lt(U32.from_nat(1n+m), 433), U32.is_lt(U32.from_nat(1n+m), 865), m, hm)
