# The bounds checks on 32 bits
# ============================
#
# The executor has checks of its own for a memory of 32-bit addresses. Each says the same as the numbers do.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/half.bend as Hf
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/u32.bend as U32p
import ../../shared/proofs/access.bend as A
import ../shared/exec.bend as Ex

def bit.lt(+b: Bool, +n: Nat, +k: Nat, +h: {Nat.is_lt(n, k) == True{} : Bool}) -> {Nat.is_lt(Q.bit(b, n), Nat.double(k)) == True{} : Bool}:
  K.le.lt(Q.bit(b, n), Nat.double(k), A.bit.up(b, n, k, K.lt.le(n, k, h)))

def halved.back(k: Nat, +x: Nat, +p: Nat, h: {Nat.is_lt(Q.halved(k, x), p) == True{} : Bool}) -> {Nat.is_lt(x, Q.times2(k, p)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      %Q.times2.out(j, p) : {Nat.is_lt(x, _) == True{} : Bool}
      %Q.halves(x) : {Nat.is_lt(_, Nat.double(Q.times2(j, p))) == True{} : Bool}
      bit.lt(Q.odd(x), Q.half(x), Q.times2(j, p), halved.back(j, Q.half(x), p, h))

# a number of k + 1 bits whose k low bits are 0 is at most 2^k
def one.le(n: Word(1n)) -> {Nat.is_le(N.to(1n, n), 1n) == True{} : Bool}:
  match n:
    case WCon{True{}, WNil{}}:
      {==}
    case WCon{False{}, WNil{}}:
      {==}

def head(-n: Nat, w: Word(1n+n)) -> Bool:
  match w:
    case WCon{b, _}:
      b

def tail(-n: Nat, w: Word(1n+n)) -> Word(n):
  match w:
    case WCon{_, t}:
      t

def even.of(+b: Bool, +m: Nat, +n: Nat, e: {b == False{} : Bool}, q: {Q.bit(b, m) == n : Nat}) -> {n == Nat.double(m) : Nat}:
  %q : {_ == Nat.double(m) : Nat}
  %Equal.sym(Bool, b, False{}, e) : {Q.bit(_, m) == Nat.double(m) : Nat}
  {==}

def top.le(k: Nat, +n: Nat, +h: {Sd.Word.low(k, 1n, N.from(Nat.add(k, 1n), n)) == Word.zero(k) : Word(k)}, +f: {N.fits(Nat.add(k, 1n), n) == True{} : Bool}) -> {Nat.is_le(n, Q.times2(k, 1n)) == True{} : Bool}:
  match k:
    case 0n:
      %N.fits.eq(1n, n, f) : {Nat.is_le(_, 1n) == True{} : Bool}
      one.le(N.from(1n, n))
    case 1n++j:
      +m = Q.half(n)
      +w = Nat.add(j, 1n)
      +g: {WCon{Q.odd(n), Sd.Word.low(j, 1n, N.from(w, m))} == Word.zero(1n+j) : Word(1n+j)} =
        (%Q.from.half(n, w) : {Sd.Word.low(1n+j, 1n, _) == Word.zero(1n+j) : Word(1n+j)}; h)
      +e = Equal.cong(Word(1n+j), Bool, x => head(j, x), WCon{Q.odd(n), Sd.Word.low(j, 1n, N.from(w, m))}, Word.zero(1n+j), g)
      +r = Equal.cong(Word(1n+j), Word(j), x => tail(j, x), WCon{Q.odd(n), Sd.Word.low(j, 1n, N.from(w, m))}, Word.zero(1n+j), g)
      %Equal.sym(Nat, n, Nat.double(m), even.of(Q.odd(n), m, n, e, Q.halves(n))) : {Nat.is_le(_, Q.times2(1n+j, 1n)) == True{} : Bool}
      %Q.times2.out(j, 1n) : {Nat.is_le(Nat.double(m), _) == True{} : Bool}
      K.double.le(m, Q.times2(j, 1n), top.le(j, m, r, Q.fits.half(n, w, f)))

# n is at most the size of p pages, when p is at least 2^k
def top.pages(+k: Nat, +n: Nat, +p: Nat, h: {Nat.is_le(n, Q.times2(Nat.add(k, 16n), 1n)) == True{} : Bool}, g: {Nat.is_le(Q.times2(k, 1n), p) == True{} : Bool}) -> {Nat.is_le(n, Q.times2(16n, p)) == True{} : Bool}:
  K.le.trans(n, Q.times2(Nat.add(k, 16n), 1n), Q.times2(16n, p), h,
    (%Equal.sym(Nat, Q.times2(Nat.add(k, 16n), 1n), Q.times2(16n, Q.times2(k, 1n)), A.times2.twice(k, 16n, 1n)) : {Nat.is_le(_, Q.times2(16n, p)) == True{} : Bool}; Dou.times2.le(16n, Q.times2(k, 1n), p, g)))

def u32.word(u: U32, h: {u == 0 : U32}) -> {Hf.bits(u) == Word.zero(32n) : Word(32n)}:
  Equal.cong(U32, Word(32n), x => Hf.bits(x), u, 0, h)

def low.top(+n: Nat, h: {U32.from_nat(n) == 0 : U32}) -> {Sd.Word.low(32n, 1n, N.from(33n, n)) == Word.zero(32n) : Word(32n)}:
  %Equal.sym(Word(32n), Sd.Word.low(32n, 1n, N.from(33n, n)), N.from(32n, n), N.low(n, 32n, 1n)) : {_ == Word.zero(32n) : Word(32n)}
  u32.word(U32{N.from(32n, n)}, (%N.u32.from(n) : {_ == 0 : U32}; h))

def halved.le(k: Nat, +n: Nat) -> {Nat.is_le(Q.halved(k, n), n) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++j:
      K.le.trans(Q.halved(j, Q.half(n)), Q.half(n), n, halved.le(j, Q.half(n)), Q.half.le(n))

def last(+n: Nat, +p: U32, z: {U32.is_zero(U.U(n)) == False{} : Bool}, h: {Ex.Wasm.fits.end(False{}, p, U.U(n)) == True{} : Bool}) -> {U32.is_lt(U32.shrn(U32.sub(U.U(n), 1), 16n), p) == True{} : Bool}:
  %z : {Bool.or(_, U32.is_lt(U32.shrn(U32.sub(U.U(n), 1), 16n), p)) == True{} : Bool}
  h

# a sum that does not fit is less than its parts
def ge.no(c: Cmp, h: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ft({False{} == True{} : Bool}, h)
    case GT{}:
      K.ft({False{} == True{} : Bool}, h)

def wraps(+a: Nat, +n: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fn: {N.fits(32n, n) == True{} : Bool}, +e: {N.fits(32n, Nat.add(a, n)) == False{} : Bool}) -> {U32.is_lt(U.U(Nat.add(a, n)), U.U(a)) == True{} : Bool}:
  %K.add.comm(n, a) : {U32.is_lt(U.U(_), U.U(a)) == True{} : Bool}
  %U.add(n, a) : {U32.is_lt(_, U.U(a)) == True{} : Bool}
  ge.no(U32.cmp(U32.add(U.U(n), U.U(a)), U.U(a)),
    Equal.trans(Bool, U32.is_ge(U32.add(U.U(n), U.U(a)), U.U(a)), Bool.not(Hf.carry(U.U(n), U.U(a))), False{}, U.over(U.U(n), U.U(a)),
      (%Equal.sym(Bool, Hf.carry(U.U(n), U.U(a)), Bool.not(N.fits(32n, Nat.add(n, a))), U.carry(n, a, fn, fa)) : {Bool.not(_) == False{} : Bool};
       %Equal.sym(Nat, Nat.add(n, a), Nat.add(a, n), K.add.comm(n, a)) : {Bool.not(Bool.not(N.fits(32n, _))) == False{} : Bool};
       %Equal.sym(Bool, N.fits(32n, Nat.add(a, n)), False{}, e) : {Bool.not(Bool.not(_)) == False{} : Bool};
       {==})))

# the end n is a number of 32 bits
def small.end(n: Nat, +w: Bool, +p: U32, +f: {N.fits(32n, n) == True{} : Bool}, h: {Ex.Wasm.fits.end(w, p, U.U(n)) == True{} : Bool}) -> {Nat.is_le(n, Q.times2(16n, U32.to_nat(p))) == True{} : Bool}:
  match n w:
    case 0n _:
      K.le.of_zero(Q.times2(16n, U32.to_nat(p)))
    case 1n++x True{}:
      K.ff({Nat.is_le(1n+x, Q.times2(16n, U32.to_nat(p))) == True{} : Bool}, (%U32p.succ.zero(x, f) : {Bool.and(_, U32.is_le(65536, p)) == True{} : Bool}; h))
    case 1n++x False{}:
      +P = U32.to_nat(p)
      +fx = N.fits.pred(32n, x, f)
      +fh: {N.fits(32n, Q.halved(16n, x)) == True{} : Bool} = N.fits.le(32n, Q.halved(16n, x), x, halved.le(16n, x), fx)
      K.lt.le(x, Q.times2(16n, P), halved.back(16n, x, P,
        (%U32p.lt.nat(Q.halved(16n, x), P, fh, Dou.fits.u32(p)) : {_ == True{} : Bool};
         %Equal.sym(U32, U.U(P), p, Nt.from.to(p)) : {U32.is_lt(U.U(Q.halved(16n, x)), _) == True{} : Bool};
         %U32p.shrn(16n, x, fx) : {U32.is_lt(_, p) == True{} : Bool};
         %U32p.succ.pred(x) : {U32.is_lt(U32.shrn(_, 16n), p) == True{} : Bool};
         last(1n+x, p, U32p.succ.zero(x, f), h))))

# the end n does not fit 32 bits, for any number k: so nothing here counts to 2^32
def big.at(+k: Nat, +n: Nat, +p: Nat, l: {Sd.Word.low(Nat.add(k, 16n), 1n, N.from(Nat.add(Nat.add(k, 16n), 1n), n)) == Word.zero(Nat.add(k, 16n)) : Word(Nat.add(k, 16n))},
  f: {N.fits(Nat.add(Nat.add(k, 16n), 1n), n) == True{} : Bool}, g: {Nat.is_le(Q.times2(k, 1n), p) == True{} : Bool}) -> {Nat.is_le(n, Q.times2(16n, p)) == True{} : Bool}:
  top.pages(k, n, p, top.le(Nat.add(k, 16n), n, l, f), g)

def big.pages(+p: U32, h: {U32.is_le(65536, p) == True{} : Bool}) -> {Nat.is_le(Q.times2(16n, 1n), U32.to_nat(p)) == True{} : Bool}:
  Q.le.nat(65536, p, h)

def big.end(+a: Nat, +n: Nat, +p: U32, +fa: {N.fits(32n, a) == True{} : Bool}, +fn: {N.fits(32n, n) == True{} : Bool}, +h: {Ex.Wasm.fits.end(True{}, p, U.U(Nat.add(a, n))) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, n), Q.times2(16n, U32.to_nat(p))) == True{} : Bool}:
  big.at(16n, Nat.add(a, n), U32.to_nat(p),
    low.top(Nat.add(a, n), U.zero.eq(U.U(Nat.add(a, n)), K.and.l(U32.is_zero(U.U(Nat.add(a, n))), U32.is_le(65536, p), h))),
    U.fits.sum(a, n, 32n, fa, fn),
    big.pages(p, K.and.r(U32.is_zero(U.U(Nat.add(a, n))), U32.is_le(65536, p), h)))

def fits.of(b: Bool, +a: Nat, +n: Nat, +p: U32, +fa: {N.fits(32n, a) == True{} : Bool}, +fn: {N.fits(32n, n) == True{} : Bool}, +e: {N.fits(32n, Nat.add(a, n)) == b : Bool}, h: {Ex.Wasm.fits.end(U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), p, U.U(Nat.add(a, n))) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, n), Q.times2(16n, U32.to_nat(p))) == True{} : Bool}:
  match b:
    case True{}:
      small.end(Nat.add(a, n), U32.is_lt(U.U(Nat.add(a, n)), U.U(a)), p, e, h)
    case False{}:
      big.end(a, n, p, fa, fn, (%wraps(a, n, fa, fn, e) : {Ex.Wasm.fits.end(_, p, U.U(Nat.add(a, n))) == True{} : Bool}; h))

# LEMMA: what Wasm.fits says, as numbers
def fits(+p: U32, +a: U32, +n: U32, h: {Ex.Wasm.fits(p, a, n) == True{} : Bool}) -> {Nat.is_le(Nat.add(U32.to_nat(a), U32.to_nat(n)), Q.times2(16n, U32.to_nat(p))) == True{} : Bool}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(n)
  fits.of(N.fits(32n, Nat.add(x, y)), x, y, p, Dou.fits.u32(a), Dou.fits.u32(n), {==},
    (%U.add(x, y) : {Ex.Wasm.fits.end(U32.is_lt(_, U.U(x)), p, _) == True{} : Bool};
     %Equal.sym(U32, U.U(x), a, Nt.from.to(a)) : {Ex.Wasm.fits.end(U32.is_lt(U32.add(_, U.U(y)), _), p, U32.add(_, U.U(y))) == True{} : Bool};
     %Equal.sym(U32, U.U(y), n, Nt.from.to(n)) : {Ex.Wasm.fits.end(U32.is_lt(U32.add(a, _), a), p, U32.add(a, _)) == True{} : Bool};
     h))

# an address and an offset whose sum does not wrap
def no.wrap.of(b: Bool, +a: Nat, +o: Nat, +fa: {N.fits(32n, a) == True{} : Bool}, +fo: {N.fits(32n, o) == True{} : Bool}, +e: {N.fits(32n, Nat.add(a, o)) == b : Bool}, h: {Bool.not(U32.is_lt(U.U(Nat.add(a, o)), U.U(a))) == True{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, (%wraps(a, o, fa, fo, e) : {Bool.not(_) == True{} : Bool}; h))

def sum32(+a: U32, +o: U32, h: {Bool.not(U32.is_lt(U32.add(a, o), a)) == True{} : Bool}) -> {U32.to_nat(U32.add(a, o)) == Nat.add(U32.to_nat(a), U32.to_nat(o)) : Nat}:
  +x = U32.to_nat(a)
  +y = U32.to_nat(o)
  +e: {U32.add(a, o) == U.U(Nat.add(x, y)) : U32} =
    (%U.add(x, y) : {U32.add(a, o) == _ : U32};
     %Equal.sym(U32, U.U(x), a, Nt.from.to(a)) : {U32.add(a, o) == U32.add(_, U.U(y)) : U32};
     %Equal.sym(U32, U.U(y), o, Nt.from.to(o)) : {U32.add(a, o) == U32.add(a, _) : U32};
     {==})
  %Equal.sym(U32, U32.add(a, o), U.U(Nat.add(x, y)), e) : {U32.to_nat(_) == Nat.add(x, y) : Nat}
  U32p.to.from(Nat.add(x, y), no.wrap.of(N.fits(32n, Nat.add(x, y)), x, y, Dou.fits.u32(a), Dou.fits.u32(o), {==},
    (%e : {Bool.not(U32.is_lt(_, U.U(x))) == True{} : Bool};
     %Equal.sym(U32, U.U(x), a, Nt.from.to(a)) : {Bool.not(U32.is_lt(U32.add(a, o), _)) == True{} : Bool};
     h)))

# LEMMA: what Wasm.inside says, as numbers
def inside(+p: U32, +a: U32, +o: U32, +w: U32, +h: {Ex.Wasm.inside(p, a, o, w) == True{} : Bool}) ->
  K.P2({U32.to_nat(U32.add(a, o)) == Nat.add(U32.to_nat(a), U32.to_nat(o)) : Nat}, {Nat.is_le(Nat.add(U32.to_nat(U32.add(a, o)), U32.to_nat(w)), Q.times2(16n, U32.to_nat(p))) == True{} : Bool}):
  (sum32(a, o, K.and.l(Bool.not(U32.is_lt(U32.add(a, o), a)), Ex.Wasm.fits(p, U32.add(a, o), w), h)),
    fits(p, U32.add(a, o), w, K.and.r(Bool.not(U32.is_lt(U32.add(a, o), a)), Ex.Wasm.fits(p, U32.add(a, o), w), h)))
