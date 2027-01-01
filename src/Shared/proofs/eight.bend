# Numbers in two halves and 8x scaling
# ====================================
#
# When the halves h and l are the number n in 64 bits (Num), a comparison of halves
# compares the numbers. An address is 8 times a number of 32 bits.

import Base
import ../shared.bend as Sd
import ../num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./num.bend as N
import ./numop.bend as Q
import ./sums.bend as U
import ./u32.bend as U321
import ./double.bend as Dou
import ./nums.bend as Nu

# Numbers
# -------

def Num(+h: U32, +l: U32, +n: Nat) -> Data:
  K.P2({H.W64(h, l) == N.from(Nu.n64(), n) : Word(Nu.n64())}, {N.fits(Nu.n64(), n) == True{} : Bool})

def cmp(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, p: Num(h1, l1, n), q: Num(h2, l2, m)) -> {Word.cmp(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)) == Nat.cmp(n, m) : Cmp}:
  (e, f) = p
  (d, g) = q
  %Equal.sym(Word(Nu.n64()), H.W64(h1, l1), N.from(Nu.n64(), n), e) : {Word.cmp(Nu.n64(), _, H.W64(h2, l2)) == Nat.cmp(n, m) : Cmp}
  %Equal.sym(Word(Nu.n64()), H.W64(h2, l2), N.from(Nu.n64(), m), d) : {Word.cmp(Nu.n64(), N.from(Nu.n64(), n), _) == Nat.cmp(n, m) : Cmp}
  Q.cmp(Nu.n64(), n, m, f, g)

def eq(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, p: Num(h1, l1, n), q: Num(h2, l2, m)) -> {Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)) == Nat.is_eq(n, m) : Bool}:
  %H.is_eq(h1, l1, h2, l2) : {_ == Nat.is_eq(n, m) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)), Nat.cmp(n, m), cmp(h1, l1, n, h2, l2, m, p, q))

def lt(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, p: Num(h1, l1, n), q: Num(h2, l2, m)) -> {U321.Lt(h1, l1, h2, l2) == Nat.is_lt(n, m) : Bool}:
  %H.is_lt(h1, l1, h2, l2) : {_ == Nat.is_lt(n, m) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(Nu.n64(), H.W64(h1, l1), H.W64(h2, l2)), Nat.cmp(n, m), cmp(h1, l1, n, h2, l2, m, p, q))

# a number of 32 bits
def low(+n: Nat, +f: {N.fits(Nu.n32(), n) == True{} : Bool}) -> Num(0, U.U(n), n):
  (Q.wide(n, f), N.fits.more(Nu.n32(), Nu.n32(), n, f))

# Addresses
# ---------

def bits(x: U32) -> {Sd.Word.shl_by(Nu.n64(), 3n, H.W64(0, x)) == H.W64(U32.shrn(x, Nu.n29()), U32.shln(x, 3n)) : Word(Nu.n64())}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def word(+n: Nat, +f: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {H.W64(U32.shrn(U.U(n), Nu.n29()), U32.shln(U.U(n), 3n)) == N.from(Nu.n64(), Q.times2(3n, n)) : Word(Nu.n64())}:
  %bits(U.U(n)) : {_ == N.from(Nu.n64(), Q.times2(3n, n)) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n64()), H.W64(0, U.U(n)), N.from(Nu.n64(), n), Q.wide(n, f)) : {Sd.Word.shl_by(Nu.n64(), 3n, _) == N.from(Nu.n64(), Q.times2(3n, n)) : Word(Nu.n64())}
  Q.shl(3n, Nu.n64(), n)

# 8 n
def eight(+n: Nat, +f: {N.fits(Nu.n32(), n) == True{} : Bool}) -> Num(U32.shrn(U.U(n), Nu.n29()), U32.shln(U.U(n), 3n), Q.times2(3n, n)):
  (word(n, f), Dou.fits.times2(3n, Nu.n61(), n, N.fits.more(Nu.n32(), Nu.n29(), n, f)))

# 8 n of 32 bits has the high half 0
def up(k: Nat, +n: Nat) -> {Nat.is_le(n, Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++j:
      K.le.trans(n, Nat.double(n), Q.times2(j, Nat.double(n)), (%Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : {Nat.is_le(n, _) == True{} : Bool}; K.le.add(n, n) : {Nat.is_le(n, Nat.double(n)) == True{} : Bool}), up(j, Nat.double(n)))

def small.fits(+n: Nat, h: {N.fits(Nu.n32(), Q.times2(3n, n)) == True{} : Bool}) -> {N.fits(Nu.n32(), n) == True{} : Bool}:
  N.fits.le(Nu.n32(), n, Q.times2(3n, n), up(3n, n), h)

def small(+n: Nat, +h: {N.fits(Nu.n32(), Q.times2(3n, n)) == True{} : Bool}) -> K.P2({U32.shrn(U.U(n), Nu.n29()) == 0 : U32}, {U32.shln(U.U(n), 3n) == U.U(Q.times2(3n, n)) : U32}):
  H.inj(U32.shrn(U.U(n), Nu.n29()), U32.shln(U.U(n), 3n), 0, U.U(Q.times2(3n, n)),
    (%Equal.sym(Word(Nu.n64()), H.W64(0, U.U(Q.times2(3n, n))), N.from(Nu.n64(), Q.times2(3n, n)), Q.wide(Q.times2(3n, n), h)) : {H.W64(U32.shrn(U.U(n), Nu.n29()), U32.shln(U.U(n), 3n)) == _ : Word(Nu.n64())};
     word(n, small.fits(n, h))))
