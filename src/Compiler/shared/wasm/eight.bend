# Facts about Wasm: numbers in two halves
# =======================================
#
# When the halves h and l are the number n in 64 bits (Num), a comparison of halves
# compares the numbers. An address is 8 times a number of 32 bits.

import Base
import ../../../Shared/shared.bend as Sd
import ../../../Wasm/shared/shared/num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./num.bend as N
import ./numop.bend as Q
import ./sums.bend as U
import ./access.bend as A
import ./frag.bend as Fg
import ./host.bend as Ho

# Numbers
# -------

def Num(+h: U32, +l: U32, +n: Nat) -> Data:
  K.P2({H.W64(h, l) == N.from(64n, n) : Word(64n)}, {N.fits(64n, n) == True{} : Bool})

def cmp(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, p: Num(h1, l1, n), q: Num(h2, l2, m)) -> {Word.cmp(64n, H.W64(h1, l1), H.W64(h2, l2)) == Nat.cmp(n, m) : Cmp}:
  (e, f) = p
  (d, g) = q
  %Equal.sym(Word(64n), H.W64(h1, l1), N.from(64n, n), e) : {Word.cmp(64n, _, H.W64(h2, l2)) == Nat.cmp(n, m) : Cmp}
  %Equal.sym(Word(64n), H.W64(h2, l2), N.from(64n, m), d) : {Word.cmp(64n, N.from(64n, n), _) == Nat.cmp(n, m) : Cmp}
  Q.cmp(64n, n, m, f, g)

def eq(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, p: Num(h1, l1, n), q: Num(h2, l2, m)) -> {Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)) == Nat.is_eq(n, m) : Bool}:
  Equal.trans(Bool, Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)), In.Int.is_eq(64n, H.W64(h1, l1), H.W64(h2, l2)), Nat.is_eq(n, m), Equal.sym(Bool, In.Int.is_eq(64n, H.W64(h1, l1), H.W64(h2, l2)), Bool.and(U32.is_eq(h1, h2), U32.is_eq(l1, l2)), H.is_eq(h1, l1, h2, l2)),
    Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp(64n, H.W64(h1, l1), H.W64(h2, l2)), Nat.cmp(n, m), cmp(h1, l1, n, h2, l2, m, p, q)))

def lt(+h1: U32, +l1: U32, +n: Nat, +h2: U32, +l2: U32, +m: Nat, p: Num(h1, l1, n), q: Num(h2, l2, m)) -> {Fg.Lt(h1, l1, h2, l2) == Nat.is_lt(n, m) : Bool}:
  Equal.trans(Bool, Fg.Lt(h1, l1, h2, l2), In.Int.is_lt_u(64n, H.W64(h1, l1), H.W64(h2, l2)), Nat.is_lt(n, m), Equal.sym(Bool, In.Int.is_lt_u(64n, H.W64(h1, l1), H.W64(h2, l2)), Fg.Lt(h1, l1, h2, l2), H.is_lt(h1, l1, h2, l2)),
    Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp(64n, H.W64(h1, l1), H.W64(h2, l2)), Nat.cmp(n, m), cmp(h1, l1, n, h2, l2, m, p, q)))

# a number of 32 bits
def low(+n: Nat, +f: {N.fits(32n, n) == True{} : Bool}) -> Num(0, U.U(n), n):
  (Q.wide(n, f), N.fits.more(32n, 32n, n, f))

# Addresses
# ---------

def bits(x: U32) -> {Sd.Word.shl_by(64n, 3n, H.W64(0, x)) == H.W64(U32.shrn(x, 29n), U32.shln(x, 3n)) : Word(64n)}:
  match x:
    case U32{WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7, WCon{+a8, WCon{+a9, WCon{+a10, WCon{+a11, WCon{+a12, WCon{+a13, WCon{+a14, WCon{+a15, WCon{+a16, WCon{+a17, WCon{+a18, WCon{+a19, WCon{+a20, WCon{+a21, WCon{+a22, WCon{+a23, WCon{+a24, WCon{+a25, WCon{+a26, WCon{+a27, WCon{+a28, WCon{+a29, WCon{+a30, WCon{+a31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def word(+n: Nat, +f: {N.fits(32n, n) == True{} : Bool}) -> {H.W64(U32.shrn(U.U(n), 29n), U32.shln(U.U(n), 3n)) == N.from(64n, Q.times2(3n, n)) : Word(64n)}:
  %bits(U.U(n)) : {_ == N.from(64n, Q.times2(3n, n)) : Word(64n)}
  %Equal.sym(Word(64n), H.W64(0, U.U(n)), N.from(64n, n), Q.wide(n, f)) : {Sd.Word.shl_by(64n, 3n, _) == N.from(64n, Q.times2(3n, n)) : Word(64n)}
  Q.shl(3n, 64n, n)

# 8 n
def eight(+n: Nat, +f: {N.fits(32n, n) == True{} : Bool}) -> Num(U32.shrn(U.U(n), 29n), U32.shln(U.U(n), 3n), Q.times2(3n, n)):
  (word(n, f), A.fits.times2(3n, 61n, n, N.fits.more(32n, 29n, n, f)))

# 8 n of 32 bits has the high half 0
def up(k: Nat, +n: Nat) -> {Nat.is_le(n, Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++j:
      K.le.trans(n, Nat.double(n), Q.times2(j, Nat.double(n)), (%Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : {Nat.is_le(n, _) == True{} : Bool}; K.le.add(n, n) : {Nat.is_le(n, Nat.double(n)) == True{} : Bool}), up(j, Nat.double(n)))

def small.fits(+n: Nat, h: {N.fits(32n, Q.times2(3n, n)) == True{} : Bool}) -> {N.fits(32n, n) == True{} : Bool}:
  N.fits.le(32n, n, Q.times2(3n, n), up(3n, n), h)

def small(+n: Nat, +h: {N.fits(32n, Q.times2(3n, n)) == True{} : Bool}) -> K.P2({U32.shrn(U.U(n), 29n) == 0 : U32}, {U32.shln(U.U(n), 3n) == U.U(Q.times2(3n, n)) : U32}):
  H.inj(U32.shrn(U.U(n), 29n), U32.shln(U.U(n), 3n), 0, U.U(Q.times2(3n, n)),
    Equal.trans(Word(64n), H.W64(U32.shrn(U.U(n), 29n), U32.shln(U.U(n), 3n)), N.from(64n, Q.times2(3n, n)), H.W64(0, U.U(Q.times2(3n, n))), word(n, small.fits(n, h)),
      Equal.sym(Word(64n), H.W64(0, U.U(Q.times2(3n, n))), N.from(64n, Q.times2(3n, n)), Q.wide(Q.times2(3n, n), h))))
