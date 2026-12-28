# flat: at most how many bytes a number has
# =========================================
#
# Emit writes numbers in LEB128. For the law of bytes_spec.bend: the index of a local below 128
# has one byte, and below 16,384 two; the largest ones have five.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../shared/leb.bend as Lb
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/eight.bend as Ei
import ../../Link/impl.bend as Lk
import ../../Build/proofs/status_code.bend as Sc

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# One byte more
# -------------

def room.if(last: Bool, -m: Nat, +n: Nat, h: {Nat.is_le(m, n) == True{} : Bool}) -> {Nat.is_le(Lk.Room.if(last, u => m), 1n+n) == True{} : Bool}:
  match last:
    case True{}:
      K.le.of_zero(n)
    case False{}:
      h

def uleb.step(+k: Nat, +x: U32, +n: Nat, h: {Nat.is_le(Lk.Uleb.room.go(k, U32.shrn(x, 7n)), n) == True{} : Bool}) -> {Nat.is_le(Lk.Uleb.room.go(1n+k, x), 1n+n) == True{} : Bool}:
  room.if(U32.is_lt(x, 128), Lk.Uleb.room.go(k, U32.shrn(x, 7n)), n, h)

def sleb.any(+k: Nat, +hi: U32, +lo: U32, +n: Nat, h: {Nat.is_le(Sc.Sleb.room(k, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)), n) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(1n+k, hi, lo), 1n+n) == True{} : Bool}:
  %Sc.sleb.if(k, U32.is_zero(hi) && U32.is_lt(lo, 64), hi, lo) : {Nat.is_le(_, 1n+n) == True{} : Bool}
  room.if(U32.is_zero(hi) && U32.is_lt(lo, 64), Sc.Sleb.room(k, U32.shrn(hi, 7n), Lb.Leb.next(hi, lo)), n, h)

def sleb.step(+k: Nat, +x: U32, +n: Nat, h: {Nat.is_le(Sc.Sleb.room(k, 0, Lb.Leb.next(0, x)), n) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(1n+k, 0, x), 1n+n) == True{} : Bool}:
  sleb.any(k, 0, x, n, h)

# Numbers of few bits
# -------------------

def Low(+w: Nat, +k: Nat, x: Word(w)) -> Word(Nat.add(w, k)):
  Sd.Word.pad(w, k, x)

def low7(w: Word(7n)) -> {Nat.is_le(Lk.Uleb.room(U32{Low(7n, 25n, w)}), 1n) == True{} : Bool}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def low14(w: Word(14n)) -> {Nat.is_le(Lk.Uleb.room(U32{Low(14n, 18n, w)}), 2n) == True{} : Bool}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WNil{}}}}}}}}}}}}}}}:
      uleb.step(4n, U32{Low(14n, 18n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WNil{}}}}}}}}}}}}}}})}, 1n, {==})

def low13(w: Word(13n)) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32{Low(13n, 19n, w)}), 2n) == True{} : Bool}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WNil{}}}}}}}}}}}}}}:
      sleb.step(9n, U32{Low(13n, 19n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WNil{}}}}}}}}}}}}}})}, 1n, {==})

def low20(w: Word(20n)) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32{Low(20n, 12n, w)}), 3n) == True{} : Bool}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WNil{}}}}}}}}}}}}}}}}}}}}}:
      +x = {U32{Low(20n, 12n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WNil{}}}}}}}}}}}}}}}}}}}}})} : U32}
      sleb.step(9n, x, 2n, sleb.step(8n, Lb.Leb.next(0, x), 1n, {==}))

def low21(w: Word(21n)) -> {Nat.is_le(Lk.Uleb.room(U32{Low(21n, 11n, w)}), 3n) == True{} : Bool}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WNil{}}}}}}}}}}}}}}}}}}}}}}:
      +x = {U32{Low(21n, 11n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WNil{}}}}}}}}}}}}}}}}}}}}}})} : U32}
      uleb.step(4n, x, 2n, uleb.step(3n, U32.shrn(x, 7n), 1n, {==}))

def low27(w: Word(27n)) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32{Low(27n, 5n, w)}), 4n) == True{} : Bool}:
  match w:
    case WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +x = {U32{Low(27n, 5n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}})} : U32}
      sleb.step(9n, x, 3n, sleb.step(8n, Lb.Leb.next(0, x), 2n, sleb.step(7n, Lb.Leb.next(0, Lb.Leb.next(0, x)), 1n, {==})))

# the number n, as Emit has it
def bits7(+n: Nat, +f: {N.fits(7n, n) == True{} : Bool}) -> {U32{Low(7n, 25n, N.from(7n, n))} == U32.from_nat(n) : U32}:
  Equal.trans(U32, U32{Low(7n, 25n, N.from(7n, n))}, U32{N.from(32n, n)}, U32.from_nat(n), Equal.cong(Word(32n), U32, x => U32{x}, Low(7n, 25n, N.from(7n, n)), N.from(32n, n), N.pad(n, 7n, 25n, f)), Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)))

def bits14(+n: Nat, +f: {N.fits(14n, n) == True{} : Bool}) -> {U32{Low(14n, 18n, N.from(14n, n))} == U32.from_nat(n) : U32}:
  Equal.trans(U32, U32{Low(14n, 18n, N.from(14n, n))}, U32{N.from(32n, n)}, U32.from_nat(n), Equal.cong(Word(32n), U32, x => U32{x}, Low(14n, 18n, N.from(14n, n)), N.from(32n, n), N.pad(n, 14n, 18n, f)), Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)))

def bits21(+n: Nat, +f: {N.fits(21n, n) == True{} : Bool}) -> {U32{Low(21n, 11n, N.from(21n, n))} == U32.from_nat(n) : U32}:
  Equal.trans(U32, U32{Low(21n, 11n, N.from(21n, n))}, U32{N.from(32n, n)}, U32.from_nat(n), Equal.cong(Word(32n), U32, x => U32{x}, Low(21n, 11n, N.from(21n, n)), N.from(32n, n), N.pad(n, 21n, 11n, f)), Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)))

def bits13(+n: Nat, +f: {N.fits(13n, n) == True{} : Bool}) -> {U32{Low(13n, 19n, N.from(13n, n))} == U32.from_nat(n) : U32}:
  Equal.trans(U32, U32{Low(13n, 19n, N.from(13n, n))}, U32{N.from(32n, n)}, U32.from_nat(n), Equal.cong(Word(32n), U32, x => U32{x}, Low(13n, 19n, N.from(13n, n)), N.from(32n, n), N.pad(n, 13n, 19n, f)), Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)))

def bits20(+n: Nat, +f: {N.fits(20n, n) == True{} : Bool}) -> {U32{Low(20n, 12n, N.from(20n, n))} == U32.from_nat(n) : U32}:
  Equal.trans(U32, U32{Low(20n, 12n, N.from(20n, n))}, U32{N.from(32n, n)}, U32.from_nat(n), Equal.cong(Word(32n), U32, x => U32{x}, Low(20n, 12n, N.from(20n, n)), N.from(32n, n), N.pad(n, 20n, 12n, f)), Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)))

def bits27(+n: Nat, +f: {N.fits(27n, n) == True{} : Bool}) -> {U32{Low(27n, 5n, N.from(27n, n))} == U32.from_nat(n) : U32}:
  Equal.trans(U32, U32{Low(27n, 5n, N.from(27n, n))}, U32{N.from(32n, n)}, U32.from_nat(n), Equal.cong(Word(32n), U32, x => U32{x}, Low(27n, 5n, N.from(27n, n)), N.from(32n, n), N.pad(n, 27n, 5n, f)), Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)))

# Naturals
# --------

# A number of so many bits, unsigned (an index, an offset) and signed (a constant of 64 bits)
def room7(+n: Nat, +f: {N.fits(7n, n) == True{} : Bool}) -> {Nat.is_le(Lk.Uleb.room(U32.from_nat(n)), 1n) == True{} : Bool}:
  %bits7(n, f) : {Nat.is_le(Lk.Uleb.room(_), 1n) == True{} : Bool}
  low7(N.from(7n, n))

def room14(+n: Nat, +f: {N.fits(14n, n) == True{} : Bool}) -> {Nat.is_le(Lk.Uleb.room(U32.from_nat(n)), 2n) == True{} : Bool}:
  %bits14(n, f) : {Nat.is_le(Lk.Uleb.room(_), 2n) == True{} : Bool}
  low14(N.from(14n, n))

def room21(+n: Nat, +f: {N.fits(21n, n) == True{} : Bool}) -> {Nat.is_le(Lk.Uleb.room(U32.from_nat(n)), 3n) == True{} : Bool}:
  %bits21(n, f) : {Nat.is_le(Lk.Uleb.room(_), 3n) == True{} : Bool}
  low21(N.from(21n, n))

def signed13(+n: Nat, +f: {N.fits(13n, n) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32.from_nat(n)), 2n) == True{} : Bool}:
  %bits13(n, f) : {Nat.is_le(Sc.Sleb.room(10n, 0, _), 2n) == True{} : Bool}
  low13(N.from(13n, n))

def signed20(+n: Nat, +f: {N.fits(20n, n) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32.from_nat(n)), 3n) == True{} : Bool}:
  %bits20(n, f) : {Nat.is_le(Sc.Sleb.room(10n, 0, _), 3n) == True{} : Bool}
  low20(N.from(20n, n))

def signed27(+n: Nat, +f: {N.fits(27n, n) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(10n, 0, U32.from_nat(n)), 4n) == True{} : Bool}:
  %bits27(n, f) : {Nat.is_le(Sc.Sleb.room(10n, 0, _), 4n) == True{} : Bool}
  low27(N.from(27n, n))

# 8 times n, as the two halves of a constant
def eight.of(+n: Nat, +m: Nat, p: K.P2({U32.shrn(U32.from_nat(n), 29n) == 0 : U32}, {U32.shln(U32.from_nat(n), 3n) == U32.from_nat(Q.times2(3n, n)) : U32}), h: {Nat.is_le(Sc.Sleb.room(10n, 0, U32.from_nat(Q.times2(3n, n))), m) == True{} : Bool}) ->
  {Nat.is_le(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(n), 29n), U32.shln(U32.from_nat(n), 3n)), m) == True{} : Bool}:
  (z, y) = p
  %Equal.sym(U32, U32.shrn(U32.from_nat(n), 29n), 0, z) : {Nat.is_le(Sc.Sleb.room(10n, _, U32.shln(U32.from_nat(n), 3n)), m) == True{} : Bool}
  %Equal.sym(U32, U32.shln(U32.from_nat(n), 3n), U32.from_nat(Q.times2(3n, n)), y) : {Nat.is_le(Sc.Sleb.room(10n, 0, _), m) == True{} : Bool}
  h

def eight20(+n: Nat, +f: {N.fits(20n, Q.times2(3n, n)) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(n), 29n), U32.shln(U32.from_nat(n), 3n)), 3n) == True{} : Bool}:
  eight.of(n, 3n, Ei.small(n, N.fits.more(20n, 12n, Q.times2(3n, n), f)), signed20(Q.times2(3n, n), f))

def eight27(+n: Nat, +f: {N.fits(27n, Q.times2(3n, n)) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(10n, U32.shrn(U32.from_nat(n), 29n), U32.shln(U32.from_nat(n), 3n)), 4n) == True{} : Bool}:
  eight.of(n, 4n, Ei.small(n, N.fits.more(27n, 5n, Q.times2(3n, n), f)), signed27(Q.times2(3n, n), f))

# Numbers of 32 bits
# ------------------

# the last byte has the last 4 bits
def last4(x: U32) -> {U32.is_lt(Lb.Leb.next(0, Lb.Leb.next(0, Lb.Leb.next(0, Lb.Leb.next(0, x)))), 64) == True{} : Bool}:
  match x:
    case U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# a constant whose high half is 0, or gets 0 after some bytes: k bytes are left
def low(+k: Nat, +x: U32) -> {Nat.is_le(Sc.Sleb.room(5n+k, 0, x), 5n) == True{} : Bool}:
  +x1 = Lb.Leb.next(0, x)
  +x2 = Lb.Leb.next(0, x1)
  +x3 = Lb.Leb.next(0, x2)
  sleb.step(4n+k, x, 4n, sleb.step(3n+k, x1, 3n, sleb.step(2n+k, x2, 2n, sleb.step(1n+k, x3, 1n,
    (%Equal.sym(Bool, U32.is_lt(Lb.Leb.next(0, x3), 64), True{}, last4(x)) : {Nat.is_le(Sc.Sleb.at(1n+k, _, 0, Lb.Leb.next(0, x3)), 1n) == True{} : Bool}; {==} : {Nat.is_le(Sc.Sleb.room(1n+k, 0, Lb.Leb.next(0, x3)), 1n) == True{} : Bool})))))

# one byte of a number whose high half is not 0. The halves and what is left are variables, so
# that nothing evaluates what comes after this byte
def sleb.high(+k: Nat, +h: U32, +x: U32, +n: Nat, e: {U32.is_zero(h) == False{} : Bool}, r: {Nat.is_le(Sc.Sleb.room(k, U32.shrn(h, 7n), Lb.Leb.next(h, x)), n) == True{} : Bool}) -> {Nat.is_le(Sc.Sleb.room(1n+k, h, x), 1n+n) == True{} : Bool}:
  sleb.any(k, h, x, n, r)

# a constant whose high half has 8 to 14 bits
def high(+h: U32, +x: U32, e1: {U32.is_zero(h) == False{} : Bool}, e2: {U32.is_zero(U32.shrn(h, 7n)) == False{} : Bool}, e3: {U32.shrn(U32.shrn(h, 7n), 7n) == 0 : U32}) -> {Nat.is_le(Sc.Sleb.room(10n, h, x), 7n) == True{} : Bool}:
  +h2 = U32.shrn(h, 7n)
  +x2 = Lb.Leb.next(h, x)
  +x3 = Lb.Leb.next(h2, x2)
  sleb.high(9n, h, x, 6n, e1, sleb.high(8n, h2, x2, 5n, e2, (%Equal.sym(U32, U32.shrn(h2, 7n), 0, e3) : {Nat.is_le(Sc.Sleb.room(8n, _, x3), 5n) == True{} : Bool}; low(3n, x3))))

# the same, once the high half is 1
def one(x: U32) -> {Nat.is_le(Sc.Sleb.room(7n, 0, Lb.Leb.next(1, x)), 4n) == True{} : Bool}:
  match x:
    case U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +y = {Lb.Leb.next(1, U32{WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, WCon{b10, WCon{b11, WCon{b12, WCon{b13, WCon{b14, WCon{b15, WCon{b16, WCon{b17, WCon{b18, WCon{b19, WCon{b20, WCon{b21, WCon{b22, WCon{b23, WCon{b24, WCon{b25, WCon{b26, WCon{b27, WCon{b28, WCon{b29, WCon{b30, WCon{b31, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}) : U32}
      sleb.step(6n, y, 3n, sleb.step(5n, Lb.Leb.next(0, y), 2n, sleb.step(4n, Lb.Leb.next(0, Lb.Leb.next(0, y)), 1n, {==})))
