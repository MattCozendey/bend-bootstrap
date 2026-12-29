# Link: the digits of a number
# ============================
#
# The linker makes the digits of a number by doubling, one bit after the other (Bits.digits).
# The statements count up to the number (../numbers.bend, Digits.of). Both give the same digits.

import Base
import ../../../../Compiler/Names/impl.bend as Nm
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../impl.bend as Lk
import ../numbers.bend as Nb
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/double.bend as Dou

def and.zero(n: Nat, w: Word(n)) -> {Word.and(n, w, Word.zero(n)) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, t, Word.zero(p)), Word.zero(p), and.zero(p, t))
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Word(p), Word(1n+p), v => WCon{False{}, v}, Word.and(p, t, Word.zero(p)), Word.zero(p), and.zero(p, t))

# whether the lowest bit is 0
def zero.is(b: Bool, +t: Word(31n)) -> {Nm.Bit.is_zero(U32{WCon{b, t}}) == Bool.not(b) : Bool}:
  match b:
    case True{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), and.zero(31n, t)) : {U32.is_zero(U32{WCon{True{}, _}}) == False{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Word(31n), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), and.zero(31n, t)) : {U32.is_zero(U32{WCon{False{}, _}}) == True{} : Bool}
      {==}

# Lists of digits
# ---------------

type Dig is Data:
  Dig.d0{}
  Dig.d1{}
  Dig.d2{}
  Dig.d3{}
  Dig.d4{}
  Dig.d5{}
  Dig.d6{}
  Dig.d7{}
  Dig.d8{}
  Dig.d9{}

# a digit in ASCII
def Dig.u32(d: Dig) -> U32:
  match d:
    case Dig.d0{}:
      48
    case Dig.d1{}:
      49
    case Dig.d2{}:
      50
    case Dig.d3{}:
      51
    case Dig.d4{}:
      52
    case Dig.d5{}:
      53
    case Dig.d6{}:
      54
    case Dig.d7{}:
      55
    case Dig.d8{}:
      56
    case Dig.d9{}:
      57

def Us(ds: List<&2, Dig>) -> List<&2, U32>:
  match ds:
    case Nil{}:
      Nil{}
    case Con{d, rest}:
      Con{Dig.u32(d), Us(rest)}

# the digits of the next number
def Up(ds: List<&2, Dig>) -> List<&2, Dig>:
  match ds:
    case Nil{}:
      [Dig.d1{}]
    case Con{Dig.d0{}, rest}:
      Con{Dig.d1{}, rest}
    case Con{Dig.d1{}, rest}:
      Con{Dig.d2{}, rest}
    case Con{Dig.d2{}, rest}:
      Con{Dig.d3{}, rest}
    case Con{Dig.d3{}, rest}:
      Con{Dig.d4{}, rest}
    case Con{Dig.d4{}, rest}:
      Con{Dig.d5{}, rest}
    case Con{Dig.d5{}, rest}:
      Con{Dig.d6{}, rest}
    case Con{Dig.d6{}, rest}:
      Con{Dig.d7{}, rest}
    case Con{Dig.d7{}, rest}:
      Con{Dig.d8{}, rest}
    case Con{Dig.d8{}, rest}:
      Con{Dig.d9{}, rest}
    case Con{Dig.d9{}, rest}:
      Con{Dig.d0{}, Up(rest)}

# the digits of n
def Count(n: Nat) -> List<&2, Dig>:
  match n:
    case 0n:
      [Dig.d0{}]
    case 1n+p:
      Up(Count(p))

def up.is(ds: List<&2, Dig>) -> {Lk.Digits.next(Us(ds)) == Us(Up(ds)) : List<&2, U32>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Dig.d0{}, +rest}:
      {==}
    case Con{Dig.d1{}, +rest}:
      {==}
    case Con{Dig.d2{}, +rest}:
      {==}
    case Con{Dig.d3{}, +rest}:
      {==}
    case Con{Dig.d4{}, +rest}:
      {==}
    case Con{Dig.d5{}, +rest}:
      {==}
    case Con{Dig.d6{}, +rest}:
      {==}
    case Con{Dig.d7{}, +rest}:
      {==}
    case Con{Dig.d8{}, +rest}:
      {==}
    case Con{Dig.d9{}, +rest}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{48, l}, Lk.Digits.next(Us(rest)), Us(Up(rest)), up.is(rest))

def count.is(n: Nat) -> {Nb.Digits.of(n) == Us(Count(n)) : List<&2, U32>}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(List<&2, U32>, Lk.Digits.next(Nb.Digits.of(p)), Lk.Digits.next(Us(Count(p))), Us(Up(Count(p))), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.Digits.next(l), Nb.Digits.of(p), Us(Count(p)), count.is(p)), up.is(Count(p)))

# Doubling
# --------

# a double is even, so the number after it has the same digits but the first one
def twice.next(ds: List<&2, Dig>) -> {Lk.Digits.twice(Us(ds), True{}) == Lk.Digits.next(Lk.Digits.twice(Us(ds), False{})) : List<&2, U32>}:
  match ds:
    case Nil{}:
      {==}
    case Con{Dig.d0{}, +rest}:
      {==}
    case Con{Dig.d1{}, +rest}:
      {==}
    case Con{Dig.d2{}, +rest}:
      {==}
    case Con{Dig.d3{}, +rest}:
      {==}
    case Con{Dig.d4{}, +rest}:
      {==}
    case Con{Dig.d5{}, +rest}:
      {==}
    case Con{Dig.d6{}, +rest}:
      {==}
    case Con{Dig.d7{}, +rest}:
      {==}
    case Con{Dig.d8{}, +rest}:
      {==}
    case Con{Dig.d9{}, +rest}:
      {==}

# two times the next number is two more
def next.twice(ds: List<&2, Dig>, b: Bool) -> {Lk.Digits.twice(Lk.Digits.next(Us(ds)), b) == Lk.Digits.next(Lk.Digits.next(Lk.Digits.twice(Us(ds), b))) : List<&2, U32>}:
  match ds b:
    case Nil{} False{}:
      {==}
    case Nil{} True{}:
      {==}
    case Con{Dig.d0{}, +rest} False{}:
      {==}
    case Con{Dig.d0{}, +rest} True{}:
      {==}
    case Con{Dig.d1{}, +rest} False{}:
      {==}
    case Con{Dig.d1{}, +rest} True{}:
      {==}
    case Con{Dig.d2{}, +rest} False{}:
      {==}
    case Con{Dig.d2{}, +rest} True{}:
      {==}
    case Con{Dig.d3{}, +rest} False{}:
      {==}
    case Con{Dig.d3{}, +rest} True{}:
      {==}
    case Con{Dig.d4{}, +rest} False{}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{48, l}, Lk.Digits.twice(Us(rest), True{}), Lk.Digits.next(Lk.Digits.twice(Us(rest), False{})), twice.next(rest))
    case Con{Dig.d4{}, +rest} True{}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{49, l}, Lk.Digits.twice(Us(rest), True{}), Lk.Digits.next(Lk.Digits.twice(Us(rest), False{})), twice.next(rest))
    case Con{Dig.d5{}, +rest} False{}:
      {==}
    case Con{Dig.d5{}, +rest} True{}:
      {==}
    case Con{Dig.d6{}, +rest} False{}:
      {==}
    case Con{Dig.d6{}, +rest} True{}:
      {==}
    case Con{Dig.d7{}, +rest} False{}:
      {==}
    case Con{Dig.d7{}, +rest} True{}:
      {==}
    case Con{Dig.d8{}, +rest} False{}:
      {==}
    case Con{Dig.d8{}, +rest} True{}:
      {==}
    case Con{Dig.d9{}, +rest} False{}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{48, l}, Lk.Digits.twice(Lk.Digits.next(Us(rest)), False{}), Lk.Digits.next(Lk.Digits.twice(Us(rest), True{})), Equal.trans(List<&2, U32>, Lk.Digits.twice(Lk.Digits.next(Us(rest)), False{}), Lk.Digits.next(Lk.Digits.next(Lk.Digits.twice(Us(rest), False{}))), Lk.Digits.next(Lk.Digits.twice(Us(rest), True{})), next.twice(rest, False{}), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.Digits.next(l), Lk.Digits.next(Lk.Digits.twice(Us(rest), False{})), Lk.Digits.twice(Us(rest), True{}), Equal.sym(List<&2, U32>, Lk.Digits.twice(Us(rest), True{}), Lk.Digits.next(Lk.Digits.twice(Us(rest), False{})), twice.next(rest)))))
    case Con{Dig.d9{}, +rest} True{}:
      Equal.cong(List<&2, U32>, List<&2, U32>, l => Con{49, l}, Lk.Digits.twice(Lk.Digits.next(Us(rest)), False{}), Lk.Digits.next(Lk.Digits.twice(Us(rest), True{})), Equal.trans(List<&2, U32>, Lk.Digits.twice(Lk.Digits.next(Us(rest)), False{}), Lk.Digits.next(Lk.Digits.next(Lk.Digits.twice(Us(rest), False{}))), Lk.Digits.next(Lk.Digits.twice(Us(rest), True{})), next.twice(rest, False{}), Equal.cong(List<&2, U32>, List<&2, U32>, l => Lk.Digits.next(l), Lk.Digits.next(Lk.Digits.twice(Us(rest), False{})), Lk.Digits.twice(Us(rest), True{}), Equal.sym(List<&2, U32>, Lk.Digits.twice(Us(rest), True{}), Lk.Digits.next(Lk.Digits.twice(Us(rest), False{})), twice.next(rest)))))

def double.zero(b: Bool) -> {Lk.Digits.twice(Nb.Digits.of(0n), b) == Nb.Digits.of(Q.bit(b, 0n)) : List<&2, U32>}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# LEMMA: the digits of 2 * n, and of 2 * n + 1
def double(n: Nat, +b: Bool) -> {Lk.Digits.twice(Nb.Digits.of(n), b) == Nb.Digits.of(Q.bit(b, n)) : List<&2, U32>}:
  match n:
    case 0n:
      double.zero(b)
    case 1n++p:
      %Equal.sym(Nat, Q.bit(b, 1n+p), 2n+Q.bit(b, p), Q.bit.more(b, p)) : {Lk.Digits.twice(Lk.Digits.next(Nb.Digits.of(p)), b) == Nb.Digits.of(_) : List<&2, U32>}
      %double(p, b) : {Lk.Digits.twice(Lk.Digits.next(Nb.Digits.of(p)), b) == Lk.Digits.next(Lk.Digits.next(_)) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Nb.Digits.of(p), Us(Count(p)), count.is(p)) : {Lk.Digits.twice(Lk.Digits.next(_), b) == Lk.Digits.next(Lk.Digits.next(Lk.Digits.twice(_, b))) : List<&2, U32>}
      next.twice(Count(p), b)

# Bits
# ----

def low.of(b: Bool, +t: Word(31n)) -> {Bool.not(Nm.Bit.is_zero(U32{WCon{b, t}})) == b : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nm.Bit.is_zero(U32{WCon{True{}, t}}), False{}, zero.is(True{}, t)) : {Bool.not(_) == True{} : Bool}
      {==}
    case False{}:
      %Equal.sym(Bool, Nm.Bit.is_zero(U32{WCon{False{}, t}}), True{}, zero.is(False{}, t)) : {Bool.not(_) == False{} : Bool}
      {==}

# the lowest bit of a number
def low.bit(+n: Nat) -> {Bool.not(Nm.Bit.is_zero(U32.from_nat(n))) == Q.odd(n) : Bool}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Bool.not(Nm.Bit.is_zero(_)) == Q.odd(n) : Bool}
  %Equal.sym(Word(32n), N.from(32n, n), WCon{Q.odd(n), N.from(31n, Q.half(n))}, Q.from.half(n, 31n)) : {Bool.not(Nm.Bit.is_zero(U32{_})) == Q.odd(n) : Bool}
  low.of(Q.odd(n), N.from(31n, Q.half(n)))

# a number of k bits
def bits(k: Nat, +n: Nat, +h: {N.fits(k, n) == True{} : Bool}, +g: {N.fits(32n, n) == True{} : Bool}) -> {Lk.Bits.digits(k, U32.from_nat(n)) == Nb.Digits.of(n) : List<&2, U32>}:
  match k:
    case 0n:
      %K.eq.nat(0n, n, h) : {[48] == Nb.Digits.of(_) : List<&2, U32>}
      {==}
    case 1n++p:
      +m = Q.half(n)
      +x = U32.from_nat(n)
      %Equal.sym(U32, U32.shr(x), U32.from_nat(m), U321.shr.half(n, g)) : {Lk.Digits.twice(Lk.Bits.digits(p, _), Bool.not(Nm.Bit.is_zero(x))) == Nb.Digits.of(n) : List<&2, U32>}
      %Equal.sym(Bool, Bool.not(Nm.Bit.is_zero(x)), Q.odd(n), low.bit(n)) : {Lk.Digits.twice(Lk.Bits.digits(p, U32.from_nat(m)), _) == Nb.Digits.of(n) : List<&2, U32>}
      %Equal.sym(List<&2, U32>, Lk.Bits.digits(p, U32.from_nat(m)), Nb.Digits.of(m), bits(p, m, Q.fits.half(n, p, h), Q.half.fits(n, 31n, g))) : {Lk.Digits.twice(_, Q.odd(n)) == Nb.Digits.of(n) : List<&2, U32>}
      Equal.trans(List<&2, U32>, Lk.Digits.twice(Nb.Digits.of(m), Q.odd(n)), Nb.Digits.of(Q.bit(Q.odd(n), m)), Nb.Digits.of(n), double(m, Q.odd(n)), Equal.cong(Nat, List<&2, U32>, i => Nb.Digits.of(i), Q.bit(Q.odd(n), m), n, Q.halves(n)))

def back(x: U32) -> {U32.from_nat(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U32.from_nat(N.to(32n, w)), U32{N.from(32n, N.to(32n, w))}, U32{w}, N.u32.from(N.to(32n, w)), Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

# LAW: the digits by doubling are the digits by counting
def digits(+x: U32) -> {Lk.Bits.digits(32n, x) == Nb.Digits.of(U32.to_nat(x)) : List<&2, U32>}:
  +n = U32.to_nat(x)
  +f = Dou.fits.u32(x)
  Equal.trans(List<&2, U32>, Lk.Bits.digits(32n, x), Lk.Bits.digits(32n, U32.from_nat(n)), Nb.Digits.of(n), Equal.cong(U32, List<&2, U32>, y => Lk.Bits.digits(32n, y), x, U32.from_nat(n), Equal.sym(U32, U32.from_nat(n), x, back(x))), bits(32n, n, f, f))
