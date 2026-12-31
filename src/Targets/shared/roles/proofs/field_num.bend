# roles: the digits of a field
# ============================
#
# A 32-bit number is its low 7 bits and 25 more. The first are the digit of one byte, the others
# are the number that the bytes after it hold.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/sums.bend as S
import ../../../../Shared/proofs/shift.bend as Sh
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/amount.bend as Am
import ../../../Pair/Model/impl.bend as F

def Bytes() -> Data:
  List<&2, Word(8n)>

# Bits
# ----

def cat(lo: Word(7n), hi: Word(25n)) -> U32:
  U32{W.cat(7n, 25n, lo, hi)}

def Lo(x: U32) -> Word(7n):
  match x:
    case U32{w}:
      Sd.Word.low(7n, 25n, w)

def Hi(x: U32) -> Word(25n):
  match x:
    case U32{w}:
      Sd.Word.high(7n, 25n, w)

def cat.eta(x: U32) -> {cat(Lo(x), Hi(x)) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, W.cat(7n, 25n, Sd.Word.low(7n, 25n, w), Sd.Word.high(7n, 25n, w)), w, W.cat.eta(7n, 25n, w))

def cat.cong(+lo: Word(7n), +a: Word(25n), +b: Word(25n), h: {a == b : Word(25n)}) -> {cat(lo, a) == cat(lo, b) : U32}:
  Equal.cong(Word(25n), U32, v => cat(lo, v), a, b, h)

# the low 8 bits of a number, as Native has them
def Byte(x: U32) -> Word(8n):
  match x:
    case U32{w}:
      Sd.Word.resize(32n, 8n, w)

# a byte as a number
def Num(b: Word(8n)) -> U32:
  U32{Sd.Word.resize(8n, 32n, b)}

# the byte of the digit lo; more: another one comes after it
def Digit(lo: Word(7n), more: Bool) -> Word(8n):
  W.cat(7n, 1n, lo, WCon{more, WNil{}})

def byte.first(lo: Word(7n), +b: Bool, t: Word(24n)) -> {Byte(cat(lo, WCon{b, t})) == Digit(lo, b) : Word(8n)}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def High(hi: Word(25n)) -> Bool:
  match hi:
    case WCon{b, _}:
      b

def byte.of(+lo: Word(7n), hi: Word(25n)) -> {Byte(cat(lo, hi)) == Digit(lo, High(hi)) : Word(8n)}:
  match hi:
    case WCon{+b, t}:
      byte.first(lo, b, t)

def Mark() -> Word(25n):
  WCon{True{}, Word.zero(24n)}

def mark.high(hi: Word(25n)) -> {High(Word.or(25n, hi, Mark())) == True{} : Bool}:
  match hi:
    case WCon{b, _}:
      K.or.t(b)

# the byte with the digit of x, when another one comes after it
def byte.more(+x: U32) -> {Byte(U32.or(x, 128)) == Digit(Lo(x), True{}) : Word(8n)}:
  +lo = Lo(x)
  +hi = Hi(x)
  %cat.eta(x) : {Byte(U32.or(_, 128)) == Digit(lo, True{}) : Word(8n)}
  %Equal.sym(Word(32n), Word.or(32n, W.cat(7n, 25n, lo, hi), W.cat(7n, 25n, Word.zero(7n), Mark())), W.cat(7n, 25n, Word.or(7n, lo, Word.zero(7n)), Word.or(25n, hi, Mark())), W.or.cat(7n, 25n, lo, Word.zero(7n), hi, Mark())) :
    {Byte(U32{_}) == Digit(lo, True{}) : Word(8n)}
  %Equal.sym(Word(8n), Byte(cat(Word.or(7n, lo, Word.zero(7n)), Word.or(25n, hi, Mark()))), Digit(Word.or(7n, lo, Word.zero(7n)), High(Word.or(25n, hi, Mark()))), byte.of(Word.or(7n, lo, Word.zero(7n)), Word.or(25n, hi, Mark()))) :
    {_ == Digit(lo, True{}) : Word(8n)}
  %Equal.sym(Word(7n), Word.or(7n, lo, Word.zero(7n)), lo, W.or.zero(7n, lo)) : {Digit(_, High(Word.or(25n, hi, Mark()))) == Digit(lo, True{}) : Word(8n)}
  %Equal.sym(Bool, High(Word.or(25n, hi, Mark())), True{}, mark.high(hi)) : {Digit(lo, _) == Digit(lo, True{}) : Word(8n)}
  {==}

# Numbers
# -------

def times(q: Nat) -> {Q.times2(7n, q) == Nat.mul(q, 128n) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, n => Nat.add(128n, n), Q.times2(7n, p), Nat.mul(p, 128n), times(p))

def to.cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) -> {N.to(Nat.add(n, m), W.cat(n, m, a, b)) == Nat.add(Q.times2(n, N.to(m, b)), N.to(n, a)) : Nat}:
  match n a:
    case 0n WNil{}:
      Equal.sym(Nat, Nat.add(N.to(m, b), 0n), N.to(m, b), K.add.zero(N.to(m, b)))
    case 1n+(+p) WCon{False{}, +t}:
      +z = N.to(m, b)
      %Q.times2.out(p, z) : {Nat.double(N.to(Nat.add(p, m), W.cat(p, m, t, b))) == Nat.add(_, Nat.double(N.to(p, t))) : Nat}
      %Dou.double.add(Q.times2(p, z), N.to(p, t)) : {Nat.double(N.to(Nat.add(p, m), W.cat(p, m, t, b))) == _ : Nat}
      Equal.cong(Nat, Nat, k => Nat.double(k), N.to(Nat.add(p, m), W.cat(p, m, t, b)), Nat.add(Q.times2(p, z), N.to(p, t)), to.cat(p, m, t, b))
    case 1n+(+p) WCon{True{}, +t}:
      +z = N.to(m, b)
      %Q.times2.out(p, z) : {1n+Nat.double(N.to(Nat.add(p, m), W.cat(p, m, t, b))) == Nat.add(_, 1n+Nat.double(N.to(p, t))) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(Q.times2(p, z)), 1n+Nat.double(N.to(p, t))), 1n+Nat.add(Nat.double(Q.times2(p, z)), Nat.double(N.to(p, t))), K.add.succ(Nat.double(Q.times2(p, z)), Nat.double(N.to(p, t)))) :
        {1n+Nat.double(N.to(Nat.add(p, m), W.cat(p, m, t, b))) == _ : Nat}
      %Dou.double.add(Q.times2(p, z), N.to(p, t)) : {1n+Nat.double(N.to(Nat.add(p, m), W.cat(p, m, t, b))) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, k => 1n+Nat.double(k), N.to(Nat.add(p, m), W.cat(p, m, t, b)), Nat.add(Q.times2(p, z), N.to(p, t)), to.cat(p, m, t, b))

def Low(x: U32) -> Nat:
  N.to(7n, Lo(x))

def Rest(x: U32) -> Nat:
  N.to(25n, Hi(x))

def low.le(+w: Word(7n)) -> {Nat.is_le(N.to(7n, w), 127n) == True{} : Bool}:
  K.lt.le(N.to(7n, w), 128n, Am.to.lt(7n, w))

# x is 128 times its rest, and its digit more
def parts(+x: U32) -> Dv.Is(U32.to_nat(x), Rest(x), 127n, Low(x)):
  +lo = Lo(x)
  +hi = Hi(x)
  ((%cat.eta(x) : {U32.to_nat(_) == Nat.add(Nat.mul(Rest(x), 128n), Low(x)) : Nat};
    %times(Rest(x)) : {U32.to_nat(cat(lo, hi)) == Nat.add(_, Low(x)) : Nat};
    to.cat(7n, 25n, lo, hi)), low.le(lo))

def quotient(+x: U32) -> {Nat.div(U32.to_nat(x), 128n) == Rest(x) : Nat}:
  K.p2.fst({Nat.div(U32.to_nat(x), 128n) == Rest(x) : Nat}, {Nat.mod(U32.to_nat(x), 128n) == Low(x) : Nat}, Dv.divmod.of(U32.to_nat(x), Rest(x), 127n, Low(x), parts(x)))

def digit(+x: U32) -> {Nat.mod(U32.to_nat(x), 128n) == Low(x) : Nat}:
  K.p2.snd({Nat.div(U32.to_nat(x), 128n) == Rest(x) : Nat}, {Nat.mod(U32.to_nat(x), 128n) == Low(x) : Nat}, Dv.divmod.of(U32.to_nat(x), Rest(x), 127n, Low(x), parts(x)))

# The two bytes
# -------------

def digit.to(+lo: Word(7n)) -> {N.to(8n, Digit(lo, True{})) == Nat.add(128n, N.to(7n, lo)) : Nat}:
  to.cat(7n, 1n, lo, WCon{True{}, WNil{}})

# FACT: the byte that the code puts when another one comes is that of the field
def byte.next(+x: U32) -> {Byte(U32.or(x, 128)) == N.from(8n, Nat.add(128n, Nat.mod(U32.to_nat(x), 128n))) : Word(8n)}:
  %Equal.sym(Nat, Nat.mod(U32.to_nat(x), 128n), Low(x), digit(x)) : {Byte(U32.or(x, 128)) == N.from(8n, Nat.add(128n, _)) : Word(8n)}
  %digit.to(Lo(x)) : {Byte(U32.or(x, 128)) == N.from(8n, _) : Word(8n)}
  Equal.trans(Word(8n), Byte(U32.or(x, 128)), Digit(Lo(x), True{}), N.from(8n, N.to(8n, Digit(Lo(x), True{}))), byte.more(x), Equal.sym(Word(8n), N.from(8n, N.to(8n, Digit(Lo(x), True{}))), Digit(Lo(x), True{}), Q.inc.to(8n, Digit(Lo(x), True{}))))

# FACT: and the last one
def byte.last(x: U32) -> {Byte(x) == N.from(8n, U32.to_nat(x)) : Word(8n)}:
  match x:
    case U32{+w}:
      +n = Word.to_nat(32n, w)
      %N.low(n, 8n, 24n) : {Sd.Word.resize(32n, 8n, w) == _ : Word(8n)}
      %Equal.sym(Word(32n), N.from(32n, n), w, Q.inc.to(32n, w)) : {Sd.Word.resize(32n, 8n, w) == Sd.Word.low(8n, 24n, _) : Word(8n)}
      W.resize.low(8n, 24n, w)

# The number that is left
# -----------------------

def shr.seven(lo: Word(7n), hi: Word(25n)) -> {U32.shrn(cat(lo, hi), 7n) == U32{W.cat(25n, 7n, hi, Word.zero(7n))} : U32}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      match hi:
        case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}:
          {==}

def rest.is(+x: U32) -> {U32.shrn(x, 7n) == U32{W.cat(25n, 7n, Hi(x), Word.zero(7n))} : U32}:
  %cat.eta(x) : {U32.shrn(_, 7n) == U32{W.cat(25n, 7n, Hi(x), Word.zero(7n))} : U32}
  shr.seven(Lo(x), Hi(x))

def zero.right(+m: Nat, +n: Nat, +w: Word(n)) -> {N.to(Nat.add(n, m), W.cat(n, m, w, Word.zero(m))) == N.to(n, w) : Nat}:
  %W.pad.cat(n, m, w) : {N.to(Nat.add(n, m), _) == N.to(n, w) : Nat}
  N.to.pad(n, m, w)

# FACT: seven bits to the right is the quotient
def shifted(+x: U32) -> {U32.to_nat(U32.shrn(x, 7n)) == Nat.div(U32.to_nat(x), 128n) : Nat}:
  %Equal.sym(Nat, Nat.div(U32.to_nat(x), 128n), Rest(x), quotient(x)) : {U32.to_nat(U32.shrn(x, 7n)) == _ : Nat}
  %Equal.sym(U32, U32.shrn(x, 7n), U32{W.cat(25n, 7n, Hi(x), Word.zero(7n))}, rest.is(x)) : {U32.to_nat(_) == Rest(x) : Nat}
  zero.right(7n, 25n, Hi(x))

# What a byte says
# ----------------

def num.is(lo: Word(7n), +b: Bool) -> {Num(Digit(lo, b)) == cat(lo, WCon{b, Word.zero(24n)}) : U32}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}:
      {==}

def from.low(+lo: Word(7n)) -> {cat(lo, Word.zero(25n)) == U32.from_nat(N.to(7n, lo)) : U32}:
  %zero.right(25n, 7n, lo) : {cat(lo, Word.zero(25n)) == U32.from_nat(_) : U32}
  Equal.sym(U32, U32.from_nat(U32.to_nat(cat(lo, Word.zero(25n)))), cat(lo, Word.zero(25n)), Na.from.to(cat(lo, Word.zero(25n))))

# FACT: its low 7 bits are the digit
def num.low(+lo: Word(7n), +b: Bool) -> {U32.and(Num(Digit(lo, b)), 127) == U32.from_nat(N.to(7n, lo)) : U32}:
  %Equal.sym(U32, Num(Digit(lo, b)), cat(lo, WCon{b, Word.zero(24n)}), num.is(lo, b)) : {U32.and(_, 127) == U32.from_nat(N.to(7n, lo)) : U32}
  %from.low(lo) : {U32.and(cat(lo, WCon{b, Word.zero(24n)}), 127) == _ : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, W.cat(7n, 25n, lo, WCon{b, Word.zero(24n)}), W.cat(7n, 25n, W.ones(7n), Word.zero(25n))), W.cat(7n, 25n, lo, Word.zero(25n)), W.mask.low(7n, 25n, lo, WCon{b, Word.zero(24n)}))

# FACT: it is the last one when it is below 128
def num.last(+lo: Word(7n), b: Bool) -> {U32.is_lt(Num(Digit(lo, b)), 128) == Bool.not(b) : Bool}:
  match b:
    case False{}:
      %Equal.sym(U32, Num(Digit(lo, False{})), cat(lo, Word.zero(25n)), num.is(lo, False{})) : {U32.is_lt(_, 128) == True{} : Bool}
      %Equal.sym(Bool, U32.is_lt(cat(lo, Word.zero(25n)), 128), Nat.is_lt(U32.to_nat(cat(lo, Word.zero(25n))), 128n), Na.lt.to(cat(lo, Word.zero(25n)), 128)) : {_ == True{} : Bool}
      %Equal.sym(Nat, U32.to_nat(cat(lo, Word.zero(25n))), N.to(7n, lo), zero.right(25n, 7n, lo)) : {Nat.is_lt(_, 128n) == True{} : Bool}
      Am.to.lt(7n, lo)
    case True{}:
      %Equal.sym(U32, Num(Digit(lo, True{})), cat(lo, Mark()), num.is(lo, True{})) : {U32.is_lt(_, 128) == False{} : Bool}
      %Equal.sym(Bool, U32.is_lt(cat(lo, Mark()), 128), Nat.is_lt(U32.to_nat(cat(lo, Mark())), 128n), Na.lt.to(cat(lo, Mark()), 128)) : {_ == False{} : Bool}
      %Equal.sym(Nat, U32.to_nat(cat(lo, Mark())), Nat.add(128n, N.to(7n, lo)), to.cat(7n, 25n, lo, Mark())) : {Nat.is_lt(_, 128n) == False{} : Bool}
      K.lt.none(N.to(7n, lo))
