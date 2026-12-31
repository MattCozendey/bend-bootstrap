# roles: the number that the bytes of a field say
# ===============================================
#
# The reader has s, and c for each unit of the number x that is left: so it gives s + x * c, in 32 bits.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as S
import ../../../../Shared/proofs/divide.bend as Dv
import ./field_num.bend as D

# the number n in 32 bits
def W32(n: Nat) -> Word(32n):
  N.from(32n, n)

def U(n: Nat) -> U32:
  U32{W32(n)}

def u.cong(+a: Nat, +b: Nat, h: {a == b : Nat}) -> {U(a) == U(b) : U32}:
  Equal.cong(Nat, U32, n => U(n), a, b, h)

def u.to(+x: U32) -> {U(U32.to_nat(x)) == x : U32}:
  Equal.trans(U32, U(U32.to_nat(x)), U32.from_nat(U32.to_nat(x)), x, Equal.sym(U32, U32.from_nat(U32.to_nat(x)), U(U32.to_nat(x)), N.u32.from(U32.to_nat(x))), Na.from.to(x))

def add(+a: Nat, +b: Nat) -> {U32.add(U(a), U(b)) == U(Nat.add(a, b)) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, W32(a), W32(b)), W32(Nat.add(a, b)), N.add(a, b, 32n))

def mul(+a: Nat, +b: Nat, h: {N.fits(32n, a) == True{} : Bool}) -> {U32.mul(U(a), U(b)) == U(Nat.mul(a, b)) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, W32(a), W32(b)), W32(Nat.mul(a, b)), S.mul(32n, a, b, h))

# the unit of the next digit
def mul.next(+c: Nat) -> {U32.mul(U(c), 128) == U(Nat.mul(128n, c)) : U32}:
  +t = U32.to_nat(U(c))
  +back = u.to(U(c))
  %back : {U32.mul(_, 128) == U(Nat.mul(128n, c)) : U32}
  %Equal.sym(U32, U32.mul(U(t), U(128n)), U(Nat.mul(t, 128n)), mul(t, 128n, Na.to.fits(U(c)))) : {_ == U(Nat.mul(128n, c)) : U32}
  %Li.mul.flip(128n, t) : {U(_) == U(Nat.mul(128n, c)) : U32}
  %mul(128n, t, {==}) : {_ == U(Nat.mul(128n, c)) : U32}
  %Equal.sym(U32, U(t), U(c), back) : {U32.mul(U(128n), _) == U(Nat.mul(128n, c)) : U32}
  mul(128n, c, {==})

# The digit
# ---------

def low.fits(+x: U32) -> {N.fits(32n, D.Low(x)) == True{} : Bool}:
  N.fits.le(32n, D.Low(x), 127n, D.low.le(D.Lo(x)), {==})

# the number after the byte with the digit of x
def Value(+s: Nat, +c: Nat, +x: U32, +b: Bool) -> U32:
  U32.add(U(s), U32.mul(U32.and(D.Num(D.Digit(D.Lo(x), b)), 127), U(c)))

def value.is(+s: Nat, +c: Nat, +x: U32, +b: Bool) -> {Value(s, c, x, b) == U(Nat.add(s, Nat.mul(D.Low(x), c))) : U32}:
  %Equal.sym(U32, U32.and(D.Num(D.Digit(D.Lo(x), b)), 127), U(D.Low(x)), Equal.trans(U32, U32.and(D.Num(D.Digit(D.Lo(x), b)), 127), U32.from_nat(D.Low(x)), U(D.Low(x)), D.num.low(D.Lo(x), b), N.u32.from(D.Low(x)))) :
    {U32.add(U(s), U32.mul(_, U(c))) == U(Nat.add(s, Nat.mul(D.Low(x), c))) : U32}
  %Equal.sym(U32, U32.mul(U(D.Low(x)), U(c)), U(Nat.mul(D.Low(x), c)), mul(D.Low(x), c, low.fits(x))) : {U32.add(U(s), _) == U(Nat.add(s, Nat.mul(D.Low(x), c))) : U32}
  add(s, Nat.mul(D.Low(x), c))

# the bytes of the digits
def digit.last(+x: U32, h: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> K.P2({D.Low(x) == U32.to_nat(x) : Nat}, {D.Byte(x) == D.Digit(D.Lo(x), False{}) : Word(8n)}):
  +n = U32.to_nat(x)
  +lo = D.Lo(x)
  +low = {(%Equal.sym(Nat, D.Low(x), Nat.mod(n, 128n), Equal.sym(Nat, Nat.mod(n, 128n), D.Low(x), D.digit(x))) : {_ == n : Nat};
    K.p2.snd({Nat.div(n, 128n) == 0n : Nat}, {Nat.mod(n, 128n) == n : Nat}, Dv.divmod.of(n, 0n, 127n, n, ({==}, K.lt.le(n, 128n, h))))) : {D.Low(x) == n : Nat}}
  +to = {D.to.cat(7n, 1n, lo, WCon{False{}, WNil{}}) : {N.to(8n, D.Digit(lo, False{})) == D.Low(x) : Nat}}
  (low, (%Equal.sym(Word(8n), D.Byte(x), N.from(8n, n), D.byte.last(x)) : {_ == D.Digit(lo, False{}) : Word(8n)};
    %low : {N.from(8n, _) == D.Digit(lo, False{}) : Word(8n)};
    %to : {N.from(8n, _) == D.Digit(lo, False{}) : Word(8n)};
    Q.inc.to(8n, D.Digit(lo, False{}))))

# What is left
# ------------

def value.last(+s: Nat, +c: Nat, +x: U32, h: {Nat.is_lt(U32.to_nat(x), 128n) == True{} : Bool}) -> {Value(s, c, x, False{}) == U(Nat.add(s, Nat.mul(U32.to_nat(x), c))) : U32}:
  %K.p2.fst({D.Low(x) == U32.to_nat(x) : Nat}, {D.Byte(x) == D.Digit(D.Lo(x), False{}) : Word(8n)}, digit.last(x, h)) : {Value(s, c, x, False{}) == U(Nat.add(s, Nat.mul(_, c))) : U32}
  value.is(s, c, x, False{})

def next.nat(+s: Nat, +c: Nat, +q: Nat, +l: Nat, +n: Nat, e: {n == Nat.add(Nat.mul(q, 128n), l) : Nat}) ->
  {Nat.add(Nat.add(s, Nat.mul(l, c)), Nat.mul(q, Nat.mul(128n, c))) == Nat.add(s, Nat.mul(n, c)) : Nat}:
  +z = Nat.mul(Nat.mul(q, 128n), c)
  +y = Nat.mul(l, c)
  %Equal.sym(Nat, n, Nat.add(Nat.mul(q, 128n), l), e) : {Nat.add(Nat.add(s, y), Nat.mul(q, Nat.mul(128n, c))) == Nat.add(s, Nat.mul(_, c)) : Nat}
  %Equal.sym(Nat, Nat.mul(Nat.add(Nat.mul(q, 128n), l), c), Nat.add(z, y), Li.mul.add.l(Nat.mul(q, 128n), l, c)) : {Nat.add(Nat.add(s, y), Nat.mul(q, Nat.mul(128n, c))) == Nat.add(s, _) : Nat}
  %Equal.sym(Nat, Nat.mul(q, Nat.mul(128n, c)), z, Li.mul.mul(q, 128n, c)) : {Nat.add(Nat.add(s, y), _) == Nat.add(s, Nat.add(z, y)) : Nat}
  %K.add.comm(y, z) : {Nat.add(Nat.add(s, y), z) == Nat.add(s, _) : Nat}
  K.add.assoc(s, y, z)

# the number of the next bytes, with the next sum and unit
def next.is(+s: Nat, +c: Nat, +x: U32) -> {U(Nat.add(Nat.add(s, Nat.mul(D.Low(x), c)), Nat.mul(U32.to_nat(U32.shrn(x, 7n)), Nat.mul(128n, c)))) == U(Nat.add(s, Nat.mul(U32.to_nat(x), c))) : U32}:
  +n = U32.to_nat(x)
  %Equal.sym(Nat, U32.to_nat(U32.shrn(x, 7n)), D.Rest(x), Equal.trans(Nat, U32.to_nat(U32.shrn(x, 7n)), Nat.div(n, 128n), D.Rest(x), D.shifted(x), D.quotient(x))) :
    {U(Nat.add(Nat.add(s, Nat.mul(D.Low(x), c)), Nat.mul(_, Nat.mul(128n, c)))) == U(Nat.add(s, Nat.mul(n, c))) : U32}
  u.cong(Nat.add(Nat.add(s, Nat.mul(D.Low(x), c)), Nat.mul(D.Rest(x), Nat.mul(128n, c))), Nat.add(s, Nat.mul(n, c)),
    next.nat(s, c, D.Rest(x), D.Low(x), n, K.p2.fst({n == Nat.add(Nat.mul(D.Rest(x), 128n), D.Low(x)) : Nat}, {Nat.is_le(D.Low(x), 127n) == True{} : Bool}, D.parts(x))))
