import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/divide.bend as Dv
import ../operand.bend as O
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../../Shared/proofs/nums.bend as Nu

# Numbers in words of 32 bits
# ===========================

def Fits(+n: Nat) -> Data:
  {N.fits(Nu.n32(), n) == True{} : Bool}

def of(+x: U32) -> {x == Gr.U(U32.to_nat(x)) : U32}:
  Dv.U32.nat(x)

def to(+a: Nat, h: Fits(a)) -> {U32.to_nat(Gr.U(a)) == a : Nat}:
  N.fits.eq(Nu.n32(), a, h)

def to.fits(x: U32) -> Fits(U32.to_nat(x)):
  D.fits.u32(x)

# n has k bits, so 32
def small(+k: Nat, +n: Nat, l: Li.Le(k, Nu.n32()), h: {N.fits(k, n) == True{} : Bool}) -> Fits(n):
  %K.le.sub(k, Nu.n32(), l) : {N.fits(_, n) == True{} : Bool}
  N.fits.more(k, Nat.sub(Nu.n32(), k), n, h)

# Order
# -----

def cmp(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.cmp(Gr.U(a), Gr.U(b)) == Nat.cmp(a, b) : Cmp}:
  Q.cmp(Nu.n32(), a, b, ha, hb)

def lt(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.is_lt(Gr.U(a), Gr.U(b)) == Nat.is_lt(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), cmp(a, b, ha, hb))

def ge(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.is_ge(Gr.U(a), Gr.U(b)) == Nat.is_ge(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), cmp(a, b, ha, hb))

def eq(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.is_eq(Gr.U(a), Gr.U(b)) == Nat.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(Gr.U(a), Gr.U(b)), Nat.cmp(a, b), cmp(a, b, ha, hb))

def lt.yes(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: Li.Le(1n+a, b)) -> {U32.is_lt(Gr.U(a), Gr.U(b)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), Nat.is_lt(a, b), True{}, lt(a, b, ha, hb), K.le.lt(a, b, h))

def lt.no(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: Li.Le(b, a)) -> {U32.is_lt(Gr.U(a), Gr.U(b)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_lt(Gr.U(a), Gr.U(b)), Nat.is_lt(a, b), False{}, lt(a, b, ha, hb), Q.nle(b, a, h))

def nat.ge(a: Nat, b: Nat, h: Li.Le(b, a)) -> {Nat.is_ge(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.ff({False{} == True{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.ge(p, q, h)

def ge.yes(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: Li.Le(b, a)) -> {U32.is_ge(Gr.U(a), Gr.U(b)) == True{} : Bool}:
  Equal.trans(Bool, U32.is_ge(Gr.U(a), Gr.U(b)), Nat.is_ge(a, b), True{}, ge(a, b, ha, hb), nat.ge(a, b, h))

def ge.no(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: Li.Le(1n+a, b)) -> {U32.is_ge(Gr.U(a), Gr.U(b)) == False{} : Bool}:
  Equal.trans(Bool, U32.is_ge(Gr.U(a), Gr.U(b)), Nat.is_ge(a, b), False{}, ge(a, b, ha, hb), Q.nge(a, b, K.le.lt(a, b, h)))

# Shifts
# ------

def left(+k: Nat, +a: Nat) -> {O.Left(Gr.U(a), k) == Gr.U(Q.times2(k, a)) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Sd.Word.shl_by(Nu.n32(), k, N.from(Nu.n32(), a)), N.from(Nu.n32(), Q.times2(k, a)), Q.shl(k, Nu.n32(), a))

def right(+k: Nat, +a: Nat, +h: Fits(a)) -> {O.Right(Gr.U(a), k) == Gr.U(Q.halved(k, a)) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Sd.Word.shr_by(Nu.n32(), k, N.from(Nu.n32(), a)), N.from(Nu.n32(), Q.halved(k, a)), Q.shr(k, a, Nu.n31(), h))
