import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../operand.bend as O
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr

# Numbers in words of 32 bits
# ===========================

def Fits(+n: Nat) -> Data:
  K.Yes(N.fits(32n, n))

def to(+a: Nat, h: Fits(a)) -> {U32.to_nat(Gr.U(a)) == a : Nat}:
  N.fits.eq(32n, a, h)

# n has k bits, so 32
def small(+k: Nat, +n: Nat, l: L.Le(k, 32n), h: K.Yes(N.fits(k, n))) -> Fits(n):
  %K.le.sub(k, 32n, l) : K.Yes(N.fits(_, n))
  N.fits.more(k, Nat.sub(32n, k), n, h)

# Order
# -----

def cmp(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.cmp(Gr.U(a), Gr.U(b)) == Nat.cmp(a, b) : Cmp}:
  Q.cmp(32n, a, b, ha, hb)

def lt(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.is_lt(Gr.U(a), Gr.U(b)) == Nat.is_lt(a, b) : Bool}:
  %cmp(a, b, ha, hb) : {Cmp.is_lt(U32.cmp(Gr.U(a), Gr.U(b))) == Cmp.is_lt(_) : Bool}
  {==}

def ge(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.is_ge(Gr.U(a), Gr.U(b)) == Nat.is_ge(a, b) : Bool}:
  %cmp(a, b, ha, hb) : {Cmp.is_ge(U32.cmp(Gr.U(a), Gr.U(b))) == Cmp.is_ge(_) : Bool}
  {==}

def eq(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b)) -> {U32.is_eq(Gr.U(a), Gr.U(b)) == Nat.is_eq(a, b) : Bool}:
  %cmp(a, b, ha, hb) : {Cmp.is_eq(U32.cmp(Gr.U(a), Gr.U(b))) == Cmp.is_eq(_) : Bool}
  {==}

def lt.yes(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: L.Le(1n+a, b)) -> K.Yes(U32.is_lt(Gr.U(a), Gr.U(b))):
  %K.le.lt(a, b, h) : {U32.is_lt(Gr.U(a), Gr.U(b)) == _ : Bool}
  lt(a, b, ha, hb)

def lt.no(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: L.Le(b, a)) -> K.No(U32.is_lt(Gr.U(a), Gr.U(b))):
  %K.nlt(a, b, h) : {U32.is_lt(Gr.U(a), Gr.U(b)) == _ : Bool}
  lt(a, b, ha, hb)

def nat.ge(a: Nat, b: Nat, h: L.Le(b, a)) -> K.Yes(Nat.is_ge(a, b)):
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      K.ff(K.Yes(False{}), h)
    case 1n+p 1n+q:
      nat.ge(p, q, h)

def ge.yes(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: L.Le(b, a)) -> K.Yes(U32.is_ge(Gr.U(a), Gr.U(b))):
  %nat.ge(a, b, h) : {U32.is_ge(Gr.U(a), Gr.U(b)) == _ : Bool}
  ge(a, b, ha, hb)

def ge.no(+a: Nat, +b: Nat, ha: Fits(a), hb: Fits(b), h: L.Le(1n+a, b)) -> K.No(U32.is_ge(Gr.U(a), Gr.U(b))):
  %Q.nge(a, b, K.le.lt(a, b, h)) : {U32.is_ge(Gr.U(a), Gr.U(b)) == _ : Bool}
  ge(a, b, ha, hb)

# Shifts
# ------

def left(+k: Nat, +a: Nat) -> {O.Left(Gr.U(a), k) == Gr.U(Q.times2(k, a)) : U32}:
  %Q.shl(k, 32n, a) : {U32{Sd.Word.shl_by(32n, k, N.from(32n, a))} == U32{_} : U32}
  {==}

def right(+k: Nat, +a: Nat, +h: Fits(a)) -> {O.Right(Gr.U(a), k) == Gr.U(Q.halved(k, a)) : U32}:
  %Q.shr(k, a, 31n, h) : {U32{Sd.Word.shr_by(32n, k, N.from(32n, a))} == U32{_} : U32}
  {==}
