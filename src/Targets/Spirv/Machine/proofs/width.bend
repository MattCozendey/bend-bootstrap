import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/bits.bend as B

# The greatest power of two that is at most a number
# ==================================================

# k: how many bits the number v has
def Has(k: Nat, +v: Nat) -> Data:
  match k:
    case 0n:
      {v == 0n : Nat}
    case 1n+j:
      Li.Le(Nat.pow(2n, j), v)

def Bit(b: Bool, v: Nat) -> Nat:
  match b:
    case False{}:
      Nat.double(v)
    case True{}:
      1n+Nat.double(v)

def double.le(a: Nat, b: Nat, h: Li.Le(a, b)) -> Li.Le(Nat.add(a, Nat.add(a, 0n)), Nat.double(b)):
  match a b:
    case 0n +b0:
      K.le.of_zero(Nat.double(b0))
    case 1n+p 0n:
      K.ff(Li.Le(Nat.add(1n+p, Nat.add(1n+p, 0n)), 0n), h)
    case 1n++p 1n++q:
      %Equal.sym(Nat, Nat.add(p, 1n+Nat.add(p, 0n)), 1n+Nat.add(p, Nat.add(p, 0n)), K.add.succ(p, Nat.add(p, 0n))) : Li.Le(1n+_, 2n+Nat.double(q))
      double.le(p, q, h)

def bit(k: Nat, b: Bool, +v: Nat, h: Has(k, v)) -> Has(B.Len.if(k, b), Bit(b, v)):
  match k b:
    case 0n False{}:
      Equal.cong(Nat, Nat, x => Nat.double(x), v, 0n, h)
    case 0n True{}:
      K.le.of_zero(Nat.double(v))
    case 1n++j False{}:
      double.le(Nat.pow(2n, j), v, h)
    case 1n++j True{}:
      K.le.succ(Nat.mul(2n, Nat.pow(2n, j)), Nat.double(v), double.le(Nat.pow(2n, j), v, h))

def has(n: Nat, w: Word(n)) -> Has(B.Len(n, w), Word.to_nat(n, w)):
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      bit(B.Len(p, t), False{}, Word.to_nat(p, t), has(p, t))
    case 1n+(+p) WCon{True{}, +t}:
      bit(B.Len(p, t), True{}, Word.to_nat(p, t), has(p, t))

def under(k: Nat, +v: Nat, +o: Li.Le(1n, v), h: Has(k, v)) -> Li.Le(Nat.pow(2n, B.pred(k)), v):
  match k:
    case 0n:
      o
    case 1n+_:
      h

def pow.of(u: U32, +o: Li.Le(1n, U32.to_nat(u))) -> Li.Le(Nat.pow(2n, B.pred(B.Le32(u))), U32.to_nat(u)):
  match u:
    case U32{+w}:
      under(B.Len(Nu.n32(), w), Word.to_nat(Nu.n32(), w), o, has(Nu.n32(), w))

# LEMMA
def pow(+u: U32, +o: Li.Le(1n, U32.to_nat(u))) -> Li.Le(Nat.pow(2n, U32.log2(u)), U32.to_nat(u)):
  %Equal.sym(Nat, U32.log2(u), B.pred(B.Le32(u)), B.log2.is(u)) : Li.Le(Nat.pow(2n, _), U32.to_nat(u))
  pow.of(u, o)

def one(k: Nat) -> Li.Le(1n, Nat.pow(2n, k)):
  match k:
    case 0n:
      {==}
    case 1n++p:
      K.le.trans(1n, Nat.pow(2n, p), Nat.add(Nat.pow(2n, p), Nat.add(Nat.pow(2n, p), 0n)), one(p), K.le.add(Nat.pow(2n, p), Nat.add(Nat.pow(2n, p), 0n)))
