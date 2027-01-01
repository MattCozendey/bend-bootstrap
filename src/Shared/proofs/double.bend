# Facts about doubled numbers
# ===========================

import Base
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q
import ./nums.bend as Nu

def double.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => 2n+n, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), double.add(p, b))

def times2.le(k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Q.times2(k, a), Q.times2(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      times2.le(p, Nat.double(a), Nat.double(b), (%Equal.sym(Cmp, Nat.cmp(Nat.double(a), Nat.double(b)), Nat.cmp(a, b), Q.cmp.even(a, b)) : {Cmp.is_le(_) == True{} : Bool}; h : {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}))

def fits.times2(k: Nat, +w: Nat, +n: Nat, +h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      %K.add.succ(p, w) : {N.fits(_, Q.times2(p, Nat.double(n))) == True{} : Bool}
      fits.times2(p, 1n+w, Nat.double(n), Q.fits.double(n, w, h))

def mul.double(p: Nat, +x: Nat) -> {Nat.mul(p, Nat.double(x)) == Nat.double(Nat.mul(p, x)) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n++q:
      %Equal.sym(Nat, Nat.double(Nat.add(x, Nat.mul(q, x))), Nat.add(Nat.double(x), Nat.double(Nat.mul(q, x))), double.add(x, Nat.mul(q, x))) : {Nat.add(Nat.double(x), Nat.mul(q, Nat.double(x))) == _ : Nat}
      Equal.cong(Nat, Nat, n => Nat.add(Nat.double(x), n), Nat.mul(q, Nat.double(x)), Nat.double(Nat.mul(q, x)), mul.double(q, x))

# the number of a word is a number
def fits.to(+w: Nat, +x: Word(w)) -> {N.fits(w, N.to(w, x)) == True{} : Bool}:
  N.eq.fits(w, N.to(w, x), Equal.cong(Word(w), Nat, y => N.to(w, y), N.from(w, N.to(w, x)), x, Q.inc.to(w, x)))

def fits.u32(u: U32) -> {N.fits(32n, U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      fits.to(32n, w)

# Bounds and halves
# -----------------

def fin.tf.lt(c: Cmp) -> {Cmp.is_lt(Word.cmp.fin(True{}, False{}, c)) == Cmp.is_lt(c) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def lt.unbit(b: Bool, +n: Nat, +k: Nat, h: {Nat.is_lt(Q.bit(b, n), Nat.double(k)) == True{} : Bool}) -> {Nat.is_lt(n, k) == True{} : Bool}:
  match b:
    case False{}:
      %Q.cmp.even(n, k) : {Cmp.is_lt(_) == True{} : Bool}
      h
    case True{}:
      %fin.tf.lt(Nat.cmp(n, k)) : {_ == True{} : Bool}
      %Q.cmp.more(n, k) : {Cmp.is_lt(_) == True{} : Bool}
      h

def u32.number(+n: Nat, h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {U32.to_nat(U32{N.from(Nu.n32(), n)}) == n : Nat}:
  N.fits.eq(Nu.n32(), n, h)
