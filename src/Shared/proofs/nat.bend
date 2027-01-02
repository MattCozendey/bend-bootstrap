# Link: numbers
# =============

import Base
import ./kit.bend as K
import ./num.bend as N
import ./numop.bend as Q
import ./u32.bend as U321
import ./split.bend as By
import ./double.bend as Dou

def cmp.add(z: Nat, -a: Nat, -b: Nat) -> {Nat.cmp(Nat.add(z, a), Nat.add(z, b)) == Nat.cmp(a, b) : Cmp}:
  match z:
    case 0n:
      {==}
    case 1n+y:
      cmp.add(y, a, b)

# a and b, both past z, compare as what is past z
def cmp.sub(+z: Nat, +a: Nat, +b: Nat, ha: K.Yes(Nat.is_le(z, a)), hb: K.Yes(Nat.is_le(z, b))) -> {Nat.cmp(Nat.sub(a, z), Nat.sub(b, z)) == Nat.cmp(a, b) : Cmp}:
  -t1 = Nat.cmp(Nat.sub(a, z), Nat.sub(b, z))
  %K.le.sub(z, a, ha) : {t1 == Nat.cmp(_, b) : Cmp}
  %K.le.sub(z, b, hb) : {t1 == Nat.cmp(Nat.add(z, Nat.sub(a, z)), _) : Cmp}
  Equal.sym(Cmp, Nat.cmp(Nat.add(z, Nat.sub(a, z)), Nat.add(z, Nat.sub(b, z))), t1, cmp.add(z, Nat.sub(a, z), Nat.sub(b, z)))

# The smaller of two
# ------------------

def min.zero(a: Nat) -> {Nat.min(a, 0n) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

# the first z of the first z + w
def min.min(z: Nat, a: Nat, +w: Nat) -> {Nat.min(Nat.min(a, Nat.add(z, w)), z) == Nat.min(a, z) : Nat}:
  match z a:
    case 0n +b:
      %Equal.sym(Nat, Nat.min(b, 0n), 0n, min.zero(b)) : {Nat.min(Nat.min(b, w), 0n) == _ : Nat}
      min.zero(Nat.min(b, w))
    case 1n+y 0n:
      {==}
    case 1n+y 1n+b:
      %min.min(y, b, w) : {1n+Nat.min(Nat.min(b, Nat.add(y, w)), y) == 1n+_ : Nat}
      {==}

# the rest of them
def min.sub(z: Nat, a: Nat, +w: Nat) -> {Nat.sub(Nat.min(a, Nat.add(z, w)), z) == Nat.min(Nat.sub(a, z), w) : Nat}:
  match z a:
    case 0n +b:
      %Equal.sym(Nat, Nat.sub(b, 0n), b, K.sub.zero(b)) : {Nat.sub(Nat.min(b, w), 0n) == Nat.min(_, w) : Nat}
      K.sub.zero(Nat.min(b, w))
    case 1n+y 0n:
      {==}
    case 1n+y 1n+b:
      min.sub(y, b, w)

def min.down(+z: Nat, +w: Nat, +a: Nat, +b: Nat, h: {Nat.min(a, Nat.add(z, w)) == Nat.min(b, Nat.add(z, w)) : Nat}) -> {Nat.min(a, z) == Nat.min(b, z) : Nat}:
  %min.min(z, a, w) : {_ == Nat.min(b, z) : Nat}
  %min.min(z, b, w) : {Nat.min(Nat.min(a, Nat.add(z, w)), z) == _ : Nat}
  %h : {Nat.min(Nat.min(a, Nat.add(z, w)), z) == Nat.min(_, z) : Nat}
  {==}

# Words as numbers
# ----------------

def cmp.to(a: U32, b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{v} U32{w}:
      Q.cmp.to(32n, v, w)

def lt.to(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  %cmp.to(a, b) : {Cmp.is_lt(U32.cmp(a, b)) == Cmp.is_lt(_) : Bool}
  {==}

def le.to(+a: U32, +b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  %cmp.to(a, b) : {Cmp.is_le(U32.cmp(a, b)) == Cmp.is_le(_) : Bool}
  {==}

def eq.to(+a: U32, +b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  %cmp.to(a, b) : {Cmp.is_eq(U32.cmp(a, b)) == Cmp.is_eq(_) : Bool}
  {==}

# the number after a, which is less than some other one
def inc.to(+a: U32, +b: U32, h: K.Yes(U32.is_lt(a, b))) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  +n = U32.to_nat(a)
  %U321.back(a) : {U32.to_nat(U32.inc(_)) == 1n+U32.to_nat(a) : Nat}
  U321.to.from(1n+n, N.fits.le(32n, 1n+n, U32.to_nat(b), K.lt.le(n, U32.to_nat(b), (%lt.to(a, b) : K.Yes(_); h)), Dou.fits.u32(b)))

def inc.le(+a: U32, +b: U32, +h: K.Yes(U32.is_lt(a, b))) -> K.Yes(U32.is_le(U32.inc(a), b)):
  %Equal.sym(Bool, U32.is_le(U32.inc(a), b), Nat.is_le(U32.to_nat(U32.inc(a)), U32.to_nat(b)), le.to(U32.inc(a), b)) : K.Yes(_)
  %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), inc.to(a, b, h)) : K.Yes(Nat.is_le(_, U32.to_nat(b)))
  K.lt.le(U32.to_nat(a), U32.to_nat(b), (%lt.to(a, b) : K.Yes(_); h))

def succ.not(n: Nat) -> K.No(Nat.is_le(1n+n, n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      succ.not(p)

def low.le(u: Nat, +w: Nat) -> K.Yes(Nat.is_le(N.to(w, N.from(w, u)), u)):
  match u:
    case 0n:
      %Equal.sym(Nat, N.to(w, Word.zero(w)), 0n, N.to.zero(w)) : K.Yes(Nat.is_le(_, 0n))
      {==}
    case 1n++p:
      %Equal.sym(Nat, N.to(w, Word.inc(w, N.from(w, p))), N.bump(N.full(w, N.from(w, p)), N.to(w, N.from(w, p))), N.inc.nat(w, N.from(w, p))) : K.Yes(Nat.is_le(_, 1n+p))
      By.bool(N.full(w, N.from(w, p)), b => K.Yes(Nat.is_le(N.bump(b, N.to(w, N.from(w, p))), 1n+p)), {==}, low.le(p, w))

# 32 bits of u are no more than u
def bits.le(+u: Nat) -> K.Yes(Nat.is_le(U32.to_nat(U32.from_nat(u)), u)):
  %Equal.sym(U32, U32.from_nat(u), U32{N.from(32n, u)}, N.u32.from(u)) : K.Yes(Nat.is_le(U32.to_nat(_), u))
  low.le(u, 32n)
