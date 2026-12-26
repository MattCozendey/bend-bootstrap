# Link: numbers
# =============

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/numop.bend as Q
import ../../shared/wasm/index.bend as Ix

def cmp.add(z: Nat, -a: Nat, -b: Nat) -> {Nat.cmp(Nat.add(z, a), Nat.add(z, b)) == Nat.cmp(a, b) : Cmp}:
  match z:
    case 0n:
      {==}
    case 1n+y:
      cmp.add(y, a, b)

# a and b, both past z, compare as what is past z
def cmp.sub(+z: Nat, +a: Nat, +b: Nat, ha: {Nat.is_le(z, a) == True{} : Bool}, hb: {Nat.is_le(z, b) == True{} : Bool}) -> {Nat.cmp(Nat.sub(a, z), Nat.sub(b, z)) == Nat.cmp(a, b) : Cmp}:
  %K.le.sub(z, a, ha) : {Nat.cmp(Nat.sub(a, z), Nat.sub(b, z)) == Nat.cmp(_, b) : Cmp}
  %K.le.sub(z, b, hb) : {Nat.cmp(Nat.sub(a, z), Nat.sub(b, z)) == Nat.cmp(Nat.add(z, Nat.sub(a, z)), _) : Cmp}
  Equal.sym(Cmp, Nat.cmp(Nat.add(z, Nat.sub(a, z)), Nat.add(z, Nat.sub(b, z))), Nat.cmp(Nat.sub(a, z), Nat.sub(b, z)), cmp.add(z, Nat.sub(a, z), Nat.sub(b, z)))

def sub.lt(+z: Nat, +a: Nat, +w: Nat, ha: {Nat.is_le(z, a) == True{} : Bool}, h: {Nat.is_lt(a, Nat.add(z, w)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(a, z), w) == True{} : Bool}:
  %cmp.add(z, Nat.sub(a, z), w) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(z, Nat.sub(a, z)), a, K.le.sub(z, a, ha)) : {Nat.is_lt(_, Nat.add(z, w)) == True{} : Bool}
  h

def sub.eq(+z: Nat, +a: Nat, +b: Nat, ha: {Nat.is_le(z, a) == True{} : Bool}, hb: {Nat.is_le(z, b) == True{} : Bool}) -> {Nat.is_eq(Nat.sub(a, z), Nat.sub(b, z)) == Nat.is_eq(a, b) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Nat.cmp(Nat.sub(a, z), Nat.sub(b, z)), Nat.cmp(a, b), cmp.sub(z, a, b, ha, hb))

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
      Equal.trans(Nat, Nat.min(Nat.min(b, w), 0n), 0n, Nat.min(b, 0n), min.zero(Nat.min(b, w)), Equal.sym(Nat, Nat.min(b, 0n), 0n, min.zero(b)))
    case 1n+y 0n:
      {==}
    case 1n+y 1n+b:
      Equal.cong(Nat, Nat, n => 1n+n, Nat.min(Nat.min(b, Nat.add(y, w)), y), Nat.min(b, y), min.min(y, b, w))

# the rest of them
def min.sub(z: Nat, a: Nat, +w: Nat) -> {Nat.sub(Nat.min(a, Nat.add(z, w)), z) == Nat.min(Nat.sub(a, z), w) : Nat}:
  match z a:
    case 0n +b:
      Equal.trans(Nat, Nat.sub(Nat.min(b, w), 0n), Nat.min(b, w), Nat.min(Nat.sub(b, 0n), w), K.sub.zero(Nat.min(b, w)), Equal.sym(Nat, Nat.min(Nat.sub(b, 0n), w), Nat.min(b, w), Equal.cong(Nat, Nat, n => Nat.min(n, w), Nat.sub(b, 0n), b, K.sub.zero(b))))
    case 1n+y 0n:
      {==}
    case 1n+y 1n+b:
      min.sub(y, b, w)

def min.down(+z: Nat, +w: Nat, +a: Nat, +b: Nat, h: {Nat.min(a, Nat.add(z, w)) == Nat.min(b, Nat.add(z, w)) : Nat}) -> {Nat.min(a, z) == Nat.min(b, z) : Nat}:
  %min.min(z, a, w) : {_ == Nat.min(b, z) : Nat}
  %min.min(z, b, w) : {Nat.min(Nat.min(a, Nat.add(z, w)), z) == _ : Nat}
  Equal.cong(Nat, Nat, n => Nat.min(n, z), Nat.min(a, Nat.add(z, w)), Nat.min(b, Nat.add(z, w)), h)

def min.rest(+z: Nat, +w: Nat, +a: Nat, +b: Nat, h: {Nat.min(a, Nat.add(z, w)) == Nat.min(b, Nat.add(z, w)) : Nat}) -> {Nat.min(Nat.sub(a, z), w) == Nat.min(Nat.sub(b, z), w) : Nat}:
  %min.sub(z, a, w) : {_ == Nat.min(Nat.sub(b, z), w) : Nat}
  %min.sub(z, b, w) : {Nat.sub(Nat.min(a, Nat.add(z, w)), z) == _ : Nat}
  Equal.cong(Nat, Nat, n => Nat.sub(n, z), Nat.min(a, Nat.add(z, w)), Nat.min(b, Nat.add(z, w)), h)

# Words as numbers
# ----------------

def to.fits(a: U32) -> {N.fits(32n, U32.to_nat(a)) == True{} : Bool}:
  match a:
    case U32{+w}:
      N.eq.fits(32n, N.to(32n, w), Equal.cong(Word(32n), Nat, v => N.to(32n, v), N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

def from.to(a: U32) -> {U32.from_nat(U32.to_nat(a)) == a : U32}:
  match a:
    case U32{+w}:
      Equal.trans(U32, U32.from_nat(N.to(32n, w)), U32{N.from(32n, N.to(32n, w))}, U32{w}, N.u32.from(N.to(32n, w)), Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

def cmp.to(a: U32, b: U32) -> {U32.cmp(a, b) == Nat.cmp(U32.to_nat(a), U32.to_nat(b)) : Cmp}:
  match a b:
    case U32{v} U32{w}:
      Q.cmp.to(32n, v, w)

def lt.to(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), cmp.to(a, b))

def le.to(+a: U32, +b: U32) -> {U32.is_le(a, b) == Nat.is_le(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_le(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), cmp.to(a, b))

def eq.to(+a: U32, +b: U32) -> {U32.is_eq(a, b) == Nat.is_eq(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), cmp.to(a, b))

# the number after a, which is less than some other one
def inc.to(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.to_nat(U32.inc(a)) == 1n+U32.to_nat(a) : Nat}:
  +n = U32.to_nat(a)
  %from.to(a) : {U32.to_nat(U32.inc(_)) == 1n+U32.to_nat(a) : Nat}
  Ix.to.from(1n+n, N.fits.le(32n, 1n+n, U32.to_nat(b), K.lt.le(n, U32.to_nat(b), (%lt.to(a, b) : {_ == True{} : Bool}; h)), to.fits(b)))

def inc.le(+a: U32, +b: U32, +h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(U32.inc(a), b) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_le(U32.inc(a), b), Nat.is_le(U32.to_nat(U32.inc(a)), U32.to_nat(b)), le.to(U32.inc(a), b)) : {_ == True{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), inc.to(a, b, h)) : {Nat.is_le(_, U32.to_nat(b)) == True{} : Bool}
  K.lt.le(U32.to_nat(a), U32.to_nat(b), (%lt.to(a, b) : {_ == True{} : Bool}; h))

def succ.not(n: Nat) -> {Nat.is_le(1n+n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      succ.not(p)

def inc.not(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.is_le(U32.inc(a), a) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_le(U32.inc(a), a), Nat.is_le(U32.to_nat(U32.inc(a)), U32.to_nat(a)), le.to(U32.inc(a), a)) : {_ == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(U32.inc(a)), 1n+U32.to_nat(a), inc.to(a, b, h)) : {Nat.is_le(_, U32.to_nat(a)) == False{} : Bool}
  succ.not(U32.to_nat(a))

# A number that is cut to a word
# ------------------------------

def bump.le(b: Bool, -a: Nat, -p: Nat, h: {Nat.is_le(a, p) == True{} : Bool}) -> {Nat.is_le(N.bump(b, a), 1n+p) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      h

def low.le(u: Nat, +w: Nat) -> {Nat.is_le(N.to(w, N.from(w, u)), u) == True{} : Bool}:
  match u:
    case 0n:
      %Equal.sym(Nat, N.to(w, Word.zero(w)), 0n, N.to.zero(w)) : {Nat.is_le(_, 0n) == True{} : Bool}
      {==}
    case 1n++p:
      %Equal.sym(Nat, N.to(w, Word.inc(w, N.from(w, p))), N.bump(N.full(w, N.from(w, p)), N.to(w, N.from(w, p))), N.inc.nat(w, N.from(w, p))) : {Nat.is_le(_, 1n+p) == True{} : Bool}
      bump.le(N.full(w, N.from(w, p)), N.to(w, N.from(w, p)), p, low.le(p, w))

# 32 bits of u are no more than u
def bits.le(+u: Nat) -> {Nat.is_le(U32.to_nat(U32.from_nat(u)), u) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(u), U32{N.from(32n, u)}, N.u32.from(u)) : {Nat.is_le(U32.to_nat(_), u) == True{} : Bool}
  low.le(u, 32n)
