# selection: the numbers of a function of trees
# =============================================
#
# The runtime counts elements in U32s. Each operation and each test on them does what Flow does
# with a Nat.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../impl.bend as Sl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./walk_val.bend as W
import ./tree_spec.bend as Ts
import ../../../Shared/proofs/u32.bend as U321

# the word of the number n
def Wn(+n: Nat) -> Nt.Wd:
  Ts.Wu(U.U(n))

def Lt(+i: Nat, +n: Nat) -> Data:
  W.T(Nat.is_lt(i, n))

# Tests
# -----

def is_eq.cmp(a: Nat, b: Nat) -> {Cmp.is_eq(Nat.cmp(a, b)) == Nat.is_eq(a, b) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      is_eq.cmp(p, q)

def u.eq(+a: Nat, +b: Nat, +fa: W.Fits(a), +fb: W.Fits(b)) -> {U32.is_eq(U.U(a), U.U(b)) == Nat.is_eq(a, b) : Bool}:
  Equal.trans(Bool, U32.is_eq(U.U(a), U.U(b)), Cmp.is_eq(Nat.cmp(a, b)), Nat.is_eq(a, b), Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(U.U(a), U.U(b)), Nat.cmp(a, b), U.cmp(a, b, fa, fb)), is_eq.cmp(a, b))

def word.eq(u: U32, c: U32) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Ts.Wu(u), Ts.Wu(c)) == Some{U32.is_eq(u, c)} : Maybe<&2, Bool>}:
  match u c:
    case U32{_} U32{_}:
      {==}

def word.lt(u: U32, c: U32) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Ts.Wu(u), Ts.Wu(c)) == Some{U32.is_lt(u, c)} : Maybe<&2, Bool>}:
  match u c:
    case U32{_} U32{_}:
      {==}

def test.eq(+a: Nat, +b: Nat, +fa: W.Fits(a), +fb: W.Fits(b)) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Wn(a), Wn(b)) == Some{Nat.is_eq(a, b)} : Maybe<&2, Bool>}:
  %u.eq(a, b, fa, fb) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.eq{}}, Wn(a), Wn(b)) == Some{_} : Maybe<&2, Bool>}
  word.eq(U.U(a), U.U(b))

def test.lt(+a: Nat, +b: Nat, +fa: W.Fits(a), +fb: W.Fits(b)) -> {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Wn(a), Wn(b)) == Some{Nat.is_lt(a, b)} : Maybe<&2, Bool>}:
  %U321.lt.nat(a, b, fa, fb) : {Nt.Test.run(Nt.Test.rel{Nt.Rel.lt{}}, Wn(a), Wn(b)) == Some{_} : Maybe<&2, Bool>}
  word.lt(U.U(a), U.U(b))

# Operations
# ----------

def word.shr(u: U32, +y: U32) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Ts.Wu(u), Ts.Wu(y)) == Some{Ts.Wu(U32.shr(u))} : Maybe<&2, Nt.Wd>}:
  match u y:
    case U32{_} U32{_}:
      {==}

def word.shl(u: U32, y: U32) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shl{}}, Ts.Wu(u), Ts.Wu(y)) == Some{Ts.Wu(U32.shl(u))} : Maybe<&2, Nt.Wd>}:
  match u y:
    case U32{_} U32{_}:
      {==}

def word.sub(u: U32, y: U32) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_sub{}}, Ts.Wu(u), Ts.Wu(y)) == Some{Ts.Wu(U32.sub(u, y))} : Maybe<&2, Nt.Wd>}:
  match u y:
    case U32{_} U32{_}:
      {==}

def half.same(n: Nat) -> {Q.half(n) == Nt.Nat.half(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+m):
      Equal.cong(Nat, Nat, x => 1n+x, Q.half(m), Nt.Nat.half(m), half.same(m))

def op.shr(+n: Nat, +f: W.Fits(n)) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Wn(n), Wn(n)) == Some{Wn(Nt.Nat.half(n))} : Maybe<&2, Nt.Wd>}:
  %half.same(n) : {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Wn(n), Wn(n)) == Some{Wn(_)} : Maybe<&2, Nt.Wd>}
  %U321.shr.half(n, f) : {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shr{}}, Wn(n), Wn(n)) == Some{Ts.Wu(_)} : Maybe<&2, Nt.Wd>}
  word.shr(U.U(n), U.U(n))

def u.shl(+h: Nat) -> {U32.shl(U.U(h)) == U.U(Nat.double(h)) : U32}:
  Q.u32.shl(1n, h)

def op.shl(+h: Nat) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shl{}}, Wn(h), Wn(h)) == Some{Wn(Nat.double(h))} : Maybe<&2, Nt.Wd>}:
  %u.shl(h) : {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_shl{}}, Wn(h), Wn(h)) == Some{Ts.Wu(_)} : Maybe<&2, Nt.Wd>}
  word.shl(U.U(h), U.U(h))

def op.sub(+i: Nat, +h: Nat, +le: W.T(Nat.is_le(h, i))) -> {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_sub{}}, Wn(i), Wn(h)) == Some{Wn(Nat.sub(i, h))} : Maybe<&2, Nt.Wd>}:
  %U.sub(i, h, le) : {Nt.Op.run(Nt.Op.prim{Nt.Prim.u32_sub{}}, Wn(i), Wn(h)) == Some{Ts.Wu(_)} : Maybe<&2, Nt.Wd>}
  word.sub(U.U(i), U.U(h))

# Halves
# ------

def double.half(n: Nat) -> {Nat.is_le(Nat.double(Nt.Nat.half(n)), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+m):
      double.half(m)

def half.le(+n: Nat) -> {Nat.is_le(Nt.Nat.half(n), n) == True{} : Bool}:
  %half.same(n) : {Nat.is_le(_, n) == True{} : Bool}
  Q.half.le(n)

def fits.half(+n: Nat, +f: W.Fits(n)) -> W.Fits(Nt.Nat.half(n)):
  N.fits.le(32n, Nt.Nat.half(n), n, half.le(n), f)

def fits.twice(+n: Nat, +f: W.Fits(n)) -> W.Fits(Nat.double(Nt.Nat.half(n))):
  N.fits.le(32n, Nat.double(Nt.Nat.half(n)), n, double.half(n), f)

def fits.lt(+i: Nat, +n: Nat, +lt: Lt(i, n), +f: W.Fits(n)) -> W.Fits(i):
  N.fits.le(32n, i, n, K.lt.weak(i, n, lt), f)

def sub.le(i: Nat, h: Nat) -> {Nat.is_le(Nat.sub(i, h), i) == True{} : Bool}:
  match i h:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.le.refl(1n+p)
    case 1n+(+p) 1n+(+q):
      K.le.succ(Nat.sub(p, q), p, sub.le(p, q))

def fits.sub(+i: Nat, +h: Nat, +f: W.Fits(i)) -> W.Fits(Nat.sub(i, h)):
  N.fits.le(32n, Nat.sub(i, h), i, sub.le(i, h), f)

# Powers of 2
# -----------

def Shl(k: Nat) -> U32:
  match k:
    case 0n:
      1
    case 1n+p:
      U32.shl(Shl(p))

def size.shl(k: Nat) -> {U.U(W.Size(k)) == Shl(k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      %size.shl(p) : {U.U(W.Size(1n+p)) == U32.shl(_) : U32}
      Equal.sym(U32, U32.shl(U.U(W.Size(p))), U.U(W.Size(1n+p)), u.shl(W.Size(p)))

def size.top(+k: Nat, +e: {k == 31n : Nat}) -> {U.U(W.Size(k)) == 2147483648 : U32}:
  Equal.trans(U32, U.U(W.Size(k)), Shl(k), 2147483648, size.shl(k), (%Equal.sym(Nat, k, 31n, e) : {Shl(_) == 2147483648 : U32}; {==}))

def fits.double(+w: Nat, +n: Nat, +f: {N.fits(w, n) == True{} : Bool}) -> {N.fits(1n+w, Nat.double(n)) == True{} : Bool}:
  N.eq.fits(1n+w, Nat.double(n), (%Equal.sym(Word(1n+w), N.from(1n+w, Nat.double(n)), WCon{False{}, N.from(w, n)}, Q.from.double(n, w)) : {N.to(1n+w, _) == Nat.double(n) : Nat};
    Equal.cong(Nat, Nat, x => Nat.double(x), N.to(w, N.from(w, n)), n, N.fits.eq(w, n, f))))

def fits.size(k: Nat) -> {N.fits(1n+k, W.Size(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      fits.double(1n+p, W.Size(p), fits.size(p))

def fits.pow(+k: Nat, +le: Gc.Le(k, 31n)) -> W.Fits(W.Size(k)):
  %K.le.sub(k, 31n, le) : {N.fits(1n+_, W.Size(k)) == True{} : Bool}
  N.fits.more(1n+k, Nat.sub(31n, k), W.Size(k), fits.size(k))

def double.up(n: Nat) -> {Nat.is_le(n, Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.succ(p, Nat.double(p), double.up(p))

def size.some(k: Nat) -> {Nat.is_le(1n, W.Size(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      K.le.trans(1n, W.Size(p), W.Size(1n+p), size.some(p), double.up(W.Size(p)))

def double.more(n: Nat, some: {Nat.is_le(1n, n) == True{} : Bool}) -> {Nat.is_lt(n, Nat.double(n)) == True{} : Bool}:
  match n some:
    case 1n+(+p) _:
      K.le.lt(p, 1n+Nat.double(p), K.le.both(p, Nat.double(p), double.up(p)))
    case 0n no:
      K.ff({Nat.is_lt(0n, 0n) == True{} : Bool}, no)

def size.up(+k: Nat, p: Nat) -> {Nat.is_lt(W.Size(k), W.Size(1n+Nat.add(p, k))) == True{} : Bool}:
  match p:
    case 0n:
      double.more(W.Size(k), size.some(k))
    case 1n+(+q):
      K.lt.le.lt(W.Size(k), W.Size(1n+Nat.add(q, k)), W.Size(2n+Nat.add(q, k)), size.up(k, q), double.up(W.Size(1n+Nat.add(q, k))))
