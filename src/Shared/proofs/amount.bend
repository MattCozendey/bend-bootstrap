# Facts about Wasm: shifts by a number, and signs
# ===============================================
#
# A shift of 64 bits looks at the low 6 bits of the word that says by how much,
# one of 32 bits at the low 5. The sign of a number of 64 bits is that of its
# high half.

import Base
import ../shared.bend as Sd
import ../num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./shift.bend as Sh
import ./num.bend as N
import ./numop.bend as Q
import ./u32.bend as U321
import ./double.bend as Dou
import ./sums.bend as U
import ./split.bend as By
import ./lin.bend as Lin

# The amount
# ----------

# the low 6 bits
def Six(m: Nat, w: Word(m)) -> Word(6n):
  match m w:
    case 0n WNil{}:
      Word.zero(6n)
    case 1n+p WCon{b, t}:
      WCon{b, Sd.Word.low(5n, 1n, Six(p, t))}

# the value of the bits x, then the 6 bits w, less 64 when it is 64 or more
def six.step(x: Bool, +w: Word(6n)) -> {In.Int.mod_width.step(64n, Q.bit(x, N.to(6n, w))) == N.to(6n, WCon{x, Sd.Word.low(5n, 1n, w)}) : Nat}:
  +v = N.to(6n, w)
  +t1 = Sd.Word.low(5n, 1n, N.from(6n, v))
  +h = {(%Lin.mul.one(1n+v) : K.Yes(Nat.is_le(_, Q.times2(6n, 1n))); U.mul.le(6n, v, 1n, Dou.fits.to(6n, w))) : K.Yes(Nat.is_le(1n+v, 64n))}
  %Q.inc.to(6n, w) : {In.Int.mod_width.step(64n, Q.bit(x, v)) == N.to(6n, WCon{x, Sd.Word.low(5n, 1n, _)}) : Nat}
  By.bool(x, b => {In.Int.mod_width.step(64n, Q.bit(b, v)) == N.to(6n, WCon{b, t1}) : Nat},
    K.eq.nat(In.Int.mod_width.step(64n, Q.bit(True{}, v)), N.to(6n, WCon{True{}, t1}), K.each(~u => Nat.is_eq(In.Int.mod_width.step(64n, Q.bit(True{}, u)), N.to(6n, WCon{True{}, Sd.Word.low(5n, 1n, N.from(6n, u))})), 63n, v, {==}, h)),
    K.eq.nat(In.Int.mod_width.step(64n, Q.bit(False{}, v)), N.to(6n, WCon{False{}, t1}), K.each(~u => Nat.is_eq(In.Int.mod_width.step(64n, Q.bit(False{}, u)), N.to(6n, WCon{False{}, Sd.Word.low(5n, 1n, N.from(6n, u))})), 63n, v, {==}, h)))

def six.go(m: Nat, w: Word(m)) -> {In.Int.mod_width.go(64n, m, w) == N.to(6n, Six(m, w)) : Nat}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(64n, p, t), N.to(6n, Six(p, t)), six.go(p, t)) : {In.Int.mod_width.step(64n, Nat.double(_)) == N.to(6n, WCon{False{}, Sd.Word.low(5n, 1n, Six(p, t))}) : Nat}
      six.step(False{}, Six(p, t))
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(64n, p, t), N.to(6n, Six(p, t)), six.go(p, t)) : {In.Int.mod_width.step(64n, 1n+Nat.double(_)) == N.to(6n, WCon{True{}, Sd.Word.low(5n, 1n, Six(p, t))}) : Nat}
      six.step(True{}, Six(p, t))

def six.low(h: U32, l: U32) -> {Six(64n, H.W64(h, l)) == Six(64n, H.W64(0, l)) : Word(6n)}:
  match h l:
    case U32{_} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}:
      {==}

# of a shift of 32 bits, by a constant
def amount32(+n: Nat, h: K.Yes(Nat.is_lt(n, 32n))) -> {U32.to_nat(U32.and(U32.from_nat(n), 31)) == n : Nat}:
  K.eq.nat(U32.to_nat(U32.and(U32.from_nat(n), 31)), n, K.each(~u => Nat.is_eq(U32.to_nat(U32.and(U32.from_nat(u), 31)), u), 31n, n, {==}, K.lt.le(n, 32n, h)))

# The low half of a shift
# -----------------------

def low.put(n: Nat, -m: Nat, -c: Bool, w: Word(Nat.add(n, m))) -> {Sd.Word.low(n, m, Word.shl.put(Nat.add(n, m), c, w)) == Word.shl.put(n, c, Sd.Word.low(n, m, w)) : Word(n)}:
  match n w:
    case 0n _:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(p, c, Sd.Word.low(p, m, Word.shl.put(Nat.add(p, m), b, t)), Word.shl.put(p, b, Sd.Word.low(p, m, t)), low.put(p, m, b, t))

# left by k bits
def shl.low(k: Nat, +w: Word(64n)) -> {H.lo(Sd.Word.shl_by(64n, k, w)) == U32.shln(H.lo(w), k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +t3 = Sd.Word.low(32n, 32n, w)
      -t2 = H.lo(Sd.Word.shl_by(64n, p, Word.shl(64n, w)))
      -t1 = Word.shl.put(64n, False{}, w)
      %Sh.shln.shl(p, H.lo(w)) : {t2 == _ : U32}
      %{(%Equal.sym(Word(64n), Word.shl(64n, w), t1, Q.shl.put(64n, w)) : {H.lo(_) == U32.shl(H.lo(w)) : U32}; %Equal.sym(Word(32n), Word.shl(32n, t3), Word.shl.put(32n, False{}, t3), Q.shl.put(32n, t3)) : {H.lo(t1) == U32{_} : U32}; (%low.put(32n, 32n, False{}, w) : {U32{Sd.Word.low(32n, 32n, t1)} == U32{_} : U32}; {==})) : {H.lo(Word.shl(64n, w)) == U32.shl(H.lo(w)) : U32}} : {t2 == U32.shln(_, p) : U32}
      shl.low(p, Word.shl(64n, w))

# 32 bits and more leave nothing of 32
def shln.big(+l: U32, +j: Nat) -> {U32.shln(l, Nat.add(32n, j)) == 0 : U32}:
  +w = H.W64(0, l)
  %H.lo.of(0, l) : {U32.shln(_, Nat.add(32n, j)) == 0 : U32}
  %shl.low(Nat.add(32n, j), w) : {_ == 0 : U32}
  %Equal.sym(Word(64n), Sd.Word.shl_by(64n, Nat.add(32n, j), w), H.W64(U32.shln(l, j), 0), Sh.shl(j, 0, l)) : {H.lo(_) == 0 : U32}
  H.lo.of(U32.shln(l, j), 0)

def shrn.zero(j: Nat) -> {U32.shrn(0, j) == 0 : U32}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, u => U32.shr(u), U32.shrn(0, p), 0, shrn.zero(p))

def shrn.big(+l: U32, +j: Nat) -> {U32.shrn(l, Nat.add(32n, j)) == 0 : U32}:
  %shrn.zero(j) : {U32.shrn(l, Nat.add(32n, j)) == _ : U32}
  K.p2.snd({0 == 0 : U32}, {U32.shrn(l, Nat.add(32n, j)) == U32.shrn(0, j) : U32}, H.inj(0, U32.shrn(l, Nat.add(32n, j)), 0, U32.shrn(0, j),
      (%Sh.shr.lo(Nat.add(32n, j), l) : {_ == H.W64(0, U32.shrn(0, j)) : Word(64n)}; Sh.shr(j, 0, l))))

# Signs
# -----

def msb.tail(-q: Nat, -b: Bool, t: Word(1n+q)) -> {Sd.Word.msb(2n+q, WCon{b, t}) == Sd.Word.msb(1n+q, t) : Bool}:
  match t:
    case WCon{_, _}:
      {==}

def msb.go.flip(p: Nat, b: Bool, t: Word(p)) -> {Sd.Word.msb(1n+p, Word.xor(1n+p, WCon{b, t}, Sd.Word.top(1n+p))) == Bool.not(Sd.Word.msb(1n+p, WCon{b, t})) : Bool}:
  match p b t:
    case 0n True{} WNil{}:
      {==}
    case 0n False{} WNil{}:
      {==}
    case 1n++q +b0 WCon{+c, +u}:
      %msb.go.flip(q, c, u) : {Sd.Word.msb(2n+q, WCon{Bool.xor(b0, False{}), Word.xor(1n+q, t, Sd.Word.top(1n+q))}) == _ : Bool}
      msb.tail(q, Bool.xor(b0, False{}), Word.xor(1n+q, t, Sd.Word.top(1n+q)))

# a number of 64 bits is not negative
def is_ge.zero(+h: U32, +l: U32) -> {In.Int.is_ge_s(64n, H.W64(h, l), H.W64(0, 0)) == Bool.not(H.sign(h)) : Bool}:
  -t1 = H.W64(U32.xor(h, 2147483648), U32.xor(l, 0))
  %Equal.sym(Word(64n), Word.xor(64n, H.W64(h, l), H.W64(2147483648, 0)), t1, H.xor(h, l, 2147483648, 0)) :
    {Cmp.is_ge(Word.cmp(64n, _, H.W64(2147483648, 0))) == Bool.not(H.sign(h)) : Bool}
  %Equal.sym(Bool, In.Int.is_ge_u(64n, t1, H.W64(2147483648, 0)), U32.is_ge(U32.xor(h, 2147483648), 2147483648), H.is_ge.hi(U32.xor(h, 2147483648), U32.xor(l, 0), 2147483648)) :
    {_ == Bool.not(H.sign(h)) : Bool}
  %U321.sign.ge(U32.xor(h, 2147483648)) : {_ == Bool.not(H.sign(h)) : Bool}
  {\{U32: \{WCon: b => t => msb.go.flip(31n, b, t); \{}}; \{}} : @u2: U32 -> {H.sign(U32.xor(u2, 2147483648)) == Bool.not(H.sign(u2)) : Bool}}(h)

def less.same(n: Nat, w: Word(n), k: Bool) -> {Word.adc(n, w, w, True{}, k) == Bool.pick(Word(n), k, Word.zero(n), W.ones(n)) : Word(n)}:
  match n w k:
    case 0n WNil{} True{}:
      {==}
    case 0n WNil{} False{}:
      {==}
    case 1n++p WCon{True{}, +t} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, t, k, k), Word.zero(p), less.same(p, t, k))
    case 1n++p WCon{False{}, +t} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, t, k, k), Word.zero(p), less.same(p, t, k))
    case 1n++p WCon{True{}, +t} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, t, True{}, k), W.ones(p), less.same(p, t, k))
    case 1n++p WCon{False{}, +t} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, t, True{}, k), W.ones(p), less.same(p, t, k))

# the high half of a difference of two words of the same kind
def minus.same(h: U32, k: Bool) -> {H.minus(h, h, k) == Bool.pick(U32, k, 0, 4294967295) : U32}:
  match h k:
    case U32{+w} True{}:
      %less.same(32n, w, k) : {U32{Word.adc(32n, w, w, k, k)} == U32{_} : U32}
      {==}
    case U32{+w} False{}:
      %less.same(32n, w, k) : {U32{Word.adc(32n, w, w, True{}, k)} == U32{_} : U32}
      {==}
