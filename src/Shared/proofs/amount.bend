# Shared proofs: shift amounts and signs on 32 and 64 bits
# ========================================================
#
# A shift of 64 bits uses the low 6 bits of the shift amount, and one of 32 bits
# uses the low 5. The sign of a 64-bit word is that of its high 32-bit half.

import Base
import ../ctrl.bend as Ct
import ../shared.bend as Sd
import ../num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./half.bend as H
import ./shift.bend as Sh
import ./num.bend as N
import ./numop.bend as Q
import ./double.bend as Dou
import ./u32.bend as U321
import ./nums.bend as Nu

# The amount
# ----------

# the low 6 bits
def Six(m: Nat, w: Word(m)) -> Word(6n):
  match m w:
    case 0n WNil{}:
      Word.zero(6n)
    case 1n+p WCon{b, t}:
      WCon{b, Sd.Word.low(5n, 1n, Six(p, t))}

def lt.odd.dbl(a: Nat, b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({False{} == True{} : Bool}, h)
    case 0n 1n+_:
      {==}
    case 1n++p 0n:
      K.ff({False{} == True{} : Bool}, h)
    case 1n+p 1n+q:
      lt.odd.dbl(p, q, h)

def to.lt(m: Nat, w: Word(m)) -> {Nat.is_lt(N.to(m, w), Q.times2(m, 1n)) == True{} : Bool}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Q.times2.out(p, 1n) : {Nat.is_lt(Nat.double(N.to(p, t)), _) == True{} : Bool}
      %Equal.sym(Cmp, Nat.cmp(Nat.double(N.to(p, t)), Nat.double(Q.times2(p, 1n))), Nat.cmp(N.to(p, t), Q.times2(p, 1n)), Q.cmp.even(N.to(p, t), Q.times2(p, 1n))) : {Cmp.is_lt(_) == True{} : Bool}
      to.lt(p, t)
    case 1n++p WCon{True{}, +t}:
      %Q.times2.out(p, 1n) : {Nat.is_lt(1n+Nat.double(N.to(p, t)), _) == True{} : Bool}
      lt.odd.dbl(N.to(p, t), Q.times2(p, 1n), to.lt(p, t))

def to.top(m: Nat, w: Word(m)) -> {N.to(Nat.add(m, 1n), W.cat(m, 1n, w, WCon{True{}, WNil{}})) == Nat.add(Q.times2(m, 1n), N.to(m, w)) : Nat}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Q.times2.out(p, 1n) : {Nat.double(N.to(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}}))) == Nat.add(_, Nat.double(N.to(p, t))) : Nat}
      %Dou.double.add(Q.times2(p, 1n), N.to(p, t)) : {Nat.double(N.to(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}}))) == _ : Nat}
      Equal.cong(Nat, Nat, k => Nat.double(k), N.to(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}})), Nat.add(Q.times2(p, 1n), N.to(p, t)), to.top(p, t))
    case 1n++p WCon{True{}, +t}:
      %Q.times2.out(p, 1n) : {1n+Nat.double(N.to(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}}))) == Nat.add(_, 1n+Nat.double(N.to(p, t))) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(Q.times2(p, 1n)), 1n+Nat.double(N.to(p, t))), 1n+Nat.add(Nat.double(Q.times2(p, 1n)), Nat.double(N.to(p, t))), K.add.succ(Nat.double(Q.times2(p, 1n)), Nat.double(N.to(p, t)))) :
        {1n+Nat.double(N.to(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}}))) == _ : Nat}
      %Dou.double.add(Q.times2(p, 1n), N.to(p, t)) : {1n+Nat.double(N.to(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}}))) == 1n+_ : Nat}
      Equal.cong(Nat, Nat, k => 1n+Nat.double(k), N.to(Nat.add(p, 1n), W.cat(p, 1n, t, WCon{True{}, WNil{}})), Nat.add(Q.times2(p, 1n), N.to(p, t)), to.top(p, t))

def ge.add(n: Nat, +v: Nat) -> {Nat.is_ge(Nat.add(n, v), n) == True{} : Bool}:
  match n:
    case 0n:
      match v:
        case 0n:
          {==}
        case 1n+_:
          {==}
    case 1n+p:
      ge.add(p, v)

def step.hi(+n: Nat, +v: Nat) -> {In.Int.mod_width.step(n, Nat.add(n, v)) == v : Nat}:
  %Equal.sym(Bool, Nat.is_ge(Nat.add(n, v), n), True{}, ge.add(n, v)) : {Ct.If(~Nat, _, u => Nat.sub(Nat.add(n, v), n), u => Nat.add(n, v)) == v : Nat}
  K.sub.add(n, v)

def bit.add64(x: Bool, +n: Nat) -> {Q.bit(x, Nat.add(Nu.n32(), n)) == Nat.add(Nu.n64(), Q.bit(x, n)) : Nat}:
  match x:
    case False{}:
      Dou.double.add(Nu.n32(), n)
    case True{}:
      %Equal.sym(Nat, Nat.add(Nu.n64(), 1n+Nat.double(n)), 1n+Nat.add(Nu.n64(), Nat.double(n)), K.add.succ(Nu.n64(), Nat.double(n))) : {1n+Nat.double(Nat.add(Nu.n32(), n)) == _ : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.double(Nat.add(Nu.n32(), n)), Nat.add(Nu.n64(), Nat.double(n)), Dou.double.add(Nu.n32(), n))

# the value of the bits x, then the 6 bits w, less 64 when it is 64 or more
def six.step(+x: Bool, w: Word(6n)) -> {In.Int.mod_width.step(Nu.n64(), Q.bit(x, N.to(6n, w))) == N.to(6n, WCon{x, Sd.Word.low(5n, 1n, w)}) : Nat}:
  match w:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{False{}, WNil{}}}}}}}:
      +lo = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WNil{}}}}}} : Word(5n)}
      %Equal.sym(Nat, N.to(6n, Sd.Word.pad(5n, 1n, lo)), N.to(5n, lo), N.to.pad(5n, 1n, lo)) : {In.Int.mod_width.step(Nu.n64(), Q.bit(x, _)) == N.to(6n, WCon{x, lo}) : Nat}
      %Q.to.bit(5n, x, lo) : {In.Int.mod_width.step(Nu.n64(), _) == N.to(6n, WCon{x, lo}) : Nat}
      Q.amount.step(Nu.n64(), N.to(6n, WCon{x, lo}), to.lt(6n, WCon{x, lo}))
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{True{}, WNil{}}}}}}}:
      +lo = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WNil{}}}}}} : Word(5n)}
      %Equal.sym(Nat, N.to(6n, W.cat(5n, 1n, lo, WCon{True{}, WNil{}})), Nat.add(Nu.n32(), N.to(5n, lo)), to.top(5n, lo)) : {In.Int.mod_width.step(Nu.n64(), Q.bit(x, _)) == N.to(6n, WCon{x, lo}) : Nat}
      %Equal.sym(Nat, Q.bit(x, Nat.add(Nu.n32(), N.to(5n, lo))), Nat.add(Nu.n64(), Q.bit(x, N.to(5n, lo))), bit.add64(x, N.to(5n, lo))) : {In.Int.mod_width.step(Nu.n64(), _) == N.to(6n, WCon{x, lo}) : Nat}
      %Q.to.bit(5n, x, lo) : {In.Int.mod_width.step(Nu.n64(), Nat.add(Nu.n64(), _)) == N.to(6n, WCon{x, lo}) : Nat}
      step.hi(Nu.n64(), N.to(6n, WCon{x, lo}))

def six.go(m: Nat, w: Word(m)) -> {In.Int.mod_width.go(Nu.n64(), m, w) == N.to(6n, Six(m, w)) : Nat}:
  match m w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(Nu.n64(), p, t), N.to(6n, Six(p, t)), six.go(p, t)) : {In.Int.mod_width.step(Nu.n64(), Nat.double(_)) == N.to(6n, WCon{False{}, Sd.Word.low(5n, 1n, Six(p, t))}) : Nat}
      six.step(False{}, Six(p, t))
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Nat, In.Int.mod_width.go(Nu.n64(), p, t), N.to(6n, Six(p, t)), six.go(p, t)) : {In.Int.mod_width.step(Nu.n64(), 1n+Nat.double(_)) == N.to(6n, WCon{True{}, Sd.Word.low(5n, 1n, Six(p, t))}) : Nat}
      six.step(True{}, Six(p, t))

def six.low(h: U32, l: U32) -> {Six(Nu.n64(), H.W64(h, l)) == Six(Nu.n64(), H.W64(0, l)) : Word(6n)}:
  match h l:
    case U32{_} U32{WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}:
      {==}

# the high half does not matter
def amount.low(+h: U32, +l: U32) -> {In.Int.mod_width(Nu.n64(), H.W64(h, l)) == In.Int.mod_width(Nu.n64(), H.W64(0, l)) : Nat}:
  %Equal.sym(Nat, In.Int.mod_width(Nu.n64(), H.W64(h, l)), N.to(6n, Six(Nu.n64(), H.W64(h, l))), six.go(Nu.n64(), H.W64(h, l))) : {_ == In.Int.mod_width(Nu.n64(), H.W64(0, l)) : Nat}
  %Equal.sym(Nat, In.Int.mod_width(Nu.n64(), H.W64(0, l)), N.to(6n, Six(Nu.n64(), H.W64(0, l))), six.go(Nu.n64(), H.W64(0, l))) : {N.to(6n, Six(Nu.n64(), H.W64(h, l))) == _ : Nat}
  Equal.cong(Word(6n), Nat, w => N.to(6n, w), Six(Nu.n64(), H.W64(h, l)), Six(Nu.n64(), H.W64(0, l)), six.low(h, l))

# by a number k < 64 in the low half
def amount(+h: U32, +k: Nat, +g: {Nat.is_lt(k, Nu.n64()) == True{} : Bool}, +f: {N.fits(Nu.n32(), k) == True{} : Bool}) -> {In.Int.mod_width(Nu.n64(), H.W64(h, U32.from_nat(k))) == k : Nat}:
  %Equal.sym(Nat, In.Int.mod_width(Nu.n64(), H.W64(h, U32.from_nat(k))), In.Int.mod_width(Nu.n64(), H.W64(0, U32.from_nat(k))), amount.low(h, U32.from_nat(k))) : {_ == k : Nat}
  %Equal.sym(Word(Nu.n64()), H.W64(0, U32.from_nat(k)), N.from(Nu.n64(), k), Q.wide(k, f)) : {In.Int.mod_width(Nu.n64(), _) == k : Nat}
  Q.amount(k, g, N.fits.more(Nu.n32(), Nu.n32(), k, f))

# of a shift of 32 bits, by a constant
def amount32.go(+n: Nat, h: {Nat.is_lt(n, Nu.n32()) == True{} : Bool}) -> {U32.to_nat(U32.and(U32.from_nat(n), 31)) == n : Nat}:
  +h5 = N.fits.le(5n, n, Nu.n31(), K.lt.le(n, Nu.n32(), h), {==})
  +w5 = N.from(5n, n)
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {U32.to_nat(U32.and(_, 31)) == n : Nat}
  %N.pad(n, 5n, Nu.n27(), h5) : {U32.to_nat(U32.and(U32{_}, 31)) == n : Nat}
  %Equal.sym(Word(Nu.n32()), Sd.Word.pad(5n, Nu.n27(), w5), W.cat(5n, Nu.n27(), w5, Word.zero(Nu.n27())), W.pad.cat(5n, Nu.n27(), w5)) : {N.to(Nu.n32(), Word.and(Nu.n32(), _, H.bits(31))) == n : Nat}
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), W.cat(5n, Nu.n27(), w5, Word.zero(Nu.n27())), W.cat(5n, Nu.n27(), W.ones(5n), Word.zero(Nu.n27()))), W.cat(5n, Nu.n27(), w5, Word.zero(Nu.n27())), W.mask.low(5n, Nu.n27(), w5, Word.zero(Nu.n27()))) : {N.to(Nu.n32(), _) == n : Nat}
  %W.pad.cat(5n, Nu.n27(), w5) : {N.to(Nu.n32(), _) == n : Nat}
  %Equal.sym(Nat, N.to(Nu.n32(), Sd.Word.pad(5n, Nu.n27(), w5)), N.to(5n, w5), N.to.pad(5n, Nu.n27(), w5)) : {_ == n : Nat}
  N.fits.eq(5n, n, h5)

def amount32(n: Nat, h: {Nat.is_lt(n, Nu.n32()) == True{} : Bool}) -> {U32.to_nat(U32.and(U32.from_nat(n), 31)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      amount32.go(1n+p, h)

# The low half of a shift
# -----------------------

def low.put(n: Nat, -m: Nat, c: Bool, w: Word(Nat.add(n, m))) -> {Sd.Word.low(n, m, Word.shl.put(Nat.add(n, m), c, w)) == Word.shl.put(n, c, Sd.Word.low(n, m, w)) : Word(n)}:
  match n w:
    case 0n _:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con.eq(p, c, Sd.Word.low(p, m, Word.shl.put(Nat.add(p, m), b, t)), Word.shl.put(p, b, Sd.Word.low(p, m, t)), low.put(p, m, b, t))

def low.shl(+w: Word(Nu.n64())) -> {H.lo(Word.shl(Nu.n64(), w)) == U32.shl(H.lo(w)) : U32}:
  %Equal.sym(Word(Nu.n64()), Word.shl(Nu.n64(), w), Word.shl.put(Nu.n64(), False{}, w), Q.shl.put(Nu.n64(), w)) : {H.lo(_) == U32.shl(H.lo(w)) : U32}
  %Equal.sym(Word(Nu.n32()), Word.shl(Nu.n32(), Sd.Word.low(Nu.n32(), Nu.n32(), w)), Word.shl.put(Nu.n32(), False{}, Sd.Word.low(Nu.n32(), Nu.n32(), w)), Q.shl.put(Nu.n32(), Sd.Word.low(Nu.n32(), Nu.n32(), w))) : {H.lo(Word.shl.put(Nu.n64(), False{}, w)) == U32{_} : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Sd.Word.low(Nu.n32(), Nu.n32(), Word.shl.put(Nu.n64(), False{}, w)), Word.shl.put(Nu.n32(), False{}, Sd.Word.low(Nu.n32(), Nu.n32(), w)), low.put(Nu.n32(), Nu.n32(), False{}, w))

# left by k bits
def shl.low(k: Nat, +w: Word(Nu.n64())) -> {H.lo(Sd.Word.shl_by(Nu.n64(), k, w)) == U32.shln(H.lo(w), k) : U32}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Sh.shln.shl(p, H.lo(w)) : {H.lo(Sd.Word.shl_by(Nu.n64(), p, Word.shl(Nu.n64(), w))) == _ : U32}
      %low.shl(w) : {H.lo(Sd.Word.shl_by(Nu.n64(), p, Word.shl(Nu.n64(), w))) == U32.shln(_, p) : U32}
      shl.low(p, Word.shl(Nu.n64(), w))

# 32 bits and more leave nothing of 32
def shln.big(+l: U32, +j: Nat) -> {U32.shln(l, Nat.add(Nu.n32(), j)) == 0 : U32}:
  +w = H.W64(0, l)
  %H.lo.of(0, l) : {U32.shln(_, Nat.add(Nu.n32(), j)) == 0 : U32}
  %shl.low(Nat.add(Nu.n32(), j), w) : {_ == 0 : U32}
  %Equal.sym(Word(Nu.n64()), Sd.Word.shl_by(Nu.n64(), Nat.add(Nu.n32(), j), w), H.W64(U32.shln(l, j), 0), Sh.shl(j, 0, l)) : {H.lo(_) == 0 : U32}
  H.lo.of(U32.shln(l, j), 0)

def shrn.zero(j: Nat) -> {U32.shrn(0, j) == 0 : U32}:
  match j:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(U32, U32, u => U32.shr(u), U32.shrn(0, p), 0, shrn.zero(p))

def shrn.big(+l: U32, +j: Nat) -> {U32.shrn(l, Nat.add(Nu.n32(), j)) == 0 : U32}:
  +e = {(%Sh.shr.lo(Nat.add(Nu.n32(), j), l) : {_ == H.W64(0, U32.shrn(0, j)) : Word(Nu.n64())}; Sh.shr(j, 0, l)) : {H.W64(0, U32.shrn(l, Nat.add(Nu.n32(), j))) == H.W64(0, U32.shrn(0, j)) : Word(Nu.n64())}}
  %Equal.sym(U32, U32.shrn(l, Nat.add(Nu.n32(), j)), U32.shrn(0, j), K.p2.snd({0 == 0 : U32}, {U32.shrn(l, Nat.add(Nu.n32(), j)) == U32.shrn(0, j) : U32}, H.inj(0, U32.shrn(l, Nat.add(Nu.n32(), j)), 0, U32.shrn(0, j), e))) : {_ == 0 : U32}
  shrn.zero(j)

# Signs
# -----

def msb.tail(q: Nat, -b: Bool, t: Word(1n+q)) -> {Sd.Word.msb(2n+q, WCon{b, t}) == Sd.Word.msb(1n+q, t) : Bool}:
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
      %Equal.sym(Bool, Sd.Word.msb(2n+q, WCon{Bool.xor(b0, False{}), Word.xor(1n+q, WCon{c, u}, Sd.Word.top(1n+q))}), Sd.Word.msb(1n+q, Word.xor(1n+q, WCon{c, u}, Sd.Word.top(1n+q))),
        msb.tail(q, Bool.xor(b0, False{}), Word.xor(1n+q, WCon{c, u}, Sd.Word.top(1n+q)))) : {_ == Bool.not(Sd.Word.msb(1n+q, WCon{c, u})) : Bool}
      msb.go.flip(q, c, u)

def sign.flip(u: U32) -> {H.sign(U32.xor(u, 2147483648)) == Bool.not(H.sign(u)) : Bool}:
  match u:
    case U32{WCon{b, t}}:
      msb.go.flip(Nu.n31(), b, t)

# a number of 64 bits is not negative
def is_ge.zero(+h: U32, +l: U32) -> {In.Int.is_ge_s(Nu.n64(), H.W64(h, l), H.W64(0, 0)) == Bool.not(H.sign(h)) : Bool}:
  %Equal.sym(Word(Nu.n64()), Word.xor(Nu.n64(), H.W64(h, l), H.W64(2147483648, 0)), H.W64(U32.xor(h, 2147483648), U32.xor(l, 0)), H.xor(h, l, 2147483648, 0)) :
    {Cmp.is_ge(Word.cmp(Nu.n64(), _, H.W64(2147483648, 0))) == Bool.not(H.sign(h)) : Bool}
  %Equal.sym(Bool, In.Int.is_ge_u(Nu.n64(), H.W64(U32.xor(h, 2147483648), U32.xor(l, 0)), H.W64(2147483648, 0)), U32.is_ge(U32.xor(h, 2147483648), 2147483648), H.is_ge.hi(U32.xor(h, 2147483648), U32.xor(l, 0), 2147483648)) :
    {_ == Bool.not(H.sign(h)) : Bool}
  %U321.sign.ge(U32.xor(h, 2147483648)) : {_ == Bool.not(H.sign(h)) : Bool}
  sign.flip(h)

def less.same(n: Nat, w: Word(n), k: Bool) -> {Word.adc(n, w, w, True{}, k) == Bool.pick(Word(n), k, Word.zero(n), W.ones(n)) : Word(n)}:
  match n w k:
    case 0n WNil{} True{}:
      {==}
    case 0n WNil{} False{}:
      {==}
    case 1n++p WCon{True{}, +t} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, t, True{}, True{}), Word.zero(p), less.same(p, t, True{}))
    case 1n++p WCon{False{}, +t} True{}:
      W.con.eq(p, False{}, Word.adc(p, t, t, True{}, True{}), Word.zero(p), less.same(p, t, True{}))
    case 1n++p WCon{True{}, +t} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, t, True{}, False{}), W.ones(p), less.same(p, t, False{}))
    case 1n++p WCon{False{}, +t} False{}:
      W.con.eq(p, True{}, Word.adc(p, t, t, True{}, False{}), W.ones(p), less.same(p, t, False{}))

# the high half of a difference of two words of the same kind
def minus.same(h: U32, k: Bool) -> {H.minus(h, h, k) == Bool.pick(U32, k, 0, 4294967295) : U32}:
  match h k:
    case U32{+w} True{}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.adc(Nu.n32(), w, w, True{}, True{}), Word.zero(Nu.n32()), less.same(Nu.n32(), w, True{}))
    case U32{+w} False{}:
      Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.adc(Nu.n32(), w, w, True{}, False{}), W.ones(Nu.n32()), less.same(Nu.n32(), w, False{}))
