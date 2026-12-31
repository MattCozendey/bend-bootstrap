# Link: halves of the kind of a flat array
# ========================================
#
# What the code of Op.left, Op.right, Op.from and Op.count computes from the kind.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../shared/proofs/access.bend as A
import ../../shared/proofs/frag.bend as Fg
import ./sim_op.bend as Op
import ./flat.bend as Ft
import ./flat_num.bend as Fn
import ../../../../Shared/proofs/nums.bend as Nu

# The computed halves, from the kind x
# ------------------------------------

def Rh(+x: U32) -> U32:
  U32.and(0, H.minus(0, 0, U32.is_ge(x, 1)))

def Rl(+x: U32) -> U32:
  U32.and(x, U32.sub(x, 1))

def Lh(+x: U32) -> U32:
  H.minus(0, Rh(x), U32.is_ge(x, Rl(x)))

def Ll(+x: U32) -> U32:
  U32.sub(x, Rl(x))

# the least bit of n is q, and r is the rest
def rest(+n: Nat, +r: Nat, +f: {N.fits(Nu.n32(), n) == True{} : Bool}, +o: {Nat.is_le(1n, n) == True{} : Bool}, c: Fn.Clears(Nu.n64(), n, r)) -> {H.W64(Rh(U.U(n)), Rl(U.U(n))) == N.from(Nu.n64(), r) : Word(Nu.n64())}:
  %H.and(0, U.U(n), H.minus(0, 0, U32.is_ge(U.U(n), 1)), U32.sub(U.U(n), 1)) : {_ == N.from(Nu.n64(), r) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n64()), H.W64(H.minus(0, 0, U32.is_ge(U.U(n), 1)), U32.sub(U.U(n), 1)), N.from(Nu.n64(), Nat.sub(n, 1n)), Op.less(0, U.U(n), n, 0, 1, 1n, Q.wide(n, f), {==}, o)) : {Word.and(Nu.n64(), H.W64(0, U.U(n)), _) == N.from(Nu.n64(), r) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n64()), H.W64(0, U.U(n)), N.from(Nu.n64(), n), Q.wide(n, f)) : {Word.and(Nu.n64(), _, N.from(Nu.n64(), Nat.sub(n, 1n))) == N.from(Nu.n64(), r) : Word(Nu.n64())}
  c

def last(+n: Nat, +r: Nat, +q: Nat, +e: {n == Nat.add(r, q) : Nat}, +f: {N.fits(Nu.n32(), n) == True{} : Bool}, +o: {Nat.is_le(1n, n) == True{} : Bool}, +c: Fn.Clears(Nu.n64(), n, r)) -> K.P2({Lh(U.U(n)) == 0 : U32}, {Ll(U.U(n)) == U.U(q) : U32}):
  +g = {(%Equal.sym(Nat, n, Nat.add(r, q), e) : {Nat.is_le(r, _) == True{} : Bool}; K.le.add(r, q)) : {Nat.is_le(r, n) == True{} : Bool}}
  +d = {(%Equal.sym(Nat, n, Nat.add(r, q), e) : {Nat.sub(_, r) == q : Nat}; K.sub.add(r, q)) : {Nat.sub(n, r) == q : Nat}}
  +fq = {N.fits.part(r, Nu.n32(), q, (%e : {N.fits(Nu.n32(), _) == True{} : Bool}; f)) : {N.fits(Nu.n32(), q) == True{} : Bool}}
  H.inj(Lh(U.U(n)), Ll(U.U(n)), 0, U.U(q), Op.to.num(q, H.W64(Lh(U.U(n)), Ll(U.U(n))), fq, (%d : {H.W64(Lh(U.U(n)), Ll(U.U(n))) == N.from(Nu.n64(), _) : Word(Nu.n64())}; Op.less(0, U.U(n), n, Rh(U.U(n)), Rl(U.U(n)), r, Q.wide(n, f), rest(n, r, f, o, c), g))))

# Of the kind
# -----------

def size.one(k: Nat) -> {Nat.is_le(1n, Nt.Flat.size(k)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %Equal.sym(Nat, Nat.double(Nt.Flat.size(j)), Nat.add(Nt.Flat.size(j), Nt.Flat.size(j)), Q.twice(Nt.Flat.size(j))) : {Nat.is_le(1n, _) == True{} : Bool}
      K.le.trans(1n, Nt.Flat.size(j), Nat.add(Nt.Flat.size(j), Nt.Flat.size(j)), size.one(j), K.le.add(Nt.Flat.size(j), Nt.Flat.size(j)))

def num.one(+t: Nat, +s: Nat, +k: Nat) -> {Nat.is_le(1n, Fn.Num(t, s, k)) == True{} : Bool}:
  %Equal.sym(Nat, Fn.Num(t, s, k), Nat.add(Nt.Flat.size(k), Fn.Rest(t, s)), K.add.assoc(Nt.Flat.size(k), Nat.double(s), t)) : {Nat.is_le(1n, _) == True{} : Bool}
  K.le.trans(1n, Nt.Flat.size(k), Nat.add(Nt.Flat.size(k), Fn.Rest(t, s)), size.one(k), K.le.add(Nt.Flat.size(k), Fn.Rest(t, s)))

def deep(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Nat.is_le(k, Nu.n23()) == True{} : Bool}:
  +a = Nat.is_le(k, Nt.Flat.depth())
  +b = Nt.Flat.is_at(k, s)
  +x = U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216)
  +z = Nt.Nat.fits(Nt.Flat.code(s, k))
  K.and.l(a, b, K.and.l(a && b, x, K.and.l((a && b) && x, z, h)))

def even(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Nt.Flat.is_at(k, s) == True{} : Bool}:
  +a = Nat.is_le(k, Nt.Flat.depth())
  +b = Nt.Flat.is_at(k, s)
  +x = U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216)
  +z = Nt.Nat.fits(Nt.Flat.code(s, k))
  K.and.r(a, b, K.and.l(a && b, x, K.and.l((a && b) && x, z, h)))

def clear(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +k: Nat, et: {t == Nat.double(u) : Nat}, eu: {u == Q.times2(Nu.n23(), z) : Nat}, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Fn.Clears(Nu.n64(), Fn.Num(t, s, k), Fn.Rest(t, s)):
  Fn.clear.of(t, u, s, k, Nu.n64(), Q.times2(Nat.sub(Nu.n23(), k), z), et, Fn.split(k, Nu.n23(), u, z, deep(s, k, h), eu), even(s, k, h))

# Op.count: the least bit
def Count(+s: Nat, +k: Nat) -> Data:
  K.P2({Lh(Em.Flat.kind(s, k)) == 0 : U32}, {Ll(Em.Flat.kind(s, k)) == U.U(Nt.Flat.size(k)) : U32})

def count.of(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +k: Nat, p: Fn.Top(t, u, z), +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Count(s, k):
  (+a, b) = p
  (+e, c) = b
  (+fz, _) = c
  +et = {K.p2.fst({t == Nat.double(u) : Nat}, {u == Q.times2(Nu.n23(), z) : Nat}, a) : {t == Nat.double(u) : Nat}}
  +eu = {K.p2.snd({t == Nat.double(u) : Nat}, {u == Q.times2(Nu.n23(), z) : Nat}, a) : {u == Q.times2(Nu.n23(), z) : Nat}}
  %Equal.sym(U32, Em.Flat.kind(s, k), U.U(Fn.Num(t, s, k)), Fn.kind(t, s, k, e, h)) : K.P2({Lh(_) == 0 : U32}, {Ll(_) == U.U(Nt.Flat.size(k)) : U32})
  last(Fn.Num(t, s, k), Fn.Rest(t, s), Nt.Flat.size(k), Fn.num.rest(t, s, k), Fn.num.fits(t, u, s, k, et, z, eu, fz, h), num.one(t, s, k), clear(t, u, z, s, k, et, eu, h))

# Op.left and Op.right: half of the least bit less, or more
def num.less(+t: Nat, +s: Nat, +j: Nat) -> {Fn.Num(t, s, 1n+j) == Nat.add(Nt.Flat.size(j), Fn.Num(t, s, j)) : Nat}:
  +q = Nt.Flat.size(j)
  +d = Nat.double(s)
  %Equal.sym(Nat, Nat.double(q), Nat.add(q, q), Q.twice(q)) : {Nat.add(Nat.add(_, d), t) == Nat.add(q, Nat.add(Nat.add(q, d), t)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(q, q), d), Nat.add(q, Nat.add(q, d)), K.add.assoc(q, q, d)) : {Nat.add(_, t) == Nat.add(q, Nat.add(Nat.add(q, d), t)) : Nat}
  K.add.assoc(q, Nat.add(q, d), t)

def num.more(+t: Nat, +s: Nat, +j: Nat) -> {Fn.Num(t, Nat.add(Nt.Flat.size(j), s), j) == Nat.add(Nt.Flat.size(j), Fn.Num(t, s, 1n+j)) : Nat}:
  +q = Nt.Flat.size(j)
  %Equal.sym(Nat, Nat.double(Nat.add(q, s)), Nat.add(Nat.double(q), Nat.double(s)), Fn.double.add(q, s)) : {Nat.add(Nat.add(q, _), t) == Nat.add(q, Nat.add(Nat.add(Nat.double(q), Nat.double(s)), t)) : Nat}
  K.add.assoc(q, Nat.add(Nat.double(q), Nat.double(s)), t)

def up(+q: Nat, +n: Nat) -> {Fn.Up(Nat.add(q, n)) == Nat.add(Q.times2(7n, q), Fn.Up(n)) : Nat}:
  %Equal.sym(Nat, Q.times2(7n, Nat.add(q, n)), Nat.add(Q.times2(7n, q), Q.times2(7n, n)), A.times2.add(7n, q, n)) : {Nat.add(_, Nu.n16()) == Nat.add(Q.times2(7n, q), Fn.Up(n)) : Nat}
  K.add.assoc(Q.times2(7n, q), Q.times2(7n, n), Nu.n16())

def Step(+k: Nat) -> U32:
  U32.shln(U.U(Nt.Flat.size(k)), 6n)

def step(+j: Nat) -> {Step(1n+j) == U.U(Q.times2(7n, Nt.Flat.size(j))) : U32}:
  Q.u32.shl(6n, Nat.double(Nt.Flat.size(j)))

def left.of(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +j: Nat, p: Fn.Top(t, u, z), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}) -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 16) : U32}:
  (a, b) = p
  (+e, c) = b
  +q = Nt.Flat.size(j)
  +n = Fn.Num(t, s, j)
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 16), U.U(Fn.Up(Fn.Num(t, s, 1n+j))), Fn.hi(t, s, 1n+j, e, h)) : {U32.sub(_, Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 16) : U32}
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, j), 16), U.U(Fn.Up(n)), Fn.hi(t, s, j, e, g)) : {U32.sub(U.U(Fn.Up(Fn.Num(t, s, 1n+j))), Step(1n+j)) == _ : U32}
  %Equal.sym(U32, Step(1n+j), U.U(Q.times2(7n, q)), step(j)) : {U32.sub(U.U(Fn.Up(Fn.Num(t, s, 1n+j))), _) == U.U(Fn.Up(n)) : U32}
  %Equal.sym(Nat, Fn.Num(t, s, 1n+j), Nat.add(q, n), num.less(t, s, j)) : {U32.sub(U.U(Fn.Up(_)), U.U(Q.times2(7n, q))) == U.U(Fn.Up(n)) : U32}
  %Equal.sym(Nat, Fn.Up(Nat.add(q, n)), Nat.add(Q.times2(7n, q), Fn.Up(n)), up(q, n)) : {U32.sub(U.U(_), U.U(Q.times2(7n, q))) == U.U(Fn.Up(n)) : U32}
  %Equal.sym(U32, U32.sub(U.U(Nat.add(Q.times2(7n, q), Fn.Up(n))), U.U(Q.times2(7n, q))), U.U(Nat.sub(Nat.add(Q.times2(7n, q), Fn.Up(n)), Q.times2(7n, q))), U.sub(Nat.add(Q.times2(7n, q), Fn.Up(n)), Q.times2(7n, q), K.le.add(Q.times2(7n, q), Fn.Up(n)))) : {_ == U.U(Fn.Up(n)) : U32}
  Equal.cong(Nat, U32, x => U.U(x), Nat.sub(Nat.add(Q.times2(7n, q), Fn.Up(n)), Q.times2(7n, q)), Fn.Up(n), K.sub.add(Q.times2(7n, q), Fn.Up(n)))

def right.of(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +j: Nat, p: Fn.Top(t, u, z), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}) -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32}:
  (a, b) = p
  (+e, c) = b
  +q = Nt.Flat.size(j)
  +n = Fn.Num(t, s, 1n+j)
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 16), U.U(Fn.Up(n)), Fn.hi(t, s, 1n+j, e, h)) : {U32.add(_, Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(q, s), j), 16) : U32}
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(Nat.add(q, s), j), 16), U.U(Fn.Up(Fn.Num(t, Nat.add(q, s), j))), Fn.hi(t, Nat.add(q, s), j, e, g)) : {U32.add(U.U(Fn.Up(n)), Step(1n+j)) == _ : U32}
  %Equal.sym(U32, Step(1n+j), U.U(Q.times2(7n, q)), step(j)) : {U32.add(U.U(Fn.Up(n)), _) == U.U(Fn.Up(Fn.Num(t, Nat.add(q, s), j))) : U32}
  %Equal.sym(Nat, Fn.Num(t, Nat.add(q, s), j), Nat.add(q, n), num.more(t, s, j)) : {U32.add(U.U(Fn.Up(n)), U.U(Q.times2(7n, q))) == U.U(Fn.Up(_)) : U32}
  %Equal.sym(Nat, Fn.Up(Nat.add(q, n)), Nat.add(Q.times2(7n, q), Fn.Up(n)), up(q, n)) : {U32.add(U.U(Fn.Up(n)), U.U(Q.times2(7n, q))) == U.U(_) : U32}
  %K.add.comm(Fn.Up(n), Q.times2(7n, q)) : {U32.add(U.U(Fn.Up(n)), U.U(Q.times2(7n, q))) == U.U(_) : U32}
  U.add(Fn.Up(n), Q.times2(7n, q))

# Op.from: the bits above the least one, without the top
def Fl(+x: U32) -> U32:
  U32.and(Fg.Shr.lo(1n, Rh(x), Rl(x)), 8388607)

def low.bits(+s: Nat, +f: {N.fits(Nu.n23(), s) == True{} : Bool}) -> {U32{W.cat(Nu.n23(), 9n, N.from(Nu.n23(), s), Word.zero(9n))} == U.U(s) : U32}:
  %Equal.sym(U32, U.U(s), U32{N.from(Nu.n32(), s)}, N.u32.from(s)) : {U32{W.cat(Nu.n23(), 9n, N.from(Nu.n23(), s), Word.zero(9n))} == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, W.cat(Nu.n23(), 9n, N.from(Nu.n23(), s), Word.zero(9n)), N.from(Nu.n32(), s),
    (%W.pad.cat(Nu.n23(), 9n, N.from(Nu.n23(), s)) : {_ == N.from(Nu.n32(), s) : Word(Nu.n32())}; N.pad(s, Nu.n23(), 9n, f)))

def High() -> Word(9n):
  Sd.Word.high(Nu.n23(), 9n, H.bits(8388608))

def mask.of(+a: Word(Nu.n23())) -> {U32.and(U32.add(U32{W.cat(Nu.n23(), 9n, a, Word.zero(9n))}, 8388608), 8388607) == U32{W.cat(Nu.n23(), 9n, a, Word.zero(9n))} : U32}:
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.and(Nu.n32(), Word.adc(Nu.n32(), W.cat(Nu.n23(), 9n, a, Word.zero(9n)), W.cat(Nu.n23(), 9n, Word.zero(Nu.n23()), High()), False{}, False{}), W.cat(Nu.n23(), 9n, W.ones(Nu.n23()), Word.zero(9n))), W.cat(Nu.n23(), 9n, a, Word.zero(9n)),
    (%Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), W.cat(Nu.n23(), 9n, a, Word.zero(9n)), W.cat(Nu.n23(), 9n, Word.zero(Nu.n23()), High()), False{}, False{}), W.cat(Nu.n23(), 9n, Word.adc(Nu.n23(), a, Word.zero(Nu.n23()), False{}, False{}), Word.adc(9n, Word.zero(9n), High(), False{}, W.out(Nu.n23(), a, Word.zero(Nu.n23()), False{}, False{}))),
        W.adc.cat(Nu.n23(), 9n, a, Word.zero(Nu.n23()), Word.zero(9n), High(), False{}, False{})) : {Word.and(Nu.n32(), _, W.cat(Nu.n23(), 9n, W.ones(Nu.n23()), Word.zero(9n))) == W.cat(Nu.n23(), 9n, a, Word.zero(9n)) : Word(Nu.n32())};
      %Equal.sym(Word(Nu.n23()), Word.adc(Nu.n23(), a, Word.zero(Nu.n23()), False{}, False{}), a, W.adc.zero(Nu.n23(), a)) : {Word.and(Nu.n32(), W.cat(Nu.n23(), 9n, _, Word.adc(9n, Word.zero(9n), High(), False{}, W.out(Nu.n23(), a, Word.zero(Nu.n23()), False{}, False{}))), W.cat(Nu.n23(), 9n, W.ones(Nu.n23()), Word.zero(9n))) == W.cat(Nu.n23(), 9n, a, Word.zero(9n)) : Word(Nu.n32())};
      W.mask.low(Nu.n23(), 9n, a, Word.adc(9n, Word.zero(9n), High(), False{}, W.out(Nu.n23(), a, Word.zero(Nu.n23()), False{}, False{})))))

def mask(+s: Nat, +u: Nat, +f: {N.fits(Nu.n23(), s) == True{} : Bool}, e: {U.U(u) == 8388608 : U32}) -> {U32.and(U.U(Nat.add(s, u)), 8388607) == U.U(s) : U32}:
  %U.add(s, u) : {U32.and(_, 8388607) == U.U(s) : U32}
  %Equal.sym(U32, U.U(u), 8388608, e) : {U32.and(U32.add(U.U(s), _), 8388607) == U.U(s) : U32}
  %low.bits(s, f) : {U32.and(U32.add(_, 8388608), 8388607) == _ : U32}
  mask.of(N.from(Nu.n23(), s))

def start.fits(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {N.fits(Nu.n23(), s) == True{} : Bool}:
  Q.fits.unbit(False{}, s, Nu.n23(), N.fits.part(Nt.Flat.size(k), Nu.n24(), Nat.double(s), Fn.code.fits(s, k, h)))

def from.of(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +k: Nat, p: Fn.Top(t, u, z), +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Fl(Em.Flat.kind(s, k)) == U.U(s) : U32}:
  (+a, b) = p
  (+e, c) = b
  (fz, ew) = c
  +et = {K.p2.fst({t == Nat.double(u) : Nat}, {u == Q.times2(Nu.n23(), z) : Nat}, a) : {t == Nat.double(u) : Nat}}
  +eu = {K.p2.snd({t == Nat.double(u) : Nat}, {u == Q.times2(Nu.n23(), z) : Nat}, a) : {u == Q.times2(Nu.n23(), z) : Nat}}
  +n = Fn.Num(t, s, k)
  +r = Fn.Rest(t, s)
  +fn = {Fn.num.fits(t, u, s, k, et, z, eu, fz, h) : {N.fits(Nu.n32(), n) == True{} : Bool}}
  +fr = {N.fits.add(Nu.n32(), r, Nt.Flat.size(k), (%Fn.num.rest(t, s, k) : {N.fits(Nu.n32(), _) == True{} : Bool}; fn)) : {N.fits(Nu.n32(), r) == True{} : Bool}}
  +er = {(%Equal.sym(Nat, r, Nat.double(Nat.add(s, u)), Fn.rest.of(t, u, s, et)) : {Q.half(_) == Nat.add(s, u) : Nat}; Q.bit.half(False{}, Nat.add(s, u))) : {Q.half(r) == Nat.add(s, u) : Nat}}
  +fh = {(%er : {N.fits(Nu.n32(), _) == True{} : Bool}; Q.half.fits(r, Nu.n31(), fr)) : {N.fits(Nu.n32(), Nat.add(s, u)) == True{} : Bool}}
  +w = {H.inj(Fg.Shr.hi(1n, Rh(U.U(n)), Rl(U.U(n))), Fg.Shr.lo(1n, Rh(U.U(n)), Rl(U.U(n))), 0, U.U(Nat.add(s, u)), Op.to.num(Nat.add(s, u), H.W64(Fg.Shr.hi(1n, Rh(U.U(n)), Rl(U.U(n))), Fg.Shr.lo(1n, Rh(U.U(n)), Rl(U.U(n)))), fh,
      (%er : {H.W64(Fg.Shr.hi(1n, Rh(U.U(n)), Rl(U.U(n))), Fg.Shr.lo(1n, Rh(U.U(n)), Rl(U.U(n)))) == N.from(Nu.n64(), _) : Word(Nu.n64())}; Op.right(1n, Rh(U.U(n)), Rl(U.U(n)), r, rest(n, r, fn, num.one(t, s, k), clear(t, u, z, s, k, et, eu, h)), Op.num64(r, fr))))) :
    K.P2({Fg.Shr.hi(1n, Rh(U.U(n)), Rl(U.U(n))) == 0 : U32}, {Fg.Shr.lo(1n, Rh(U.U(n)), Rl(U.U(n))) == U.U(Nat.add(s, u)) : U32})}
  %Equal.sym(U32, Em.Flat.kind(s, k), U.U(n), Fn.kind(t, s, k, e, h)) : {Fl(_) == U.U(s) : U32}
  %Equal.sym(U32, Fg.Shr.lo(1n, Rh(U.U(n)), Rl(U.U(n))), U.U(Nat.add(s, u)), K.p2.snd({Fg.Shr.hi(1n, Rh(U.U(n)), Rl(U.U(n))) == 0 : U32}, {Fg.Shr.lo(1n, Rh(U.U(n)), Rl(U.U(n))) == U.U(Nat.add(s, u)) : U32}, w)) : {U32.and(_, 8388607) == U.U(s) : U32}
  mask(s, u, start.fits(s, k, h), Equal.trans(U32, U.U(u), U.U(Q.times2(Nu.n23(), z)), 8388608, Equal.cong(Nat, U32, x => U.U(x), u, Q.times2(Nu.n23(), z), eu), ew))

# For every array
# ---------------

def Tops() -> Data:
  Sigma<&2, &2, Nat, t => Sigma<&2, &2, Nat, u => Sigma<&2, &2, Nat, z => Fn.Top(t, u, z)>>>

def tops.of(+z: Nat, p: Fn.Top(Nat.double(Q.times2(Nu.n23(), z)), Q.times2(Nu.n23(), z), z)) -> Tops():
  (Nat.double(Q.times2(Nu.n23(), z)), (Q.times2(Nu.n23(), z), (z, p)))

def tops() -> Tops():
  tops.of(1n, Fn.top(1n, {==}, {==}, {==}))

def count.in(+s: Nat, +k: Nat, p: Tops(), +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Count(s, k):
  (+t, q) = p
  (+u, r) = q
  (+z, g) = r
  count.of(t, u, z, s, k, g, h)

def count(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> Count(s, k):
  count.in(s, k, tops(), h)

def left.in(+s: Nat, +j: Nat, p: Tops(), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}) -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 16) : U32}:
  (+t, q) = p
  (+u, r) = q
  (+z, f) = r
  left.of(t, u, z, s, j, f, h, g)

def left(+s: Nat, +j: Nat, +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}) -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 16) : U32}:
  left.in(s, j, tops(), h, g)

def right.in(+s: Nat, +j: Nat, p: Tops(), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}) -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32}:
  (+t, q) = p
  (+u, r) = q
  (+z, f) = r
  right.of(t, u, z, s, j, f, h, g)

def right(+s: Nat, +j: Nat, +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}) -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 16), Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 16) : U32}:
  right.in(s, j, tops(), h, g)

# the same for an array with the bit of one owner (flags 80)
def up80(+q: Nat, +n: Nat) -> {Fn.Up80(Nat.add(q, n)) == Nat.add(Q.times2(7n, q), Fn.Up80(n)) : Nat}:
  %Equal.sym(Nat, Q.times2(7n, Nat.add(q, n)), Nat.add(Q.times2(7n, q), Q.times2(7n, n)), A.times2.add(7n, q, n)) : {Nat.add(_, Nu.n80()) == Nat.add(Q.times2(7n, q), Fn.Up80(n)) : Nat}
  K.add.assoc(Q.times2(7n, q), Q.times2(7n, n), Nu.n80())

def left80.of(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +j: Nat, p: Fn.Top(t, u, z), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}) -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 80) : U32}:
  (a, b) = p
  (+e, c) = b
  +q = Nt.Flat.size(j)
  +n = Fn.Num(t, s, j)
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 80), U.U(Fn.Up80(Fn.Num(t, s, 1n+j))), Fn.hi80(t, s, 1n+j, e, h)) : {U32.sub(_, Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 80) : U32}
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, j), 80), U.U(Fn.Up80(n)), Fn.hi80(t, s, j, e, g)) : {U32.sub(U.U(Fn.Up80(Fn.Num(t, s, 1n+j))), Step(1n+j)) == _ : U32}
  %Equal.sym(U32, Step(1n+j), U.U(Q.times2(7n, q)), step(j)) : {U32.sub(U.U(Fn.Up80(Fn.Num(t, s, 1n+j))), _) == U.U(Fn.Up80(n)) : U32}
  %Equal.sym(Nat, Fn.Num(t, s, 1n+j), Nat.add(q, n), num.less(t, s, j)) : {U32.sub(U.U(Fn.Up80(_)), U.U(Q.times2(7n, q))) == U.U(Fn.Up80(n)) : U32}
  %Equal.sym(Nat, Fn.Up80(Nat.add(q, n)), Nat.add(Q.times2(7n, q), Fn.Up80(n)), up80(q, n)) : {U32.sub(U.U(_), U.U(Q.times2(7n, q))) == U.U(Fn.Up80(n)) : U32}
  %Equal.sym(U32, U32.sub(U.U(Nat.add(Q.times2(7n, q), Fn.Up80(n))), U.U(Q.times2(7n, q))), U.U(Nat.sub(Nat.add(Q.times2(7n, q), Fn.Up80(n)), Q.times2(7n, q))), U.sub(Nat.add(Q.times2(7n, q), Fn.Up80(n)), Q.times2(7n, q), K.le.add(Q.times2(7n, q), Fn.Up80(n)))) : {_ == U.U(Fn.Up80(n)) : U32}
  Equal.cong(Nat, U32, x => U.U(x), Nat.sub(Nat.add(Q.times2(7n, q), Fn.Up80(n)), Q.times2(7n, q)), Fn.Up80(n), K.sub.add(Q.times2(7n, q), Fn.Up80(n)))

def right80.of(+t: Nat, +u: Nat, +z: Nat, +s: Nat, +j: Nat, p: Fn.Top(t, u, z), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}) -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 80) : U32}:
  (a, b) = p
  (+e, c) = b
  +q = Nt.Flat.size(j)
  +n = Fn.Num(t, s, 1n+j)
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, 1n+j), 80), U.U(Fn.Up80(n)), Fn.hi80(t, s, 1n+j, e, h)) : {U32.add(_, Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(q, s), j), 80) : U32}
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(Nat.add(q, s), j), 80), U.U(Fn.Up80(Fn.Num(t, Nat.add(q, s), j))), Fn.hi80(t, Nat.add(q, s), j, e, g)) : {U32.add(U.U(Fn.Up80(n)), Step(1n+j)) == _ : U32}
  %Equal.sym(U32, Step(1n+j), U.U(Q.times2(7n, q)), step(j)) : {U32.add(U.U(Fn.Up80(n)), _) == U.U(Fn.Up80(Fn.Num(t, Nat.add(q, s), j))) : U32}
  %Equal.sym(Nat, Fn.Num(t, Nat.add(q, s), j), Nat.add(q, n), num.more(t, s, j)) : {U32.add(U.U(Fn.Up80(n)), U.U(Q.times2(7n, q))) == U.U(Fn.Up80(_)) : U32}
  %Equal.sym(Nat, Fn.Up80(Nat.add(q, n)), Nat.add(Q.times2(7n, q), Fn.Up80(n)), up80(q, n)) : {U32.add(U.U(Fn.Up80(n)), U.U(Q.times2(7n, q))) == U.U(_) : U32}
  %K.add.comm(Fn.Up80(n), Q.times2(7n, q)) : {U32.add(U.U(Fn.Up80(n)), U.U(Q.times2(7n, q))) == U.U(_) : U32}
  U.add(Fn.Up80(n), Q.times2(7n, q))

def left80.in(+s: Nat, +j: Nat, p: Tops(), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}) -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 80) : U32}:
  (+t, q) = p
  (+u, r) = q
  (+z, f) = r
  left80.of(t, u, z, s, j, f, h, g)

def right80.in(+s: Nat, +j: Nat, p: Tops(), +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}) -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 80) : U32}:
  (+t, q) = p
  (+u, r) = q
  (+z, f) = r
  right80.of(t, u, z, s, j, f, h, g)

def left80(+s: Nat, +j: Nat, +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(s, j) == True{} : Bool}) -> {U32.sub(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Step(1n+j)) == Em.Hi(Em.Flat.kind(s, j), 80) : U32}:
  left80.in(s, j, tops(), h, g)

def right80(+s: Nat, +j: Nat, +h: {Nt.Flat.fits(s, 1n+j) == True{} : Bool}, +g: {Nt.Flat.fits(Nat.add(Nt.Flat.size(j), s), j) == True{} : Bool}) -> {U32.add(Em.Hi(Em.Flat.kind(s, 1n+j), 80), Step(1n+j)) == Em.Hi(Em.Flat.kind(Nat.add(Nt.Flat.size(j), s), j), 80) : U32}:
  right80.in(s, j, tops(), h, g)

def from.in(+s: Nat, +k: Nat, p: Tops(), +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Fl(Em.Flat.kind(s, k)) == U.U(s) : U32}:
  (+t, q) = p
  (+u, r) = q
  (+z, f) = r
  from.of(t, u, z, s, k, f, h)

def from(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Fl(Em.Flat.kind(s, k)) == U.U(s) : U32}:
  from.in(s, k, tops(), h)

# Op.arr: an array from 0 on
def or.of(+n: Nat, p: Sigma<&2, &2, Word(Nu.n24()), a => {U.U(n) == Ft.Of(a) : U32}>) -> {U32.or(U.U(n), 16777216) == U32.or(16777216, U.U(n)) : U32}:
  (+a, +e) = p
  %Equal.sym(U32, U.U(n), Ft.Of(a), e) : {U32.or(_, 16777216) == U32.or(16777216, _) : U32}
  %Equal.sym(U32, U32.or(16777216, Ft.Of(a)), Ft.High(a), Ft.bits(a)) : {U32.or(Ft.Of(a), 16777216) == _ : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, a, Word.zero(8n)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), Ft.Top())), W.cat(Nu.n24(), 8n, a, Ft.Top()),
    Equal.trans(Word(Nu.n32()), Word.or(Nu.n32(), W.cat(Nu.n24(), 8n, a, Word.zero(8n)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), Ft.Top())), W.cat(Nu.n24(), 8n, Word.or(Nu.n24(), a, Word.zero(Nu.n24())), Word.or(8n, Word.zero(8n), Ft.Top())), W.cat(Nu.n24(), 8n, a, Ft.Top()),
      W.or.cat(Nu.n24(), 8n, a, Word.zero(Nu.n24()), Word.zero(8n), Ft.Top()),
      (%Equal.sym(Word(Nu.n24()), Word.or(Nu.n24(), a, Word.zero(Nu.n24())), a, W.or.zero(Nu.n24(), a)) : {W.cat(Nu.n24(), 8n, _, Ft.Top()) == W.cat(Nu.n24(), 8n, a, Ft.Top()) : Word(Nu.n32())}; {==})))

def whole(+k: Nat, +h: {Nt.Flat.fits(0n, k) == True{} : Bool}) -> {U32.or(U.U(Nt.Flat.size(k)), 16777216) == Em.Flat.kind(0n, k) : U32}:
  %K.add.zero(Nt.Flat.size(k)) : {U32.or(U.U(_), 16777216) == Em.Flat.kind(0n, k) : U32}
  or.of(Nt.Flat.code(0n, k), Ft.of(U32.from_nat(Nt.Flat.code(0n, k)), Ft.fits(0n, k, h)))
