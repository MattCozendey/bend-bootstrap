# Link: the number of the kind of a flat array
# ============================================
#
# The kind is t + 2^k + 2 s, with t = 2^24. s is a multiple of 2^k, so 2^k is the lowest set bit.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Native/impl.bend as Nt
import ../../Emit/impl.bend as Em
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as U
import ../../../../Shared/proofs/limits.bend as Lm
import ./tag.bend as Tg
import ./flat.bend as Ft
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/digits.bend as Dg
import ../../../../Shared/proofs/logic.bend as Lo
import ../../../../Shared/proofs/double.bend as Dou
import ../../../Spirv/Link/proofs/terms.bend as Te

# The lowest set bit
# ------------------

# x without its lowest set bit is r
def Clears(+w: Nat, +x: Nat, +r: Nat) -> Data:
  {Word.and(w, N.from(w, x), N.from(w, Nat.sub(x, 1n))) == N.from(w, r) : Word(w)}

def clears.even(+p: Nat, x: Nat, +r: Nat, h: Clears(p, x, r)) -> Clears(1n+p, Nat.double(x), Nat.double(r)):
  match x:
    case 0n:
      %Equal.sym(Word(1n+p), N.from(1n+p, Nat.double(r)), WCon{False{}, N.from(p, r)}, Q.from.bit(False{}, r, p)) : {Word.and(1n+p, N.from(1n+p, 0n), N.from(1n+p, 0n)) == _ : Word(1n+p)}
      W.con.eq(p, False{}, Word.and(p, N.from(p, 0n), N.from(p, 0n)), N.from(p, r), h)
    case 1n++y:
      -t1 = N.from(1n+p, 1n+Nat.double(y))
      %Equal.sym(Word(1n+p), N.from(1n+p, Nat.double(r)), WCon{False{}, N.from(p, r)}, Q.from.bit(False{}, r, p)) : {Word.and(1n+p, N.from(1n+p, Nat.double(1n+y)), t1) == _ : Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, Nat.double(1n+y)), WCon{False{}, N.from(p, 1n+y)}, Q.from.bit(False{}, 1n+y, p)) : {Word.and(1n+p, _, t1) == WCon{False{}, N.from(p, r)} : Word(1n+p)}
      %Equal.sym(Word(1n+p), t1, WCon{True{}, N.from(p, y)}, Q.from.bit(True{}, y, p)) : {Word.and(1n+p, WCon{False{}, N.from(p, 1n+y)}, _) == WCon{False{}, N.from(p, r)} : Word(1n+p)}
      W.con.eq(p, False{}, Word.and(p, N.from(p, 1n+y), N.from(p, y)), N.from(p, r), (%K.sub.zero(y) : {Word.and(p, N.from(p, 1n+y), N.from(p, _)) == N.from(p, r) : Word(p)}; h))

def clears(k: Nat, w: Nat, +m: Nat) -> Clears(w, Q.times2(k, 1n+Nat.double(m)), Q.times2(k, Nat.double(m))):
  match k w:
    case 0n +w:
      By.nat(w, w2 => Clears(w2, 1n+Nat.double(m), Nat.double(m)), Equal.sym(Word.Nil, Sd.Word.from_nat(0n, Nat.double(m)), WNil{}, Dg.nil(Sd.Word.from_nat(0n, Nat.double(m)))), +p2 => (-t1 = N.from(1n+p2, Nat.double(m)); (%Equal.sym(Nat, Nat.sub(Nat.double(m), 0n), Nat.double(m), K.sub.zero(Nat.double(m))) : {Word.and(1n+p2, N.from(1n+p2, 1n+Nat.double(m)), N.from(1n+p2, _)) == t1 : Word(1n+p2)}; %Equal.sym(Word(1n+p2), N.from(1n+p2, 1n+Nat.double(m)), WCon{True{}, N.from(p2, m)}, Q.from.bit(True{}, m, p2)) : {Word.and(1n+p2, _, t1) == t1 : Word(1n+p2)}; %Equal.sym(Word(1n+p2), t1, WCon{False{}, N.from(p2, m)}, Q.from.bit(False{}, m, p2)) : {Word.and(1n+p2, WCon{True{}, N.from(p2, m)}, _) == _ : Word(1n+p2)}; W.con.eq(p2, False{}, Word.and(p2, N.from(p2, m), N.from(p2, m)), N.from(p2, m), Lo.and.same(p2, N.from(p2, m))))))
    case 1n++j 0n:
      Equal.sym(Word.Nil, Sd.Word.from_nat(0n, Q.times2(1n+j, Nat.double(m))), WNil{}, Dg.nil(Sd.Word.from_nat(0n, Q.times2(1n+j, Nat.double(m)))))
    case 1n++j 1n++p:
      %Q.times2.out(j, 1n+Nat.double(m)) : Clears(1n+p, _, Q.times2(1n+j, Nat.double(m)))
      %Q.times2.out(j, Nat.double(m)) : Clears(1n+p, Nat.double(Q.times2(j, 1n+Nat.double(m))), _)
      clears.even(p, Q.times2(j, 1n+Nat.double(m)), Q.times2(j, Nat.double(m)), clears(j, p, m))

# The size and the start
# ----------------------

def size(k: Nat) -> {Nt.Flat.size(k) == Q.times2(k, 1n) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      %Q.times2.out(j, 1n) : {Nat.double(Nt.Flat.size(j)) == _ : Nat}
      %size(j) : {Nat.double(Nt.Flat.size(j)) == Nat.double(_) : Nat}
      {==}

def Part(k: Nat, s: Nat) -> Nat:
  match k:
    case 0n:
      s
    case 1n+j:
      Part(j, Nt.Nat.half(s))

def part(k: Nat, +s: Nat, +h: K.Yes(Nt.Flat.is_at(k, s))) -> {Q.times2(k, Part(k, s)) == s : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      +e = K.eq.nat(Nat.double(Nt.Nat.half(s)), s, K.and.l(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(j, Nt.Nat.half(s)), h))
      %e : {Q.times2(1n+j, Part(j, Nt.Nat.half(s))) == _ : Nat}
      %Q.times2.out(j, Part(j, Nt.Nat.half(s))) : {_ == Nat.double(Nt.Nat.half(s)) : Nat}
      %part(j, Nt.Nat.half(s), K.and.r(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(j, Nt.Nat.half(s)), h)) : {Nat.double(Q.times2(j, Part(j, Nt.Nat.half(s)))) == Nat.double(_) : Nat}
      {==}

# The top
# -------

# t is 2^24, by its bits, and u is its half; z is 1, and no check may unfold these numbers
def Top(+t: Nat, +u: Nat, +z: Nat) -> Data:
  K.P2(K.P2({t == Nat.double(u) : Nat}, {u == Q.times2(23n, z) : Nat}), K.P2({U32.from_nat(t) == 16777216 : U32}, K.P2(K.Yes(N.fits(7n, z)), {U32.from_nat(Q.times2(23n, z)) == 8388608 : U32})))

# The number
# ----------

def Num(+t: Nat, +s: Nat, +k: Nat) -> Nat:
  Nat.add(Nt.Flat.code(s, k), t)

def Rest(+t: Nat, +s: Nat) -> Nat:
  Nat.add(Nat.double(s), t)

def num.rest(+t: Nat, +s: Nat, +k: Nat) -> {Num(t, s, k) == Nat.add(Rest(t, s), Nt.Flat.size(k)) : Nat}:
  %K.add.comm(Nt.Flat.size(k), Rest(t, s)) : {Num(t, s, k) == _ : Nat}
  K.add.assoc(Nt.Flat.size(k), Nat.double(s), t)

def rest.of(+t: Nat, +u: Nat, +s: Nat, e: {t == Nat.double(u) : Nat}) -> {Rest(t, s) == Nat.double(Nat.add(s, u)) : Nat}:
  %Equal.sym(Nat, t, Nat.double(u), e) : {Nat.add(Nat.double(s), _) == Nat.double(Nat.add(s, u)) : Nat}
  Equal.sym(Nat, Nat.double(Nat.add(s, u)), Te.add.of4(s, u), Dou.double.add(s, u))

def code.fits.of(+c: Nat, +f: K.Yes(N.fits(32n, c)), p: Sigma<&2, &2, Word(24n), a => {U32.from_nat(c) == Ft.Of(a) : U32}>) -> K.Yes(N.fits(24n, c)):
  (+a, e) = p
  -t1 = Sd.Word.pad(24n, 8n, a)
  +g = {Equal.trans(Nat, N.to(24n, a), N.to(32n, t1), c, Equal.sym(Nat, N.to(32n, t1), N.to(24n, a), N.to.pad(24n, 8n, a)),
    (%Equal.sym(Word(32n), t1, W.cat.of3(a), W.pad.cat(24n, 8n, a)) : {N.to(32n, _) == c : Nat};
    (%U321.to.from(c, f) : {U32.to_nat(Ft.Of(a)) == _ : Nat}; %Equal.sym(U32, U32.from_nat(c), Ft.Of(a), e) : {U32.to_nat(Ft.Of(a)) == U32.to_nat(_) : Nat}; {==}))) : {N.to(24n, a) == c : Nat}}
  %g : K.Yes(N.fits(24n, _))
  N.eq.fits(24n, N.to(24n, a), (%Q.inc.to(24n, a) : {N.to(24n, N.from(24n, N.to(24n, a))) == N.to(24n, _) : Nat}; {==}))

def code.fits(+s: Nat, +k: Nat, +h: K.Yes(Nt.Flat.fits(s, k))) -> K.Yes(N.fits(24n, Nt.Flat.code(s, k))):
  code.fits.of(Nt.Flat.code(s, k), Lm.fits(Nt.Flat.code(s, k), K.and.r((Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s)) && Te.is_lt.of3(s, k), Nt.Nat.fits(Nt.Flat.code(s, k)), h)), Ft.of(Te.from_nat.of4(s, k), Ft.fits(s, k, h)))

def num.fits(+t: Nat, +u: Nat, +s: Nat, +k: Nat, et: {t == Nat.double(u) : Nat}, +z: Nat, eu: {u == Q.times2(23n, z) : Nat}, +fz: K.Yes(N.fits(7n, z)), +h: K.Yes(Nt.Flat.fits(s, k))) -> K.Yes(N.fits(32n, Num(t, s, k))):
  U.fits.sum(Nt.Flat.code(s, k), t, 31n, N.fits.more(24n, 7n, Nt.Flat.code(s, k), code.fits(s, k, h)), (%Equal.sym(Nat, t, Nat.double(u), et) : K.Yes(N.fits(31n, _)); Q.fits.double(u, 30n, (%Equal.sym(Nat, u, Q.times2(23n, z), eu) : K.Yes(N.fits(30n, _)); Dou.fits.times2(23n, 7n, z, fz)))))

def kind.of(+x: U32, p: Sigma<&2, &2, Word(24n), a => {x == Ft.Of(a) : U32}>) -> {U32.or(16777216, x) == U32.add(x, 16777216) : U32}:
  (+a, e) = p
  -t5 = W.out(24n, a, Word.zero(24n), False{}, False{})
  -t4 = Word.adc(24n, a, Word.zero(24n), False{}, False{})
  -t3 = W.cat(24n, 8n, a, Ft.Top())
  -t2 = Word.adc(32n, W.cat.of3(a), W.cat(24n, 8n, Word.zero(24n), Ft.Top()), False{}, False{})
  -t1 = Word.adc(8n, Word.zero(8n), Ft.Top(), False{}, t5)
  %Equal.sym(U32, x, Ft.Of(a), e) : {U32.or(16777216, _) == U32.add(_, 16777216) : U32}
  %Equal.sym(U32, U32.or(16777216, Ft.Of(a)), Ft.High(a), Ft.bits(a)) : {_ == U32.add(Ft.Of(a), 16777216) : U32}
  Equal.cong(Word(32n), U32, x2 => U32{x2}, t3, t2, (%Equal.sym(Word(32n), t2, W.cat(24n, 8n, t4, t1), W.adc.cat(24n, 8n, a, Word.zero(24n), Word.zero(8n), Ft.Top(), False{}, False{})) : {t3 == _ : Word(32n)}; %Equal.sym(Word(24n), t4, a, W.adc.zero(24n, a)) : {t3 == W.cat(24n, 8n, _, t1) : Word(32n)}; %Equal.sym(Bool, t5, False{}, W.out.zero(24n, a)) : {t3 == W.cat(24n, 8n, a, Word.adc(8n, Word.zero(8n), Ft.Top(), False{}, _)) : Word(32n)}; {==}))

def kind(+t: Nat, +s: Nat, +k: Nat, e: {U32.from_nat(t) == 16777216 : U32}, +h: K.Yes(Nt.Flat.fits(s, k))) -> {Em.Flat.kind(s, k) == U.U(Num(t, s, k)) : U32}:
  +c = Nt.Flat.code(s, k)
  %Equal.sym(U32, U32.or(16777216, U32.from_nat(c)), U32.add(U32.from_nat(c), 16777216), kind.of(U32.from_nat(c), Ft.of(U32.from_nat(c), Ft.fits(s, k, h)))) : {_ == U.U(Num(t, s, k)) : U32}
  %e : {U32.add(U32.from_nat(c), _) == U.U(Num(t, s, k)) : U32}
  U.add(c, t)

# the high half of a word of that kind, that holds no pointer
def Four() -> Word(7n):
  Sd.Word.low(7n, 25n, H.bits(16))

def hi.sum(+x: U32, p: Sigma<&2, &2, Word(25n), a => {x == Tg.Kd(a) : U32}>) -> {Em.Hi(x, 16) == U32.add(U32.shln(x, 7n), 16) : U32}:
  (+a, e) = p
  -t4 = Tg.Tag(a, Word.zero(7n))
  -t3 = W.cat(7n, 25n, Four(), a)
  -t2 = Word.adc(25n, a, Word.zero(25n), False{}, False{})
  -t1 = Word.adc(32n, W.cat.of4(a), W.cat(7n, 25n, Four(), Word.zero(25n)), False{}, False{})
  %Equal.sym(U32, x, Tg.Kd(a), e) : {Em.Hi(_, 16) == U32.add(U32.shln(_, 7n), 16) : U32}
  %Equal.sym(U32, U32.shln(Tg.Kd(a), 7n), t4, Tg.kd.shl(a)) : {U32.or(_, 16) == U32.add(_, 16) : U32}
  %Equal.sym(U32, U32.or(t4, Tg.Fl(Four())), Tg.Tag(a, Four()), Tg.tag.or(a, Word.zero(7n), Four())) : {_ == U32.add(t4, 16) : U32}
  Equal.cong(Word(32n), U32, x2 => U32{x2}, t3, t1, (%Equal.sym(Word(32n), t1, W.cat(7n, 25n, Four(), t2), W.adc.cat(7n, 25n, Word.zero(7n), Four(), a, Word.zero(25n), False{}, False{})) : {t3 == _ : Word(32n)}; %Equal.sym(Word(25n), t2, a, W.adc.zero(25n, a)) : {t3 == W.cat(7n, 25n, Four(), _) : Word(32n)}; {==}))

def Up(+n: Nat) -> Nat:
  Nat.add(Q.times2(7n, n), 16n)

def hi(+t: Nat, +s: Nat, +k: Nat, +e: {U32.from_nat(t) == 16777216 : U32}, +h: K.Yes(Nt.Flat.fits(s, k))) -> {Em.Hi(Em.Flat.kind(s, k), 16) == U.U(Up(Num(t, s, k))) : U32}:
  -t2 = U.U(Up(Num(t, s, k)))
  +t1 = Em.Flat.kind(s, k)
  %Equal.sym(U32, Em.Hi(t1, 16), U32.add(U32.shln(t1, 7n), 16), hi.sum(t1, Tg.kd.of(t1, Ft.few(s, k, h)))) : {_ == t2 : U32}
  %Equal.sym(U32, t1, U.U(Num(t, s, k)), kind(t, s, k, e, h)) : {U32.add(U32.shln(_, 7n), 16) == t2 : U32}
  %Equal.sym(U32, U32.shln(U.U(Num(t, s, k)), 7n), U.U(Q.times2(7n, Num(t, s, k))), Q.u32.shl(7n, Num(t, s, k))) : {U32.add(_, 16) == t2 : U32}
  U.add(Q.times2(7n, Num(t, s, k)), 16n)

# the same for an array with the bit of one owner (flags 80)
def Eighty() -> Word(7n):
  Sd.Word.low(7n, 25n, H.bits(80))

def hi80.sum(+x: U32, p: Sigma<&2, &2, Word(25n), a => {x == Tg.Kd(a) : U32}>) -> {Em.Hi(x, 80) == U32.add(U32.shln(x, 7n), 80) : U32}:
  (+a, e) = p
  -t4 = Tg.Tag(a, Word.zero(7n))
  -t3 = Word.adc(25n, a, Word.zero(25n), False{}, False{})
  -t2 = W.cat(7n, 25n, Eighty(), a)
  -t1 = Word.adc(32n, W.cat.of4(a), W.cat(7n, 25n, Eighty(), Word.zero(25n)), False{}, False{})
  %Equal.sym(U32, x, Tg.Kd(a), e) : {Em.Hi(_, 80) == U32.add(U32.shln(_, 7n), 80) : U32}
  %Equal.sym(U32, U32.shln(Tg.Kd(a), 7n), t4, Tg.kd.shl(a)) : {U32.or(_, 80) == U32.add(_, 80) : U32}
  %Equal.sym(U32, U32.or(t4, Tg.Fl(Eighty())), Tg.Tag(a, Eighty()), Tg.tag.or(a, Word.zero(7n), Eighty())) : {_ == U32.add(t4, 80) : U32}
  Equal.cong(Word(32n), U32, x2 => U32{x2}, t2, t1, (%Equal.sym(Word(32n), t1, W.cat(7n, 25n, Eighty(), t3), W.adc.cat(7n, 25n, Word.zero(7n), Eighty(), a, Word.zero(25n), False{}, False{})) : {t2 == _ : Word(32n)}; %Equal.sym(Word(25n), t3, a, W.adc.zero(25n, a)) : {t2 == W.cat(7n, 25n, Eighty(), _) : Word(32n)}; {==}))

def Up80(+n: Nat) -> Nat:
  Nat.add(Q.times2(7n, n), 80n)

def hi80(+t: Nat, +s: Nat, +k: Nat, +e: {U32.from_nat(t) == 16777216 : U32}, +h: K.Yes(Nt.Flat.fits(s, k))) -> {Em.Hi(Em.Flat.kind(s, k), 80) == U.U(Up80(Num(t, s, k))) : U32}:
  -t2 = U.U(Up80(Num(t, s, k)))
  +t1 = Em.Flat.kind(s, k)
  %Equal.sym(U32, Em.Hi(t1, 80), U32.add(U32.shln(t1, 7n), 80), hi80.sum(t1, Tg.kd.of(t1, Ft.few(s, k, h)))) : {_ == t2 : U32}
  %Equal.sym(U32, t1, U.U(Num(t, s, k)), kind(t, s, k, e, h)) : {U32.add(U32.shln(_, 7n), 80) == t2 : U32}
  %Equal.sym(U32, U32.shln(U.U(Num(t, s, k)), 7n), U.U(Q.times2(7n, Num(t, s, k))), Q.u32.shl(7n, Num(t, s, k))) : {U32.add(_, 80) == t2 : U32}
  U.add(Q.times2(7n, Num(t, s, k)), 80n)
