# Link: the number of the kind of a flat array
# ============================================
#
# The kind is t + 2^k + 2 s, with t = 2^24. s is a multiple of 2^k, so 2^k is the lowest set bit.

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
import ../../../../Compiler/Native/proofs/limits.bend as Lm
import ./tag.bend as Tg
import ./flat.bend as Ft
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/nums.bend as Nu

# The lowest set bit
# ------------------

def nil(w: Word(0n)) -> {w == WNil{} : Word(0n)}:
  match w:
    case WNil{}:
      {==}

def and.same(n: Nat, a: Word(n)) -> {Word.and(n, a, a) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.and(p, t, t), t, and.same(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.and(p, t, t), t, and.same(p, t))

# x without its lowest set bit is r
def Clears(+w: Nat, +x: Nat, +r: Nat) -> Data:
  {Word.and(w, N.from(w, x), N.from(w, Nat.sub(x, 1n))) == N.from(w, r) : Word(w)}

def clears.none(+x: Nat, +r: Nat) -> Clears(0n, x, r):
  Equal.trans(Word(0n), Word.and(0n, N.from(0n, x), N.from(0n, Nat.sub(x, 1n))), WNil{}, N.from(0n, r), nil(Word.and(0n, N.from(0n, x), N.from(0n, Nat.sub(x, 1n)))), Equal.sym(Word(0n), N.from(0n, r), WNil{}, nil(N.from(0n, r))))

def clears.odd(w: Nat, +m: Nat) -> Clears(w, 1n+Nat.double(m), Nat.double(m)):
  match w:
    case 0n:
      clears.none(1n+Nat.double(m), Nat.double(m))
    case 1n++p:
      %Equal.sym(Nat, Nat.sub(Nat.double(m), 0n), Nat.double(m), K.sub.zero(Nat.double(m))) : {Word.and(1n+p, N.from(1n+p, 1n+Nat.double(m)), N.from(1n+p, _)) == N.from(1n+p, Nat.double(m)) : Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, 1n+Nat.double(m)), WCon{True{}, N.from(p, m)}, Q.from.bit(True{}, m, p)) : {Word.and(1n+p, _, N.from(1n+p, Nat.double(m))) == N.from(1n+p, Nat.double(m)) : Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, Nat.double(m)), WCon{False{}, N.from(p, m)}, Q.from.bit(False{}, m, p)) : {Word.and(1n+p, WCon{True{}, N.from(p, m)}, _) == _ : Word(1n+p)}
      W.con.eq(p, False{}, Word.and(p, N.from(p, m), N.from(p, m)), N.from(p, m), and.same(p, N.from(p, m)))

def clears.even(+p: Nat, x: Nat, +r: Nat, h: Clears(p, x, r)) -> Clears(1n+p, Nat.double(x), Nat.double(r)):
  match x:
    case 0n:
      %Equal.sym(Word(1n+p), N.from(1n+p, Nat.double(r)), WCon{False{}, N.from(p, r)}, Q.from.bit(False{}, r, p)) : {Word.and(1n+p, N.from(1n+p, 0n), N.from(1n+p, 0n)) == _ : Word(1n+p)}
      W.con.eq(p, False{}, Word.and(p, N.from(p, 0n), N.from(p, 0n)), N.from(p, r), h)
    case 1n++y:
      %Equal.sym(Word(1n+p), N.from(1n+p, Nat.double(r)), WCon{False{}, N.from(p, r)}, Q.from.bit(False{}, r, p)) : {Word.and(1n+p, N.from(1n+p, Nat.double(1n+y)), N.from(1n+p, 1n+Nat.double(y))) == _ : Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, Nat.double(1n+y)), WCon{False{}, N.from(p, 1n+y)}, Q.from.bit(False{}, 1n+y, p)) : {Word.and(1n+p, _, N.from(1n+p, 1n+Nat.double(y))) == WCon{False{}, N.from(p, r)} : Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, 1n+Nat.double(y)), WCon{True{}, N.from(p, y)}, Q.from.bit(True{}, y, p)) : {Word.and(1n+p, WCon{False{}, N.from(p, 1n+y)}, _) == WCon{False{}, N.from(p, r)} : Word(1n+p)}
      W.con.eq(p, False{}, Word.and(p, N.from(p, 1n+y), N.from(p, y)), N.from(p, r), (%K.sub.zero(y) : {Word.and(p, N.from(p, 1n+y), N.from(p, _)) == N.from(p, r) : Word(p)}; h))

def clears(k: Nat, w: Nat, +m: Nat) -> Clears(w, Q.times2(k, 1n+Nat.double(m)), Q.times2(k, Nat.double(m))):
  match k w:
    case 0n +w:
      clears.odd(w, m)
    case 1n++j 0n:
      clears.none(Q.times2(1n+j, 1n+Nat.double(m)), Q.times2(1n+j, Nat.double(m)))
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
      Equal.cong(Nat, Nat, x => Nat.double(x), Nt.Flat.size(j), Q.times2(j, 1n), size(j))

def Part(k: Nat, s: Nat) -> Nat:
  match k:
    case 0n:
      s
    case 1n+j:
      Part(j, Nt.Nat.half(s))

def part(k: Nat, +s: Nat, +h: {Nt.Flat.is_at(k, s) == True{} : Bool}) -> {Q.times2(k, Part(k, s)) == s : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++j:
      +e = K.eq.nat(Nat.double(Nt.Nat.half(s)), s, K.and.l(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(j, Nt.Nat.half(s)), h))
      %e : {Q.times2(1n+j, Part(j, Nt.Nat.half(s))) == _ : Nat}
      %Q.times2.out(j, Part(j, Nt.Nat.half(s))) : {_ == Nat.double(Nt.Nat.half(s)) : Nat}
      Equal.cong(Nat, Nat, x => Nat.double(x), Q.times2(j, Part(j, Nt.Nat.half(s))), Nt.Nat.half(s), part(j, Nt.Nat.half(s), K.and.r(Nat.is_eq(Nat.double(Nt.Nat.half(s)), s), Nt.Flat.is_at(j, Nt.Nat.half(s)), h)))

# The top
# -------

# t is 2^24, by its bits, and u is its half; z is 1, and no check may unfold these numbers
def Top(+t: Nat, +u: Nat, +z: Nat) -> Data:
  K.P2(K.P2({t == Nat.double(u) : Nat}, {u == Q.times2(Nu.n23(), z) : Nat}), K.P2({U32.from_nat(t) == 16777216 : U32}, K.P2({N.fits(7n, z) == True{} : Bool}, {U32.from_nat(Q.times2(Nu.n23(), z)) == 8388608 : U32})))

def top(+z: Nat, +f: {N.fits(7n, z) == True{} : Bool}, h: {U32.shln(U32.from_nat(z), Nu.n24()) == 16777216 : U32}, g: {U32.shln(U32.from_nat(z), Nu.n23()) == 8388608 : U32}) -> Top(Nat.double(Q.times2(Nu.n23(), z)), Q.times2(Nu.n23(), z), z):
  (({==}, {==}), ((%Equal.sym(Nat, Nat.double(Q.times2(Nu.n23(), z)), Q.times2(Nu.n24(), z), Q.times2.out(Nu.n23(), z)) : {U32.from_nat(_) == 16777216 : U32}; %Q.u32.shl(Nu.n24(), z) : {_ == 16777216 : U32}; h), (f, (%Q.u32.shl(Nu.n23(), z) : {_ == 8388608 : U32}; g))))

def fits.times2(k: Nat, +w: Nat, +n: Nat, +h: {N.fits(w, n) == True{} : Bool}) -> {N.fits(Nat.add(k, w), Q.times2(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++j:
      %Q.times2.out(j, n) : {N.fits(1n+Nat.add(j, w), _) == True{} : Bool}
      Q.fits.double(Q.times2(j, n), Nat.add(j, w), fits.times2(j, w, n, h))

# The number
# ----------

def Num(+t: Nat, +s: Nat, +k: Nat) -> Nat:
  Nat.add(Nt.Flat.code(s, k), t)

def Rest(+t: Nat, +s: Nat) -> Nat:
  Nat.add(Nat.double(s), t)

def num.rest(+t: Nat, +s: Nat, +k: Nat) -> {Num(t, s, k) == Nat.add(Rest(t, s), Nt.Flat.size(k)) : Nat}:
  %K.add.comm(Nt.Flat.size(k), Rest(t, s)) : {Num(t, s, k) == _ : Nat}
  K.add.assoc(Nt.Flat.size(k), Nat.double(s), t)

def double.add(+a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  A.times2.add(1n, a, b)

def rest.of(+t: Nat, +u: Nat, +s: Nat, e: {t == Nat.double(u) : Nat}) -> {Rest(t, s) == Nat.double(Nat.add(s, u)) : Nat}:
  %Equal.sym(Nat, t, Nat.double(u), e) : {Nat.add(Nat.double(s), _) == Nat.double(Nat.add(s, u)) : Nat}
  Equal.sym(Nat, Nat.double(Nat.add(s, u)), Nat.add(Nat.double(s), Nat.double(u)), double.add(s, u))

# u is a multiple of 2^k
def split(+k: Nat, +d: Nat, +u: Nat, +z: Nat, +h: {Nat.is_le(k, d) == True{} : Bool}, e: {u == Q.times2(d, z) : Nat}) -> {u == Q.times2(k, Q.times2(Nat.sub(d, k), z)) : Nat}:
  %Equal.sym(Nat, u, Q.times2(d, z), e) : {_ == Q.times2(k, Q.times2(Nat.sub(d, k), z)) : Nat}
  %A.times2.twice(Nat.sub(d, k), k, z) : {Q.times2(d, z) == _ : Nat}
  %K.add.comm(k, Nat.sub(d, k)) : {Q.times2(d, z) == Q.times2(_, z) : Nat}
  %Equal.sym(Nat, Nat.add(k, Nat.sub(d, k)), d, K.le.sub(k, d, h)) : {Q.times2(d, z) == Q.times2(_, z) : Nat}
  {==}

def times2.double(+k: Nat, +n: Nat) -> {Nat.double(Q.times2(k, n)) == Q.times2(k, Nat.double(n)) : Nat}:
  Q.times2.out(k, n)

# with M the half of the rest over 2^k
def clear.of(+t: Nat, +u: Nat, +s: Nat, +k: Nat, +w: Nat, +b: Nat, et: {t == Nat.double(u) : Nat}, eu: {u == Q.times2(k, b) : Nat}, +a: {Nt.Flat.is_at(k, s) == True{} : Bool}) -> Clears(w, Num(t, s, k), Rest(t, s)):
  +m = Nat.add(Part(k, s), b)
  +er = {(%Equal.sym(Nat, Rest(t, s), Nat.double(Nat.add(s, u)), rest.of(t, u, s, et)) : {_ == Q.times2(k, Nat.double(m)) : Nat};
    %Equal.sym(Nat, u, Q.times2(k, b), eu) : {Nat.double(Nat.add(s, _)) == Q.times2(k, Nat.double(m)) : Nat};
    %part(k, s, a) : {Nat.double(Nat.add(_, Q.times2(k, b))) == Q.times2(k, Nat.double(m)) : Nat};
    %A.times2.add(k, Part(k, s), b) : {Nat.double(_) == Q.times2(k, Nat.double(m)) : Nat};
    times2.double(k, m)) : {Rest(t, s) == Q.times2(k, Nat.double(m)) : Nat}}
  +ex = {(%Equal.sym(Nat, Num(t, s, k), Nat.add(Nt.Flat.size(k), Rest(t, s)), K.add.assoc(Nt.Flat.size(k), Nat.double(s), t)) : {_ == Q.times2(k, 1n+Nat.double(m)) : Nat};
    %Equal.sym(Nat, Rest(t, s), Q.times2(k, Nat.double(m)), er) : {Nat.add(Nt.Flat.size(k), _) == Q.times2(k, 1n+Nat.double(m)) : Nat};
    %Equal.sym(Nat, Nt.Flat.size(k), Q.times2(k, 1n), size(k)) : {Nat.add(_, Q.times2(k, Nat.double(m))) == Q.times2(k, 1n+Nat.double(m)) : Nat};
    Equal.sym(Nat, Q.times2(k, 1n+Nat.double(m)), Nat.add(Q.times2(k, 1n), Q.times2(k, Nat.double(m))), A.times2.add(k, 1n, Nat.double(m)))) : {Num(t, s, k) == Q.times2(k, 1n+Nat.double(m)) : Nat}}
  %Equal.sym(Nat, Num(t, s, k), Q.times2(k, 1n+Nat.double(m)), ex) : Clears(w, _, Rest(t, s))
  %Equal.sym(Nat, Rest(t, s), Q.times2(k, Nat.double(m)), er) : Clears(w, Q.times2(k, 1n+Nat.double(m)), _)
  clears(k, w, m)

# Its halves
# ----------

def fits.word(+w: Nat, +a: Word(w)) -> {N.fits(w, N.to(w, a)) == True{} : Bool}:
  N.eq.fits(w, N.to(w, a), Equal.cong(Word(w), Nat, x => N.to(w, x), N.from(w, N.to(w, a)), a, Q.inc.to(w, a)))

def code.fits.of(+c: Nat, +f: {N.fits(Nu.n32(), c) == True{} : Bool}, p: Sigma<&2, &2, Word(Nu.n24()), a => {U32.from_nat(c) == Ft.Of(a) : U32}>) -> {N.fits(Nu.n24(), c) == True{} : Bool}:
  (+a, +e) = p
  +g = {Equal.trans(Nat, N.to(Nu.n24(), a), N.to(Nu.n32(), Sd.Word.pad(Nu.n24(), 8n, a)), c, Equal.sym(Nat, N.to(Nu.n32(), Sd.Word.pad(Nu.n24(), 8n, a)), N.to(Nu.n24(), a), N.to.pad(Nu.n24(), 8n, a)),
    (%Equal.sym(Word(Nu.n32()), Sd.Word.pad(Nu.n24(), 8n, a), W.cat(Nu.n24(), 8n, a, Word.zero(8n)), W.pad.cat(Nu.n24(), 8n, a)) : {N.to(Nu.n32(), _) == c : Nat};
    Equal.trans(Nat, U32.to_nat(Ft.Of(a)), U32.to_nat(U32.from_nat(c)), c, Equal.cong(U32, Nat, x => U32.to_nat(x), Ft.Of(a), U32.from_nat(c), Equal.sym(U32, U32.from_nat(c), Ft.Of(a), e)), U321.to.from(c, f)))) : {N.to(Nu.n24(), a) == c : Nat}}
  %g : {N.fits(Nu.n24(), _) == True{} : Bool}
  fits.word(Nu.n24(), a)

def code.fits(+s: Nat, +k: Nat, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {N.fits(Nu.n24(), Nt.Flat.code(s, k)) == True{} : Bool}:
  code.fits.of(Nt.Flat.code(s, k), Lm.fits(Nt.Flat.code(s, k), K.and.r((Nat.is_le(k, Nt.Flat.depth()) && Nt.Flat.is_at(k, s)) && U32.is_lt(U32.from_nat(Nt.Flat.code(s, k)), 16777216), Nt.Nat.fits(Nt.Flat.code(s, k)), h)), Ft.of(U32.from_nat(Nt.Flat.code(s, k)), Ft.fits(s, k, h)))

def top.fits(+t: Nat, +u: Nat, et: {t == Nat.double(u) : Nat}, +z: Nat, eu: {u == Q.times2(Nu.n23(), z) : Nat}, +fz: {N.fits(7n, z) == True{} : Bool}) -> {N.fits(Nu.n31(), t) == True{} : Bool}:
  %Equal.sym(Nat, t, Nat.double(u), et) : {N.fits(Nu.n31(), _) == True{} : Bool}
  Q.fits.double(u, Nu.n30(), (%Equal.sym(Nat, u, Q.times2(Nu.n23(), z), eu) : {N.fits(Nu.n30(), _) == True{} : Bool}; fits.times2(Nu.n23(), 7n, z, fz)))

def num.fits(+t: Nat, +u: Nat, +s: Nat, +k: Nat, et: {t == Nat.double(u) : Nat}, +z: Nat, eu: {u == Q.times2(Nu.n23(), z) : Nat}, +fz: {N.fits(7n, z) == True{} : Bool}, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {N.fits(Nu.n32(), Num(t, s, k)) == True{} : Bool}:
  U.fits.sum(Nt.Flat.code(s, k), t, Nu.n31(), N.fits.more(Nu.n24(), 7n, Nt.Flat.code(s, k), code.fits(s, k, h)), top.fits(t, u, et, z, eu, fz))

# the kind is the number
def kind.sum(+a: Word(Nu.n24())) -> {U32.or(16777216, Ft.Of(a)) == U32.add(Ft.Of(a), 16777216) : U32}:
  %Equal.sym(U32, U32.or(16777216, Ft.Of(a)), Ft.High(a), Ft.bits(a)) : {_ == U32.add(Ft.Of(a), 16777216) : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, W.cat(Nu.n24(), 8n, a, Ft.Top()), Word.adc(Nu.n32(), W.cat(Nu.n24(), 8n, a, Word.zero(8n)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), Ft.Top()), False{}, False{}),
    (%Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), W.cat(Nu.n24(), 8n, a, Word.zero(8n)), W.cat(Nu.n24(), 8n, Word.zero(Nu.n24()), Ft.Top()), False{}, False{}),
        W.cat(Nu.n24(), 8n, Word.adc(Nu.n24(), a, Word.zero(Nu.n24()), False{}, False{}), Word.adc(8n, Word.zero(8n), Ft.Top(), False{}, W.out(Nu.n24(), a, Word.zero(Nu.n24()), False{}, False{}))),
        W.adc.cat(Nu.n24(), 8n, a, Word.zero(Nu.n24()), Word.zero(8n), Ft.Top(), False{}, False{})) : {W.cat(Nu.n24(), 8n, a, Ft.Top()) == _ : Word(Nu.n32())};
      %Equal.sym(Word(Nu.n24()), Word.adc(Nu.n24(), a, Word.zero(Nu.n24()), False{}, False{}), a, W.adc.zero(Nu.n24(), a)) : {W.cat(Nu.n24(), 8n, a, Ft.Top()) == W.cat(Nu.n24(), 8n, _, Word.adc(8n, Word.zero(8n), Ft.Top(), False{}, W.out(Nu.n24(), a, Word.zero(Nu.n24()), False{}, False{}))) : Word(Nu.n32())};
      %Equal.sym(Bool, W.out(Nu.n24(), a, Word.zero(Nu.n24()), False{}, False{}), False{}, W.out.zero(Nu.n24(), a)) : {W.cat(Nu.n24(), 8n, a, Ft.Top()) == W.cat(Nu.n24(), 8n, a, Word.adc(8n, Word.zero(8n), Ft.Top(), False{}, _)) : Word(Nu.n32())};
      {==}))

def kind.of(+x: U32, p: Sigma<&2, &2, Word(Nu.n24()), a => {x == Ft.Of(a) : U32}>) -> {U32.or(16777216, x) == U32.add(x, 16777216) : U32}:
  (+a, +e) = p
  %Equal.sym(U32, x, Ft.Of(a), e) : {U32.or(16777216, _) == U32.add(_, 16777216) : U32}
  kind.sum(a)

def kind(+t: Nat, +s: Nat, +k: Nat, e: {U32.from_nat(t) == 16777216 : U32}, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Em.Flat.kind(s, k) == U.U(Num(t, s, k)) : U32}:
  +c = Nt.Flat.code(s, k)
  %Equal.sym(U32, U32.or(16777216, U32.from_nat(c)), U32.add(U32.from_nat(c), 16777216), kind.of(U32.from_nat(c), Ft.of(U32.from_nat(c), Ft.fits(s, k, h)))) : {_ == U.U(Num(t, s, k)) : U32}
  %e : {U32.add(U32.from_nat(c), _) == U.U(Num(t, s, k)) : U32}
  U.add(c, t)

# the high half of a word of that kind, that holds no pointer
def Four() -> Word(7n):
  Sd.Word.low(7n, Nu.n25(), H.bits(16))

def hi.sum.of(+a: Word(Nu.n25())) -> {Em.Hi(Tg.Kd(a), 16) == U32.add(U32.shln(Tg.Kd(a), 7n), 16) : U32}:
  %Equal.sym(U32, U32.shln(Tg.Kd(a), 7n), Tg.Tag(a, Word.zero(7n)), Tg.kd.shl(a)) : {U32.or(_, 16) == U32.add(_, 16) : U32}
  %Equal.sym(U32, U32.or(Tg.Tag(a, Word.zero(7n)), Tg.Fl(Four())), Tg.Tag(a, Four()), Tg.tag.or(a, Word.zero(7n), Four())) : {_ == U32.add(Tg.Tag(a, Word.zero(7n)), 16) : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, W.cat(7n, Nu.n25(), Four(), a), Word.adc(Nu.n32(), W.cat(7n, Nu.n25(), Word.zero(7n), a), W.cat(7n, Nu.n25(), Four(), Word.zero(Nu.n25())), False{}, False{}),
    (%Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), W.cat(7n, Nu.n25(), Word.zero(7n), a), W.cat(7n, Nu.n25(), Four(), Word.zero(Nu.n25())), False{}, False{}), W.cat(7n, Nu.n25(), Four(), Word.adc(Nu.n25(), a, Word.zero(Nu.n25()), False{}, False{})),
        W.adc.cat(7n, Nu.n25(), Word.zero(7n), Four(), a, Word.zero(Nu.n25()), False{}, False{})) : {W.cat(7n, Nu.n25(), Four(), a) == _ : Word(Nu.n32())};
      %Equal.sym(Word(Nu.n25()), Word.adc(Nu.n25(), a, Word.zero(Nu.n25()), False{}, False{}), a, W.adc.zero(Nu.n25(), a)) : {W.cat(7n, Nu.n25(), Four(), a) == W.cat(7n, Nu.n25(), Four(), _) : Word(Nu.n32())};
      {==}))

def hi.sum(+x: U32, p: Sigma<&2, &2, Word(Nu.n25()), a => {x == Tg.Kd(a) : U32}>) -> {Em.Hi(x, 16) == U32.add(U32.shln(x, 7n), 16) : U32}:
  (+a, +e) = p
  %Equal.sym(U32, x, Tg.Kd(a), e) : {Em.Hi(_, 16) == U32.add(U32.shln(_, 7n), 16) : U32}
  hi.sum.of(a)

def Up(+n: Nat) -> Nat:
  Nat.add(Q.times2(7n, n), Nu.n16())

def hi(+t: Nat, +s: Nat, +k: Nat, +e: {U32.from_nat(t) == 16777216 : U32}, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Em.Hi(Em.Flat.kind(s, k), 16) == U.U(Up(Num(t, s, k))) : U32}:
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, k), 16), U32.add(U32.shln(Em.Flat.kind(s, k), 7n), 16), hi.sum(Em.Flat.kind(s, k), Tg.kd.of(Em.Flat.kind(s, k), Ft.few(s, k, h)))) : {_ == U.U(Up(Num(t, s, k))) : U32}
  %Equal.sym(U32, Em.Flat.kind(s, k), U.U(Num(t, s, k)), kind(t, s, k, e, h)) : {U32.add(U32.shln(_, 7n), 16) == U.U(Up(Num(t, s, k))) : U32}
  %Equal.sym(U32, U32.shln(U.U(Num(t, s, k)), 7n), U.U(Q.times2(7n, Num(t, s, k))), Q.u32.shl(7n, Num(t, s, k))) : {U32.add(_, 16) == U.U(Up(Num(t, s, k))) : U32}
  U.add(Q.times2(7n, Num(t, s, k)), Nu.n16())

# the same for an array with the bit of one owner (flags 80)
def Eighty() -> Word(7n):
  Sd.Word.low(7n, Nu.n25(), H.bits(80))

def hi80.sum.of(+a: Word(Nu.n25())) -> {Em.Hi(Tg.Kd(a), 80) == U32.add(U32.shln(Tg.Kd(a), 7n), 80) : U32}:
  %Equal.sym(U32, U32.shln(Tg.Kd(a), 7n), Tg.Tag(a, Word.zero(7n)), Tg.kd.shl(a)) : {U32.or(_, 80) == U32.add(_, 80) : U32}
  %Equal.sym(U32, U32.or(Tg.Tag(a, Word.zero(7n)), Tg.Fl(Eighty())), Tg.Tag(a, Eighty()), Tg.tag.or(a, Word.zero(7n), Eighty())) : {_ == U32.add(Tg.Tag(a, Word.zero(7n)), 80) : U32}
  Equal.cong(Word(Nu.n32()), U32, x => U32{x}, W.cat(7n, Nu.n25(), Eighty(), a), Word.adc(Nu.n32(), W.cat(7n, Nu.n25(), Word.zero(7n), a), W.cat(7n, Nu.n25(), Eighty(), Word.zero(Nu.n25())), False{}, False{}),
    (%Equal.sym(Word(Nu.n32()), Word.adc(Nu.n32(), W.cat(7n, Nu.n25(), Word.zero(7n), a), W.cat(7n, Nu.n25(), Eighty(), Word.zero(Nu.n25())), False{}, False{}), W.cat(7n, Nu.n25(), Eighty(), Word.adc(Nu.n25(), a, Word.zero(Nu.n25()), False{}, False{})),
        W.adc.cat(7n, Nu.n25(), Word.zero(7n), Eighty(), a, Word.zero(Nu.n25()), False{}, False{})) : {W.cat(7n, Nu.n25(), Eighty(), a) == _ : Word(Nu.n32())};
      %Equal.sym(Word(Nu.n25()), Word.adc(Nu.n25(), a, Word.zero(Nu.n25()), False{}, False{}), a, W.adc.zero(Nu.n25(), a)) : {W.cat(7n, Nu.n25(), Eighty(), a) == W.cat(7n, Nu.n25(), Eighty(), _) : Word(Nu.n32())};
      {==}))

def hi80.sum(+x: U32, p: Sigma<&2, &2, Word(Nu.n25()), a => {x == Tg.Kd(a) : U32}>) -> {Em.Hi(x, 80) == U32.add(U32.shln(x, 7n), 80) : U32}:
  (+a, +e) = p
  %Equal.sym(U32, x, Tg.Kd(a), e) : {Em.Hi(_, 80) == U32.add(U32.shln(_, 7n), 80) : U32}
  hi80.sum.of(a)

def Up80(+n: Nat) -> Nat:
  Nat.add(Q.times2(7n, n), Nu.n80())

def hi80(+t: Nat, +s: Nat, +k: Nat, +e: {U32.from_nat(t) == 16777216 : U32}, +h: {Nt.Flat.fits(s, k) == True{} : Bool}) -> {Em.Hi(Em.Flat.kind(s, k), 80) == U.U(Up80(Num(t, s, k))) : U32}:
  %Equal.sym(U32, Em.Hi(Em.Flat.kind(s, k), 80), U32.add(U32.shln(Em.Flat.kind(s, k), 7n), 80), hi80.sum(Em.Flat.kind(s, k), Tg.kd.of(Em.Flat.kind(s, k), Ft.few(s, k, h)))) : {_ == U.U(Up80(Num(t, s, k))) : U32}
  %Equal.sym(U32, Em.Flat.kind(s, k), U.U(Num(t, s, k)), kind(t, s, k, e, h)) : {U32.add(U32.shln(_, 7n), 80) == U.U(Up80(Num(t, s, k))) : U32}
  %Equal.sym(U32, U32.shln(U.U(Num(t, s, k)), 7n), U.U(Q.times2(7n, Num(t, s, k))), Q.u32.shl(7n, Num(t, s, k))) : {U32.add(_, 80) == U.U(Up80(Num(t, s, k))) : U32}
  U.add(Q.times2(7n, Num(t, s, k)), Nu.n80())
