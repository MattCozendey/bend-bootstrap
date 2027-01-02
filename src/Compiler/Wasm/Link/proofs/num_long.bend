# Link: sizes that stop at 2^26
# =============================
#
# The linker counts the bytes of full names up to 2^26. So it is the same whether one adds
# the sizes and stops then, or stops at each step (add). Below 2^26 the size is exact.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/limits.bend as L
import ../../../../Shared/proofs/sums.bend as Su
import ../impl.bend as Lk
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/split.bend as By
import ../../../../Shared/proofs/bools.bend as Bo

# n is less than 2^26
def Few(+n: Nat) -> Bool:
  N.fits(26n, n)

# Words
# -----

# the number that is lo in its lowest 26 bits, and hi in the other 6
def Two(lo: Word(26n), hi: Word(6n)) -> U32:
  U32{W.cat(26n, 6n, lo, hi)}

# 2^26 is 1 in the bits from 26 on
def One() -> Word(6n):
  WCon{True{}, Word.zero(5n)}

def few.is(+n: Nat, h: K.Yes(Few(n))) -> {Su.U(n) == Two(N.from(26n, n), Word.zero(6n)) : U32}:
  %W.pad.cat(26n, 6n, N.from(26n, n)) : {Su.U(n) == U32{_} : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(26n, 6n, N.from(26n, n)), N.from(32n, n), N.pad(n, 26n, 6n, h)) : {Su.U(n) == U32{_} : U32}
  N.u32.from(n)

# the high bits of a number that is less than 2^26
def hi.if(b: Bool, c: Cmp, +t: Word(5n), +lo: Word(26n), ec: {Word.cmp(5n, t, Word.zero(5n)) == c : Cmp}, h: K.Yes(Cmp.is_lt(W.seq(Word.cmp.fin(b, True{}, c), Word.cmp(26n, lo, Word.zero(26n)))))) -> {WCon{b, t} == Word.zero(6n) : Word(6n)}:
  match b c:
    case _ LT{}:
      K.ft({WCon{b, t} == Word.zero(6n) : Word(6n)}, (%ec : K.No(Cmp.is_lt(_)); W.lt.zero(5n, t)))
    case False{} EQ{}:
      W.con.eq(5n, b, t, Word.zero(5n), W.eq.word(5n, t, Word.zero(5n), ec))
    case True{} EQ{}:
      K.ft({WCon{b, t} == Word.zero(6n) : Word(6n)}, (%h : K.No(_); W.lt.zero(26n, lo)))
    case _ GT{}:
      K.ff({WCon{b, t} == Word.zero(6n) : Word(6n)}, h)

# a number that is less than 2^26
def lt.few(u: U32, h: K.Yes(U32.is_lt(u, 67108864))) -> K.Yes(Few(U32.to_nat(u))):
  match u:
    case U32{+w}:
      +lo = Sd.Word.low(26n, 6n, w)
      +hi = Sd.Word.high(26n, 6n, w)
      %W.cat.eta(26n, 6n, w) : K.Yes(Few(U32.to_nat(U32{_})))
      %Equal.sym(Word(6n), hi, Word.zero(6n), {\{WCon: b => +t => h2 => hi.if(b, Word.cmp(5n, t, Word.zero(5n)), t, lo, {==}, h2); \{}} : @hi2: Word(6n) -> @h2: K.Yes(Cmp.is_lt(W.seq(Word.cmp(6n, hi2, One()), Word.cmp(26n, lo, Word.zero(26n))))) -> {hi2 == Word.zero(6n) : Word(6n)}}(hi, (%W.cmp.cat(26n, 6n, lo, Word.zero(26n), hi, One()) : K.Yes(Cmp.is_lt(_)); (%Equal.sym(Word(32n), W.cat(26n, 6n, lo, hi), w, W.cat.eta(26n, 6n, w)) : K.Yes(U32.is_lt(U32{_}, 67108864)); h)))) : K.Yes(Few(U32.to_nat(Two(lo, _))))
      %W.pad.cat(26n, 6n, lo) : K.Yes(Few(N.to(32n, _)))
      %Equal.sym(Nat, N.to(32n, Sd.Word.pad(26n, 6n, lo)), N.to(26n, lo), N.to.pad(26n, 6n, lo)) : K.Yes(Few(_))
      Dou.fits.to(26n, lo)

def fits.few(+n: Nat, h: K.Yes(Few(n))) -> K.Yes(Nt.Nat.fits(n)):
  L.fits.back(n, N.fits.more(26n, 6n, n, h))

def of.fits(+n: Nat, h: K.Yes(Nt.Nat.fits(n))) -> {Lk.Long.of(n) == U32.min(Su.U(n), 67108864) : U32}:
  %Equal.sym(Bool, Nt.Nat.fits(n), True{}, h) : {Lk.Long.if(_, Su.U(n)) == U32.min(Su.U(n), 67108864) : U32}
  {==}

# FACT: a size of fewer than 2^26 is exact
def few(+n: Nat, +h: K.Yes(Few(n))) -> {Lk.Long.of(n) == Su.U(n) : U32}:
  %Ord.min.lt(Su.U(n), 67108864, (+a = N.from(26n, n); %Equal.sym(U32, Su.U(n), Two(a, Word.zero(6n)), few.is(n, h)) : K.Yes(U32.is_lt(_, 67108864)); %Equal.sym(Cmp, Word.cmp(32n, W.cat(26n, 6n, a, Word.zero(6n)), W.cat(26n, 6n, Word.zero(26n), One())), W.seq(Word.cmp(6n, Word.zero(6n), One()), Word.cmp(26n, a, Word.zero(26n))), W.cmp.cat(26n, 6n, a, Word.zero(26n), Word.zero(6n), One())) : K.Yes(Cmp.is_lt(_)); {==})) : {Lk.Long.of(n) == _ : U32}
  of.fits(n, fits.few(n, h))

# FACT: any other one is 2^26
def many(+n: Nat, +h: K.No(Few(n))) -> {Lk.Long.of(n) == 67108864 : U32}:
  By.bool.of(Nt.Nat.fits(n), b => {Lk.Long.if(b, Su.U(n)) == 67108864 : U32}, +hb => Ord.min.no(Su.U(n), 67108864, By.bool.of(U32.is_lt(Su.U(n), 67108864), b2 => K.No(b2), e => (%h : {True{} == _ : Bool}; Equal.sym(Bool, Few(n), True{}, (%U321.to.from(n, L.fits(n, hb)) : K.Yes(Few(_)); lt.few(Su.U(n), e)))), e => {==})), hb => {==})
# Sums
# ----


def one.big(+x: Word(26n)) -> K.No(U32.is_lt(Two(x, One()), 67108864)):
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(26n, 6n, x, One()), W.cat(26n, 6n, Word.zero(26n), One())), W.seq(Word.cmp(6n, One(), One()), Word.cmp(26n, x, Word.zero(26n))), W.cmp.cat(26n, 6n, x, Word.zero(26n), One(), One())) : K.No(Cmp.is_lt(_))
  W.lt.zero(26n, x)

# FACT: one can stop at each step
def add(+a: Nat, +b: Nat) -> {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == Lk.Long.of(Nat.add(a, b)) : U32}:
  +t4 = N.from(26n, b)
  +t3 = N.from(26n, a)
  -t2 = Lk.Long.of(Nat.add(a, b))
  -t1 = Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b))
  By.bool.of(Few(a), p => {t1 == t2 : U32}, +ha => By.bool.of(Few(b), q => {t1 == t2 : U32}, +hb => (%Equal.sym(U32, Lk.Long.of(a), Su.U(a), few(a, ha)) : {Lk.Long.add(_, Lk.Long.of(b)) == t2 : U32}; %Equal.sym(U32, Lk.Long.of(b), Su.U(b), few(b, hb)) : {Lk.Long.add(Su.U(a), _) == t2 : U32}; %Equal.sym(U32, U32.add(Su.U(a), Su.U(b)), Su.U(Nat.add(a, b)), Su.add(a, b)) : {U32.min(_, 67108864) == t2 : U32}; Equal.sym(U32, t2, U32.min(Su.U(Nat.add(a, b)), 67108864), of.fits(Nat.add(a, b), L.fits.back(Nat.add(a, b), N.fits.more(27n, 5n, Nat.add(a, b), Su.fits.sum(a, b, 26n, ha, hb)))))), +hb => (+n = Nat.add(a, b); %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, Bo.not.in(Few(n), Few(b), e => N.fits.part(a, 26n, b, e), hb))) : {t1 == _ : U32}; %Equal.sym(U32, Lk.Long.of(b), 67108864, many(b, hb)) : {Lk.Long.add(Lk.Long.of(a), _) == 67108864 : U32}; %Equal.sym(U32, Lk.Long.of(a), Two(t3, Word.zero(6n)), (%few.is(a, ha) : {Lk.Long.of(a) == _ : U32}; few(a, ha))) : {Lk.Long.add(_, 67108864) == 67108864 : U32}; %Equal.sym(U32, U32.add(Two(t3, Word.zero(6n)), 67108864), Two(t3, One()), (-t5 = W.cat(26n, 6n, t3, One()); -t4 = W.out(26n, t3, Word.zero(26n), False{}, False{}); -t32 = Word.adc(26n, t3, Word.zero(26n), False{}, False{}); -t2 = Word.adc(6n, Word.zero(6n), One(), False{}, t4); -t1 = Word.adc(32n, W.cat(26n, 6n, t3, Word.zero(6n)), W.cat(26n, 6n, Word.zero(26n), One()), False{}, False{}); %Equal.trans(Word(32n), t1, W.cat(26n, 6n, t32, t2), t5, W.adc.cat(26n, 6n, t3, Word.zero(26n), Word.zero(6n), One(), False{}, False{}), (%Equal.sym(Word(26n), t32, t3, W.adc.zero(26n, t3)) : {W.cat(26n, 6n, _, t2) == t5 : Word(32n)}; (%Equal.sym(Bool, t4, False{}, W.out.zero(26n, t3)) : {W.cat(26n, 6n, t3, Word.adc(6n, Word.zero(6n), One(), False{}, _)) == t5 : Word(32n)}; {==}))) : {U32{t1} == U32{_} : U32}; {==})) : {U32.min(_, 67108864) == 67108864 : U32}; Ord.min.no(Two(t3, One()), 67108864, one.big(t3)))), +ha => By.bool.of(Few(b), q => {t1 == t2 : U32}, +hb => (+n = Nat.add(a, b); %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, Bo.not.in(Few(n), Few(a), e => N.fits.add(26n, a, b, e), ha))) : {t1 == _ : U32}; %Equal.sym(U32, Lk.Long.of(a), 67108864, many(a, ha)) : {Lk.Long.add(_, Lk.Long.of(b)) == 67108864 : U32}; %Equal.sym(U32, Lk.Long.of(b), Two(t4, Word.zero(6n)), (%few.is(b, hb) : {Lk.Long.of(b) == _ : U32}; few(b, hb))) : {Lk.Long.add(67108864, _) == 67108864 : U32}; %Equal.sym(U32, U32.add(67108864, Two(t4, Word.zero(6n))), Two(t4, One()), (-t5 = W.cat(26n, 6n, t4, One()); -t42 = W.out(26n, Word.zero(26n), t4, False{}, False{}); -t3 = Word.adc(26n, Word.zero(26n), t4, False{}, False{}); -t2 = Word.adc(6n, One(), Word.zero(6n), False{}, t42); -t1 = Word.adc(32n, W.cat(26n, 6n, Word.zero(26n), One()), W.cat(26n, 6n, t4, Word.zero(6n)), False{}, False{}); %Equal.trans(Word(32n), t1, W.cat(26n, 6n, t3, t2), t5, W.adc.cat(26n, 6n, Word.zero(26n), t4, One(), Word.zero(6n), False{}, False{}), (%Equal.sym(Word(26n), t3, t4, N.zero.add(26n, t4)) : {W.cat(26n, 6n, _, t2) == t5 : Word(32n)}; (%Equal.sym(Bool, t42, False{}, W.out.none(26n, t4)) : {W.cat(26n, 6n, t4, Word.adc(6n, One(), Word.zero(6n), False{}, _)) == t5 : Word(32n)}; {==}))) : {U32{t1} == U32{_} : U32}; {==})) : {U32.min(_, 67108864) == 67108864 : U32}; Ord.min.no(Two(t4, One()), 67108864, one.big(t4))), hb => (+n = Nat.add(a, b); %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, Bo.not.in(Few(n), Few(a), e => N.fits.add(26n, a, b, e), ha))) : {t1 == _ : U32}; %Equal.sym(U32, Lk.Long.of(a), 67108864, many(a, ha)) : {Lk.Long.add(_, Lk.Long.of(b)) == 67108864 : U32}; %Equal.sym(U32, Lk.Long.of(b), 67108864, many(b, hb)) : {Lk.Long.add(67108864, _) == 67108864 : U32}; {==})))
