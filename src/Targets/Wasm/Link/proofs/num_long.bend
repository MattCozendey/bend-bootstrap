# Link: sizes that stop at 2^26
# =============================
#
# The linker counts the bytes of full names up to 2^26. So it is the same whether one adds
# the sizes and stops then, or stops at each step (add). Below 2^26 the size is exact.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Compiler/Native/proofs/limits.bend as L
import ../../../../Shared/proofs/sums.bend as Su
import ../impl.bend as Lk
import ../../../shared/proofs/label_nums.bend as Ln
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/order.bend as Ord
import ../../../../Shared/proofs/nums.bend as Nu

def U(n: Nat) -> U32:
  U32.from_nat(n)

# n is less than 2^26
def Few(+n: Nat) -> Bool:
  N.fits(Nu.n26(), n)

# Words
# -----

# the number that is lo in its lowest 26 bits, and hi in the other 6
def Two(lo: Word(Nu.n26()), hi: Word(6n)) -> U32:
  U32{W.cat(Nu.n26(), 6n, lo, hi)}

# 2^26 is 1 in the bits from 26 on
def One() -> Word(6n):
  WCon{True{}, Word.zero(5n)}

def few.is(+n: Nat, h: {Few(n) == True{} : Bool}) -> {U(n) == Two(N.from(Nu.n26(), n), Word.zero(6n)) : U32}:
  Equal.trans(U32, U(n), U32{N.from(Nu.n32(), n)}, Two(N.from(Nu.n26(), n), Word.zero(6n)), N.u32.from(n),
    Equal.cong(Word(Nu.n32()), U32, x => U32{x}, N.from(Nu.n32(), n), W.cat(Nu.n26(), 6n, N.from(Nu.n26(), n), Word.zero(6n)),
      Equal.trans(Word(Nu.n32()), N.from(Nu.n32(), n), Sd.Word.pad(Nu.n26(), 6n, N.from(Nu.n26(), n)), W.cat(Nu.n26(), 6n, N.from(Nu.n26(), n), Word.zero(6n)),
        Equal.sym(Word(Nu.n32()), Sd.Word.pad(Nu.n26(), 6n, N.from(Nu.n26(), n)), N.from(Nu.n32(), n), N.pad(n, Nu.n26(), 6n, h)), W.pad.cat(Nu.n26(), 6n, N.from(Nu.n26(), n)))))

def few.lt(+n: Nat, h: {Few(n) == True{} : Bool}) -> {U32.is_lt(U(n), 67108864) == True{} : Bool}:
  +a = N.from(Nu.n26(), n)
  %Equal.sym(U32, U(n), Two(a, Word.zero(6n)), few.is(n, h)) : {U32.is_lt(_, 67108864) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n26(), 6n, a, Word.zero(6n)), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), One())), W.seq(Word.cmp(6n, Word.zero(6n), One()), Word.cmp(Nu.n26(), a, Word.zero(Nu.n26()))), W.cmp.cat(Nu.n26(), 6n, a, Word.zero(Nu.n26()), Word.zero(6n), One())) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# the high bits of a number that is less than 2^26
def hi.if(b: Bool, c: Cmp, +t: Word(5n), +lo: Word(Nu.n26()), ec: {Word.cmp(5n, t, Word.zero(5n)) == c : Cmp}, h: {Cmp.is_lt(W.seq(Word.cmp.fin(b, True{}, c), Word.cmp(Nu.n26(), lo, Word.zero(Nu.n26())))) == True{} : Bool}) -> {WCon{b, t} == Word.zero(6n) : Word(6n)}:
  match b c:
    case _ LT{}:
      K.ft({WCon{b, t} == Word.zero(6n) : Word(6n)}, (%ec : {Cmp.is_lt(_) == False{} : Bool}; Ln.not.zero(5n, t)))
    case False{} EQ{}:
      W.con.eq(5n, False{}, t, Word.zero(5n), W.eq.word(5n, t, Word.zero(5n), ec))
    case True{} EQ{}:
      K.ft({WCon{True{}, t} == Word.zero(6n) : Word(6n)}, (%h : {_ == False{} : Bool}; Ln.not.zero(Nu.n26(), lo)))
    case _ GT{}:
      K.ff({WCon{b, t} == Word.zero(6n) : Word(6n)}, h)

def hi.zero(hi: Word(6n), +lo: Word(Nu.n26()), h: {Cmp.is_lt(W.seq(Word.cmp(6n, hi, One()), Word.cmp(Nu.n26(), lo, Word.zero(Nu.n26())))) == True{} : Bool}) -> {hi == Word.zero(6n) : Word(6n)}:
  match hi:
    case WCon{+b, +t}:
      hi.if(b, Word.cmp(5n, t, Word.zero(5n)), t, lo, {==}, h)

def two.fits(+lo: Word(Nu.n26())) -> {Few(U32.to_nat(Two(lo, Word.zero(6n)))) == True{} : Bool}:
  %W.pad.cat(Nu.n26(), 6n, lo) : {Few(N.to(Nu.n32(), _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(Nu.n32(), Sd.Word.pad(Nu.n26(), 6n, lo)), N.to(Nu.n26(), lo), N.to.pad(Nu.n26(), 6n, lo)) : {Few(_) == True{} : Bool}
  Dou.fits.to(Nu.n26(), lo)

def lt.two(+lo: Word(Nu.n26()), +hi: Word(6n), h: {U32.is_lt(Two(lo, hi), 67108864) == True{} : Bool}) -> {Few(U32.to_nat(Two(lo, hi))) == True{} : Bool}:
  %Equal.sym(Word(6n), hi, Word.zero(6n), hi.zero(hi, lo, (%W.cmp.cat(Nu.n26(), 6n, lo, Word.zero(Nu.n26()), hi, One()) : {Cmp.is_lt(_) == True{} : Bool}; h))) : {Few(U32.to_nat(Two(lo, _))) == True{} : Bool}
  two.fits(lo)

# a number that is less than 2^26
def lt.few(u: U32, h: {U32.is_lt(u, 67108864) == True{} : Bool}) -> {Few(U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      +lo = Sd.Word.low(Nu.n26(), 6n, w)
      +hi = Sd.Word.high(Nu.n26(), 6n, w)
      %W.cat.eta(Nu.n26(), 6n, w) : {Few(U32.to_nat(U32{_})) == True{} : Bool}
      lt.two(lo, hi, (%Equal.sym(Word(Nu.n32()), W.cat(Nu.n26(), 6n, lo, hi), w, W.cat.eta(Nu.n26(), 6n, w)) : {U32.is_lt(U32{_}, 67108864) == True{} : Bool}; h))

def fits.few(+n: Nat, h: {Few(n) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  L.fits.back(n, N.fits.more(Nu.n26(), 6n, n, h))

def of.fits(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {Lk.Long.of(n) == U32.min(U(n), 67108864) : U32}:
  %Equal.sym(Bool, Nt.Nat.fits(n), True{}, h) : {Lk.Long.if(_, U(n)) == U32.min(U(n), 67108864) : U32}
  {==}

# FACT: a size of fewer than 2^26 is exact
def few(+n: Nat, +h: {Few(n) == True{} : Bool}) -> {Lk.Long.of(n) == U(n) : U32}:
  Equal.trans(U32, Lk.Long.of(n), U32.min(U(n), 67108864), U(n), of.fits(n, fits.few(n, h)), Ord.min.lt(U(n), 67108864, few.lt(n, h)))

def not.if(b: Bool, +n: Nat, +hb: {Nt.Nat.fits(n) == True{} : Bool}, +h: {Few(n) == False{} : Bool}, e: {U32.is_lt(U(n), 67108864) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Few(n), False{}, Equal.sym(Bool, Few(n), True{}, (%U321.to.from(n, L.fits(n, hb)) : {Few(_) == True{} : Bool}; lt.few(U(n), e))), h)
    case False{}:
      {==}

def many.if(b: Bool, +n: Nat, +hb: {Nt.Nat.fits(n) == b : Bool}, +h: {Few(n) == False{} : Bool}) -> {Lk.Long.if(b, U(n)) == 67108864 : U32}:
  match b:
    case True{}:
      Ord.min.no(U(n), 67108864, not.if(U32.is_lt(U(n), 67108864), n, hb, h, {==}))
    case False{}:
      {==}

# FACT: any other one is 2^26
def many(+n: Nat, +h: {Few(n) == False{} : Bool}) -> {Lk.Long.of(n) == 67108864 : U32}:
  many.if(Nt.Nat.fits(n), n, {==}, h)

# Sums
# ----

def out.left(n: Nat, b: Word(n)) -> {W.out(n, Word.zero(n), b, False{}, False{}) == False{} : Bool}:
  match n b:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      out.left(p, t)
    case 1n+p WCon{True{}, t}:
      out.left(p, t)

# 2^26 and a small number
def add.two(+x: Word(Nu.n26())) -> {U32.add(Two(x, Word.zero(6n)), 67108864) == Two(x, One()) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.adc(Nu.n32(), W.cat(Nu.n26(), 6n, x, Word.zero(6n)), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), One()), False{}, False{}), W.cat(Nu.n26(), 6n, x, One()),
    Equal.trans(Word(Nu.n32()), Word.adc(Nu.n32(), W.cat(Nu.n26(), 6n, x, Word.zero(6n)), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), One()), False{}, False{}),
      W.cat(Nu.n26(), 6n, Word.adc(Nu.n26(), x, Word.zero(Nu.n26()), False{}, False{}), Word.adc(6n, Word.zero(6n), One(), False{}, W.out(Nu.n26(), x, Word.zero(Nu.n26()), False{}, False{}))), W.cat(Nu.n26(), 6n, x, One()),
      W.adc.cat(Nu.n26(), 6n, x, Word.zero(Nu.n26()), Word.zero(6n), One(), False{}, False{}),
      (%Equal.sym(Word(Nu.n26()), Word.adc(Nu.n26(), x, Word.zero(Nu.n26()), False{}, False{}), x, W.adc.zero(Nu.n26(), x)) : {W.cat(Nu.n26(), 6n, _, Word.adc(6n, Word.zero(6n), One(), False{}, W.out(Nu.n26(), x, Word.zero(Nu.n26()), False{}, False{}))) == W.cat(Nu.n26(), 6n, x, One()) : Word(Nu.n32())};
       (%Equal.sym(Bool, W.out(Nu.n26(), x, Word.zero(Nu.n26()), False{}, False{}), False{}, W.out.zero(Nu.n26(), x)) : {W.cat(Nu.n26(), 6n, x, Word.adc(6n, Word.zero(6n), One(), False{}, _)) == W.cat(Nu.n26(), 6n, x, One()) : Word(Nu.n32())}; {==}))))

def two.add(+x: Word(Nu.n26())) -> {U32.add(67108864, Two(x, Word.zero(6n))) == Two(x, One()) : U32}:
  Equal.cong(Word(Nu.n32()), U32, w => U32{w}, Word.adc(Nu.n32(), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), One()), W.cat(Nu.n26(), 6n, x, Word.zero(6n)), False{}, False{}), W.cat(Nu.n26(), 6n, x, One()),
    Equal.trans(Word(Nu.n32()), Word.adc(Nu.n32(), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), One()), W.cat(Nu.n26(), 6n, x, Word.zero(6n)), False{}, False{}),
      W.cat(Nu.n26(), 6n, Word.adc(Nu.n26(), Word.zero(Nu.n26()), x, False{}, False{}), Word.adc(6n, One(), Word.zero(6n), False{}, W.out(Nu.n26(), Word.zero(Nu.n26()), x, False{}, False{}))), W.cat(Nu.n26(), 6n, x, One()),
      W.adc.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), x, One(), Word.zero(6n), False{}, False{}),
      (%Equal.sym(Word(Nu.n26()), Word.adc(Nu.n26(), Word.zero(Nu.n26()), x, False{}, False{}), x, N.zero.add(Nu.n26(), x)) : {W.cat(Nu.n26(), 6n, _, Word.adc(6n, One(), Word.zero(6n), False{}, W.out(Nu.n26(), Word.zero(Nu.n26()), x, False{}, False{}))) == W.cat(Nu.n26(), 6n, x, One()) : Word(Nu.n32())};
       (%Equal.sym(Bool, W.out(Nu.n26(), Word.zero(Nu.n26()), x, False{}, False{}), False{}, out.left(Nu.n26(), x)) : {W.cat(Nu.n26(), 6n, x, Word.adc(6n, One(), Word.zero(6n), False{}, _)) == W.cat(Nu.n26(), 6n, x, One()) : Word(Nu.n32())}; {==}))))

def one.big(+x: Word(Nu.n26())) -> {U32.is_lt(Two(x, One()), 67108864) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(Nu.n32(), W.cat(Nu.n26(), 6n, x, One()), W.cat(Nu.n26(), 6n, Word.zero(Nu.n26()), One())), W.seq(Word.cmp(6n, One(), One()), Word.cmp(Nu.n26(), x, Word.zero(Nu.n26()))), W.cmp.cat(Nu.n26(), 6n, x, Word.zero(Nu.n26()), One(), One())) : {Cmp.is_lt(_) == False{} : Bool}
  Ln.not.zero(Nu.n26(), x)

def not.few(b: Bool, -c: Bool, f: {b == True{} : Bool} -> {c == True{} : Bool}, h: {c == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, c, False{}, Equal.sym(Bool, c, True{}, f({==})), h)
    case False{}:
      {==}

def add.if(p: Bool, q: Bool, +a: Nat, +b: Nat, +ha: {Few(a) == p : Bool}, +hb: {Few(b) == q : Bool}) -> {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == Lk.Long.of(Nat.add(a, b)) : U32}:
  match p q:
    case True{} True{}:
      %Equal.sym(U32, Lk.Long.of(a), U(a), few(a, ha)) : {Lk.Long.add(_, Lk.Long.of(b)) == Lk.Long.of(Nat.add(a, b)) : U32}
      %Equal.sym(U32, Lk.Long.of(b), U(b), few(b, hb)) : {Lk.Long.add(U(a), _) == Lk.Long.of(Nat.add(a, b)) : U32}
      %Equal.sym(U32, U32.add(U(a), U(b)), U(Nat.add(a, b)), Su.add(a, b)) : {U32.min(_, 67108864) == Lk.Long.of(Nat.add(a, b)) : U32}
      Equal.sym(U32, Lk.Long.of(Nat.add(a, b)), U32.min(U(Nat.add(a, b)), 67108864), of.fits(Nat.add(a, b), L.fits.back(Nat.add(a, b), N.fits.more(Nu.n27(), 5n, Nat.add(a, b), Su.fits.sum(a, b, Nu.n26(), ha, hb)))))
    case True{} False{}:
      +n = Nat.add(a, b)
      %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, not.few(Few(n), Few(b), e => N.fits.part(a, Nu.n26(), b, e), hb))) : {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == _ : U32}
      %Equal.sym(U32, Lk.Long.of(b), 67108864, many(b, hb)) : {Lk.Long.add(Lk.Long.of(a), _) == 67108864 : U32}
      %Equal.sym(U32, Lk.Long.of(a), Two(N.from(Nu.n26(), a), Word.zero(6n)), Equal.trans(U32, Lk.Long.of(a), U(a), Two(N.from(Nu.n26(), a), Word.zero(6n)), few(a, ha), few.is(a, ha))) : {Lk.Long.add(_, 67108864) == 67108864 : U32}
      %Equal.sym(U32, U32.add(Two(N.from(Nu.n26(), a), Word.zero(6n)), 67108864), Two(N.from(Nu.n26(), a), One()), add.two(N.from(Nu.n26(), a))) : {U32.min(_, 67108864) == 67108864 : U32}
      Ord.min.no(Two(N.from(Nu.n26(), a), One()), 67108864, one.big(N.from(Nu.n26(), a)))
    case False{} True{}:
      +n = Nat.add(a, b)
      %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, not.few(Few(n), Few(a), e => N.fits.add(Nu.n26(), a, b, e), ha))) : {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == _ : U32}
      %Equal.sym(U32, Lk.Long.of(a), 67108864, many(a, ha)) : {Lk.Long.add(_, Lk.Long.of(b)) == 67108864 : U32}
      %Equal.sym(U32, Lk.Long.of(b), Two(N.from(Nu.n26(), b), Word.zero(6n)), Equal.trans(U32, Lk.Long.of(b), U(b), Two(N.from(Nu.n26(), b), Word.zero(6n)), few(b, hb), few.is(b, hb))) : {Lk.Long.add(67108864, _) == 67108864 : U32}
      %Equal.sym(U32, U32.add(67108864, Two(N.from(Nu.n26(), b), Word.zero(6n))), Two(N.from(Nu.n26(), b), One()), two.add(N.from(Nu.n26(), b))) : {U32.min(_, 67108864) == 67108864 : U32}
      Ord.min.no(Two(N.from(Nu.n26(), b), One()), 67108864, one.big(N.from(Nu.n26(), b)))
    case False{} False{}:
      +n = Nat.add(a, b)
      %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, not.few(Few(n), Few(a), e => N.fits.add(Nu.n26(), a, b, e), ha))) : {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == _ : U32}
      %Equal.sym(U32, Lk.Long.of(a), 67108864, many(a, ha)) : {Lk.Long.add(_, Lk.Long.of(b)) == 67108864 : U32}
      %Equal.sym(U32, Lk.Long.of(b), 67108864, many(b, hb)) : {Lk.Long.add(67108864, _) == 67108864 : U32}
      {==}

# FACT: one can stop at each step
def add(+a: Nat, +b: Nat) -> {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == Lk.Long.of(Nat.add(a, b)) : U32}:
  add.if(Few(a), Few(b), a, b, {==}, {==})

def exact.if(b: Bool, +n: Nat, +hb: {Few(n) == b : Bool}, h: {U32.is_lt(Lk.Long.of(n), 67108864) == True{} : Bool}) -> {U32.to_nat(Lk.Long.of(n)) == n : Nat}:
  match b:
    case True{}:
      %Equal.sym(U32, Lk.Long.of(n), U(n), few(n, hb)) : {U32.to_nat(_) == n : Nat}
      U321.to.from(n, L.fits(n, fits.few(n, hb)))
    case False{}:
      K.ff({U32.to_nat(Lk.Long.of(n)) == n : Nat}, (%many(n, hb) : {U32.is_lt(_, 67108864) == True{} : Bool}; h))

# FACT: a size that did not stop is exact
def exact(+n: Nat, h: {U32.is_lt(Lk.Long.of(n), 67108864) == True{} : Bool}) -> {U32.to_nat(Lk.Long.of(n)) == n : Nat}:
  exact.if(Few(n), n, {==}, h)
