# Link: sizes that stop at 2^26
# =============================
#
# The linker counts the bytes of full names up to 2^26. So it is the same whether one adds
# the sizes and stops then, or stops at each step (add). Below 2^26 the size is exact.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/access.bend as A
import ../../shared/wasm/index.bend as Ix
import ../../shared/wasm/limits.bend as L
import ../../shared/wasm/sums.bend as Su
import ../impl.bend as Lk
import ./lab_nums.bend as Ln

def U(n: Nat) -> U32:
  U32.from_nat(n)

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

def few.is(+n: Nat, h: {Few(n) == True{} : Bool}) -> {U(n) == Two(N.from(26n, n), Word.zero(6n)) : U32}:
  Equal.trans(U32, U(n), U32{N.from(32n, n)}, Two(N.from(26n, n), Word.zero(6n)), N.u32.from(n),
    Equal.cong(Word(32n), U32, x => U32{x}, N.from(32n, n), W.cat(26n, 6n, N.from(26n, n), Word.zero(6n)),
      Equal.trans(Word(32n), N.from(32n, n), Sd.Word.pad(26n, 6n, N.from(26n, n)), W.cat(26n, 6n, N.from(26n, n), Word.zero(6n)),
        Equal.sym(Word(32n), Sd.Word.pad(26n, 6n, N.from(26n, n)), N.from(32n, n), N.pad(n, 26n, 6n, h)), W.pad.cat(26n, 6n, N.from(26n, n)))))

def few.lt(+n: Nat, h: {Few(n) == True{} : Bool}) -> {U32.is_lt(U(n), 67108864) == True{} : Bool}:
  +a = N.from(26n, n)
  %Equal.sym(U32, U(n), Two(a, Word.zero(6n)), few.is(n, h)) : {U32.is_lt(_, 67108864) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(26n, 6n, a, Word.zero(6n)), W.cat(26n, 6n, Word.zero(26n), One())), W.seq(Word.cmp(6n, Word.zero(6n), One()), Word.cmp(26n, a, Word.zero(26n))), W.cmp.cat(26n, 6n, a, Word.zero(26n), Word.zero(6n), One())) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

# the high bits of a number that is less than 2^26
def hi.if(b: Bool, c: Cmp, +t: Word(5n), +lo: Word(26n), ec: {Word.cmp(5n, t, Word.zero(5n)) == c : Cmp}, h: {Cmp.is_lt(W.seq(Word.cmp.fin(b, True{}, c), Word.cmp(26n, lo, Word.zero(26n)))) == True{} : Bool}) -> {WCon{b, t} == Word.zero(6n) : Word(6n)}:
  match b c:
    case _ LT{}:
      K.ft({WCon{b, t} == Word.zero(6n) : Word(6n)}, (%ec : {Cmp.is_lt(_) == False{} : Bool}; Ln.not.zero(5n, t)))
    case False{} EQ{}:
      W.con.eq(5n, False{}, t, Word.zero(5n), W.eq.word(5n, t, Word.zero(5n), ec))
    case True{} EQ{}:
      K.ft({WCon{True{}, t} == Word.zero(6n) : Word(6n)}, (%h : {_ == False{} : Bool}; Ln.not.zero(26n, lo)))
    case _ GT{}:
      K.ff({WCon{b, t} == Word.zero(6n) : Word(6n)}, h)

def hi.zero(hi: Word(6n), +lo: Word(26n), h: {Cmp.is_lt(W.seq(Word.cmp(6n, hi, One()), Word.cmp(26n, lo, Word.zero(26n)))) == True{} : Bool}) -> {hi == Word.zero(6n) : Word(6n)}:
  match hi:
    case WCon{+b, +t}:
      hi.if(b, Word.cmp(5n, t, Word.zero(5n)), t, lo, {==}, h)

def two.fits(+lo: Word(26n)) -> {Few(U32.to_nat(Two(lo, Word.zero(6n)))) == True{} : Bool}:
  %W.pad.cat(26n, 6n, lo) : {Few(N.to(32n, _)) == True{} : Bool}
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(26n, 6n, lo)), N.to(26n, lo), N.to.pad(26n, 6n, lo)) : {Few(_) == True{} : Bool}
  A.fits.to(26n, lo)

def lt.two(+lo: Word(26n), +hi: Word(6n), h: {U32.is_lt(Two(lo, hi), 67108864) == True{} : Bool}) -> {Few(U32.to_nat(Two(lo, hi))) == True{} : Bool}:
  %Equal.sym(Word(6n), hi, Word.zero(6n), hi.zero(hi, lo, (%W.cmp.cat(26n, 6n, lo, Word.zero(26n), hi, One()) : {Cmp.is_lt(_) == True{} : Bool}; h))) : {Few(U32.to_nat(Two(lo, _))) == True{} : Bool}
  two.fits(lo)

# a number that is less than 2^26
def lt.few(u: U32, h: {U32.is_lt(u, 67108864) == True{} : Bool}) -> {Few(U32.to_nat(u)) == True{} : Bool}:
  match u:
    case U32{+w}:
      +lo = Sd.Word.low(26n, 6n, w)
      +hi = Sd.Word.high(26n, 6n, w)
      %W.cat.eta(26n, 6n, w) : {Few(U32.to_nat(U32{_})) == True{} : Bool}
      lt.two(lo, hi, (%Equal.sym(Word(32n), W.cat(26n, 6n, lo, hi), w, W.cat.eta(26n, 6n, w)) : {U32.is_lt(U32{_}, 67108864) == True{} : Bool}; h))

# The size that stops
# -------------------

def min.is(a: U32, b: U32) -> {U32.min(a, b) == Bool.pick(U32, U32.is_lt(a, b), a, b) : U32}:
  match a b:
    case U32{_} U32{_}:
      {==}

def min.lt(+a: U32, +b: U32, h: {U32.is_lt(a, b) == True{} : Bool}) -> {U32.min(a, b) == a : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min.is(a, b)) : {_ == a : U32}
  %Equal.sym(Bool, U32.is_lt(a, b), True{}, h) : {Bool.pick(U32, _, a, b) == a : U32}
  {==}

def min.no(+a: U32, +b: U32, h: {U32.is_lt(a, b) == False{} : Bool}) -> {U32.min(a, b) == b : U32}:
  %Equal.sym(U32, U32.min(a, b), Bool.pick(U32, U32.is_lt(a, b), a, b), min.is(a, b)) : {_ == b : U32}
  %Equal.sym(Bool, U32.is_lt(a, b), False{}, h) : {Bool.pick(U32, _, a, b) == b : U32}
  {==}

def fits.few(+n: Nat, h: {Few(n) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  L.fits.back(n, N.fits.more(26n, 6n, n, h))

def of.fits(+n: Nat, h: {Nt.Nat.fits(n) == True{} : Bool}) -> {Lk.Long.of(n) == U32.min(U(n), 67108864) : U32}:
  %Equal.sym(Bool, Nt.Nat.fits(n), True{}, h) : {Lk.Long.if(_, U(n)) == U32.min(U(n), 67108864) : U32}
  {==}

# FACT: a size of fewer than 2^26 is exact
def few(+n: Nat, +h: {Few(n) == True{} : Bool}) -> {Lk.Long.of(n) == U(n) : U32}:
  Equal.trans(U32, Lk.Long.of(n), U32.min(U(n), 67108864), U(n), of.fits(n, fits.few(n, h)), min.lt(U(n), 67108864, few.lt(n, h)))

def not.if(b: Bool, +n: Nat, +hb: {Nt.Nat.fits(n) == True{} : Bool}, +h: {Few(n) == False{} : Bool}, e: {U32.is_lt(U(n), 67108864) == b : Bool}) -> {b == False{} : Bool}:
  match b:
    case True{}:
      Equal.trans(Bool, True{}, Few(n), False{}, Equal.sym(Bool, Few(n), True{}, (%Ix.to.from(n, L.fits(n, hb)) : {Few(_) == True{} : Bool}; lt.few(U(n), e))), h)
    case False{}:
      {==}

def many.if(b: Bool, +n: Nat, +hb: {Nt.Nat.fits(n) == b : Bool}, +h: {Few(n) == False{} : Bool}) -> {Lk.Long.if(b, U(n)) == 67108864 : U32}:
  match b:
    case True{}:
      min.no(U(n), 67108864, not.if(U32.is_lt(U(n), 67108864), n, hb, h, {==}))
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
def add.two(+x: Word(26n)) -> {U32.add(Two(x, Word.zero(6n)), 67108864) == Two(x, One()) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, W.cat(26n, 6n, x, Word.zero(6n)), W.cat(26n, 6n, Word.zero(26n), One()), False{}, False{}), W.cat(26n, 6n, x, One()),
    Equal.trans(Word(32n), Word.adc(32n, W.cat(26n, 6n, x, Word.zero(6n)), W.cat(26n, 6n, Word.zero(26n), One()), False{}, False{}),
      W.cat(26n, 6n, Word.adc(26n, x, Word.zero(26n), False{}, False{}), Word.adc(6n, Word.zero(6n), One(), False{}, W.out(26n, x, Word.zero(26n), False{}, False{}))), W.cat(26n, 6n, x, One()),
      W.adc.cat(26n, 6n, x, Word.zero(26n), Word.zero(6n), One(), False{}, False{}),
      (%Equal.sym(Word(26n), Word.adc(26n, x, Word.zero(26n), False{}, False{}), x, W.adc.zero(26n, x)) : {W.cat(26n, 6n, _, Word.adc(6n, Word.zero(6n), One(), False{}, W.out(26n, x, Word.zero(26n), False{}, False{}))) == W.cat(26n, 6n, x, One()) : Word(32n)};
       (%Equal.sym(Bool, W.out(26n, x, Word.zero(26n), False{}, False{}), False{}, W.out.zero(26n, x)) : {W.cat(26n, 6n, x, Word.adc(6n, Word.zero(6n), One(), False{}, _)) == W.cat(26n, 6n, x, One()) : Word(32n)}; {==}))))

def two.add(+x: Word(26n)) -> {U32.add(67108864, Two(x, Word.zero(6n))) == Two(x, One()) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.adc(32n, W.cat(26n, 6n, Word.zero(26n), One()), W.cat(26n, 6n, x, Word.zero(6n)), False{}, False{}), W.cat(26n, 6n, x, One()),
    Equal.trans(Word(32n), Word.adc(32n, W.cat(26n, 6n, Word.zero(26n), One()), W.cat(26n, 6n, x, Word.zero(6n)), False{}, False{}),
      W.cat(26n, 6n, Word.adc(26n, Word.zero(26n), x, False{}, False{}), Word.adc(6n, One(), Word.zero(6n), False{}, W.out(26n, Word.zero(26n), x, False{}, False{}))), W.cat(26n, 6n, x, One()),
      W.adc.cat(26n, 6n, Word.zero(26n), x, One(), Word.zero(6n), False{}, False{}),
      (%Equal.sym(Word(26n), Word.adc(26n, Word.zero(26n), x, False{}, False{}), x, N.zero.add(26n, x)) : {W.cat(26n, 6n, _, Word.adc(6n, One(), Word.zero(6n), False{}, W.out(26n, Word.zero(26n), x, False{}, False{}))) == W.cat(26n, 6n, x, One()) : Word(32n)};
       (%Equal.sym(Bool, W.out(26n, Word.zero(26n), x, False{}, False{}), False{}, out.left(26n, x)) : {W.cat(26n, 6n, x, Word.adc(6n, One(), Word.zero(6n), False{}, _)) == W.cat(26n, 6n, x, One()) : Word(32n)}; {==}))))

def one.big(+x: Word(26n)) -> {U32.is_lt(Two(x, One()), 67108864) == False{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(26n, 6n, x, One()), W.cat(26n, 6n, Word.zero(26n), One())), W.seq(Word.cmp(6n, One(), One()), Word.cmp(26n, x, Word.zero(26n))), W.cmp.cat(26n, 6n, x, Word.zero(26n), One(), One())) : {Cmp.is_lt(_) == False{} : Bool}
  Ln.not.zero(26n, x)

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
      Equal.sym(U32, Lk.Long.of(Nat.add(a, b)), U32.min(U(Nat.add(a, b)), 67108864), of.fits(Nat.add(a, b), L.fits.back(Nat.add(a, b), N.fits.more(27n, 5n, Nat.add(a, b), Su.fits.sum(a, b, 26n, ha, hb)))))
    case True{} False{}:
      +n = Nat.add(a, b)
      %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, not.few(Few(n), Few(b), e => N.fits.part(a, 26n, b, e), hb))) : {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == _ : U32}
      %Equal.sym(U32, Lk.Long.of(b), 67108864, many(b, hb)) : {Lk.Long.add(Lk.Long.of(a), _) == 67108864 : U32}
      %Equal.sym(U32, Lk.Long.of(a), Two(N.from(26n, a), Word.zero(6n)), Equal.trans(U32, Lk.Long.of(a), U(a), Two(N.from(26n, a), Word.zero(6n)), few(a, ha), few.is(a, ha))) : {Lk.Long.add(_, 67108864) == 67108864 : U32}
      %Equal.sym(U32, U32.add(Two(N.from(26n, a), Word.zero(6n)), 67108864), Two(N.from(26n, a), One()), add.two(N.from(26n, a))) : {U32.min(_, 67108864) == 67108864 : U32}
      min.no(Two(N.from(26n, a), One()), 67108864, one.big(N.from(26n, a)))
    case False{} True{}:
      +n = Nat.add(a, b)
      %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, not.few(Few(n), Few(a), e => N.fits.add(26n, a, b, e), ha))) : {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == _ : U32}
      %Equal.sym(U32, Lk.Long.of(a), 67108864, many(a, ha)) : {Lk.Long.add(_, Lk.Long.of(b)) == 67108864 : U32}
      %Equal.sym(U32, Lk.Long.of(b), Two(N.from(26n, b), Word.zero(6n)), Equal.trans(U32, Lk.Long.of(b), U(b), Two(N.from(26n, b), Word.zero(6n)), few(b, hb), few.is(b, hb))) : {Lk.Long.add(67108864, _) == 67108864 : U32}
      %Equal.sym(U32, U32.add(67108864, Two(N.from(26n, b), Word.zero(6n))), Two(N.from(26n, b), One()), two.add(N.from(26n, b))) : {U32.min(_, 67108864) == 67108864 : U32}
      min.no(Two(N.from(26n, b), One()), 67108864, one.big(N.from(26n, b)))
    case False{} False{}:
      +n = Nat.add(a, b)
      %Equal.sym(U32, Lk.Long.of(n), 67108864, many(n, not.few(Few(n), Few(a), e => N.fits.add(26n, a, b, e), ha))) : {Lk.Long.add(Lk.Long.of(a), Lk.Long.of(b)) == _ : U32}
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
      Ix.to.from(n, L.fits(n, fits.few(n, hb)))
    case False{}:
      K.ff({U32.to_nat(Lk.Long.of(n)) == n : Nat}, (%many(n, hb) : {U32.is_lt(_, 67108864) == True{} : Bool}; h))

# FACT: a size that did not stop is exact
def exact(+n: Nat, h: {U32.is_lt(Lk.Long.of(n), 67108864) == True{} : Bool}) -> {U32.to_nat(Lk.Long.of(n)) == n : Nat}:
  exact.if(Few(n), n, {==}, h)
