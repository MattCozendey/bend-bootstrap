import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/word.bend as W
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ./places.bend as P
import ./state.bend as St
import ../../../Shared/proofs/u32.bend as U321
import ../../../Shared/proofs/double.bend as Dou
import ../../../Shared/proofs/split.bend as By
import ./store_rows.bend as Stor
import ../../../Shared/proofs/nat.bend as Na
import ./store_keep.bend as Kt
import ../../../Shared/proofs/lin.bend as L
import ../../../Shared/proofs/arith.bend as A1
import ./terms.bend as Te

# Numbers of 32 bits as naturals, for the top of the proof
# ========================================================
def nat_u(+n: Nat, +h: K.Yes(N.fits(32n, n))) -> {U32.to_nat(U.U(n)) == n : Nat}:
  U321.to.from(n, h)

def to_inj(+x: U32, +y: U32, h: {U32.to_nat(x) == U32.to_nat(y) : Nat}) -> {x == y : U32}:
  %U321.back(x) : {_ == y : U32}
  (%Equal.sym(Nat, U32.to_nat(x), U32.to_nat(y), h) : {U.U(_) == y : U32}; U321.back(y))

# x + k = z, for numbers whose sum has no carry
def sum_is(+x: U32, +k: U32, +z: U32, h: K.No(H.carry(x, k)), e: {U32.add(x, k) == z : U32}) -> {U32.to_nat(z) == Te.add.of2(x, k) : Nat}:
  %e : {U32.to_nat(_) == Te.add.of2(x, k) : Nat}
  K.p2.snd(K.Yes(N.fits(32n, Te.add.of2(x, k))), {U32.to_nat(U32.add(x, k)) == Te.add.of2(x, k) : Nat}, (+a = U32.to_nat(x); +b = U32.to_nat(k); +f = By.bool(N.fits(32n, Nat.add(a, b)), a2 => @h2: K.No(Bool.not(a2)) -> K.Yes(a2), h2 => {==}, h2 => K.ff(K.Yes(False{}), Equal.sym(Bool, True{}, False{}, h2)))((%U.carry(a, b, Dou.fits.u32(x), Dou.fits.u32(k)) : K.No(_); %Equal.sym(U32, U.U(a), x, U321.back(x)) : K.No(H.carry(_, U.U(b))); %Equal.sym(U32, U.U(b), k, U321.back(k)) : K.No(H.carry(x, _)); h : K.No(Bool.not(N.fits(32n, Nat.add(a, b)))))); (f, (%U321.back(x) : {U32.to_nat(U32.add(_, k)) == Nat.add(a, b) : Nat}; %U321.back(k) : {U32.to_nat(U32.add(U.U(a), _)) == Nat.add(a, b) : Nat}; %Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b)) : {U32.to_nat(_) == Nat.add(a, b) : Nat}; nat_u(Nat.add(a, b), f) : {U32.to_nat(U32.add(x, k)) == Te.add.of2(x, k) : Nat}))))
# Stamps
# ------

# the next even number after n + 1
def Even2(+n: Nat) -> Nat:
  2n+Nat.double(Q.half(n))

def lt_even(n: Nat) -> K.Yes(Nat.is_lt(n, Even2(n))):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++p:
      lt_even(p)

def even_le(n: Nat) -> K.Yes(Nat.is_le(Nat.double(Q.half(n)), n)):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++p:
      even_le(p)
# lo is the last stamp that gets one after it, and hi is ten more
type Ends<-lo: U32, -hi: U32> is Data:
  Ends{e: {U32.to_nat(hi) == Nat.add(10n, U32.to_nat(lo)) : Nat}}

def Next(+g: U32) -> U32:
  U32.and(U32.add(g, 2), 4294967294)

def next_lt(+lo: U32, +hi: U32, +n: Nat, d: Ends<lo, hi>, h: K.Yes.of7(n, lo)) -> K.Yes(Nat.is_lt(Even2(n), U32.to_nat(hi))):
  K.le_lt(Even2(n), 2n+n, U32.to_nat(hi), even_le(2n+n), {\{Ends: e => (%Equal.sym(Nat, U32.to_nat(hi), Nat.add(10n, U32.to_nat(lo)), e) : K.Yes(Nat.is_lt(2n+n, _)); K.lt.le.lt(2n+n, 2n+U32.to_nat(lo), Nat.add(10n, U32.to_nat(lo)), h, L.le.up(8n, 2n+U32.to_nat(lo)))); \{}} : @d2: Ends<lo, hi> -> K.Yes(Nat.is_lt(2n+n, U32.to_nat(hi)))}(d))

def next_nat(+lo: U32, +hi: U32, +d: Ends<lo, hi>, +g: U32, h: K.Yes(Nat.is_lt(U32.to_nat(g), U32.to_nat(lo)))) -> {U32.to_nat(Next(g)) == Even2(U32.to_nat(g)) : Nat}:
  +n = U32.to_nat(g)
  %Equal.sym(U32, Next(g), U.U(Even2(n)), (+n2 = U32.to_nat(g); -t2 = N.from(32n, Nat.double(Q.half(2n+n2))); +t1 = N.from(31n, Q.half(2n+n2)); %U321.back(g) : {U32.and(U32.add(_, 2), 4294967294) == U.U(Even2(n2)) : U32}; %Equal.sym(U32, U32.add(U.U(n2), U.U(2n)), U.U(Nat.add(n2, 2n)), U.add(n2, 2n)) : {U32.and(_, 4294967294) == U.U(Even2(n2)) : U32}; %Equal.sym(Nat, Nat.add(n2, 2n), 2n+n2, K.add.comm(n2, 2n)) : {U32.and(U.U(_), 4294967294) == U.U(Even2(n2)) : U32}; %Equal.sym(U32, U.U(2n+n2), U32{N.from(32n, 2n+n2)}, N.u32.from(2n+n2)) : {U32.and(_, 4294967294) == U.U(Nat.double(Q.half(2n+n2))) : U32}; %Equal.sym(U32, U.U(Nat.double(Q.half(2n+n2))), U32{t2}, N.u32.from(Nat.double(Q.half(2n+n2)))) : {U32.and(U32{N.from(32n, 2n+n2)}, 4294967294) == _ : U32}; %Equal.sym(Word(32n), N.from(32n, 2n+n2), WCon{Q.odd(2n+n2), t1}, Q.from.half(2n+n2, 31n)) : {U32.and(U32{_}, 4294967294) == U32{t2} : U32}; %Equal.sym(Word(32n), t2, WCon{False{}, t1}, Q.from.double(Q.half(2n+n2), 31n)) : {U32.and(U32{WCon{Q.odd(2n+n2), t1}}, 4294967294) == U32{_} : U32}; %Equal.sym(Bool, Bool.and(Q.odd(2n+n2), False{}), False{}, K.and.f(Q.odd(2n+n2))) : {U32{WCon{_, Word.and(31n, t1, W.ones(31n))}} == U32{WCon{False{}, t1}} : U32}; (%W.and.ones(31n, t1) : {U32{WCon{False{}, Word.and(31n, t1, W.ones(31n))}} == U32{WCon{False{}, _}} : U32}; {==}))) : {U32.to_nat(_) == Even2(n) : Nat}
  nat_u(Even2(n), N.fits.le(32n, Even2(n), U32.to_nat(hi), K.lt.weak(Even2(n), U32.to_nat(hi), next_lt(lo, hi, n, d, h)), Dou.fits.u32(hi)))

def stamps() -> Ends<4294967280, 4294967290>:
  Ends{Equal.trans(Nat, U32.to_nat(4294967290), Nat.add(U32.to_nat(4294967280), 10n), Nat.add(10n, U32.to_nat(4294967280)), sum_is(4294967280, 10, 4294967290, {==}, {==}), K.add.comm(U32.to_nat(4294967280), 10n))}

def next_more(+g: U32, h: K.Yes(U32.is_lt(g, 4294967280))) -> K.Yes(St.Lt(g, Next(g))):
  %Equal.sym(Nat, U32.to_nat(Next(g)), Even2(U32.to_nat(g)), next_nat(4294967280, 4294967290, stamps(), g, Q.lt.nat(g, 4294967280, h))) : K.Yes(Nat.is_lt(U32.to_nat(g), _))
  lt_even(U32.to_nat(g))

def next_top(+g: U32, +h: K.Yes(U32.is_lt(g, 4294967280))) -> K.Yes(St.Lt(Next(g), 4294967290)):
  +n = U32.to_nat(g)
  %Equal.sym(Nat, U32.to_nat(Next(g)), Even2(n), next_nat(4294967280, 4294967290, stamps(), g, Q.lt.nat(g, 4294967280, h))) : K.Yes(Nat.is_lt(_, U32.to_nat(4294967290)))
  next_lt(4294967280, 4294967290, n, stamps(), Q.lt.nat(g, 4294967280, h))

# Room
# ----
def pow_times(d: Nat) -> {P.Pow(d) == Q.times2(d, 1n) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, 1n) : {Nat.double(P.Pow(p)) == _ : Nat}
      %pow_times(p) : {Nat.double(P.Pow(p)) == Nat.double(_) : Nat}
      {==}
def min_le(a: U32, b: U32) -> K.Yes(Nat.is_le(U32.to_nat(U32.min(a, b)), U32.to_nat(b))):
  match a b:
    case U32{+x} U32{+y}:
      By.bool(U32.is_lt(a, b), b2 => @e: {U32.is_lt(U32{x}, U32{y}) == b2 : Bool} -> K.Yes(Nat.is_le(U32.to_nat(Bool.pick(U32, b2, U32{x}, U32{y})), U32.to_nat(U32{y}))), e => K.lt.weak(U32.to_nat(U32{x}), U32.to_nat(U32{y}), Q.lt.nat(U32{x}, U32{y}, e)), e => K.le.refl(U32.to_nat(U32{y})))({==})

# A sum and a difference
# ----------------------

def word_sub_add(n: Nat, a: Word(n), b: Word(n), c: Bool) -> {Word.adc(n, Word.adc(n, a, b, True{}, Bool.not(c)), b, False{}, c) == a : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} False{}:
      %word_sub_add(p, at, bt, c) : {WCon{c, Word.adc(p, Word.adc(p, at, bt, True{}, True{}), bt, c, c)} == WCon{c, _} : Word(1n+p)}
      {==}
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, c, False{}), bt, False{}, c), at, word_sub_add(p, at, bt, c))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} False{}:
      %word_sub_add(p, at, bt, True{}) : {WCon{c, Word.adc(p, Word.adc(p, at, bt, True{}, c), bt, c, True{})} == WCon{c, _} : Word(1n+p)}
      {==}
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, c, False{}), bt, False{}, c), at, word_sub_add(p, at, bt, c))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, True{}), bt, c, c), at, word_sub_add(p, at, bt, c))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} True{}:
      %word_sub_add(p, at, bt, False{}) : {WCon{c, Word.adc(p, Word.adc(p, at, bt, c, c), bt, False{}, False{})} == WCon{c, _} : Word(1n+p)}
      {==}
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, True{}), bt, c, c), at, word_sub_add(p, at, bt, c))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} True{}:
      %word_sub_add(p, at, bt, c) : {WCon{c, Word.adc(p, Word.adc(p, at, bt, c, False{}), bt, False{}, c)} == WCon{c, _} : Word(1n+p)}
      {==}
def sub_add(a: U32, b: U32) -> {U32.add(U32.sub(a, b), b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      %word_sub_add(32n, x, y, False{}) : {U32{Word.add(32n, Word.sub(32n, x, y), y)} == U32{_} : U32}
      {==}

# The sizes of a book
# -------------------

def size_top(x: U32) -> K.Yes(Nat.is_le(U32.to_nat(U32.min(x, 24)), 24n)):
  min_le(x, 24)

def not_12(n: Nat, h: K.Yes(Nat.is_le(13n, n))) -> K.No(Nat.is_eq(n, 12n)):
  match n:
    case 13n+p:
      {==}
    case 0n:
      K.ff(K.No(Nat.is_eq(0n, 12n)), h)
    case 1n:
      K.ff(K.No(Nat.is_eq(1n, 12n)), h)
    case 2n:
      K.ff(K.No(Nat.is_eq(2n, 12n)), h)
    case 3n:
      K.ff(K.No(Nat.is_eq(3n, 12n)), h)
    case 4n:
      K.ff(K.No(Nat.is_eq(4n, 12n)), h)
    case 5n:
      K.ff(K.No(Nat.is_eq(5n, 12n)), h)
    case 6n:
      K.ff(K.No(Nat.is_eq(6n, 12n)), h)
    case 7n:
      K.ff(K.No(Nat.is_eq(7n, 12n)), h)
    case 8n:
      K.ff(K.No(Nat.is_eq(8n, 12n)), h)
    case 9n:
      K.ff(K.No(Nat.is_eq(9n, 12n)), h)
    case 10n:
      K.ff(K.No(Nat.is_eq(10n, 12n)), h)
    case 11n:
      K.ff(K.No(Nat.is_eq(11n, 12n)), h)
    case 12n:
      K.ff(K.No(Nat.is_eq(12n, 12n)), h)

def book_size(+x: U32) -> K.No(Nat.is_eq(U32.to_nat(U32.min(U32.max(x, 13), 24)), 12n)):
  not_12(U32.to_nat(U32.min(U32.max(x, 13), 24)), {\{U32: +w => h2 => By.bool(U32.is_lt(U32{w}, 24), b => @e: {U32.is_lt(U32{w}, 24) == b : Bool} -> K.Yes(Nat.is_le(13n, U32.to_nat(Bool.pick(U32, b, U32{w}, 24)))), e => h2, e => {==})({==}); \{}} : @x2: U32 -> @h2: K.Yes(Nat.is_le(13n, U32.to_nat(x2))) -> K.Yes(Nat.is_le(13n, U32.to_nat(U32.min(x2, 24))))}(U32.max(x, 13), {\{U32: +w2 => By.bool(U32.is_lt(U32{w2}, 13), b2 => @e2: {U32.is_lt(U32{w2}, 13) == b2 : Bool} -> K.Yes(Nat.is_le(13n, U32.to_nat(Bool.pick(U32, b2, 13, U32{w2})))), e2 => {==}, e2 => K.lt.not(U32.to_nat(U32{w2}), 13n, (%Na.lt.to(U32{w2}, 13) : K.No(_); e2)))({==}); \{}} : @x3: U32 -> K.Yes(Nat.is_le(13n, U32.to_nat(U32.max(x3, 13))))}(x)))
