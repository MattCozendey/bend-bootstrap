import Base
import ../../../Shared/shared.bend as Sd
import ../../../Compiler/shared/wasm/kit.bend as K
import ../../../Compiler/shared/wasm/half.bend as H
import ../../../Compiler/shared/wasm/word.bend as W
import ../../../Compiler/shared/wasm/num.bend as N
import ../../../Compiler/shared/wasm/numop.bend as Q
import ../../../Compiler/shared/wasm/sums.bend as U
import ../../../Compiler/shared/wasm/host.bend as Ho
import ../../../Compiler/shared/wasm/access.bend as A
import ../../../Compiler/shared/wasm/index.bend as Ix
import ./array.bend as Ar
import ./places.bend as P
import ./state.bend as St
import ./store_loose.bend as Lo

# Numbers of 32 bits as naturals, for the top of the proof
# ========================================================

def u_nat(x: U32) -> {U.U(U32.to_nat(x)) == x : U32}:
  match x:
    case U32{+w}:
      Equal.trans(U32, U.U(N.to(32n, w)), U32{N.from(32n, N.to(32n, w))}, U32{w}, N.u32.from(N.to(32n, w)),
        Equal.cong(Word(32n), U32, v => U32{v}, N.from(32n, N.to(32n, w)), w, Q.inc.to(32n, w)))

def nat_u(+n: Nat, +h: {N.fits(32n, n) == True{} : Bool}) -> {U32.to_nat(U.U(n)) == n : Nat}:
  Ix.to.from(n, h)

def to_inj(+x: U32, +y: U32, h: {U32.to_nat(x) == U32.to_nat(y) : Nat}) -> {x == y : U32}:
  Equal.trans(U32, x, U.U(U32.to_nat(x)), y, Equal.sym(U32, U.U(U32.to_nat(x)), x, u_nat(x)),
    (%Equal.sym(Nat, U32.to_nat(x), U32.to_nat(y), h) : {U.U(_) == y : U32}; u_nat(y)))

def not_f(a: Bool, h: {Bool.not(a) == False{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff({False{} == True{} : Bool}, Equal.sym(Bool, True{}, False{}, h))

# a sum with no carry
def add_nat(+x: U32, +y: U32, h: {H.carry(x, y) == False{} : Bool}) -> K.P2({N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}, {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}):
  +a = U32.to_nat(x)
  +b = U32.to_nat(y)
  +f = not_f(N.fits(32n, Nat.add(a, b)),
    (%U.carry(a, b, A.fits.u32(x), A.fits.u32(y)) : {_ == False{} : Bool};
     %Equal.sym(U32, U.U(a), x, u_nat(x)) : {H.carry(_, U.U(b)) == False{} : Bool};
     %Equal.sym(U32, U.U(b), y, u_nat(y)) : {H.carry(x, _) == False{} : Bool};
     h : {Bool.not(N.fits(32n, Nat.add(a, b))) == False{} : Bool}))
  (f,
   (%u_nat(x) : {U32.to_nat(U32.add(_, y)) == Nat.add(a, b) : Nat};
    %u_nat(y) : {U32.to_nat(U32.add(U.U(a), _)) == Nat.add(a, b) : Nat};
    %Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b)) : {U32.to_nat(_) == Nat.add(a, b) : Nat};
    nat_u(Nat.add(a, b), f) : {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}))

def add_fits(+x: U32, +y: U32, h: {H.carry(x, y) == False{} : Bool}) -> {N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}:
  K.p2.fst({N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}, {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}, add_nat(x, y, h))

def add_is(+x: U32, +y: U32, h: {H.carry(x, y) == False{} : Bool}) -> {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}:
  K.p2.snd({N.fits(32n, Nat.add(U32.to_nat(x), U32.to_nat(y))) == True{} : Bool}, {U32.to_nat(U32.add(x, y)) == Nat.add(U32.to_nat(x), U32.to_nat(y)) : Nat}, add_nat(x, y, h))

# x + k = z, for numbers whose sum has no carry
def sum_is(+x: U32, +k: U32, +z: U32, h: {H.carry(x, k) == False{} : Bool}, e: {U32.add(x, k) == z : U32}) -> {U32.to_nat(z) == Nat.add(U32.to_nat(x), U32.to_nat(k)) : Nat}:
  %e : {U32.to_nat(_) == Nat.add(U32.to_nat(x), U32.to_nat(k)) : Nat}
  add_is(x, k, h)

def lt_add(a: Nat, b: Nat, +k: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(k, a), Nat.add(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      lt_add(a, b, p, h)

def le_lt(a: Nat, b: Nat, c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}, g: {Nat.is_lt(b, c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a b 0n:
      K.lt.zero({Nat.is_lt(a, 0n) == True{} : Bool}, b, g)
    case 0n _ 1n+_:
      {==}
    case 1n+a 0n 1n+c:
      K.ff({Nat.is_lt(1n+a, 1n+c) == True{} : Bool}, h)
    case 1n+a 1n+b 1n+c:
      le_lt(a, b, c, h, g)

# Stamps
# ------

# the next even number after n + 1
def Even2(+n: Nat) -> Nat:
  2n+Nat.double(Q.half(n))

def even_and(+n: Nat) -> {U32.and(U.U(n), 4294967294) == U.U(Nat.double(Q.half(n))) : U32}:
  %Equal.sym(U32, U.U(n), U32{N.from(32n, n)}, N.u32.from(n)) : {U32.and(_, 4294967294) == U.U(Nat.double(Q.half(n))) : U32}
  %Equal.sym(U32, U.U(Nat.double(Q.half(n))), U32{N.from(32n, Nat.double(Q.half(n)))}, N.u32.from(Nat.double(Q.half(n)))) : {U32.and(U32{N.from(32n, n)}, 4294967294) == _ : U32}
  %Equal.sym(Word(32n), N.from(32n, n), WCon{Q.odd(n), N.from(31n, Q.half(n))}, Q.from.half(n, 31n)) : {U32.and(U32{_}, 4294967294) == U32{N.from(32n, Nat.double(Q.half(n)))} : U32}
  %Equal.sym(Word(32n), N.from(32n, Nat.double(Q.half(n))), WCon{False{}, N.from(31n, Q.half(n))}, Q.from.double(Q.half(n), 31n)) : {U32.and(U32{WCon{Q.odd(n), N.from(31n, Q.half(n))}}, 4294967294) == U32{_} : U32}
  %Equal.sym(Bool, Bool.and(Q.odd(n), False{}), False{}, K.and.f(Q.odd(n))) : {U32{WCon{_, Word.and(31n, N.from(31n, Q.half(n)), W.ones(31n))}} == U32{WCon{False{}, N.from(31n, Q.half(n))}} : U32}
  Equal.cong(Word(31n), U32, t => U32{WCon{False{}, t}}, Word.and(31n, N.from(31n, Q.half(n)), W.ones(31n)), N.from(31n, Q.half(n)), W.and.ones(31n, N.from(31n, Q.half(n))))

def lt_even(n: Nat) -> {Nat.is_lt(n, Even2(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++p:
      lt_even(p)

def even_le(n: Nat) -> {Nat.is_le(Nat.double(Q.half(n)), n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++p:
      even_le(p)

def le_up(k: Nat, +a: Nat) -> {Nat.is_le(a, Nat.add(k, a)) == True{} : Bool}:
  match k:
    case 0n:
      K.le.refl(a)
    case 1n++p:
      K.le.succ(a, Nat.add(p, a), le_up(p, a))

# lo is the last stamp that gets one after it, and hi is ten more
type Ends<-lo: U32, -hi: U32> is Data:
  Ends{e: {U32.to_nat(hi) == Nat.add(10n, U32.to_nat(lo)) : Nat}}

def ends(+lo: U32, +hi: U32, h: {H.carry(lo, 10) == False{} : Bool}, e: {U32.add(lo, 10) == hi : U32}) -> Ends<lo, hi>:
  Ends{Equal.trans(Nat, U32.to_nat(hi), Nat.add(U32.to_nat(lo), 10n), Nat.add(10n, U32.to_nat(lo)), sum_is(lo, 10, hi, h, e), K.add.comm(U32.to_nat(lo), 10n))}

def below_top(+lo: U32, -hi: U32, +n: Nat, d: Ends<lo, hi>, h: {Nat.is_lt(n, U32.to_nat(lo)) == True{} : Bool}) -> {Nat.is_lt(2n+n, U32.to_nat(hi)) == True{} : Bool}:
  match d:
    case Ends{e}:
      %Equal.sym(Nat, U32.to_nat(hi), Nat.add(10n, U32.to_nat(lo)), e) : {Nat.is_lt(2n+n, _) == True{} : Bool}
      K.lt.le.lt(2n+n, 2n+U32.to_nat(lo), Nat.add(10n, U32.to_nat(lo)), h, le_up(8n, 2n+U32.to_nat(lo)))

def Next(+g: U32) -> U32:
  U32.and(U32.add(g, 2), 4294967294)

def next_u(+g: U32) -> {Next(g) == U.U(Even2(U32.to_nat(g))) : U32}:
  +n = U32.to_nat(g)
  %u_nat(g) : {U32.and(U32.add(_, 2), 4294967294) == U.U(Even2(n)) : U32}
  %Equal.sym(U32, U32.add(U.U(n), U.U(2n)), U.U(Nat.add(n, 2n)), U.add(n, 2n)) : {U32.and(_, 4294967294) == U.U(Even2(n)) : U32}
  %Equal.sym(Nat, Nat.add(n, 2n), 2n+n, K.add.comm(n, 2n)) : {U32.and(U.U(_), 4294967294) == U.U(Even2(n)) : U32}
  even_and(2n+n)

def next_lt(+lo: U32, +hi: U32, +n: Nat, d: Ends<lo, hi>, h: {Nat.is_lt(n, U32.to_nat(lo)) == True{} : Bool}) -> {Nat.is_lt(Even2(n), U32.to_nat(hi)) == True{} : Bool}:
  le_lt(Even2(n), 2n+n, U32.to_nat(hi), even_le(2n+n), below_top(lo, hi, n, d, h))

def next_nat(+lo: U32, +hi: U32, +d: Ends<lo, hi>, +g: U32, h: {Nat.is_lt(U32.to_nat(g), U32.to_nat(lo)) == True{} : Bool}) -> {U32.to_nat(Next(g)) == Even2(U32.to_nat(g)) : Nat}:
  +n = U32.to_nat(g)
  %Equal.sym(U32, Next(g), U.U(Even2(n)), next_u(g)) : {U32.to_nat(_) == Even2(n) : Nat}
  nat_u(Even2(n), N.fits.le(32n, Even2(n), U32.to_nat(hi), K.lt.weak(Even2(n), U32.to_nat(hi), next_lt(lo, hi, n, d, h)), A.fits.u32(hi)))

def next_more.of(+lo: U32, +hi: U32, d: Ends<lo, hi>, +g: U32, h: {U32.is_lt(g, lo) == True{} : Bool}) -> {St.Lt(g, Next(g)) == True{} : Bool}:
  %Equal.sym(Nat, U32.to_nat(Next(g)), Even2(U32.to_nat(g)), next_nat(lo, hi, d, g, Q.lt.nat(g, lo, h))) : {Nat.is_lt(U32.to_nat(g), _) == True{} : Bool}
  lt_even(U32.to_nat(g))

def next_top.of(+lo: U32, +hi: U32, +d: Ends<lo, hi>, +g: U32, +h: {U32.is_lt(g, lo) == True{} : Bool}) -> {St.Lt(Next(g), hi) == True{} : Bool}:
  +n = U32.to_nat(g)
  %Equal.sym(Nat, U32.to_nat(Next(g)), Even2(n), next_nat(lo, hi, d, g, Q.lt.nat(g, lo, h))) : {Nat.is_lt(_, U32.to_nat(hi)) == True{} : Bool}
  next_lt(lo, hi, n, d, Q.lt.nat(g, lo, h))

def stamps() -> Ends<4294967280, 4294967290>:
  ends(4294967280, 4294967290, {==}, {==})

def next_more(+g: U32, h: {U32.is_lt(g, 4294967280) == True{} : Bool}) -> {St.Lt(g, Next(g)) == True{} : Bool}:
  next_more.of(4294967280, 4294967290, stamps(), g, h)

def next_top(+g: U32, +h: {U32.is_lt(g, 4294967280) == True{} : Bool}) -> {St.Lt(Next(g), 4294967290) == True{} : Bool}:
  next_top.of(4294967280, 4294967290, stamps(), g, h)

# Room
# ----

def sub_le(a: Nat, b: Nat) -> {Nat.is_le(Nat.sub(a, b), a) == True{} : Bool}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.le.refl(1n+p)
    case 1n++p 1n++q:
      K.le.succ(Nat.sub(p, q), p, sub_le(p, q))

def pow_times(d: Nat) -> {P.Pow(d) == Q.times2(d, 1n) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Nat.double(P.Pow(p)), Nat.double(Q.times2(p, 1n)), Q.times2(1n+p, 1n),
        Equal.cong(Nat, Nat, n => Nat.double(n), P.Pow(p), Q.times2(p, 1n), pow_times(p)), Q.times2.out(p, 1n))

def pow_fits(+d: Nat, +h: {Nat.is_le(d, 24n) == True{} : Bool}) -> {N.fits(32n, P.Pow(d)) == True{} : Bool}:
  %Equal.sym(Nat, P.Pow(d), Q.times2(d, 1n), pow_times(d)) : {N.fits(32n, _) == True{} : Bool}
  +r = Nat.sub(24n, d)
  %(Equal.trans(Nat, Nat.add(Nat.add(d, 1n), Nat.add(r, 7n)), Nat.add(1n+d, Nat.add(r, 7n)), 32n,
      Equal.cong(Nat, Nat, n => Nat.add(n, Nat.add(r, 7n)), Nat.add(d, 1n), 1n+d, K.add.comm(d, 1n)),
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(d, Nat.add(r, 7n)), 31n,
        Equal.trans(Nat, Nat.add(d, Nat.add(r, 7n)), Nat.add(Nat.add(d, r), 7n), 31n,
          Equal.sym(Nat, Nat.add(Nat.add(d, r), 7n), Nat.add(d, Nat.add(r, 7n)), K.add.assoc(d, r, 7n)),
          Equal.cong(Nat, Nat, n => Nat.add(n, 7n), Nat.add(d, r), 24n, K.le.sub(d, 24n, h)))))
    : {Nat.add(Nat.add(d, 1n), Nat.add(r, 7n)) == 32n : Nat}) : {N.fits(_, Q.times2(d, 1n)) == True{} : Bool}
  N.fits.more(Nat.add(d, 1n), Nat.add(r, 7n), Q.times2(d, 1n), A.fits.times2(d, 1n, 1n, {==}))

def min_le.if(b: Bool, +x: Word(32n), +y: Word(32n), e: {U32.is_lt(U32{x}, U32{y}) == b : Bool}) -> {Nat.is_le(U32.to_nat(Bool.pick(U32, b, U32{x}, U32{y})), U32.to_nat(U32{y})) == True{} : Bool}:
  match b:
    case True{}:
      K.lt.weak(U32.to_nat(U32{x}), U32.to_nat(U32{y}), Q.lt.nat(U32{x}, U32{y}, e))
    case False{}:
      K.le.refl(U32.to_nat(U32{y}))

def min_le(a: U32, b: U32) -> {Nat.is_le(U32.to_nat(U32.min(a, b)), U32.to_nat(b)) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      min_le.if(U32.is_lt(U32{x}, U32{y}), x, y, {==})

# the steps of a def and the rows of the book fit in the store
def limit_fits(+n: Nat, +p: Nat, +most: U32, +h: {Nat.is_le(n, p) == True{} : Bool}, +hp: {N.fits(32n, p) == True{} : Bool}) -> {Nat.is_le(Nat.add(n, U32.to_nat(U32.min(most, U32.sub(U.U(p), U.U(n))))), p) == True{} : Bool}:
  %K.le.sub(n, p, h) : {Nat.is_le(Nat.add(n, U32.to_nat(U32.min(most, U32.sub(U.U(p), U.U(n))))), _) == True{} : Bool}
  K.le.mono(n, U32.to_nat(U32.min(most, U32.sub(U.U(p), U.U(n)))), Nat.sub(p, n),
    (%(Equal.trans(Nat, U32.to_nat(U32.sub(U.U(p), U.U(n))), U32.to_nat(U.U(Nat.sub(p, n))), Nat.sub(p, n),
        Equal.cong(U32, Nat, x => U32.to_nat(x), U32.sub(U.U(p), U.U(n)), U.U(Nat.sub(p, n)), U.sub(p, n, h)),
        nat_u(Nat.sub(p, n), N.fits.le(32n, Nat.sub(p, n), p, sub_le(p, n), hp))) : {U32.to_nat(U32.sub(U.U(p), U.U(n))) == Nat.sub(p, n) : Nat})
      : {Nat.is_le(U32.to_nat(U32.min(most, U32.sub(U.U(p), U.U(n)))), _) == True{} : Bool};
     min_le(most, U32.sub(U.U(p), U.U(n)))))

# A sum and a difference
# ----------------------

def word_sub_add(n: Nat, a: Word(n), b: Word(n), c: Bool) -> {Word.adc(n, Word.adc(n, a, b, True{}, Bool.not(c)), b, False{}, c) == a : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, True{}), bt, False{}, False{}), at, word_sub_add(p, at, bt, False{}))
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, False{}), bt, False{}, True{}), at, word_sub_add(p, at, bt, True{}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, False{}), bt, False{}, True{}), at, word_sub_add(p, at, bt, True{}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, False{}), bt, False{}, True{}), at, word_sub_add(p, at, bt, True{}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, True{}), bt, False{}, False{}), at, word_sub_add(p, at, bt, False{}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, True{}), bt, False{}, False{}), at, word_sub_add(p, at, bt, False{}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, True{}), bt, False{}, False{}), at, word_sub_add(p, at, bt, False{}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, True{}, False{}), bt, False{}, True{}), at, word_sub_add(p, at, bt, True{}))

def word_add_sub(n: Nat, a: Word(n), b: Word(n), c: Bool) -> {Word.adc(n, Word.adc(n, a, b, False{}, c), b, True{}, Bool.not(c)) == a : Word(n)}:
  match n a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), bt, True{}, True{}), at, word_add_sub(p, at, bt, False{}))
    case 1n++p WCon{False{}, +at} WCon{False{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), bt, True{}, True{}), at, word_add_sub(p, at, bt, False{}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), bt, True{}, True{}), at, word_add_sub(p, at, bt, False{}))
    case 1n++p WCon{False{}, +at} WCon{True{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{False{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), bt, True{}, False{}), at, word_add_sub(p, at, bt, True{}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, False{}), bt, True{}, True{}), at, word_add_sub(p, at, bt, False{}))
    case 1n++p WCon{True{}, +at} WCon{False{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), bt, True{}, False{}), at, word_add_sub(p, at, bt, True{}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} False{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), bt, True{}, False{}), at, word_add_sub(p, at, bt, True{}))
    case 1n++p WCon{True{}, +at} WCon{True{}, +bt} True{}:
      Equal.cong(Word(p), Word(1n+p), w => WCon{True{}, w}, Word.adc(p, Word.adc(p, at, bt, False{}, True{}), bt, True{}, False{}), at, word_add_sub(p, at, bt, True{}))

def sub_add(a: U32, b: U32) -> {U32.add(U32.sub(a, b), b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, Word.sub(32n, x, y), y), x, word_sub_add(32n, x, y, False{}))

def add_sub(a: U32, b: U32) -> {U32.sub(U32.add(a, b), b) == a : U32}:
  match a b:
    case U32{+x} U32{+y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.sub(32n, Word.add(32n, x, y), y), x, word_add_sub(32n, x, y, False{}))

def add_go(+a: Nat, +b: Nat, +c: Nat) -> {U32.add(U32.add(U.U(a), U.U(b)), U.U(c)) == U32.add(U.U(a), U32.add(U.U(b), U.U(c))) : U32}:
  %Equal.sym(U32, U32.add(U.U(a), U.U(b)), U.U(Nat.add(a, b)), U.add(a, b)) : {U32.add(_, U.U(c)) == U32.add(U.U(a), U32.add(U.U(b), U.U(c))) : U32}
  %Equal.sym(U32, U32.add(U.U(b), U.U(c)), U.U(Nat.add(b, c)), U.add(b, c)) : {U32.add(U.U(Nat.add(a, b)), U.U(c)) == U32.add(U.U(a), _) : U32}
  %Equal.sym(U32, U32.add(U.U(Nat.add(a, b)), U.U(c)), U.U(Nat.add(Nat.add(a, b), c)), U.add(Nat.add(a, b), c)) : {_ == U32.add(U.U(a), U.U(Nat.add(b, c))) : U32}
  %Equal.sym(U32, U32.add(U.U(a), U.U(Nat.add(b, c))), U.U(Nat.add(a, Nat.add(b, c))), U.add(a, Nat.add(b, c))) : {U.U(Nat.add(Nat.add(a, b), c)) == _ : U32}
  Equal.cong(Nat, U32, n => U.U(n), Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c))

def add_assoc(+a: U32, +b: U32, +c: U32) -> {U32.add(U32.add(a, b), c) == U32.add(a, U32.add(b, c)) : U32}:
  %u_nat(a) : {U32.add(U32.add(_, b), c) == U32.add(_, U32.add(b, c)) : U32}
  %u_nat(b) : {U32.add(U32.add(U.U(U32.to_nat(a)), _), c) == U32.add(U.U(U32.to_nat(a)), U32.add(_, c)) : U32}
  %u_nat(c) : {U32.add(U32.add(U.U(U32.to_nat(a)), U.U(U32.to_nat(b))), _) == U32.add(U.U(U32.to_nat(a)), U32.add(U.U(U32.to_nat(b)), _)) : U32}
  add_go(U32.to_nat(a), U32.to_nat(b), U32.to_nat(c))

def add_comm(a: U32, b: U32) -> {U32.add(a, b) == U32.add(b, a) : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, Word.add(32n, x, y), Word.add(32n, y, x), Word.add_comm(32n, x, y))

# the place d - ((l - 1) - i) plus l is one more than d, plus i
def place_sum(+d: U32, +m: U32, +l: U32, +i: U32, em: {U32.add(d, 1) == m : U32}) -> {U32.add(U32.sub(d, U32.sub(U32.sub(l, 1), i)), l) == U32.add(i, m) : U32}:
  +l1 = U32.sub(l, 1)
  +x = U32.sub(l1, i)
  +s = U32.sub(d, x)
  Equal.trans(U32, U32.add(s, l), U32.add(s, U32.add(l1, 1)), U32.add(i, m),
    Equal.cong(U32, U32, z => U32.add(s, z), l, U32.add(l1, 1), Equal.sym(U32, U32.add(l1, 1), l, sub_add(l, 1))),
    Equal.trans(U32, U32.add(s, U32.add(l1, 1)), U32.add(U32.add(s, l1), 1), U32.add(i, m),
      Equal.sym(U32, U32.add(U32.add(s, l1), 1), U32.add(s, U32.add(l1, 1)), add_assoc(s, l1, 1)),
      Equal.trans(U32, U32.add(U32.add(s, l1), 1), U32.add(U32.add(i, d), 1), U32.add(i, m),
        Equal.cong(U32, U32, z => U32.add(z, 1), U32.add(s, l1), U32.add(i, d),
          Equal.trans(U32, U32.add(s, l1), U32.add(s, U32.add(x, i)), U32.add(i, d),
            Equal.cong(U32, U32, z => U32.add(s, z), l1, U32.add(x, i), Equal.sym(U32, U32.add(x, i), l1, sub_add(l1, i))),
            Equal.trans(U32, U32.add(s, U32.add(x, i)), U32.add(U32.add(s, x), i), U32.add(i, d),
              Equal.sym(U32, U32.add(U32.add(s, x), i), U32.add(s, U32.add(x, i)), add_assoc(s, x, i)),
              Equal.trans(U32, U32.add(U32.add(s, x), i), U32.add(d, i), U32.add(i, d),
                Equal.cong(U32, U32, z => U32.add(z, i), U32.add(s, x), d, sub_add(d, x)), add_comm(d, i))))),
        Equal.trans(U32, U32.add(U32.add(i, d), 1), U32.add(i, U32.add(d, 1)), U32.add(i, m), add_assoc(i, d, 1),
          Equal.cong(U32, U32, z => U32.add(i, z), U32.add(d, 1), m, em)))))

# so the index j, whose place that is, is i
def index_is(+d: U32, +m: U32, +n: Nat, +i: U32, +j: Nat, em: {U32.add(d, 1) == m : U32}, hj: {N.fits(32n, j) == True{} : Bool},
  h: {Nat.is_eq(Nat.add(U32.to_nat(U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))), n), Nat.add(j, U32.to_nat(m))) == True{} : Bool}) -> {U32.to_nat(i) == j : Nat}:
  +s = U32.sub(d, U32.sub(U32.sub(U.U(n), 1), i))
  +e = Equal.trans(U32, U32.add(U.U(j), m), U.U(Nat.add(U32.to_nat(s), n)), U32.add(i, m),
    Equal.trans(U32, U32.add(U.U(j), m), U.U(Nat.add(j, U32.to_nat(m))), U.U(Nat.add(U32.to_nat(s), n)),
      Equal.trans(U32, U32.add(U.U(j), m), U32.add(U.U(j), U.U(U32.to_nat(m))), U.U(Nat.add(j, U32.to_nat(m))),
        Equal.cong(U32, U32, z => U32.add(U.U(j), z), m, U.U(U32.to_nat(m)), Equal.sym(U32, U.U(U32.to_nat(m)), m, u_nat(m))), U.add(j, U32.to_nat(m))),
      Equal.cong(Nat, U32, z => U.U(z), Nat.add(j, U32.to_nat(m)), Nat.add(U32.to_nat(s), n),
        Equal.sym(Nat, Nat.add(U32.to_nat(s), n), Nat.add(j, U32.to_nat(m)), K.eq.nat(Nat.add(U32.to_nat(s), n), Nat.add(j, U32.to_nat(m)), h)))),
    Equal.trans(U32, U.U(Nat.add(U32.to_nat(s), n)), U32.add(s, U.U(n)), U32.add(i, m),
      Equal.trans(U32, U.U(Nat.add(U32.to_nat(s), n)), U32.add(U.U(U32.to_nat(s)), U.U(n)), U32.add(s, U.U(n)),
        Equal.sym(U32, U32.add(U.U(U32.to_nat(s)), U.U(n)), U.U(Nat.add(U32.to_nat(s), n)), U.add(U32.to_nat(s), n)),
        Equal.cong(U32, U32, z => U32.add(z, U.U(n)), U.U(U32.to_nat(s)), s, u_nat(s))),
      place_sum(d, m, U.U(n), i, em)))
  Equal.trans(Nat, U32.to_nat(i), U32.to_nat(U.U(j)), j,
    Equal.cong(U32, Nat, z => U32.to_nat(z), i, U.U(j),
      Equal.trans(U32, i, U32.sub(U32.add(i, m), m), U.U(j), Equal.sym(U32, U32.sub(U32.add(i, m), m), i, add_sub(i, m)),
        Equal.trans(U32, U32.sub(U32.add(i, m), m), U32.sub(U32.add(U.U(j), m), m), U.U(j),
          Equal.cong(U32, U32, z => U32.sub(z, m), U32.add(i, m), U32.add(U.U(j), m), Equal.sym(U32, U32.add(U.U(j), m), U32.add(i, m), e)), add_sub(U.U(j), m)))),
    nat_u(j, hj))

# The sizes of a book
# -------------------

def size_top(x: U32) -> {Nat.is_le(U32.to_nat(U32.min(x, 24)), 24n) == True{} : Bool}:
  min_le(x, 24)

def low_min(b: Bool, +x: Word(32n), h: {Nat.is_le(13n, U32.to_nat(U32{x})) == True{} : Bool}, e: {U32.is_lt(U32{x}, 24) == b : Bool}) -> {Nat.is_le(13n, U32.to_nat(Bool.pick(U32, b, U32{x}, 24))) == True{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def low_of(x: U32, h: {Nat.is_le(13n, U32.to_nat(x)) == True{} : Bool}) -> {Nat.is_le(13n, U32.to_nat(U32.min(x, 24))) == True{} : Bool}:
  match x:
    case U32{+w}:
      low_min(U32.is_lt(U32{w}, 24), w, h, {==})

def low_max(b: Bool, +x: Word(32n), e: {U32.is_lt(U32{x}, 13) == b : Bool}) -> {Nat.is_le(13n, U32.to_nat(Bool.pick(U32, b, 13, U32{x}))) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      K.lt.not(U32.to_nat(U32{x}), 13n, (%Lo.lt_nat(U32{x}, 13) : {_ == False{} : Bool}; e))

def max_low(x: U32) -> {Nat.is_le(13n, U32.to_nat(U32.max(x, 13))) == True{} : Bool}:
  match x:
    case U32{+w}:
      low_max(U32.is_lt(U32{w}, 13), w, {==})

def not_12(n: Nat, h: {Nat.is_le(13n, n) == True{} : Bool}) -> {Nat.is_eq(n, 12n) == False{} : Bool}:
  match n:
    case 13n+p:
      {==}
    case 0n:
      K.ff({Nat.is_eq(0n, 12n) == False{} : Bool}, h)
    case 1n:
      K.ff({Nat.is_eq(1n, 12n) == False{} : Bool}, h)
    case 2n:
      K.ff({Nat.is_eq(2n, 12n) == False{} : Bool}, h)
    case 3n:
      K.ff({Nat.is_eq(3n, 12n) == False{} : Bool}, h)
    case 4n:
      K.ff({Nat.is_eq(4n, 12n) == False{} : Bool}, h)
    case 5n:
      K.ff({Nat.is_eq(5n, 12n) == False{} : Bool}, h)
    case 6n:
      K.ff({Nat.is_eq(6n, 12n) == False{} : Bool}, h)
    case 7n:
      K.ff({Nat.is_eq(7n, 12n) == False{} : Bool}, h)
    case 8n:
      K.ff({Nat.is_eq(8n, 12n) == False{} : Bool}, h)
    case 9n:
      K.ff({Nat.is_eq(9n, 12n) == False{} : Bool}, h)
    case 10n:
      K.ff({Nat.is_eq(10n, 12n) == False{} : Bool}, h)
    case 11n:
      K.ff({Nat.is_eq(11n, 12n) == False{} : Bool}, h)
    case 12n:
      K.ff({Nat.is_eq(12n, 12n) == False{} : Bool}, h)

def book_size(+x: U32) -> {Nat.is_eq(U32.to_nat(U32.min(U32.max(x, 13), 24)), 12n) == False{} : Bool}:
  not_12(U32.to_nat(U32.min(U32.max(x, 13), 24)), low_of(U32.max(x, 13), max_low(x)))
