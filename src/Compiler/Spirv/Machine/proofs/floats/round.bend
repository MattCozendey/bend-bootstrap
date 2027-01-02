import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/half.bend as H
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/amount.bend as Am
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../Shader/proofs/meaning.bend as Me
import ../operand.bend as O
import ../words.bend as Wo
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./length.bend as Le
import ./half.bend as Ha
import ../../../../../Shared/proofs/split.bend as By

# The rounding of the machine
# ===========================
#
# Lose, Put and Round are what the machine computes, on words. For a number of 32 digits or fewer,
# Round gives the float that Float.round of ../../../../../Shared/num/float.bend gives.

def odd.half(f: Nat) -> Bool:
  Q.odd(Q.half(Q.half(Q.half(f))))

def half.half2(f: Nat) -> Nat:
  Q.half(Q.half(Q.half(Q.half(f))))

def half.half(f: Nat) -> Nat:
  Q.half(Q.half(Q.half(Q.half(Q.half(f)))))

def odd.half2(f: Nat) -> Bool:
  Q.odd(Q.half(Q.half(half.half(f))))

def half.half3(f: Nat) -> Nat:
  Q.half(Q.half(Q.half(half.half(f))))

def and.half(+f: Nat) -> Bool:
  Bool.and(odd.half2(f), Bool.or(Bool.or(Bool.or(Q.odd(f), Bool.or(Q.odd(Q.half(f)), Bool.or(Q.odd(Q.half(Q.half(f))), Bool.or(odd.half(f), Bool.or(Q.odd(half.half2(f)), Bool.or(Q.odd(half.half(f)), False{})))))), Q.odd(Q.half(half.half(f)))), Q.odd(Q.half(Q.half(Q.half(half.half(f)))))))

def Few(+n: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(n, 31)), n, 31)

# v without its last n digits
def Lose.by(+v: U32, +n: Nat) -> U32:
  U32.or(O.Right(v, n), Me.Bit(U32.is_ne(O.Left(O.Right(v, n), n), v)))

def Lose(+v: U32, +n: U32) -> U32:
  Lose.by(v, Wo.Bits(Few(n)))

# the bits of the exponent e and the digits f, without the sign
def Sum(+e: U32, +f: U32) -> U32:
  U32.add(U32.add(O.Left(e, 23n), O.Right(f, 8n)), Me.Bit(Ha.More(f)))

def Put(+e: U32, +f: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(e, 254)), Sum(e, f), 2139095040)

# of 32 digits, the first of which is not 0
def Last(+s: U32, +e: U32, +f: U32) -> U32:
  Bool.pick(U32, U32.is_ge(e, 2147483648), U32.or(Put(0, Lose(f, U32.sub(0, e))), s), U32.or(Put(e, f), s))

def Shift(+m: U32) -> U32:
  U32.sub(32, Le.Len(m))

def Round(+s: U32, +e: U32, +m: U32) -> U32:
  Bool.pick(U32, U32.is_ne(m, 0), Last(s, U32.sub(U32.sub(e, Shift(m)), 1), O.Left(m, Wo.Bits(Shift(m)))), U32.or(0, s))

# the last digit of m is also 1 when b
# the digits that stay are the number when none of the others is 1
def lost(k: Nat, +n: Nat) -> {Nat.is_eq(Q.times2(k, Q.halved(k, n)), n) == Bool.not(Dg.Lost(k, n)) : Bool}:
  match k:
    case 0n:
      K.eq.refl(n)
    case 1n++p:
      -t3 = Nat.is_eq(Q.times2(p, Q.halved(p, Q.half(n))), Q.half(n))
      -t2 = Dg.Lost(p, Q.half(n))
      -t1 = Bool.not(Bool.or(Q.odd(n), t2))
      %Q.times2.out(p, Q.halved(p, Q.half(n))) : {Nat.is_eq(_, n) == Bool.not(Dg.Lost(1n+p, n)) : Bool}
      %Q.halves(n) : {Nat.is_eq(Nat.double(Q.times2(p, Q.halved(p, Q.half(n)))), _) == t1 : Bool}
      %Q.cmp.bit(False{}, Q.odd(n), Q.times2(p, Q.halved(p, Q.half(n))), Q.half(n)) : {Cmp.is_eq(_) == t1 : Bool}
      %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, Q.odd(n), Nat.cmp(Q.times2(p, Q.halved(p, Q.half(n))), Q.half(n)))), Bool.and(Bool.not(Q.odd(n)), t3), {\{True: \{LT: {==}; \{EQ: {==}; \{GT: {==}; \{}}}}; \{False: \{LT: {==}; \{EQ: {==}; \{GT: {==}; \{}}}}; \{}}} : @b2: Bool -> @c2: Cmp -> {Cmp.is_eq(Word.cmp.fin(False{}, b2, c2)) == Bool.and(Bool.not(b2), Cmp.is_eq(c2)) : Bool}}(Q.odd(n), Nat.cmp(Q.times2(p, Q.halved(p, Q.half(n))), Q.half(n)))) : {_ == t1 : Bool}
      %Equal.sym(Bool, t3, Bool.not(t2), lost(p, Q.half(n))) : {Bool.and(Bool.not(Q.odd(n)), _) == t1 : Bool}
      By.bool(Q.odd(n), a => {Bool.and(Bool.not(a), Bool.not(t2)) == Bool.not(Bool.or(a, t2)) : Bool}, {==}, {==})

def or.bit(b: Bool, +m: Nat) -> {U32.or(Gr.U(m), Me.Bit(b)) == Gr.U(Dg.Jam(b, m)) : U32}:
  match b:
    case True{}:
      +t1 = N.from(31n, Q.half(m))
      %Equal.sym(Word(32n), N.from(32n, m), WCon{Q.odd(m), t1}, Q.from.half(m, 31n)) : {U32.or(U32{_}, 1) == Gr.U(Q.bit(b, Q.half(m))) : U32}
      %Equal.sym(Word(32n), N.from(32n, Q.bit(b, Q.half(m))), WCon{b, t1}, Q.from.bit(b, Q.half(m), 31n)) : {U32.or(U32{WCon{Q.odd(m), t1}}, 1) == U32{_} : U32}
      %W.con2.eq(31n, Bool.or(Q.odd(m), b), b, Word.or(31n, t1, Word.zero(31n)), t1, K.or.t(Q.odd(m)), W.or.zero(31n, t1)) : {U32{WCon{Bool.or(Q.odd(m), b), Word.or(31n, t1, Word.zero(31n))}} == U32{_} : U32}
      {==}
    case False{}:
      H.u32.or.zero(Gr.U(m))

def half.back(b: Bool, +a: Nat, +m: Nat, -n: Nat, +h: L.Le(a, m), e: {Q.bit(b, m) == n : Nat}) -> L.Le(Nat.double(a), n):
  match b:
    case True{}:
      %e : L.Le(Nat.double(a), _)
      L.le([a, m], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], L.T{L.V{0n}}, L.P{L.C{1n}, L.T{L.V{1n}}}, (h, (h, {==})))
    case False{}:
      %e : L.Le(Nat.double(a), _)
      L.le([a, m], [L.F{L.V{0n}, L.V{1n}}, L.F{L.V{0n}, L.V{1n}}], L.T{L.V{0n}}, L.T{L.V{1n}}, (h, (h, {==})))

def back.le(k: Nat, +n: Nat) -> L.Le(Q.times2(k, Q.halved(k, n)), n):
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++p:
      %Q.times2.out(p, Q.halved(p, Q.half(n))) : L.Le(_, n)
      half.back(Q.odd(n), Q.times2(p, Q.halved(p, Q.half(n))), Q.half(n), n, back.le(p, Q.half(n)), Q.halves(n))

def lose.by(+k: Nat, +n: Nat, +h: Nu.Fits(n)) -> {Lose.by(Gr.U(n), k) == Gr.U(Dg.Lose(k, n)) : U32}:
  -t4 = Nat.is_eq(Q.times2(k, Q.halved(k, n)), n)
  -t3 = Bool.not(Dg.Lost(k, n))
  -t2 = Gr.U(Dg.Lose(k, n))
  -t1 = Gr.U(Q.halved(k, n))
  %Equal.sym(U32, O.Right(Gr.U(n), k), t1, Nu.right(k, n, h)) : {U32.or(_, Me.Bit(U32.is_ne(O.Left(_, k), Gr.U(n)))) == t2 : U32}
  %Equal.sym(U32, O.Left(t1, k), Gr.U(Q.times2(k, Q.halved(k, n))), Nu.left(k, Q.halved(k, n))) : {U32.or(t1, Me.Bit(U32.is_ne(_, Gr.U(n)))) == t2 : U32}
  %Equal.sym(Bool, U32.is_eq(Gr.U(Q.times2(k, Q.halved(k, n))), Gr.U(n)), t4, Nu.eq(Q.times2(k, Q.halved(k, n)), n, N.fits.le(32n, Q.times2(k, Q.halved(k, n)), n, back.le(k, n), h), h)) :
    {U32.or(t1, Me.Bit(Bool.not(_))) == t2 : U32}
  %Equal.sym(Bool, t4, t3, lost(k, n)) : {U32.or(t1, Me.Bit(Bool.not(_))) == t2 : U32}
  %Equal.sym(Nat, Dg.Lose(k, n), Dg.Jam(Dg.Lost(k, n), Q.halved(k, n)), By.nat(k, k2 => Dg.Eq(Dg.Lose(k2, n), Dg.Jam(Dg.Lost(k2, n), Q.halved(k2, n))), {==}, p => Dg.lose.is(p, n))) : {U32.or(t1, Me.Bit(Bool.not(t3))) == Gr.U(_) : U32}
  %Equal.sym(Bool, Bool.not(t3), Dg.Lost(k, n), Su.not.not(Dg.Lost(k, n))) : {U32.or(t1, Me.Bit(_)) == Gr.U(Dg.Jam(Dg.Lost(k, n), Q.halved(k, n))) : U32}
  or.bit(Dg.Lost(k, n), Q.halved(k, n))

# by at most 31 digits
def Least(+d: Nat, +n: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(d, n), d, n)

def amount(+n: Nat, h: K.Yes(Nat.is_lt(n, 32n))) -> {Wo.Bits(Gr.U(n)) == n : Nat}:
  %N.u32.from(n) : {Wo.Bits(_) == n : Nat}
  Am.amount32(n, h)

def lose(+n: Nat, +d: Nat, +h: Nu.Fits(n), +g: Nu.Fits(d)) -> {Lose(Gr.U(n), Gr.U(d)) == Gr.U(Dg.Lose(Least(d, 31n), n)) : U32}:
  %Equal.sym(Nat, Wo.Bits(Few(Gr.U(d))), Least(d, 31n), (%Equal.sym(Bool, U32.is_lt(Gr.U(d), 31), Nat.is_lt(d, 31n), Nu.lt(d, 31n, g, {==})) : {Wo.Bits(Me.Pick(Me.Bit(_), Gr.U(d), 31)) == Least(d, 31n) : Nat}; By.bool.of(Nat.is_lt(d, 31n), b => {Wo.Bits(Me.Pick(Me.Bit(b), Gr.U(d), 31)) == Bool.pick(Nat, b, d, 31n) : Nat}, e => amount(d, K.lt.succ(d, 31n, e)), e => {==}))) : {Lose.by(Gr.U(n), _) == Gr.U(Dg.Lose(Least(d, 31n), n)) : U32}
  lose.by(Least(d, 31n), n, h)

def sum(+b: Nat, +f: Nat, +h: Nu.Fits(f)) -> {Sum(Gr.U(b), Gr.U(f)) == Gr.U(Nat.add(Q.times2(23n, b), Fi.Keep(Dg.Lose(6n, f)))) : U32}:
  -t12 = N.from(25n, Q.half(Q.half(half.half(f))))
  -t11 = Gr.U(Q.halved(8n, f))
  -t10 = Gr.U(Q.times2(23n, b))
  -t9 = Q.odd(Q.halved(8n, f))
  +t8 = Fi.Up(Dg.Lose(6n, f))
  -t7 = Gr.U(Nat.add(Q.times2(23n, b), Fi.Keep(Dg.Lose(6n, f))))
  +t6 = Q.odd(half.half(f))
  +t5 = Q.odd(Q.half(f))
  +t4 = N.from(24n, half.half3(f))
  +t3 = Q.odd(half.half2(f))
  +t2 = Q.odd(Q.half(half.half(f)))
  +t1 = Q.odd(Q.half(Q.half(f)))
  %Equal.sym(U32, O.Left(Gr.U(b), 23n), t10, Nu.left(23n, b)) : {U32.add(U32.add(_, O.Right(Gr.U(f), 8n)), Me.Bit(Ha.More(Gr.U(f)))) == t7 : U32}
  %Equal.sym(U32, O.Right(Gr.U(f), 8n), t11, Nu.right(8n, f, h)) : {U32.add(U32.add(t10, _), Me.Bit(Ha.More(Gr.U(f)))) == t7 : U32}
  %Equal.sym(Bool, Ha.More(Gr.U(f)), t8, (%Equal.sym(U32, O.Right(Gr.U(f), 8n), t11, Nu.right(8n, f, h)) : {U32.is_lt(128, U32.add(U32.and(Gr.U(f), 255), U32.and(_, 1))) == t8 : Bool}; %Equal.sym(U32, U32.and(t11, 1), Me.Bit(t9), Ha.first(Q.halved(8n, f))) : {U32.is_lt(128, U32.add(U32.and(Gr.U(f), 255), _)) == t8 : Bool}; %Equal.sym(Word(32n), N.from(32n, f), WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}}, (%Equal.sym(Word(32n), N.from(32n, f), WCon{Q.odd(f), N.from(31n, Q.half(f))}, Q.from.half(f, 31n)) : {_ == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; %Equal.sym(Word(31n), N.from(31n, Q.half(f)), WCon{t5, N.from(30n, Q.half(Q.half(f)))}, Q.from.half(Q.half(f), 30n)) : {WCon{Q.odd(f), _} == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; %Equal.sym(Word(30n), N.from(30n, Q.half(Q.half(f))), WCon{t1, N.from(29n, Q.half(Q.half(Q.half(f))))}, Q.from.half(Q.half(Q.half(f)), 29n)) : {WCon{Q.odd(f), WCon{t5, _}} == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; %Equal.sym(Word(29n), N.from(29n, Q.half(Q.half(Q.half(f)))), WCon{odd.half(f), N.from(28n, half.half2(f))}, Q.from.half(Q.half(Q.half(Q.half(f))), 28n)) : {WCon{Q.odd(f), WCon{t5, WCon{t1, _}}} == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; %Equal.sym(Word(28n), N.from(28n, half.half2(f)), WCon{t3, N.from(27n, half.half(f))}, Q.from.half(half.half2(f), 27n)) : {WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), _}}}} == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; %Equal.sym(Word(27n), N.from(27n, half.half(f)), WCon{t6, N.from(26n, Q.half(half.half(f)))}, Q.from.half(half.half(f), 26n)) : {WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, _}}}}} == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; %Equal.sym(Word(26n), N.from(26n, Q.half(half.half(f))), WCon{t2, t12}, Q.from.half(Q.half(half.half(f)), 25n)) : {WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, _}}}}}} == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; %Equal.sym(Word(25n), t12, WCon{odd.half2(f), t4}, Q.from.half(Q.half(Q.half(half.half(f))), 24n)) : {WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, _}}}}}}} == WCon{Q.odd(f), WCon{t5, WCon{t1, WCon{odd.half(f), WCon{t3, WCon{t6, WCon{t2, WCon{odd.half2(f), t4}}}}}}}} : Word(32n)}; {==})) : {U32.is_lt(128, U32.add(U32.and(U32{_}, 255), Me.Bit(t9))) == t8 : Bool}; %Equal.sym(Word(24n), Word.and(24n, t4, Word.zero(24n)), Word.zero(24n), W.and.zero(24n, t4)) : {U32.is_lt(128, U32.add(U32{WCon{Bool.and(Q.odd(f), True{}), WCon{Bool.and(t5, True{}), WCon{Bool.and(t1, True{}), WCon{Bool.and(odd.half(f), True{}), WCon{Bool.and(t3, True{}), WCon{Bool.and(t6, True{}), WCon{Bool.and(t2, True{}), WCon{Bool.and(odd.half2(f), True{}), _}}}}}}}}}, Me.Bit(t9))) == t8 : Bool}; %{(%Equal.sym(Nat, Q.half(Q.half(Dg.Lose(6n, f))), Q.halved(8n, f), Dg.halved.lose(1n, 6n, f)) : {and.half(f) == Bool.and(Q.odd(Q.half(Dg.Lose(6n, f))), Bool.or(Q.odd(Dg.Lose(6n, f)), Q.odd(_))) : Bool}; %Equal.sym(Nat, Q.half(Dg.Lose(6n, f)), Q.halved(7n, f), Dg.halved.lose(0n, 6n, f)) : {and.half(f) == Bool.and(Q.odd(_), Bool.or(Q.odd(Dg.Lose(6n, f)), t9)) : Bool}; %Equal.sym(Nat, Dg.Lose(6n, f), Dg.Jam(Dg.Lost(6n, f), Q.halved(6n, f)), Dg.lose.is(5n, f)) : {and.half(f) == Bool.and(Q.odd(Q.halved(7n, f)), Bool.or(Q.odd(_), t9)) : Bool}; %Equal.sym(Bool, Q.odd(Dg.Jam(Dg.Lost(6n, f), Q.halved(6n, f))), Bool.or(Dg.Lost(6n, f), Q.odd(Q.halved(6n, f))), Dg.jam.odd(Dg.Lost(6n, f), Q.halved(6n, f))) : {and.half(f) == Bool.and(Q.odd(Q.halved(7n, f)), Bool.or(_, t9)) : Bool}; {==}) : {and.half(f) == t8 : Bool}} : {U32.is_lt(128, U32.add(U32{WCon{Bool.and(Q.odd(f), True{}), WCon{Bool.and(t5, True{}), WCon{Bool.and(t1, True{}), WCon{Bool.and(odd.half(f), True{}), WCon{Bool.and(t3, True{}), WCon{Bool.and(t6, True{}), WCon{Bool.and(t2, True{}), WCon{Bool.and(odd.half2(f), True{}), Word.zero(24n)}}}}}}}}}, Me.Bit(t9))) == _ : Bool}; K.same(U32.is_lt(128, U32.add(U32{WCon{Bool.and(Q.odd(f), True{}), WCon{Bool.and(t5, True{}), WCon{Bool.and(t1, True{}), WCon{Bool.and(odd.half(f), True{}), WCon{Bool.and(t3, True{}), WCon{Bool.and(t6, True{}), WCon{Bool.and(t2, True{}), WCon{Bool.and(odd.half2(f), True{}), Word.zero(24n)}}}}}}}}}, Me.Bit(Q.odd(half.half3(f))))), Bool.and(odd.half2(f), Bool.or(Bool.or(Bool.or(Q.odd(f), Bool.or(t5, Bool.or(t1, Bool.or(odd.half(f), Bool.or(t3, Bool.or(t6, False{})))))), t2), Q.odd(half.half3(f)))), Ha.all([Q.odd(half.half3(f)), odd.half2(f), t2, t6, t3, odd.half(f), t1, t5, Q.odd(f)], Nil{}, {==})))) : {U32.add(U32.add(t10, t11), Me.Bit(_)) == t7 : U32}
  %Equal.sym(U32, Me.Bit(t8), Gr.U(Dv.one(t8)), By.bool(t8, b2 => {Me.Bit(b2) == Gr.U(Dv.one(b2)) : U32}, {==}, {==})) : {U32.add(U32.add(t10, t11), _) == t7 : U32}
  %Dg.halved.lose(1n, 6n, f) : {U32.add(U32.add(t10, Gr.U(_)), Gr.U(Dv.one(t8))) == t7 : U32}
  Gr.eq([Q.times2(23n, b), Q.half(Q.half(Dg.Lose(6n, f))), Dv.one(t8)], [], Gr.G.a{Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.n{L.V{1n}}}, Gr.G.n{L.V{2n}}}, Gr.G.n{L.P{L.V{0n}, L.P{L.V{2n}, L.V{1n}}}}, {==})

# the sign s as a word
def Sign(s: Bool) -> U32:
  U32{Sd.Word.cat(31n, 1n, Word.zero(31n), WCon{s, WNil{}})}

def or.cat(n: Nat, +s: Bool, w: Word(n)) -> {Word.or(Nat.add(n, 1n), Sd.Word.pad(n, 1n, w), Sd.Word.cat(n, 1n, Word.zero(n), WCon{s, WNil{}})) == Sd.Word.cat(n, 1n, w, WCon{s, WNil{}}) : Word(Nat.add(n, 1n))}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con2.eq(Nat.add(p, 1n), Bool.or(b, False{}), b, Word.or(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t), Sd.Word.cat(p, 1n, Word.zero(p), WCon{s, WNil{}})), Sd.Word.cat(p, 1n, t, WCon{s, WNil{}}), K.or.f(b), or.cat(p, s, t))

def inf(s: Bool) -> {U32.or(2139095040, Sign(s)) == U32{Fi.Inf(s)} : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}
