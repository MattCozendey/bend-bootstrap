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
import ../../../Shader/proofs/meaning.bend as Me
import ../operand.bend as O
import ../words.bend as Wo
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../../Shared/proofs/bools.bend as Bo
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./length.bend as Le
import ./half.bend as Ha
import ../../../../../Shared/proofs/nums.bend as Nms

# The rounding of the machine
# ===========================
#
# Lose, Put and Round are what the machine computes, on words. For a number of 32 digits or fewer,
# Round gives the float that Float.round of ../../../../../Shared/num/float.bend gives.

def Few(+n: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(n, 31)), n, 31)

# v without its last n digits
def Lose.by(+v: U32, +n: Nat) -> U32:
  U32.or(O.Right(v, n), Me.Bit(U32.is_ne(O.Left(O.Right(v, n), n), v)))

def Lose(+v: U32, +n: U32) -> U32:
  Lose.by(v, Wo.Bits(Few(n)))

# the bits of the exponent e and the digits f, without the sign
def Sum(+e: U32, +f: U32) -> U32:
  U32.add(U32.add(O.Left(e, Nms.n23()), O.Right(f, 8n)), Me.Bit(Ha.More(f)))

def Put(+e: U32, +f: U32) -> U32:
  Me.Pick(Me.Bit(U32.is_lt(e, 254)), Sum(e, f), 2139095040)

# of 32 digits, the first of which is not 0
def Last(+s: U32, +e: U32, +f: U32) -> U32:
  Bool.pick(U32, U32.is_ge(e, 2147483648), U32.or(Put(0, Lose(f, U32.sub(0, e))), s), U32.or(Put(e, f), s))

def Shift(+m: U32) -> U32:
  U32.sub(32, Le.Len(m))

def Round(+s: U32, +e: U32, +m: U32) -> U32:
  Bool.pick(U32, U32.is_ne(m, 0), Last(s, U32.sub(U32.sub(e, Shift(m)), 1), O.Left(m, Wo.Bits(Shift(m)))), U32.or(0, s))

# Digits that are lost
# --------------------

def fin.even(b: Bool, c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(False{}, b, c)) == Bool.and(Bool.not(b), Cmp.is_eq(c)) : Bool}:
  match b c:
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}

def not.or(a: Bool, -b: Bool) -> {Bool.and(Bool.not(a), Bool.not(b)) == Bool.not(Bool.or(a, b)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def lost.bit(+b: Bool, +p: Nat, +m: Nat, -n: Nat, e: {Q.bit(b, m) == n : Nat}, h: {Nat.is_eq(Q.times2(p, Q.halved(p, m)), m) == Bool.not(Dg.Lost(p, m)) : Bool}) -> {Nat.is_eq(Nat.double(Q.times2(p, Q.halved(p, m))), n) == Bool.not(Bool.or(b, Dg.Lost(p, m))) : Bool}:
  %e : {Nat.is_eq(Nat.double(Q.times2(p, Q.halved(p, m))), _) == Bool.not(Bool.or(b, Dg.Lost(p, m))) : Bool}
  %Q.cmp.bit(False{}, b, Q.times2(p, Q.halved(p, m)), m) : {Cmp.is_eq(_) == Bool.not(Bool.or(b, Dg.Lost(p, m))) : Bool}
  %Equal.sym(Bool, Cmp.is_eq(Word.cmp.fin(False{}, b, Nat.cmp(Q.times2(p, Q.halved(p, m)), m))), Bool.and(Bool.not(b), Nat.is_eq(Q.times2(p, Q.halved(p, m)), m)), fin.even(b, Nat.cmp(Q.times2(p, Q.halved(p, m)), m))) : {_ == Bool.not(Bool.or(b, Dg.Lost(p, m))) : Bool}
  %Equal.sym(Bool, Nat.is_eq(Q.times2(p, Q.halved(p, m)), m), Bool.not(Dg.Lost(p, m)), h) : {Bool.and(Bool.not(b), _) == Bool.not(Bool.or(b, Dg.Lost(p, m))) : Bool}
  not.or(b, Dg.Lost(p, m))

# the last digit of m is also 1 when b
# the digits that stay are the number when none of the others is 1
def lost(k: Nat, +n: Nat) -> {Nat.is_eq(Q.times2(k, Q.halved(k, n)), n) == Bool.not(Dg.Lost(k, n)) : Bool}:
  match k:
    case 0n:
      K.eq.refl(n)
    case 1n++p:
      %Q.times2.out(p, Q.halved(p, Q.half(n))) : {Nat.is_eq(_, n) == Bool.not(Dg.Lost(1n+p, n)) : Bool}
      lost.bit(Q.odd(n), p, Q.half(n), n, Q.halves(n), lost(p, Q.half(n)))

def or.bit(b: Bool, +m: Nat) -> {U32.or(Gr.U(m), Me.Bit(b)) == Gr.U(Dg.Jam(b, m)) : U32}:
  match b:
    case True{}:
      %Equal.sym(Word(Nms.n32()), N.from(Nms.n32(), m), WCon{Q.odd(m), N.from(Nms.n31(), Q.half(m))}, Q.from.half(m, Nms.n31())) : {U32.or(U32{_}, 1) == Gr.U(Q.bit(True{}, Q.half(m))) : U32}
      %Equal.sym(Word(Nms.n32()), N.from(Nms.n32(), Q.bit(True{}, Q.half(m))), WCon{True{}, N.from(Nms.n31(), Q.half(m))}, Q.from.bit(True{}, Q.half(m), Nms.n31())) : {U32.or(U32{WCon{Q.odd(m), N.from(Nms.n31(), Q.half(m))}}, 1) == U32{_} : U32}
      Equal.cong(Word(Nms.n32()), U32, w => U32{w}, WCon{Bool.or(Q.odd(m), True{}), Word.or(Nms.n31(), N.from(Nms.n31(), Q.half(m)), Word.zero(Nms.n31()))}, WCon{True{}, N.from(Nms.n31(), Q.half(m))},
        W.con2.eq(Nms.n31(), Bool.or(Q.odd(m), True{}), True{}, Word.or(Nms.n31(), N.from(Nms.n31(), Q.half(m)), Word.zero(Nms.n31())), N.from(Nms.n31(), Q.half(m)), K.or.t(Q.odd(m)), W.or.zero(Nms.n31(), N.from(Nms.n31(), Q.half(m)))))
    case False{}:
      H.u32.or.zero(Gr.U(m))

def halved.le(k: Nat, +n: Nat) -> Li.Le(Q.halved(k, n), n):
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++p:
      K.le.trans(Q.halved(p, Q.half(n)), Q.half(n), n, halved.le(p, Q.half(n)), Q.half.le(n))

def half.back(b: Bool, +a: Nat, +m: Nat, -n: Nat, +h: Li.Le(a, m), e: {Q.bit(b, m) == n : Nat}) -> Li.Le(Nat.double(a), n):
  match b:
    case True{}:
      %e : Li.Le(Nat.double(a), _)
      Li.le([a, m], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}, (h, (h, Unit{})), {==})
    case False{}:
      %e : Li.Le(Nat.double(a), _)
      Li.le([a, m], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.d{Li.E.v{1n}}, (h, (h, Unit{})), {==})

def back.le(k: Nat, +n: Nat) -> Li.Le(Q.times2(k, Q.halved(k, n)), n):
  match k:
    case 0n:
      K.le.refl(n)
    case 1n++p:
      %Q.times2.out(p, Q.halved(p, Q.half(n))) : Li.Le(_, n)
      half.back(Q.odd(n), Q.times2(p, Q.halved(p, Q.half(n))), Q.half(n), n, back.le(p, Q.half(n)), Q.halves(n))

def lose.is(k: Nat, +n: Nat) -> Dg.Eq(Dg.Lose(k, n), Dg.Jam(Dg.Lost(k, n), Q.halved(k, n))):
  match k:
    case 0n:
      {==}
    case 1n+p:
      Dg.lose.is(p, n)

def lose.by(+k: Nat, +n: Nat, +h: Nu.Fits(n)) -> {Lose.by(Gr.U(n), k) == Gr.U(Dg.Lose(k, n)) : U32}:
  %Equal.sym(U32, O.Right(Gr.U(n), k), Gr.U(Q.halved(k, n)), Nu.right(k, n, h)) : {U32.or(_, Me.Bit(U32.is_ne(O.Left(_, k), Gr.U(n)))) == Gr.U(Dg.Lose(k, n)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(Q.halved(k, n)), k), Gr.U(Q.times2(k, Q.halved(k, n))), Nu.left(k, Q.halved(k, n))) : {U32.or(Gr.U(Q.halved(k, n)), Me.Bit(U32.is_ne(_, Gr.U(n)))) == Gr.U(Dg.Lose(k, n)) : U32}
  %Equal.sym(Bool, U32.is_eq(Gr.U(Q.times2(k, Q.halved(k, n))), Gr.U(n)), Nat.is_eq(Q.times2(k, Q.halved(k, n)), n), Nu.eq(Q.times2(k, Q.halved(k, n)), n, N.fits.le(Nms.n32(), Q.times2(k, Q.halved(k, n)), n, back.le(k, n), h), h)) :
    {U32.or(Gr.U(Q.halved(k, n)), Me.Bit(Bool.not(_))) == Gr.U(Dg.Lose(k, n)) : U32}
  %Equal.sym(Bool, Nat.is_eq(Q.times2(k, Q.halved(k, n)), n), Bool.not(Dg.Lost(k, n)), lost(k, n)) : {U32.or(Gr.U(Q.halved(k, n)), Me.Bit(Bool.not(_))) == Gr.U(Dg.Lose(k, n)) : U32}
  %Equal.sym(Nat, Dg.Lose(k, n), Dg.Jam(Dg.Lost(k, n), Q.halved(k, n)), lose.is(k, n)) : {U32.or(Gr.U(Q.halved(k, n)), Me.Bit(Bool.not(Bool.not(Dg.Lost(k, n))))) == Gr.U(_) : U32}
  %Equal.sym(Bool, Bool.not(Bool.not(Dg.Lost(k, n))), Dg.Lost(k, n), Bo.not.not(Dg.Lost(k, n))) : {U32.or(Gr.U(Q.halved(k, n)), Me.Bit(_)) == Gr.U(Dg.Jam(Dg.Lost(k, n), Q.halved(k, n))) : U32}
  or.bit(Dg.Lost(k, n), Q.halved(k, n))

# by at most 31 digits
def Least(+d: Nat, +n: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_lt(d, n), d, n)

def amount(+n: Nat, h: {Nat.is_lt(n, Nms.n32()) == True{} : Bool}) -> {Wo.Bits(Gr.U(n)) == n : Nat}:
  %N.u32.from(n) : {Wo.Bits(_) == n : Nat}
  Am.amount32(n, h)

def few.if(b: Bool, +d: Nat, e: {Nat.is_lt(d, Nms.n31()) == b : Bool}) -> {Wo.Bits(Me.Pick(Me.Bit(b), Gr.U(d), 31)) == Bool.pick(Nat, b, d, Nms.n31()) : Nat}:
  match b:
    case True{}:
      amount(d, K.lt.succ(d, Nms.n31(), e))
    case False{}:
      {==}

def few(+d: Nat, +h: Nu.Fits(d)) -> {Wo.Bits(Few(Gr.U(d))) == Least(d, Nms.n31()) : Nat}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(d), 31), Nat.is_lt(d, Nms.n31()), Nu.lt(d, Nms.n31(), h, {==})) : {Wo.Bits(Me.Pick(Me.Bit(_), Gr.U(d), 31)) == Least(d, Nms.n31()) : Nat}
  few.if(Nat.is_lt(d, Nms.n31()), d, {==})

def lose(+n: Nat, +d: Nat, +h: Nu.Fits(n), +g: Nu.Fits(d)) -> {Lose(Gr.U(n), Gr.U(d)) == Gr.U(Dg.Lose(Least(d, Nms.n31()), n)) : U32}:
  %Equal.sym(Nat, Wo.Bits(Few(Gr.U(d))), Least(d, Nms.n31()), few(d, g)) : {Lose.by(Gr.U(n), _) == Gr.U(Dg.Lose(Least(d, Nms.n31()), n)) : U32}
  lose.by(Least(d, Nms.n31()), n, h)

# The sum
# -------

def one(b: Bool) -> {Me.Bit(b) == Gr.U(Fi.One(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sum(+b: Nat, +f: Nat, +h: Nu.Fits(f)) -> {Sum(Gr.U(b), Gr.U(f)) == Gr.U(Nat.add(Q.times2(Nms.n23(), b), Fi.Keep(Dg.Lose(6n, f)))) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(b), Nms.n23()), Gr.U(Q.times2(Nms.n23(), b)), Nu.left(Nms.n23(), b)) : {U32.add(U32.add(_, O.Right(Gr.U(f), 8n)), Me.Bit(Ha.More(Gr.U(f)))) == Gr.U(Nat.add(Q.times2(Nms.n23(), b), Fi.Keep(Dg.Lose(6n, f)))) : U32}
  %Equal.sym(U32, O.Right(Gr.U(f), 8n), Gr.U(Q.halved(8n, f)), Nu.right(8n, f, h)) : {U32.add(U32.add(Gr.U(Q.times2(Nms.n23(), b)), _), Me.Bit(Ha.More(Gr.U(f)))) == Gr.U(Nat.add(Q.times2(Nms.n23(), b), Fi.Keep(Dg.Lose(6n, f)))) : U32}
  %Equal.sym(Bool, Ha.More(Gr.U(f)), Fi.Up(Dg.Lose(6n, f)), Ha.up(f, h)) : {U32.add(U32.add(Gr.U(Q.times2(Nms.n23(), b)), Gr.U(Q.halved(8n, f))), Me.Bit(_)) == Gr.U(Nat.add(Q.times2(Nms.n23(), b), Fi.Keep(Dg.Lose(6n, f)))) : U32}
  %Equal.sym(U32, Me.Bit(Fi.Up(Dg.Lose(6n, f))), Gr.U(Fi.One(Fi.Up(Dg.Lose(6n, f)))), one(Fi.Up(Dg.Lose(6n, f)))) : {U32.add(U32.add(Gr.U(Q.times2(Nms.n23(), b)), Gr.U(Q.halved(8n, f))), _) == Gr.U(Nat.add(Q.times2(Nms.n23(), b), Fi.Keep(Dg.Lose(6n, f)))) : U32}
  %Dg.halved.lose(1n, 6n, f) : {U32.add(U32.add(Gr.U(Q.times2(Nms.n23(), b)), Gr.U(_)), Gr.U(Fi.One(Fi.Up(Dg.Lose(6n, f))))) == Gr.U(Nat.add(Q.times2(Nms.n23(), b), Fi.Keep(Dg.Lose(6n, f)))) : U32}
  Gr.eq([Q.times2(Nms.n23(), b), Q.half(Q.half(Dg.Lose(6n, f))), Fi.One(Fi.Up(Dg.Lose(6n, f)))], [], Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}}, {==})

# the sign s as a word
def Sign(s: Bool) -> U32:
  U32{Sd.Word.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{s, WNil{}})}

def or.cat(n: Nat, +s: Bool, w: Word(n)) -> {Word.or(Nat.add(n, 1n), Sd.Word.pad(n, 1n, w), Sd.Word.cat(n, 1n, Word.zero(n), WCon{s, WNil{}})) == Sd.Word.cat(n, 1n, w, WCon{s, WNil{}}) : Word(Nat.add(n, 1n))}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      W.con2.eq(Nat.add(p, 1n), Bool.or(b, False{}), b, Word.or(Nat.add(p, 1n), Sd.Word.pad(p, 1n, t), Sd.Word.cat(p, 1n, Word.zero(p), WCon{s, WNil{}})), Sd.Word.cat(p, 1n, t, WCon{s, WNil{}}), K.or.f(b), or.cat(p, s, t))

def sign.or(s: Bool, w: Word(Nms.n31())) -> {U32.or(U32{Sd.Word.pad(Nms.n31(), 1n, w)}, Sign(s)) == U32{Sd.Word.cat(Nms.n31(), 1n, w, WCon{s, WNil{}})} : U32}:
  Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.or(Nms.n32(), Sd.Word.pad(Nms.n31(), 1n, w), Sd.Word.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{s, WNil{}})), Sd.Word.cat(Nms.n31(), 1n, w, WCon{s, WNil{}}), or.cat(Nms.n31(), s, w))

def float(+s: Bool, +m: Nat, +h: Ne.Fits(Nms.n31(), m)) -> {U32.or(Gr.U(m), Sign(s)) == U32{Fi.Float(s, m)} : U32}:
  %N.pad(m, Nms.n31(), 1n, h) : {U32.or(U32{_}, Sign(s)) == U32{Fi.Float(s, m)} : U32}
  sign.or(s, N.from(Nms.n31(), m))

def inf(s: Bool) -> {U32.or(2139095040, Sign(s)) == U32{Fi.Inf(s)} : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}
