import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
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
import ../../../../../Shared/proofs/u32.bend as Uu
import ../../../../../Shared/proofs/eight.bend as Ei
import ../../../../../Shared/proofs/linear.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./length.bend as Le
import ./half.bend as Ha

import ../../../../../Shared/proofs/nat.bend as Na
import ./round.bend as Ro
import ./put.bend as Pu
import ./rounded.bend as Rd
import ./meet.bend as Mt

# The parts of a float
# ====================
#
# A float that is not an infinity or a NaN has the size 2^23 * e + g without its sign: g are its digits, and e is the field
# of its exponent less one, or 0. So the number is g * 2^(e - 149).

def Size(+e: Nat, +g: Nat) -> Nat:
  Nat.add(Q.times2(23n, e), g)

# The class by the parts
# ----------------------

def low.is(+n: Nat, +m: Nat, +a: Word(n), +b: Word(m)) -> {Sd.Word.split(n, m, Sd.Word.cat(n, m, a, b)) == (a, b) : Word(n) & Word(m)}:
  %Equal.sym(Word(n), Sd.Word.low(n, m, Sd.Word.cat(n, m, a, b)), a, W.low.cat(n, m, a, b)) : {Tuple{_, Sd.Word.high(n, m, Sd.Word.cat(n, m, a, b))} == (a, b) : Word(n) & Word(m)}
  %Equal.sym(Word(m), Sd.Word.high(n, m, Sd.Word.cat(n, m, a, b)), b, W.high.cat(n, m, a, b)) : {Tuple{a, _} == (a, b) : Word(n) & Word(m)}
  {==}

def times2.sum(k: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Q.times2(k, Nat.add(a, b)), Nat.add(Q.times2(k, a), Q.times2(k, b))):
  match k:
    case 0n:
      {==}
    case 1n+p:
      %Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), D.double.add(a, b)) : Dg.Eq(Q.times2(p, _), Nat.add(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))))
      times2.sum(p, Nat.double(a), Nat.double(b))

# no digits are left
def none(+k: Nat, +n: Nat, h: Ne.Fits(k, n)) -> Dg.Eq(Q.halved(k, n), 0n):
  Dg.fits.none(Q.halved(k, n), Dg.halved.fits(k, 0n, n, (%Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Ne.Fits(_, n); h : Ne.Fits(Nat.add(k, 0n), n))))

# a number of two parts
def join(+n: Nat, +m: Nat, +b: Nat, +a: Nat, +h: Ne.Fits(n, a)) -> {N.from(Nat.add(n, m), Nat.add(Q.times2(n, b), a)) == Sd.Word.cat(n, m, N.from(n, a), N.from(m, b)) : Word(Nat.add(n, m))}:
  %Fi.join(n, m, a, b) : {_ == Sd.Word.cat(n, m, N.from(n, a), N.from(m, b)) : Word(Nat.add(n, m))}
  %Equal.sym(Nat, Q.halved(n, a), 0n, none(n, a, h)) : {Sd.Word.cat(n, m, N.from(n, a), N.from(m, Nat.add(b, _))) == Sd.Word.cat(n, m, N.from(n, a), N.from(m, b)) : Word(Nat.add(n, m))}
  %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {Sd.Word.cat(n, m, N.from(n, a), N.from(m, _)) == Sd.Word.cat(n, m, N.from(n, a), N.from(m, b)) : Word(Nat.add(n, m))}
  {==}

def upper(+n: Nat, +b: Nat, +a: Nat, +h: Ne.Fits(n, a)) -> Dg.Eq(Q.halved(n, Nat.add(Q.times2(n, b), a)), b):
  %Equal.sym(Nat, Q.halved(n, Nat.add(Q.times2(n, b), a)), Nat.add(b, Q.halved(n, a)), Dg.halved.sum(n, b, a)) : Dg.Eq(_, b)
  %Equal.sym(Nat, Q.halved(n, a), 0n, none(n, a, h)) : Dg.Eq(Nat.add(b, _), b)
  K.add.zero(b)

def fits.join(+n: Nat, +m: Nat, +b: Nat, +a: Nat, +h: Ne.Fits(n, a), +g: Ne.Fits(m, b)) -> Ne.Fits(Nat.add(n, m), Nat.add(Q.times2(n, b), a)):
  Dg.fits.halved(n, m, Nat.add(Q.times2(n, b), a), (%Equal.sym(Nat, Q.halved(n, Nat.add(Q.times2(n, b), a)), b, upper(n, b, a, h)) : Ne.Fits(m, _); g : Ne.Fits(m, Q.halved(n, Nat.add(Q.times2(n, b), a)))))

def one.word(s: Bool) -> {N.from(1n, Fi.One(s)) == WCon{s, WNil{}} : Word(1n)}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def one.fits(s: Bool) -> Ne.Fits(1n, Fi.One(s)):
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

# the float with the sign s and the size m, as a number
def All(+s: Bool, +m: Nat) -> Nat:
  Nat.add(Q.times2(31n, Fi.One(s)), m)

def all(+s: Bool, +m: Nat, +h: Ne.Fits(31n, m)) -> {Fi.Float(s, m) == N.from(32n, All(s, m)) : Word(32n)}:
  %one.word(s) : {Sd.Word.cat(31n, 1n, N.from(31n, m), _) == N.from(32n, All(s, m)) : Word(32n)}
  Equal.sym(Word(32n), N.from(32n, All(s, m)), Sd.Word.cat(31n, 1n, N.from(31n, m), N.from(1n, Fi.One(s))), join(31n, 1n, Fi.One(s), m, h))

def all.fits(+s: Bool, +m: Nat, +h: Ne.Fits(31n, m)) -> Nu.Fits(All(s, m)):
  fits.join(31n, 1n, Fi.One(s), m, h, one.fits(s))

# the field e of the exponent and the fraction f
def High(+s: Bool, +e: Nat) -> Nat:
  Nat.add(Q.times2(8n, Fi.One(s)), e)

def all.parts(+s: Bool, +e: Nat, +f: Nat) -> Dg.Eq(All(s, Size(e, f)), Nat.add(Q.times2(23n, High(s, e)), f)):
  %Equal.sym(Nat, Q.times2(23n, High(s, e)), Nat.add(Q.times2(23n, Q.times2(8n, Fi.One(s))), Q.times2(23n, e)), times2.sum(23n, Q.times2(8n, Fi.One(s)), e)) : Dg.Eq(All(s, Size(e, f)), Nat.add(_, f))
  %Dg.times2.add(8n, 23n, Fi.One(s)) : Dg.Eq(All(s, Size(e, f)), Nat.add(Nat.add(_, Q.times2(23n, e)), f))
  Equal.sym(Nat, Nat.add(Nat.add(Q.times2(31n, Fi.One(s)), Q.times2(23n, e)), f), All(s, Size(e, f)), K.add.assoc(Q.times2(31n, Fi.One(s)), Q.times2(23n, e), f))

def parts(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(23n, f)) -> {Fi.Float(s, Size(e, f)) == Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, e), WCon{s, WNil{}})) : Word(32n)}:
  %Equal.sym(Word(32n), Fi.Float(s, Size(e, f)), N.from(32n, All(s, Size(e, f))), all(s, Size(e, f), fits.join(23n, 8n, e, f, hf, he))) : {_ == Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, e), WCon{s, WNil{}})) : Word(32n)}
  %Equal.sym(Nat, All(s, Size(e, f)), Nat.add(Q.times2(23n, High(s, e)), f), all.parts(s, e, f)) : {N.from(32n, _) == Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, e), WCon{s, WNil{}})) : Word(32n)}
  %Equal.sym(Word(32n), N.from(32n, Nat.add(Q.times2(23n, High(s, e)), f)), Sd.Word.cat(23n, 9n, N.from(23n, f), N.from(9n, High(s, e))), join(23n, 9n, High(s, e), f, hf)) : {_ == Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, e), WCon{s, WNil{}})) : Word(32n)}
  %one.word(s) : {Sd.Word.cat(23n, 9n, N.from(23n, f), N.from(9n, High(s, e))) == Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, e), _)) : Word(32n)}
  %Equal.sym(Word(9n), N.from(9n, High(s, e)), Sd.Word.cat(8n, 1n, N.from(8n, e), N.from(1n, Fi.One(s))), join(8n, 1n, Fi.One(s), e, he)) : {Sd.Word.cat(23n, 9n, N.from(23n, f), _) == Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, e), N.from(1n, Fi.One(s)))) : Word(32n)}
  {==}

def Class(+w: Word(32n)) -> Fl.Float.Class<24n>:
  Fl.Float.classify(23n, 8n, w)

def class.cat(+s: Bool, +f: Word(23n), +x: Word(8n)) -> {Class(Sd.Word.cat(23n, 9n, f, Sd.Word.cat(8n, 1n, x, WCon{s, WNil{}}))) == Fl.Float.classify.mag(23n, 8n, s, (f, x)) : Fl.Float.Class<24n>}:
  %Equal.sym(Word(23n) & Word(9n), Sd.Word.split(23n, 9n, Sd.Word.cat(23n, 9n, f, Sd.Word.cat(8n, 1n, x, WCon{s, WNil{}}))), (f, Sd.Word.cat(8n, 1n, x, WCon{s, WNil{}})), low.is(23n, 9n, f, Sd.Word.cat(8n, 1n, x, WCon{s, WNil{}}))) :
    {Fl.Float.classify.sign(23n, 8n, Fl.Float.unpack.of(23n, 8n, _)) == Fl.Float.classify.mag(23n, 8n, s, (f, x)) : Fl.Float.Class<24n>}
  %Equal.sym(Word(8n) & Word(1n), Sd.Word.split(8n, 1n, Sd.Word.cat(8n, 1n, x, WCon{s, WNil{}})), (x, WCon{s, WNil{}}), low.is(8n, 1n, x, WCon{s, WNil{}})) :
    {Fl.Float.classify.sign(23n, 8n, Fl.Float.unpack.sign(23n, 8n, f, _)) == Fl.Float.classify.mag(23n, 8n, s, (f, x)) : Fl.Float.Class<24n>}
  %Equal.sym(Word(23n) & Word(8n), Sd.Word.split(23n, 8n, Sd.Word.cat(23n, 8n, f, x)), (f, x), low.is(23n, 8n, f, x)) :
    {Fl.Float.classify.mag(23n, 8n, s, _) == Fl.Float.classify.mag(23n, 8n, s, (f, x)) : Fl.Float.Class<24n>}
  {==}

def zero.nat(+n: Nat, +a: Nat, +h: Ne.Fits(n, a)) -> {Sd.Word.is_zero(n, N.from(n, a)) == Nat.is_eq(a, 0n) : Bool}:
  %Equal.sym(Cmp, Word.cmp(n, N.from(n, a), N.from(n, 0n)), Nat.cmp(a, 0n), Q.cmp(n, a, 0n, h, N.eq.fits(n, 0n, N.to.zero(n)))) : {Cmp.is_eq(_) == Nat.is_eq(a, 0n) : Bool}
  {==}

def ones.nat(+a: Nat, +h: Ne.Fits(8n, a)) -> {Sd.Word.is_ones(8n, N.from(8n, a)) == Nat.is_eq(a, 255n) : Bool}:
  %Equal.sym(Cmp, Word.cmp(8n, N.from(8n, a), N.from(8n, 255n)), Nat.cmp(a, 255n), Q.cmp(8n, a, 255n, h, {==})) : {Cmp.is_eq(_) == Nat.is_eq(a, 255n) : Bool}
  {==}

# the class of the float with the sign s, the field e and the fraction f
def class.is(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(23n, f)) ->
  {Class(Fi.Float(s, Size(e, f))) == Fl.Float.classify.of(23n, 8n, Nat.is_eq(e, 255n), Nat.is_eq(e, 0n), Nat.is_eq(f, 0n), s, N.from(23n, f), N.from(8n, e)) : Fl.Float.Class<24n>}:
  %zero.nat(23n, f, hf) : {Class(Fi.Float(s, Size(e, f))) == Fl.Float.classify.of(23n, 8n, Nat.is_eq(e, 255n), Nat.is_eq(e, 0n), _, s, N.from(23n, f), N.from(8n, e)) : Fl.Float.Class<24n>}
  %zero.nat(8n, e, he) : {Class(Fi.Float(s, Size(e, f))) == Fl.Float.classify.of(23n, 8n, Nat.is_eq(e, 255n), _, Sd.Word.is_zero(23n, N.from(23n, f)), s, N.from(23n, f), N.from(8n, e)) : Fl.Float.Class<24n>}
  %ones.nat(e, he) : {Class(Fi.Float(s, Size(e, f))) == Fl.Float.classify.of(23n, 8n, _, Sd.Word.is_zero(8n, N.from(8n, e)), Sd.Word.is_zero(23n, N.from(23n, f)), s, N.from(23n, f), N.from(8n, e)) : Fl.Float.Class<24n>}
  %Equal.sym(Word(32n), Fi.Float(s, Size(e, f)), Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, e), WCon{s, WNil{}})), parts(s, e, f, he, hf)) :
    {Class(_) == Fl.Float.classify.mag(23n, 8n, s, (N.from(23n, f), N.from(8n, e))) : Fl.Float.Class<24n>}
  class.cat(s, N.from(23n, f), N.from(8n, e))
