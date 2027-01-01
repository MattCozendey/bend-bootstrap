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
import ../../../../../Shared/proofs/eight.bend as Ei
import ../../../../../Shared/proofs/lin.bend as Li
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
import ./class.bend as Cl
import ../../../../../Shared/proofs/nums.bend as Nms

# What the machine sees of a float
# ================================

def Abs(x: U32) -> U32:
  U32.and(x, 2147483647)

def Sig(x: U32) -> U32:
  U32.and(x, 2147483648)

def Field(x: U32) -> U32:
  U32.and(O.Right(x, Nms.n23()), 255)

# the digits and the exponent
def DigV(+x: U32) -> U32:
  U32.or(U32.and(x, 8388607), O.Left(Me.Bit(U32.is_ne(Field(x), 0)), Nms.n23()))

def DigE(+x: U32) -> U32:
  Me.Pick(Field(x), Field(x), 1)

# With a mask
# -----------

def X(s: Bool, m: Nat) -> U32:
  U32{Fi.Float(s, m)}

def abs(+s: Bool, +m: Nat, +h: Ne.Fits(Nms.n31(), m)) -> {Abs(X(s, m)) == Gr.U(m) : U32}:
  %Equal.sym(Word(Nms.n32()), Word.and(Nms.n32(), Fi.Float(s, m), Sd.Word.cat(Nms.n31(), 1n, W.ones(Nms.n31()), WCon{False{}, WNil{}})), Sd.Word.pad(Nms.n31(), 1n, N.from(Nms.n31(), m)), Mt.mask(Nms.n31(), N.from(Nms.n31(), m), s)) : {U32{_} == Gr.U(m) : U32}
  %Equal.sym(Word(Nms.n32()), Sd.Word.pad(Nms.n31(), 1n, N.from(Nms.n31(), m)), N.from(Nms.n32(), m), N.pad(m, Nms.n31(), 1n, h)) : {U32{_} == Gr.U(m) : U32}
  {==}

def sign.bit(s: Bool) -> {U32{Sd.Word.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), Word.and(1n, WCon{s, WNil{}}, WCon{True{}, WNil{}}))} == Ro.Sign(s) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def sign(+s: Bool, +m: Nat) -> {Sig(X(s, m)) == Ro.Sign(s) : U32}:
  %Equal.sym(Word(Nms.n32()), Word.and(Nms.n32(), Fi.Float(s, m), W.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{True{}, WNil{}})), W.cat(Nms.n31(), 1n, Word.and(Nms.n31(), N.from(Nms.n31(), m), Word.zero(Nms.n31())), Word.and(1n, WCon{s, WNil{}}, WCon{True{}, WNil{}})),
      W.and.cat(Nms.n31(), 1n, N.from(Nms.n31(), m), Word.zero(Nms.n31()), WCon{s, WNil{}}, WCon{True{}, WNil{}})) : {U32{_} == Ro.Sign(s) : U32}
  %Equal.sym(Word(Nms.n31()), Word.and(Nms.n31(), N.from(Nms.n31(), m), Word.zero(Nms.n31())), Word.zero(Nms.n31()), W.and.zero(Nms.n31(), N.from(Nms.n31(), m))) : {U32{Sd.Word.cat(Nms.n31(), 1n, _, Word.and(1n, WCon{s, WNil{}}, WCon{True{}, WNil{}}))} == Ro.Sign(s) : U32}
  sign.bit(s)

# without a sign
def plain(+m: Nat, +h: Ne.Fits(Nms.n31(), m)) -> {Gr.U(m) == X(False{}, m) : U32}:
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, N.from(Nms.n32(), m), Fi.Float(False{}, m), Equal.sym(Word(Nms.n32()), Fi.Float(False{}, m), N.from(Nms.n32(), m), Cl.all(False{}, m, h)))

# the low n bits
def mask(+n: Nat, +m: Nat, +b: Nat, +a: Nat, +h: Ne.Fits(n, a)) -> {Word.and(Nat.add(n, m), N.from(Nat.add(n, m), Nat.add(Q.times2(n, b), a)), W.cat(n, m, W.ones(n), Word.zero(m))) == N.from(Nat.add(n, m), a) : Word(Nat.add(n, m))}:
  %Equal.sym(Word(Nat.add(n, m)), N.from(Nat.add(n, m), Nat.add(Q.times2(n, b), a)), Sd.Word.cat(n, m, N.from(n, a), N.from(m, b)), Cl.join(n, m, b, a, h)) : {Word.and(Nat.add(n, m), _, W.cat(n, m, W.ones(n), Word.zero(m))) == N.from(Nat.add(n, m), a) : Word(Nat.add(n, m))}
  %N.pad(a, n, m, h) : {Word.and(Nat.add(n, m), W.cat(n, m, N.from(n, a), N.from(m, b)), W.cat(n, m, W.ones(n), Word.zero(m))) == _ : Word(Nat.add(n, m))}
  %Equal.sym(Word(Nat.add(n, m)), Sd.Word.pad(n, m, N.from(n, a)), W.cat(n, m, N.from(n, a), Word.zero(m)), W.pad.cat(n, m, N.from(n, a))) : {Word.and(Nat.add(n, m), W.cat(n, m, N.from(n, a), N.from(m, b)), W.cat(n, m, W.ones(n), Word.zero(m))) == _ : Word(Nat.add(n, m))}
  W.mask.low(n, m, N.from(n, a), N.from(m, b))

# the word of the float, in two parts
def two(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(Nms.n23(), f)) -> {X(s, Cl.Size(e, f)) == Gr.U(Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f)) : U32}:
  %Cl.all.parts(s, e, f) : {X(s, Cl.Size(e, f)) == Gr.U(_) : U32}
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Fi.Float(s, Cl.Size(e, f)), N.from(Nms.n32(), Cl.All(s, Cl.Size(e, f))), Cl.all(s, Cl.Size(e, f), Cl.fits.join(Nms.n23(), 8n, e, f, hf, he)))

def field(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(Nms.n23(), f)) -> {Field(X(s, Cl.Size(e, f))) == Gr.U(e) : U32}:
  %Equal.sym(U32, X(s, Cl.Size(e, f)), Gr.U(Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f)), two(s, e, f, he, hf)) : {Field(_) == Gr.U(e) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f)), Nms.n23()), Gr.U(Q.halved(Nms.n23(), Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f))),
      Nu.right(Nms.n23(), Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f), Cl.fits.join(Nms.n23(), 9n, Cl.High(s, e), f, hf, Cl.fits.join(8n, 1n, Fi.One(s), e, he, Cl.one.fits(s))))) : {U32.and(_, 255) == Gr.U(e) : U32}
  %Equal.sym(Nat, Q.halved(Nms.n23(), Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f)), Cl.High(s, e), Cl.upper(Nms.n23(), Cl.High(s, e), f, hf)) : {U32.and(Gr.U(_), 255) == Gr.U(e) : U32}
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Word.and(Nms.n32(), N.from(Nms.n32(), Cl.High(s, e)), W.cat(8n, Nms.n24(), W.ones(8n), Word.zero(Nms.n24()))), N.from(Nms.n32(), e), mask(8n, Nms.n24(), Fi.One(s), e, he))

def fraction(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(Nms.n23(), f)) -> {U32.and(X(s, Cl.Size(e, f)), 8388607) == Gr.U(f) : U32}:
  %Equal.sym(U32, X(s, Cl.Size(e, f)), Gr.U(Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f)), two(s, e, f, he, hf)) : {U32.and(_, 8388607) == Gr.U(f) : U32}
  Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Word.and(Nms.n32(), N.from(Nms.n32(), Nat.add(Q.times2(Nms.n23(), Cl.High(s, e)), f)), W.cat(Nms.n23(), 9n, W.ones(Nms.n23()), Word.zero(9n))), N.from(Nms.n32(), f), mask(Nms.n23(), 9n, Cl.High(s, e), f, hf))

# the digit b before the fraction. It is 1: in place of the 1 is a variable, so that nothing computes 2^23
def Lead(+b: Nat, +f: Nat) -> Nat:
  Nat.add(Q.times2(Nms.n23(), b), f)

def lead(+b: Nat, +f: Nat, +hf: Ne.Fits(Nms.n23(), f)) -> {U32.or(Gr.U(f), U32{W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, b))}) == Gr.U(Lead(b, f)) : U32}:
  %Equal.sym(Word(Nms.n32()), N.from(Nms.n32(), Lead(b, f)), W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, b)), Cl.join(Nms.n23(), 9n, b, f, hf)) : {U32.or(Gr.U(f), U32{W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, b))}) == U32{_} : U32}
  %N.pad(f, Nms.n23(), 9n, hf) : {U32.or(U32{_}, U32{W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, b))}) == U32{W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, b))} : U32}
  %Equal.sym(Word(Nms.n32()), Sd.Word.pad(Nms.n23(), 9n, N.from(Nms.n23(), f)), W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), Word.zero(9n)), W.pad.cat(Nms.n23(), 9n, N.from(Nms.n23(), f))) : {U32.or(U32{_}, U32{W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, b))}) == U32{W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, b))} : U32}
  %Equal.sym(Word(Nms.n32()), Word.or(Nms.n32(), W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), Word.zero(9n)), W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, b))), W.cat(Nms.n23(), 9n, Word.or(Nms.n23(), N.from(Nms.n23(), f), Word.zero(Nms.n23())), Word.or(9n, Word.zero(9n), N.from(9n, b))),
      W.or.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), Word.zero(Nms.n23()), Word.zero(9n), N.from(9n, b))) : {U32{_} == U32{W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, b))} : U32}
  %Equal.sym(Word(Nms.n23()), Word.or(Nms.n23(), N.from(Nms.n23(), f), Word.zero(Nms.n23())), N.from(Nms.n23(), f), W.or.zero(Nms.n23(), N.from(Nms.n23(), f))) : {U32{W.cat(Nms.n23(), 9n, _, Word.or(9n, Word.zero(9n), N.from(9n, b)))} == U32{W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, b))} : U32}
  %Equal.sym(Word(9n), Word.or(9n, Word.zero(9n), N.from(9n, b)), N.from(9n, b), W.zero.or(9n, N.from(9n, b))) : {U32{W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), _)} == U32{W.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, b))} : U32}
  {==}

def lead.one(+b: Nat, h: {1n == b : Nat}) -> {O.Left(1, Nms.n23()) == U32{W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, b))} : U32}:
  %h : {O.Left(1, Nms.n23()) == U32{W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, _))} : U32}
  {==}

def digits.small(+s: Bool, +f: Nat, +hf: Ne.Fits(Nms.n23(), f)) -> K.P2({DigV(X(s, Cl.Size(0n, f))) == Gr.U(f) : U32}, {DigE(X(s, Cl.Size(0n, f))) == 1 : U32}):
  (
    (%Equal.sym(U32, Field(X(s, Cl.Size(0n, f))), Gr.U(0n), field(s, 0n, f, {==}, hf)) : {U32.or(U32.and(X(s, Cl.Size(0n, f)), 8388607), O.Left(Me.Bit(U32.is_ne(_, 0)), Nms.n23())) == Gr.U(f) : U32};
     %Equal.sym(U32, U32.and(X(s, Cl.Size(0n, f)), 8388607), Gr.U(f), fraction(s, 0n, f, {==}, hf)) : {U32.or(_, 0) == Gr.U(f) : U32};
     H.u32.or.zero(Gr.U(f))),
    (%Equal.sym(U32, Field(X(s, Cl.Size(0n, f))), Gr.U(0n), field(s, 0n, f, {==}, hf)) : {Me.Pick(_, _, 1) == 1 : U32}; {==})
  )

def is.zero.no(e: Nat, l: Li.Le(1n, e)) -> {Nat.is_eq(e, 0n) == False{} : Bool}:
  match e:
    case 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, l)
    case 1n+_:
      {==}

def not.zero(+e: Nat, +he: Ne.Fits(8n, e), +l: Li.Le(1n, e)) -> {U32.is_eq(Gr.U(e), 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Gr.U(e), 0), Nat.is_eq(e, 0n), False{}, Nu.eq(e, 0n, Nu.small(8n, e, {==}, he), {==}), is.zero.no(e, l))

def digits.number(+s: Bool, +e: Nat, +f: Nat, +b: Nat, +hb: {1n == b : Nat}, +he: Ne.Fits(8n, e), +hf: Ne.Fits(Nms.n23(), f), +l: Li.Le(1n, e)) -> K.P2({DigV(X(s, Cl.Size(e, f))) == Gr.U(Lead(b, f)) : U32}, {DigE(X(s, Cl.Size(e, f))) == Gr.U(e) : U32}):
  +z = {not.zero(e, he, l) : {U32.is_eq(Gr.U(e), 0) == False{} : Bool}}
  (
    (%Equal.sym(U32, Field(X(s, Cl.Size(e, f))), Gr.U(e), field(s, e, f, he, hf)) : {U32.or(U32.and(X(s, Cl.Size(e, f)), 8388607), O.Left(Me.Bit(U32.is_ne(_, 0)), Nms.n23())) == Gr.U(Lead(b, f)) : U32};
     %Equal.sym(Bool, U32.is_eq(Gr.U(e), 0), False{}, z) : {U32.or(U32.and(X(s, Cl.Size(e, f)), 8388607), O.Left(Me.Bit(Bool.not(_)), Nms.n23())) == Gr.U(Lead(b, f)) : U32};
     %Equal.sym(U32, U32.and(X(s, Cl.Size(e, f)), 8388607), Gr.U(f), fraction(s, e, f, he, hf)) : {U32.or(_, O.Left(1, Nms.n23())) == Gr.U(Lead(b, f)) : U32};
     %Equal.sym(U32, O.Left(1, Nms.n23()), U32{W.cat(Nms.n23(), 9n, Word.zero(Nms.n23()), N.from(9n, b))}, lead.one(b, hb)) : {U32.or(Gr.U(f), _) == Gr.U(Lead(b, f)) : U32};
     lead(b, f, hf)),
    (%Equal.sym(U32, Field(X(s, Cl.Size(e, f))), Gr.U(e), field(s, e, f, he, hf)) : {Me.Pick(_, _, 1) == Gr.U(e) : U32};
     %Equal.sym(Bool, U32.is_eq(Gr.U(e), 0), False{}, z) : {Bool.pick(U32, Bool.not(_), Gr.U(e), 1) == Gr.U(e) : U32};
     {==})
  )

# Sizes
# -----

def cmp(+e: Nat, +f: Nat, +c: Nat, +d: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(Nms.n23(), f), +hc: Ne.Fits(8n, c), +hd: Ne.Fits(Nms.n23(), d)) ->
  {U32.cmp(Gr.U(Cl.Size(e, f)), U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), d), N.from(9n, c))}) == W.seq(Nat.cmp(e, c), Nat.cmp(f, d)) : Cmp}:
  %Equal.sym(Word(Nms.n32()), N.from(Nms.n32(), Cl.Size(e, f)), Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, e)), Cl.join(Nms.n23(), 9n, e, f, hf)) : {U32.cmp(U32{_}, U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), d), N.from(9n, c))}) == W.seq(Nat.cmp(e, c), Nat.cmp(f, d)) : Cmp}
  %(Q.cmp(9n, e, c, N.fits.more(8n, 1n, e, he), N.fits.more(8n, 1n, c, hc))) : {Word.cmp(Nms.n32(), Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, e)), Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), d), N.from(9n, c))) == W.seq(_, Nat.cmp(f, d)) : Cmp}
  %(Q.cmp(Nms.n23(), f, d, hf, hd)) : {Word.cmp(Nms.n32(), Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(9n, e)), Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), d), N.from(9n, c))) == W.seq(Word.cmp(9n, N.from(9n, e), N.from(9n, c)), _) : Cmp}
  W.cmp.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), N.from(Nms.n23(), d), N.from(9n, e), N.from(9n, c))

# The class of a number
# ---------------------

# the exponent of the last digit
def Low(+e: Nat) -> U32:
  U32.add(Gr.U(e), 65387)

def lead.word(+b: Nat, +f: Nat, +hf: Ne.Fits(Nms.n23(), f), h: {1n == b : Nat}) -> {Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), WCon{True{}, WNil{}}) == N.from(Nms.n24(), Lead(b, f)) : Word(Nms.n24())}:
  %Equal.sym(Word(Nms.n24()), N.from(Nms.n24(), Lead(b, f)), Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), N.from(1n, b)), Cl.join(Nms.n23(), 1n, b, f, hf)) : {Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), WCon{True{}, WNil{}}) == _ : Word(Nms.n24())}
  %h : {Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), WCon{True{}, WNil{}}) == Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), N.from(1n, _)) : Word(Nms.n24())}
  {==}

def small.word(+f: Nat, +hf: Ne.Fits(Nms.n23(), f)) -> {Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), WCon{False{}, WNil{}}) == N.from(Nms.n24(), f) : Word(Nms.n24())}:
  %N.pad(f, Nms.n23(), 1n, hf) : {Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), WCon{False{}, WNil{}}) == _ : Word(Nms.n24())}
  Equal.sym(Word(Nms.n24()), Sd.Word.pad(Nms.n23(), 1n, N.from(Nms.n23(), f)), W.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), Word.zero(1n)), W.pad.cat(Nms.n23(), 1n, N.from(Nms.n23(), f)))

def class.small(+s: Bool, +f: Nat, +hf: Ne.Fits(Nms.n23(), f), z: {Nat.is_eq(f, 0n) == False{} : Bool}) -> {Cl.Class(Fi.Float(s, Cl.Size(0n, f))) == Mt.Num(Nms.n23(), s, f, Low(0n)) : Fl.Float.Class<Nms.n24()>}:
  %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Fi.Float(s, Cl.Size(0n, f))), Fl.Float.classify.of(Nms.n23(), 8n, False{}, True{}, Nat.is_eq(f, 0n), s, N.from(Nms.n23(), f), Word.zero(8n)), Cl.class.is(s, 0n, f, {==}, hf)) : {_ == Mt.Num(Nms.n23(), s, f, Low(0n)) : Fl.Float.Class<Nms.n24()>}
  %Equal.sym(Bool, Nat.is_eq(f, 0n), False{}, z) : {Fl.Float.classify.of(Nms.n23(), 8n, False{}, True{}, _, s, N.from(Nms.n23(), f), Word.zero(8n)) == Mt.Num(Nms.n23(), s, f, Low(0n)) : Fl.Float.Class<Nms.n24()>}
  %small.word(f, hf) : {Fl.Float.classify.of(Nms.n23(), 8n, False{}, True{}, False{}, s, N.from(Nms.n23(), f), Word.zero(8n)) == Fl.Float.Class.num{Fl.Float.Real{s, _, Low(0n)}} : Fl.Float.Class<Nms.n24()>}
  {==}

def class.number.of(+s: Bool, +e: Nat, +f: Nat, +t: Nat, +b: Nat, +q: U32, x: Bool, +i: {Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), WCon{True{}, WNil{}}) == N.from(Nms.n24(), Lead(b, f)) : Word(Nms.n24())}, +j: {U32.sub(U32.add(65387, U32{Sd.Word.resize(8n, Nms.n32(), N.from(8n, t))}), 1) == q : U32}) ->
  {Fl.Float.classify.of(Nms.n23(), 8n, False{}, False{}, x, s, N.from(Nms.n23(), f), N.from(8n, t)) == Mt.Num(Nms.n23(), s, Lead(b, f), q) : Fl.Float.Class<Nms.n24()>}:
  %i : {Fl.Float.classify.of(Nms.n23(), 8n, False{}, False{}, x, s, N.from(Nms.n23(), f), N.from(8n, t)) == Fl.Float.Class.num{Fl.Float.Real{s, _, q}} : Fl.Float.Class<Nms.n24()>}
  %j : {Fl.Float.classify.of(Nms.n23(), 8n, False{}, False{}, x, s, N.from(Nms.n23(), f), N.from(8n, t)) == Fl.Float.Class.num{Fl.Float.Real{s, Sd.Word.cat(Nms.n23(), 1n, N.from(Nms.n23(), f), WCon{True{}, WNil{}}), _}} : Fl.Float.Class<Nms.n24()>}
  {==}

def ones.no(+t: Nat, h: Li.Le(1n+t, Nms.n255())) -> {Nat.is_eq(t, Nms.n255()) == False{} : Bool}:
  K.lt.ne(t, Nms.n255(), K.le.lt(t, Nms.n255(), h))

def class.number(+s: Bool, +e: Nat, +f: Nat, +t: Nat, +b: Nat, +hb: {1n == b : Nat}, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(Nms.n23(), f), +l: Li.Le(1n, t), +g: Li.Le(1n+t, Nms.n255()), +et: {1n+e == t : Nat}) ->
  {Cl.Class(Fi.Float(s, Cl.Size(t, f))) == Mt.Num(Nms.n23(), s, Lead(b, f), Low(e)) : Fl.Float.Class<Nms.n24()>}:
  %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Fi.Float(s, Cl.Size(t, f))), Fl.Float.classify.of(Nms.n23(), 8n, Nat.is_eq(t, Nms.n255()), Nat.is_eq(t, 0n), Nat.is_eq(f, 0n), s, N.from(Nms.n23(), f), N.from(8n, t)), Cl.class.is(s, t, f, ht, hf)) :
    {_ == Mt.Num(Nms.n23(), s, Lead(b, f), Low(e)) : Fl.Float.Class<Nms.n24()>}
  %Equal.sym(Bool, Nat.is_eq(t, 0n), False{}, is.zero.no(t, l)) : {Fl.Float.classify.of(Nms.n23(), 8n, Nat.is_eq(t, Nms.n255()), _, Nat.is_eq(f, 0n), s, N.from(Nms.n23(), f), N.from(8n, t)) == Mt.Num(Nms.n23(), s, Lead(b, f), Low(e)) : Fl.Float.Class<Nms.n24()>}
  %Equal.sym(Bool, Nat.is_eq(t, Nms.n255()), False{}, ones.no(t, g)) : {Fl.Float.classify.of(Nms.n23(), 8n, _, False{}, Nat.is_eq(f, 0n), s, N.from(Nms.n23(), f), N.from(8n, t)) == Mt.Num(Nms.n23(), s, Lead(b, f), Low(e)) : Fl.Float.Class<Nms.n24()>}
  class.number.of(s, e, f, t, b, Low(e), Nat.is_eq(f, 0n), lead.word(b, f, hf, hb),
    (%Equal.sym(Word(Nms.n32()), Sd.Word.resize(8n, Nms.n32(), N.from(8n, t)), N.from(Nms.n32(), t), Ne.pad(8n, Nms.n32(), t, ht, {==})) : {U32.sub(U32.add(65387, U32{_}), 1) == Low(e) : U32};
     %et : {U32.sub(U32.add(65387, Gr.U(_)), 1) == Low(e) : U32};
     Gr.eq([e], [], Gr.G.s{Gr.G.a{Gr.G.k{65387}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.k{1}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, {==})))

# What a float is
# ---------------

def Inf() -> U32:
  2139095040

# x is the number g * 2^(e - 149) with the sign s
type Number<-x: U32, -s: Bool, -e: Nat, -g: Nat> is Data:
  Number{
    size: {x == X(s, Cl.Size(e, g)) : U32},
    class: {Cl.Class(Me.Word.of(x)) == Mt.Num(23n, s, g, Low(e)) : Fl.Float.Class<24n>},
    fits: Ne.Fits(24n, g),
    most: Li.Le(e, 253n),
    all: Ne.Fits(31n, Cl.Size(e, g)),
    some: {Nat.is_eq(g, 0n) == False{} : Bool},
    full: {Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(Q.halved(23n, g), 1n)) == True{} : Bool},
    digits: K.P2({DigV(x) == Gr.U(g) : U32}, {DigE(x) == Gr.U(1n+e) : U32}),
    digits.abs: K.P2({DigV(Abs(x)) == Gr.U(g) : U32}, {DigE(Abs(x)) == Gr.U(1n+e) : U32}),
    less: {U32.cmp(Abs(x), Inf()) == LT{} : Cmp}
  }

type View<-x: U32> is Data:
  View.zero{s: Bool, h: {x == Ro.Sign(s) : U32}}
  View.inf{s: Bool, h: {x == U32{Fi.Inf(s)} : U32}}
  View.nan{c: Bool, class: {Cl.Class(Me.Word.of(x)) == Fl.Float.Class.nan{c} : Fl.Float.Class<24n>}, more: {U32.cmp(Abs(x), Inf()) == GT{} : Cmp}}
  View.number{s: Bool, e: Nat, g: Nat, h: Number<x, s, e, g>}

def size.small(+f: Nat, +hf: Ne.Fits(Nms.n23(), f)) -> Ne.Fits(Nms.n24(), f):
  N.fits.more(Nms.n23(), 1n, f, hf)

def seq.eq(-c: Cmp, -d: Cmp, -r: Cmp, h: {c == EQ{} : Cmp}, g: {d == r : Cmp}) -> {W.seq(c, d) == r : Cmp}:
  %Equal.sym(Cmp, c, EQ{}, h) : {W.seq(_, d) == r : Cmp}
  g

def seq.lt(-c: Cmp, -d: Cmp, h: {c == LT{} : Cmp}) -> {W.seq(c, d) == LT{} : Cmp}:
  %Equal.sym(Cmp, c, LT{}, h) : {W.seq(_, d) == LT{} : Cmp}
  {==}

def lt.cmp(+a: Nat, +b: Nat, h: Li.Le(1n+a, b)) -> {Nat.cmp(a, b) == LT{} : Cmp}:
  Mt.nat.lt(Nat.cmp(a, b), K.le.lt(a, b, h))

def abs.of(+s: Bool, +t: Nat, +f: Nat, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(Nms.n23(), f)) -> {Abs(X(s, Cl.Size(t, f))) == X(False{}, Cl.Size(t, f)) : U32}:
  Equal.trans(U32, Abs(X(s, Cl.Size(t, f))), Gr.U(Cl.Size(t, f)), X(False{}, Cl.Size(t, f)), abs(s, Cl.Size(t, f), Cl.fits.join(Nms.n23(), 8n, t, f, hf, ht)), plain(Cl.Size(t, f), Cl.fits.join(Nms.n23(), 8n, t, f, hf, ht)))

def cmp.inf(+s: Bool, +t: Nat, +f: Nat, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(Nms.n23(), f), -r: Cmp, h: {W.seq(Nat.cmp(t, Nms.n255()), Nat.cmp(f, 0n)) == r : Cmp}) -> {U32.cmp(Abs(X(s, Cl.Size(t, f))), Inf()) == r : Cmp}:
  %Equal.sym(U32, Abs(X(s, Cl.Size(t, f))), Gr.U(Cl.Size(t, f)), abs(s, Cl.Size(t, f), Cl.fits.join(Nms.n23(), 8n, t, f, hf, ht))) : {U32.cmp(_, Inf()) == r : Cmp}
  Equal.trans(Cmp, U32.cmp(Gr.U(Cl.Size(t, f)), Inf()), W.seq(Nat.cmp(t, Nms.n255()), Nat.cmp(f, 0n)), r, cmp(t, f, Nms.n255(), 0n, ht, hf, {==}, {==}), h)

def view.small(+s: Bool, +f: Nat, +hf: Ne.Fits(Nms.n23(), f), +z: {Nat.is_eq(f, 0n) == False{} : Bool}) -> Number<X(s, Cl.Size(0n, f)), s, 0n, f>:
  Number{
    {==},
    class.small(s, f, hf, z),
    size.small(f, hf),
    {==},
    Cl.fits.join(Nms.n23(), 8n, 0n, f, hf, {==}),
    z,
    {==},
    digits.small(s, f, hf),
    (%Equal.sym(U32, Abs(X(s, Cl.Size(0n, f))), X(False{}, Cl.Size(0n, f)), abs.of(s, 0n, f, {==}, hf)) : K.P2({DigV(_) == Gr.U(f) : U32}, {DigE(_) == 1 : U32}); digits.small(False{}, f, hf)),
    cmp.inf(s, 0n, f, {==}, hf, LT{}, {==})
  }

def size.lead(+e: Nat, +b: Nat, +f: Nat) -> Dg.Eq(Cl.Size(Nat.add(e, b), f), Cl.Size(e, Lead(b, f))):
  %Equal.sym(Nat, Q.times2(Nms.n23(), Nat.add(e, b)), Nat.add(Q.times2(Nms.n23(), e), Q.times2(Nms.n23(), b)), Cl.times2.sum(Nms.n23(), e, b)) : Dg.Eq(Nat.add(_, f), Cl.Size(e, Lead(b, f)))
  K.add.assoc(Q.times2(Nms.n23(), e), Q.times2(Nms.n23(), b), f)

def lead.top(+b: Nat, +f: Nat, +hf: Ne.Fits(Nms.n23(), f), h: {1n == b : Nat}) -> Dg.Top(Nms.n23(), Lead(b, f)):
  %Equal.sym(Nat, Q.halved(Nms.n23(), Lead(b, f)), b, Cl.upper(Nms.n23(), b, f, hf)) : Dg.Eq(_, 1n)
  Equal.sym(Nat, 1n, b, h)

def some.of(n: Nat, h: Dg.Top(Nms.n23(), n)) -> {Nat.is_eq(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      K.zero.succ({Nat.is_eq(0n, 0n) == False{} : Bool}, 0n, h)
    case 1n+_:
      {==}

def lead.some(+b: Nat, +f: Nat, +n: Nat, +e: Dg.Eq(Lead(b, f), n), h: Dg.Top(Nms.n23(), Lead(b, f))) -> {Nat.is_eq(Lead(b, f), 0n) == False{} : Bool}:
  %Equal.sym(Nat, Lead(b, f), n, e) : {Nat.is_eq(_, 0n) == False{} : Bool}
  some.of(n, (%e : Dg.Top(Nms.n23(), _); h))

def view.number(+s: Bool, +e: Nat, +f: Nat, +t: Nat, +b: Nat, +hb: {1n == b : Nat}, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(Nms.n23(), f), +g: Li.Le(1n+t, Nms.n255()), +et: {Nat.add(e, b) == t : Nat}, +es: {1n+e == t : Nat}) -> Number<X(s, Cl.Size(t, f)), s, e, Lead(b, f)>:
  +top = lead.top(b, f, hf, hb)
  +l = {Li.le([t, e], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, [t, e]), Li.Ev(Li.E.v{0n}, [t, e]), es), Unit{}), {==}) : Li.Le(1n, t)}
  +sz = {(%et : Dg.Eq(Cl.Size(_, f), Cl.Size(e, Lead(b, f))); size.lead(e, b, f)) : Dg.Eq(Cl.Size(t, f), Cl.Size(e, Lead(b, f)))}
  Number{
    Equal.cong(Nat, U32, m => X(s, m), Cl.Size(t, f), Cl.Size(e, Lead(b, f)), sz),
    class.number(s, e, f, t, b, hb, ht, hf, l, g, es),
    Dg.fits.of(Nms.n23(), Lead(b, f), top),
    Li.le([e, t], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{Nms.n255()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.k{Nms.n253()}, (g, (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, [e, t]), Li.Ev(Li.E.v{1n}, [e, t]), es), Unit{})), {==}),
    (%sz : Ne.Fits(Nms.n31(), _); Cl.fits.join(Nms.n23(), 8n, t, f, hf, ht)),
    lead.some(b, f, Lead(b, f), {==}, top),
    (%Equal.sym(Nat, Q.halved(Nms.n23(), Lead(b, f)), 1n, top) : {Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(_, 1n)) == True{} : Bool}; K.or.t(Nat.is_eq(e, 0n))),
    (%Equal.sym(Nat, 1n+e, t, es) : K.P2({DigV(X(s, Cl.Size(t, f))) == Gr.U(Lead(b, f)) : U32}, {DigE(X(s, Cl.Size(t, f))) == Gr.U(_) : U32}); digits.number(s, t, f, b, hb, ht, hf, l)),
    (%Equal.sym(Nat, 1n+e, t, es) : K.P2({DigV(Abs(X(s, Cl.Size(t, f)))) == Gr.U(Lead(b, f)) : U32}, {DigE(Abs(X(s, Cl.Size(t, f)))) == Gr.U(_) : U32});
     %Equal.sym(U32, Abs(X(s, Cl.Size(t, f))), X(False{}, Cl.Size(t, f)), abs.of(s, t, f, ht, hf)) : K.P2({DigV(_) == Gr.U(Lead(b, f)) : U32}, {DigE(_) == Gr.U(t) : U32});
     digits.number(False{}, t, f, b, hb, ht, hf, l)),
    cmp.inf(s, t, f, ht, hf, LT{}, seq.lt(Nat.cmp(t, Nms.n255()), Nat.cmp(f, 0n), lt.cmp(t, Nms.n255(), g)))
  }

def view.zero(+s: Bool, +t: Nat, +f: Nat, ht: {0n == t : Nat}, hf: {0n == f : Nat}) -> {X(s, Cl.Size(t, f)) == Ro.Sign(s) : U32}:
  %ht : {X(s, Cl.Size(_, f)) == Ro.Sign(s) : U32}
  %hf : {X(s, Cl.Size(0n, _)) == Ro.Sign(s) : U32}
  {==}

def inf.word(s: Bool) -> {Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), Sd.Word.cat(8n, 1n, N.from(8n, Nms.n255()), WCon{s, WNil{}})) == Fi.Inf(s) : Word(Nms.n32())}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def view.inf(+s: Bool, +t: Nat, +f: Nat, +ht: {Nms.n255() == t : Nat}, +hf: {0n == f : Nat}) -> {X(s, Cl.Size(t, f)) == U32{Fi.Inf(s)} : U32}:
  %Equal.sym(Word(Nms.n32()), Fi.Float(s, Cl.Size(t, f)), Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), Sd.Word.cat(8n, 1n, N.from(8n, t), WCon{s, WNil{}})), Cl.parts(s, t, f, (%ht : Ne.Fits(8n, _); {==}), (%hf : Ne.Fits(Nms.n23(), _); {==}))) : {U32{_} == U32{Fi.Inf(s)} : U32}
  %ht : {U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), f), Sd.Word.cat(8n, 1n, N.from(8n, _), WCon{s, WNil{}}))} == U32{Fi.Inf(s)} : U32}
  %hf : {U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), _), Sd.Word.cat(8n, 1n, N.from(8n, Nms.n255()), WCon{s, WNil{}}))} == U32{Fi.Inf(s)} : U32}
  %inf.word(s) : {U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), 0n), Sd.Word.cat(8n, 1n, N.from(8n, Nms.n255()), WCon{s, WNil{}}))} == U32{_} : U32}
  {==}

def gt.zero(f: Nat, z: {Nat.is_eq(f, 0n) == False{} : Bool}) -> {Nat.cmp(f, 0n) == GT{} : Cmp}:
  match f:
    case 0n:
      K.ft({Nat.cmp(0n, 0n) == GT{} : Cmp}, z)
    case 1n+_:
      {==}

def view.nan(+s: Bool, +t: Nat, +f: Nat, +ht: {Nms.n255() == t : Nat}, +hf: Ne.Fits(Nms.n23(), f), +z: {Nat.is_eq(f, 0n) == False{} : Bool}) -> View<X(s, Cl.Size(t, f))>:
  +h8 = {(%ht : Ne.Fits(8n, _); {==}) : Ne.Fits(8n, t)}
  View.nan{
    Cmp.is_eq(Word.cmp(Nms.n23(), N.from(Nms.n23(), f), Sd.Word.top(Nms.n23()))),
    (%Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Fi.Float(s, Cl.Size(t, f))), Fl.Float.classify.of(Nms.n23(), 8n, Nat.is_eq(t, Nms.n255()), Nat.is_eq(t, 0n), Nat.is_eq(f, 0n), s, N.from(Nms.n23(), f), N.from(8n, t)), Cl.class.is(s, t, f, h8, hf)) :
      {_ == Fl.Float.Class.nan{Cmp.is_eq(Word.cmp(Nms.n23(), N.from(Nms.n23(), f), Sd.Word.top(Nms.n23())))} : Fl.Float.Class<Nms.n24()>};
     %Equal.sym(Bool, Nat.is_eq(f, 0n), False{}, z) : {Fl.Float.classify.of(Nms.n23(), 8n, Nat.is_eq(t, Nms.n255()), Nat.is_eq(t, 0n), _, s, N.from(Nms.n23(), f), N.from(8n, t)) == Fl.Float.Class.nan{Cmp.is_eq(Word.cmp(Nms.n23(), N.from(Nms.n23(), f), Sd.Word.top(Nms.n23())))} : Fl.Float.Class<Nms.n24()>};
     %ht : {Fl.Float.classify.of(Nms.n23(), 8n, Nat.is_eq(_, Nms.n255()), Nat.is_eq(_, 0n), False{}, s, N.from(Nms.n23(), f), N.from(8n, _)) == Fl.Float.Class.nan{Cmp.is_eq(Word.cmp(Nms.n23(), N.from(Nms.n23(), f), Sd.Word.top(Nms.n23())))} : Fl.Float.Class<Nms.n24()>};
     {==}),
    cmp.inf(s, t, f, h8, hf, GT{}, seq.eq(Nat.cmp(t, Nms.n255()), Nat.cmp(f, 0n), GT{}, (%ht : {Nat.cmp(_, Nms.n255()) == EQ{} : Cmp}; {==}), gt.zero(f, z)))
  }

def most(+k: Nat, +t: Nat, e: {8n == k : Nat}, h: Ne.Fits(8n, t)) -> Li.Le(1n+t, Q.times2(k, 1n)):
  %Li.mul.one(1n+t) : Li.Le(_, Q.times2(k, 1n))
  Su.mul.le(k, t, 1n, (%e : Ne.Fits(_, t); h))

def view.high(z: Bool, +s: Bool, +t: Nat, +f: Nat, +ht: {Nms.n255() == t : Nat}, +hf: Ne.Fits(Nms.n23(), f), +e: {Nat.is_eq(f, 0n) == z : Bool}) -> View<X(s, Cl.Size(t, f))>:
  match z:
    case True{}:
      View.inf{s, view.inf(s, t, f, ht, Equal.sym(Nat, f, 0n, K.eq.nat(f, 0n, e)))}
    case False{}:
      view.nan(s, t, f, ht, hf, e)

def view.low(z: Bool, +s: Bool, +t: Nat, +f: Nat, +ht: {0n == t : Nat}, +hf: Ne.Fits(Nms.n23(), f), +e: {Nat.is_eq(f, 0n) == z : Bool}) -> View<X(s, Cl.Size(t, f))>:
  match z:
    case True{}:
      View.zero{s, view.zero(s, t, f, ht, Equal.sym(Nat, f, 0n, K.eq.nat(f, 0n, e)))}
    case False{}:
      %ht : View<X(s, Cl.Size(_, f))>
      View.number{s, 0n, f, view.small(s, f, hf, e)}

def view.mid(+s: Bool, +t: Nat, +f: Nat, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(Nms.n23(), f), +l: Li.Le(1n+t, Nms.n255()), +g: Li.Le(1n, t), o: Sigma<&2, &2, Nat, b => {1n == b : Nat}>) -> View<X(s, Cl.Size(t, f))>:
  (+b, +hb) = o
  +es = {K.le.sub(1n, t, g) : {1n+Nat.sub(t, 1n) == t : Nat}}
  View.number{s, Nat.sub(t, 1n), Lead(b, f), view.number(s, Nat.sub(t, 1n), f, t, b, hb, ht, hf, l, (%hb : {Nat.add(Nat.sub(t, 1n), _) == t : Nat}; %K.add.comm(1n, Nat.sub(t, 1n)) : {_ == t : Nat}; es), es)}

def pos(t: Nat, h: {Nat.is_eq(t, 0n) == False{} : Bool}) -> Li.Le(1n, t):
  match t:
    case 0n:
      K.ft(Li.Le(1n, 0n), h)
    case 1n+n:
      K.le.of_zero(n)

def view.if(l: Bool, z: Bool, +s: Bool, +t: Nat, +f: Nat, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(Nms.n23(), f), +hl: {Nat.is_lt(t, Nms.n255()) == l : Bool}, +hz: {Nat.is_eq(t, 0n) == z : Bool}) -> View<X(s, Cl.Size(t, f))>:
  match l z:
    case False{} _:
      view.high(Nat.is_eq(f, 0n), s, t, f, Li.le.eq(Nms.n255(), t, K.lt.not(t, Nms.n255(), hl), most(8n, t, {==}, ht)), hf, {==})
    case True{} True{}:
      view.low(Nat.is_eq(f, 0n), s, t, f, Equal.sym(Nat, t, 0n, K.eq.nat(t, 0n, hz)), hf, {==})
    case True{} False{}:
      view.mid(s, t, f, ht, hf, K.lt.le(t, Nms.n255(), hl), pos(t, hz), (1n, {==}))

def view.parts(+s: Bool, +f: Word(Nms.n23()), +t: Word(8n)) -> View<U32{Sd.Word.cat(Nms.n23(), 9n, f, Sd.Word.cat(8n, 1n, t, WCon{s, WNil{}}))}>:
  %Q.inc.to(Nms.n23(), f) : View<U32{Sd.Word.cat(Nms.n23(), 9n, _, Sd.Word.cat(8n, 1n, t, WCon{s, WNil{}}))}>
  %Q.inc.to(8n, t) : View<U32{Sd.Word.cat(Nms.n23(), 9n, N.from(Nms.n23(), N.to(Nms.n23(), f)), Sd.Word.cat(8n, 1n, _, WCon{s, WNil{}}))}>
  %Cl.parts(s, N.to(8n, t), N.to(Nms.n23(), f), D.fits.to(8n, t), D.fits.to(Nms.n23(), f)) : View<U32{_}>
  view.if(Nat.is_lt(N.to(8n, t), Nms.n255()), Nat.is_eq(N.to(8n, t), 0n), s, N.to(8n, t), N.to(Nms.n23(), f), D.fits.to(8n, t), D.fits.to(Nms.n23(), f), {==}, {==})

def view.sign(b: Word(1n), +f: Word(Nms.n23()), +t: Word(8n)) -> View<U32{Sd.Word.cat(Nms.n23(), 9n, f, Sd.Word.cat(8n, 1n, t, b))}>:
  match b:
    case WCon{+s, WNil{}}:
      view.parts(s, f, t)

def view.word(+w: Word(Nms.n32())) -> View<U32{w}>:
  %W.cat.eta(Nms.n23(), 9n, w) : View<U32{_}>
  %W.cat.eta(8n, 1n, Sd.Word.high(Nms.n23(), 9n, w)) : View<U32{W.cat(Nms.n23(), 9n, Sd.Word.low(Nms.n23(), 9n, w), _)}>
  view.sign(Sd.Word.high(8n, 1n, Sd.Word.high(Nms.n23(), 9n, w)), Sd.Word.low(Nms.n23(), 9n, w), Sd.Word.low(8n, 1n, Sd.Word.high(Nms.n23(), 9n, w)))

# FACT: each word is a zero, an infinity, a NaN or a number
def view(x: U32) -> View<x>:
  match x:
    case U32{+w}:
      view.word(w)
