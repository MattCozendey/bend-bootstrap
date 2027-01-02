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
import ../../../../../Shared/proofs/bits.bend as Bi
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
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
import ../../../../../Shared/proofs/split.bend as By

# What the machine sees of a float
# ================================

def Abs(x: U32) -> U32:
  U32.and(x, 2147483647)

def Sig(x: U32) -> U32:
  U32.and(x, 2147483648)

def Field(x: U32) -> U32:
  U32.and(O.Right(x, 23n), 255)

# the digits and the exponent
def DigV(+x: U32) -> U32:
  U32.or(U32.and(x, 8388607), O.Left(Me.Bit(U32.is_ne(Field(x), 0)), 23n))

def DigE(+x: U32) -> U32:
  Me.Pick(Field(x), Field(x), 1)

# With a mask
# -----------

def X(s: Bool, m: Nat) -> U32:
  U32{Fi.Float(s, m)}

def abs(+s: Bool, +m: Nat, +h: Ne.Fits(31n, m)) -> {Abs(X(s, m)) == Gr.U(m) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, Fi.Float(s, m), Sd.Word.cat(31n, 1n, W.ones(31n), WCon{False{}, WNil{}})), Sd.Word.pad(31n, 1n, N.from(31n, m)), Mt.mask(31n, N.from(31n, m), s)) : {U32{_} == Gr.U(m) : U32}
  %Equal.sym(Word(32n), Sd.Word.pad(31n, 1n, N.from(31n, m)), N.from(32n, m), N.pad(m, 31n, 1n, h)) : {U32{_} == Gr.U(m) : U32}
  {==}

def sign(+s: Bool, +m: Nat) -> {Sig(X(s, m)) == Ro.Sign(s) : U32}:
  %Equal.sym(Word(32n), Word.and(32n, Fi.Float(s, m), W.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})), W.cat(31n, 1n, Word.and(31n, N.from(31n, m), Word.zero(31n)), Word.and(1n, WCon{s, WNil{}}, WCon{True{}, WNil{}})),
      W.and.cat(31n, 1n, N.from(31n, m), Word.zero(31n), WCon{s, WNil{}}, WCon{True{}, WNil{}})) : {U32{_} == Ro.Sign(s) : U32}
  %Equal.sym(Word(31n), Word.and(31n, N.from(31n, m), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, N.from(31n, m))) : {U32{Sd.Word.cat(31n, 1n, _, Word.and(1n, WCon{s, WNil{}}, WCon{True{}, WNil{}}))} == Ro.Sign(s) : U32}
  By.bool(s, s2 => {U32{Sd.Word.cat(31n, 1n, Word.zero(31n), Word.and(1n, WCon{s2, WNil{}}, WCon{True{}, WNil{}}))} == Ro.Sign(s2) : U32}, {==}, {==})

# without a sign
def plain(+m: Nat, +h: Ne.Fits(31n, m)) -> {Gr.U(m) == X(False{}, m) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, N.from(32n, m), Fi.Float(False{}, m), Equal.sym(Word(32n), Fi.Float(False{}, m), N.from(32n, m), Cl.all(False{}, m, h)))

# the low n bits
def mask(+n: Nat, +m: Nat, +b: Nat, +a: Nat, +h: Ne.Fits(n, a)) -> {Word.and(Nat.add(n, m), N.from(Nat.add(n, m), Nat.add(Q.times2(n, b), a)), W.cat(n, m, W.ones(n), Word.zero(m))) == N.from(Nat.add(n, m), a) : Word(Nat.add(n, m))}:
  %Equal.sym(Word(Nat.add(n, m)), N.from(Nat.add(n, m), Nat.add(Q.times2(n, b), a)), Sd.Word.cat(n, m, N.from(n, a), N.from(m, b)), Cl.join(n, m, b, a, h)) : {Word.and(Nat.add(n, m), _, W.cat(n, m, W.ones(n), Word.zero(m))) == N.from(Nat.add(n, m), a) : Word(Nat.add(n, m))}
  %N.pad(a, n, m, h) : {Word.and(Nat.add(n, m), W.cat(n, m, N.from(n, a), N.from(m, b)), W.cat(n, m, W.ones(n), Word.zero(m))) == _ : Word(Nat.add(n, m))}
  %Equal.sym(Word(Nat.add(n, m)), Sd.Word.pad(n, m, N.from(n, a)), W.cat(n, m, N.from(n, a), Word.zero(m)), W.pad.cat(n, m, N.from(n, a))) : {Word.and(Nat.add(n, m), W.cat(n, m, N.from(n, a), N.from(m, b)), W.cat(n, m, W.ones(n), Word.zero(m))) == _ : Word(Nat.add(n, m))}
  W.mask.low(n, m, N.from(n, a), N.from(m, b))

# the word of the float, in two parts
def two(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(23n, f)) -> {X(s, Cl.Size(e, f)) == Gr.U(Nat.add(Q.times2(23n, Cl.High(s, e)), f)) : U32}:
  %Cl.all.parts(s, e, f) : {X(s, Cl.Size(e, f)) == Gr.U(_) : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Fi.Float(s, Cl.Size(e, f)), N.from(32n, Cl.All(s, Cl.Size(e, f))), Cl.all(s, Cl.Size(e, f), Cl.fits.join(23n, 8n, e, f, hf, he)))

def field(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(23n, f)) -> {Field(X(s, Cl.Size(e, f))) == Gr.U(e) : U32}:
  %Equal.sym(U32, X(s, Cl.Size(e, f)), Gr.U(Nat.add(Q.times2(23n, Cl.High(s, e)), f)), two(s, e, f, he, hf)) : {Field(_) == Gr.U(e) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Nat.add(Q.times2(23n, Cl.High(s, e)), f)), 23n), Gr.U(Q.halved(23n, Nat.add(Q.times2(23n, Cl.High(s, e)), f))),
      Nu.right(23n, Nat.add(Q.times2(23n, Cl.High(s, e)), f), Cl.fits.join(23n, 9n, Cl.High(s, e), f, hf, Cl.fits.join(8n, 1n, Fi.One(s), e, he, Cl.one.fits(s))))) : {U32.and(_, 255) == Gr.U(e) : U32}
  %Equal.sym(Nat, Q.halved(23n, Nat.add(Q.times2(23n, Cl.High(s, e)), f)), Cl.High(s, e), Cl.upper(23n, Cl.High(s, e), f, hf)) : {U32.and(Gr.U(_), 255) == Gr.U(e) : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, N.from(32n, Cl.High(s, e)), W.cat(8n, 24n, W.ones(8n), Word.zero(24n))), N.from(32n, e), mask(8n, 24n, Fi.One(s), e, he))

def fraction(+s: Bool, +e: Nat, +f: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(23n, f)) -> {U32.and(X(s, Cl.Size(e, f)), 8388607) == Gr.U(f) : U32}:
  %Equal.sym(U32, X(s, Cl.Size(e, f)), Gr.U(Nat.add(Q.times2(23n, Cl.High(s, e)), f)), two(s, e, f, he, hf)) : {U32.and(_, 8388607) == Gr.U(f) : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, N.from(32n, Nat.add(Q.times2(23n, Cl.High(s, e)), f)), W.cat(23n, 9n, W.ones(23n), Word.zero(9n))), N.from(32n, f), mask(23n, 9n, Cl.High(s, e), f, hf))

# the digit b before the fraction. It is 1: in place of the 1 is a variable, so that nothing computes 2^23
def Lead(+b: Nat, +f: Nat) -> Nat:
  Nat.add(Q.times2(23n, b), f)

def digits.small(+s: Bool, +f: Nat, +hf: Ne.Fits(23n, f)) -> K.P2({DigV(X(s, Cl.Size(0n, f))) == Gr.U(f) : U32}, {DigE(X(s, Cl.Size(0n, f))) == 1 : U32}):
  (
    (%Equal.sym(U32, Field(X(s, Cl.Size(0n, f))), Gr.U(0n), field(s, 0n, f, {==}, hf)) : {U32.or(U32.and(X(s, Cl.Size(0n, f)), 8388607), O.Left(Me.Bit(U32.is_ne(_, 0)), 23n)) == Gr.U(f) : U32};
     %Equal.sym(U32, U32.and(X(s, Cl.Size(0n, f)), 8388607), Gr.U(f), fraction(s, 0n, f, {==}, hf)) : {U32.or(_, 0) == Gr.U(f) : U32};
     H.u32.or.zero(Gr.U(f))),
    (%Equal.sym(U32, Field(X(s, Cl.Size(0n, f))), Gr.U(0n), field(s, 0n, f, {==}, hf)) : {Me.Pick(_, _, 1) == 1 : U32}; {==})
  )

def is.zero.no(e: Nat, l: L.Le(1n, e)) -> {Nat.is_eq(e, 0n) == False{} : Bool}:
  match e:
    case 0n:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, l)
    case 1n+_:
      {==}

def digits.number(+s: Bool, +e: Nat, +f: Nat, +b: Nat, +hb: {1n == b : Nat}, +he: Ne.Fits(8n, e), +hf: Ne.Fits(23n, f), +l: L.Le(1n, e)) -> K.P2({DigV(X(s, Cl.Size(e, f))) == Gr.U(Lead(b, f)) : U32}, {DigE(X(s, Cl.Size(e, f))) == Gr.U(e) : U32}):
  +z = {Equal.trans(Bool, U32.is_eq(Gr.U(e), 0), Nat.is_eq(e, 0n), False{}, Nu.eq(e, 0n, Nu.small(8n, e, {==}, he), {==}), is.zero.no(e, l)) : {U32.is_eq(Gr.U(e), 0) == False{} : Bool}}
  (
    (%Equal.sym(U32, Field(X(s, Cl.Size(e, f))), Gr.U(e), field(s, e, f, he, hf)) : {U32.or(U32.and(X(s, Cl.Size(e, f)), 8388607), O.Left(Me.Bit(U32.is_ne(_, 0)), 23n)) == Gr.U(Lead(b, f)) : U32};
     %Equal.sym(Bool, U32.is_eq(Gr.U(e), 0), False{}, z) : {U32.or(U32.and(X(s, Cl.Size(e, f)), 8388607), O.Left(Me.Bit(Bool.not(_)), 23n)) == Gr.U(Lead(b, f)) : U32};
     %Equal.sym(U32, U32.and(X(s, Cl.Size(e, f)), 8388607), Gr.U(f), fraction(s, e, f, he, hf)) : {U32.or(_, O.Left(1, 23n)) == Gr.U(Lead(b, f)) : U32};
     %Equal.sym(U32, O.Left(1, 23n), U32{W.cat(23n, 9n, Word.zero(23n), N.from(9n, b))}, (%hb : {O.Left(1, 23n) == U32{W.cat(23n, 9n, Word.zero(23n), N.from(9n, _))} : U32}; {==})) : {U32.or(Gr.U(f), _) == Gr.U(Lead(b, f)) : U32};
     (%Equal.sym(Word(32n), N.from(32n, Lead(b, f)), W.cat(23n, 9n, N.from(23n, f), N.from(9n, b)), Cl.join(23n, 9n, b, f, hf)) : {U32.or(Gr.U(f), U32{W.cat(23n, 9n, Word.zero(23n), N.from(9n, b))}) == U32{_} : U32}; %N.pad(f, 23n, 9n, hf) : {U32.or(U32{_}, U32{W.cat(23n, 9n, Word.zero(23n), N.from(9n, b))}) == U32{W.cat(23n, 9n, N.from(23n, f), N.from(9n, b))} : U32}; %Equal.sym(Word(32n), Sd.Word.pad(23n, 9n, N.from(23n, f)), W.cat(23n, 9n, N.from(23n, f), Word.zero(9n)), W.pad.cat(23n, 9n, N.from(23n, f))) : {U32.or(U32{_}, U32{W.cat(23n, 9n, Word.zero(23n), N.from(9n, b))}) == U32{W.cat(23n, 9n, N.from(23n, f), N.from(9n, b))} : U32}; %Equal.sym(Word(32n), Word.or(32n, W.cat(23n, 9n, N.from(23n, f), Word.zero(9n)), W.cat(23n, 9n, Word.zero(23n), N.from(9n, b))), W.cat(23n, 9n, Word.or(23n, N.from(23n, f), Word.zero(23n)), Word.or(9n, Word.zero(9n), N.from(9n, b))), W.or.cat(23n, 9n, N.from(23n, f), Word.zero(23n), Word.zero(9n), N.from(9n, b))) : {U32{_} == U32{W.cat(23n, 9n, N.from(23n, f), N.from(9n, b))} : U32}; %Equal.sym(Word(23n), Word.or(23n, N.from(23n, f), Word.zero(23n)), N.from(23n, f), W.or.zero(23n, N.from(23n, f))) : {U32{W.cat(23n, 9n, _, Word.or(9n, Word.zero(9n), N.from(9n, b)))} == U32{W.cat(23n, 9n, N.from(23n, f), N.from(9n, b))} : U32}; %Equal.sym(Word(9n), Word.or(9n, Word.zero(9n), N.from(9n, b)), N.from(9n, b), W.zero.or(9n, N.from(9n, b))) : {U32{W.cat(23n, 9n, N.from(23n, f), _)} == U32{W.cat(23n, 9n, N.from(23n, f), N.from(9n, b))} : U32}; {==})),
    (%Equal.sym(U32, Field(X(s, Cl.Size(e, f))), Gr.U(e), field(s, e, f, he, hf)) : {Me.Pick(_, _, 1) == Gr.U(e) : U32};
     %Equal.sym(Bool, U32.is_eq(Gr.U(e), 0), False{}, z) : {Bool.pick(U32, Bool.not(_), Gr.U(e), 1) == Gr.U(e) : U32};
     {==})
  )

# Sizes
# -----

def cmp(+e: Nat, +f: Nat, +c: Nat, +d: Nat, +he: Ne.Fits(8n, e), +hf: Ne.Fits(23n, f), +hc: Ne.Fits(8n, c), +hd: Ne.Fits(23n, d)) ->
  {U32.cmp(Gr.U(Cl.Size(e, f)), U32{Sd.Word.cat(23n, 9n, N.from(23n, d), N.from(9n, c))}) == W.seq(Nat.cmp(e, c), Nat.cmp(f, d)) : Cmp}:
  %Equal.sym(Word(32n), N.from(32n, Cl.Size(e, f)), Sd.Word.cat(23n, 9n, N.from(23n, f), N.from(9n, e)), Cl.join(23n, 9n, e, f, hf)) : {U32.cmp(U32{_}, U32{Sd.Word.cat(23n, 9n, N.from(23n, d), N.from(9n, c))}) == W.seq(Nat.cmp(e, c), Nat.cmp(f, d)) : Cmp}
  %(Q.cmp(9n, e, c, N.fits.more(8n, 1n, e, he), N.fits.more(8n, 1n, c, hc))) : {Word.cmp(32n, Sd.Word.cat(23n, 9n, N.from(23n, f), N.from(9n, e)), Sd.Word.cat(23n, 9n, N.from(23n, d), N.from(9n, c))) == W.seq(_, Nat.cmp(f, d)) : Cmp}
  %(Q.cmp(23n, f, d, hf, hd)) : {Word.cmp(32n, Sd.Word.cat(23n, 9n, N.from(23n, f), N.from(9n, e)), Sd.Word.cat(23n, 9n, N.from(23n, d), N.from(9n, c))) == W.seq(Word.cmp(9n, N.from(9n, e), N.from(9n, c)), _) : Cmp}
  W.cmp.cat(23n, 9n, N.from(23n, f), N.from(23n, d), N.from(9n, e), N.from(9n, c))

# The class of a number
# ---------------------

# the exponent of the last digit
def Low(+e: Nat) -> U32:
  U32.add(Gr.U(e), 65387)

def class.number.of(+s: Bool, +e: Nat, +f: Nat, +t: Nat, +b: Nat, +q: U32, x: Bool, +i: {Sd.Word.cat(23n, 1n, N.from(23n, f), WCon{True{}, WNil{}}) == N.from(24n, Lead(b, f)) : Word(24n)}, +j: {U32.sub(U32.add(65387, U32{Sd.Word.resize(8n, 32n, N.from(8n, t))}), 1) == q : U32}) ->
  {Fl.Float.classify.of(23n, 8n, False{}, False{}, x, s, N.from(23n, f), N.from(8n, t)) == Mt.Num(23n, s, Lead(b, f), q) : Fl.Float.Class<24n>}:
  %i : {Fl.Float.classify.of(23n, 8n, False{}, False{}, x, s, N.from(23n, f), N.from(8n, t)) == Fl.Float.Class.num{Fl.Float.Real{s, _, q}} : Fl.Float.Class<24n>}
  %j : {Fl.Float.classify.of(23n, 8n, False{}, False{}, x, s, N.from(23n, f), N.from(8n, t)) == Fl.Float.Class.num{Fl.Float.Real{s, Sd.Word.cat(23n, 1n, N.from(23n, f), WCon{True{}, WNil{}}), _}} : Fl.Float.Class<24n>}
  {==}

# What a float is
# ---------------

def Inf() -> U32:
  2139095040

def most(+k: Nat, +t: Nat, e: {8n == k : Nat}, h: Ne.Fits(8n, t)) -> L.Le(1n+t, Q.times2(k, 1n)):
  %Bi.mul.one(1n+t) : L.Le(_, Q.times2(k, 1n))
  Su.mul.le(k, t, 1n, (%e : Ne.Fits(_, t); h))

# x is the number g * 2^(e - 149) with the sign s
type Number<-x: U32, -s: Bool, -e: Nat, -g: Nat> is Data:
  Number{
    size: {x == X(s, Cl.Size(e, g)) : U32},
    class: {Cl.Class(Me.Word.of(x)) == Mt.Num(23n, s, g, Low(e)) : Fl.Float.Class<24n>},
    fits: Ne.Fits(24n, g),
    most: L.Le(e, 253n),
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

def lt.cmp(+a: Nat, +b: Nat, h: L.Le(1n+a, b)) -> {Nat.cmp(a, b) == LT{} : Cmp}:
  Mt.nat.lt(Nat.cmp(a, b), K.le.lt(a, b, h))

def abs.of(+s: Bool, +t: Nat, +f: Nat, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(23n, f)) -> {Abs(X(s, Cl.Size(t, f))) == X(False{}, Cl.Size(t, f)) : U32}:
  Equal.trans(U32, Abs(X(s, Cl.Size(t, f))), Gr.U(Cl.Size(t, f)), X(False{}, Cl.Size(t, f)), abs(s, Cl.Size(t, f), Cl.fits.join(23n, 8n, t, f, hf, ht)), plain(Cl.Size(t, f), Cl.fits.join(23n, 8n, t, f, hf, ht)))

def cmp.inf(+s: Bool, +t: Nat, +f: Nat, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(23n, f), -r: Cmp, h: {W.seq(Nat.cmp(t, 255n), Nat.cmp(f, 0n)) == r : Cmp}) -> {U32.cmp(Abs(X(s, Cl.Size(t, f))), Inf()) == r : Cmp}:
  %Equal.sym(U32, Abs(X(s, Cl.Size(t, f))), Gr.U(Cl.Size(t, f)), abs(s, Cl.Size(t, f), Cl.fits.join(23n, 8n, t, f, hf, ht))) : {U32.cmp(_, Inf()) == r : Cmp}
  Equal.trans(Cmp, U32.cmp(Gr.U(Cl.Size(t, f)), Inf()), W.seq(Nat.cmp(t, 255n), Nat.cmp(f, 0n)), r, cmp(t, f, 255n, 0n, ht, hf, {==}, {==}), h)

def size.lead(+e: Nat, +b: Nat, +f: Nat) -> Dg.Eq(Cl.Size(Nat.add(e, b), f), Cl.Size(e, Lead(b, f))):
  %Equal.sym(Nat, Q.times2(23n, Nat.add(e, b)), Nat.add(Q.times2(23n, e), Q.times2(23n, b)), Cl.times2.sum(23n, e, b)) : Dg.Eq(Nat.add(_, f), Cl.Size(e, Lead(b, f)))
  K.add.assoc(Q.times2(23n, e), Q.times2(23n, b), f)

def some.of(n: Nat, h: Dg.Top(23n, n)) -> {Nat.is_eq(n, 0n) == False{} : Bool}:
  match n:
    case 0n:
      K.zero.succ({Nat.is_eq(0n, 0n) == False{} : Bool}, 0n, h)
    case 1n+_:
      {==}

def lead.some(+b: Nat, +f: Nat, +n: Nat, +e: Dg.Eq(Lead(b, f), n), h: Dg.Top(23n, Lead(b, f))) -> {Nat.is_eq(Lead(b, f), 0n) == False{} : Bool}:
  %Equal.sym(Nat, Lead(b, f), n, e) : {Nat.is_eq(_, 0n) == False{} : Bool}
  some.of(n, (%e : Dg.Top(23n, _); h))

def view.number(+s: Bool, +e: Nat, +f: Nat, +t: Nat, +b: Nat, +hb: {1n == b : Nat}, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(23n, f), +g: L.Le(1n+t, 255n), +et: {Nat.add(e, b) == t : Nat}, +es: {1n+e == t : Nat}) -> Number<X(s, Cl.Size(t, f)), s, e, Lead(b, f)>:
  +top = {(%Equal.sym(Nat, Q.halved(23n, Lead(b, f)), b, Cl.upper(23n, b, f, hf)) : Dg.Eq(_, 1n); Equal.sym(Nat, 1n, b, hb)) : Dg.Top(23n, Lead(b, f))}
  +l = {L.le([t, e], [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{0n}}], L.C{1n}, L.V{0n}, (L.eq.le(L.Ev(L.P{L.C{1n}, L.V{1n}}, [t, e]), L.Ev(L.V{0n}, [t, e]), es), {==})) : L.Le(1n, t)}
  +sz = {(%et : Dg.Eq(Cl.Size(_, f), Cl.Size(e, Lead(b, f))); size.lead(e, b, f)) : Dg.Eq(Cl.Size(t, f), Cl.Size(e, Lead(b, f)))}
  Number{
    Equal.cong(Nat, U32, m => X(s, m), Cl.Size(t, f), Cl.Size(e, Lead(b, f)), sz),
    (%Equal.sym(Fl.Float.Class<24n>, Cl.Class(Fi.Float(s, Cl.Size(t, f))), Fl.Float.classify.of(23n, 8n, Nat.is_eq(t, 255n), Nat.is_eq(t, 0n), Nat.is_eq(f, 0n), s, N.from(23n, f), N.from(8n, t)), Cl.class.is(s, t, f, ht, hf)) : {_ == Mt.Num(23n, s, Lead(b, f), Low(e)) : Fl.Float.Class<24n>}; %Equal.sym(Bool, Nat.is_eq(t, 0n), False{}, is.zero.no(t, l)) : {Fl.Float.classify.of(23n, 8n, Nat.is_eq(t, 255n), _, Nat.is_eq(f, 0n), s, N.from(23n, f), N.from(8n, t)) == Mt.Num(23n, s, Lead(b, f), Low(e)) : Fl.Float.Class<24n>}; %Equal.sym(Bool, Nat.is_eq(t, 255n), False{}, K.lt.ne(t, 255n, K.le.lt(t, 255n, g))) : {Fl.Float.classify.of(23n, 8n, _, False{}, Nat.is_eq(f, 0n), s, N.from(23n, f), N.from(8n, t)) == Mt.Num(23n, s, Lead(b, f), Low(e)) : Fl.Float.Class<24n>}; class.number.of(s, e, f, t, b, Low(e), Nat.is_eq(f, 0n), (%Equal.sym(Word(24n), N.from(24n, Lead(b, f)), Sd.Word.cat(23n, 1n, N.from(23n, f), N.from(1n, b)), Cl.join(23n, 1n, b, f, hf)) : {Sd.Word.cat(23n, 1n, N.from(23n, f), WCon{True{}, WNil{}}) == _ : Word(24n)}; %hb : {Sd.Word.cat(23n, 1n, N.from(23n, f), WCon{True{}, WNil{}}) == Sd.Word.cat(23n, 1n, N.from(23n, f), N.from(1n, _)) : Word(24n)}; {==}), (%Equal.sym(Word(32n), Sd.Word.resize(8n, 32n, N.from(8n, t)), N.from(32n, t), Ne.pad(8n, 32n, t, ht, {==})) : {U32.sub(U32.add(65387, U32{_}), 1) == Low(e) : U32}; %es : {U32.sub(U32.add(65387, Gr.U(_)), 1) == Low(e) : U32}; Gr.eq([e], [], Gr.G.s{Gr.G.a{Gr.G.k{65387}, Gr.G.n{L.P{L.C{1n}, L.V{0n}}}}, Gr.G.k{1}}, Gr.G.a{Gr.G.n{L.V{0n}}, Gr.G.k{65387}}, {==})))),
    Dg.fits.of(23n, Lead(b, f), top),
    L.le([e, t], [L.F{L.P{L.C{1n}, L.V{1n}}, L.C{255n}}, L.F{L.P{L.C{1n}, L.V{0n}}, L.V{1n}}], L.V{0n}, L.C{253n}, (g, (L.eq.le(L.Ev(L.P{L.C{1n}, L.V{0n}}, [e, t]), L.Ev(L.V{1n}, [e, t]), es), {==}))),
    (%sz : Ne.Fits(31n, _); Cl.fits.join(23n, 8n, t, f, hf, ht)),
    lead.some(b, f, Lead(b, f), {==}, top),
    (%Equal.sym(Nat, Q.halved(23n, Lead(b, f)), 1n, top) : {Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(_, 1n)) == True{} : Bool}; K.or.t(Nat.is_eq(e, 0n))),
    (%Equal.sym(Nat, 1n+e, t, es) : K.P2({DigV(X(s, Cl.Size(t, f))) == Gr.U(Lead(b, f)) : U32}, {DigE(X(s, Cl.Size(t, f))) == Gr.U(_) : U32}); digits.number(s, t, f, b, hb, ht, hf, l)),
    (%Equal.sym(Nat, 1n+e, t, es) : K.P2({DigV(Abs(X(s, Cl.Size(t, f)))) == Gr.U(Lead(b, f)) : U32}, {DigE(Abs(X(s, Cl.Size(t, f)))) == Gr.U(_) : U32});
     %Equal.sym(U32, Abs(X(s, Cl.Size(t, f))), X(False{}, Cl.Size(t, f)), abs.of(s, t, f, ht, hf)) : K.P2({DigV(_) == Gr.U(Lead(b, f)) : U32}, {DigE(_) == Gr.U(t) : U32});
     digits.number(False{}, t, f, b, hb, ht, hf, l)),
    cmp.inf(s, t, f, ht, hf, LT{}, (%Equal.sym(Cmp, Nat.cmp(t, 255n), LT{}, lt.cmp(t, 255n, g)) : {W.seq(_, Nat.cmp(f, 0n)) == LT{} : Cmp}; {==}))
  }

def view.if(l: Bool, z: Bool, +s: Bool, +t: Nat, +f: Nat, +ht: Ne.Fits(8n, t), +hf: Ne.Fits(23n, f), +hl: {Nat.is_lt(t, 255n) == l : Bool}, +hz: {Nat.is_eq(t, 0n) == z : Bool}) -> View<X(s, Cl.Size(t, f))>:
  match l z:
    case False{} _:
      By.bool.of(Nat.is_eq(f, 0n), z2 => View<X(s, Cl.Size(t, f))>, +e => View.inf{s, (%Equal.sym(Word(32n), Fi.Float(s, Cl.Size(t, f)), Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, t), WCon{s, WNil{}})), Cl.parts(s, t, f, (%L.le.eq(255n, t, K.lt.not(t, 255n, hl), most(8n, t, {==}, ht)) : Ne.Fits(8n, _); {==}), (%Equal.sym(Nat, f, 0n, K.eq.nat(f, 0n, e)) : Ne.Fits(23n, _); {==}))) : {U32{_} == U32{Fi.Inf(s)} : U32}; %L.le.eq(255n, t, K.lt.not(t, 255n, hl), most(8n, t, {==}, ht)) : {U32{Sd.Word.cat(23n, 9n, N.from(23n, f), Sd.Word.cat(8n, 1n, N.from(8n, _), WCon{s, WNil{}}))} == U32{Fi.Inf(s)} : U32}; %Equal.sym(Nat, f, 0n, K.eq.nat(f, 0n, e)) : {U32{Sd.Word.cat(23n, 9n, N.from(23n, _), Sd.Word.cat(8n, 1n, N.from(8n, 255n), WCon{s, WNil{}}))} == U32{Fi.Inf(s)} : U32}; %By.bool(s, s2 => {Sd.Word.cat(23n, 9n, N.from(23n, 0n), Sd.Word.cat(8n, 1n, N.from(8n, 255n), WCon{s2, WNil{}})) == Fi.Inf(s2) : Word(32n)}, {==}, {==}) : {U32{Sd.Word.cat(23n, 9n, N.from(23n, 0n), Sd.Word.cat(8n, 1n, N.from(8n, 255n), WCon{s, WNil{}}))} == U32{_} : U32}; {==})}, +e => (+h8 = {(%L.le.eq(255n, t, K.lt.not(t, 255n, hl), most(8n, t, {==}, ht)) : Ne.Fits(8n, _); {==}) : Ne.Fits(8n, t)}; View.nan{ Cmp.is_eq(Word.cmp(23n, N.from(23n, f), Sd.Word.top(23n))), (%Equal.sym(Fl.Float.Class<24n>, Cl.Class(Fi.Float(s, Cl.Size(t, f))), Fl.Float.classify.of(23n, 8n, Nat.is_eq(t, 255n), Nat.is_eq(t, 0n), Nat.is_eq(f, 0n), s, N.from(23n, f), N.from(8n, t)), Cl.class.is(s, t, f, h8, hf)) : {_ == Fl.Float.Class.nan{Cmp.is_eq(Word.cmp(23n, N.from(23n, f), Sd.Word.top(23n)))} : Fl.Float.Class<24n>}; %Equal.sym(Bool, Nat.is_eq(f, 0n), False{}, e) : {Fl.Float.classify.of(23n, 8n, Nat.is_eq(t, 255n), Nat.is_eq(t, 0n), _, s, N.from(23n, f), N.from(8n, t)) == Fl.Float.Class.nan{Cmp.is_eq(Word.cmp(23n, N.from(23n, f), Sd.Word.top(23n)))} : Fl.Float.Class<24n>}; %L.le.eq(255n, t, K.lt.not(t, 255n, hl), most(8n, t, {==}, ht)) : {Fl.Float.classify.of(23n, 8n, Nat.is_eq(_, 255n), Nat.is_eq(_, 0n), False{}, s, N.from(23n, f), N.from(8n, _)) == Fl.Float.Class.nan{Cmp.is_eq(Word.cmp(23n, N.from(23n, f), Sd.Word.top(23n)))} : Fl.Float.Class<24n>}; {==}), cmp.inf(s, t, f, h8, hf, GT{}, (%Equal.sym(Cmp, Nat.cmp(t, 255n), EQ{}, (%L.le.eq(255n, t, K.lt.not(t, 255n, hl), most(8n, t, {==}, ht)) : {Nat.cmp(_, 255n) == EQ{} : Cmp}; {==})) : {W.seq(_, Nat.cmp(f, 0n)) == GT{} : Cmp}; By.nat(f, f2 => @z22: {Nat.is_eq(f2, 0n) == False{} : Bool} -> {Nat.cmp(f2, 0n) == GT{} : Cmp}, z22 => K.ft({Nat.cmp(0n, 0n) == GT{} : Cmp}, z22), _ => z22 => {==})(e))) }))
    case True{} True{}:
      By.bool.of(Nat.is_eq(f, 0n), z3 => View<X(s, Cl.Size(t, f))>, +e2 => View.zero{s, (%Equal.sym(Nat, t, 0n, K.eq.nat(t, 0n, hz)) : {X(s, Cl.Size(_, f)) == Ro.Sign(s) : U32}; %Equal.sym(Nat, f, 0n, K.eq.nat(f, 0n, e2)) : {X(s, Cl.Size(0n, _)) == Ro.Sign(s) : U32}; {==})}, +e2 => (%Equal.sym(Nat, t, 0n, K.eq.nat(t, 0n, hz)) : View<X(s, Cl.Size(_, f))>; View.number{s, 0n, f, Number{ {==}, (%Equal.sym(Fl.Float.Class<24n>, Cl.Class(Fi.Float(s, Cl.Size(0n, f))), Fl.Float.classify.of(23n, 8n, False{}, True{}, Nat.is_eq(f, 0n), s, N.from(23n, f), Word.zero(8n)), Cl.class.is(s, 0n, f, {==}, hf)) : {_ == Mt.Num(23n, s, f, Low(0n)) : Fl.Float.Class<24n>}; %Equal.sym(Bool, Nat.is_eq(f, 0n), False{}, e2) : {Fl.Float.classify.of(23n, 8n, False{}, True{}, _, s, N.from(23n, f), Word.zero(8n)) == Mt.Num(23n, s, f, Low(0n)) : Fl.Float.Class<24n>}; %{(%N.pad(f, 23n, 1n, hf) : {Sd.Word.cat(23n, 1n, N.from(23n, f), WCon{False{}, WNil{}}) == _ : Word(24n)}; Equal.sym(Word(24n), Sd.Word.pad(23n, 1n, N.from(23n, f)), W.cat(23n, 1n, N.from(23n, f), Word.zero(1n)), W.pad.cat(23n, 1n, N.from(23n, f)))) : {Sd.Word.cat(23n, 1n, N.from(23n, f), WCon{False{}, WNil{}}) == N.from(24n, f) : Word(24n)}} : {Fl.Float.classify.of(23n, 8n, False{}, True{}, False{}, s, N.from(23n, f), Word.zero(8n)) == Fl.Float.Class.num{Fl.Float.Real{s, _, Low(0n)}} : Fl.Float.Class<24n>}; {==}), N.fits.more(23n, 1n, f, hf), {==}, Cl.fits.join(23n, 8n, 0n, f, hf, {==}), e2, {==}, digits.small(s, f, hf), (%Equal.sym(U32, Abs(X(s, Cl.Size(0n, f))), X(False{}, Cl.Size(0n, f)), abs.of(s, 0n, f, {==}, hf)) : K.P2({DigV(_) == Gr.U(f) : U32}, {DigE(_) == 1 : U32}); digits.small(False{}, f, hf)), cmp.inf(s, 0n, f, {==}, hf, LT{}, {==}) }}))
    case True{} False{}:
      {\{Tuple: +b => +hb => (+es = {K.le.sub(1n, t, By.nat(t, t2 => @h: {Nat.is_eq(t2, 0n) == False{} : Bool} -> L.Le(1n, t2), h => K.ft(L.Le(1n, 0n), h), n => h => K.le.of_zero(n))(hz)) : {1n+Nat.sub(t, 1n) == t : Nat}}; View.number{s, Nat.sub(t, 1n), Lead(b, f), view.number(s, Nat.sub(t, 1n), f, t, b, hb, ht, hf, K.lt.le(t, 255n, hl), (%hb : {Nat.add(Nat.sub(t, 1n), _) == t : Nat}; %K.add.comm(1n, Nat.sub(t, 1n)) : {_ == t : Nat}; es), es)}); \{}} : @o2: Sigma<&2, &2, Nat, b2 => {1n == b2 : Nat}> -> View<X(s, Cl.Size(t, f))>}((1n, {==}))

def view.sign(b: Word(1n), +f: Word(23n), +t: Word(8n)) -> View<U32{Sd.Word.cat(23n, 9n, f, Sd.Word.cat(8n, 1n, t, b))}>:
  match b:
    case WCon{+s, WNil{}}:
      %Q.inc.to(23n, f) : View<U32{Sd.Word.cat(23n, 9n, _, Sd.Word.cat(8n, 1n, t, WCon{s, WNil{}}))}>
      %Q.inc.to(8n, t) : View<U32{Sd.Word.cat(23n, 9n, N.from(23n, N.to(23n, f)), Sd.Word.cat(8n, 1n, _, WCon{s, WNil{}}))}>
      %Cl.parts(s, N.to(8n, t), N.to(23n, f), D.fits.to(8n, t), D.fits.to(23n, f)) : View<U32{_}>
      view.if(Nat.is_lt(N.to(8n, t), 255n), Nat.is_eq(N.to(8n, t), 0n), s, N.to(8n, t), N.to(23n, f), D.fits.to(8n, t), D.fits.to(23n, f), {==}, {==})

# FACT: each word is a zero, an infinity, a NaN or a number
def view(x: U32) -> View<x>:
  match x:
    case U32{+w}:
      %W.cat.eta(23n, 9n, w) : View<U32{_}>
      %W.cat.eta(8n, 1n, Sd.Word.high(23n, 9n, w)) : View<U32{W.cat(23n, 9n, Sd.Word.low(23n, 9n, w), _)}>
      view.sign(Sd.Word.high(8n, 1n, Sd.Word.high(23n, 9n, w)), Sd.Word.low(23n, 9n, w), Sd.Word.low(8n, 1n, Sd.Word.high(23n, 9n, w)))
