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

# The bits of the rounded number
# ==============================
#
# The machine adds the exponent and the digits that stay, and takes the infinity when the exponent is
# too big before it does so. This gives what Done of finish.bend says.

# The digits and the exponent in one number
# -----------------------------------------

def one.bit(w: Word(1n), -m: Nat) -> {Nat.is_eq(N.to(1n, w), 2n+m) == False{} : Bool}:
  match w:
    case WCon{False{}, WNil{}}:
      {==}
    case WCon{True{}, WNil{}}:
      {==}

def fits.one(n: Nat, +h: Ne.Fits(1n, n)) -> Li.Le(n, 1n):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      K.ff(Li.Le(2n+m, 1n), (%one.bit(N.from(1n, 2n+m), m) : {_ == True{} : Bool}; h : {False{} == True{} : Bool}))

def carry.bit(b: Bool, +p: Nat, +m: Nat, +a: Nat, +e: Dg.Eq(Q.bit(b, m), a), f: Ne.Fits(1n+p, m), h: Dg.Eq(Q.halved(p, Q.half(1n+a)), 2n), more: Dg.Eq(Q.halved(p, 1n+m), 2n) -> {N.from(p, 1n+m) == Word.zero(p) : Word(p)}) ->
  {N.from(1n+p, 1n+a) == Word.zero(1n+p) : Word(1n+p)}:
  match b:
    case True{}:
      %e : {N.from(1n+p, 1n+_) == Word.zero(1n+p) : Word(1n+p)}
      %Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(False{}, 1n+m)), WCon{False{}, N.from(p, 1n+m)}, Q.from.bit(False{}, 1n+m, p)) : {_ == Word.zero(1n+p) : Word(1n+p)}
      W.con.eq(p, False{}, N.from(p, 1n+m), Word.zero(p), more(
        (%Dg.half.double(m) : Dg.Eq(Q.halved(p, 1n+_), 2n); %Equal.sym(Nat, 1n+Nat.double(m), a, e) : Dg.Eq(Q.halved(p, Q.half(1n+_)), 2n); h : Dg.Eq(Q.halved(p, 1n+m), 2n))))
    case False{}:
      K.ff({N.from(1n+p, 1n+a) == Word.zero(1n+p) : Word(1n+p)},
        (%{(%Q.bit.half(True{}, m) : Dg.Eq(Q.halved(p, _), 2n); %Equal.sym(Nat, Nat.double(m), a, e) : Dg.Eq(Q.halved(p, Q.half(1n+_)), 2n); h) : Dg.Eq(Q.halved(p, m), 2n)} : Li.Le(_, 1n);
         fits.one(Q.halved(p, m), Dg.halved.fits(p, 1n, m, (%K.add.comm(1n, p) : Ne.Fits(_, m); f : Ne.Fits(Nat.add(p, 1n), m)))) : Li.Le(2n, 1n)))

# one more than a number of 1 + n digits has the digit n + 1 only when the others are 0
def carry(n: Nat, +a: Nat, +f: Ne.Fits(1n+n, a), h: Dg.Eq(Q.halved(n, 1n+a), 2n)) -> {N.from(n, 1n+a) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      Equal.sym(Word(0n), WNil{}, N.from(0n, 1n+a), Ne.nil(N.from(0n, 1n+a)))
    case 1n++p:
      carry.bit(Q.odd(a), p, Q.half(a), a, Q.halves(a), Q.fits.half(a, 1n+p, f), h, g => carry(p, Q.half(a), Q.fits.half(a, 1n+p, f), g))

# The infinity
# ------------

def le.not(+a: Nat, +b: Nat, -G: Type, +h: Li.Le(1n+b, a), g: Li.Le(a, b)) -> G:
  K.ff(G, (%Na.succ.not(b) : {_ == True{} : Bool}; K.le.trans(1n+b, a, b, h, g) : {False{} == True{} : Bool}))

def one.le(b: Bool) -> Li.Le(Fi.One(b), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.next(b: Bool, +n: Nat, +a: Nat) -> Li.Le(Q.halved(n, Nat.add(Fi.One(b), a)), 1n+Q.halved(n, a)):
  match b:
    case True{}:
      Dg.halved.next(n, a)
    case False{}:
      K.le.succ(Q.halved(n, a), Q.halved(n, a), K.le.refl(Q.halved(n, a)))

# the 24 digits have at most the digit 1 more
def keep.le(+t: Nat, h: Ne.Fits(26n, t)) -> Li.Le(Q.halved(23n, Fi.Keep(t)), 2n):
  K.le.trans(Q.halved(23n, Fi.Keep(t)), 1n+Q.halved(25n, t), 2n, one.next(Fi.Up(t), 23n, Q.half(Q.half(t))), fits.one(Q.halved(25n, t), Dg.halved.fits(25n, 1n, t, h)))

def keep.zero.if(b: Bool, +k: Nat, +f: Ne.Fits(24n, k), h: Dg.Eq(Q.halved(23n, Nat.add(Fi.One(b), k)), 2n)) -> {N.from(23n, Nat.add(Fi.One(b), k)) == Word.zero(23n) : Word(23n)}:
  match b:
    case True{}:
      carry(23n, k, f, h)
    case False{}:
      le.not(2n, 1n, {N.from(23n, k) == Word.zero(23n) : Word(23n)}, {==}, (%h : Li.Le(_, 1n); fits.one(Q.halved(23n, k), Dg.halved.fits(23n, 1n, k, f)) : Li.Le(2n, 1n)))

def keep.zero(+t: Nat, h: Ne.Fits(26n, t), g: Dg.Eq(Q.halved(23n, Fi.Keep(t)), 2n)) -> {N.from(23n, Fi.Keep(t)) == Word.zero(23n) : Word(23n)}:
  keep.zero.if(Fi.Up(t), Q.half(Q.half(t)), Q.fits.half(Q.half(t), 24n, Q.fits.half(t, 25n, h)), g)

def inf.is(s: Bool) -> {Fi.Inf(s) == Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), N.from(8n, 255n)), WCon{s, WNil{}}) : Fi.Bits()}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

# the number of the infinity
def top(+s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(26n, t), +l: Li.Le(b, 253n), +g: Li.Le(255n, Nat.add(b, Q.halved(23n, Fi.Keep(t))))) -> {Fi.Inf(s) == Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t))) : Fi.Bits()}:
  +n = keep.le(t, h)
  %Fi.join(23n, 8n, Fi.Keep(t), b) : {Fi.Inf(s) == Sd.Word.cat(31n, 1n, _, WCon{s, WNil{}}) : Fi.Bits()}
  %Equal.sym(Word(23n), N.from(23n, Fi.Keep(t)), Word.zero(23n), keep.zero(t, h, Li.le.eq(Q.halved(23n, Fi.Keep(t)), 2n, n, Li.le([Q.halved(23n, Fi.Keep(t)), b], [Li.Two{Li.E.v{1n}, Li.E.k{253n}}, Li.Two{Li.E.k{255n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}], Li.E.k{2n}, Li.E.v{0n}, (l, (g, Unit{})), {==})))) :
    {Fi.Inf(s) == Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, _, N.from(8n, Nat.add(b, Q.halved(23n, Fi.Keep(t))))), WCon{s, WNil{}}) : Fi.Bits()}
  %(Li.le.eq(255n, Nat.add(b, Q.halved(23n, Fi.Keep(t))), g, Li.le([b, Q.halved(23n, Fi.Keep(t))], [Li.Two{Li.E.v{0n}, Li.E.k{253n}}, Li.Two{Li.E.v{1n}, Li.E.k{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{255n}, (l, (n, Unit{})), {==}))) :
    {Fi.Inf(s) == Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), N.from(8n, _)), WCon{s, WNil{}}) : Fi.Bits()}
  inf.is(s)

# Put
# ---

def all.fits(+b: Nat, +t: Nat, h: Li.Le(Nat.add(b, Q.halved(23n, Fi.Keep(t))), 255n)) -> Ne.Fits(31n, Nat.add(Q.times2(23n, b), Fi.Keep(t))):
  Dg.fits.halved(23n, 8n, Nat.add(Q.times2(23n, b), Fi.Keep(t)),
    (%Equal.sym(Nat, Q.halved(23n, Nat.add(Q.times2(23n, b), Fi.Keep(t))), Nat.add(b, Q.halved(23n, Fi.Keep(t))), Dg.halved.sum(23n, b, Fi.Keep(t))) : Ne.Fits(8n, _);
     N.fits.le(8n, Nat.add(b, Q.halved(23n, Fi.Keep(t))), 255n, h, {==}) : Ne.Fits(8n, Q.halved(23n, Nat.add(Q.times2(23n, b), Fi.Keep(t))))))

def done.if(c: Bool, +s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(26n, t), +l: Li.Le(b, 253n), e: {Nat.is_le(255n, Nat.add(b, Q.halved(23n, Fi.Keep(t)))) == c : Bool}) ->
  {Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t))) == Bool.pick(Fi.Bits(), c, Fi.Inf(s), Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t)))) : Fi.Bits()}:
  match c:
    case True{}:
      Equal.sym(Fi.Bits(), Fi.Inf(s), Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t))), top(s, b, t, h, l, e))
    case False{}:
      {==}

def ge.is(+a: Nat, +h: Li.Le(a, 255n)) -> {U32.is_ge(Gr.U(a), 255) == Nat.is_le(255n, a) : Bool}:
  Equal.trans(Bool, U32.is_ge(Gr.U(a), 255), Nat.is_ge(a, 255n), Nat.is_le(255n, a), Nu.ge(a, 255n, N.fits.le(32n, a, 255n, h, {==}), {==}), Dv.ge.le(a, 255n))

# below the infinity
def low(+s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(26n, t), +l: Li.Le(b, 253n)) -> {U32.or(Gr.U(Nat.add(Q.times2(23n, b), Fi.Keep(t))), Ro.Sign(s)) == U32{Fi.Done(s, b, t)} : U32}:
  +g = {Li.le([b, Q.halved(23n, Fi.Keep(t))], [Li.Two{Li.E.v{0n}, Li.E.k{253n}}, Li.Two{Li.E.v{1n}, Li.E.k{2n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{255n}, (l, (keep.le(t, h), Unit{})), {==}) : Li.Le(Nat.add(b, Q.halved(23n, Fi.Keep(t))), 255n)}
  %Equal.sym(U32, U32.or(Gr.U(Nat.add(Q.times2(23n, b), Fi.Keep(t))), Ro.Sign(s)), U32{Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t)))}, Ro.float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t)), all.fits(b, t, g))) :
    {_ == U32{Fi.Done(s, b, t)} : U32}
  %Equal.sym(Bool, U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, Fi.Keep(t)))), 255), Nat.is_le(255n, Nat.add(b, Q.halved(23n, Fi.Keep(t)))), ge.is(Nat.add(b, Q.halved(23n, Fi.Keep(t))), g)) :
    {U32{Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t)))} == U32{Bool.pick(Fi.Bits(), _, Fi.Inf(s), Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t))))} : U32}
  Equal.cong(Fi.Bits(), U32, w => U32{w}, Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t))), Bool.pick(Fi.Bits(), Nat.is_le(255n, Nat.add(b, Q.halved(23n, Fi.Keep(t)))), Fi.Inf(s), Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t)))),
    done.if(Nat.is_le(255n, Nat.add(b, Q.halved(23n, Fi.Keep(t)))), s, b, t, h, l, {==}))

def one.more(b: Bool, +a: Nat) -> Li.Le(a, Nat.add(Fi.One(b), a)):
  match b:
    case True{}:
      K.le.succ(a, a, K.le.refl(a))
    case False{}:
      K.le.refl(a)

# from the infinity on
def past(+s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(26n, t), +l: Li.Le(254n, b), +fb: Ne.Fits(31n, b), +g: Dg.Top(25n, t)) -> {U32{Fi.Inf(s)} == U32{Fi.Done(s, b, t)} : U32}:
  +one = {(%g : Li.Le(_, Q.halved(23n, Fi.Keep(t))); Dg.halved.mono(23n, Q.half(Q.half(t)), Fi.Keep(t), one.more(Fi.Up(t), Q.half(Q.half(t))))) : Li.Le(1n, Q.halved(23n, Fi.Keep(t)))}
  %Equal.sym(Bool, U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, Fi.Keep(t)))), 255), True{}, Nu.ge.yes(Nat.add(b, Q.halved(23n, Fi.Keep(t))), 255n,
      Su.fits.sum(b, Q.halved(23n, Fi.Keep(t)), 31n, fb, N.fits.le(31n, Q.halved(23n, Fi.Keep(t)), 2n, keep.le(t, h), {==})), {==},
      Li.le([b, Q.halved(23n, Fi.Keep(t))], [Li.Two{Li.E.k{254n}, Li.E.v{0n}}, Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.k{255n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, (l, (one, Unit{})), {==}))) :
    {U32{Fi.Inf(s)} == U32{Bool.pick(Fi.Bits(), _, Fi.Inf(s), Fi.Float(s, Nat.add(Q.times2(23n, b), Fi.Keep(t))))} : U32}
  {==}

def put.if(c: Bool, +s: Bool, +b: Nat, +f: Nat, +h: Nu.Fits(f), +g: Dg.Top(31n, f), +fb: Ne.Fits(31n, b), +ht: Ne.Fits(26n, Dg.Lose(6n, f)), e: {Nat.is_lt(b, 254n) == c : Bool}) ->
  {U32.or(Me.Pick(Me.Bit(c), Ro.Sum(Gr.U(b), Gr.U(f)), 2139095040), Ro.Sign(s)) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}:
  match c:
    case True{}:
      %Equal.sym(U32, Ro.Sum(Gr.U(b), Gr.U(f)), Gr.U(Nat.add(Q.times2(23n, b), Fi.Keep(Dg.Lose(6n, f)))), Ro.sum(b, f, h)) : {U32.or(_, Ro.Sign(s)) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}
      low(s, b, Dg.Lose(6n, f), ht, K.lt.le(b, 254n, e))
    case False{}:
      %Equal.sym(U32, U32.or(2139095040, Ro.Sign(s)), U32{Fi.Inf(s)}, Ro.inf(s)) : {_ == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}
      past(s, b, Dg.Lose(6n, f), ht, K.lt.not(b, 254n, e), fb, Dg.top.lose(24n, 6n, f, g))

# a number with all digits
def put(+s: Bool, +b: Nat, +f: Nat, +g: Dg.Top(31n, f), +fb: Ne.Fits(31n, b)) -> {U32.or(Ro.Put(Gr.U(b), Gr.U(f)), Ro.Sign(s)) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(b), 254), Nat.is_lt(b, 254n), Nu.lt(b, 254n, Nu.small(31n, b, {==}, fb), {==})) : {U32.or(Me.Pick(Me.Bit(_), Ro.Sum(Gr.U(b), Gr.U(f)), 2139095040), Ro.Sign(s)) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}
  put.if(Nat.is_lt(b, 254n), s, b, f, Dg.fits.of(31n, f, g), g, fb, Dg.fits.of(25n, Dg.Lose(6n, f), Dg.top.lose(24n, 6n, f, g)), {==})
