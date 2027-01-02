import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../Shader/proofs/meaning.bend as Me
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi

import ../../../../../Shared/proofs/nat.bend as Na
import ./round.bend as Ro
import ../../../../../Shared/proofs/split.bend as By
import ../../../../../Shared/proofs/digits.bend as Dg1
import ../../../../../Shared/proofs/double.bend as Dou

# The bits of the rounded number
# ==============================
#
# The machine adds the exponent and the digits that stay, and takes the infinity when the exponent is
# too big before it does so. This gives what Done of finish.bend says.

# The digits and the exponent in one number
# -----------------------------------------

def fits.one(n: Nat, +h: Ne.Fits(1n, n)) -> L.Le(n, 1n):
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n++m:
      K.ff(L.Le(2n+m, 1n), (%{\{WCon: \{False: \{WNil: {==}; \{}}; \{True: \{WNil: {==}; \{}}; \{}}}; \{}} : @w2: Word(1n) -> K.No(Nat.is_eq(N.to(1n, w2), 2n+m))}(N.from(1n, 2n+m)) : K.Yes(_); h : K.Yes(False{})))

# one more than a number of 1 + n digits has the digit n + 1 only when the others are 0
def carry(n: Nat, +a: Nat, +f: Ne.Fits(1n+n, a), +h: Dg.Eq(Q.halved(n, 1n+a), 2n)) -> {N.from(n, 1n+a) == Word.zero(n) : Word(n)}:
  match n:
    case 0n:
      Equal.sym(Word(0n), WNil{}, N.from(0n, 1n+a), Equal.sym(Word.Nil, N.from(0n, 1n+a), WNil{}, Dg1.nil(N.from(0n, 1n+a))))
    case 1n++p:
      By.bool(Q.odd(a), b => @+e: Dg.Eq(Q.bit(b, Q.half(a)), a) -> {N.from(1n+p, 1n+a) == Word.zero(1n+p) : Word(1n+p)}, +e => (%e : {N.from(1n+p, 1n+_) == Word.zero(1n+p) : Word(1n+p)}; %Equal.sym(Word(1n+p), N.from(1n+p, Q.bit(False{}, 1n+Q.half(a))), WCon{False{}, N.from(p, 1n+Q.half(a))}, Q.from.bit(False{}, 1n+Q.half(a), p)) : {_ == Word.zero(1n+p) : Word(1n+p)}; W.con.eq(p, False{}, N.from(p, 1n+Q.half(a)), Word.zero(p), carry(p, Q.half(a), Q.fits.half(a, 1n+p, f), (%Dou.half.double(Q.half(a)) : Dg.Eq(Q.halved(p, 1n+_), 2n); %Equal.sym(Nat, 1n+Nat.double(Q.half(a)), a, e) : Dg.Eq(Q.halved(p, Q.half(1n+_)), 2n); h : Dg.Eq(Q.halved(p, 1n+Q.half(a)), 2n))))), e => K.ff({N.from(1n+p, 1n+a) == Word.zero(1n+p) : Word(1n+p)}, (%{(%Q.bit.half(True{}, Q.half(a)) : Dg.Eq(Q.halved(p, _), 2n); %Equal.sym(Nat, Nat.double(Q.half(a)), a, e) : Dg.Eq(Q.halved(p, Q.half(1n+_)), 2n); h) : Dg.Eq(Q.halved(p, Q.half(a)), 2n)} : L.Le(_, 1n); fits.one(Q.halved(p, Q.half(a)), Dg.halved.fits(p, 1n, Q.half(a), (%K.add.comm(1n, p) : Ne.Fits(_, Q.half(a)); Q.fits.half(a, 1n+p, f) : Ne.Fits(Nat.add(p, 1n), Q.half(a))))) : L.Le(2n, 1n))))(Q.halves(a))

# The infinity
# ------------

def le.not(+a: Nat, +b: Nat, -G: Type, +h: L.Le(1n+b, a), g: L.Le(a, b)) -> G:
  K.ff(G, (%Na.succ.not(b) : K.Yes(_); K.le.trans(1n+b, a, b, h, g) : K.Yes(False{})))

# the 24 digits have at most the digit 1 more
def keep.le(+t: Nat, h: Ne.Fits(26n, t)) -> L.Le(Q.halved(23n, Fi.Keep(t)), 2n):
  K.le.trans(Q.halved(23n, Fi.Keep(t)), 1n+Q.halved(25n, t), 2n, By.bool(Fi.Up(t), b => L.Le(Q.halved(23n, Nat.add(Dv.one(b), Q.half(Q.half(t)))), 1n+Q.halved(23n, Q.half(Q.half(t)))), Dg.halved.next(23n, Q.half(Q.half(t))), K.le.succ(Q.halved(23n, Q.half(Q.half(t))), Q.halved(23n, Q.half(Q.half(t))), K.le.refl(Q.halved(23n, Q.half(Q.half(t)))))), fits.one(Q.halved(25n, t), Dg.halved.fits(25n, 1n, t, h)))

def keep.zero.if(b: Bool, +k: Nat, +f: Ne.Fits(24n, k), h: Dg.Eq(Q.halved(23n, Nat.add(Dv.one(b), k)), 2n)) -> {N.from(23n, Nat.add(Dv.one(b), k)) == Word.zero(23n) : Word(23n)}:
  match b:
    case True{}:
      carry(23n, k, f, h)
    case False{}:
      le.not(2n, 1n, {N.from(23n, k) == Word.zero(23n) : Word(23n)}, {==}, (%h : L.Le(_, 1n); fits.one(Q.halved(23n, k), Dg.halved.fits(23n, 1n, k, f)) : L.Le(2n, 1n)))

# below the infinity
def low(+s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(26n, t), +l: L.Le(b, 253n)) -> {U32.or(Gr.U(Fi.add.Keep(b, t)), Ro.Sign(s)) == U32{Fi.Done(s, b, t)} : U32}:
  -t1 = Fi.Float(s, Fi.add.Keep(b, t))
  +g = {L.le([b, Q.halved(23n, Fi.Keep(t))], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{2n}}], L.P{L.V{0n}, L.V{1n}}, L.C{255n}, (l, (keep.le(t, h), {==}))) : L.Le(Fi.add.Keep2(b, t), 255n)}
  %Equal.sym(U32, U32.or(Gr.U(Fi.add.Keep(b, t)), Ro.Sign(s)), U32{t1}, (%N.pad(Fi.add.Keep(b, t), 31n, 1n, Dg.fits.halved(23n, 8n, Fi.add.Keep(b, t), (%Equal.sym(Nat, Q.halved(23n, Fi.add.Keep(b, t)), Fi.add.Keep2(b, t), Dg.halved.sum(23n, b, Fi.Keep(t))) : Ne.Fits(8n, _); N.fits.le(8n, Fi.add.Keep2(b, t), 255n, g, {==}) : Ne.Fits(8n, Q.halved(23n, Fi.add.Keep(b, t)))))) : {U32.or(U32{_}, Ro.Sign(s)) == U32{Fi.Float(s, Fi.add.Keep(b, t))} : U32}; %Ro.or.cat(31n, s, N.from(31n, Fi.add.Keep(b, t))) : {U32{Word.or(32n, Sd.Word.pad(31n, 1n, N.from(31n, Fi.add.Keep(b, t))), Sd.Word.cat(31n, 1n, Word.zero(31n), WCon{s, WNil{}}))} == U32{_} : U32}; {==})) :
    {_ == U32{Fi.Done(s, b, t)} : U32}
  %Equal.sym(Bool, U32.is_ge(Gr.U(Fi.add.Keep2(b, t)), 255), Nat.is_le(255n, Fi.add.Keep2(b, t)), (%Dv.ge.le(Fi.add.Keep2(b, t), 255n) : {U32.is_ge(Gr.U(Fi.add.Keep2(b, t)), 255) == _ : Bool}; Nu.ge(Fi.add.Keep2(b, t), 255n, N.fits.le(32n, Fi.add.Keep2(b, t), 255n, g, {==}), {==}))) :
    {U32{t1} == U32{Bool.pick(Fi.Bits(), _, Fi.Inf(s), t1)} : U32}
  %By.bool.of(Nat.is_le(255n, Fi.add.Keep2(b, t)), c => {t1 == Bool.pick(Fi.Bits(), c, Fi.Inf(s), t1) : Fi.Bits()}, +e => Equal.sym(Fi.Bits(), Fi.Inf(s), t1, (+n = keep.le(t, h); %Fi.join(23n, 8n, Fi.Keep(t), b) : {Fi.Inf(s) == Sd.Word.cat(31n, 1n, _, WCon{s, WNil{}}) : Fi.Bits()}; %Equal.sym(Word(23n), N.from(23n, Fi.Keep(t)), Word.zero(23n), keep.zero.if(Fi.Up(t), Q.half(Q.half(t)), Q.fits.half(Q.half(t), 24n, Q.fits.half(t, 25n, h)), L.le.eq(Q.halved(23n, Fi.Keep(t)), 2n, n, L.le([Q.halved(23n, Fi.Keep(t)), b], [L.F{L.V{1n}, L.C{253n}}, L.F{L.C{255n}, L.P{L.V{1n}, L.V{0n}}}], L.C{2n}, L.V{0n}, (l, (e, {==})))))) : {Fi.Inf(s) == Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, _, N.from(8n, Fi.add.Keep2(b, t))), WCon{s, WNil{}}) : Fi.Bits()}; %(L.le.eq(255n, Fi.add.Keep2(b, t), e, L.le([b, Q.halved(23n, Fi.Keep(t))], [L.F{L.V{0n}, L.C{253n}}, L.F{L.V{1n}, L.C{2n}}], L.P{L.V{0n}, L.V{1n}}, L.C{255n}, (l, (n, {==}))))) : {Fi.Inf(s) == Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), N.from(8n, _)), WCon{s, WNil{}}) : Fi.Bits()}; By.bool(s, s2 => {Fi.Inf(s2) == Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), N.from(8n, 255n)), WCon{s2, WNil{}}) : Fi.Bits()}, {==}, {==}))), e => {==}) : {U32{t1} == U32{_} : U32}
  {==}

# a number with all digits
def put(+s: Bool, +b: Nat, +f: Nat, +g: Dg.Top(31n, f), +fb: Ne.Fits(31n, b)) -> {U32.or(Ro.Put(Gr.U(b), Gr.U(f)), Ro.Sign(s)) == U32{Fi.Done(s, b, Dg.Lose(6n, f))} : U32}:
  +t5 = K.le.refl(Q.half(Q.half(Dg.Lose(6n, f))))
  -t4 = Ro.Sum(Gr.U(b), Gr.U(f))
  -t3 = Nat.add(Q.times2(23n, b), Fi.Keep(Dg.Lose(6n, f)))
  +t2 = Dg.fits.of(25n, Dg.Lose(6n, f), Dg.top.lose(24n, 6n, f, g))
  -t1 = Fi.Done(s, b, Dg.Lose(6n, f))
  %Equal.sym(Bool, U32.is_lt(Gr.U(b), 254), Nat.is_lt(b, 254n), Nu.lt(b, 254n, Nu.small(31n, b, {==}, fb), {==})) : {U32.or(Me.Pick(Me.Bit(_), t4, 2139095040), Ro.Sign(s)) == U32{t1} : U32}
  By.bool.of(Nat.is_lt(b, 254n), c => {U32.or(Me.Pick(Me.Bit(c), t4, 2139095040), Ro.Sign(s)) == U32{t1} : U32}, e => (%Equal.sym(U32, t4, Gr.U(t3), Ro.sum(b, f, Dg.fits.of(31n, f, g))) : {U32.or(_, Ro.Sign(s)) == U32{t1} : U32}; low(s, b, Dg.Lose(6n, f), t2, K.lt.le(b, 254n, e))), e => (%Equal.sym(U32, U32.or(2139095040, Ro.Sign(s)), U32{Fi.Inf(s)}, Ro.inf(s)) : {_ == U32{t1} : U32}; (+one = {(%Dg.top.lose(24n, 6n, f, g) : L.Le(_, Q.halved(23n, Fi.Keep(Dg.Lose(6n, f)))); Dg.halved.mono(23n, Q.half(Q.half(Dg.Lose(6n, f))), Fi.Keep(Dg.Lose(6n, f)), By.bool(Fi.Up(Dg.Lose(6n, f)), b2 => L.Le(Q.half(Q.half(Dg.Lose(6n, f))), Nat.add(Dv.one(b2), Q.half(Q.half(Dg.Lose(6n, f))))), K.le.succ(Q.half(Q.half(Dg.Lose(6n, f))), Q.half(Q.half(Dg.Lose(6n, f))), t5), t5))) : L.Le(1n, Q.halved(23n, Fi.Keep(Dg.Lose(6n, f))))}; %Equal.sym(Bool, U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, Fi.Keep(Dg.Lose(6n, f))))), 255), True{}, Nu.ge.yes(Nat.add(b, Q.halved(23n, Fi.Keep(Dg.Lose(6n, f)))), 255n, Su.fits.sum(b, Q.halved(23n, Fi.Keep(Dg.Lose(6n, f))), 31n, fb, N.fits.le(31n, Q.halved(23n, Fi.Keep(Dg.Lose(6n, f))), 2n, keep.le(Dg.Lose(6n, f), t2), {==})), {==}, L.le([b, Q.halved(23n, Fi.Keep(Dg.Lose(6n, f)))], [L.F{L.C{254n}, L.V{0n}}, L.F{L.C{1n}, L.V{1n}}], L.C{255n}, L.P{L.V{0n}, L.V{1n}}, (K.lt.not(b, 254n, e), (one, {==}))))) : {U32{Fi.Inf(s)} == U32{Bool.pick(Fi.Bits(), _, Fi.Inf(s), Fi.Float(s, t3))} : U32}; {==})))
