import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi

import ./round.bend as Ro
import ./put.bend as Pu
import ./rounded.bend as Rd
import ../../../../../Shared/proofs/split.bend as By

# One number, rounded by the definition and by the machine
# ========================================================

# No rounded number is a NaN
# --------------------------

def mask(n: Nat, w: Word(n), +s: Bool) -> {Word.and(Nat.add(n, 1n), Sd.Word.cat(n, 1n, w, WCon{s, WNil{}}), Sd.Word.cat(n, 1n, W.ones(n), WCon{False{}, WNil{}})) == Sd.Word.pad(n, 1n, w) : Word(Nat.add(n, 1n))}:
  match n w:
    case 0n WNil{}:
      W.con2.eq(0n, Bool.and(s, False{}), False{}, w, w, K.and.f(s), {==})
    case 1n++p WCon{+b, +t}:
      W.con2.eq(Nat.add(p, 1n), Bool.and(b, True{}), b, Word.and(Nat.add(p, 1n), Sd.Word.cat(p, 1n, t, WCon{s, WNil{}}), Sd.Word.cat(p, 1n, W.ones(p), WCon{False{}, WNil{}})), Sd.Word.pad(p, 1n, t), K.and.t(b), mask(p, t, s))

def nat.lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({c == LT{} : Cmp}, h)
    case GT{}:
      K.ff({c == LT{} : Cmp}, h)

def Number(w: Word(32n)) -> Data:
  {F32.Float32.canon(w) == w : Word(32n)}

def number(+s: Bool, +m: Nat, +h: L.Le(1n+Q.halved(23n, m), 255n)) -> Number(Fi.Float(s, m)):
  %Equal.sym(Bool, U32.is_lt(U32.and(U32{Fi.Float(s, m)}, 2147483647), 2139095041), True{}, (%Equal.sym(Word(32n), Word.and(32n, Fi.Float(s, m), Sd.Word.cat(31n, 1n, W.ones(31n), WCon{False{}, WNil{}})), Sd.Word.pad(31n, 1n, N.from(31n, m)), mask(31n, N.from(31n, m), s)) : {U32.is_lt(U32{_}, 2139095041) == True{} : Bool}; %Equal.sym(Word(32n), Sd.Word.pad(31n, 1n, N.from(31n, m)), N.from(32n, m), N.pad(m, 31n, 1n, Dg.fits.halved(23n, 8n, m, N.fits.le(8n, Q.halved(23n, m), 255n, L.le([Q.halved(23n, m)], [L.F{L.P{L.C{1n}, L.V{0n}}, L.C{255n}}], L.V{0n}, L.C{255n}, (h, {==})), {==})))) : {U32.is_lt(U32{_}, 2139095041) == True{} : Bool}; (%Fi.join(23n, 9n, m, 0n) : {U32.is_lt(U32{_}, 2139095041) == True{} : Bool}; %Equal.sym(Cmp, Word.cmp(32n, W.cat(23n, 9n, N.from(23n, m), N.from(9n, Q.halved(23n, m))), W.cat(23n, 9n, N.from(23n, 1n), N.from(9n, 255n))), W.seq(Word.cmp(9n, N.from(9n, Q.halved(23n, m)), N.from(9n, 255n)), Word.cmp(23n, N.from(23n, m), N.from(23n, 1n))), W.cmp.cat(23n, 9n, N.from(23n, m), N.from(23n, 1n), N.from(9n, Q.halved(23n, m)), N.from(9n, 255n))) : {Cmp.is_lt(_) == True{} : Bool}; (%Equal.sym(Cmp, Word.cmp(9n, N.from(9n, Q.halved(23n, m)), N.from(9n, 255n)), LT{}, Equal.trans(Cmp, Word.cmp(9n, N.from(9n, Q.halved(23n, m)), N.from(9n, 255n)), Nat.cmp(Q.halved(23n, m), 255n), LT{}, Q.cmp(9n, Q.halved(23n, m), 255n, N.fits.le(9n, Q.halved(23n, m), 255n, K.le.trans(Q.halved(23n, m), 1n+Q.halved(23n, m), 255n, K.le.succ(Q.halved(23n, m), Q.halved(23n, m), K.le.refl(Q.halved(23n, m))), h), {==}), {==}), nat.lt(Nat.cmp(Q.halved(23n, m), 255n), K.le.lt(Q.halved(23n, m), 255n, h)))) : {Cmp.is_lt(W.seq(_, Word.cmp(23n, N.from(23n, m), N.from(23n, 1n)))) == True{} : Bool}; {==})) : {U32.is_lt(U32.and(U32{Fi.Float(s, m)}, 2147483647), 2139095041) == True{} : Bool})) : {F32.Float32.canon.if(Fi.Float(s, m), _) == Fi.Float(s, m) : Word(32n)}
  {==}

def number.if(c: Bool, +s: Bool, +m: Nat, +y: Nat, +e: Dg.Eq(Q.halved(23n, m), y), +fy: Nu.Fits(y), g: {U32.is_ge(Gr.U(y), 255) == c : Bool}) -> Number(Bool.pick(Fi.Bits(), c, Fi.Inf(s), Fi.Float(s, m))):
  match c:
    case True{}:
      By.bool(s, s2 => Number(Fi.Inf(s2)), {==}, {==})
    case False{}:
      number(s, m,
        (%Equal.sym(Nat, Q.halved(23n, m), y, e) : L.Le(1n+_, 255n);
         Dv.le.less(254n, y, (%Dv.ge.le(y, 255n) : {_ == c : Bool}; %Nu.ge(y, 255n, fy, {==}) : {_ == c : Bool}; g : {Nat.is_le(255n, y) == c : Bool})) : L.Le(1n+Q.halved(23n, m), 255n)))

def number.done(+s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(26n, t), +fb: Ne.Fits(31n, b)) -> Number(Fi.Done(s, b, t)):
  number.if(U32.is_ge(Gr.U(Nat.add(b, Q.halved(23n, Fi.Keep(t)))), 255), s, Nat.add(Q.times2(23n, b), Fi.Keep(t)), Nat.add(b, Q.halved(23n, Fi.Keep(t))), Dg.halved.sum(23n, b, Fi.Keep(t)),
    Su.fits.sum(b, Q.halved(23n, Fi.Keep(t)), 31n, fb, N.fits.le(31n, Q.halved(23n, Fi.Keep(t)), 2n, Pu.keep.le(t, h), {==})), {==})

# The 26 digits of a number
# -------------------------

def Digits(+k: Nat, +g: Nat) -> Nat:
  Dg.Lose(k, Q.times2(25n, g))

def digits.top(+k: Nat, +g: Nat, +h: Dg.Top(k, g)) -> Dg.Top(25n, Digits(k, g)):
  Dg.top.lose(24n, k, Q.times2(25n, g), (%K.add.comm(k, 25n) : Dg.Top(_, Q.times2(25n, g)); Dg.top.times2(k, 25n, g, h)))

# The definition
# --------------

def Out(+w: Nat, c: Fl.Float.Class<w>) -> U32:
  U32{F32.Float32.out(Fl.Float.Class.round(23n, 8n, w, c))}

def Num(+v: Nat, +s: Bool, +g: Nat, +q: U32) -> Fl.Float.Class<1n+v>:
  Fl.Float.Class.num{Fl.Float.Real{s, N.from(1n+v, g), q}}

def out.num(+v: Nat, +s: Bool, +g: Nat, +q: U32, +k: Nat, +x: Nat, +h: Dg.Top(k, g), +f: Ne.Fits(1n+v, g), +l: L.Le(k, v), +fx: Ne.Fits(31n, x), +e: {U32.add(q, Gr.U(k)) == Gr.U(x) : U32}) ->
  {Out(1n+v, Num(v, s, g, q)) == U32{Ne.Near(s, k, g, q)} : U32}:
  %Equal.sym(Word(32n), Fl.Float.round(23n, 8n, 1n+v, Fl.Float.Real{s, N.from(1n+v, g), q}), Ne.Near(s, k, g, q), Ne.round(v, s, g, q, k, h, f, l)) : {U32{F32.Float32.canon(_)} == U32{Ne.Near(s, k, g, q)} : U32}
  Equal.cong(Word(32n), U32, v2 => U32{v2}, F32.Float32.canon(Ne.Near(s, k, g, q)), Ne.Near(s, k, g, q), (+c = {U32.to_nat(65410) : Nat}; +l3 = {Rd.c.fits(c, {==}) : Ne.Fits(31n, c)}; +i = {Rd.is.c(c, {==}) : {65410 == Gr.U(c) : U32}}; %Equal.sym(Fi.Bits(), Ne.Near(s, k, g, q), Fi.Final(s, Digits(k, g), Gr.U(x), U32.max(Gr.U(x), 65410)), Fi.final.x(s, Digits(k, g), x, U32.sub(U32.add(q, Gr.U(k)), 25), (%e : {U32.add(U32.sub(U32.add(q, Gr.U(k)), 25), 25) == _ : U32}; Gr.eq([k], [q], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{L.V{0n}}}, Gr.G.k{25}}, Gr.G.k{25}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{L.V{0n}}}, {==}) : {U32.add(U32.sub(U32.add(q, Gr.U(k)), 25), 25) == Gr.U(x) : U32}))) : Number(_); By.bool.of(Nat.is_lt(x, c), o => Number(Fi.Final(s, Digits(k, g), Gr.U(x), U32.max(Gr.U(x), 65410))), +z => (+l2 = {K.lt.le(x, c, z) : L.Le(1n+x, c)}; +e2 = {Rd.sum.is(x, Nat.sub(c, x), c, K.le.sub(x, c, K.lt.weak(x, c, z))) : {Nat.add(Nat.sub(c, x), x) == c : Nat}}; %Equal.sym(Fi.Bits(), Fi.Final(s, Digits(k, g), Gr.U(x), U32.max(Gr.U(x), 65410)), Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(Nat.sub(c, x), 26n), Nat.sub(c, x), 26n), Digits(k, g))), Fi.less(s, Digits(k, g), x, Nat.sub(c, x), c, Dg.fits.of(25n, Digits(k, g), digits.top(k, g, h)), i, Nu.small(31n, c, {==}, l3), e2, L.le([Nat.sub(c, x), x, c], [L.F{L.P{L.C{1n}, L.V{1n}}, L.V{2n}}, L.F{L.V{2n}, L.P{L.V{0n}, L.V{1n}}}], L.C{1n}, L.V{0n}, (l2, (L.eq.le(L.Ev(L.V{2n}, [Nat.sub(c, x), x, c]), L.Ev(L.P{L.V{0n}, L.V{1n}}, [Nat.sub(c, x), x, c]), L.flip(L.P{L.V{0n}, L.V{1n}}, L.V{2n}, [Nat.sub(c, x), x, c], e2)), {==}))))) : Number(_); number.done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(Nat.sub(c, x), 26n), Nat.sub(c, x), 26n), Digits(k, g)), Ne.lose.fits(Bool.pick(Nat, Nat.is_lt(Nat.sub(c, x), 26n), Nat.sub(c, x), 26n), 25n, Digits(k, g), Dg.fits.of(25n, Digits(k, g), digits.top(k, g, h))), {==})), +z => (+e2 = {Rd.sum.is(c, Nat.sub(x, c), x, K.le.sub(c, x, K.lt.not(x, c, z))) : {Nat.add(Nat.sub(x, c), c) == x : Nat}}; +fs = {(%Equal.sym(Nat, Nat.add(Nat.sub(x, c), c), x, e2) : Ne.Fits(31n, _); fx) : Ne.Fits(31n, Nat.add(Nat.sub(x, c), c))}; %e2 : Number(Fi.Final(s, Digits(k, g), Gr.U(_), U32.max(Gr.U(_), 65410))); %Equal.sym(Fi.Bits(), Fi.Final(s, Digits(k, g), Gr.U(Nat.add(Nat.sub(x, c), c)), U32.max(Gr.U(Nat.add(Nat.sub(x, c), c)), 65410)), Fi.Done(s, Nat.sub(x, c), Digits(k, g)), Fi.normal(s, Digits(k, g), Nat.sub(x, c), c, Dg.fits.of(25n, Digits(k, g), digits.top(k, g, h)), i, Nu.small(31n, Nat.add(Nat.sub(x, c), c), {==}, fs))) : Number(_); number.done(s, Nat.sub(x, c), Digits(k, g), Dg.fits.of(25n, Digits(k, g), digits.top(k, g, h)), N.fits.add(31n, Nat.sub(x, c), c, fs))))))

def sign.zero(s: Bool) -> {U32{F32.Float32.canon(Fl.Float.zero(23n, 8n, s))} == Ro.Sign(s) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

# the zero, and a number 0, of the sign s
def out.zero(+w: Nat, +s: Bool) -> {Out(w, Fl.Float.Class.zero{s}) == Ro.Sign(s) : U32}:
  sign.zero(s)

def out.none(+v: Nat, +s: Bool, +q: U32) -> {Out(1n+v, Num(v, s, 0n, q)) == Ro.Sign(s) : U32}:
  %Equal.sym(Bool, Sd.Word.is_zero(1n+v, Word.zero(1n+v)), True{}, (%Equal.sym(Cmp, Word.cmp(1n+v, Word.zero(1n+v), Word.zero(1n+v)), EQ{}, W.cmp.same(1n+v, Word.zero(1n+v))) : {Cmp.is_eq(_) == True{} : Bool}; {==})) :
    {U32{F32.Float32.canon(Fl.Float.round.if(23n, 8n, _, Fl.Float.zero(23n, 8n, s), u =>
        Fl.Float.round.wide(23n, 8n, 1n+v,
          Fl.Float.normalize(Nat.add(1n+v, 26n), Nat.add(1n+v, 26n), s,
            Sd.Word.resize(1n+v, Nat.add(1n+v, 26n), Word.zero(1n+v)), q))))} == Ro.Sign(s) : U32}
  sign.zero(s)

def out.inf(+w: Nat, s: Bool) -> {Out(w, Fl.Float.Class.inf{s}) == U32.or(2139095040, Ro.Sign(s)) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

# FACT: the machine rounds the digits m with the exponent fe as the definition does the digits g with q
def meet(+v: Nat, +s: Bool, +g: Nat, +q: U32, +k: Nat, +x: Nat, +m: Nat, +fe: U32, +j: Nat, +h: Dg.Top(k, g), +f: Ne.Fits(1n+v, g), +l: L.Le(k, v), +fx: Ne.Fits(31n, x), +e: {U32.add(q, Gr.U(k)) == Gr.U(x) : U32},
    +hm: Dg.Top(j, m), +lm: L.Le(j, 31n), +em: {U32.add(U32.add(fe, 65378), Gr.U(j)) == Gr.U(x) : U32}, +d: Dg.Eq(Digits(k, g), Digits(j, m))) ->
  {Ro.Round(Ro.Sign(s), fe, Gr.U(m)) == Out(1n+v, Num(v, s, g, q)) : U32}:
  %Equal.sym(U32, Out(1n+v, Num(v, s, g, q)), U32{Ne.Near(s, k, g, q)}, out.num(v, s, g, q, k, x, h, f, l, fx, e)) : {Ro.Round(Ro.Sign(s), fe, Gr.U(m)) == _ : U32}
  %Equal.sym(Ne.Bits(), Ne.Near(s, k, g, q), Ne.Near(s, j, m, U32.add(fe, 65378)), (%d : {Ne.Near(s, k, g, q) == Fl.Float.round.final(23n, 8n, s, N.from(26n, _), U32.sub(U32.add(U32.add(fe, 65378), Gr.U(j)), 25)) : Ne.Bits()}; %Equal.trans(U32, U32.add(q, Gr.U(k)), Gr.U(x), U32.add(U32.add(fe, 65378), Gr.U(j)), e, Equal.sym(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), Gr.U(x), em)) : {Ne.Near(s, k, g, q) == Fl.Float.round.final(23n, 8n, s, N.from(26n, Digits(k, g)), U32.sub(_, 25)) : Ne.Bits()}; {==})) : {Ro.Round(Ro.Sign(s), fe, Gr.U(m)) == U32{_} : U32}
  %(Gr.eq([], [fe], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.k{65378}}, Gr.G.k{65378}}, Gr.G.v{0n}, {==})) : {Ro.Round(Ro.Sign(s), _, Gr.U(m)) == U32{Ne.Near(s, j, m, U32.add(fe, 65378))} : U32}
  Rd.round(s, U32.add(fe, 65378), m, j, x, hm, lm, fx, em)
