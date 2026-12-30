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
import ../../../../../Shared/proofs/nums.bend as Nms

# One number, rounded by the definition and by the machine
# ========================================================

# No rounded number is a NaN
# --------------------------

def mask(n: Nat, w: Word(n), +s: Bool) -> {Word.and(Nat.add(n, 1n), Sd.Word.cat(n, 1n, w, WCon{s, WNil{}}), Sd.Word.cat(n, 1n, W.ones(n), WCon{False{}, WNil{}})) == Sd.Word.pad(n, 1n, w) : Word(Nat.add(n, 1n))}:
  match n w:
    case 0n WNil{}:
      W.con2.eq(0n, Bool.and(s, False{}), False{}, WNil{}, WNil{}, K.and.f(s), {==})
    case 1n++p WCon{+b, +t}:
      W.con2.eq(Nat.add(p, 1n), Bool.and(b, True{}), b, Word.and(Nat.add(p, 1n), Sd.Word.cat(p, 1n, t, WCon{s, WNil{}}), Sd.Word.cat(p, 1n, W.ones(p), WCon{False{}, WNil{}})), Sd.Word.pad(p, 1n, t), K.and.t(b), mask(p, t, s))

def seq.lt(a: Cmp, -b: Cmp, h: {a == LT{} : Cmp}) -> {Cmp.is_lt(W.seq(a, b)) == True{} : Bool}:
  %Equal.sym(Cmp, a, LT{}, h) : {Cmp.is_lt(W.seq(_, b)) == True{} : Bool}
  {==}

def nat.lt(c: Cmp, h: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      K.ff({EQ{} == LT{} : Cmp}, h)
    case GT{}:
      K.ff({GT{} == LT{} : Cmp}, h)

# below the infinity
def under(+m: Nat, +h: Li.Le(1n+Q.halved(Nms.n23(), m), Nms.n255())) -> {U32.is_lt(Gr.U(m), 2139095041) == True{} : Bool}:
  %Fi.join(Nms.n23(), 9n, m, 0n) : {U32.is_lt(U32{_}, 2139095041) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(Nms.n32(), W.cat(Nms.n23(), 9n, N.from(Nms.n23(), m), N.from(9n, Q.halved(Nms.n23(), m))), W.cat(Nms.n23(), 9n, N.from(Nms.n23(), 1n), N.from(9n, Nms.n255()))), W.seq(Word.cmp(9n, N.from(9n, Q.halved(Nms.n23(), m)), N.from(9n, Nms.n255())), Word.cmp(Nms.n23(), N.from(Nms.n23(), m), N.from(Nms.n23(), 1n))),
      W.cmp.cat(Nms.n23(), 9n, N.from(Nms.n23(), m), N.from(Nms.n23(), 1n), N.from(9n, Q.halved(Nms.n23(), m)), N.from(9n, Nms.n255()))) :
    {Cmp.is_lt(_) == True{} : Bool}
  seq.lt(Word.cmp(9n, N.from(9n, Q.halved(Nms.n23(), m)), N.from(9n, Nms.n255())), Word.cmp(Nms.n23(), N.from(Nms.n23(), m), N.from(Nms.n23(), 1n)),
    Equal.trans(Cmp, Word.cmp(9n, N.from(9n, Q.halved(Nms.n23(), m)), N.from(9n, Nms.n255())), Nat.cmp(Q.halved(Nms.n23(), m), Nms.n255()), LT{},
      Q.cmp(9n, Q.halved(Nms.n23(), m), Nms.n255(), N.fits.le(9n, Q.halved(Nms.n23(), m), Nms.n255(), K.le.trans(Q.halved(Nms.n23(), m), 1n+Q.halved(Nms.n23(), m), Nms.n255(), K.le.succ(Q.halved(Nms.n23(), m), Q.halved(Nms.n23(), m), K.le.refl(Q.halved(Nms.n23(), m))), h), {==}), {==}),
      nat.lt(Nat.cmp(Q.halved(Nms.n23(), m), Nms.n255()), K.le.lt(Q.halved(Nms.n23(), m), Nms.n255(), h))))

def Number(w: Word(Nms.n32())) -> Data:
  {F32.Float32.canon(w) == w : Word(Nms.n32())}

def number.of(+w: Word(Nms.n32()), h: {U32.is_lt(U32.and(U32{w}, 2147483647), 2139095041) == True{} : Bool}) -> Number(w):
  %Equal.sym(Bool, U32.is_lt(U32.and(U32{w}, 2147483647), 2139095041), True{}, h) : {F32.Float32.canon.if(w, _) == w : Word(Nms.n32())}
  {==}

def number(+s: Bool, +m: Nat, +h: Li.Le(1n+Q.halved(Nms.n23(), m), Nms.n255())) -> Number(Fi.Float(s, m)):
  number.of(Fi.Float(s, m),
    (%Equal.sym(Word(Nms.n32()), Word.and(Nms.n32(), Fi.Float(s, m), Sd.Word.cat(Nms.n31(), 1n, W.ones(Nms.n31()), WCon{False{}, WNil{}})), Sd.Word.pad(Nms.n31(), 1n, N.from(Nms.n31(), m)), mask(Nms.n31(), N.from(Nms.n31(), m), s)) : {U32.is_lt(U32{_}, 2139095041) == True{} : Bool};
     %Equal.sym(Word(Nms.n32()), Sd.Word.pad(Nms.n31(), 1n, N.from(Nms.n31(), m)), N.from(Nms.n32(), m), N.pad(m, Nms.n31(), 1n, Dg.fits.halved(Nms.n23(), 8n, m, N.fits.le(8n, Q.halved(Nms.n23(), m), Nms.n255(), Li.le([Q.halved(Nms.n23(), m)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n255()}}], Li.E.v{0n}, Li.E.k{Nms.n255()}, (h, Unit{}), {==}), {==})))) : {U32.is_lt(U32{_}, 2139095041) == True{} : Bool};
     under(m, h) : {U32.is_lt(U32.and(U32{Fi.Float(s, m)}, 2147483647), 2139095041) == True{} : Bool}))

def number.inf(s: Bool) -> Number(Fi.Inf(s)):
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def number.if(c: Bool, +s: Bool, +m: Nat, +y: Nat, +e: Dg.Eq(Q.halved(Nms.n23(), m), y), +fy: Nu.Fits(y), g: {U32.is_ge(Gr.U(y), 255) == c : Bool}) -> Number(Bool.pick(Fi.Bits(), c, Fi.Inf(s), Fi.Float(s, m))):
  match c:
    case True{}:
      number.inf(s)
    case False{}:
      number(s, m,
        (%Equal.sym(Nat, Q.halved(Nms.n23(), m), y, e) : Li.Le(1n+_, Nms.n255());
         Dv.le.less(Nms.n254(), y, (%Dv.ge.le(y, Nms.n255()) : {_ == False{} : Bool}; %Nu.ge(y, Nms.n255(), fy, {==}) : {_ == False{} : Bool}; g : {Nat.is_le(Nms.n255(), y) == False{} : Bool})) : Li.Le(1n+Q.halved(Nms.n23(), m), Nms.n255())))

def number.done(+s: Bool, +b: Nat, +t: Nat, +h: Ne.Fits(Nms.n26(), t), +fb: Ne.Fits(Nms.n31(), b)) -> Number(Fi.Done(s, b, t)):
  number.if(U32.is_ge(Gr.U(Nat.add(b, Q.halved(Nms.n23(), Fi.Keep(t)))), 255), s, Nat.add(Q.times2(Nms.n23(), b), Fi.Keep(t)), Nat.add(b, Q.halved(Nms.n23(), Fi.Keep(t))), Dg.halved.sum(Nms.n23(), b, Fi.Keep(t)),
    Su.fits.sum(b, Q.halved(Nms.n23(), Fi.Keep(t)), Nms.n31(), fb, N.fits.le(Nms.n31(), Q.halved(Nms.n23(), Fi.Keep(t)), 2n, Pu.keep.le(t, h), {==})), {==})

def number.of.if(o: Bool, +s: Bool, +t: Nat, +x: Nat, +c: Nat, +fx: Ne.Fits(Nms.n31(), x), +fc: Ne.Fits(Nms.n31(), c), +hc: {65410 == Gr.U(c) : U32}, +ht: Ne.Fits(Nms.n26(), t), +z: {Nat.is_lt(x, c) == o : Bool}) -> Number(Fi.Final(s, t, Gr.U(x), U32.max(Gr.U(x), 65410))):
  match o:
    case False{}:
      +e = {Rd.sum.is(c, Nat.sub(x, c), x, K.le.sub(c, x, K.lt.not(x, c, z))) : {Nat.add(Nat.sub(x, c), c) == x : Nat}}
      +fs = {(%Equal.sym(Nat, Nat.add(Nat.sub(x, c), c), x, e) : Ne.Fits(Nms.n31(), _); fx) : Ne.Fits(Nms.n31(), Nat.add(Nat.sub(x, c), c))}
      %e : Number(Fi.Final(s, t, Gr.U(_), U32.max(Gr.U(_), 65410)))
      %Equal.sym(Fi.Bits(), Fi.Final(s, t, Gr.U(Nat.add(Nat.sub(x, c), c)), U32.max(Gr.U(Nat.add(Nat.sub(x, c), c)), 65410)), Fi.Done(s, Nat.sub(x, c), t), Fi.normal(s, t, Nat.sub(x, c), c, ht, hc, Nu.small(Nms.n31(), Nat.add(Nat.sub(x, c), c), {==}, fs))) : Number(_)
      number.done(s, Nat.sub(x, c), t, ht, N.fits.add(Nms.n31(), Nat.sub(x, c), c, fs))
    case True{}:
      +l = {K.lt.le(x, c, z) : Li.Le(1n+x, c)}
      +e = {Rd.sum.is(x, Nat.sub(c, x), c, K.le.sub(x, c, K.lt.weak(x, c, z))) : {Nat.add(Nat.sub(c, x), x) == c : Nat}}
      %Equal.sym(Fi.Bits(), Fi.Final(s, t, Gr.U(x), U32.max(Gr.U(x), 65410)), Fi.Done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(Nat.sub(c, x), Nms.n26()), Nat.sub(c, x), Nms.n26()), t)),
        Fi.less(s, t, x, Nat.sub(c, x), c, ht, hc, Nu.small(Nms.n31(), c, {==}, fc), e, Li.le([Nat.sub(c, x), x, c], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}], Li.E.k{1n}, Li.E.v{0n}, (l, (Li.eq.le(Li.Ev(Li.E.v{2n}, [Nat.sub(c, x), x, c]), Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [Nat.sub(c, x), x, c]), Li.flip(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}, [Nat.sub(c, x), x, c], e)), Unit{})), {==}))) : Number(_)
      number.done(s, 0n, Dg.Lose(Bool.pick(Nat, Nat.is_lt(Nat.sub(c, x), Nms.n26()), Nat.sub(c, x), Nms.n26()), t), Ne.lose.fits(Bool.pick(Nat, Nat.is_lt(Nat.sub(c, x), Nms.n26()), Nat.sub(c, x), Nms.n26()), Nms.n25(), t, ht), {==})

# The 26 digits of a number
# -------------------------

def Digits(+k: Nat, +g: Nat) -> Nat:
  Dg.Lose(k, Q.times2(Nms.n25(), g))

def digits.top(+k: Nat, +g: Nat, +h: Dg.Top(k, g)) -> Dg.Top(Nms.n25(), Digits(k, g)):
  Dg.top.lose(Nms.n24(), k, Q.times2(Nms.n25(), g), (%K.add.comm(k, Nms.n25()) : Dg.Top(_, Q.times2(Nms.n25(), g)); Dg.top.times2(k, Nms.n25(), g, h)))

def number.near(+s: Bool, +k: Nat, +g: Nat, +q: U32, +x: Nat, +h: Dg.Top(k, g), +fx: Ne.Fits(Nms.n31(), x), +e: {U32.add(q, Gr.U(k)) == Gr.U(x) : U32}) -> Number(Ne.Near(s, k, g, q)):
  +c = {U32.to_nat(65410) : Nat}
  +l = {Rd.c.fits(c, {==}) : Ne.Fits(Nms.n31(), c)}
  +i = {Rd.is.c(c, {==}) : {65410 == Gr.U(c) : U32}}
  %Equal.sym(Fi.Bits(), Ne.Near(s, k, g, q), Fi.Final(s, Digits(k, g), Gr.U(x), U32.max(Gr.U(x), 65410)), Fi.final.x(s, Digits(k, g), x, U32.sub(U32.add(q, Gr.U(k)), 25),
    (%e : {U32.add(U32.sub(U32.add(q, Gr.U(k)), 25), 25) == _ : U32}; Gr.eq([k], [q], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{25}}, Gr.G.k{25}}, Gr.G.a{Gr.G.v{0n}, Gr.G.n{Li.E.v{0n}}}, {==}) : {U32.add(U32.sub(U32.add(q, Gr.U(k)), 25), 25) == Gr.U(x) : U32}))) : Number(_)
  number.of.if(Nat.is_lt(x, c), s, Digits(k, g), x, c, fx, l, i, Dg.fits.of(Nms.n25(), Digits(k, g), digits.top(k, g, h)), {==})

# The definition
# --------------

def Out(+w: Nat, c: Fl.Float.Class<w>) -> U32:
  U32{F32.Float32.out(Fl.Float.Class.round(Nms.n23(), 8n, w, c))}

def Num(+v: Nat, +s: Bool, +g: Nat, +q: U32) -> Fl.Float.Class<1n+v>:
  Fl.Float.Class.num{Fl.Float.Real{s, N.from(1n+v, g), q}}

def number.same(+w: Word(Nms.n32()), h: Number(w)) -> {U32{F32.Float32.canon(w)} == U32{w} : U32}:
  Equal.cong(Word(Nms.n32()), U32, v => U32{v}, F32.Float32.canon(w), w, h)

def out.num(+v: Nat, +s: Bool, +g: Nat, +q: U32, +k: Nat, +x: Nat, +h: Dg.Top(k, g), +f: Ne.Fits(1n+v, g), +l: Li.Le(k, v), +fx: Ne.Fits(Nms.n31(), x), +e: {U32.add(q, Gr.U(k)) == Gr.U(x) : U32}) ->
  {Out(1n+v, Num(v, s, g, q)) == U32{Ne.Near(s, k, g, q)} : U32}:
  %Equal.sym(Word(Nms.n32()), Fl.Float.round(Nms.n23(), 8n, 1n+v, Fl.Float.Real{s, N.from(1n+v, g), q}), Ne.Near(s, k, g, q), Ne.round(v, s, g, q, k, h, f, l)) : {U32{F32.Float32.canon(_)} == U32{Ne.Near(s, k, g, q)} : U32}
  number.same(Ne.Near(s, k, g, q), number.near(s, k, g, q, x, h, fx, e))

def sign.zero(s: Bool) -> {U32{F32.Float32.canon(Fl.Float.zero(Nms.n23(), 8n, s))} == Ro.Sign(s) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def zero.is(+w: Nat) -> {Sd.Word.is_zero(w, Word.zero(w)) == True{} : Bool}:
  %Equal.sym(Cmp, Word.cmp(w, Word.zero(w), Word.zero(w)), EQ{}, W.cmp.same(w, Word.zero(w))) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

# the zero, and a number 0, of the sign s
def out.zero(+w: Nat, +s: Bool) -> {Out(w, Fl.Float.Class.zero{s}) == Ro.Sign(s) : U32}:
  sign.zero(s)

def out.none(+v: Nat, +s: Bool, +q: U32) -> {Out(1n+v, Num(v, s, 0n, q)) == Ro.Sign(s) : U32}:
  %Equal.sym(Bool, Sd.Word.is_zero(1n+v, Word.zero(1n+v)), True{}, zero.is(1n+v)) :
    {U32{F32.Float32.canon(Fl.Float.round.if(Nms.n23(), 8n, _, Fl.Float.zero(Nms.n23(), 8n, s), u =>
        Fl.Float.round.wide(Nms.n23(), 8n, 1n+v,
          Fl.Float.normalize(Nat.add(1n+v, Nms.n26()), Nat.add(1n+v, Nms.n26()), s,
            Sd.Word.resize(1n+v, Nat.add(1n+v, Nms.n26()), Word.zero(1n+v)), q))))} == Ro.Sign(s) : U32}
  sign.zero(s)

def out.inf(+w: Nat, s: Bool) -> {Out(w, Fl.Float.Class.inf{s}) == U32.or(2139095040, Ro.Sign(s)) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

# One number, in two ways
# -----------------------

def near.same(+s: Bool, +k: Nat, +g: Nat, +q: U32, +j: Nat, +m: Nat, +p: U32, a: Dg.Eq(Digits(k, g), Digits(j, m)), b: {U32.add(q, Gr.U(k)) == U32.add(p, Gr.U(j)) : U32}) -> {Ne.Near(s, k, g, q) == Ne.Near(s, j, m, p) : Ne.Bits()}:
  %a : {Ne.Near(s, k, g, q) == Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), _), U32.sub(U32.add(p, Gr.U(j)), 25)) : Ne.Bits()}
  %b : {Ne.Near(s, k, g, q) == Fl.Float.round.final(Nms.n23(), 8n, s, N.from(Nms.n26(), Digits(k, g)), U32.sub(_, 25)) : Ne.Bits()}
  {==}

# FACT: the machine rounds the digits m with the exponent fe as the definition does the digits g with q
def meet(+v: Nat, +s: Bool, +g: Nat, +q: U32, +k: Nat, +x: Nat, +m: Nat, +fe: U32, +j: Nat, +h: Dg.Top(k, g), +f: Ne.Fits(1n+v, g), +l: Li.Le(k, v), +fx: Ne.Fits(Nms.n31(), x), +e: {U32.add(q, Gr.U(k)) == Gr.U(x) : U32},
    +hm: Dg.Top(j, m), +lm: Li.Le(j, Nms.n31()), +em: {U32.add(U32.add(fe, 65378), Gr.U(j)) == Gr.U(x) : U32}, +d: Dg.Eq(Digits(k, g), Digits(j, m))) ->
  {Ro.Round(Ro.Sign(s), fe, Gr.U(m)) == Out(1n+v, Num(v, s, g, q)) : U32}:
  %Equal.sym(U32, Out(1n+v, Num(v, s, g, q)), U32{Ne.Near(s, k, g, q)}, out.num(v, s, g, q, k, x, h, f, l, fx, e)) : {Ro.Round(Ro.Sign(s), fe, Gr.U(m)) == _ : U32}
  %Equal.sym(Ne.Bits(), Ne.Near(s, k, g, q), Ne.Near(s, j, m, U32.add(fe, 65378)), near.same(s, k, g, q, j, m, U32.add(fe, 65378), d,
      Equal.trans(U32, U32.add(q, Gr.U(k)), Gr.U(x), U32.add(U32.add(fe, 65378), Gr.U(j)), e, Equal.sym(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), Gr.U(x), em)))) : {Ro.Round(Ro.Sign(s), fe, Gr.U(m)) == U32{_} : U32}
  %(Gr.eq([], [fe], Gr.G.s{Gr.G.a{Gr.G.v{0n}, Gr.G.k{65378}}, Gr.G.k{65378}}, Gr.G.v{0n}, {==})) : {Ro.Round(Ro.Sign(s), _, Gr.U(m)) == U32{Ne.Near(s, j, m, U32.add(fe, 65378))} : U32}
  Rd.round(s, U32.add(fe, 65378), m, j, x, hm, lm, fx, em)
