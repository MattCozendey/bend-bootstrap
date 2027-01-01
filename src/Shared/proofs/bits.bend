# Shared proofs: bit-counting operations on U32 and Word
# ======================================================
#
# Proofs for U32.popcount, U32.ctz, U32.log2 and their 64-bit Int counterparts.

import Base
import ../shared.bend as Sd
import ../num/int.bend as In
import ./kit.bend as K
import ./word.bend as W
import ./num.bend as N
import ./numop.bend as Q
import ./half.bend as H
import ./double.bend as Dou
import ./sums.bend as Su
import ./lin.bend as Li
import ./sized.bend as Sz
import ./nums.bend as Nu

# The count
# ---------

def Ones(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{False{}, t}:
      Ones(p, t)
    case 1n+p WCon{True{}, t}:
      1n+Ones(p, t)

def ones.le(n: Nat, w: Word(n)) -> {Nat.is_le(Ones(n, w), n) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      K.le.succ(Ones(p, t), p, ones.le(p, t))
    case 1n+p WCon{True{}, t}:
      ones.le(p, t)

def ones.zero(m: Nat) -> {Ones(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+p:
      ones.zero(p)

def ones.cat(n: Nat, +m: Nat, x: Word(n)) -> {Ones(Nat.add(n, m), W.cat(n, m, x, Word.zero(m))) == Ones(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      ones.zero(m)
    case 1n+p WCon{False{}, t}:
      ones.cat(p, m, t)
    case 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Ones(Nat.add(p, m), W.cat(p, m, t, Word.zero(m))), Ones(p, t), ones.cat(p, m, t))

def ones.append(n: Nat, +m: Nat, x: Word(n), +y: Word(m)) -> {Ones(Nat.add(n, m), W.cat(n, m, x, y)) == Nat.add(Ones(n, x), Ones(m, y)) : Nat}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{False{}, t}:
      ones.append(p, m, t, y)
    case 1n+(+p) WCon{True{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Ones(Nat.add(p, m), W.cat(p, m, t, y)), Nat.add(Ones(p, t), Ones(m, y)), ones.append(p, m, t, y))

# Shifts
# ------

def Hd(n: Nat, w: Word(n)) -> Bool:
  match n w:
    case 0n WNil{}:
      False{}
    case 1n+p WCon{b, _}:
      b

def Shr(n: Nat, w: Word(n)) -> Word(n):
  match n w:
    case 0n WNil{}:
      WNil{}
    case 1n+(+p) WCon{_, +t}:
      WCon{Hd(p, t), Shr(p, t)}

def pad.is(n: Nat, w: Word(n)) -> {Word.shr.pad(n, w) == WCon{Hd(n, w), Shr(n, w)} : Word(1n+n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      W.con.eq(1n+p, b, Word.shr.pad(p, t), WCon{Hd(p, t), Shr(p, t)}, pad.is(p, t))

def shr.is(n: Nat, w: Word(n)) -> {Word.shr(n, w) == Shr(n, w) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{_, +t}:
      pad.is(p, t)

# Carry-free lane addition and masks
# ----------------------------------

def pad.cat(+w: Nat, +k: Nat, +n: Nat, +h: {N.fits(w, n) == True{} : Bool}) ->
  {W.cat(w, k, N.from(w, n), Word.zero(k)) == N.from(Nat.add(w, k), n) : Word(Nat.add(w, k))}:
  %W.pad.cat(w, k, N.from(w, n)) : {_ == N.from(Nat.add(w, k), n) : Word(Nat.add(w, k))}
  N.pad(n, w, k, h)

def out.fits(+w: Nat, +a: Nat, +b: Nat, +h: {N.fits(w, Nat.add(a, b)) == True{} : Bool}) ->
  {W.out(w, N.from(w, a), N.from(w, b), False{}, False{}) == False{} : Bool}:
  +ha = N.fits.add(w, a, b, h)
  +hb = N.fits.add(w, b, a, (%K.add.comm(a, b) : {N.fits(w, _) == True{} : Bool}; h))
  +m = Nat.add(w, 1n)
  +z1 = Word.zero(1n)
  +e1 = {(%Equal.sym(Word(m), W.cat(w, 1n, N.from(w, a), z1), N.from(m, a), pad.cat(w, 1n, a, ha)) : {Word.add(m, _, W.cat(w, 1n, N.from(w, b), z1)) == W.cat(w, 1n, N.from(w, Nat.add(a, b)), z1) : Word(m)};
    %Equal.sym(Word(m), W.cat(w, 1n, N.from(w, b), z1), N.from(m, b), pad.cat(w, 1n, b, hb)) : {Word.add(m, N.from(m, a), _) == W.cat(w, 1n, N.from(w, Nat.add(a, b)), z1) : Word(m)};
    %Equal.sym(Word(m), W.cat(w, 1n, N.from(w, Nat.add(a, b)), z1), N.from(m, Nat.add(a, b)), pad.cat(w, 1n, Nat.add(a, b), h)) : {Word.add(m, N.from(m, a), N.from(m, b)) == _ : Word(m)};
    N.add(a, b, m)) : {Word.add(m, W.cat(w, 1n, N.from(w, a), z1), W.cat(w, 1n, N.from(w, b), z1)) == W.cat(w, 1n, N.from(w, Nat.add(a, b)), z1) : Word(m)}}
  +c = W.out(w, N.from(w, a), N.from(w, b), False{}, False{})
  +e2 = {(%W.adc.cat(w, 1n, N.from(w, a), N.from(w, b), z1, z1, False{}, False{}) : {_ == W.cat(w, 1n, N.from(w, Nat.add(a, b)), z1) : Word(m)}; e1)
    : {W.cat(w, 1n, Word.add(w, N.from(w, a), N.from(w, b)), WCon{c, WNil{}}) == W.cat(w, 1n, N.from(w, Nat.add(a, b)), z1) : Word(m)}}
  +e3 = Equal.cong(Word(m), Bool, v => Hd(1n, Sd.Word.high(w, 1n, v)),
    W.cat(w, 1n, Word.add(w, N.from(w, a), N.from(w, b)), WCon{c, WNil{}}), W.cat(w, 1n, N.from(w, Nat.add(a, b)), z1), e2)
  %W.high.cat(w, 1n, Word.add(w, N.from(w, a), N.from(w, b)), WCon{c, WNil{}}) : {Hd(1n, _) == False{} : Bool}
  %W.high.cat(w, 1n, N.from(w, Nat.add(a, b)), z1) : {Hd(1n, Sd.Word.high(w, 1n, W.cat(w, 1n, Word.add(w, N.from(w, a), N.from(w, b)), WCon{c, WNil{}}))) == Hd(1n, _) : Bool}
  e3

def adc.lane(+w: Nat, +m: Nat, +a: Nat, +b: Nat, +c: Word(m), +d: Word(m), +h: {N.fits(w, Nat.add(a, b)) == True{} : Bool}) ->
  {Word.add(Nat.add(w, m), W.cat(w, m, N.from(w, a), c), W.cat(w, m, N.from(w, b), d)) ==
   W.cat(w, m, N.from(w, Nat.add(a, b)), Word.add(m, c, d)) : Word(Nat.add(w, m))}:
  %Equal.sym(Word(Nat.add(w, m)), Word.add(Nat.add(w, m), W.cat(w, m, N.from(w, a), c), W.cat(w, m, N.from(w, b), d)),
    W.cat(w, m, Word.add(w, N.from(w, a), N.from(w, b)), Word.adc(m, c, d, False{}, W.out(w, N.from(w, a), N.from(w, b), False{}, False{}))),
    W.adc.cat(w, m, N.from(w, a), N.from(w, b), c, d, False{}, False{})) : {_ == W.cat(w, m, N.from(w, Nat.add(a, b)), Word.add(m, c, d)) : Word(Nat.add(w, m))}
  %Equal.sym(Word(w), Word.add(w, N.from(w, a), N.from(w, b)), N.from(w, Nat.add(a, b)), N.add(a, b, w)) :
    {W.cat(w, m, _, Word.adc(m, c, d, False{}, W.out(w, N.from(w, a), N.from(w, b), False{}, False{}))) == W.cat(w, m, N.from(w, Nat.add(a, b)), Word.add(m, c, d)) : Word(Nat.add(w, m))}
  %Equal.sym(Bool, W.out(w, N.from(w, a), N.from(w, b), False{}, False{}), False{}, out.fits(w, a, b, h)) :
    {W.cat(w, m, N.from(w, Nat.add(a, b)), Word.adc(m, c, d, False{}, _)) == W.cat(w, m, N.from(w, Nat.add(a, b)), Word.add(m, c, d)) : Word(Nat.add(w, m))}
  {==}

def mask.pair(+w: Nat, +a: Nat, +b: Word(w), +m: Nat, +r: Word(m), +u: Word(m), +h: {N.fits(w, a) == True{} : Bool}) ->
  {Word.and(Nat.add(Nat.add(w, w), m), W.cat(Nat.add(w, w), m, W.cat(w, w, N.from(w, a), b), r), W.cat(Nat.add(w, w), m, W.cat(w, w, W.ones(w), Word.zero(w)), u)) ==
   W.cat(Nat.add(w, w), m, N.from(Nat.add(w, w), a), Word.and(m, r, u)) : Word(Nat.add(Nat.add(w, w), m))}:
  +ww = Nat.add(w, w)
  %Equal.sym(Word(Nat.add(ww, m)), Word.and(Nat.add(ww, m), W.cat(ww, m, W.cat(w, w, N.from(w, a), b), r), W.cat(ww, m, W.cat(w, w, W.ones(w), Word.zero(w)), u)),
    W.cat(ww, m, Word.and(ww, W.cat(w, w, N.from(w, a), b), W.cat(w, w, W.ones(w), Word.zero(w))), Word.and(m, r, u)),
    W.and.cat(ww, m, W.cat(w, w, N.from(w, a), b), W.cat(w, w, W.ones(w), Word.zero(w)), r, u)) :
    {_ == W.cat(ww, m, N.from(ww, a), Word.and(m, r, u)) : Word(Nat.add(ww, m))}
  %Equal.sym(Word(ww), Word.and(ww, W.cat(w, w, N.from(w, a), b), W.cat(w, w, W.ones(w), Word.zero(w))), W.cat(w, w, N.from(w, a), Word.zero(w)), W.mask.low(w, w, N.from(w, a), b)) :
    {W.cat(ww, m, _, Word.and(m, r, u)) == W.cat(ww, m, N.from(ww, a), Word.and(m, r, u)) : Word(Nat.add(ww, m))}
  Equal.cong(Word(ww), Word(Nat.add(ww, m)), v => W.cat(ww, m, v, Word.and(m, r, u)), W.cat(w, w, N.from(w, a), Word.zero(w)), N.from(ww, a), pad.cat(w, w, a, h))

def le.add2(+a: Nat, +b: Nat, +p: Nat, +q: Nat, +ha: {Nat.is_le(a, p) == True{} : Bool}, +hb: {Nat.is_le(b, q) == True{} : Bool}) ->
  {Nat.is_le(Nat.add(a, b), Nat.add(p, q)) == True{} : Bool}:
  K.le.trans(Nat.add(a, b), Nat.add(a, q), Nat.add(p, q), K.le.mono(a, b, q, hb),
    (%K.add.comm(q, a) : {Nat.is_le(_, Nat.add(p, q)) == True{} : Bool}; %K.add.comm(q, p) : {Nat.is_le(Nat.add(q, a), _) == True{} : Bool}; K.le.mono(q, a, p, ha)))

# SWAR popcount stages (2 -> 4 -> 8 -> 32 bits)
# ---------------------------------------------

def M5(k: Nat) -> Word(Nat.mul(k, 4n)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, WCon{False{}, WCon{True{}, WCon{False{}, M5(p)}}}}

def M3(k: Nat) -> Word(Nat.mul(k, 4n)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{True{}, WCon{True{}, WCon{False{}, WCon{False{}, M3(p)}}}}

def MF(k: Nat) -> Word(Nat.mul(k, 8n)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      W.cat(8n, Nat.mul(p, 8n), W.cat(4n, 4n, W.ones(4n), Word.zero(4n)), MF(p))

def Twos(k: Nat, w: Word(Nat.mul(k, 4n))) -> Word(Nat.mul(k, 4n)):
  match k w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{a, WCon{b, WCon{c, WCon{d, t}}}}:
      W.cat(4n, Nat.mul(p, 4n), W.cat(2n, 2n, N.from(2n, Ones(2n, WCon{a, WCon{b, WNil{}}})), N.from(2n, Ones(2n, WCon{c, WCon{d, WNil{}}}))), Twos(p, t))

def Fours(k: Nat, w: Word(Nat.mul(k, 4n))) -> Word(Nat.mul(k, 4n)):
  match k w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{a, WCon{b, WCon{c, WCon{d, t}}}}:
      W.cat(4n, Nat.mul(p, 4n), N.from(4n, Ones(4n, WCon{a, WCon{b, WCon{c, WCon{d, WNil{}}}}})), Fours(p, t))

def Eights(k: Nat, w: Word(Nat.mul(k, 8n))) -> Word(Nat.mul(k, 8n)):
  match k w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{b0, WCon{b1, WCon{b2, WCon{b3, t}}}}}}}}:
      W.cat(8n, Nat.mul(p, 8n), N.from(8n, Ones(8n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}}}}})), Eights(p, t))

def cat.assoc2(a: Word(2n), b: Word(2n), -m: Nat, -r: Word(m)) ->
  {W.cat(2n, 2n+m, a, W.cat(2n, m, b, r)) == W.cat(4n, m, W.cat(2n, 2n, a, b), r) : Word(4n+m)}:
  match a b:
    case WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}:
      {==}

def cat.assoc4(a: Word(4n), b: Word(4n), -m: Nat, -r: Word(m)) ->
  {W.cat(4n, 4n+m, a, W.cat(4n, m, b, r)) == W.cat(8n, m, W.cat(4n, 4n, a, b), r) : Word(8n+m)}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def a.step.go(a: Bool, b: Bool, +n: Nat, -t: Word(n), -u: Word(n)) ->
  {Word.adc(2n+n, WCon{a, WCon{b, t}}, WCon{Bool.and(b, True{}), WCon{False{}, u}}, True{}, True{}) ==
   W.cat(2n, n, N.from(2n, Ones(2n, WCon{a, WCon{b, WNil{}}})), Word.adc(n, t, u, True{}, True{})) : Word(2n+n)}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def a.step(+a: Bool, +b: Bool, +x: Bool, +n: Nat, -t: Word(n), -u: Word(n)) ->
  {Word.adc(2n+n, WCon{a, WCon{b, t}}, WCon{Bool.and(b, True{}), WCon{Bool.and(x, False{}), u}}, True{}, True{}) ==
   W.cat(2n, n, N.from(2n, Ones(2n, WCon{a, WCon{b, WNil{}}})), Word.adc(n, t, u, True{}, True{})) : Word(2n+n)}:
  %Equal.sym(Bool, Bool.and(x, False{}), False{}, K.and.f(x)) :
    {Word.adc(2n+n, WCon{a, WCon{b, t}}, WCon{Bool.and(b, True{}), WCon{_, u}}, True{}, True{}) == W.cat(2n, n, N.from(2n, Ones(2n, WCon{a, WCon{b, WNil{}}})), Word.adc(n, t, u, True{}, True{})) : Word(2n+n)}
  a.step.go(a, b, n, t, u)

def a.ok(k: Nat, w: Word(Nat.mul(k, 4n))) ->
  {Word.adc(Nat.mul(k, 4n), w, Word.and(Nat.mul(k, 4n), Shr(Nat.mul(k, 4n), w), M5(k)), True{}, True{}) == Twos(k, w) : Word(Nat.mul(k, 4n))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a, WCon{+b, WCon{+c, WCon{+d, +t}}}}:
      +m = Nat.mul(p, 4n)
      +u = Word.and(m, Shr(m, t), M5(p))
      +cd = {WCon{c, WCon{d, t}} : Word(2n+m)}
      +uc = {WCon{Bool.and(d, True{}), WCon{Bool.and(Hd(m, t), False{}), u}} : Word(2n+m)}
      +n1 = Ones(2n, WCon{a, WCon{b, WNil{}}})
      +n2 = Ones(2n, WCon{c, WCon{d, WNil{}}})
      %Equal.sym(Word(4n+m), Word.adc(4n+m, WCon{a, WCon{b, cd}}, WCon{Bool.and(b, True{}), WCon{Bool.and(c, False{}), uc}}, True{}, True{}),
        W.cat(2n, 2n+m, N.from(2n, n1), Word.adc(2n+m, cd, uc, True{}, True{})), a.step(a, b, c, 2n+m, cd, uc)) :
        {_ == W.cat(4n, m, W.cat(2n, 2n, N.from(2n, n1), N.from(2n, n2)), Twos(p, t)) : Word(4n+m)}
      %Equal.sym(Word(2n+m), Word.adc(2n+m, cd, uc, True{}, True{}), W.cat(2n, m, N.from(2n, n2), Word.adc(m, t, u, True{}, True{})), a.step(c, d, Hd(m, t), m, t, u)) :
        {W.cat(2n, 2n+m, N.from(2n, n1), _) == W.cat(4n, m, W.cat(2n, 2n, N.from(2n, n1), N.from(2n, n2)), Twos(p, t)) : Word(4n+m)}
      %Equal.sym(Word(m), Word.adc(m, t, u, True{}, True{}), Twos(p, t), a.ok(p, t)) :
        {W.cat(2n, 2n+m, N.from(2n, n1), W.cat(2n, m, N.from(2n, n2), _)) == W.cat(4n, m, W.cat(2n, 2n, N.from(2n, n1), N.from(2n, n2)), Twos(p, t)) : Word(4n+m)}
      cat.assoc2(N.from(2n, n1), N.from(2n, n2), m, Twos(p, t))

def Lo2(k: Nat, w: Word(Nat.mul(k, 4n))) -> Word(Nat.mul(k, 4n)):
  match k w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{a, WCon{b, WCon{_, WCon{_, t}}}}:
      W.cat(4n, Nat.mul(p, 4n), N.from(4n, Ones(2n, WCon{a, WCon{b, WNil{}}})), Lo2(p, t))

def Hi2(k: Nat, w: Word(Nat.mul(k, 4n))) -> Word(Nat.mul(k, 4n)):
  match k w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{_, WCon{_, WCon{c, WCon{d, t}}}}:
      W.cat(4n, Nat.mul(p, 4n), N.from(4n, Ones(2n, WCon{c, WCon{d, WNil{}}})), Hi2(p, t))

def Pad2(+n: Nat, w: Word(n)) -> Word(2n+n):
  Word.shr.pad(1n+n, Word.shr.pad(n, w))

def shr2.quad(a: Word(2n), b: Word(2n), -m: Nat, -r: Word(m)) ->
  {Word.shr(4n+m, Word.shr(4n+m, W.cat(4n, m, W.cat(2n, 2n, a, b), r))) == W.cat(2n, 2n+m, b, Pad2(m, r)) : Word(4n+m)}:
  match a b:
    case WCon{_, WCon{_, WNil{}}} WCon{_, WCon{_, WNil{}}}:
      {==}

def and.pad2(k: Nat, r: Word(Nat.mul(k, 4n)), +u: Word(Nat.mul(k, 4n))) ->
  {Word.and(2n+Nat.mul(k, 4n), Pad2(Nat.mul(k, 4n), r), W.cat(2n, Nat.mul(k, 4n), Word.zero(2n), u)) ==
   W.cat(2n, Nat.mul(k, 4n), Word.zero(2n), Word.and(Nat.mul(k, 4n), Word.shr(Nat.mul(k, 4n), Word.shr(Nat.mul(k, 4n), r)), u)) : Word(2n+Nat.mul(k, 4n))}:
  match k r:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+r0, WCon{+r1, WCon{+r2, WCon{+r3, +rt}}}}:
      +m = Nat.mul(p, 4n)
      +rest = {WCon{r2, WCon{r3, rt}} : Word(2n+m)}
      %Equal.sym(Bool, Bool.and(r0, False{}), False{}, K.and.f(r0)) : {WCon{_, WCon{Bool.and(r1, False{}), Word.and(4n+m, Pad2(2n+m, rest), u)}} == WCon{False{}, WCon{False{}, Word.and(4n+m, Pad2(2n+m, rest), u)}} : Word(6n+m)}
      %Equal.sym(Bool, Bool.and(r1, False{}), False{}, K.and.f(r1)) : {WCon{False{}, WCon{_, Word.and(4n+m, Pad2(2n+m, rest), u)}} == WCon{False{}, WCon{False{}, Word.and(4n+m, Pad2(2n+m, rest), u)}} : Word(6n+m)}
      {==}

def b.lo(k: Nat, w: Word(Nat.mul(k, 4n))) -> {Word.and(Nat.mul(k, 4n), Twos(k, w), M3(k)) == Lo2(k, w) : Word(Nat.mul(k, 4n))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a, WCon{+b, WCon{+c, WCon{+d, +t}}}}:
      +m = Nat.mul(p, 4n)
      +n1 = Ones(2n, WCon{a, WCon{b, WNil{}}})
      +n2 = Ones(2n, WCon{c, WCon{d, WNil{}}})
      +h1 = N.fits.le(2n, n1, 2n, ones.le(2n, WCon{a, WCon{b, WNil{}}}), {==})
      %Equal.sym(Word(4n+m), Word.and(4n+m, W.cat(4n, m, W.cat(2n, 2n, N.from(2n, n1), N.from(2n, n2)), Twos(p, t)), M3(1n+p)),
        W.cat(4n, m, N.from(4n, n1), Word.and(m, Twos(p, t), M3(p))), mask.pair(2n, n1, N.from(2n, n2), m, Twos(p, t), M3(p), h1)) :
        {_ == W.cat(4n, m, N.from(4n, n1), Lo2(p, t)) : Word(4n+m)}
      Equal.cong(Word(m), Word(4n+m), v => W.cat(4n, m, N.from(4n, n1), v), Word.and(m, Twos(p, t), M3(p)), Lo2(p, t), b.lo(p, t))

def b.hi(k: Nat, w: Word(Nat.mul(k, 4n))) -> {Word.and(Nat.mul(k, 4n), Word.shr(Nat.mul(k, 4n), Word.shr(Nat.mul(k, 4n), Twos(k, w))), M3(k)) == Hi2(k, w) : Word(Nat.mul(k, 4n))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a, WCon{+b, WCon{+c, WCon{+d, +t}}}}:
      +m = Nat.mul(p, 4n)
      +n1 = Ones(2n, WCon{a, WCon{b, WNil{}}})
      +n2 = Ones(2n, WCon{c, WCon{d, WNil{}}})
      +h2 = N.fits.le(2n, n2, 2n, ones.le(2n, WCon{c, WCon{d, WNil{}}}), {==})
      +tw = Twos(p, t)
      %Equal.sym(Word(4n+m), Word.shr(4n+m, Word.shr(4n+m, W.cat(4n, m, W.cat(2n, 2n, N.from(2n, n1), N.from(2n, n2)), tw))),
        W.cat(2n, 2n+m, N.from(2n, n2), Pad2(m, tw)), shr2.quad(N.from(2n, n1), N.from(2n, n2), m, tw)) :
        {Word.and(4n+m, _, M3(1n+p)) == W.cat(4n, m, N.from(4n, n2), Hi2(p, t)) : Word(4n+m)}
      %Equal.sym(Word(4n+m), Word.and(4n+m, W.cat(2n, 2n+m, N.from(2n, n2), Pad2(m, tw)), W.cat(2n, 2n+m, W.ones(2n), W.cat(2n, m, Word.zero(2n), M3(p)))),
        W.cat(2n, 2n+m, Word.and(2n, N.from(2n, n2), W.ones(2n)), Word.and(2n+m, Pad2(m, tw), W.cat(2n, m, Word.zero(2n), M3(p)))),
        W.and.cat(2n, 2n+m, N.from(2n, n2), W.ones(2n), Pad2(m, tw), W.cat(2n, m, Word.zero(2n), M3(p)))) :
        {_ == W.cat(4n, m, N.from(4n, n2), Hi2(p, t)) : Word(4n+m)}
      %Equal.sym(Word(2n), Word.and(2n, N.from(2n, n2), W.ones(2n)), N.from(2n, n2), W.and.ones(2n, N.from(2n, n2))) :
        {W.cat(2n, 2n+m, _, Word.and(2n+m, Pad2(m, tw), W.cat(2n, m, Word.zero(2n), M3(p)))) == W.cat(4n, m, N.from(4n, n2), Hi2(p, t)) : Word(4n+m)}
      %Equal.sym(Word(2n+m), Word.and(2n+m, Pad2(m, tw), W.cat(2n, m, Word.zero(2n), M3(p))), W.cat(2n, m, Word.zero(2n), Word.and(m, Word.shr(m, Word.shr(m, tw)), M3(p))), and.pad2(p, tw, M3(p))) :
        {W.cat(2n, 2n+m, N.from(2n, n2), _) == W.cat(4n, m, N.from(4n, n2), Hi2(p, t)) : Word(4n+m)}
      %Equal.sym(Word(m), Word.and(m, Word.shr(m, Word.shr(m, tw)), M3(p)), Hi2(p, t), b.hi(p, t)) :
        {W.cat(2n, 2n+m, N.from(2n, n2), W.cat(2n, m, Word.zero(2n), _)) == W.cat(4n, m, N.from(4n, n2), Hi2(p, t)) : Word(4n+m)}
      %pad.cat(2n, 2n, n2, h2) : {W.cat(2n, 2n+m, N.from(2n, n2), W.cat(2n, m, Word.zero(2n), Hi2(p, t))) == W.cat(4n, m, _, Hi2(p, t)) : Word(4n+m)}
      cat.assoc2(N.from(2n, n2), Word.zero(2n), m, Hi2(p, t))

def b.sum(k: Nat, w: Word(Nat.mul(k, 4n))) -> {Word.add(Nat.mul(k, 4n), Lo2(k, w), Hi2(k, w)) == Fours(k, w) : Word(Nat.mul(k, 4n))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a, WCon{+b, WCon{+c, WCon{+d, +t}}}}:
      +m = Nat.mul(p, 4n)
      +q1 = {WCon{a, WCon{b, WNil{}}} : Word(2n)}
      +q2 = {WCon{c, WCon{d, WNil{}}} : Word(2n)}
      +n1 = Ones(2n, q1)
      +n2 = Ones(2n, q2)
      +hs = N.fits.le(4n, Nat.add(n1, n2), 4n, le.add2(n1, n2, 2n, 2n, ones.le(2n, q1), ones.le(2n, q2)), {==})
      %Equal.sym(Word(4n+m), Word.add(4n+m, W.cat(4n, m, N.from(4n, n1), Lo2(p, t)), W.cat(4n, m, N.from(4n, n2), Hi2(p, t))),
        W.cat(4n, m, N.from(4n, Nat.add(n1, n2)), Word.add(m, Lo2(p, t), Hi2(p, t))), adc.lane(4n, m, n1, n2, Lo2(p, t), Hi2(p, t), hs)) :
        {_ == W.cat(4n, m, N.from(4n, Ones(4n, W.cat(2n, 2n, q1, q2))), Fours(p, t)) : Word(4n+m)}
      %ones.append(2n, 2n, q1, q2) : {W.cat(4n, m, N.from(4n, _), Word.add(m, Lo2(p, t), Hi2(p, t))) == W.cat(4n, m, N.from(4n, Ones(4n, W.cat(2n, 2n, q1, q2))), Fours(p, t)) : Word(4n+m)}
      Equal.cong(Word(m), Word(4n+m), v => W.cat(4n, m, N.from(4n, Ones(4n, W.cat(2n, 2n, q1, q2))), v), Word.add(m, Lo2(p, t), Hi2(p, t)), Fours(p, t), b.sum(p, t))

def Pad4(+n: Nat, w: Word(n)) -> Word(4n+n):
  Word.shr.pad(3n+n, Word.shr.pad(2n+n, Word.shr.pad(1n+n, Word.shr.pad(n, w))))

def shr4.byte(a: Word(4n), b: Word(4n), -m: Nat, -r: Word(m)) ->
  {Word.shr(8n+m, Word.shr(8n+m, Word.shr(8n+m, Word.shr(8n+m, W.cat(4n, 4n+m, a, W.cat(4n, m, b, r)))))) == W.cat(4n, 4n+m, b, Pad4(m, r)) : Word(8n+m)}:
  match a b:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def Fours8(k: Nat, w: Word(Nat.mul(k, 8n))) -> Word(Nat.mul(k, 8n)):
  match k w:
    case 0n WNil{}:
      WNil{}
    case 1n+p WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{b0, WCon{b1, WCon{b2, WCon{b3, t}}}}}}}}:
      W.cat(4n, 4n+Nat.mul(p, 8n), N.from(4n, Ones(4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}})),
        W.cat(4n, Nat.mul(p, 8n), N.from(4n, Ones(4n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}})), Fours8(p, t)))

def Hd4(k: Nat, w: Word(Nat.mul(k, 8n))) -> Nat:
  match k w:
    case 0n WNil{}:
      0n
    case 1n+_ WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}:
      Ones(4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}})

def hd4.le(k: Nat, w: Word(Nat.mul(k, 8n))) -> {Nat.is_le(Hd4(k, w), 4n) == True{} : Bool}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}:
      ones.le(4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}})

def pad4.cat(a: Word(4n), -m: Nat, -b: Word(m)) ->
  {Pad4(4n+m, W.cat(4n, m, a, b)) == W.cat(4n, 4n+m, a, Pad4(m, b)) : Word(8n+m)}:
  match a:
    case WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}:
      {==}

def pad4.fours8(k: Nat, w: Word(Nat.mul(k, 8n))) ->
  {Pad4(Nat.mul(k, 8n), Fours8(k, w)) == W.cat(4n, Nat.mul(k, 8n), N.from(4n, Hd4(k, w)), Word.shr(Nat.mul(k, 8n), Word.shr(Nat.mul(k, 8n), Word.shr(Nat.mul(k, 8n), Word.shr(Nat.mul(k, 8n), Fours8(k, w)))))) : Word(4n+Nat.mul(k, 8n))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, +t}}}}}}}}:
      +m = Nat.mul(p, 8n)
      +na = N.from(4n, Ones(4n, WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}}))
      +nb = N.from(4n, Ones(4n, WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}}))
      +r = Fours8(p, t)
      %Equal.sym(Word(8n+m), Word.shr(8n+m, Word.shr(8n+m, Word.shr(8n+m, Word.shr(8n+m, W.cat(4n, 4n+m, na, W.cat(4n, m, nb, r)))))), W.cat(4n, 4n+m, nb, Pad4(m, r)), shr4.byte(na, nb, m, r)) :
        {Pad4(8n+m, W.cat(4n, 4n+m, na, W.cat(4n, m, nb, r))) == W.cat(4n, 8n+m, na, _) : Word(12n+m)}
      %pad4.cat(nb, m, r) : {Pad4(8n+m, W.cat(4n, 4n+m, na, W.cat(4n, m, nb, r))) == W.cat(4n, 8n+m, na, _) : Word(12n+m)}
      pad4.cat(na, 4n+m, W.cat(4n, m, nb, r))

def c.ok(k: Nat, w: Word(Nat.mul(k, 8n))) ->
  {Word.and(Nat.mul(k, 8n), Word.add(Nat.mul(k, 8n), Fours8(k, w), Word.shr(Nat.mul(k, 8n), Word.shr(Nat.mul(k, 8n), Word.shr(Nat.mul(k, 8n), Word.shr(Nat.mul(k, 8n), Fours8(k, w)))))), MF(k)) == Eights(k, w) : Word(Nat.mul(k, 8n))}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, +t}}}}}}}}:
      +m = Nat.mul(p, 8n)
      +qa = {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WNil{}}}}} : Word(4n)}
      +qb = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WNil{}}}}} : Word(4n)}
      +na = Ones(4n, qa)
      +nb = Ones(4n, qb)
      +nc = Hd4(p, t)
      +hab = le.add2(na, nb, 4n, 4n, ones.le(4n, qa), ones.le(4n, qb))
      +hbc = le.add2(nb, nc, 4n, 4n, ones.le(4n, qb), hd4.le(p, t))
      +v = Fours8(p, t)
      +vs = Word.shr(m, Word.shr(m, Word.shr(m, Word.shr(m, v))))
      +sum = Nat.add(na, nb)
      %Equal.sym(Word(8n+m), Word.shr(8n+m, Word.shr(8n+m, Word.shr(8n+m, Word.shr(8n+m, W.cat(4n, 4n+m, N.from(4n, na), W.cat(4n, m, N.from(4n, nb), v)))))),
        W.cat(4n, 4n+m, N.from(4n, nb), Pad4(m, v)), shr4.byte(N.from(4n, na), N.from(4n, nb), m, v)) :
        {Word.and(8n+m, Word.add(8n+m, W.cat(4n, 4n+m, N.from(4n, na), W.cat(4n, m, N.from(4n, nb), v)), _), MF(1n+p)) == Eights(1n+p, W.cat(4n, 4n+m, qa, W.cat(4n, m, qb, t))) : Word(8n+m)}
      %Equal.sym(Word(4n+m), Pad4(m, v), W.cat(4n, m, N.from(4n, nc), vs), pad4.fours8(p, t)) :
        {Word.and(8n+m, Word.add(8n+m, W.cat(4n, 4n+m, N.from(4n, na), W.cat(4n, m, N.from(4n, nb), v)), W.cat(4n, 4n+m, N.from(4n, nb), _)), MF(1n+p)) == Eights(1n+p, W.cat(4n, 4n+m, qa, W.cat(4n, m, qb, t))) : Word(8n+m)}
      %Equal.sym(Word(8n+m), Word.add(8n+m, W.cat(4n, 4n+m, N.from(4n, na), W.cat(4n, m, N.from(4n, nb), v)), W.cat(4n, 4n+m, N.from(4n, nb), W.cat(4n, m, N.from(4n, nc), vs))),
        W.cat(4n, 4n+m, N.from(4n, sum), Word.add(4n+m, W.cat(4n, m, N.from(4n, nb), v), W.cat(4n, m, N.from(4n, nc), vs))),
        adc.lane(4n, 4n+m, na, nb, W.cat(4n, m, N.from(4n, nb), v), W.cat(4n, m, N.from(4n, nc), vs), N.fits.le(4n, sum, 8n, hab, {==}))) :
        {Word.and(8n+m, _, MF(1n+p)) == Eights(1n+p, W.cat(4n, 4n+m, qa, W.cat(4n, m, qb, t))) : Word(8n+m)}
      %Equal.sym(Word(4n+m), Word.add(4n+m, W.cat(4n, m, N.from(4n, nb), v), W.cat(4n, m, N.from(4n, nc), vs)),
        W.cat(4n, m, N.from(4n, Nat.add(nb, nc)), Word.add(m, v, vs)),
        adc.lane(4n, m, nb, nc, v, vs, N.fits.le(4n, Nat.add(nb, nc), 8n, hbc, {==}))) :
        {Word.and(8n+m, W.cat(4n, 4n+m, N.from(4n, sum), _), MF(1n+p)) == Eights(1n+p, W.cat(4n, 4n+m, qa, W.cat(4n, m, qb, t))) : Word(8n+m)}
      %Equal.sym(Word(8n+m), W.cat(4n, 4n+m, N.from(4n, sum), W.cat(4n, m, N.from(4n, Nat.add(nb, nc)), Word.add(m, v, vs))),
        W.cat(8n, m, W.cat(4n, 4n, N.from(4n, sum), N.from(4n, Nat.add(nb, nc))), Word.add(m, v, vs)),
        cat.assoc4(N.from(4n, sum), N.from(4n, Nat.add(nb, nc)), m, Word.add(m, v, vs))) :
        {Word.and(8n+m, _, MF(1n+p)) == Eights(1n+p, W.cat(4n, 4n+m, qa, W.cat(4n, m, qb, t))) : Word(8n+m)}
      %Equal.sym(Word(8n+m), Word.and(8n+m, W.cat(8n, m, W.cat(4n, 4n, N.from(4n, sum), N.from(4n, Nat.add(nb, nc))), Word.add(m, v, vs)), MF(1n+p)),
        W.cat(8n, m, N.from(8n, sum), Word.and(m, Word.add(m, v, vs), MF(p))),
        mask.pair(4n, sum, N.from(4n, Nat.add(nb, nc)), m, Word.add(m, v, vs), MF(p), N.fits.le(4n, sum, 8n, hab, {==}))) :
        {_ == W.cat(8n, m, N.from(8n, Ones(8n, W.cat(4n, 4n, qa, qb))), Eights(p, t)) : Word(8n+m)}
      %ones.append(4n, 4n, qa, qb) : {W.cat(8n, m, N.from(8n, _), Word.and(m, Word.add(m, v, vs), MF(p))) == W.cat(8n, m, N.from(8n, Ones(8n, W.cat(4n, 4n, qa, qb))), Eights(p, t)) : Word(8n+m)}
      Equal.cong(Word(m), Word(8n+m), z => W.cat(8n, m, N.from(8n, Ones(8n, W.cat(4n, 4n, qa, qb))), z), Word.and(m, Word.add(m, v, vs), MF(p)), Eights(p, t), c.ok(p, t))

# Stage 4: replicated byte multiply by 0x01010101
# -----------------------------------------------

def Up(+n: Nat, k: Nat, w: Word(n)) -> Word(n):
  match k:
    case 0n:
      w
    case 1n+p:
      Up(n, p, Word.shl(n, w))

def mul.cat(+n: Nat, p: Nat, +q: Nat, x: Word(p), +y: Word(q), +b: Word(n), +acc: Word(n)) ->
  {Word.mul.go(n, Nat.add(p, q), W.cat(p, q, x, y), b, acc) == Word.mul.go(n, q, y, Up(n, p, b), Word.mul.go(n, p, x, b, acc)) : Word(n)}:
  match p x:
    case 0n WNil{}:
      {==}
    case 1n+p2 WCon{False{}, t}:
      mul.cat(n, p2, q, t, y, Word.shl(n, b), acc)
    case 1n+p2 WCon{True{}, t}:
      mul.cat(n, p2, q, t, y, Word.shl(n, b), Word.add(n, acc, b))

def put.low(n: Nat, +m: Nat, +b: Word(m)) -> {Word.shl.put(Nat.add(n, m), False{}, W.cat(n, m, Word.zero(n), b)) == W.cat(n, m, Word.zero(n), Word.shl.put(m, False{}, b)) : Word(Nat.add(n, m))}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      W.con.eq(Nat.add(p, m), False{}, Word.shl.put(Nat.add(p, m), False{}, W.cat(p, m, Word.zero(p), b)), W.cat(p, m, Word.zero(p), Word.shl.put(m, False{}, b)), put.low(p, m, b))

def shl.low(+n: Nat, +m: Nat, +b: Word(m)) -> {Word.shl(Nat.add(n, m), W.cat(n, m, Word.zero(n), b)) == W.cat(n, m, Word.zero(n), Word.shl(m, b)) : Word(Nat.add(n, m))}:
  +w = Nat.add(n, m)
  +x = W.cat(n, m, Word.zero(n), b)
  %Equal.sym(Word(w), Word.shl(w, x), Word.shl.put(w, False{}, x), Q.shl.put(w, x)) : {_ == W.cat(n, m, Word.zero(n), Word.shl(m, b)) : Word(w)}
  %Equal.sym(Word(m), Word.shl(m, b), Word.shl.put(m, False{}, b), Q.shl.put(m, b)) : {Word.shl.put(w, False{}, x) == W.cat(n, m, Word.zero(n), _) : Word(w)}
  put.low(n, m, b)

def add.low(+n: Nat, +m: Nat, +x: Word(n), +y: Word(m), +b: Word(m)) -> {Word.add(Nat.add(n, m), W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b)) == W.cat(n, m, x, Word.add(m, y, b)) : Word(Nat.add(n, m))}:
  +w = Nat.add(n, m)
  %Equal.sym(Word(w), Word.adc(w, W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b), False{}, False{}), W.cat(n, m, Word.adc(n, x, Word.zero(n), False{}, False{}), Word.adc(m, y, b, False{}, W.out(n, x, Word.zero(n), False{}, False{}))),
    W.adc.cat(n, m, x, Word.zero(n), y, b, False{}, False{})) : {_ == W.cat(n, m, x, Word.add(m, y, b)) : Word(w)}
  %Equal.sym(Word(n), Word.adc(n, x, Word.zero(n), False{}, False{}), x, W.adc.zero(n, x)) : {W.cat(n, m, _, Word.adc(m, y, b, False{}, W.out(n, x, Word.zero(n), False{}, False{}))) == W.cat(n, m, x, Word.add(m, y, b)) : Word(w)}
  %Equal.sym(Bool, W.out(n, x, Word.zero(n), False{}, False{}), False{}, W.out.zero(n, x)) : {W.cat(n, m, x, Word.adc(m, y, b, False{}, _)) == W.cat(n, m, x, Word.add(m, y, b)) : Word(w)}
  {==}

def hop(+n: Nat, +m: Nat, k: Nat, z: Word(k), +x: Word(n), +y: Word(m), +b: Word(m)) ->
  {Word.mul.go(Nat.add(n, m), k, z, W.cat(n, m, Word.zero(n), b), W.cat(n, m, x, y)) == W.cat(n, m, x, Word.mul.go(m, k, z, b, y)) : Word(Nat.add(n, m))}:
  match k z:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Word(Nat.add(n, m)), Word.shl(Nat.add(n, m), W.cat(n, m, Word.zero(n), b)), W.cat(n, m, Word.zero(n), Word.shl(m, b)), shl.low(n, m, b)) :
        {Word.mul.go(Nat.add(n, m), p, t, _, W.cat(n, m, x, y)) == W.cat(n, m, x, Word.mul.go(m, p, t, Word.shl(m, b), y)) : Word(Nat.add(n, m))}
      hop(n, m, p, t, x, y, Word.shl(m, b))
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(Nat.add(n, m)), Word.shl(Nat.add(n, m), W.cat(n, m, Word.zero(n), b)), W.cat(n, m, Word.zero(n), Word.shl(m, b)), shl.low(n, m, b)) :
        {Word.mul.go(Nat.add(n, m), p, t, _, Word.add(Nat.add(n, m), W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b))) == W.cat(n, m, x, Word.mul.go(m, p, t, Word.shl(m, b), Word.add(m, y, b))) : Word(Nat.add(n, m))}
      %Equal.sym(Word(Nat.add(n, m)), Word.add(Nat.add(n, m), W.cat(n, m, x, y), W.cat(n, m, Word.zero(n), b)), W.cat(n, m, x, Word.add(m, y, b)), add.low(n, m, x, y, b)) :
        {Word.mul.go(Nat.add(n, m), p, t, W.cat(n, m, Word.zero(n), Word.shl(m, b)), _) == W.cat(n, m, x, Word.mul.go(m, p, t, Word.shl(m, b), Word.add(m, y, b))) : Word(Nat.add(n, m))}
      hop(n, m, p, t, x, Word.add(m, y, b), Word.shl(m, b))

def V(+n: Nat) -> Word(8n):
  N.from(8n, n)

def Rep(k: Nat, +n: Nat) -> Word(Nat.mul(k, 8n)):
  match k:
    case 0n:
      WNil{}
    case 1n+p:
      W.cat(8n, Nat.mul(p, 8n), V(n), Rep(p, n))

def rep.add(k: Nat, +a: Nat, +b: Nat, +h: {N.fits(8n, Nat.add(a, b)) == True{} : Bool}) ->
  {Word.add(Nat.mul(k, 8n), Rep(k, a), Rep(k, b)) == Rep(k, Nat.add(a, b)) : Word(Nat.mul(k, 8n))}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      +m = Nat.mul(p, 8n)
      %Equal.sym(Word(8n+m), Word.add(8n+m, W.cat(8n, m, V(a), Rep(p, a)), W.cat(8n, m, V(b), Rep(p, b))),
        W.cat(8n, m, V(Nat.add(a, b)), Word.add(m, Rep(p, a), Rep(p, b))),
        adc.lane(8n, m, a, b, Rep(p, a), Rep(p, b), h)) : {_ == W.cat(8n, m, V(Nat.add(a, b)), Rep(p, Nat.add(a, b))) : Word(8n+m)}
      Equal.cong(Word(m), Word(8n+m), r => W.cat(8n, m, V(Nat.add(a, b)), r), Word.add(m, Rep(p, a), Rep(p, b)), Rep(p, Nat.add(a, b)), rep.add(p, a, b, h))

def rep.shl(+k: Nat, +b: Nat, +h: {N.fits(8n, Nat.double(b)) == True{} : Bool}) ->
  {Word.shl(Nat.mul(k, 8n), Rep(k, b)) == Rep(k, Nat.double(b)) : Word(Nat.mul(k, 8n))}:
  +n = Nat.mul(k, 8n)
  +x = Rep(k, b)
  %Equal.sym(Word(n), Word.shl(n, x), Word.shl.put(n, False{}, x), Q.shl.put(n, x)) : {_ == Rep(k, Nat.double(b)) : Word(n)}
  %Equal.sym(Word(n), Word.shl.put(n, False{}, x), Word.add(n, x, x), Q.same.add(n, x, False{})) : {_ == Rep(k, Nat.double(b)) : Word(n)}
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), Q.twice(b)) : {Word.add(n, x, x) == Rep(k, _) : Word(n)}
  rep.add(k, b, b, (%Q.twice(b) : {N.fits(8n, _) == True{} : Bool}; h))

def times2.pos(p: Nat) -> {Nat.is_le(1n, Q.times2(p, 1n)) == True{} : Bool}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      %Q.times2.out(q, 1n) : {Nat.is_le(1n, _) == True{} : Bool}
      K.le.trans(1n, Q.times2(q, 1n), Nat.double(Q.times2(q, 1n)), times2.pos(q),
        (%Equal.sym(Nat, Nat.double(Q.times2(q, 1n)), Nat.add(Q.times2(q, 1n), Q.times2(q, 1n)), Q.twice(Q.times2(q, 1n))) : {Nat.is_le(Q.times2(q, 1n), _) == True{} : Bool}; K.le.add(Q.times2(q, 1n), Q.times2(q, 1n))))

def le.mul1(a: Nat, +b: Nat, h: {Nat.is_le(1n, a) == True{} : Bool}) -> {Nat.is_le(b, Nat.mul(a, b)) == True{} : Bool}:
  match a:
    case 0n:
      K.ff({Nat.is_le(b, 0n) == True{} : Bool}, h)
    case 1n+p:
      K.le.add(b, Nat.mul(p, b))

def rep.mul.go(+k: Nat, m: Nat, w: Word(m), +b: Nat, +s: Nat,
  +hs: {Nat.is_le(Nat.add(s, Nat.mul(N.to(m, w), b)), Nu.n32()) == True{} : Bool},
  +hb: {Nat.is_le(Nat.mul(Q.times2(m, 1n), b), Nu.n16()) == True{} : Bool}) ->
  {Word.mul.go(Nat.mul(k, 8n), m, w, Rep(k, b), Rep(k, s)) == Rep(k, Nat.add(s, Nat.mul(N.to(m, w), b))) : Word(Nat.mul(k, 8n))}:
  match m w:
    case 0n WNil{}:
      %Equal.sym(Nat, Nat.add(s, 0n), s, K.add.zero(s)) : {Rep(k, s) == Rep(k, _) : Word(Nat.mul(k, 8n))}
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      +n = Nat.mul(k, 8n)
      +ht = Q.times2(p, 1n)
      +e2 = {(%Equal.sym(Nat, Nat.double(ht), Q.times2(1n+p, 1n), Q.times2.out(p, 1n)) : {Nat.is_le(Nat.mul(_, b), Nu.n16()) == True{} : Bool}; hb) : {Nat.is_le(Nat.mul(Nat.double(ht), b), Nu.n16()) == True{} : Bool}}
      +hb2 = {(%Equal.sym(Nat, Nat.mul(ht, Nat.double(b)), Nat.mul(Nat.double(ht), b), Su.mul.move(ht, b)) : {Nat.is_le(_, Nu.n16()) == True{} : Bool}; e2) : {Nat.is_le(Nat.mul(ht, Nat.double(b)), Nu.n16()) == True{} : Bool}}
      +h2b = K.le.trans(Nat.double(b), Nat.mul(ht, Nat.double(b)), Nu.n16(), le.mul1(ht, Nat.double(b), times2.pos(p)), hb2)
      +hs2 = {(%Equal.sym(Nat, Nat.mul(N.to(p, t), Nat.double(b)), Nat.mul(Nat.double(N.to(p, t)), b), Su.mul.move(N.to(p, t), b)) : {Nat.is_le(Nat.add(s, _), Nu.n32()) == True{} : Bool}; hs) : {Nat.is_le(Nat.add(s, Nat.mul(N.to(p, t), Nat.double(b))), Nu.n32()) == True{} : Bool}}
      %Equal.sym(Word(n), Word.shl(n, Rep(k, b)), Rep(k, Nat.double(b)), rep.shl(k, b, N.fits.le(8n, Nat.double(b), Nu.n16(), h2b, {==}))) :
        {Word.mul.go(n, p, t, _, Rep(k, s)) == Rep(k, Nat.add(s, Nat.mul(Nat.double(N.to(p, t)), b))) : Word(n)}
      %Su.mul.move(N.to(p, t), b) :
        {Word.mul.go(n, p, t, Rep(k, Nat.double(b)), Rep(k, s)) == Rep(k, Nat.add(s, _)) : Word(n)}
      rep.mul.go(k, p, t, Nat.double(b), s, hs2, hb2)
    case 1n+(+p) WCon{True{}, +t}:
      +n = Nat.mul(k, 8n)
      +ht = Q.times2(p, 1n)
      +e2 = {(%Equal.sym(Nat, Nat.double(ht), Q.times2(1n+p, 1n), Q.times2.out(p, 1n)) : {Nat.is_le(Nat.mul(_, b), Nu.n16()) == True{} : Bool}; hb) : {Nat.is_le(Nat.mul(Nat.double(ht), b), Nu.n16()) == True{} : Bool}}
      +hb2 = {(%Equal.sym(Nat, Nat.mul(ht, Nat.double(b)), Nat.mul(Nat.double(ht), b), Su.mul.move(ht, b)) : {Nat.is_le(_, Nu.n16()) == True{} : Bool}; e2) : {Nat.is_le(Nat.mul(ht, Nat.double(b)), Nu.n16()) == True{} : Bool}}
      +h2b = K.le.trans(Nat.double(b), Nat.mul(ht, Nat.double(b)), Nu.n16(), le.mul1(ht, Nat.double(b), times2.pos(p)), hb2)
      +hs1 = {(%Equal.sym(Nat, Nat.mul(N.to(p, t), Nat.double(b)), Nat.mul(Nat.double(N.to(p, t)), b), Su.mul.move(N.to(p, t), b)) : {Nat.is_le(Nat.add(s, Nat.add(b, _)), Nu.n32()) == True{} : Bool}; hs) : {Nat.is_le(Nat.add(s, Nat.add(b, Nat.mul(N.to(p, t), Nat.double(b)))), Nu.n32()) == True{} : Bool}}
      +hs2 = {(%Equal.sym(Nat, Nat.add(Nat.add(s, b), Nat.mul(N.to(p, t), Nat.double(b))), Nat.add(s, Nat.add(b, Nat.mul(N.to(p, t), Nat.double(b)))), K.add.assoc(s, b, Nat.mul(N.to(p, t), Nat.double(b)))) : {Nat.is_le(_, Nu.n32()) == True{} : Bool}; hs1)
        : {Nat.is_le(Nat.add(Nat.add(s, b), Nat.mul(N.to(p, t), Nat.double(b))), Nu.n32()) == True{} : Bool}}
      +hsb = K.le.trans(Nat.add(s, b), Nat.add(Nat.add(s, b), Nat.mul(N.to(p, t), Nat.double(b))), Nu.n32(), K.le.add(Nat.add(s, b), Nat.mul(N.to(p, t), Nat.double(b))), hs2)
      %Equal.sym(Word(n), Word.shl(n, Rep(k, b)), Rep(k, Nat.double(b)), rep.shl(k, b, N.fits.le(8n, Nat.double(b), Nu.n16(), h2b, {==}))) :
        {Word.mul.go(n, p, t, _, Word.add(n, Rep(k, s), Rep(k, b))) == Rep(k, Nat.add(s, Nat.add(b, Nat.mul(Nat.double(N.to(p, t)), b)))) : Word(n)}
      %Equal.sym(Word(n), Word.add(n, Rep(k, s), Rep(k, b)), Rep(k, Nat.add(s, b)), rep.add(k, s, b, N.fits.le(8n, Nat.add(s, b), Nu.n32(), hsb, {==}))) :
        {Word.mul.go(n, p, t, Rep(k, Nat.double(b)), _) == Rep(k, Nat.add(s, Nat.add(b, Nat.mul(Nat.double(N.to(p, t)), b)))) : Word(n)}
      %Su.mul.move(N.to(p, t), b) :
        {Word.mul.go(n, p, t, Rep(k, Nat.double(b)), Rep(k, Nat.add(s, b))) == Rep(k, Nat.add(s, Nat.add(b, _))) : Word(n)}
      %K.add.assoc(s, b, Nat.mul(N.to(p, t), Nat.double(b))) :
        {Word.mul.go(n, p, t, Rep(k, Nat.double(b)), Rep(k, Nat.add(s, b))) == Rep(k, _) : Word(n)}
      rep.mul.go(k, p, t, Nat.double(b), Nat.add(s, b), hs2, hb2)

def rep.mul(+k: Nat, +s: Nat, +c: Nat, +hsc: {Nat.is_le(Nat.add(s, c), Nu.n32()) == True{} : Bool}, +hc: {Nat.is_le(c, 8n) == True{} : Bool}) ->
  {Word.mul.go(Nat.mul(k, 8n), 8n, V(c), Rep(k, 1n), Rep(k, s)) == Rep(k, Nat.add(s, c)) : Word(Nat.mul(k, 8n))}:
  +n = Nat.mul(k, 8n)
  +h4 = N.fits.le(4n, c, 8n, hc, {==})
  +vc = N.from(4n, c)
  +ec = N.fits.eq(4n, c, h4)
  +em = Equal.trans(Nat, Nat.mul(N.to(4n, vc), 1n), N.to(4n, vc), c, Li.mul.one(N.to(4n, vc)), ec)
  +h0 = {(%Equal.sym(Nat, Nat.mul(N.to(4n, vc), 1n), c, em) : {Nat.is_le(Nat.add(s, _), Nu.n32()) == True{} : Bool}; hsc) : {Nat.is_le(Nat.add(s, Nat.mul(N.to(4n, vc), 1n)), Nu.n32()) == True{} : Bool}}
  %pad.cat(4n, 4n, c, h4) : {Word.mul.go(n, 8n, _, Rep(k, 1n), Rep(k, s)) == Rep(k, Nat.add(s, c)) : Word(n)}
  %Equal.sym(Word(n), Word.mul.go(n, 8n, W.cat(4n, 4n, vc, Word.zero(4n)), Rep(k, 1n), Rep(k, s)),
    Word.mul.go(n, 4n, Word.zero(4n), Up(n, 4n, Rep(k, 1n)), Word.mul.go(n, 4n, vc, Rep(k, 1n), Rep(k, s))),
    mul.cat(n, 4n, 4n, vc, Word.zero(4n), Rep(k, 1n), Rep(k, s))) : {_ == Rep(k, Nat.add(s, c)) : Word(n)}
  %Equal.sym(Word(n), Word.mul.go(n, 4n, Word.zero(4n), Up(n, 4n, Rep(k, 1n)), Word.mul.go(n, 4n, vc, Rep(k, 1n), Rep(k, s))),
    Word.mul.go(n, 4n, vc, Rep(k, 1n), Rep(k, s)),
    Sz.mul.zero(n, 4n, Up(n, 4n, Rep(k, 1n)), Word.mul.go(n, 4n, vc, Rep(k, 1n), Rep(k, s)))) : {_ == Rep(k, Nat.add(s, c)) : Word(n)}
  %em : {Word.mul.go(n, 4n, vc, Rep(k, 1n), Rep(k, s)) == Rep(k, Nat.add(s, _)) : Word(n)}
  rep.mul.go(k, 4n, vc, 1n, s, h0, {==})

def Out(w: Word(Nu.n32())) -> Nat:
  U32.to_nat(U32.shrn(U32{w}, Nu.n24()))

def cat.nil8(w: Word(8n)) -> {W.cat(8n, 0n, w, WNil{}) == w : Word(8n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}:
      {==}

def out.top.w(x: Word(8n), y: Word(8n), z: Word(8n), w: Word(8n)) ->
  {Out(W.cat(8n, Nu.n24(), x, W.cat(8n, Nu.n16(), y, W.cat(8n, 8n, z, w)))) == N.to(8n, w) : Nat}:
  match x y z w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}} WCon{+w0, WCon{+w1, WCon{+w2, WCon{+w3, WCon{+w4, WCon{+w5, WCon{+w6, WCon{+w7, WNil{}}}}}}}}}:
      N.to.pad(8n, Nu.n24(), WCon{w0, WCon{w1, WCon{w2, WCon{w3, WCon{w4, WCon{w5, WCon{w6, WCon{w7, WNil{}}}}}}}}})

def out.top(+s: Nat, +x: Word(8n), +y: Word(8n), +z: Word(8n), +h: {Nat.is_le(s, Nu.n32()) == True{} : Bool}) ->
  {Out(W.cat(8n, Nu.n24(), x, W.cat(8n, Nu.n16(), y, W.cat(8n, 8n, z, V(s))))) == s : Nat}:
  %Equal.sym(Nat, Out(W.cat(8n, Nu.n24(), x, W.cat(8n, Nu.n16(), y, W.cat(8n, 8n, z, V(s))))), N.to(8n, V(s)), out.top.w(x, y, z, V(s))) : {_ == s : Nat}
  N.fits.eq(8n, s, N.fits.le(8n, s, Nu.n32(), h, {==}))

def p4(+s: Nat, +c: Nat, +d: Nat, +hs: {Nat.is_le(s, Nu.n16()) == True{} : Bool}, +hc: {Nat.is_le(c, 8n) == True{} : Bool}, +hd: {Nat.is_le(d, 8n) == True{} : Bool}) ->
  {Word.mul.go(Nu.n16(), Nu.n16(), W.cat(8n, 8n, V(c), V(d)), Rep(2n, 1n), Rep(2n, s)) == W.cat(8n, 8n, V(Nat.add(s, c)), V(Nat.add(Nat.add(s, c), d))) : Word(Nu.n16())}:
  +t = Nat.add(s, c)
  +ht = le.add2(s, c, Nu.n16(), 8n, hs, hc)
  +ht32 = K.le.trans(t, Nu.n24(), Nu.n32(), ht, {==})
  +htd = le.add2(t, d, Nu.n24(), 8n, ht, hd)
  +b8 = W.cat(8n, 8n, Word.zero(8n), Rep(1n, 1n))
  +want = W.cat(8n, 8n, V(t), V(Nat.add(t, d)))
  %Equal.sym(Word(Nu.n16()), Word.mul.go(Nu.n16(), Nu.n16(), W.cat(8n, 8n, V(c), V(d)), Rep(2n, 1n), Rep(2n, s)),
    Word.mul.go(Nu.n16(), 8n, V(d), b8, Word.mul.go(Nu.n16(), 8n, V(c), Rep(2n, 1n), Rep(2n, s))),
    mul.cat(Nu.n16(), 8n, 8n, V(c), V(d), Rep(2n, 1n), Rep(2n, s))) : {_ == want : Word(Nu.n16())}
  %Equal.sym(Word(Nu.n16()), Word.mul.go(Nu.n16(), 8n, V(c), Rep(2n, 1n), Rep(2n, s)), Rep(2n, t), rep.mul(2n, s, c, ht32, hc)) :
    {Word.mul.go(Nu.n16(), 8n, V(d), b8, _) == want : Word(Nu.n16())}
  %Equal.sym(Word(Nu.n16()), Word.mul.go(Nu.n16(), 8n, V(d), b8, Rep(2n, t)), W.cat(8n, 8n, V(t), Word.mul.go(8n, 8n, V(d), Rep(1n, 1n), Rep(1n, t))),
    hop(8n, 8n, 8n, V(d), V(t), Rep(1n, t), Rep(1n, 1n))) : {_ == want : Word(Nu.n16())}
  %Equal.sym(Word(8n), Word.mul.go(8n, 8n, V(d), Rep(1n, 1n), Rep(1n, t)), Rep(1n, Nat.add(t, d)), rep.mul(1n, t, d, htd, hd)) :
    {W.cat(8n, 8n, V(t), _) == want : Word(Nu.n16())}
  Equal.cong(Word(8n), Word(Nu.n16()), v => W.cat(8n, 8n, V(t), v), Rep(1n, Nat.add(t, d)), V(Nat.add(t, d)), cat.nil8(V(Nat.add(t, d))))

def p3(+s: Nat, +b: Nat, +c: Nat, +d: Nat, +hs: {Nat.is_le(s, 8n) == True{} : Bool}, +hb: {Nat.is_le(b, 8n) == True{} : Bool}, +hc: {Nat.is_le(c, 8n) == True{} : Bool}, +hd: {Nat.is_le(d, 8n) == True{} : Bool}) ->
  {Word.mul.go(Nu.n24(), Nu.n24(), W.cat(8n, Nu.n16(), V(b), W.cat(8n, 8n, V(c), V(d))), Rep(3n, 1n), Rep(3n, s)) ==
   W.cat(8n, Nu.n16(), V(Nat.add(s, b)), W.cat(8n, 8n, V(Nat.add(Nat.add(s, b), c)), V(Nat.add(Nat.add(Nat.add(s, b), c), d)))) : Word(Nu.n24())}:
  +t = Nat.add(s, b)
  +ht = le.add2(s, b, 8n, 8n, hs, hb)
  +ht32 = K.le.trans(t, Nu.n16(), Nu.n32(), ht, {==})
  +cd = W.cat(8n, 8n, V(c), V(d))
  +low = W.cat(8n, 8n, V(Nat.add(t, c)), V(Nat.add(Nat.add(t, c), d)))
  +want = W.cat(8n, Nu.n16(), V(t), low)
  +b8 = W.cat(8n, Nu.n16(), Word.zero(8n), Rep(2n, 1n))
  %Equal.sym(Word(Nu.n24()), Word.mul.go(Nu.n24(), Nu.n24(), W.cat(8n, Nu.n16(), V(b), cd), Rep(3n, 1n), Rep(3n, s)),
    Word.mul.go(Nu.n24(), Nu.n16(), cd, b8, Word.mul.go(Nu.n24(), 8n, V(b), Rep(3n, 1n), Rep(3n, s))),
    mul.cat(Nu.n24(), 8n, Nu.n16(), V(b), cd, Rep(3n, 1n), Rep(3n, s))) : {_ == want : Word(Nu.n24())}
  %Equal.sym(Word(Nu.n24()), Word.mul.go(Nu.n24(), 8n, V(b), Rep(3n, 1n), Rep(3n, s)), Rep(3n, t), rep.mul(3n, s, b, ht32, hb)) :
    {Word.mul.go(Nu.n24(), Nu.n16(), cd, b8, _) == want : Word(Nu.n24())}
  %Equal.sym(Word(Nu.n24()), Word.mul.go(Nu.n24(), Nu.n16(), cd, b8, Rep(3n, t)), W.cat(8n, Nu.n16(), V(t), Word.mul.go(Nu.n16(), Nu.n16(), cd, Rep(2n, 1n), Rep(2n, t))),
    hop(8n, Nu.n16(), Nu.n16(), cd, V(t), Rep(2n, t), Rep(2n, 1n))) : {_ == want : Word(Nu.n24())}
  Equal.cong(Word(Nu.n16()), Word(Nu.n24()), v => W.cat(8n, Nu.n16(), V(t), v), Word.mul.go(Nu.n16(), Nu.n16(), cd, Rep(2n, 1n), Rep(2n, t)), low, p4(t, c, d, ht, hc, hd))

def product(+a: Nat, +b: Nat, +c: Nat, +d: Nat,
  +ha: {Nat.is_le(a, 8n) == True{} : Bool}, +hb: {Nat.is_le(b, 8n) == True{} : Bool}, +hc: {Nat.is_le(c, 8n) == True{} : Bool}, +hd: {Nat.is_le(d, 8n) == True{} : Bool}) ->
  {Out(Word.mul(Nu.n32(), W.cat(8n, Nu.n24(), V(a), W.cat(8n, Nu.n16(), V(b), W.cat(8n, 8n, V(c), V(d)))), H.bits(16843009))) == Nat.add(a, Nat.add(b, Nat.add(c, d))) : Nat}:
  +t = Nat.add(a, b)
  +u = Nat.add(t, c)
  +v = Nat.add(u, d)
  +ht = le.add2(a, b, 8n, 8n, ha, hb)
  +hu = le.add2(t, c, Nu.n16(), 8n, ht, hc)
  +hv = le.add2(u, d, Nu.n24(), 8n, hu, hd)
  +bd = W.cat(8n, Nu.n16(), V(b), W.cat(8n, 8n, V(c), V(d)))
  +want = Nat.add(a, Nat.add(b, Nat.add(c, d)))
  +b8 = W.cat(8n, Nu.n24(), Word.zero(8n), Rep(3n, 1n))
  +g1 = Word.mul.go(Nu.n32(), 8n, V(a), Rep(4n, 1n), Rep(4n, 0n))
  %Equal.sym(Word(Nu.n32()), Word.mul.go(Nu.n32(), Nu.n32(), W.cat(8n, Nu.n24(), V(a), bd), Rep(4n, 1n), Rep(4n, 0n)), Word.mul.go(Nu.n32(), Nu.n24(), bd, b8, g1),
    mul.cat(Nu.n32(), 8n, Nu.n24(), V(a), bd, Rep(4n, 1n), Rep(4n, 0n))) : {Out(_) == want : Nat}
  %Equal.sym(Word(Nu.n32()), g1, Rep(4n, a), rep.mul(4n, 0n, a, K.le.trans(a, 8n, Nu.n32(), ha, {==}), ha)) : {Out(Word.mul.go(Nu.n32(), Nu.n24(), bd, b8, _)) == want : Nat}
  %Equal.sym(Word(Nu.n32()), Word.mul.go(Nu.n32(), Nu.n24(), bd, b8, Rep(4n, a)), W.cat(8n, Nu.n24(), V(a), Word.mul.go(Nu.n24(), Nu.n24(), bd, Rep(3n, 1n), Rep(3n, a))),
    hop(8n, Nu.n24(), Nu.n24(), bd, V(a), Rep(3n, a), Rep(3n, 1n))) : {Out(_) == want : Nat}
  %Equal.sym(Word(Nu.n24()), Word.mul.go(Nu.n24(), Nu.n24(), bd, Rep(3n, 1n), Rep(3n, a)), W.cat(8n, Nu.n16(), V(t), W.cat(8n, 8n, V(u), V(v))), p3(a, b, c, d, ha, hb, hc, hd)) : {Out(W.cat(8n, Nu.n24(), V(a), _)) == want : Nat}
  %Equal.sym(Nat, Out(W.cat(8n, Nu.n24(), V(a), W.cat(8n, Nu.n16(), V(t), W.cat(8n, 8n, V(u), V(v))))), v, out.top(v, V(a), V(t), V(u), hv)) : {_ == want : Nat}
  %Equal.sym(Nat, v, Nat.add(t, Nat.add(c, d)), K.add.assoc(t, c, d)) : {_ == want : Nat}
  K.add.assoc(a, b, Nat.add(c, d))

# Base's popcount
# ---------------

def Sa(+w: Word(Nu.n32())) -> Word(Nu.n32()):
  Word.adc(Nu.n32(), w, Word.and(Nu.n32(), Word.shr(Nu.n32(), w), H.bits(1431655765)), True{}, True{})

def Sb(+w: Word(Nu.n32())) -> Word(Nu.n32()):
  Word.adc(Nu.n32(), Word.and(Nu.n32(), w, H.bits(858993459)), Word.and(Nu.n32(), Word.shr(Nu.n32(), Word.shr(Nu.n32(), w)), H.bits(858993459)), False{}, False{})

def Sc(+w: Word(Nu.n32())) -> Word(Nu.n32()):
  Word.and(Nu.n32(), Word.adc(Nu.n32(), w, Word.shr(Nu.n32(), Word.shr(Nu.n32(), Word.shr(Nu.n32(), Word.shr(Nu.n32(), w)))), False{}, False{}), H.bits(252645135))

def Sd1(+w: Word(Nu.n32())) -> Nat:
  Out(Word.mul(Nu.n32(), w, H.bits(16843009)))

def sa(+w: Word(Nu.n32())) -> {Sa(w) == Twos(8n, w) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Word.shr(Nu.n32(), w), Shr(Nu.n32(), w), shr.is(Nu.n32(), w)) : {Word.adc(Nu.n32(), w, Word.and(Nu.n32(), _, M5(8n)), True{}, True{}) == Twos(8n, w) : Word(Nu.n32())}
  a.ok(8n, w)

def sb(+w: Word(Nu.n32())) -> {Sb(Twos(8n, w)) == Fours(8n, w) : Word(Nu.n32())}:
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), Twos(8n, w), M3(8n)), Lo2(8n, w), b.lo(8n, w)) :
    {Word.add(Nu.n32(), _, Word.and(Nu.n32(), Word.shr(Nu.n32(), Word.shr(Nu.n32(), Twos(8n, w))), M3(8n))) == Fours(8n, w) : Word(Nu.n32())}
  %Equal.sym(Word(Nu.n32()), Word.and(Nu.n32(), Word.shr(Nu.n32(), Word.shr(Nu.n32(), Twos(8n, w))), M3(8n)), Hi2(8n, w), b.hi(8n, w)) :
    {Word.add(Nu.n32(), Lo2(8n, w), _) == Fours(8n, w) : Word(Nu.n32())}
  b.sum(8n, w)

def fours8.eq(w: Word(Nu.n32())) -> {Fours(8n, w) == Fours8(4n, w) : Word(Nu.n32())}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def sd(w: Word(Nu.n32())) -> {Sd1(Eights(4n, w)) == Ones(Nu.n32(), w) : Nat}:
  match w:
    case WCon{+a0, WCon{+a1, WCon{+a2, WCon{+a3, WCon{+a4, WCon{+a5, WCon{+a6, WCon{+a7,
         WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7,
         WCon{+c0, WCon{+c1, WCon{+c2, WCon{+c3, WCon{+c4, WCon{+c5, WCon{+c6, WCon{+c7,
         WCon{+d0, WCon{+d1, WCon{+d2, WCon{+d3, WCon{+d4, WCon{+d5, WCon{+d6, WCon{+d7, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      +wa = {WCon{a0, WCon{a1, WCon{a2, WCon{a3, WCon{a4, WCon{a5, WCon{a6, WCon{a7, WNil{}}}}}}}}} : Word(8n)}
      +wb = {WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WNil{}}}}}}}}} : Word(8n)}
      +wc = {WCon{c0, WCon{c1, WCon{c2, WCon{c3, WCon{c4, WCon{c5, WCon{c6, WCon{c7, WNil{}}}}}}}}} : Word(8n)}
      +wd = {WCon{d0, WCon{d1, WCon{d2, WCon{d3, WCon{d4, WCon{d5, WCon{d6, WCon{d7, WNil{}}}}}}}}} : Word(8n)}
      +na = Ones(8n, wa)
      +nb = Ones(8n, wb)
      +nc = Ones(8n, wc)
      +nd = Ones(8n, wd)
      %Equal.sym(Word(8n), W.cat(8n, 0n, V(nd), WNil{}), V(nd), cat.nil8(V(nd))) :
        {Sd1(W.cat(8n, Nu.n24(), V(na), W.cat(8n, Nu.n16(), V(nb), W.cat(8n, 8n, V(nc), _)))) == Ones(Nu.n32(), W.cat(8n, Nu.n24(), wa, W.cat(8n, Nu.n16(), wb, W.cat(8n, 8n, wc, wd)))) : Nat}
      %Equal.sym(Nat, Ones(Nu.n32(), W.cat(8n, Nu.n24(), wa, W.cat(8n, Nu.n16(), wb, W.cat(8n, 8n, wc, wd)))), Nat.add(na, Ones(Nu.n24(), W.cat(8n, Nu.n16(), wb, W.cat(8n, 8n, wc, wd)))),
        ones.append(8n, Nu.n24(), wa, W.cat(8n, Nu.n16(), wb, W.cat(8n, 8n, wc, wd)))) : {Sd1(W.cat(8n, Nu.n24(), V(na), W.cat(8n, Nu.n16(), V(nb), W.cat(8n, 8n, V(nc), V(nd))))) == _ : Nat}
      %Equal.sym(Nat, Ones(Nu.n24(), W.cat(8n, Nu.n16(), wb, W.cat(8n, 8n, wc, wd))), Nat.add(nb, Ones(Nu.n16(), W.cat(8n, 8n, wc, wd))),
        ones.append(8n, Nu.n16(), wb, W.cat(8n, 8n, wc, wd))) : {Sd1(W.cat(8n, Nu.n24(), V(na), W.cat(8n, Nu.n16(), V(nb), W.cat(8n, 8n, V(nc), V(nd))))) == Nat.add(na, _) : Nat}
      %Equal.sym(Nat, Ones(Nu.n16(), W.cat(8n, 8n, wc, wd)), Nat.add(nc, nd), ones.append(8n, 8n, wc, wd)) :
        {Sd1(W.cat(8n, Nu.n24(), V(na), W.cat(8n, Nu.n16(), V(nb), W.cat(8n, 8n, V(nc), V(nd))))) == Nat.add(na, Nat.add(nb, _)) : Nat}
      product(na, nb, nc, nd, ones.le(8n, wa), ones.le(8n, wb), ones.le(8n, wc), ones.le(8n, wd))

def popcount.is(w: Word(Nu.n32())) -> {U32.popcount(U32{w}) == Sd1(Sc(Sb(Sa(w)))) : Nat}:
  {==}

def popcount.w(+w: Word(Nu.n32())) -> {U32.popcount(U32{w}) == Ones(Nu.n32(), w) : Nat}:
  %Equal.sym(Nat, U32.popcount(U32{w}), Sd1(Sc(Sb(Sa(w)))), popcount.is(w)) : {_ == Ones(Nu.n32(), w) : Nat}
  %Equal.sym(Word(Nu.n32()), Sa(w), Twos(8n, w), sa(w)) : {Sd1(Sc(Sb(_))) == Ones(Nu.n32(), w) : Nat}
  %Equal.sym(Word(Nu.n32()), Sb(Twos(8n, w)), Fours(8n, w), sb(w)) : {Sd1(Sc(_)) == Ones(Nu.n32(), w) : Nat}
  %Equal.sym(Word(Nu.n32()), Fours(8n, w), Fours8(4n, w), fours8.eq(w)) : {Sd1(Sc(_)) == Ones(Nu.n32(), w) : Nat}
  %Equal.sym(Word(Nu.n32()), Sc(Fours8(4n, w)), Eights(4n, w), c.ok(4n, w)) : {Sd1(_) == Ones(Nu.n32(), w) : Nat}
  sd(w)

# Numbers up to the width
# -----------------------

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def le.twice(+n: Nat) -> {Nat.is_le(2n+n, Nat.double(1n+n)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.double(n), Nat.add(n, n), Q.twice(n)) : {Nat.is_le(n, _) == True{} : Bool}
  K.le.add(n, n)

def wide(n: Nat) -> {N.fits(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+p):
      N.fits.le(2n+p, 2n+p, Nat.double(1n+p), le.twice(p), Q.fits.double(1n+p, 1n+p, wide(1n+p)))

def small(+n: Nat, +m: Nat, +h: {Nat.is_le(m, n) == True{} : Bool}) -> {N.fits(n, m) == True{} : Bool}:
  N.fits.le(n, m, n, h, wide(n))

def popcnt.is(n: Nat, w: Word(n)) -> {In.Int.popcnt(n, w) == N.from(n, Ones(n, w)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Word(p), In.Int.popcnt(p, t), N.from(p, Ones(p, t)), popcnt.is(p, t)) : {Word.shr.pad(p, _) == N.from(1n+p, Ones(p, t)) : Word(1n+p)}
      Q.pad1(Ones(p, t), p, small(p, Ones(p, t), ones.le(p, t)))
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(p), In.Int.popcnt(p, t), N.from(p, Ones(p, t)), popcnt.is(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, _)) == N.from(1n+p, 1n+Ones(p, t)) : Word(1n+p)}
      Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, x), Word.shr.pad(p, N.from(p, Ones(p, t))), N.from(1n+p, Ones(p, t)), Q.pad1(Ones(p, t), p, small(p, Ones(p, t), ones.le(p, t))))

# The count of the low 0 bits
# ---------------------------

def Tz(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{True{}, _}:
      0n
    case 1n+p WCon{False{}, t}:
      1n+Tz(p, t)

def tz.le(n: Nat, w: Word(n)) -> {Nat.is_le(Tz(n, w), n) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+p WCon{False{}, t}:
      tz.le(p, t)

def ctz.is(n: Nat, w: Word(n)) -> {In.Int.ctz(n, w) == N.from(n, Tz(n, w)) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Word(p), In.Int.ctz(p, t), N.from(p, Tz(p, t)), ctz.is(p, t)) : {Word.inc(1n+p, Word.shr.pad(p, _)) == N.from(1n+p, 1n+Tz(p, t)) : Word(1n+p)}
      Equal.cong(Word(1n+p), Word(1n+p), x => Word.inc(1n+p, x), Word.shr.pad(p, N.from(p, Tz(p, t))), N.from(1n+p, Tz(p, t)), Q.pad1(Tz(p, t), p, small(p, Tz(p, t), tz.le(p, t))))

def tz.cat(n: Nat, +m: Nat, x: Word(n)) -> {Tz(Nat.add(n, 1n+m), W.cat(n, 1n+m, x, WCon{True{}, Word.zero(m)})) == Tz(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Tz(Nat.add(p, 1n+m), W.cat(p, 1n+m, t, WCon{True{}, Word.zero(m)})), Tz(p, t), tz.cat(p, m, t))

def none.both(n: Nat, w: Word(n)) -> {Ones(n, Word.and(n, Word.not(n, w), w)) == 0n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+p WCon{True{}, t}:
      none.both(p, t)
    case 1n+p WCon{False{}, t}:
      none.both(p, t)

def below(n: Nat, w: Word(n)) -> {Ones(n, Word.and(n, Word.not(n, w), Word.adc(n, w, Word.zero(n), True{}, False{}))) == Tz(n, w) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{True{}, +t}:
      %Equal.sym(Word(p), Word.adc(p, t, Word.zero(p), True{}, True{}), t, W.sbc.zero(p, t)) : {Ones(p, Word.and(p, Word.not(p, t), _)) == 0n : Nat}
      none.both(p, t)
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Ones(p, Word.and(p, Word.not(p, t), Word.adc(p, t, Word.zero(p), True{}, False{}))), Tz(p, t), below(p, t))

def Less(+w: Word(Nu.n32())) -> Word(Nu.n32()):
  Word.and(Nu.n32(), Word.not(Nu.n32(), w), Word.adc(Nu.n32(), w, H.bits(1), True{}, True{}))

def less.ones(w: Word(Nu.n32())) -> {Ones(Nu.n32(), Less(w)) == Tz(Nu.n32(), w) : Nat}:
  match w:
    case WCon{True{}, +t}:
      %Equal.sym(Word(Nu.n31()), Word.adc(Nu.n31(), t, Word.zero(Nu.n31()), True{}, True{}), t, W.sbc.zero(Nu.n31(), t)) : {Ones(Nu.n31(), Word.and(Nu.n31(), Word.not(Nu.n31(), t), _)) == 0n : Nat}
      none.both(Nu.n31(), t)
    case WCon{False{}, +t}:
      Equal.cong(Nat, Nat, k => 1n+k, Ones(Nu.n31(), Word.and(Nu.n31(), Word.not(Nu.n31(), t), Word.adc(Nu.n31(), t, Word.zero(Nu.n31()), True{}, False{}))), Tz(Nu.n31(), t), below(Nu.n31(), t))

def ctz.w(+w: Word(Nu.n32())) -> {U32.ctz(U32{w}) == Tz(Nu.n32(), w) : Nat}:
  %Equal.sym(Nat, U32.popcount(U32{Less(w)}), Ones(Nu.n32(), Less(w)), popcount.w(Less(w))) : {_ == Tz(Nu.n32(), w) : Nat}
  less.ones(w)

# The length of a number
# ----------------------

def Len.if(k: Nat, b: Bool) -> Nat:
  match k b:
    case 0n False{}:
      0n
    case 0n True{}:
      1n
    case 1n+p _:
      2n+p

def Len(n: Nat, w: Word(n)) -> Nat:
  match n w:
    case 0n WNil{}:
      0n
    case 1n+p WCon{b, t}:
      Len.if(Len(p, t), b)

def len.if.le(k: Nat, b: Bool, +p: Nat, h: {Nat.is_le(k, p) == True{} : Bool}) -> {Nat.is_le(Len.if(k, b), 1n+p) == True{} : Bool}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      K.le.of_zero(p)
    case 1n+_ _:
      h

def len.le(n: Nat, w: Word(n)) -> {Nat.is_le(Len(n, w), n) == True{} : Bool}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{b, +t}:
      len.if.le(Len(p, t), b, p, len.le(p, t))

def len.pred(k: Nat, b: Bool) -> {pred(Len.if(k, b)) == k : Nat}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ _:
      {==}

def len.back(k: Nat, c: Bool) -> {Len.if(pred(Len.if(k, c)), c) == Len.if(k, c) : Nat}:
  match k c:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ _:
      {==}

def len.hd(n: Nat, t: Word(n)) -> {Len.if(pred(Len(n, t)), Hd(n, t)) == Len(n, t) : Nat}:
  match n t:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+c, +u}:
      len.back(Len(p, u), c)

def len.shr(n: Nat, w: Word(n)) -> {Len(n, Shr(n, w)) == pred(Len(n, w)) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Nat, Len(p, Shr(p, t)), pred(Len(p, t)), len.shr(p, t)) : {Len.if(_, Hd(p, t)) == pred(Len.if(Len(p, t), b)) : Nat}
      %Equal.sym(Nat, Len.if(pred(Len(p, t)), Hd(p, t)), Len(p, t), len.hd(p, t)) : {_ == pred(Len.if(Len(p, t), b)) : Nat}
      Equal.sym(Nat, pred(Len.if(Len(p, t), b)), Len(p, t), len.pred(Len(p, t), b))

def Le32(u: U32) -> Nat:
  Len(Nu.n32(), H.bits(u))

def Less.by(l: Nat, s: Nat) -> Nat:
  match s:
    case 0n:
      l
    case 1n+p:
      pred(Less.by(l, p))

def len.one(u: U32) -> {Le32(U32.shr(u)) == pred(Le32(u)) : Nat}:
  match u:
    case U32{+w}:
      %Equal.sym(Word(Nu.n32()), Word.shr(Nu.n32(), w), Shr(Nu.n32(), w), shr.is(Nu.n32(), w)) : {Len(Nu.n32(), _) == pred(Len(Nu.n32(), w)) : Nat}
      len.shr(Nu.n32(), w)

def len.shrn(+u: U32, s: Nat) -> {Le32(U32.shrn(u, s)) == Less.by(Le32(u), s) : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Nat, Le32(U32.shr(U32.shrn(u, p))), pred(Le32(U32.shrn(u, p))), len.one(U32.shrn(u, p))) : {_ == pred(Less.by(Le32(u), p)) : Nat}
      Equal.cong(Nat, Nat, k => pred(k), Le32(U32.shrn(u, p)), Less.by(Le32(u), p), len.shrn(u, p))

def Sign(k: Nat) -> Cmp:
  match k:
    case 0n:
      EQ{}
    case 1n+_:
      GT{}

def sign.fin(k: Nat, b: Bool) -> {Word.cmp.fin(b, False{}, Sign(k)) == Sign(Len.if(k, b)) : Cmp}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ _:
      {==}

def sign.is(n: Nat, w: Word(n)) -> {Word.cmp(n, w, Word.zero(n)) == Sign(Len(n, w)) : Cmp}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      %Equal.sym(Cmp, Word.cmp(p, t, Word.zero(p)), Sign(Len(p, t)), sign.is(p, t)) : {Word.cmp.fin(b, False{}, _) == Sign(Len.if(Len(p, t), b)) : Cmp}
      sign.fin(Len(p, t), b)

def Some.bits(k: Nat) -> Bool:
  Bool.not(Cmp.is_eq(Sign(k)))

def ne.is(u: U32) -> {U32.is_ne(u, 0) == Some.bits(Le32(u)) : Bool}:
  match u:
    case U32{+w}:
      Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), Word.cmp(Nu.n32(), w, Word.zero(Nu.n32())), Sign(Len(Nu.n32(), w)), sign.is(Nu.n32(), w))

def Pow(k: Nat) -> Nat:
  match k:
    case 0n:
      1n
    case 1n+p:
      Nat.double(Pow(p))

def pow.is(p: Nat, h: {Nat.is_le(p, 4n) == True{} : Bool}) -> {U32.to_nat(U32.shln(1, p)) == Pow(p) : Nat}:
  match p:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n:
      {==}
    case 3n:
      {==}
    case 4n:
      {==}
    case 5n+(+q):
      K.ff({U32.to_nat(U32.shln(1, 5n+q)) == Pow(5n+q) : Nat}, h)

def by.pred(l: Nat, s: Nat) -> {pred(Less.by(l, s)) == Less.by(pred(l), s) : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => pred(k), pred(Less.by(l, p)), Less.by(pred(l), p), by.pred(l, p))

def by.none(l: Nat, s: Nat, e: {Less.by(l, s) == 0n : Nat}) -> {Nat.is_le(l, s) == True{} : Bool}:
  match l s:
    case 0n +p:
      K.le.of_zero(p)
    case 1n+(+q) 0n:
      K.zero.succ({False{} == True{} : Bool}, q, Equal.sym(Nat, 1n+q, 0n, e))
    case 1n+(+q) 1n+(+p):
      by.none(q, p, (%by.pred(1n+q, p) : {_ == 0n : Nat}; e))

def by.zero(s: Nat) -> {Less.by(0n, s) == 0n : Nat}:
  match s:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => pred(k), Less.by(0n, p), 0n, by.zero(p))

def by.some(l: Nat, s: Nat, +k: Nat, e: {Less.by(l, s) == 1n+k : Nat}) -> {l == Nat.add(s, 1n+k) : Nat}:
  match l s:
    case +q 0n:
      e
    case 0n 1n+(+p):
      K.zero.succ({0n == 1n+Nat.add(p, 1n+k) : Nat}, k, (%by.zero(1n+p) : {_ == 1n+k : Nat}; e))
    case 1n+(+q) 1n+(+p):
      Equal.cong(Nat, Nat, x => 1n+x, q, Nat.add(p, 1n+k), by.some(q, p, k, (%by.pred(1n+q, p) : {_ == 1n+k : Nat}; e)))

def le.cut(s: Nat, +a: Nat, +b: Nat, h: {Nat.is_le(Nat.add(s, a), Nat.add(s, b)) == True{} : Bool}) -> {Nat.is_le(a, b) == True{} : Bool}:
  match s:
    case 0n:
      h
    case 1n+p:
      le.cut(p, a, b, h)

def Step(+p: Nat, +u: U32, +b: Nat, +s: Nat, +c: Bool) -> Nat:
  +t = Nat.mul(s, U32.to_nat(Bool.to_u32(c)))
  U32.log2.go(p, U32.shrn(u, t), Nat.add(b, t))

def Prev(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Pow(p)

def step.is(+p: Nat, +u: U32, +b: Nat, +s: Nat, +d: Nat, +hs: {U32.to_nat(U32.shln(1, p)) == s : Nat}, +e: {Less.by(Le32(u), s) == d : Nat}) -> {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, Some.bits(d)) : Nat}:
  %e : {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, Some.bits(_)) : Nat}
  %len.shrn(u, s) : {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, Some.bits(_)) : Nat}
  %ne.is(U32.shrn(u, s)) : {U32.log2.go(1n+p, u, b) == Step(p, u, b, s, _) : Nat}
  %hs : {U32.log2.go(1n+p, u, b) == Step(p, u, b, _, U32.is_ne(U32.shrn(u, _), 0)) : Nat}
  {==}

def log.last(l: Nat, +b: Nat, h: {Nat.is_le(l, 1n) == True{} : Bool}) -> {b == Nat.add(b, pred(l)) : Nat}:
  match l:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b))
    case 1n:
      Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b))
    case 2n+(+p):
      K.ff({b == Nat.add(b, 1n+p) : Nat}, h)

def log.go(k: Nat, +u: U32, +b: Nat, d: Nat, +e: {Less.by(Le32(u), Prev(k)) == d : Nat}, +h: {Nat.is_le(Le32(u), Pow(k)) == True{} : Bool}, +g: {Nat.is_le(k, 5n) == True{} : Bool}) ->
  {U32.log2.go(k, u, b) == Nat.add(b, pred(Le32(u))) : Nat}:
  match k d:
    case 0n _:
      log.last(Le32(u), b, h)
    case 1n+(+p) 0n:
      +s = Pow(p)
      +want = Nat.add(b, pred(Le32(u)))
      %Equal.sym(Nat, U32.log2.go(1n+p, u, b), Step(p, u, b, s, False{}), step.is(p, u, b, s, 0n, pow.is(p, g), e)) : {_ == want : Nat}
      %Equal.sym(Nat, Nat.mul(s, 0n), 0n, Li.mul.zero(s)) : {U32.log2.go(p, U32.shrn(u, _), Nat.add(b, _)) == want : Nat}
      %Equal.sym(Nat, Nat.add(b, 0n), b, K.add.zero(b)) : {U32.log2.go(p, u, _) == want : Nat}
      log.go(p, u, b, Less.by(Le32(u), Prev(p)), {==}, by.none(Le32(u), s, e), K.le.succ(p, 4n, g))
    case 1n+(+p) 1n+(+j):
      +s = Pow(p)
      +v = U32.shrn(u, s)
      +want = Nat.add(b, pred(Le32(u)))
      +lv = {Equal.trans(Nat, Le32(v), Less.by(Le32(u), s), 1n+j, len.shrn(u, s), e) : {Le32(v) == 1n+j : Nat}}
      +lu = {by.some(Le32(u), s, j, e) : {Le32(u) == Nat.add(s, 1n+j) : Nat}}
      %Equal.sym(Nat, U32.log2.go(1n+p, u, b), Step(p, u, b, s, True{}), step.is(p, u, b, s, 1n+j, pow.is(p, g), e)) : {_ == want : Nat}
      %Equal.sym(Nat, Nat.mul(s, 1n), s, Li.mul.one(s)) : {U32.log2.go(p, U32.shrn(u, _), Nat.add(b, _)) == want : Nat}
      %Equal.sym(Nat, U32.log2.go(p, v, Nat.add(b, s)), Nat.add(Nat.add(b, s), pred(Le32(v))),
        log.go(p, v, Nat.add(b, s), Less.by(Le32(v), Prev(p)), {==},
          (%Equal.sym(Nat, Le32(v), 1n+j, lv) : {Nat.is_le(_, s) == True{} : Bool};
           le.cut(s, 1n+j, s, (%lu : {Nat.is_le(_, Nat.add(s, s)) == True{} : Bool}; %Q.twice(s) : {Nat.is_le(Le32(u), _) == True{} : Bool}; h))),
          K.le.succ(p, 4n, g))) : {_ == want : Nat}
      %Equal.sym(Nat, Le32(v), 1n+j, lv) : {Nat.add(Nat.add(b, s), pred(_)) == want : Nat}
      %Equal.sym(Nat, Le32(u), Nat.add(s, 1n+j), lu) : {Nat.add(Nat.add(b, s), j) == Nat.add(b, pred(_)) : Nat}
      %Equal.sym(Nat, Nat.add(s, 1n+j), 1n+Nat.add(s, j), K.add.succ(s, j)) : {Nat.add(Nat.add(b, s), j) == Nat.add(b, pred(_)) : Nat}
      K.add.assoc(b, s, j)

def log2.is(+u: U32) -> {U32.log2(u) == pred(Le32(u)) : Nat}:
  log.go(5n, u, 0n, Less.by(Le32(u), Nu.n16()), {==}, len.le(Nu.n32(), H.bits(u)), {==})

# The count of the high 0 bits
# ----------------------------

def Aft(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      n
    case False{}:
      1n+n

def aft.up(b: Bool, -n: Nat) -> {1n+Aft(b, n) == Aft(b, 1n+n) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def push.none(b: Bool) -> {Tz(1n, Sd.Word.push(0n, b, WNil{})) == Aft(b, 0n) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def aft.len(b: Bool, +p: Nat) -> {Nat.add(Aft(b, p), Len.if(0n, b)) == 1n+p : Nat}:
  match b:
    case True{}:
      %Equal.sym(Nat, Nat.add(p, 1n), 1n+Nat.add(p, 0n), K.add.succ(p, 0n)) : {_ == 1n+p : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, K.add.zero(p))
    case False{}:
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(p, 0n), p, K.add.zero(p))

def push.all(n: Nat, +b: Bool, x: Word(n), h: {Tz(n, x) == n : Nat}) -> {Tz(1n+n, Sd.Word.push(n, b, x)) == Aft(b, n) : Nat}:
  match n x:
    case 0n WNil{}:
      push.none(b)
    case 1n+(+p) WCon{True{}, +t}:
      K.zero.succ({0n == Aft(b, 1n+p) : Nat}, p, h)
    case 1n+(+p) WCon{False{}, +t}:
      %Equal.sym(Nat, Tz(1n+p, Sd.Word.push(p, b, t)), Aft(b, p), push.all(p, b, t, K.succ.inj(Tz(p, t), p, h))) : {1n+_ == Aft(b, 1n+p) : Nat}
      aft.up(b, p)

def push.some(n: Nat, +b: Bool, x: Word(n), +k: Nat, h: {Nat.add(Tz(n, x), 1n+k) == n : Nat}) -> {Tz(1n+n, Sd.Word.push(n, b, x)) == Tz(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      K.zero.succ({Tz(1n, Sd.Word.push(0n, b, WNil{})) == 0n : Nat}, k, Equal.sym(Nat, 1n+k, 0n, h))
    case 1n+_ WCon{True{}, _}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      Equal.cong(Nat, Nat, x => 1n+x, Tz(1n+p, Sd.Word.push(p, b, t)), Tz(p, t), push.some(p, b, t, k, K.succ.inj(Nat.add(Tz(p, t), 1n+k), p, h)))

def rev.con(+p: Nat, +b: Bool, +x: Word(p), l: Nat, +h: {Nat.add(Tz(p, x), l) == p : Nat}) -> {Nat.add(Tz(1n+p, Sd.Word.push(p, b, x)), Len.if(l, b)) == 1n+p : Nat}:
  match l:
    case 0n:
      +h2 = {(%K.add.zero(Tz(p, x)) : {_ == p : Nat}; h) : {Tz(p, x) == p : Nat}}
      %Equal.sym(Nat, Tz(1n+p, Sd.Word.push(p, b, x)), Aft(b, p), push.all(p, b, x, h2)) : {Nat.add(_, Len.if(0n, b)) == 1n+p : Nat}
      aft.len(b, p)
    case 1n+(+k):
      %Equal.sym(Nat, Tz(1n+p, Sd.Word.push(p, b, x)), Tz(p, x), push.some(p, b, x, k, h)) : {Nat.add(_, 2n+k) == 1n+p : Nat}
      %Equal.sym(Nat, Nat.add(Tz(p, x), 2n+k), 1n+Nat.add(Tz(p, x), 1n+k), K.add.succ(Tz(p, x), 1n+k)) : {_ == 1n+p : Nat}
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Tz(p, x), 1n+k), p, h)

def rev.sum(n: Nat, w: Word(n)) -> {Nat.add(Tz(n, In.Int.rev(n, w)), Len(n, w)) == n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      rev.con(p, b, In.Int.rev(p, t), Len(p, t), rev.sum(p, t))

# On 64 bits
# ----------

def len.zero(m: Nat) -> {Len(m, Word.zero(m)) == 0n : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, k => Len.if(k, False{}), Len(p, Word.zero(p)), 0n, len.zero(p))

def len.cat(n: Nat, +m: Nat, x: Word(n)) -> {Len(Nat.add(n, m), W.cat(n, m, x, Word.zero(m))) == Len(n, x) : Nat}:
  match n x:
    case 0n WNil{}:
      len.zero(m)
    case 1n+(+p) WCon{+b, +t}:
      Equal.cong(Nat, Nat, k => Len.if(k, b), Len(Nat.add(p, m), W.cat(p, m, t, Word.zero(m))), Len(p, t), len.cat(p, m, t))

def len.or(k: Nat, b: Bool) -> {Len.if(k, Bool.or(b, True{})) == 1n+pred(Len.if(k, b)) : Nat}:
  match k b:
    case 0n False{}:
      {==}
    case 0n True{}:
      {==}
    case 1n+_ False{}:
      {==}
    case 1n+_ True{}:
      {==}

def len.odd(u: U32) -> {Le32(U32.or(u, 1)) == 1n+pred(Le32(u)) : Nat}:
  match u:
    case U32{WCon{+b, +t}}:
      %Equal.sym(Word(Nu.n31()), Word.or(Nu.n31(), t, Word.zero(Nu.n31())), t, W.or.zero(Nu.n31(), t)) : {Len.if(Len(Nu.n31(), _), Bool.or(b, True{})) == 1n+pred(Len.if(Len(Nu.n31(), t), b)) : Nat}
      len.or(Len(Nu.n31(), t), b)

def pred.le(l: Nat, h: {Nat.is_le(l, Nu.n32()) == True{} : Bool}) -> {Nat.is_le(pred(l), Nu.n31()) == True{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+_:
      h

def log2.le(+u: U32) -> {Nat.is_le(U32.log2(u), Nu.n31()) == True{} : Bool}:
  %Equal.sym(Nat, U32.log2(u), pred(Le32(u)), log2.is(u)) : {Nat.is_le(_, Nu.n31()) == True{} : Bool}
  pred.le(Le32(u), len.le(Nu.n32(), H.bits(u)))

def popcount.is_ones(u: U32) -> {U32.popcount(u) == Ones(Nu.n32(), H.bits(u)) : Nat}:
  match u:
    case U32{+w}:
      popcount.w(w)

def ctz.is_tz(u: U32) -> {U32.ctz(u) == Tz(Nu.n32(), H.bits(u)) : Nat}:
  match u:
    case U32{+w}:
      ctz.w(w)

def popcount.le(+u: U32) -> {Nat.is_le(U32.popcount(u), Nu.n32()) == True{} : Bool}:
  %Equal.sym(Nat, U32.popcount(u), Ones(Nu.n32(), H.bits(u)), popcount.is_ones(u)) : {Nat.is_le(_, Nu.n32()) == True{} : Bool}
  ones.le(Nu.n32(), H.bits(u))

def ctz.le(+u: U32) -> {Nat.is_le(U32.ctz(u), Nu.n32()) == True{} : Bool}:
  %Equal.sym(Nat, U32.ctz(u), Tz(Nu.n32(), H.bits(u)), ctz.is_tz(u)) : {Nat.is_le(_, Nu.n32()) == True{} : Bool}
  tz.le(Nu.n32(), H.bits(u))

def out64(+m: Nat, +h: {Nat.is_le(m, Nu.n32()) == True{} : Bool}) -> {N.from(Nu.n64(), m) == H.W64(0, U32.from_nat(m)) : Word(Nu.n64())}:
  Equal.sym(Word(Nu.n64()), H.W64(0, U32.from_nat(m)), N.from(Nu.n64(), m), Q.wide(m, small(Nu.n32(), m, h)))

def popcount(+u: U32) -> {In.Int.popcnt(Nu.n64(), H.W64(0, u)) == H.W64(0, U32.from_nat(U32.popcount(u))) : Word(Nu.n64())}:
  +w = H.bits(u)
  %Equal.sym(Nat, U32.popcount(u), Ones(Nu.n32(), w), popcount.is_ones(u)) : {In.Int.popcnt(Nu.n64(), H.W64(0, u)) == H.W64(0, U32.from_nat(_)) : Word(Nu.n64())}
  %out64(Ones(Nu.n32(), w), ones.le(Nu.n32(), w)) : {In.Int.popcnt(Nu.n64(), H.W64(0, u)) == _ : Word(Nu.n64())}
  %ones.cat(Nu.n32(), Nu.n32(), w) : {In.Int.popcnt(Nu.n64(), H.W64(0, u)) == N.from(Nu.n64(), _) : Word(Nu.n64())}
  popcnt.is(Nu.n64(), H.W64(0, u))

def ctz(+u: U32) -> {In.Int.ctz(Nu.n64(), H.W64(1, u)) == H.W64(0, U32.from_nat(U32.ctz(u))) : Word(Nu.n64())}:
  +w = H.bits(u)
  %Equal.sym(Nat, U32.ctz(u), Tz(Nu.n32(), w), ctz.is_tz(u)) : {In.Int.ctz(Nu.n64(), H.W64(1, u)) == H.W64(0, U32.from_nat(_)) : Word(Nu.n64())}
  %out64(Tz(Nu.n32(), w), tz.le(Nu.n32(), w)) : {In.Int.ctz(Nu.n64(), H.W64(1, u)) == _ : Word(Nu.n64())}
  %tz.cat(Nu.n32(), Nu.n31(), w) : {In.Int.ctz(Nu.n64(), H.W64(1, u)) == N.from(Nu.n64(), _) : Word(Nu.n64())}
  ctz.is(Nu.n64(), H.W64(1, u))

def xor.ones.sum(n: Nat, w: Word(n)) -> {Nat.add(N.to(n, Word.xor(n, W.ones(n), w)), 1n+N.to(n, w)) == Q.times2(n, 1n) : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{False{}, +t}:
      +a = N.to(p, Word.xor(p, W.ones(p), t))
      +b = N.to(p, t)
      %Q.times2.out(p, 1n) : {1n+Nat.add(Nat.double(a), 1n+Nat.double(b)) == _ : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(b)), 1n+Nat.add(Nat.double(a), Nat.double(b)), K.add.succ(Nat.double(a), Nat.double(b))) : {1n+_ == Nat.double(Q.times2(p, 1n)) : Nat}
      %Dou.double.add(a, b) : {2n+_ == Nat.double(Q.times2(p, 1n)) : Nat}
      %K.add.succ(a, b) : {Nat.double(_) == Nat.double(Q.times2(p, 1n)) : Nat}
      Equal.cong(Nat, Nat, m => Nat.double(m), Nat.add(a, 1n+b), Q.times2(p, 1n), xor.ones.sum(p, t))
    case 1n+(+p) WCon{True{}, +t}:
      +a = N.to(p, Word.xor(p, W.ones(p), t))
      +b = N.to(p, t)
      %Q.times2.out(p, 1n) : {Nat.add(Nat.double(a), 2n+Nat.double(b)) == _ : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(a), 2n+Nat.double(b)), 1n+Nat.add(Nat.double(a), 1n+Nat.double(b)), K.add.succ(Nat.double(a), 1n+Nat.double(b))) : {_ == Nat.double(Q.times2(p, 1n)) : Nat}
      %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(b)), 1n+Nat.add(Nat.double(a), Nat.double(b)), K.add.succ(Nat.double(a), Nat.double(b))) : {1n+_ == Nat.double(Q.times2(p, 1n)) : Nat}
      %Dou.double.add(a, b) : {2n+_ == Nat.double(Q.times2(p, 1n)) : Nat}
      %K.add.succ(a, b) : {Nat.double(_) == Nat.double(Q.times2(p, 1n)) : Nat}
      Equal.cong(Nat, Nat, m => Nat.double(m), Nat.add(a, 1n+b), Q.times2(p, 1n), xor.ones.sum(p, t))

def flip(+k: Nat, +t: Nat, +h: {Nat.is_le(k, Nu.n31()) == True{} : Bool}, +e: {Nat.add(t, 1n+k) == Nu.n64() : Nat}) -> {N.from(Nu.n64(), t) == H.W64(0, U32.xor(63, U32.from_nat(k))) : Word(Nu.n64())}:
  +hk = N.fits.le(6n, k, Nu.n31(), h, {==})
  +wk = N.from(6n, k)
  +wx = Word.xor(6n, W.ones(6n), wk)
  +m = N.to(6n, wx)
  +esum = {(%N.fits.eq(6n, k, hk) : {Nat.add(m, 1n+_) == Nu.n64() : Nat}; xor.ones.sum(6n, wk)) : {Nat.add(m, 1n+k) == Nu.n64() : Nat}}
  +et = Li.cancel(1n+k, t, m, Equal.trans(Nat, Nat.add(t, 1n+k), Nu.n64(), Nat.add(m, 1n+k), e, Equal.sym(Nat, Nat.add(m, 1n+k), Nu.n64(), esum)))
  +hm = Dou.fits.to(6n, wx)
  %Equal.sym(Nat, t, m, et) : {N.from(Nu.n64(), _) == H.W64(0, U32.xor(63, U32.from_nat(k))) : Word(Nu.n64())}
  %Equal.sym(U32, U32.from_nat(k), U32{N.from(Nu.n32(), k)}, N.u32.from(k)) : {N.from(Nu.n64(), m) == H.W64(0, U32.xor(63, _)) : Word(Nu.n64())}
  %pad.cat(6n, Nu.n26(), k, hk) : {N.from(Nu.n64(), m) == H.W64(0, U32.xor(63, U32{_})) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n32()), Word.xor(Nu.n32(), W.cat(6n, Nu.n26(), W.ones(6n), Word.zero(Nu.n26())), W.cat(6n, Nu.n26(), wk, Word.zero(Nu.n26()))),
    W.cat(6n, Nu.n26(), wx, Word.xor(Nu.n26(), Word.zero(Nu.n26()), Word.zero(Nu.n26()))),
    W.xor.cat(6n, Nu.n26(), W.ones(6n), wk, Word.zero(Nu.n26()), Word.zero(Nu.n26()))) : {N.from(Nu.n64(), m) == H.W64(0, U32{_}) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n26()), Word.xor(Nu.n26(), Word.zero(Nu.n26()), Word.zero(Nu.n26())), Word.zero(Nu.n26()), W.w.xor.zero(Nu.n26(), Word.zero(Nu.n26()))) :
    {N.from(Nu.n64(), m) == H.W64(0, U32{W.cat(6n, Nu.n26(), wx, _)}) : Word(Nu.n64())}
  %Q.inc.to(6n, wx) : {N.from(Nu.n64(), m) == H.W64(0, U32{W.cat(6n, Nu.n26(), _, Word.zero(Nu.n26()))}) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n32()), W.cat(6n, Nu.n26(), N.from(6n, m), Word.zero(Nu.n26())), N.from(Nu.n32(), m), pad.cat(6n, Nu.n26(), m, hm)) : {N.from(Nu.n64(), m) == H.W64(0, U32{_}) : Word(Nu.n64())}
  %N.u32.from(m) : {N.from(Nu.n64(), m) == H.W64(0, _) : Word(Nu.n64())}
  Equal.sym(Word(Nu.n64()), H.W64(0, U32.from_nat(m)), N.from(Nu.n64(), m), Q.wide(m, N.fits.more(6n, Nu.n26(), m, hm)))

def log2(+u: U32) -> {In.Int.clz(Nu.n64(), H.W64(0, U32.or(u, 1))) == H.W64(0, U32.xor(63, U32.from_nat(U32.log2(u)))) : Word(Nu.n64())}:
  +x = H.W64(0, U32.or(u, 1))
  +k = pred(Le32(u))
  +t = Tz(Nu.n64(), In.Int.rev(Nu.n64(), x))
  %Equal.sym(Nat, U32.log2(u), k, log2.is(u)) : {In.Int.clz(Nu.n64(), x) == H.W64(0, U32.xor(63, U32.from_nat(_))) : Word(Nu.n64())}
  %Equal.sym(Word(Nu.n64()), In.Int.clz(Nu.n64(), x), N.from(Nu.n64(), t), ctz.is(Nu.n64(), In.Int.rev(Nu.n64(), x))) : {_ == H.W64(0, U32.xor(63, U32.from_nat(k))) : Word(Nu.n64())}
  flip(k, t, pred.le(Le32(u), len.le(Nu.n32(), H.bits(u))),
    (%len.odd(u) : {Nat.add(t, _) == Nu.n64() : Nat}; %len.cat(Nu.n32(), Nu.n32(), H.bits(U32.or(u, 1))) : {Nat.add(t, _) == Nu.n64() : Nat}; rev.sum(Nu.n64(), x)))
