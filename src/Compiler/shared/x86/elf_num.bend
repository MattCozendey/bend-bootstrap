# Facts about X86: Nat/Word arithmetic helpers for ELF64 loading
# ==============================================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../../X86/shared/word.bend as XW
import ../../../X86/shared/memory.bend as XM
import ../../Module/impl.bend as Md
import ../wasm/kit.bend as K
import ../wasm/word.bend as W
import ../wasm/num.bend as N
import ../wasm/numop.bend as Q
import ../wasm/half.bend as H
import ../wasm/divide.bend as Dv
import ../wasm/sums.bend as Su
import ./word.bend as X

# Basic Nat helpers
# -----------------

def double.add(a: Nat, +b: Nat) -> {Nat.double(Nat.add(a, b)) == Nat.add(Nat.double(a), Nat.double(b)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => 2n+x, Nat.double(Nat.add(p, b)), Nat.add(Nat.double(p), Nat.double(b)), double.add(p, b))

def le.mono.l(+a: Nat, +b: Nat, +c: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.add(a, c), Nat.add(b, c)) == True{} : Bool}:
  %Equal.sym(Nat, Nat.add(a, c), Nat.add(c, a), K.add.comm(a, c)) : {Nat.is_le(_, Nat.add(b, c)) == True{} : Bool}
  %Equal.sym(Nat, Nat.add(b, c), Nat.add(c, b), K.add.comm(b, c)) : {Nat.is_le(Nat.add(c, a), _) == True{} : Bool}
  K.le.mono(c, a, b, h)

def le.double.mono(a: Nat, b: Nat, h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(Nat.double(a), Nat.double(b)) == True{} : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 0n:
      K.ff({Nat.is_le(2n+Nat.double(p), 0n) == True{} : Bool}, h)
    case 1n+p 1n+q:
      le.double.mono(p, q, h)

def le.double(n: Nat) -> {Nat.is_le(n, Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.le.trans(p, Nat.double(p), 1n+Nat.double(p), le.double(p), K.le.succ(Nat.double(p), Nat.double(p), K.le.refl(Nat.double(p))))

def to_nat.cat(n: Nat, +m: Nat, a: Word(n), +b: Word(m)) ->
  {Word.to_nat(Nat.add(n, m), W.cat(n, m, a, b)) == Nat.add(Word.to_nat(n, a), Q.times2(n, Word.to_nat(m, b))) : Nat}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      %Q.times2.out(p, Word.to_nat(m, b)) :
        {Nat.double(Word.to_nat(Nat.add(p, m), W.cat(p, m, t, b))) == Nat.add(Nat.double(Word.to_nat(p, t)), _) : Nat}
      Equal.trans(Nat, Nat.double(Word.to_nat(Nat.add(p, m), W.cat(p, m, t, b))),
        Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))),
        Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
        Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(Nat.add(p, m), W.cat(p, m, t, b)),
          Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), to_nat.cat(p, m, t, b)),
        double.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))))
    case 1n++p WCon{True{}, +t}:
      %Q.times2.out(p, Word.to_nat(m, b)) :
        {1n+Nat.double(Word.to_nat(Nat.add(p, m), W.cat(p, m, t, b))) == 1n+Nat.add(Nat.double(Word.to_nat(p, t)), _) : Nat}
      Equal.trans(Nat, 1n+Nat.double(Word.to_nat(Nat.add(p, m), W.cat(p, m, t, b))),
        1n+Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))),
        1n+Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
        Equal.cong(Nat, Nat, x => 1n+Nat.double(x), Word.to_nat(Nat.add(p, m), W.cat(p, m, t, b)),
          Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b))), to_nat.cat(p, m, t, b)),
        Equal.cong(Nat, Nat, x => 1n+x, Nat.double(Nat.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))),
          Nat.add(Nat.double(Word.to_nat(p, t)), Nat.double(Q.times2(p, Word.to_nat(m, b)))),
          double.add(Word.to_nat(p, t), Q.times2(p, Word.to_nat(m, b)))))

def zero.to_nat(n: Nat) -> {Word.to_nat(n, Word.zero(n)) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => Nat.double(x), Word.to_nat(p, Word.zero(p)), 0n, zero.to_nat(p))

def times2.succ(k: Nat, +p: Nat) -> {Q.times2(k, 1n+p) == Nat.add(Q.times2(k, 1n), Q.times2(k, p)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++q:
      %Q.times2.out(q, 1n+p) : {_ == Nat.add(Q.times2(1n+q, 1n), Q.times2(1n+q, p)) : Nat}
      %Q.times2.out(q, 1n) : {Nat.double(Q.times2(q, 1n+p)) == Nat.add(_, Q.times2(1n+q, p)) : Nat}
      %Q.times2.out(q, p) : {Nat.double(Q.times2(q, 1n+p)) == Nat.add(Nat.double(Q.times2(q, 1n)), _) : Nat}
      Equal.trans(Nat, Nat.double(Q.times2(q, 1n+p)), Nat.double(Nat.add(Q.times2(q, 1n), Q.times2(q, p))),
        Nat.add(Nat.double(Q.times2(q, 1n)), Nat.double(Q.times2(q, p))),
        Equal.cong(Nat, Nat, x => Nat.double(x), Q.times2(q, 1n+p), Nat.add(Q.times2(q, 1n), Q.times2(q, p)), times2.succ(q, p)),
        double.add(Q.times2(q, 1n), Q.times2(q, p)))

# Low 12-bit alignment and Page.round4k bounds
# --------------------------------------------

def lo12.carry.true(k: Nat, w: Word(k)) -> {W.out(k, w, W.ones(k), False{}, True{}) == True{} : Bool}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      lo12.carry.true(p, t)
    case 1n++p WCon{True{}, +t}:
      lo12.carry.true(p, t)

def lo12.carry(k: Nat, w: Word(k)) -> {W.out(k, w, W.ones(k), False{}, False{}) == Bool.not(W.is_zero(k, w)) : Bool}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      lo12.carry(p, t)
    case 1n++p WCon{True{}, +t}:
      lo12.carry.true(p, t)

def round4k.parts(+lo: Word(12n), +hi: Word(52n)) ->
  {XM.Page.round4k(W.cat(12n, 52n, lo, hi)) == W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, Bool.not(W.is_zero(12n, lo)))) : Word(64n)}:
  +c = W.out(12n, lo, W.ones(12n), False{}, False{})
  +ec = lo12.carry(12n, lo)
  +e1 = W.adc.cat(12n, 52n, lo, W.ones(12n), hi, Word.zero(52n), False{}, False{})
  +s_lo = Word.adc(12n, lo, W.ones(12n), False{}, False{})
  +s_hi = Word.adc(52n, hi, Word.zero(52n), False{}, c)
  %Equal.sym(Word(64n), Word.adc(64n, W.cat(12n, 52n, lo, hi), W.cat(12n, 52n, W.ones(12n), Word.zero(52n)), False{}, False{}), W.cat(12n, 52n, s_lo, s_hi), e1) :
    {Word.and(64n, _, W.cat(12n, 52n, Word.zero(12n), W.ones(52n))) == W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, Bool.not(W.is_zero(12n, lo)))) : Word(64n)}
  %Equal.sym(Word(64n), Word.and(64n, W.cat(12n, 52n, s_lo, s_hi), W.cat(12n, 52n, Word.zero(12n), W.ones(52n))), W.cat(12n, 52n, Word.and(12n, s_lo, Word.zero(12n)), Word.and(52n, s_hi, W.ones(52n))),
    W.and.cat(12n, 52n, s_lo, Word.zero(12n), s_hi, W.ones(52n))) :
    {_ == W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, Bool.not(W.is_zero(12n, lo)))) : Word(64n)}
  %Equal.sym(Word(12n), Word.and(12n, s_lo, Word.zero(12n)), Word.zero(12n), W.and.zero(12n, s_lo)) :
    {W.cat(12n, 52n, _, Word.and(52n, s_hi, W.ones(52n))) == W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, Bool.not(W.is_zero(12n, lo)))) : Word(64n)}
  %Equal.sym(Word(52n), Word.and(52n, s_hi, W.ones(52n)), s_hi, W.and.ones(52n, s_hi)) :
    {W.cat(12n, 52n, Word.zero(12n), _) == W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, Bool.not(W.is_zero(12n, lo)))) : Word(64n)}
  Equal.cong(Bool, Word(64n), b => W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, b)), c, Bool.not(W.is_zero(12n, lo)), ec)

def round4k.aligned(+hi: Word(52n)) -> {XM.Page.round4k(W.cat(12n, 52n, Word.zero(12n), hi)) == W.cat(12n, 52n, Word.zero(12n), hi) : Word(64n)}:
  Equal.trans(Word(64n), XM.Page.round4k(W.cat(12n, 52n, Word.zero(12n), hi)),
    W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, False{})),
    W.cat(12n, 52n, Word.zero(12n), hi),
    round4k.parts(Word.zero(12n), hi),
    Equal.cong(Word(52n), Word(64n), x => W.cat(12n, 52n, Word.zero(12n), x), Word.adc(52n, hi, Word.zero(52n), False{}, False{}), hi, X.adc.zero(52n, hi)))

def adc.true.is_inc(n: Nat, a: Word(n)) -> {Word.adc(n, a, Word.zero(n), False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, t, Word.zero(p), False{}, False{}), t, X.adc.zero(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, t, Word.zero(p), False{}, True{}), Word.inc(p, t), adc.true.is_inc(p, t))

def word.le.ones(k: Nat, w: Word(k)) -> {Nat.is_le(Word.to_nat(k, w), Word.to_nat(k, W.ones(k))) == True{} : Bool}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      +ih = word.le.ones(p, t)
      K.le.trans(Nat.double(Word.to_nat(p, t)), Nat.double(Word.to_nat(p, W.ones(p))), 1n+Nat.double(Word.to_nat(p, W.ones(p))),
        le.double.mono(Word.to_nat(p, t), Word.to_nat(p, W.ones(p)), ih),
        K.le.succ(Nat.double(Word.to_nat(p, W.ones(p))), Nat.double(Word.to_nat(p, W.ones(p))), K.le.refl(Nat.double(Word.to_nat(p, W.ones(p))))))
    case 1n++p WCon{True{}, +t}:
      le.double.mono(Word.to_nat(p, t), Word.to_nat(p, W.ones(p)), word.le.ones(p, t))

def zero.le(n: Nat) -> {Nat.is_le(0n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lo12.pos.go(k: Nat, w: Word(k), h: {W.is_zero(k, w) == False{} : Bool}) -> {Nat.is_le(1n, Word.to_nat(k, w)) == True{} : Bool}:
  match k w:
    case 0n WNil{}:
      K.ft({Nat.is_le(1n, 0n) == True{} : Bool}, h)
    case 1n++p WCon{True{}, +t}:
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{True{}, t}), 1n+Nat.double(Word.to_nat(p, t)), Q.to.bit(p, True{}, t)) : {Nat.is_le(1n, _) == True{} : Bool}
      zero.le(Nat.double(Word.to_nat(p, t)))
    case 1n++p WCon{False{}, +t}:
      K.le.trans(1n, Word.to_nat(p, t), Nat.double(Word.to_nat(p, t)), lo12.pos.go(p, t, h), le.double(Word.to_nat(p, t)))

def round4k.to_nat.if(z: Bool, +lo: Word(12n), +hi: Word(52n), +ez: {W.is_zero(12n, lo) == z : Bool}, hf: {N.full(52n, hi) == False{} : Bool}) ->
  K.P2({Nat.is_le(Word.to_nat(64n, W.cat(12n, 52n, lo, hi)), Word.to_nat(64n, XM.Page.round4k(W.cat(12n, 52n, lo, hi)))) == True{} : Bool},
       {Nat.is_le(Word.to_nat(64n, XM.Page.round4k(W.cat(12n, 52n, lo, hi))), Nat.add(Word.to_nat(64n, W.cat(12n, 52n, lo, hi)), 4095n)) == True{} : Bool}):
  match z:
    case True{}:
      +el = W.zero.eq(12n, lo, ez)
      %Equal.sym(Word(12n), lo, Word.zero(12n), el) :
        K.P2({Nat.is_le(Word.to_nat(64n, W.cat(12n, 52n, _, hi)), Word.to_nat(64n, XM.Page.round4k(W.cat(12n, 52n, _, hi)))) == True{} : Bool},
             {Nat.is_le(Word.to_nat(64n, XM.Page.round4k(W.cat(12n, 52n, _, hi))), Nat.add(Word.to_nat(64n, W.cat(12n, 52n, _, hi)), 4095n)) == True{} : Bool})
      %Equal.sym(Word(64n), XM.Page.round4k(W.cat(12n, 52n, Word.zero(12n), hi)), W.cat(12n, 52n, Word.zero(12n), hi), round4k.aligned(hi)) :
        K.P2({Nat.is_le(Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), hi)), Word.to_nat(64n, _)) == True{} : Bool},
             {Nat.is_le(Word.to_nat(64n, _), Nat.add(Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), hi)), 4095n)) == True{} : Bool})
      (K.le.refl(Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), hi))), K.le.add(Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), hi)), 4095n))
    case False{}:
      +a = Word.to_nat(12n, lo)
      +b = Word.to_nat(52n, hi)
      +er = {Equal.trans(Word(64n), XM.Page.round4k(W.cat(12n, 52n, lo, hi)),
        W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, Bool.not(W.is_zero(12n, lo)))),
        W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi)),
        round4k.parts(lo, hi),
        (%Equal.sym(Bool, W.is_zero(12n, lo), False{}, ez) : {W.cat(12n, 52n, Word.zero(12n), Word.adc(52n, hi, Word.zero(52n), False{}, Bool.not(_))) == W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi)) : Word(64n)};
         Equal.cong(Word(52n), Word(64n), x => W.cat(12n, 52n, Word.zero(12n), x), Word.adc(52n, hi, Word.zero(52n), False{}, True{}), Word.inc(52n, hi), adc.true.is_inc(52n, hi)))) :
        {XM.Page.round4k(W.cat(12n, 52n, lo, hi)) == W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi)) : Word(64n)}}
      %Equal.sym(Word(64n), XM.Page.round4k(W.cat(12n, 52n, lo, hi)), W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi)), er) :
        K.P2({Nat.is_le(Word.to_nat(64n, W.cat(12n, 52n, lo, hi)), Word.to_nat(64n, _)) == True{} : Bool},
             {Nat.is_le(Word.to_nat(64n, _), Nat.add(Word.to_nat(64n, W.cat(12n, 52n, lo, hi)), 4095n)) == True{} : Bool})
      +ew = to_nat.cat(12n, 52n, lo, hi)
      +einc = {Equal.trans(Nat, Word.to_nat(52n, Word.inc(52n, hi)), N.bump(N.full(52n, hi), b), 1n+b,
        N.inc.nat(52n, hi), Equal.cong(Bool, Nat, f => N.bump(f, b), N.full(52n, hi), False{}, hf)) : {Word.to_nat(52n, Word.inc(52n, hi)) == 1n+b : Nat}}
      +eh = {Equal.trans(Nat, Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi))),
        Nat.add(Word.to_nat(12n, Word.zero(12n)), Q.times2(12n, Word.to_nat(52n, Word.inc(52n, hi)))),
        Nat.add(4096n, Q.times2(12n, b)),
        to_nat.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi)),
        (%Equal.sym(Nat, Word.to_nat(12n, Word.zero(12n)), 0n, zero.to_nat(12n)) : {Nat.add(_, Q.times2(12n, Word.to_nat(52n, Word.inc(52n, hi)))) == Nat.add(4096n, Q.times2(12n, b)) : Nat};
         Equal.trans(Nat, Q.times2(12n, Word.to_nat(52n, Word.inc(52n, hi))), Q.times2(12n, 1n+b), Nat.add(4096n, Q.times2(12n, b)),
           Equal.cong(Nat, Nat, x => Q.times2(12n, x), Word.to_nat(52n, Word.inc(52n, hi)), 1n+b, einc),
           times2.succ(12n, b)))) :
        {Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi))) == Nat.add(4096n, Q.times2(12n, b)) : Nat}}
      %Equal.sym(Nat, Word.to_nat(64n, W.cat(12n, 52n, lo, hi)), Nat.add(a, Q.times2(12n, b)), ew) :
        K.P2({Nat.is_le(_, Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi)))) == True{} : Bool},
             {Nat.is_le(Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi))), Nat.add(_, 4095n)) == True{} : Bool})
      %Equal.sym(Nat, Word.to_nat(64n, W.cat(12n, 52n, Word.zero(12n), Word.inc(52n, hi))), Nat.add(4096n, Q.times2(12n, b)), eh) :
        K.P2({Nat.is_le(Nat.add(a, Q.times2(12n, b)), _) == True{} : Bool},
             {Nat.is_le(_, Nat.add(Nat.add(a, Q.times2(12n, b)), 4095n)) == True{} : Bool})
      (le.mono.l(a, 4096n, Q.times2(12n, b), K.le.trans(a, 4095n, 4096n, word.le.ones(12n, lo), {==})),
       (%Equal.sym(Nat, Nat.add(Nat.add(a, Q.times2(12n, b)), 4095n), Nat.add(a, Nat.add(Q.times2(12n, b), 4095n)), K.add.assoc(a, Q.times2(12n, b), 4095n)) :
          {Nat.is_le(Nat.add(4096n, Q.times2(12n, b)), _) == True{} : Bool};
        %Equal.sym(Nat, Nat.add(Q.times2(12n, b), 4095n), Nat.add(4095n, Q.times2(12n, b)), K.add.comm(Q.times2(12n, b), 4095n)) :
          {Nat.is_le(Nat.add(4096n, Q.times2(12n, b)), Nat.add(a, _)) == True{} : Bool};
        %K.add.assoc(a, 4095n, Q.times2(12n, b)) :
          {Nat.is_le(Nat.add(4096n, Q.times2(12n, b)), _) == True{} : Bool};
        le.mono.l(4096n, Nat.add(a, 4095n), Q.times2(12n, b),
          (%Equal.sym(Nat, Nat.add(a, 4095n), Nat.add(4095n, a), K.add.comm(a, 4095n)) : {Nat.is_le(4096n, _) == True{} : Bool};
           K.le.mono(4095n, 1n, a, lo12.pos.go(12n, lo, ez))))))

def round4k.to_nat(+w: Word(64n), hf: {N.full(52n, Sd.Word.high(12n, 52n, w)) == False{} : Bool}) ->
  K.P2({Nat.is_le(Word.to_nat(64n, w), Word.to_nat(64n, XM.Page.round4k(w))) == True{} : Bool},
       {Nat.is_le(Word.to_nat(64n, XM.Page.round4k(w)), Nat.add(Word.to_nat(64n, w), 4095n)) == True{} : Bool}):
  +lo = Sd.Word.low(12n, 52n, w)
  +hi = Sd.Word.high(12n, 52n, w)
  %W.cat.eta(12n, 52n, w) :
    K.P2({Nat.is_le(Word.to_nat(64n, _), Word.to_nat(64n, XM.Page.round4k(_))) == True{} : Bool},
         {Nat.is_le(Word.to_nat(64n, XM.Page.round4k(_)), Nat.add(Word.to_nat(64n, _), 4095n)) == True{} : Bool})
  round4k.to_nat.if(W.is_zero(12n, lo), lo, hi, {==}, hf)

# High 32 bits via repeated Nat.div(_, 256)
# -----------------------------------------

def half.iter(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n:
      x
    case 1n+p:
      half.iter(p, Q.half(x))

def half.iter.add(a: Nat, +b: Nat, +x: Nat) -> {half.iter(Nat.add(a, b), x) == half.iter(b, half.iter(a, x)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      half.iter.add(p, b, Q.half(x))

def half.decomp.bit(b: Bool, +r: Nat, +q: Nat, +x: Nat, e: {x == Q.bit(b, Nat.add(r, q)) : Nat}) ->
  {x == Nat.add(Q.bit(b, r), Nat.double(q)) : Nat}:
  match b:
    case False{}:
      Equal.trans(Nat, x, Nat.double(Nat.add(r, q)), Nat.add(Nat.double(r), Nat.double(q)), e, double.add(r, q))
    case True{}:
      Equal.trans(Nat, x, 1n+Nat.double(Nat.add(r, q)), 1n+Nat.add(Nat.double(r), Nat.double(q)), e,
        Equal.cong(Nat, Nat, y => 1n+y, Nat.double(Nat.add(r, q)), Nat.add(Nat.double(r), Nat.double(q)), double.add(r, q)))

def half.decomp(k: Nat, +x: Nat) -> {x == Nat.add(Word.to_nat(k, Sd.Word.from_nat(k, x)), Q.times2(k, half.iter(k, x))) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      +e1 = half.decomp(p, Q.half(x))
      +eh = Equal.sym(Nat, Q.bit(Q.odd(x), Q.half(x)), x, Q.halves(x))
      +fb = Q.from.half(x, p)
      +b = Q.odd(x)
      %Equal.sym(Word(1n+p), Sd.Word.from_nat(1n+p, x), WCon{b, Sd.Word.from_nat(p, Q.half(x))}, fb) :
        {x == Nat.add(Word.to_nat(1n+p, _), Q.times2(1n+p, half.iter(p, Q.half(x)))) : Nat}
      %Equal.sym(Nat, Word.to_nat(1n+p, WCon{b, Sd.Word.from_nat(p, Q.half(x))}), Q.bit(b, Word.to_nat(p, Sd.Word.from_nat(p, Q.half(x)))), Q.to.bit(p, b, Sd.Word.from_nat(p, Q.half(x)))) :
        {x == Nat.add(_, Q.times2(1n+p, half.iter(p, Q.half(x)))) : Nat}
      %Q.times2.out(p, half.iter(p, Q.half(x))) :
        {x == Nat.add(Q.bit(b, Word.to_nat(p, Sd.Word.from_nat(p, Q.half(x)))), _) : Nat}
      half.decomp.bit(b, Word.to_nat(p, Sd.Word.from_nat(p, Q.half(x))), Q.times2(p, half.iter(p, Q.half(x))), x,
        Equal.trans(Nat, x, Q.bit(b, Q.half(x)), Q.bit(b, Nat.add(Word.to_nat(p, Sd.Word.from_nat(p, Q.half(x))), Q.times2(p, half.iter(p, Q.half(x))))),
          eh, Equal.cong(Nat, Nat, y => Q.bit(b, y), Q.half(x), Nat.add(Word.to_nat(p, Sd.Word.from_nat(p, Q.half(x))), Q.times2(p, half.iter(p, Q.half(x)))), e1)))

def mul256.eq(q: Nat) -> {Q.times2(8n, q) == Nat.mul(q, 256n) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Nat, Q.times2(8n, 1n+p), Nat.add(256n, Q.times2(8n, p)), Nat.add(256n, Nat.mul(p, 256n)),
        times2.succ(8n, p),
        Equal.cong(Nat, Nat, x => Nat.add(256n, x), Q.times2(8n, p), Nat.mul(p, 256n), mul256.eq(p)))

def div256.is(+x: Nat) -> {Nat.div(x, 256n) == half.iter(8n, x) : Nat}:
  +q = half.iter(8n, x)
  +r = Word.to_nat(8n, Sd.Word.from_nat(8n, x))
  +eq = half.decomp(8n, x)
  +le = word.le.ones(8n, Sd.Word.from_nat(8n, x))
  +m = mul256.eq(q)
  K.p2.fst({Nat.div(x, 256n) == q : Nat}, {Nat.mod(x, 256n) == r : Nat},
    Dv.divmod.of(x, q, 255n, r,
      (Equal.trans(Nat, x, Nat.add(r, Q.times2(8n, q)), Nat.add(Nat.mul(q, 256n), r), eq,
         (%Equal.sym(Nat, Q.times2(8n, q), Nat.mul(q, 256n), m) : {Nat.add(r, _) == Nat.add(Nat.mul(q, 256n), r) : Nat};
          K.add.comm(r, Nat.mul(q, 256n)))),
       le)))

def word0.nil(w: Word(0n)) -> {w == WNil{} : Word(0n)}:
  match w:
    case WNil{}:
      {==}

def from_nat.cat.zero(+m: Nat, +x: Nat) -> {Sd.Word.from_nat(m, x) == W.cat(0n, m, Sd.Word.from_nat(0n, x), Sd.Word.from_nat(m, x)) : Word(m)}:
  %Equal.sym(Word(0n), Sd.Word.from_nat(0n, x), WNil{}, word0.nil(Sd.Word.from_nat(0n, x))) :
    {Sd.Word.from_nat(m, x) == W.cat(0n, m, _, Sd.Word.from_nat(m, x)) : Word(m)}
  {==}

def from_nat.cat(k: Nat, +m: Nat, +x: Nat) ->
  {Sd.Word.from_nat(Nat.add(k, m), x) == W.cat(k, m, Sd.Word.from_nat(k, x), Sd.Word.from_nat(m, half.iter(k, x))) : Word(Nat.add(k, m))}:
  match k:
    case 0n:
      from_nat.cat.zero(m, x)
    case 1n++p:
      +e1 = Q.from.half(x, Nat.add(p, m))
      +e2 = Q.from.half(x, p)
      %Equal.sym(Word(1n+Nat.add(p, m)), Sd.Word.from_nat(1n+Nat.add(p, m), x), WCon{Q.odd(x), Sd.Word.from_nat(Nat.add(p, m), Q.half(x))}, e1) :
        {_ == W.cat(1n+p, m, Sd.Word.from_nat(1n+p, x), Sd.Word.from_nat(m, half.iter(p, Q.half(x)))) : Word(1n+Nat.add(p, m))}
      %Equal.sym(Word(1n+p), Sd.Word.from_nat(1n+p, x), WCon{Q.odd(x), Sd.Word.from_nat(p, Q.half(x))}, e2) :
        {WCon{Q.odd(x), Sd.Word.from_nat(Nat.add(p, m), Q.half(x))} == W.cat(1n+p, m, _, Sd.Word.from_nat(m, half.iter(p, Q.half(x)))) : Word(1n+Nat.add(p, m))}
      W.con.eq(Nat.add(p, m), Q.odd(x), Sd.Word.from_nat(Nat.add(p, m), Q.half(x)),
        W.cat(p, m, Sd.Word.from_nat(p, Q.half(x)), Sd.Word.from_nat(m, half.iter(p, Q.half(x)))),
        from_nat.cat(p, m, Q.half(x)))

def div256.four(+x: Nat) -> {Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n) == half.iter(32n, x) : Nat}:
  +d1 = Nat.div(x, 256n)
  +h1 = half.iter(8n, x)
  +e1 = div256.is(x)
  +e2 = Equal.trans(Nat, Nat.div(d1, 256n), half.iter(8n, d1), half.iter(16n, x),
    div256.is(d1), Equal.trans(Nat, half.iter(8n, d1), half.iter(8n, h1), half.iter(16n, x),
      Equal.cong(Nat, Nat, y => half.iter(8n, y), d1, h1, e1), Equal.sym(Nat, half.iter(16n, x), half.iter(8n, h1), half.iter.add(8n, 8n, x))))
  +d2 = Nat.div(d1, 256n)
  +h2 = half.iter(16n, x)
  +e3 = Equal.trans(Nat, Nat.div(d2, 256n), half.iter(8n, d2), half.iter(24n, x),
    div256.is(d2), Equal.trans(Nat, half.iter(8n, d2), half.iter(8n, h2), half.iter(24n, x),
      Equal.cong(Nat, Nat, y => half.iter(8n, y), d2, h2, e2), Equal.sym(Nat, half.iter(24n, x), half.iter(8n, h2), half.iter.add(16n, 8n, x))))
  +d3 = Nat.div(d2, 256n)
  +h3 = half.iter(24n, x)
  Equal.trans(Nat, Nat.div(d3, 256n), half.iter(8n, d3), half.iter(32n, x),
    div256.is(d3), Equal.trans(Nat, half.iter(8n, d3), half.iter(8n, h3), half.iter(32n, x),
      Equal.cong(Nat, Nat, y => half.iter(8n, y), d3, h3, e3), Equal.sym(Nat, half.iter(32n, x), half.iter(8n, h3), half.iter.add(24n, 8n, x))))

def hi32.cat(+x: Nat) -> {H.W64(Md.Nat.hi32(x), U32.from_nat(x)) == Sd.Word.from_nat(64n, x) : Word(64n)}:
  +e_lo = Equal.cong(U32, Word(32n), u => H.bits(u), U32.from_nat(x), U32{Sd.Word.from_nat(32n, x)}, N.u32.from(x))
  +e_hi = Equal.trans(Word(32n), H.bits(Md.Nat.hi32(x)), Sd.Word.from_nat(32n, Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n)), Sd.Word.from_nat(32n, half.iter(32n, x)),
    Equal.cong(U32, Word(32n), u => H.bits(u), U32.from_nat(Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n)), U32{Sd.Word.from_nat(32n, Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n))}, N.u32.from(Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n))),
    Equal.cong(Nat, Word(32n), y => Sd.Word.from_nat(32n, y), Nat.div(Nat.div(Nat.div(Nat.div(x, 256n), 256n), 256n), 256n), half.iter(32n, x), div256.four(x)))
  %Equal.sym(Word(32n), H.bits(U32.from_nat(x)), Sd.Word.from_nat(32n, x), e_lo) :
    {W.cat(32n, 32n, _, H.bits(Md.Nat.hi32(x))) == Sd.Word.from_nat(64n, x) : Word(64n)}
  %Equal.sym(Word(32n), H.bits(Md.Nat.hi32(x)), Sd.Word.from_nat(32n, half.iter(32n, x)), e_hi) :
    {W.cat(32n, 32n, Sd.Word.from_nat(32n, x), _) == Sd.Word.from_nat(64n, x) : Word(64n)}
  Equal.sym(Word(64n), Sd.Word.from_nat(64n, x), W.cat(32n, 32n, Sd.Word.from_nat(32n, x), Sd.Word.from_nat(32n, half.iter(32n, x))), from_nat.cat(32n, 32n, x))

# Bss.memsz alignment and positivity (for n < 2^27)
# -------------------------------------------------

def and.le(k: Nat, a: Word(k), b: Word(k)) -> {Nat.is_le(Word.to_nat(k, Word.and(k, a, b)), Word.to_nat(k, a)) == True{} : Bool}:
  match k a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{_, +u}:
      le.double.mono(Word.to_nat(p, Word.and(p, t, u)), Word.to_nat(p, t), and.le(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u}:
      K.le.trans(Nat.double(Word.to_nat(p, Word.and(p, t, u))), Nat.double(Word.to_nat(p, t)), 1n+Nat.double(Word.to_nat(p, t)),
        le.double.mono(Word.to_nat(p, Word.and(p, t, u)), Word.to_nat(p, t), and.le(p, t, u)),
        K.le.succ(Nat.double(Word.to_nat(p, t)), Nat.double(Word.to_nat(p, t)), K.le.refl(Nat.double(Word.to_nat(p, t)))))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      le.double.mono(Word.to_nat(p, Word.and(p, t, u)), Word.to_nat(p, t), and.le(p, t, u))

def bits.and(a: U32, b: U32) -> {H.bits(U32.and(a, b)) == Word.and(32n, H.bits(a), H.bits(b)) : Word(32n)}:
  match a b:
    case U32{_} U32{_}:
      {==}

def bits.add(a: U32, b: U32) -> {H.bits(U32.add(a, b)) == Word.adc(32n, H.bits(a), H.bits(b), False{}, False{}) : Word(32n)}:
  match a b:
    case U32{_} U32{_}:
      {==}

def bss.aligned(+nu: U32) -> {Sd.Word.low(12n, 20n, H.bits(Md.Bss.memsz(nu))) == Word.zero(12n) : Word(12n)}:
  +x = U32.add(U32.shln(nu, 4n), 4095)
  +xw = H.bits(x)
  +xlo = Sd.Word.low(12n, 20n, xw)
  +xhi = Sd.Word.high(12n, 20n, xw)
  +ea = {Equal.trans(Word(32n), H.bits(U32.and(x, 4294963200)), Word.and(32n, xw, W.cat(12n, 20n, Word.zero(12n), W.ones(20n))), W.cat(12n, 20n, Word.zero(12n), xhi),
    bits.and(x, 4294963200),
    (%W.cat.eta(12n, 20n, xw) : {Word.and(32n, _, W.cat(12n, 20n, Word.zero(12n), W.ones(20n))) == W.cat(12n, 20n, Word.zero(12n), xhi) : Word(32n)};
     %Equal.sym(Word(32n), Word.and(32n, W.cat(12n, 20n, xlo, xhi), W.cat(12n, 20n, Word.zero(12n), W.ones(20n))),
       W.cat(12n, 20n, Word.and(12n, xlo, Word.zero(12n)), Word.and(20n, xhi, W.ones(20n))),
       W.and.cat(12n, 20n, xlo, Word.zero(12n), xhi, W.ones(20n))) : {_ == W.cat(12n, 20n, Word.zero(12n), xhi) : Word(32n)};
     %Equal.sym(Word(12n), Word.and(12n, xlo, Word.zero(12n)), Word.zero(12n), W.and.zero(12n, xlo)) :
       {W.cat(12n, 20n, _, Word.and(20n, xhi, W.ones(20n))) == W.cat(12n, 20n, Word.zero(12n), xhi) : Word(32n)};
     Equal.cong(Word(20n), Word(32n), y => W.cat(12n, 20n, Word.zero(12n), y), Word.and(20n, xhi, W.ones(20n)), xhi, W.and.ones(20n, xhi)))) :
    {H.bits(U32.and(x, 4294963200)) == W.cat(12n, 20n, Word.zero(12n), xhi) : Word(32n)}}
  +h20 = Sd.Word.high(12n, 20n, H.bits(1048576))
  +es = {Equal.trans(Word(32n), H.bits(Md.Bss.memsz(nu)), Word.adc(32n, W.cat(12n, 20n, Word.zero(12n), h20), H.bits(U32.and(x, 4294963200)), False{}, False{}),
    W.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, xhi, False{}, False{})),
    bits.add(1048576, U32.and(x, 4294963200)),
    (%Equal.sym(Word(32n), H.bits(U32.and(x, 4294963200)), W.cat(12n, 20n, Word.zero(12n), xhi), ea) :
       {Word.adc(32n, W.cat(12n, 20n, Word.zero(12n), h20), _, False{}, False{}) == W.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, xhi, False{}, False{})) : Word(32n)};
     W.adc.cat(12n, 20n, Word.zero(12n), Word.zero(12n), h20, xhi, False{}, False{}))) :
    {H.bits(Md.Bss.memsz(nu)) == W.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, xhi, False{}, False{})) : Word(32n)}}
  %Equal.sym(Word(32n), H.bits(Md.Bss.memsz(nu)), W.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, xhi, False{}, False{})), es) :
    {Sd.Word.low(12n, 20n, _) == Word.zero(12n) : Word(12n)}
  W.low.cat(12n, 20n, Word.zero(12n), Word.adc(20n, h20, xhi, False{}, False{}))

def inc.nonzero(k: Nat, w: Word(k), hf: {N.full(k, w) == False{} : Bool}) -> {W.is_zero(k, Word.inc(k, w)) == False{} : Bool}:
  match k w:
    case 0n WNil{}:
      K.ft({True{} == False{} : Bool}, hf)
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n++p WCon{True{}, +t}:
      inc.nonzero(p, t, hf)

def is_gt.cmp(c: Cmp, h: {Cmp.is_gt(c) == True{} : Bool}) -> {c == GT{} : Cmp}:
  match c:
    case GT{}:
      {==}
    case LT{}:
      K.ff({LT{} == GT{} : Cmp}, h)
    case EQ{}:
      K.ff({EQ{} == GT{} : Cmp}, h)

def cmp.ge.zero.fin(b: Bool, c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_ge(Word.cmp.fin(b, False{}, c)) == True{} : Bool}:
  match b c:
    case False{} LT{}:
      K.ff({False{} == True{} : Bool}, h)
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case True{} LT{}:
      K.ff({False{} == True{} : Bool}, h)
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      {==}

def cmp.ge.zero(k: Nat, w: Word(k)) -> {Cmp.is_ge(Word.cmp(k, w, Word.zero(k))) == True{} : Bool}:
  match k w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{+b, +t}:
      cmp.ge.zero.fin(b, Word.cmp(p, t, Word.zero(p)), cmp.ge.zero(p, t))

def zero.gt.fin(c: Cmp, h: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_gt(Word.cmp.fin(True{}, False{}, c)) == True{} : Bool}:
  match c:
    case LT{}:
      K.ff({False{} == True{} : Bool}, h)
    case EQ{}:
      {==}
    case GT{}:
      {==}

def zero.gt(k: Nat, w: Word(k), hz: {W.is_zero(k, w) == False{} : Bool}) -> {Cmp.is_gt(Word.cmp(k, w, Word.zero(k))) == True{} : Bool}:
  match k w:
    case 0n WNil{}:
      K.ft({False{} == True{} : Bool}, hz)
    case 1n++p WCon{False{}, +t}:
      +ih = zero.gt(p, t, hz)
      %Equal.sym(Cmp, Word.cmp(p, t, Word.zero(p)), GT{}, is_gt.cmp(Word.cmp(p, t, Word.zero(p)), ih)) :
        {Cmp.is_gt(Word.cmp.fin(False{}, False{}, _)) == True{} : Bool}
      {==}
    case 1n++p WCon{True{}, +t}:
      zero.gt.fin(Word.cmp(p, t, Word.zero(p)), cmp.ge.zero(p, t))

def high.pad12(w: Word(40n)) ->
  {Sd.Word.high(12n, 52n, Sd.Word.pad(40n, 24n, w)) == Sd.Word.pad(28n, 24n, Sd.Word.high(12n, 28n, w)) : Word(52n)}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, _}}}}}}}}}}}}:
      {==}

def full.pad(a: Nat, b: Nat, w: Word(a), hb: {Nat.is_le(1n, b) == True{} : Bool}) -> {N.full(Nat.add(a, b), Sd.Word.pad(a, b, w)) == False{} : Bool}:
  match a b w:
    case 0n 0n WNil{}:
      K.ff({N.full(0n, Word.zero(0n)) == False{} : Bool}, hb)
    case 0n 1n+_ WNil{}:
      {==}
    case 1n++p _ WCon{False{}, _}:
      {==}
    case 1n++p +b0 WCon{True{}, +t}:
      full.pad(p, b0, t, hb)

def high12.not_full(+x: Nat, hx: {N.fits(40n, x) == True{} : Bool}) ->
  {N.full(52n, Sd.Word.high(12n, 52n, Sd.Word.from_nat(64n, x))) == False{} : Bool}:
  +e1 = N.pad(x, 40n, 24n, hx)
  +w40 = N.from(40n, x)
  +eh = {Equal.trans(Word(52n), Sd.Word.high(12n, 52n, Sd.Word.from_nat(64n, x)),
    Sd.Word.high(12n, 52n, Sd.Word.pad(40n, 24n, w40)),
    Sd.Word.pad(28n, 24n, Sd.Word.high(12n, 28n, w40)),
    Equal.cong(Word(64n), Word(52n), z => Sd.Word.high(12n, 52n, z), Sd.Word.from_nat(64n, x), Sd.Word.pad(40n, 24n, w40), Equal.sym(Word(64n), Sd.Word.pad(40n, 24n, w40), Sd.Word.from_nat(64n, x), e1)),
    high.pad12(w40)) :
    {Sd.Word.high(12n, 52n, Sd.Word.from_nat(64n, x)) == Sd.Word.pad(28n, 24n, Sd.Word.high(12n, 28n, w40)) : Word(52n)}}
  %Equal.sym(Word(52n), Sd.Word.high(12n, 52n, Sd.Word.from_nat(64n, x)), Sd.Word.pad(28n, 24n, Sd.Word.high(12n, 28n, w40)), eh) :
    {N.full(52n, _) == False{} : Bool}
  full.pad(28n, 24n, Sd.Word.high(12n, 28n, w40), {==})

def pad.cat10(x: Word(10n), +y: Word(11n)) ->
  {Sd.Word.pad(21n, 1n, W.cat(10n, 11n, x, y)) == W.cat(10n, 12n, x, Sd.Word.pad(11n, 1n, y)) : Word(22n)}:
  match x:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}:
      {==}

def pad.cat20(x: Word(20n), +y: Word(11n)) ->
  {Sd.Word.pad(31n, 1n, W.cat(20n, 11n, x, y)) == W.cat(20n, 12n, x, Sd.Word.pad(11n, 1n, y)) : Word(32n)}:
  match x:
    case WCon{+b0, WCon{+b1, WCon{+b2, WCon{+b3, WCon{+b4, WCon{+b5, WCon{+b6, WCon{+b7, WCon{+b8, WCon{+b9, +t}}}}}}}}}}:
      Equal.cong(Word(22n), Word(32n),
        z => WCon{b0, WCon{b1, WCon{b2, WCon{b3, WCon{b4, WCon{b5, WCon{b6, WCon{b7, WCon{b8, WCon{b9, z}}}}}}}}}},
        Sd.Word.pad(21n, 1n, W.cat(10n, 11n, t, y)),
        W.cat(10n, 12n, t, Sd.Word.pad(11n, 1n, y)),
        pad.cat10(t, y))

def zero.adc(n: Nat, a: Word(n)) -> {Word.adc(n, Word.zero(n), a, False{}, False{}) == a : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, zero.adc(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, zero.adc(p, t))

def out.zero.l(n: Nat, a: Word(n)) -> {W.out(n, Word.zero(n), a, False{}, False{}) == False{} : Bool}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      out.zero.l(p, t)
    case 1n++p WCon{True{}, +t}:
      out.zero.l(p, t)

def adc.zero.true(n: Nat, a: Word(n)) -> {Word.adc(n, Word.zero(n), a, False{}, True{}) == Word.inc(n, a) : Word(n)}:
  match n a:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, zero.adc(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, Word.zero(p), t, False{}, True{}), Word.inc(p, t), adc.zero.true(p, t))

def adc.one.l(n: Nat, a: Word(1n+n)) -> {Word.adc(1n+n, WCon{True{}, Word.zero(n)}, a, False{}, False{}) == Word.inc(1n+n, a) : Word(1n+n)}:
  match a:
    case WCon{False{}, +t}:
      W.con.eq(n, True{}, Word.adc(n, Word.zero(n), t, False{}, False{}), t, zero.adc(n, t))
    case WCon{True{}, +t}:
      W.con.eq(n, False{}, Word.adc(n, Word.zero(n), t, False{}, True{}), Word.inc(n, t), adc.zero.true(n, t))

def inc.pad1.not_full(p: Nat, w: Word(1n+p)) -> {N.full(Nat.add(1n+p, 1n), Word.inc(Nat.add(1n+p, 1n), Sd.Word.pad(1n+p, 1n, w))) == False{} : Bool}:
  match w:
    case WCon{False{}, +t}:
      full.pad(p, 1n, t, {==})
    case WCon{True{}, _}:
      {==}

def bhi.gt_zero(+h11: Word(11n), c: Bool) ->
  {Cmp.is_gt(Word.cmp(12n, Word.adc(12n, Sd.Word.from_nat(12n, 1n), Word.adc(12n, Sd.Word.pad(11n, 1n, h11), Word.zero(12n), False{}, c), False{}, False{}), Word.zero(12n))) == True{} : Bool}:
  match c:
    case False{}:
      +e1 = X.adc.zero(12n, Sd.Word.pad(11n, 1n, h11))
      +e2 = adc.one.l(11n, Sd.Word.pad(11n, 1n, h11))
      %Equal.sym(Word(12n), Word.adc(12n, Sd.Word.pad(11n, 1n, h11), Word.zero(12n), False{}, False{}), Sd.Word.pad(11n, 1n, h11), e1) :
        {Cmp.is_gt(Word.cmp(12n, Word.adc(12n, Sd.Word.from_nat(12n, 1n), _, False{}, False{}), Word.zero(12n))) == True{} : Bool}
      %Equal.sym(Word(12n), Word.adc(12n, Sd.Word.from_nat(12n, 1n), Sd.Word.pad(11n, 1n, h11), False{}, False{}), Word.inc(12n, Sd.Word.pad(11n, 1n, h11)), e2) :
        {Cmp.is_gt(Word.cmp(12n, _, Word.zero(12n))) == True{} : Bool}
      zero.gt(12n, Word.inc(12n, Sd.Word.pad(11n, 1n, h11)), inc.nonzero(12n, Sd.Word.pad(11n, 1n, h11), full.pad(11n, 1n, h11, {==})))
    case True{}:
      +e1 = adc.true.is_inc(12n, Sd.Word.pad(11n, 1n, h11))
      +w12 = Word.inc(12n, Sd.Word.pad(11n, 1n, h11))
      +e2 = adc.one.l(11n, w12)
      %Equal.sym(Word(12n), Word.adc(12n, Sd.Word.pad(11n, 1n, h11), Word.zero(12n), False{}, True{}), w12, e1) :
        {Cmp.is_gt(Word.cmp(12n, Word.adc(12n, Sd.Word.from_nat(12n, 1n), _, False{}, False{}), Word.zero(12n))) == True{} : Bool}
      %Equal.sym(Word(12n), Word.adc(12n, Sd.Word.from_nat(12n, 1n), w12, False{}, False{}), Word.inc(12n, w12), e2) :
        {Cmp.is_gt(Word.cmp(12n, _, Word.zero(12n))) == True{} : Bool}
      zero.gt(12n, Word.inc(12n, w12), inc.nonzero(12n, w12, inc.pad1.not_full(10n, h11)))

def u32.gt.bits(u: U32) -> {U32.is_gt(u, 0) == Cmp.is_gt(Word.cmp(32n, H.bits(u), Word.zero(32n))) : Bool}:
  match u:
    case U32{_}:
      {==}

def bss.pos(+n: Nat, hn: {N.fits(27n, n) == True{} : Bool}) ->
  {U32.is_gt(Md.Bss.memsz(U32.from_nat(n)), 0) == True{} : Bool}:
  +nu = U32.from_nat(n)
  +fn_n = Q.times2(4n, n)
  +h31 = Q.fits.double(Q.times2(3n, n), 30n, Q.fits.double(Q.times2(2n, n), 29n, Q.fits.double(Q.times2(1n, n), 28n, Q.fits.double(n, 27n, hn))))
  +efn = {Equal.trans(U32, U32.shln(nu, 4n), U32.from_nat(fn_n), U32{N.from(32n, fn_n)}, Q.u32.shl(4n, n), N.u32.from(fn_n)) :
    {U32.shln(nu, 4n) == U32{N.from(32n, fn_n)} : U32}}
  +epad = Equal.sym(Word(32n), Sd.Word.pad(31n, 1n, N.from(31n, fn_n)), N.from(32n, fn_n), N.pad(fn_n, 31n, 1n, h31))
  +w31 = N.from(31n, fn_n)
  +h31_hi = Sd.Word.high(20n, 11n, w31)
  +h31_lo = Sd.Word.low(20n, 11n, w31)
  +e_fn_bits = {Equal.trans(Word(32n), H.bits(U32.shln(nu, 4n)), N.from(32n, fn_n), W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)),
    Equal.cong(U32, Word(32n), u => H.bits(u), U32.shln(nu, 4n), U32{N.from(32n, fn_n)}, efn),
    Equal.trans(Word(32n), N.from(32n, fn_n), Sd.Word.pad(31n, 1n, w31), W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)),
      epad,
      (%W.cat.eta(20n, 11n, w31) : {Sd.Word.pad(31n, 1n, _) == W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)) : Word(32n)};
       pad.cat20(h31_lo, h31_hi)))) :
    {H.bits(U32.shln(nu, 4n)) == W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)) : Word(32n)}}
  +x = U32.add(U32.shln(nu, 4n), 4095)
  +c20 = W.out(20n, h31_lo, Sd.Word.low(20n, 12n, H.bits(4095)), False{}, False{})
  +xlo = Word.adc(20n, h31_lo, Sd.Word.low(20n, 12n, H.bits(4095)), False{}, False{})
  +xhi = Word.adc(12n, Sd.Word.pad(11n, 1n, h31_hi), Word.zero(12n), False{}, c20)
  +ex = {Equal.trans(Word(32n), H.bits(x), Word.adc(32n, H.bits(U32.shln(nu, 4n)), W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4095)), Word.zero(12n)), False{}, False{}),
    W.cat(20n, 12n, xlo, xhi),
    bits.add(U32.shln(nu, 4n), 4095),
    (%Equal.sym(Word(32n), H.bits(U32.shln(nu, 4n)), W.cat(20n, 12n, h31_lo, Sd.Word.pad(11n, 1n, h31_hi)), e_fn_bits) :
       {Word.adc(32n, _, W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4095)), Word.zero(12n)), False{}, False{}) == W.cat(20n, 12n, xlo, xhi) : Word(32n)};
     W.adc.cat(20n, 12n, h31_lo, Sd.Word.low(20n, 12n, H.bits(4095)), Sd.Word.pad(11n, 1n, h31_hi), Word.zero(12n), False{}, False{}))) :
    {H.bits(x) == W.cat(20n, 12n, xlo, xhi) : Word(32n)}}
  +alo = Word.and(20n, xlo, Sd.Word.low(20n, 12n, H.bits(4294963200)))
  +eal = {Equal.trans(Word(32n), H.bits(U32.and(x, 4294963200)), Word.and(32n, H.bits(x), W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4294963200)), W.ones(12n))),
    W.cat(20n, 12n, alo, xhi),
    bits.and(x, 4294963200),
    (%Equal.sym(Word(32n), H.bits(x), W.cat(20n, 12n, xlo, xhi), ex) :
       {Word.and(32n, _, W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4294963200)), W.ones(12n))) == W.cat(20n, 12n, alo, xhi) : Word(32n)};
     %Equal.sym(Word(32n), Word.and(32n, W.cat(20n, 12n, xlo, xhi), W.cat(20n, 12n, Sd.Word.low(20n, 12n, H.bits(4294963200)), W.ones(12n))),
       W.cat(20n, 12n, alo, Word.and(12n, xhi, W.ones(12n))),
       W.and.cat(20n, 12n, xlo, Sd.Word.low(20n, 12n, H.bits(4294963200)), xhi, W.ones(12n))) : {_ == W.cat(20n, 12n, alo, xhi) : Word(32n)};
     Equal.cong(Word(12n), Word(32n), y => W.cat(20n, 12n, alo, y), Word.and(12n, xhi, W.ones(12n)), xhi, W.and.ones(12n, xhi)))) :
    {H.bits(U32.and(x, 4294963200)) == W.cat(20n, 12n, alo, xhi) : Word(32n)}}
  +bhi = Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, False{})
  +ebss = {Equal.trans(Word(32n), H.bits(Md.Bss.memsz(nu)), Word.adc(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), H.bits(U32.and(x, 4294963200)), False{}, False{}),
    W.cat(20n, 12n, alo, bhi),
    bits.add(1048576, U32.and(x, 4294963200)),
    (%Equal.sym(Word(32n), H.bits(U32.and(x, 4294963200)), W.cat(20n, 12n, alo, xhi), eal) :
       {Word.adc(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), _, False{}, False{}) == W.cat(20n, 12n, alo, bhi) : Word(32n)};
     %Equal.sym(Word(32n), Word.adc(32n, W.cat(20n, 12n, Word.zero(20n), Sd.Word.from_nat(12n, 1n)), W.cat(20n, 12n, alo, xhi), False{}, False{}),
       W.cat(20n, 12n, Word.adc(20n, Word.zero(20n), alo, False{}, False{}), Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, W.out(20n, Word.zero(20n), alo, False{}, False{}))),
       W.adc.cat(20n, 12n, Word.zero(20n), alo, Sd.Word.from_nat(12n, 1n), xhi, False{}, False{})) : {_ == W.cat(20n, 12n, alo, bhi) : Word(32n)};
     %Equal.sym(Word(20n), Word.adc(20n, Word.zero(20n), alo, False{}, False{}), alo, zero.adc(20n, alo)) :
       {W.cat(20n, 12n, _, Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, W.out(20n, Word.zero(20n), alo, False{}, False{}))) == W.cat(20n, 12n, alo, bhi) : Word(32n)};
     Equal.cong(Bool, Word(32n), k => W.cat(20n, 12n, alo, Word.adc(12n, Sd.Word.from_nat(12n, 1n), xhi, False{}, k)), W.out(20n, Word.zero(20n), alo, False{}, False{}), False{}, out.zero.l(20n, alo)))) :
    {H.bits(Md.Bss.memsz(nu)) == W.cat(20n, 12n, alo, bhi) : Word(32n)}}
  +hgt_hi = bhi.gt_zero(h31_hi, c20)
  %Equal.sym(Bool, U32.is_gt(Md.Bss.memsz(nu), 0), Cmp.is_gt(Word.cmp(32n, H.bits(Md.Bss.memsz(nu)), Word.zero(32n))), u32.gt.bits(Md.Bss.memsz(nu))) :
    {_ == True{} : Bool}
  %Equal.sym(Word(32n), H.bits(Md.Bss.memsz(nu)), W.cat(20n, 12n, alo, bhi), ebss) :
    {Cmp.is_gt(Word.cmp(32n, _, W.cat(20n, 12n, Word.zero(20n), Word.zero(12n)))) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(20n, 12n, alo, bhi), W.cat(20n, 12n, Word.zero(20n), Word.zero(12n))),
    W.seq(Word.cmp(12n, bhi, Word.zero(12n)), Word.cmp(20n, alo, Word.zero(20n))),
    W.cmp.cat(20n, 12n, alo, Word.zero(20n), bhi, Word.zero(12n))) : {Cmp.is_gt(_) == True{} : Bool}
  %Equal.sym(Cmp, Word.cmp(12n, bhi, Word.zero(12n)), GT{}, is_gt.cmp(Word.cmp(12n, bhi, Word.zero(12n)), hgt_hi)) :
    {Cmp.is_gt(W.seq(_, Word.cmp(20n, alo, Word.zero(20n)))) == True{} : Bool}
  {==}

