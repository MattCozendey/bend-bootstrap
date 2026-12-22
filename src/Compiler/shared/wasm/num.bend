# Facts about Wasm: naturals in n bits
# ====================================
#
# from(w, n) is the number n in w bits: exactly n when it fits, as Native's
# Nat.fits says. Sums, differences and shifts of numbers are numbers.

import Base
import ../../../Shared/shared.bend as Sd
import ./kit.bend as K
import ./word.bend as W

def from(+w: Nat, n: Nat) -> Word(w):
  Sd.Word.from_nat(w, n)

def to(w: Nat, x: Word(w)) -> Nat:
  Word.to_nat(w, x)

# w bits hold the number n
def fits(+w: Nat, +n: Nat) -> Bool:
  Nat.is_eq(Word.to_nat(w, Sd.Word.from_nat(w, n)), n)

def fits.eq(+w: Nat, +n: Nat, h: {fits(w, n) == True{} : Bool}) -> {to(w, from(w, n)) == n : Nat}:
  K.eq.nat(to(w, from(w, n)), n, h)

def eq.fits(+w: Nat, +n: Nat, h: {to(w, from(w, n)) == n : Nat}) -> {fits(w, n) == True{} : Bool}:
  %Equal.sym(Nat, to(w, from(w, n)), n, h) : {Nat.is_eq(_, n) == True{} : Bool}
  K.eq.refl(n)

def u32.from(n: Nat) -> {U32.from_nat(n) == U32{from(32n, n)} : U32}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(U32, U32, u => U32.inc(u), U32.from_nat(p), U32{from(32n, p)}, u32.from(p))

# One more
# --------

# whether one more than x is 0 again
def full(w: Nat, x: Word(w)) -> Bool:
  match w x:
    case 0n WNil{}:
      True{}
    case 1n+_ WCon{False{}, _}:
      False{}
    case 1n+p WCon{True{}, t}:
      full(p, t)

def bump(b: Bool, n: Nat) -> Nat:
  match b:
    case True{}:
      0n
    case False{}:
      1n+n

def bump.double(b: Bool, -n: Nat) -> {Nat.double(bump(b, n)) == bump(b, 1n+Nat.double(n)) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def inc.nat(w: Nat, x: Word(w)) -> {to(w, Word.inc(w, x)) == bump(full(w, x), to(w, x)) : Nat}:
  match w x:
    case 0n WNil{}:
      {==}
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n++p WCon{True{}, +t}:
      Equal.trans(Nat, Nat.double(to(p, Word.inc(p, t))), Nat.double(bump(full(p, t), to(p, t))), bump(full(p, t), 1n+Nat.double(to(p, t))),
        Equal.cong(Nat, Nat, n => Nat.double(n), to(p, Word.inc(p, t)), bump(full(p, t), to(p, t)), inc.nat(p, t)), bump.double(full(p, t), to(p, t)))

def bump.pred(b: Bool, +n: Nat, +m: Nat, h: {bump(b, n) == 1n+m : Nat}) -> K.P2({b == False{} : Bool}, {n == m : Nat}):
  match b:
    case True{}:
      K.zero.succ(K.P2({True{} == False{} : Bool}, {n == m : Nat}), m, h)
    case False{}:
      ({==}, K.succ.inj(n, m, h))

# one less fits, and is no word of ones
def fits.prev(+w: Nat, +n: Nat, h: {fits(w, 1n+n) == True{} : Bool}) -> K.P2({full(w, from(w, n)) == False{} : Bool}, {to(w, from(w, n)) == n : Nat}):
  bump.pred(full(w, from(w, n)), to(w, from(w, n)), n,
    Equal.trans(Nat, bump(full(w, from(w, n)), to(w, from(w, n))), to(w, Word.inc(w, from(w, n))), 1n+n,
      Equal.sym(Nat, to(w, Word.inc(w, from(w, n))), bump(full(w, from(w, n)), to(w, from(w, n))), inc.nat(w, from(w, n))), fits.eq(w, 1n+n, h)))

def fits.pred(+w: Nat, +n: Nat, h: {fits(w, 1n+n) == True{} : Bool}) -> {fits(w, n) == True{} : Bool}:
  eq.fits(w, n, K.p2.snd({full(w, from(w, n)) == False{} : Bool}, {to(w, from(w, n)) == n : Nat}, fits.prev(w, n, h)))

def fits.part(d: Nat, +w: Nat, +n: Nat, h: {fits(w, Nat.add(d, n)) == True{} : Bool}) -> {fits(w, n) == True{} : Bool}:
  match d:
    case 0n:
      h
    case 1n++e:
      fits.part(e, w, n, fits.pred(w, Nat.add(e, n), h))

# a smaller number fits too
def fits.le(+w: Nat, +a: Nat, +b: Nat, +e: {Nat.is_le(a, b) == True{} : Bool}, h: {fits(w, b) == True{} : Bool}) -> {fits(w, a) == True{} : Bool}:
  fits.part(Nat.sub(b, a), w, a,
    (%K.add.comm(a, Nat.sub(b, a)) : {fits(w, _) == True{} : Bool};
     %Equal.sym(Nat, Nat.add(a, Nat.sub(b, a)), b, K.le.sub(a, b, e)) : {fits(w, _) == True{} : Bool}; h : {fits(w, Nat.add(Nat.sub(b, a), a)) == True{} : Bool}))

def fits.add(+w: Nat, +a: Nat, +b: Nat, h: {fits(w, Nat.add(a, b)) == True{} : Bool}) -> {fits(w, a) == True{} : Bool}:
  fits.le(w, a, Nat.add(a, b), K.le.add(a, b), h)

# More bits
# ---------

def pad.inc(w: Nat, +k: Nat, x: Word(w), h: {full(w, x) == False{} : Bool}) -> {Sd.Word.pad(w, k, Word.inc(w, x)) == Word.inc(Nat.add(w, k), Sd.Word.pad(w, k, x)) : Word(Nat.add(w, k))}:
  match w x:
    case 0n WNil{}:
      K.ft({Word.zero(k) == Word.inc(k, Word.zero(k)) : Word(k)}, h)
    case 1n+_ WCon{False{}, _}:
      {==}
    case 1n++p WCon{True{}, +t}:
      W.con.eq(Nat.add(p, k), False{}, Sd.Word.pad(p, k, Word.inc(p, t)), Word.inc(Nat.add(p, k), Sd.Word.pad(p, k, t)), pad.inc(p, k, t, h))

def pad.zero(w: Nat, +k: Nat) -> {Sd.Word.pad(w, k, Word.zero(w)) == Word.zero(Nat.add(w, k)) : Word(Nat.add(w, k))}:
  match w:
    case 0n:
      {==}
    case 1n++p:
      W.con.eq(Nat.add(p, k), False{}, Sd.Word.pad(p, k, Word.zero(p)), Word.zero(Nat.add(p, k)), pad.zero(p, k))

# a number that fits is the same in more bits
def pad(n: Nat, +w: Nat, +k: Nat, +h: {fits(w, n) == True{} : Bool}) -> {Sd.Word.pad(w, k, from(w, n)) == from(Nat.add(w, k), n) : Word(Nat.add(w, k))}:
  match n:
    case 0n:
      pad.zero(w, k)
    case 1n++p:
      Equal.trans(Word(Nat.add(w, k)), Sd.Word.pad(w, k, Word.inc(w, from(w, p))), Word.inc(Nat.add(w, k), Sd.Word.pad(w, k, from(w, p))), Word.inc(Nat.add(w, k), from(Nat.add(w, k), p)),
        pad.inc(w, k, from(w, p), K.p2.fst({full(w, from(w, p)) == False{} : Bool}, {to(w, from(w, p)) == p : Nat}, fits.prev(w, p, h))),
        Equal.cong(Word(Nat.add(w, k)), Word(Nat.add(w, k)), x => Word.inc(Nat.add(w, k), x), Sd.Word.pad(w, k, from(w, p)), from(Nat.add(w, k), p), pad(p, w, k, fits.pred(w, p, h))))

def to.zero(w: Nat) -> {to(w, Word.zero(w)) == 0n : Nat}:
  match w:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, n => Nat.double(n), to(p, Word.zero(p)), 0n, to.zero(p))

def to.pad(w: Nat, +k: Nat, x: Word(w)) -> {to(Nat.add(w, k), Sd.Word.pad(w, k, x)) == to(w, x) : Nat}:
  match w x:
    case 0n WNil{}:
      to.zero(k)
    case 1n++p WCon{False{}, +t}:
      Equal.cong(Nat, Nat, n => Nat.double(n), to(Nat.add(p, k), Sd.Word.pad(p, k, t)), to(p, t), to.pad(p, k, t))
    case 1n++p WCon{True{}, +t}:
      Equal.cong(Nat, Nat, n => 1n+Nat.double(n), to(Nat.add(p, k), Sd.Word.pad(p, k, t)), to(p, t), to.pad(p, k, t))

def fits.more(+w: Nat, +k: Nat, +n: Nat, +h: {fits(w, n) == True{} : Bool}) -> {fits(Nat.add(w, k), n) == True{} : Bool}:
  eq.fits(Nat.add(w, k), n,
    (%pad(n, w, k, h) : {to(Nat.add(w, k), _) == n : Nat};
     Equal.trans(Nat, to(Nat.add(w, k), Sd.Word.pad(w, k, from(w, n))), to(w, from(w, n)), n, to.pad(w, k, from(w, n)), fits.eq(w, n, h))
     : {to(Nat.add(w, k), from(Nat.add(w, k), n)) == n : Nat}))

def low.inc(w: Nat, -k: Nat, x: Word(Nat.add(w, k))) -> {Sd.Word.low(w, k, Word.inc(Nat.add(w, k), x)) == Word.inc(w, Sd.Word.low(w, k, x)) : Word(w)}:
  match w:
    case 0n:
      {==}
    case 1n++p:
      match x:
        case WCon{False{}, _}:
          {==}
        case WCon{True{}, +t}:
          W.con.eq(p, False{}, Sd.Word.low(p, k, Word.inc(Nat.add(p, k), t)), Word.inc(p, Sd.Word.low(p, k, t)), low.inc(p, k, t))

def low.zero(w: Nat, -k: Nat) -> {Sd.Word.low(w, k, Word.zero(Nat.add(w, k))) == Word.zero(w) : Word(w)}:
  match w:
    case 0n:
      {==}
    case 1n++p:
      W.con.eq(p, False{}, Sd.Word.low(p, k, Word.zero(Nat.add(p, k))), Word.zero(p), low.zero(p, k))

# the low bits of a number
def low(n: Nat, +w: Nat, +k: Nat) -> {Sd.Word.low(w, k, from(Nat.add(w, k), n)) == from(w, n) : Word(w)}:
  match n:
    case 0n:
      low.zero(w, k)
    case 1n++p:
      Equal.trans(Word(w), Sd.Word.low(w, k, Word.inc(Nat.add(w, k), from(Nat.add(w, k), p))), Word.inc(w, Sd.Word.low(w, k, from(Nat.add(w, k), p))), Word.inc(w, from(w, p)),
        low.inc(w, k, from(Nat.add(w, k), p)), Equal.cong(Word(w), Word(w), x => Word.inc(w, x), Sd.Word.low(w, k, from(Nat.add(w, k), p)), from(w, p), low(p, w, k)))

# Sums and differences
# --------------------

# a carry is one more
def adc.inc(w: Nat, a: Word(w), b: Word(w)) -> {Word.adc(w, a, b, False{}, True{}) == Word.inc(w, Word.adc(w, a, b, False{}, False{})) : Word(w)}:
  match w a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+_ WCon{False{}, _} WCon{False{}, _}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      W.con.eq(p, False{}, Word.adc(p, t, u, False{}, True{}), Word.inc(p, Word.adc(p, t, u, False{}, False{})), adc.inc(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u}:
      W.con.eq(p, False{}, Word.adc(p, t, u, False{}, True{}), Word.inc(p, Word.adc(p, t, u, False{}, False{})), adc.inc(p, t, u))
    case 1n+_ WCon{True{}, _} WCon{True{}, _}:
      {==}

def inc.add(w: Nat, a: Word(w), b: Word(w)) -> {Word.adc(w, Word.inc(w, a), b, False{}, False{}) == Word.inc(w, Word.adc(w, a, b, False{}, False{})) : Word(w)}:
  match w a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+_ WCon{False{}, _} WCon{False{}, _}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{True{}, +u}:
      W.con.eq(p, False{}, Word.adc(p, t, u, False{}, True{}), Word.inc(p, Word.adc(p, t, u, False{}, False{})), adc.inc(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u}:
      W.con.eq(p, False{}, Word.adc(p, Word.inc(p, t), u, False{}, False{}), Word.inc(p, Word.adc(p, t, u, False{}, False{})), inc.add(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      W.con.eq(p, True{}, Word.adc(p, Word.inc(p, t), u, False{}, False{}), Word.adc(p, t, u, False{}, True{}),
        Equal.trans(Word(p), Word.adc(p, Word.inc(p, t), u, False{}, False{}), Word.inc(p, Word.adc(p, t, u, False{}, False{})), Word.adc(p, t, u, False{}, True{}),
          inc.add(p, t, u), Equal.sym(Word(p), Word.adc(p, t, u, False{}, True{}), Word.inc(p, Word.adc(p, t, u, False{}, False{})), adc.inc(p, t, u))))

def zero.add(w: Nat, b: Word(w)) -> {Word.adc(w, Word.zero(w), b, False{}, False{}) == b : Word(w)}:
  match w b:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, zero.add(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.adc(p, Word.zero(p), t, False{}, False{}), t, zero.add(p, t))

def add(a: Nat, +b: Nat, +w: Nat) -> {Word.add(w, from(w, a), from(w, b)) == from(w, Nat.add(a, b)) : Word(w)}:
  match a:
    case 0n:
      zero.add(w, from(w, b))
    case 1n++p:
      Equal.trans(Word(w), Word.adc(w, Word.inc(w, from(w, p)), from(w, b), False{}, False{}), Word.inc(w, Word.adc(w, from(w, p), from(w, b), False{}, False{})), Word.inc(w, from(w, Nat.add(p, b))),
        inc.add(w, from(w, p), from(w, b)), Equal.cong(Word(w), Word(w), x => Word.inc(w, x), Word.add(w, from(w, p), from(w, b)), from(w, Nat.add(p, b)), add(p, b, w)))

# a + b + c, less b, less c
def add.sub(w: Nat, a: Word(w), b: Word(w), c: Bool) -> {Word.adc(w, Word.adc(w, a, b, False{}, c), b, True{}, Bool.not(c)) == a : Word(w)}:
  match w a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} False{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, False{}, False{}), u, True{}, True{}), t, add.sub(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} True{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, False{}, False{}), u, True{}, True{}), t, add.sub(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u} False{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, False{}, False{}), u, True{}, True{}), t, add.sub(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u} True{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, False{}, True{}), u, True{}, False{}), t, add.sub(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u} False{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, False{}, False{}), u, True{}, True{}), t, add.sub(p, t, u, False{}))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u} True{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, False{}, True{}), u, True{}, False{}), t, add.sub(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} False{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, False{}, True{}), u, True{}, False{}), t, add.sub(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} True{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, False{}, True{}), u, True{}, False{}), t, add.sub(p, t, u, True{}))

# a - b with the borrow c, and b and c again
def sub.add(w: Nat, a: Word(w), b: Word(w), c: Bool) -> {Word.adc(w, Word.adc(w, a, b, True{}, c), b, False{}, Bool.not(c)) == a : Word(w)}:
  match w a b c:
    case 0n WNil{} WNil{} _:
      {==}
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} False{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, True{}, False{}), u, False{}, True{}), t, sub.add(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{False{}, +u} True{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, True{}, True{}), u, False{}, False{}), t, sub.add(p, t, u, True{}))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u} False{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, True{}, False{}), u, False{}, True{}), t, sub.add(p, t, u, False{}))
    case 1n++p WCon{False{}, +t} WCon{True{}, +u} True{}:
      W.con.eq(p, False{}, Word.adc(p, Word.adc(p, t, u, True{}, False{}), u, False{}, True{}), t, sub.add(p, t, u, False{}))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u} False{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, True{}, True{}), u, False{}, False{}), t, sub.add(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u} True{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, True{}, True{}), u, False{}, False{}), t, sub.add(p, t, u, True{}))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} False{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, True{}, False{}), u, False{}, True{}), t, sub.add(p, t, u, False{}))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u} True{}:
      W.con.eq(p, True{}, Word.adc(p, Word.adc(p, t, u, True{}, True{}), u, False{}, False{}), t, sub.add(p, t, u, True{}))

# the number a + b less b
def sub(+a: Nat, +b: Nat, +w: Nat) -> {Word.sub(w, from(w, Nat.add(a, b)), from(w, b)) == from(w, a) : Word(w)}:
  %add(a, b, w) : {Word.sub(w, _, from(w, b)) == from(w, a) : Word(w)}
  add.sub(w, from(w, a), from(w, b), False{})

# a less b, when b is no more
def sub.le(+a: Nat, +b: Nat, +w: Nat, +h: {Nat.is_le(b, a) == True{} : Bool}) -> {Word.sub(w, from(w, a), from(w, b)) == from(w, Nat.sub(a, b)) : Word(w)}:
  +e = Equal.trans(Nat, Nat.add(Nat.sub(a, b), b), Nat.add(b, Nat.sub(a, b)), a, K.add.comm(Nat.sub(a, b), b), K.le.sub(b, a, h))
  %e : {Word.sub(w, from(w, _), from(w, b)) == from(w, Nat.sub(a, b)) : Word(w)}
  sub(Nat.sub(a, b), b, w)
