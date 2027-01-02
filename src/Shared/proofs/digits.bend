# The digits of a number
# ======================

import Base
import ../shared.bend as Sd
import ./kit.bend as K
import ./word.bend as W
import ./num.bend as N
import ./numop.bend as Q
import ./double.bend as Dou
import ./sums.bend as U
import ./half.bend as H
import ./lin.bend as L

def nil(w: Word(0n)) -> {w == WNil{} : Word(0n)}:
  match w:
    case WNil{}:
      {==}

# the low w digits of n, as N.from, but each is there without a look at n
def Digits(w: Nat, +n: Nat) -> Word(w):
  match w:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{Q.odd(n), Digits(p, Q.half(n))}

def from(w: Nat, +n: Nat) -> {Digits(w, n) == N.from(w, n) : Word(w)}:
  match w:
    case 0n:
      Equal.sym(Word(0n), N.from(0n, n), WNil{}, nil(N.from(0n, n)))
    case 1n++p:
      %Equal.sym(Word(1n+p), N.from(1n+p, n), WCon{Q.odd(n), N.from(p, Q.half(n))}, Q.from.half(n, p)) : {Digits(1n+p, n) == _ : Word(1n+p)}
      W.con.eq(p, Q.odd(n), Digits(p, Q.half(n)), N.from(p, Q.half(n)), from(p, Q.half(n)))

# the digits of n, then those of m
def cat(k: Nat, +r: Nat, +n: Nat, +m: Nat, +h: K.Yes(N.fits(k, n))) -> {W.cat(k, r, N.from(k, n), N.from(r, m)) == N.from(Nat.add(k, r), Nat.add(n, Q.times2(k, m))) : Word(Nat.add(k, r))}:
  match k:
    case 0n:
      %N.fits.eq(0n, n, h) : {W.cat(0n, r, N.from(0n, n), N.from(r, m)) == N.from(r, Nat.add(_, m)) : Word(r)}
      %Equal.sym(Word(0n), N.from(0n, n), WNil{}, nil(N.from(0n, n))) : {W.cat(0n, r, _, N.from(r, m)) == N.from(r, Nat.add(N.to(0n, _), m)) : Word(r)}
      {==}
    case 1n++p:
      +b = Q.odd(n)
      +t = Q.half(n)
      -t2 = N.from(Nat.add(p, r), Nat.add(t, Q.times2(p, m)))
      -t1 = W.cat(p, r, N.from(p, t), N.from(r, m))
      %Equal.sym(Word(1n+p), N.from(1n+p, n), WCon{b, N.from(p, t)}, Q.from.half(n, p)) : {W.cat(1n+p, r, _, N.from(r, m)) == N.from(1n+Nat.add(p, r), Nat.add(n, Q.times2(1n+p, m))) : Word(1n+Nat.add(p, r))}
      %Q.halves(n) : {WCon{b, t1} == N.from(1n+Nat.add(p, r), Nat.add(_, Q.times2(1n+p, m))) : Word(1n+Nat.add(p, r))}
      %Q.times2.out(p, m) : {WCon{b, t1} == N.from(1n+Nat.add(p, r), Nat.add(Q.bit(b, t), _)) : Word(1n+Nat.add(p, r))}
      %Dou.bit.add(b, t, Q.times2(p, m)) : {WCon{b, t1} == N.from(1n+Nat.add(p, r), _) : Word(1n+Nat.add(p, r))}
      %Equal.sym(Word(1n+Nat.add(p, r)), N.from(1n+Nat.add(p, r), Q.bit(b, Nat.add(t, Q.times2(p, m)))), WCon{b, t2}, Q.from.bit(b, Nat.add(t, Q.times2(p, m)), Nat.add(p, r))) : {WCon{b, t1} == _ : Word(1n+Nat.add(p, r))}
      W.con.eq(Nat.add(p, r), b, t1, t2, cat(p, r, t, m, Q.fits.half(n, p, h)))

# k bits 0, then the digits of n
def zeros(k: Nat, +r: Nat, +n: Nat) -> {W.cat(k, r, Word.zero(k), N.from(r, n)) == N.from(Nat.add(k, r), Q.times2(k, n)) : Word(Nat.add(k, r))}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      -t1 = W.cat(1n+p, r, Word.zero(1n+p), N.from(r, n))
      %Q.times2.out(p, n) : {t1 == N.from(1n+Nat.add(p, r), _) : Word(1n+Nat.add(p, r))}
      %Equal.sym(Word(1n+Nat.add(p, r)), N.from(1n+Nat.add(p, r), Nat.double(Q.times2(p, n))), WCon{False{}, N.from(Nat.add(p, r), Q.times2(p, n))}, Q.from.double(Q.times2(p, n), Nat.add(p, r))) :
        {t1 == _ : Word(1n+Nat.add(p, r))}
      W.con.eq(Nat.add(p, r), False{}, W.cat(p, r, Word.zero(p), N.from(r, n)), N.from(Nat.add(p, r), Q.times2(p, n)), zeros(p, r, n))

# the digits after the first k
def high(k: Nat, +r: Nat, +n: Nat) -> {Sd.Word.high(k, r, N.from(Nat.add(k, r), n)) == N.from(r, Q.halved(k, n)) : Word(r)}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Word(1n+Nat.add(p, r)), N.from(1n+Nat.add(p, r), n), WCon{Q.odd(n), N.from(Nat.add(p, r), Q.half(n))}, Q.from.half(n, Nat.add(p, r))) : {Sd.Word.high(1n+p, r, _) == N.from(r, Q.halved(p, Q.half(n))) : Word(r)}
      high(p, r, Q.half(n))

# the first k digits and the rest give n
def parts(k: Nat, +n: Nat) -> {Nat.add(N.to(k, N.from(k, n)), Q.times2(k, Q.halved(k, n))) == n : Nat}:
  match k:
    case 0n:
      %Equal.sym(Word(0n), N.from(0n, n), WNil{}, nil(N.from(0n, n))) : {Nat.add(N.to(0n, _), n) == n : Nat}
      {==}
    case 1n++p:
      +b = Q.odd(n)
      +t = Q.half(n)
      +h = Q.times2(p, Q.halved(p, t))
      %Equal.sym(Word(1n+p), N.from(1n+p, n), WCon{b, N.from(p, t)}, Q.from.half(n, p)) : {Nat.add(N.to(1n+p, _), Q.times2(1n+p, Q.halved(p, t))) == n : Nat}
      %Equal.sym(Nat, N.to(1n+p, WCon{b, N.from(p, t)}), Q.bit(b, N.to(p, N.from(p, t))), Q.to.bit(p, b, N.from(p, t))) : {Nat.add(_, Q.times2(1n+p, Q.halved(p, t))) == n : Nat}
      %Q.times2.out(p, Q.halved(p, t)) : {Nat.add(Q.bit(b, N.to(p, N.from(p, t))), _) == n : Nat}
      %Dou.bit.add(b, N.to(p, N.from(p, t)), h) : {_ == n : Nat}
      %Equal.sym(Nat, Nat.add(N.to(p, N.from(p, t)), h), t, parts(p, t)) : {Q.bit(b, _) == n : Nat}
      Q.halves(n)

def parts.high(+k: Nat, +n: Nat) -> {Nat.add(Q.times2(k, Q.halved(k, n)), N.to(k, N.from(k, n))) == n : Nat}:
  %K.add.comm(N.to(k, N.from(k, n)), Q.times2(k, Q.halved(k, n))) : {_ == n : Nat}
  parts(k, n)

def pad.low(w: Nat, -d: Nat, b: Word(w)) -> {Sd.Word.low(w, d, Sd.Word.pad(w, d, b)) == b : Word(w)}:
  match w b:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{x, +t}:
      W.con.eq(p, x, Sd.Word.low(p, d, Sd.Word.pad(p, d, t)), t, pad.low(p, d, t))

def byte(b: Word(8n)) -> {Sd.Byte.from_u32(Sd.Byte.to_u32(b)) == b : Word(8n)}:
  pad.low(8n, 24n, b)

# m numbers, as the fields of k bits of a word
# --------------------------------------------

def Vec(m: Nat) -> Data:
  match m:
    case 0n:
      Unit
    case 1n+p:
      K.P2(Nat, Vec(p))

def Row(+k: Nat, m: Nat, v: Vec(m)) -> Word(Nat.mul(m, k)):
  match m v:
    case 0n _:
      WNil{}
    case 1n+p Tuple{x, r}:
      W.cat(k, Nat.mul(p, k), Digits(k, x), Row(k, p, r))

# the number of that word
def Val(+k: Nat, m: Nat, v: Vec(m)) -> Nat:
  match m v:
    case 0n _:
      0n
    case 1n+p Tuple{x, r}:
      Nat.add(x, Q.times2(k, Val(k, p, r)))

def Plus(m: Nat, u: Vec(m), v: Vec(m)) -> Vec(m):
  match m u v:
    case 0n _ _:
      Unit{}
    case 1n+p Tuple{x, r} Tuple{y, s}:
      (Nat.add(x, y), Plus(p, r, s))

# each is at most c
def Most(c: Nat, m: Nat, v: Vec(m)) -> Data:
  match m v:
    case 0n _:
      Unit
    case 1n+p Tuple{x, r}:
      K.P2(K.Yes(Nat.is_le(x, c)), Most(c, p, r))

def most.plus(m: Nat, +c: Nat, +d: Nat, u: Vec(m), v: Vec(m), g: Most(c, m, u), h: Most(d, m, v)) -> Most(Nat.add(c, d), m, Plus(m, u, v)):
  match m u v g h:
    case 0n _ _ _ _:
      Unit{}
    case 1n+p Tuple{+x, +r} Tuple{+y, +s} Tuple{i, hs} Tuple{j, js}:
      (L.le.sum(x, c, y, d, i, j), most.plus(p, c, d, r, s, hs, js))

def row(+k: Nat, m: Nat, v: Vec(m), +c: Nat, +f: K.Yes(N.fits(k, c)), h: Most(c, m, v)) -> {Row(k, m, v) == N.from(Nat.mul(m, k), Val(k, m, v)) : Word(Nat.mul(m, k))}:
  match m v h:
    case 0n _ _:
      {==}
    case 1n++p Tuple{+x, +r} Tuple{i, hs}:
      -t2 = Nat.add(k, Nat.mul(p, k))
      -t1 = N.from(t2, Nat.add(x, Q.times2(k, Val(k, p, r))))
      %Equal.sym(Word(k), Digits(k, x), N.from(k, x), from(k, x)) : {W.cat(k, Nat.mul(p, k), _, Row(k, p, r)) == t1 : Word(t2)}
      %Equal.sym(Word(Nat.mul(p, k)), Row(k, p, r), N.from(Nat.mul(p, k), Val(k, p, r)), row(k, p, r, c, f, hs)) : {W.cat(k, Nat.mul(p, k), N.from(k, x), _) == t1 : Word(t2)}
      cat(k, Nat.mul(p, k), x, Val(k, p, r), N.fits.le(k, x, c, i, f))

def val.plus(+k: Nat, m: Nat, u: Vec(m), v: Vec(m)) -> {Nat.add(Val(k, m, u), Val(k, m, v)) == Val(k, m, Plus(m, u, v)) : Nat}:
  match m u v:
    case 0n _ _:
      {==}
    case 1n++p Tuple{+x, +r} Tuple{+y, +s}:
      +a = Val(k, p, r)
      +b = Val(k, p, s)
      -t1 = Nat.add(Nat.add(x, Q.times2(k, a)), Nat.add(y, Q.times2(k, b)))
      %val.plus(k, p, r, s) : {t1 == Nat.add(Nat.add(x, y), Q.times2(k, _)) : Nat}
      %Equal.sym(Nat, Q.times2(k, Nat.add(a, b)), Nat.add(Q.times2(k, a), Q.times2(k, b)), Dou.times2.sum(k, a, b)) : {t1 == Nat.add(Nat.add(x, y), _) : Nat}
      L.four(x, Q.times2(k, a), y, Q.times2(k, b))

# no field passes its k bits, so the sum is the sum of each
def plus(+k: Nat, +m: Nat, +u: Vec(m), +v: Vec(m), +c: Nat, +d: Nat, +f: K.Yes(N.fits(k, Nat.add(c, d))), +g: Most(c, m, u), +h: Most(d, m, v)) ->
  {Word.add(Nat.mul(m, k), Row(k, m, u), Row(k, m, v)) == Row(k, m, Plus(m, u, v)) : Word(Nat.mul(m, k))}:
  -t2 = Row(k, m, Plus(m, u, v))
  +w = Nat.mul(m, k)
  -t3 = N.from(w, Val(k, m, v))
  -t1 = N.from(w, Val(k, m, u))
  %Equal.sym(Word(w), Row(k, m, u), t1, row(k, m, u, c, N.fits.add(k, c, d, f), g)) : {Word.add(w, _, Row(k, m, v)) == t2 : Word(w)}
  %Equal.sym(Word(w), Row(k, m, v), t3, row(k, m, v, d, N.fits.part(c, k, d, f), h)) : {Word.add(w, t1, _) == t2 : Word(w)}
  %Equal.sym(Word(w), t2, N.from(w, Val(k, m, Plus(m, u, v))), row(k, m, Plus(m, u, v), Nat.add(c, d), f, most.plus(m, c, d, u, v, g, h))) : {Word.add(w, t1, t3) == _ : Word(w)}
  %val.plus(k, m, u, v) : {Word.add(w, t1, t3) == N.from(w, _) : Word(w)}
  N.add(Val(k, m, u), Val(k, m, v), w)
