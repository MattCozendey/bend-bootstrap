import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/linear.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr

# Digits that are lost
# ====================
#
# A number without its last digits, whose last digit is also 1 when one of them was: rounding sees
# no more of them.

def Eq(-a: Nat, -b: Nat) -> Data:
  {a == b : Nat}

# m, with the last digit 1 when b
def Jam(b: Bool, m: Nat) -> Nat:
  match b:
    case True{}:
      Q.bit(True{}, Q.half(m))
    case False{}:
      m

# n without its last k digits
def Lose(k: Nat, +n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      Lose(p, Jam(Q.odd(n), Q.half(n)))

# Doubles and halves
# ------------------

def half.double(+n: Nat) -> Eq(Q.half(Nat.double(n)), n):
  Q.bit.half(False{}, n)

def odd.double(n: Nat) -> {Q.odd(Nat.double(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      odd.double(p)

def odd.more(n: Nat) -> {Q.odd(1n+Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      odd.more(p)

def odd.bit(b: Bool, n: Nat) -> {Q.odd(Q.bit(b, n)) == b : Bool}:
  match b:
    case True{}:
      odd.more(n)
    case False{}:
      odd.double(n)

def times2.add(a: Nat, +b: Nat, +n: Nat) -> Eq(Q.times2(Nat.add(a, b), n), Q.times2(b, Q.times2(a, n))):
  match a:
    case 0n:
      {==}
    case 1n+p:
      times2.add(p, b, Nat.double(n))

def halved.add(a: Nat, +b: Nat, +n: Nat) -> Eq(Q.halved(Nat.add(a, b), n), Q.halved(b, Q.halved(a, n))):
  match a:
    case 0n:
      {==}
    case 1n+p:
      halved.add(p, b, Q.half(n))

def lose.add(a: Nat, +b: Nat, +n: Nat) -> Eq(Lose(Nat.add(a, b), n), Lose(b, Lose(a, n))):
  match a:
    case 0n:
      {==}
    case 1n+p:
      lose.add(p, b, Jam(Q.odd(n), Q.half(n)))

def times2.swap(+a: Nat, +b: Nat, +n: Nat) -> Eq(Q.times2(a, Q.times2(b, n)), Q.times2(b, Q.times2(a, n))):
  %times2.add(b, a, n) : Eq(_, Q.times2(b, Q.times2(a, n)))
  %times2.add(a, b, n) : Eq(Q.times2(Nat.add(b, a), n), _)
  Equal.cong(Nat, Nat, k => Q.times2(k, n), Nat.add(b, a), Nat.add(a, b), K.add.comm(b, a))

def halved.times2(k: Nat, +n: Nat) -> Eq(Q.halved(k, Q.times2(k, n)), n):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, n) : Eq(Q.halved(p, Q.half(_)), n)
      %Equal.sym(Nat, Q.half(Nat.double(Q.times2(p, n))), Q.times2(p, n), half.double(Q.times2(p, n))) : Eq(Q.halved(p, _), n)
      halved.times2(p, n)

def lose.times2(k: Nat, +n: Nat) -> Eq(Lose(k, Q.times2(k, n)), n):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, n) : Eq(Lose(p, Jam(Q.odd(_), Q.half(_))), n)
      %Equal.sym(Nat, Q.half(Nat.double(Q.times2(p, n))), Q.times2(p, n), half.double(Q.times2(p, n))) : Eq(Lose(p, Jam(Q.odd(Nat.double(Q.times2(p, n))), _)), n)
      %Equal.sym(Bool, Q.odd(Nat.double(Q.times2(p, n))), False{}, odd.double(Q.times2(p, n))) : Eq(Lose(p, Jam(_, Q.times2(p, n))), n)
      lose.times2(p, n)

# the same number of digits is lost
def lose.scale(+a: Nat, +c: Nat, +m: Nat) -> Eq(Lose(Nat.add(c, a), Q.times2(c, m)), Lose(a, m)):
  %Equal.sym(Nat, Lose(Nat.add(c, a), Q.times2(c, m)), Lose(a, Lose(c, Q.times2(c, m))), lose.add(c, a, Q.times2(c, m))) : Eq(_, Lose(a, m))
  Equal.cong(Nat, Nat, x => Lose(a, x), Lose(c, Q.times2(c, m)), m, lose.times2(c, m))

def lose.move(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +m: Nat, +e: Eq(Nat.add(a, d), Nat.add(c, b))) -> Eq(Lose(a, Q.times2(b, m)), Lose(c, Q.times2(d, m))):
  %lose.scale(a, d, Q.times2(b, m)) : Eq(_, Lose(c, Q.times2(d, m)))
  %lose.scale(c, b, Q.times2(d, m)) : Eq(Lose(Nat.add(d, a), Q.times2(d, Q.times2(b, m))), _)
  %times2.swap(d, b, m) : Eq(Lose(Nat.add(d, a), Q.times2(d, Q.times2(b, m))), Lose(Nat.add(b, c), _))
  Equal.cong(Nat, Nat, x => Lose(x, Q.times2(d, Q.times2(b, m))), Nat.add(d, a), Nat.add(b, c), Li.eq([d, a, b, c], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (e, Unit{}), {==}, {==}))

def half.jam(b: Bool, +m: Nat) -> Eq(Q.half(Jam(b, m)), Q.half(m)):
  match b:
    case True{}:
      Q.bit.half(True{}, Q.half(m))
    case False{}:
      {==}

# the digits before those that are lost, and one more, stay
def halved.lose(+k: Nat, a: Nat, +n: Nat) -> Eq(Q.halved(1n+k, Lose(a, n)), Q.halved(1n+Nat.add(k, a), n)):
  match a:
    case 0n:
      %Equal.sym(Nat, Nat.add(k, 0n), k, K.add.zero(k)) : Eq(Q.halved(k, Q.half(n)), Q.halved(_, Q.half(n)))
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(k, 1n+p), 1n+Nat.add(k, p), K.add.succ(k, p)) : Eq(Q.halved(1n+k, Lose(p, Jam(Q.odd(n), Q.half(n)))), Q.halved(1n+_, n))
      Equal.trans(Nat, Q.halved(1n+k, Lose(p, Jam(Q.odd(n), Q.half(n)))), Q.halved(1n+Nat.add(k, p), Jam(Q.odd(n), Q.half(n))), Q.halved(1n+Nat.add(k, p), Q.half(n)),
        halved.lose(k, p, Jam(Q.odd(n), Q.half(n))),
        Equal.cong(Nat, Nat, x => Q.halved(Nat.add(k, p), x), Q.half(Jam(Q.odd(n), Q.half(n))), Q.half(Q.half(n)), half.jam(Q.odd(n), Q.half(n))))

# How many digits
# ---------------

# n has 1 + k digits
def Top(-k: Nat, -n: Nat) -> Data:
  Eq(Q.halved(k, n), 1n)

def halved.zero(k: Nat) -> Eq(Q.halved(k, 0n), 0n):
  match k:
    case 0n:
      {==}
    case 1n+p:
      halved.zero(p)

def top.same(k: Nat, j: Nat, +n: Nat, h: Top(k, n), g: Top(j, n)) -> Eq(k, j):
  match k j:
    case 0n 0n:
      {==}
    case 0n 1n++p:
      K.zero.succ(Eq(0n, 1n+p), 0n,
        (%halved.zero(p) : Eq(_, 1n); %h : Eq(Q.halved(p, Q.half(_)), 1n); g : Eq(0n, 1n)))
    case 1n++p 0n:
      K.zero.succ(Eq(1n+p, 0n), 0n,
        (%halved.zero(p) : Eq(_, 1n); %g : Eq(Q.halved(p, Q.half(_)), 1n); h : Eq(0n, 1n)))
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, x => 1n+x, p, q, top.same(p, q, Q.half(n), h, g))

def top.times2(+k: Nat, +j: Nat, +n: Nat, h: Top(k, n)) -> Top(Nat.add(k, j), Q.times2(j, n)):
  %K.add.comm(j, k) : Top(_, Q.times2(j, n))
  %Equal.sym(Nat, Q.halved(Nat.add(j, k), Q.times2(j, n)), Q.halved(k, Q.halved(j, Q.times2(j, n))), halved.add(j, k, Q.times2(j, n))) : Eq(_, 1n)
  %Equal.sym(Nat, Q.halved(j, Q.times2(j, n)), n, halved.times2(j, n)) : Eq(Q.halved(k, _), 1n)
  h

def top.lose(+k: Nat, +a: Nat, +n: Nat, h: Top(1n+Nat.add(k, a), n)) -> Top(1n+k, Lose(a, n)):
  %Equal.sym(Nat, Q.halved(1n+k, Lose(a, n)), Q.halved(1n+Nat.add(k, a), n), halved.lose(k, a, n)) : Eq(_, 1n)
  h

def fits.of(k: Nat, +n: Nat, h: Top(k, n)) -> {N.fits(1n+k, n) == True{} : Bool}:
  match k:
    case 0n:
      %Equal.sym(Nat, n, 1n, h) : {N.fits(1n, _) == True{} : Bool}
      {==}
    case 1n++p:
      %Q.halves(n) : {N.fits(2n+p, _) == True{} : Bool}
      Q.fits.bit(Q.odd(n), Q.half(n), 1n+p, fits.of(p, Q.half(n), h))

def fits.none(n: Nat, h: {N.fits(0n, n) == True{} : Bool}) -> Eq(n, 0n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.ff(Eq(1n+p, 0n), h)

# a number that is not 0 has some digits
def Some(-w: Nat, -n: Nat) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(Top(k, n), Li.Le(1n+k, w))>

def some.more(-w: Nat, -n: Nat, r: Some(w, Q.half(n))) -> Some(1n+w, n):
  (k, r1) = r
  (h, g) = r1
  (1n+k, (h, g))

def some(w: Nat, n: Nat, h: {N.fits(w, 1n+n) == True{} : Bool}) -> Some(w, 1n+n):
  match w n:
    case 0n _:
      K.ff(Some(0n, 1n+n), h)
    case 1n++v 0n:
      (0n, ({==}, K.le.of_zero(v)))
    case 1n++v 1n++m:
      some.more(v, 2n+m, some(v, Q.half(m), Q.fits.half(2n+m, v, h)))

# Whether a digit that is lost is 1
# ---------------------------------

def Lost(k: Nat, +n: Nat) -> Bool:
  match k:
    case 0n:
      False{}
    case 1n+p:
      Bool.or(Q.odd(n), Lost(p, Q.half(n)))

def jam.odd(b: Bool, +m: Nat) -> {Q.odd(Jam(b, m)) == Bool.or(b, Q.odd(m)) : Bool}:
  match b:
    case True{}:
      odd.more(Q.half(m))
    case False{}:
      {==}

def jam.or(a: Bool, b: Bool, +m: Nat) -> Eq(Jam(Bool.or(a, b), m), Jam(b, Jam(a, m))):
  match a b:
    case True{} True{}:
      %Equal.sym(Nat, Q.half(Q.bit(True{}, Q.half(m))), Q.half(m), Q.bit.half(True{}, Q.half(m))) : Eq(Q.bit(True{}, Q.half(m)), Q.bit(True{}, _))
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def or.assoc(a: Bool, -b: Bool, -c: Bool) -> {Bool.or(Bool.or(a, b), c) == Bool.or(a, Bool.or(b, c)) : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

# what is left, and whether something was lost
def lose.is(k: Nat, +n: Nat) -> Eq(Lose(1n+k, n), Jam(Lost(1n+k, n), Q.halved(1n+k, n))):
  match k:
    case 0n:
      %Equal.sym(Bool, Bool.or(Q.odd(n), False{}), Q.odd(n), K.or.f(Q.odd(n))) : Eq(Jam(Q.odd(n), Q.half(n)), Jam(_, Q.half(n)))
      {==}
    case 1n++p:
      %Equal.sym(Nat, Lose(1n+p, Jam(Q.odd(n), Q.half(n))), Jam(Lost(1n+p, Jam(Q.odd(n), Q.half(n))), Q.halved(1n+p, Jam(Q.odd(n), Q.half(n)))), lose.is(p, Jam(Q.odd(n), Q.half(n)))) :
        Eq(_, Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      %Equal.sym(Nat, Q.half(Jam(Q.odd(n), Q.half(n))), Q.half(Q.half(n)), half.jam(Q.odd(n), Q.half(n))) :
        Eq(Jam(Bool.or(Q.odd(Jam(Q.odd(n), Q.half(n))), Lost(p, _)), Q.halved(p, _)), Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      %Equal.sym(Bool, Q.odd(Jam(Q.odd(n), Q.half(n))), Bool.or(Q.odd(n), Q.odd(Q.half(n))), jam.odd(Q.odd(n), Q.half(n))) :
        Eq(Jam(Bool.or(_, Lost(p, Q.half(Q.half(n)))), Q.halved(p, Q.half(Q.half(n)))), Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      %Equal.sym(Bool, Bool.or(Bool.or(Q.odd(n), Q.odd(Q.half(n))), Lost(p, Q.half(Q.half(n)))), Bool.or(Q.odd(n), Bool.or(Q.odd(Q.half(n)), Lost(p, Q.half(Q.half(n))))), or.assoc(Q.odd(n), Q.odd(Q.half(n)), Lost(p, Q.half(Q.half(n))))) :
        Eq(Jam(_, Q.halved(p, Q.half(Q.half(n)))), Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      {==}

def lose.one(k: Nat) -> Eq(Lose(k, 1n), 1n):
  match k:
    case 0n:
      {==}
    case 1n+p:
      lose.one(p)

def jam.one(b: Bool) -> Eq(Jam(b, 1n), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# all digits but the first one, and maybe more
def lose.all(k: Nat, +j: Nat, +n: Nat, +h: Top(k, n)) -> Eq(Lose(Nat.add(k, j), n), 1n):
  match k:
    case 0n:
      %Equal.sym(Nat, n, 1n, h) : Eq(Lose(j, _), 1n)
      lose.one(j)
    case 1n++p:
      %Equal.sym(Nat, Lose(1n+Nat.add(p, j), n), Lose(j, Lose(1n+p, n)), lose.add(1n+p, j, n)) : Eq(_, 1n)
      %Equal.sym(Nat, Lose(1n+p, n), Jam(Lost(1n+p, n), Q.halved(1n+p, n)), lose.is(p, n)) : Eq(Lose(j, _), 1n)
      %Equal.sym(Nat, Q.halved(1n+p, n), 1n, h) : Eq(Lose(j, Jam(Lost(1n+p, n), _)), 1n)
      %Equal.sym(Nat, Jam(Lost(1n+p, n), 1n), 1n, jam.one(Lost(1n+p, n))) : Eq(Lose(j, _), 1n)
      lose.one(j)

# Sums
# ----

def half.sum(b: Nat, +a: Nat) -> Eq(Q.half(Nat.add(Nat.double(b), a)), Nat.add(b, Q.half(a))):
  match b:
    case 0n:
      {==}
    case 1n+p:
      Equal.cong(Nat, Nat, x => 1n+x, Q.half(Nat.add(Nat.double(p), a)), Nat.add(p, Q.half(a)), half.sum(p, a))

def odd.sum(b: Nat, +a: Nat) -> {Q.odd(Nat.add(Nat.double(b), a)) == Q.odd(a) : Bool}:
  match b:
    case 0n:
      {==}
    case 1n+p:
      odd.sum(p, a)

def halved.sum(k: Nat, +b: Nat, +a: Nat) -> Eq(Q.halved(k, Nat.add(Q.times2(k, b), a)), Nat.add(b, Q.halved(k, a))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, b) : Eq(Q.halved(p, Q.half(Nat.add(_, a))), Nat.add(b, Q.halved(p, Q.half(a))))
      %Equal.sym(Nat, Q.half(Nat.add(Nat.double(Q.times2(p, b)), a)), Nat.add(Q.times2(p, b), Q.half(a)), half.sum(Q.times2(p, b), a)) : Eq(Q.halved(p, _), Nat.add(b, Q.halved(p, Q.half(a))))
      halved.sum(p, b, Q.half(a))

def half.mono(a: Nat, b: Nat, h: Li.Le(a, b)) -> Li.Le(Q.half(a), Q.half(b)):
  match a b:
    case 0n +b:
      K.le.of_zero(Q.half(b))
    case 1n +b:
      K.le.of_zero(Q.half(b))
    case 2n+_ 0n:
      K.ff(Li.Le(Q.half(a), 0n), h)
    case 2n+_ 1n:
      K.ff(Li.Le(Q.half(a), 0n), h)
    case 2n+p 2n+q:
      half.mono(p, q, h)

def halved.mono(k: Nat, +a: Nat, +b: Nat, h: Li.Le(a, b)) -> Li.Le(Q.halved(k, a), Q.halved(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      halved.mono(p, Q.half(a), Q.half(b), half.mono(a, b, h))

def half.next(a: Nat) -> Li.Le(Q.half(1n+a), 1n+Q.half(a)):
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      half.next(p)

def halved.next(k: Nat, +a: Nat) -> Li.Le(Q.halved(k, 1n+a), 1n+Q.halved(k, a)):
  match k:
    case 0n:
      K.le.refl(1n+a)
    case 1n++p:
      K.le.trans(Q.halved(p, Q.half(1n+a)), Q.halved(p, 1n+Q.half(a)), 1n+Q.halved(p, Q.half(a)), halved.mono(p, Q.half(1n+a), 1n+Q.half(a), half.next(a)), halved.next(p, Q.half(a)))

def fits.halved(k: Nat, +w: Nat, +n: Nat, h: {N.fits(w, Q.halved(k, n)) == True{} : Bool}) -> {N.fits(Nat.add(k, w), n) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      %Q.halves(n) : {N.fits(1n+Nat.add(p, w), _) == True{} : Bool}
      Q.fits.bit(Q.odd(n), Q.half(n), Nat.add(p, w), fits.halved(p, w, Q.half(n), h))

def halved.fits(k: Nat, +w: Nat, +n: Nat, h: {N.fits(Nat.add(k, w), n) == True{} : Bool}) -> {N.fits(w, Q.halved(k, n)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n++p:
      halved.fits(p, w, Q.half(n), Q.fits.half(n, Nat.add(p, w), h))
