import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/lin.bend as L
import ../../../../../Shared/proofs/split.bend as By
import ../../../../../Shared/proofs/double.bend as Dou
import ../../../../../Shared/proofs/bools.bend as Bo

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
      Q.bit(b, Q.half(m))
    case False{}:
      m

def Jam.of2(t_spec: Nat, r_spec: Nat) -> Nat:
  Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)


# n without its last k digits
def Lose(k: Nat, +n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      Lose(p, Jam(Q.odd(n), Q.half(n)))

# Doubles and halves
# ------------------

def odd.double(n: Nat) -> K.No(Q.odd(Nat.double(n))):
  match n:
    case 0n:
      {==}
    case 1n+p:
      odd.double(p)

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
  %Dou.times2.add(b, a, n) : Eq(_, Q.times2(b, Q.times2(a, n)))
  %Dou.times2.add(a, b, n) : Eq(Q.times2(Nat.add(b, a), n), _)
  %K.add.comm(b, a) : {Q.times2(Nat.add(b, a), n) == Q.times2(_, n) : Nat}
  {==}

def lose.times2(k: Nat, +n: Nat) -> Eq(Lose(k, Q.times2(k, n)), n):
  match k:
    case 0n:
      {==}
    case 1n++p:
      -t1 = Nat.double(Q.times2(p, n))
      %Q.times2.out(p, n) : Eq(Lose(p, Jam(Q.odd(_), Q.half(_))), n)
      %Equal.sym(Nat, Q.half(t1), Q.times2(p, n), Dou.half.double(Q.times2(p, n))) : Eq(Lose(p, Jam(Q.odd(t1), _)), n)
      %Equal.sym(Bool, Q.odd(t1), False{}, odd.double(Q.times2(p, n))) : Eq(Lose(p, Jam(_, Q.times2(p, n))), n)
      lose.times2(p, n)

# the same number of digits is lost
def lose.scale(+a: Nat, +c: Nat, +m: Nat) -> Eq(Lose(Nat.add(c, a), Q.times2(c, m)), Lose(a, m)):
  %Equal.sym(Nat, Lose(Nat.add(c, a), Q.times2(c, m)), Lose(a, Lose(c, Q.times2(c, m))), lose.add(c, a, Q.times2(c, m))) : Eq(_, Lose(a, m))
  %lose.times2(c, m) : {Lose(a, Lose(c, Q.times2(c, m))) == Lose(a, _) : Nat}
  {==}

def lose.move(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +m: Nat, +e: Eq(Nat.add(a, d), Nat.add(c, b))) -> Eq(Lose(a, Q.times2(b, m)), Lose(c, Q.times2(d, m))):
  %lose.scale(a, d, Q.times2(b, m)) : Eq(_, Lose(c, Q.times2(d, m)))
  %lose.scale(c, b, Q.times2(d, m)) : Eq(Lose(Nat.add(d, a), Q.times2(d, Q.times2(b, m))), _)
  %times2.swap(d, b, m) : Eq(Lose(Nat.add(d, a), Q.times2(d, Q.times2(b, m))), Lose(Nat.add(b, c), _))
  Equal.cong(Nat, Nat, x => Lose(x, Q.times2(d, Q.times2(b, m))), Nat.add(d, a), Nat.add(b, c), L.eq([d, a, b, c], [L.F{L.P{L.V{1n}, L.V{0n}}, L.P{L.V{3n}, L.V{2n}}}], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.V{3n}}, (e, {==})))

def half.jam(b: Bool, +m: Nat) -> Eq(Q.half(Jam(b, m)), Q.half(m)):
  match b:
    case True{}:
      Q.bit.half(b, Q.half(m))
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
      %half.jam(Q.odd(n), Q.half(n)) : {Q.halved(1n+k, Lose(p, Jam(Q.odd(n), Q.half(n)))) == Q.halved(Nat.add(k, p), _) : Nat}
      halved.lose(k, p, Jam(Q.odd(n), Q.half(n)))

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
      %top.same(p, q, Q.half(n), h, g) : {1n+p == 1n+_ : Nat}
      {==}

def top.times2(+k: Nat, +j: Nat, +n: Nat, h: Top(k, n)) -> Top(Nat.add(k, j), Q.times2(j, n)):
  %K.add.comm(j, k) : Top(_, Q.times2(j, n))
  %Equal.sym(Nat, Q.halved(Nat.add(j, k), Q.times2(j, n)), Q.halved(k, Q.halved(j, Q.times2(j, n))), halved.add(j, k, Q.times2(j, n))) : Eq(_, 1n)
  %Equal.sym(Nat, Q.halved(j, Q.times2(j, n)), n, Dou.halved.times2(j, n)) : Eq(Q.halved(k, _), 1n)
  h

def top.lose(+k: Nat, +a: Nat, +n: Nat, h: Top(1n+Nat.add(k, a), n)) -> Top(1n+k, Lose(a, n)):
  %Equal.sym(Nat, Q.halved(1n+k, Lose(a, n)), Q.halved(1n+Nat.add(k, a), n), halved.lose(k, a, n)) : Eq(_, 1n)
  h

def fits.of(k: Nat, +n: Nat, h: Top(k, n)) -> K.Yes(N.fits(1n+k, n)):
  match k:
    case 0n:
      %Equal.sym(Nat, n, 1n, h) : K.Yes(N.fits(1n, _))
      {==}
    case 1n++p:
      %Q.halves(n) : K.Yes(N.fits(2n+p, _))
      Q.fits.bit(Q.odd(n), Q.half(n), 1n+p, fits.of(p, Q.half(n), h))

def fits.none(n: Nat, h: K.Yes(N.fits(0n, n))) -> Eq(n, 0n):
  match n:
    case 0n:
      {==}
    case 1n+p:
      K.ff(Eq(1n+p, 0n), h)

# a number that is not 0 has some digits
def Some(-w: Nat, -n: Nat) -> Data:
  Sigma<&2, &2, Nat, k => K.P2(Top(k, n), L.Le(1n+k, w))>

def some(w: Nat, n: Nat, h: K.Yes(N.fits(w, 1n+n))) -> Some(w, 1n+n):
  match w n:
    case 0n _:
      K.ff(Some(0n, 1n+n), h)
    case 1n++v 0n:
      (0n, ({==}, K.le.of_zero(v)))
    case 1n++v 1n++m:
      {\{Tuple: k => \{Tuple: h2 => g => (1n+k, (h2, g)); \{}}; \{}} : @r2: Some(v, Q.half(2n+m)) -> Some(1n+v, 2n+m)}(some(v, Q.half(m), Q.fits.half(2n+m, v, h)))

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
      Q.bit.odd(True{}, Q.half(m))
    case False{}:
      {==}

# what is left, and whether something was lost
def lose.is(k: Nat, +n: Nat) -> Eq(Lose(1n+k, n), Jam(Lost(1n+k, n), Q.halved(1n+k, n))):
  match k:
    case 0n:
      %Equal.sym(Bool, Bool.or(Q.odd(n), False{}), Q.odd(n), K.or.f(Q.odd(n))) : Eq(Jam(Q.odd(n), Q.half(n)), Jam(_, Q.half(n)))
      {==}
    case 1n++p:
      -t2 = Q.odd(Q.half(n))
      -t1 = Lost(p, Q.half(Q.half(n)))
      %Equal.sym(Nat, Lose(1n+p, Jam(Q.odd(n), Q.half(n))), Jam(Lost(1n+p, Jam(Q.odd(n), Q.half(n))), Q.halved(1n+p, Jam(Q.odd(n), Q.half(n)))), lose.is(p, Jam(Q.odd(n), Q.half(n)))) :
        Eq(_, Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      %Equal.sym(Nat, Q.half(Jam(Q.odd(n), Q.half(n))), Q.half(Q.half(n)), half.jam(Q.odd(n), Q.half(n))) :
        Eq(Jam(Bool.or(Q.odd(Jam(Q.odd(n), Q.half(n))), Lost(p, _)), Q.halved(p, _)), Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      %Equal.sym(Bool, Q.odd(Jam(Q.odd(n), Q.half(n))), Bool.or(Q.odd(n), t2), jam.odd(Q.odd(n), Q.half(n))) :
        Eq(Jam(Bool.or(_, t1), Q.halved(p, Q.half(Q.half(n)))), Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      %Equal.sym(Bool, Bool.or(Bool.or(Q.odd(n), t2), t1), Bool.or(Q.odd(n), Bool.or(t2, t1)), Bo.or.assoc(Q.odd(n), t2, t1)) :
        Eq(Jam(_, Q.halved(p, Q.half(Q.half(n)))), Jam(Lost(2n+p, n), Q.halved(2n+p, n)))
      {==}

def lose.one(k: Nat) -> Eq(Lose(k, 1n), 1n):
  match k:
    case 0n:
      {==}
    case 1n+p:
      lose.one(p)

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
      %Equal.sym(Nat, Jam(Lost(1n+p, n), 1n), 1n, By.bool(Lost(1n+p, n), b => Eq(Jam(b, 1n), 1n), {==}, {==})) : Eq(Lose(j, _), 1n)
      lose.one(j)

# Sums
# ----

def half.sum(b: Nat, +a: Nat) -> Eq(Q.half(Nat.add(Nat.double(b), a)), Nat.add(b, Q.half(a))):
  match b:
    case 0n:
      {==}
    case 1n+p:
      %half.sum(p, a) : {1n+Q.half(Nat.add(Nat.double(p), a)) == 1n+_ : Nat}
      {==}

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

def half.mono(a: Nat, b: Nat, h: L.Le(a, b)) -> L.Le(Q.half(a), Q.half(b)):
  match a b:
    case 0n +b:
      K.le.of_zero(Q.half(b))
    case 1n +b:
      K.le.of_zero(Q.half(b))
    case 2n+_ 0n:
      K.ff(L.Le(Q.half(a), 0n), h)
    case 2n+_ 1n:
      K.ff(L.Le(Q.half(a), 0n), h)
    case 2n+p 2n+q:
      half.mono(p, q, h)

def halved.mono(k: Nat, +a: Nat, +b: Nat, h: L.Le(a, b)) -> L.Le(Q.halved(k, a), Q.halved(k, b)):
  match k:
    case 0n:
      h
    case 1n+p:
      halved.mono(p, Q.half(a), Q.half(b), half.mono(a, b, h))

def half.next(a: Nat) -> L.Le(Q.half(1n+a), 1n+Q.half(a)):
  match a:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+p:
      half.next(p)

def halved.next(k: Nat, +a: Nat) -> L.Le(Q.halved(k, 1n+a), 1n+Q.halved(k, a)):
  match k:
    case 0n:
      K.le.refl(1n+a)
    case 1n++p:
      K.le.trans(Q.halved(p, Q.half(1n+a)), Q.halved(p, 1n+Q.half(a)), 1n+Q.halved(p, Q.half(a)), halved.mono(p, Q.half(1n+a), 1n+Q.half(a), half.next(a)), halved.next(p, Q.half(a)))

def fits.halved(k: Nat, +w: Nat, +n: Nat, h: K.Yes(N.fits(w, Q.halved(k, n)))) -> K.Yes(N.fits(Nat.add(k, w), n)):
  match k:
    case 0n:
      h
    case 1n++p:
      %Q.halves(n) : K.Yes(N.fits(1n+Nat.add(p, w), _))
      Q.fits.bit(Q.odd(n), Q.half(n), Nat.add(p, w), fits.halved(p, w, Q.half(n), h))

def halved.fits(k: Nat, +w: Nat, +n: Nat, h: K.Yes(N.fits(Nat.add(k, w), n))) -> K.Yes(N.fits(w, Q.halved(k, n))):
  match k:
    case 0n:
      h
    case 1n++p:
      halved.fits(p, w, Q.half(n), Q.fits.half(n, Nat.add(p, w), h))
