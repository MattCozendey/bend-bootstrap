import Base
import ../../../../../Shared/proofs/kit.bend as K

# Sums of numbers
# ===============
#
# An equation or an order between two sums follows from others by a computation: the terms of each
# side are counted.

# a sum of the numbers in a list, by their places
type E is Data:
  E.v{i: Nat}
  E.k{n: Nat}
  E.a{x: E, y: E}
  E.d{x: E}

def Nth(i: Nat, xs: List<&2, Nat>) -> Nat:
  match i xs:
    case _ Nil{}:
      0n
    case 0n Con{x, _}:
      x
    case 1n+p Con{_, rest}:
      Nth(p, rest)

def Ev(e: E, +xs: List<&2, Nat>) -> Nat:
  match e:
    case E.v{i}:
      Nth(i, xs)
    case E.k{n}:
      n
    case E.a{x, y}:
      Nat.add(Ev(x, xs), Ev(y, xs))
    case E.d{x}:
      Nat.double(Ev(x, xs))

# how often each number is in the sum
def Dot(cs: List<&2, Nat>, xs: List<&2, Nat>) -> Nat:
  match cs xs:
    case Nil{} _:
      0n
    case Con{_, _} Nil{}:
      0n
    case Con{c, r} Con{+x, s}:
      Nat.add(Nat.mul(c, x), Dot(r, s))

def Plus(cs: List<&2, Nat>, ds: List<&2, Nat>) -> List<&2, Nat>:
  match cs ds:
    case Nil{} es:
      es
    case Con{c, r} Nil{}:
      Con{c, r}
    case Con{c, r} Con{d, s}:
      Con{Nat.add(c, d), Plus(r, s)}

def One(i: Nat) -> List<&2, Nat>:
  match i:
    case 0n:
      [1n]
    case 1n+p:
      Con{0n, One(p)}

type Terms is Data:
  Terms{c: Nat, cs: List<&2, Nat>}

def Terms.add(a: Terms, b: Terms) -> Terms:
  match a b:
    case Terms{c, cs} Terms{d, ds}:
      Terms{Nat.add(c, d), Plus(cs, ds)}

def Norm(e: E) -> Terms:
  match e:
    case E.v{i}:
      Terms{0n, One(i)}
    case E.k{n}:
      Terms{n, Nil{}}
    case E.a{x, y}:
      Terms.add(Norm(x), Norm(y))
    case E.d{+x}:
      Terms.add(Norm(x), Norm(x))

def Val(t: Terms, xs: List<&2, Nat>) -> Nat:
  match t:
    case Terms{c, cs}:
      Nat.add(c, Dot(cs, xs))

# a + b + (c + d) is a + c + (b + d)
def four(+a: Nat, +b: Nat, +c: Nat, +d: Nat) -> {Nat.add(Nat.add(a, b), Nat.add(c, d)) == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), Nat.add(c, d)), Nat.add(a, Nat.add(b, Nat.add(c, d))), K.add.assoc(a, b, Nat.add(c, d))) : {_ == Nat.add(Nat.add(a, c), Nat.add(b, d)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(a, c), Nat.add(b, d)), Nat.add(a, Nat.add(c, Nat.add(b, d))), K.add.assoc(a, c, Nat.add(b, d))) : {Nat.add(a, Nat.add(b, Nat.add(c, d))) == _ : Nat}
  Equal.cong(Nat, Nat, n => Nat.add(a, n), Nat.add(b, Nat.add(c, d)), Nat.add(c, Nat.add(b, d)), K.add.swap(c, b, d))

def mul.add(a: Nat, +b: Nat, +x: Nat) -> {Nat.mul(Nat.add(a, b), x) == Nat.add(Nat.mul(a, x), Nat.mul(b, x)) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Nat.add(p, b), x), Nat.add(Nat.mul(p, x), Nat.mul(b, x)), mul.add(p, b, x)) : {Nat.add(x, _) == Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(b, x)) : Nat}
      Equal.sym(Nat, Nat.add(Nat.add(x, Nat.mul(p, x)), Nat.mul(b, x)), Nat.add(x, Nat.add(Nat.mul(p, x), Nat.mul(b, x))), K.add.assoc(x, Nat.mul(p, x), Nat.mul(b, x)))

def dot.plus(cs: List<&2, Nat>, ds: List<&2, Nat>, xs: List<&2, Nat>) -> {Dot(Plus(cs, ds), xs) == Nat.add(Dot(cs, xs), Dot(ds, xs)) : Nat}:
  match cs ds xs:
    case Nil{} _ _:
      {==}
    case Con{+c, +r} Nil{} Nil{}:
      {==}
    case Con{+c, +r} Nil{} Con{+x, +t}:
      Equal.sym(Nat, Nat.add(Dot(Con{c, r}, Con{x, t}), 0n), Dot(Con{c, r}, Con{x, t}), K.add.zero(Dot(Con{c, r}, Con{x, t})))
    case Con{+c, +r} Con{+d, +s} Nil{}:
      {==}
    case Con{+c, +r} Con{+d, +s} Con{+x, +t}:
      %Equal.sym(Nat, Dot(Plus(r, s), t), Nat.add(Dot(r, t), Dot(s, t)), dot.plus(r, s, t)) : {Nat.add(Nat.mul(Nat.add(c, d), x), _) == Nat.add(Nat.add(Nat.mul(c, x), Dot(r, t)), Nat.add(Nat.mul(d, x), Dot(s, t))) : Nat}
      %Equal.sym(Nat, Nat.mul(Nat.add(c, d), x), Nat.add(Nat.mul(c, x), Nat.mul(d, x)), mul.add(c, d, x)) : {Nat.add(_, Nat.add(Dot(r, t), Dot(s, t))) == Nat.add(Nat.add(Nat.mul(c, x), Dot(r, t)), Nat.add(Nat.mul(d, x), Dot(s, t))) : Nat}
      four(Nat.mul(c, x), Nat.mul(d, x), Dot(r, t), Dot(s, t))

def dot.one(i: Nat, xs: List<&2, Nat>) -> {Dot(One(i), xs) == Nth(i, xs) : Nat}:
  match i xs:
    case 0n Nil{}:
      {==}
    case 0n Con{+x, +t}:
      %Equal.sym(Nat, Nat.add(Nat.add(x, 0n), 0n), Nat.add(x, 0n), K.add.zero(Nat.add(x, 0n))) : {_ == x : Nat}
      K.add.zero(x)
    case 1n+p Nil{}:
      {==}
    case 1n+p Con{_, t}:
      dot.one(p, t)

def val.add(a: Terms, b: Terms, +xs: List<&2, Nat>) -> {Val(Terms.add(a, b), xs) == Nat.add(Val(a, xs), Val(b, xs)) : Nat}:
  match a b:
    case Terms{+c, +cs} Terms{+d, +ds}:
      %Equal.sym(Nat, Dot(Plus(cs, ds), xs), Nat.add(Dot(cs, xs), Dot(ds, xs)), dot.plus(cs, ds, xs)) : {Nat.add(Nat.add(c, d), _) == Nat.add(Nat.add(c, Dot(cs, xs)), Nat.add(d, Dot(ds, xs))) : Nat}
      four(c, d, Dot(cs, xs), Dot(ds, xs))

def twice(n: Nat) -> {Nat.add(n, n) == Nat.double(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {1n+_ == 2n+Nat.double(p) : Nat}
      Equal.cong(Nat, Nat, k => 2n+k, Nat.add(p, p), Nat.double(p), twice(p))

def ev(e: E, +xs: List<&2, Nat>) -> {Val(Norm(e), xs) == Ev(e, xs) : Nat}:
  match e:
    case E.v{i}:
      dot.one(i, xs)
    case E.k{n}:
      K.add.zero(n)
    case E.a{+x, +y}:
      %Equal.sym(Nat, Val(Terms.add(Norm(x), Norm(y)), xs), Nat.add(Val(Norm(x), xs), Val(Norm(y), xs)), val.add(Norm(x), Norm(y), xs)) : {_ == Nat.add(Ev(x, xs), Ev(y, xs)) : Nat}
      %Equal.sym(Nat, Val(Norm(x), xs), Ev(x, xs), ev(x, xs)) : {Nat.add(_, Val(Norm(y), xs)) == Nat.add(Ev(x, xs), Ev(y, xs)) : Nat}
      %Equal.sym(Nat, Val(Norm(y), xs), Ev(y, xs), ev(y, xs)) : {Nat.add(Ev(x, xs), _) == Nat.add(Ev(x, xs), Ev(y, xs)) : Nat}
      {==}
    case E.d{+x}:
      %Equal.sym(Nat, Val(Terms.add(Norm(x), Norm(x)), xs), Nat.add(Val(Norm(x), xs), Val(Norm(x), xs)), val.add(Norm(x), Norm(x), xs)) : {_ == Nat.double(Ev(x, xs)) : Nat}
      %Equal.sym(Nat, Val(Norm(x), xs), Ev(x, xs), ev(x, xs)) : {Nat.add(_, _) == Nat.double(Ev(x, xs)) : Nat}
      twice(Ev(x, xs))

# Order
# -----

# no term is in a more often than in b
def Less(cs: List<&2, Nat>, ds: List<&2, Nat>) -> Bool:
  match cs ds:
    case Nil{} _:
      True{}
    case Con{0n, r} Nil{}:
      Less(r, Nil{})
    case Con{1n+_, _} Nil{}:
      False{}
    case Con{c, r} Con{d, s}:
      Bool.and(Nat.is_le(c, d), Less(r, s))

def Terms.less(a: Terms, b: Terms) -> Bool:
  match a b:
    case Terms{c, cs} Terms{d, ds}:
      Bool.and(Nat.is_le(c, d), Less(cs, ds))

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def le.sum(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Le(a, b), g: Le(c, d)) -> Le(Nat.add(a, c), Nat.add(b, d)):
  K.le.trans(Nat.add(a, c), Nat.add(a, d), Nat.add(b, d), K.le.mono(a, c, d, g),
    (%K.add.comm(d, a) : Le(_, Nat.add(b, d)); %K.add.comm(d, b) : Le(Nat.add(d, a), _); K.le.mono(d, a, b, h) : Le(Nat.add(a, d), Nat.add(b, d))))

def le.mul(c: Nat, d: Nat, +x: Nat, h: Le(c, d)) -> Le(Nat.mul(c, x), Nat.mul(d, x)):
  match c d:
    case 0n +d:
      K.le.of_zero(Nat.mul(d, x))
    case 1n+_ 0n:
      K.ff(Le(Nat.mul(c, x), Nat.mul(d, x)), h)
    case 1n++p 1n++q:
      K.le.mono(x, Nat.mul(p, x), Nat.mul(q, x), le.mul(p, q, x, h))

def less(cs: List<&2, Nat>, ds: List<&2, Nat>, xs: List<&2, Nat>, h: {Less(cs, ds) == True{} : Bool}) -> Le(Dot(cs, xs), Dot(ds, xs)):
  match cs ds xs:
    case Nil{} +ds +xs:
      K.le.of_zero(Dot(ds, xs))
    case Con{0n, _} Nil{} Nil{}:
      {==}
    case Con{0n, r} Nil{} Con{_, t}:
      less(r, Nil{}, t, h)
    case Con{1n+_, _} Nil{} _:
      K.ff(Le(Dot(cs, xs), 0n), h)
    case Con{_, _} Con{_, _} Nil{}:
      {==}
    case Con{+c, +r} Con{+d, +s} Con{+x, +t}:
      +g = {h : {Bool.and(Nat.is_le(c, d), Less(r, s)) == True{} : Bool}}
      le.sum(Nat.mul(c, x), Nat.mul(d, x), Dot(r, t), Dot(s, t), le.mul(c, d, x, K.and.l(Nat.is_le(c, d), Less(r, s), g)), less(r, s, t, K.and.r(Nat.is_le(c, d), Less(r, s), g)))

def terms.less(a: Terms, b: Terms, +xs: List<&2, Nat>, h: {Terms.less(a, b) == True{} : Bool}) -> Le(Val(a, xs), Val(b, xs)):
  match a b:
    case Terms{+c, +cs} Terms{+d, +ds}:
      +g = {h : {Bool.and(Nat.is_le(c, d), Less(cs, ds)) == True{} : Bool}}
      le.sum(c, d, Dot(cs, xs), Dot(ds, xs), K.and.l(Nat.is_le(c, d), Less(cs, ds), g), less(cs, ds, xs, K.and.r(Nat.is_le(c, d), Less(cs, ds), g)))

# From others
# -----------

type Two is Data:
  Two{l: E, r: E}

def Lefts(hs: List<&2, Two>) -> E:
  match hs:
    case Nil{}:
      E.k{0n}
    case Con{Two{l, _}, rest}:
      E.a{l, Lefts(rest)}

def Rights(hs: List<&2, Two>) -> E:
  match hs:
    case Nil{}:
      E.k{0n}
    case Con{Two{_, r}, rest}:
      E.a{r, Rights(rest)}

# each left side is no more than the right one
def Given(hs: List<&2, Two>, +xs: List<&2, Nat>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Two{l, r}, rest}:
      K.P2(Le(Ev(l, xs), Ev(r, xs)), Given(rest, xs))

def given(hs: List<&2, Two>, +xs: List<&2, Nat>, h: Given(hs, xs)) -> Le(Ev(Lefts(hs), xs), Ev(Rights(hs), xs)):
  match hs:
    case Nil{}:
      {==}
    case Con{Two{+l, +r}, +rest}:
      (h1, h2) = h
      le.sum(Ev(l, xs), Ev(r, xs), Ev(Lefts(rest), xs), Ev(Rights(rest), xs), h1, given(rest, xs, h2))

def le.cancel(c: Nat, +a: Nat, +b: Nat, h: Le(Nat.add(c, a), Nat.add(c, b))) -> Le(a, b):
  match c:
    case 0n:
      h
    case 1n++p:
      le.cancel(p, a, b, h)

def Sound(+hs: List<&2, Two>, +a: E, +b: E) -> Bool:
  Terms.less(Norm(E.a{Rights(hs), a}), Norm(E.a{Lefts(hs), b}))

def norm.le(+a: E, +b: E, +xs: List<&2, Nat>, h: {Terms.less(Norm(a), Norm(b)) == True{} : Bool}) -> Le(Ev(a, xs), Ev(b, xs)):
  %ev(a, xs) : Le(_, Ev(b, xs))
  %ev(b, xs) : Le(Val(Norm(a), xs), _)
  terms.less(Norm(a), Norm(b), xs, h)

# a <= b, from the orders hs
def le(+xs: List<&2, Nat>, +hs: List<&2, Two>, +a: E, +b: E, h: Given(hs, xs), c: {Sound(hs, a, b) == True{} : Bool}) -> Le(Ev(a, xs), Ev(b, xs)):
  le.cancel(Ev(Rights(hs), xs), Ev(a, xs), Ev(b, xs),
    K.le.trans(Nat.add(Ev(Rights(hs), xs), Ev(a, xs)), Nat.add(Ev(Lefts(hs), xs), Ev(b, xs)), Nat.add(Ev(Rights(hs), xs), Ev(b, xs)),
      norm.le(E.a{Rights(hs), a}, E.a{Lefts(hs), b}, xs, c),
      le.sum(Ev(Lefts(hs), xs), Ev(Rights(hs), xs), Ev(b, xs), Ev(b, xs), given(hs, xs, h), K.le.refl(Ev(b, xs)))))

def le.eq(a: Nat, b: Nat, h: Le(a, b), g: Le(b, a)) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      K.ff({a == b : Nat}, g)
    case 1n+_ 0n:
      K.ff({a == b : Nat}, h)
    case 1n+p 1n+q:
      Equal.cong(Nat, Nat, k => 1n+k, p, q, le.eq(p, q, h, g))

def eq.le(+a: Nat, -b: Nat, h: {a == b : Nat}) -> Le(a, b):
  %h : Le(a, _)
  K.le.refl(a)

# a = b, from the equations hs
def Equals(hs: List<&2, Two>, +xs: List<&2, Nat>) -> Data:
  match hs:
    case Nil{}:
      Unit
    case Con{Two{l, r}, rest}:
      K.P2({Ev(l, xs) == Ev(r, xs) : Nat}, Equals(rest, xs))

def Other(hs: List<&2, Two>) -> List<&2, Two>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{Two{l, r}, rest}:
      Con{Two{r, l}, Other(rest)}

def equals.le(hs: List<&2, Two>, +xs: List<&2, Nat>, h: Equals(hs, xs)) -> Given(hs, xs):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Two{+l, +r}, rest}:
      (h1, h2) = h
      (eq.le(Ev(l, xs), Ev(r, xs), h1), equals.le(rest, xs, h2))

def equals.other(hs: List<&2, Two>, +xs: List<&2, Nat>, h: Equals(hs, xs)) -> Given(Other(hs), xs):
  match hs:
    case Nil{}:
      Unit{}
    case Con{Two{+l, +r}, rest}:
      (h1, h2) = h
      (eq.le(Ev(r, xs), Ev(l, xs), Equal.sym(Nat, Ev(l, xs), Ev(r, xs), h1)), equals.other(rest, xs, h2))

def eq(+xs: List<&2, Nat>, +hs: List<&2, Two>, +a: E, +b: E, +h: Equals(hs, xs), c: {Sound(hs, a, b) == True{} : Bool}, d: {Sound(Other(hs), b, a) == True{} : Bool}) -> {Ev(a, xs) == Ev(b, xs) : Nat}:
  le.eq(Ev(a, xs), Ev(b, xs), le(xs, hs, a, b, equals.le(hs, xs, h), c), le(xs, Other(hs), b, a, equals.other(hs, xs, h), d))

def flip(-l: E, -r: E, -xs: List<&2, Nat>, h: {Ev(l, xs) == Ev(r, xs) : Nat}) -> {Ev(r, xs) == Ev(l, xs) : Nat}:
  Equal.sym(Nat, Ev(l, xs), Ev(r, xs), h)
