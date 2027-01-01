import Base
import ./kit.bend as K

# Sums of numbers
# ===============
#
# An equation or an order between two sums follows from others by a computation: the terms of each
# side are counted. Every module that compares numbers uses this.

# a sum of the numbers in a list, by their places
type E is Data:
  V{i: Nat}
  C{n: Nat}
  P{x: E, y: E}
  # twice x
  T{x: E}
  # n times x, and x times n: over a number that is not known, Bend does not count to an n on the right
  M{n: Nat, x: E}
  B{n: Nat, x: E}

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
    case V{i}:
      Nth(i, xs)
    case C{n}:
      n
    case P{x, y}:
      Nat.add(Ev(x, xs), Ev(y, xs))
    case T{x}:
      Nat.double(Ev(x, xs))
    case M{n, x}:
      Nat.mul(n, Ev(x, xs))
    case B{n, x}:
      Nat.mul(Ev(x, xs), n)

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

def Times(+n: Nat, cs: List<&2, Nat>) -> List<&2, Nat>:
  match cs:
    case Nil{}:
      Nil{}
    case Con{c, r}:
      Con{Nat.mul(n, c), Times(n, r)}

def Terms.mul(+n: Nat, a: Terms) -> Terms:
  match a:
    case Terms{c, cs}:
      Terms{Nat.mul(n, c), Times(n, cs)}

def Norm(e: E) -> Terms:
  match e:
    case V{i}:
      Terms{0n, One(i)}
    case C{n}:
      Terms{n, Nil{}}
    case P{x, y}:
      Terms.add(Norm(x), Norm(y))
    case T{+x}:
      Terms.add(Norm(x), Norm(x))
    case M{n, x}:
      Terms.mul(n, Norm(x))
    case B{n, x}:
      Terms.mul(n, Norm(x))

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

def mul.zero(n: Nat) -> {Nat.mul(n, 0n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      mul.zero(p)

def mul.succ(n: Nat, +a: Nat) -> {Nat.mul(n, 1n+a) == Nat.add(n, Nat.mul(n, a)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, 1n+a), Nat.add(p, Nat.mul(p, a)), mul.succ(p, a)) : {1n+Nat.add(a, _) == 1n+Nat.add(p, Nat.add(a, Nat.mul(p, a))) : Nat}
      Equal.cong(Nat, Nat, k => 1n+k, Nat.add(a, Nat.add(p, Nat.mul(p, a))), Nat.add(p, Nat.add(a, Nat.mul(p, a))), K.add.swap(p, a, Nat.mul(p, a)))

def mul.flip(+n: Nat, a: Nat) -> {Nat.mul(n, a) == Nat.mul(a, n) : Nat}:
  match a:
    case 0n:
      mul.zero(n)
    case 1n++p:
      %mul.flip(n, p) : {Nat.mul(n, 1n+p) == Nat.add(n, _) : Nat}
      mul.succ(n, p)

def mul.sum(n: Nat, +a: Nat, +b: Nat) -> {Nat.mul(n, Nat.add(a, b)) == Nat.add(Nat.mul(n, a), Nat.mul(n, b)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, Nat.add(a, b)), Nat.add(Nat.mul(p, a), Nat.mul(p, b)), mul.sum(p, a, b)) : {Nat.add(Nat.add(a, b), _) == Nat.add(Nat.add(a, Nat.mul(p, a)), Nat.add(b, Nat.mul(p, b))) : Nat}
      four(a, b, Nat.mul(p, a), Nat.mul(p, b))

def mul.assoc(n: Nat, +c: Nat, +x: Nat) -> {Nat.mul(Nat.mul(n, c), x) == Nat.mul(n, Nat.mul(c, x)) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %mul.assoc(p, c, x) : {Nat.mul(Nat.add(c, Nat.mul(p, c)), x) == Nat.add(Nat.mul(c, x), _) : Nat}
      mul.add(c, Nat.mul(p, c), x)

def dot.times(+n: Nat, cs: List<&2, Nat>, xs: List<&2, Nat>) -> {Dot(Times(n, cs), xs) == Nat.mul(n, Dot(cs, xs)) : Nat}:
  match cs xs:
    case Nil{} _:
      Equal.sym(Nat, Nat.mul(n, 0n), 0n, mul.zero(n))
    case Con{_, _} Nil{}:
      Equal.sym(Nat, Nat.mul(n, 0n), 0n, mul.zero(n))
    case Con{+c, +r} Con{+x, +t}:
      %Equal.sym(Nat, Nat.mul(n, Nat.add(Nat.mul(c, x), Dot(r, t))), Nat.add(Nat.mul(n, Nat.mul(c, x)), Nat.mul(n, Dot(r, t))), mul.sum(n, Nat.mul(c, x), Dot(r, t))) : {Nat.add(Nat.mul(Nat.mul(n, c), x), Dot(Times(n, r), t)) == _ : Nat}
      %dot.times(n, r, t) : {Nat.add(Nat.mul(Nat.mul(n, c), x), Dot(Times(n, r), t)) == Nat.add(Nat.mul(n, Nat.mul(c, x)), _) : Nat}
      %mul.assoc(n, c, x) : {Nat.add(Nat.mul(Nat.mul(n, c), x), Dot(Times(n, r), t)) == Nat.add(_, Dot(Times(n, r), t)) : Nat}
      {==}

def val.mul(+n: Nat, a: Terms, +xs: List<&2, Nat>) -> {Val(Terms.mul(n, a), xs) == Nat.mul(n, Val(a, xs)) : Nat}:
  match a:
    case Terms{+c, +cs}:
      %Equal.sym(Nat, Nat.mul(n, Nat.add(c, Dot(cs, xs))), Nat.add(Nat.mul(n, c), Nat.mul(n, Dot(cs, xs))), mul.sum(n, c, Dot(cs, xs))) : {Nat.add(Nat.mul(n, c), Dot(Times(n, cs), xs)) == _ : Nat}
      %dot.times(n, cs, xs) : {Nat.add(Nat.mul(n, c), Dot(Times(n, cs), xs)) == Nat.add(Nat.mul(n, c), _) : Nat}
      {==}

def twice(n: Nat) -> {Nat.add(n, n) == Nat.double(n) : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.add(p, 1n+p), 1n+Nat.add(p, p), K.add.succ(p, p)) : {1n+_ == 2n+Nat.double(p) : Nat}
      Equal.cong(Nat, Nat, k => 2n+k, Nat.add(p, p), Nat.double(p), twice(p))

def ev(e: E, +xs: List<&2, Nat>) -> {Val(Norm(e), xs) == Ev(e, xs) : Nat}:
  match e:
    case V{i}:
      dot.one(i, xs)
    case C{n}:
      K.add.zero(n)
    case P{+x, +y}:
      %Equal.sym(Nat, Val(Terms.add(Norm(x), Norm(y)), xs), Nat.add(Val(Norm(x), xs), Val(Norm(y), xs)), val.add(Norm(x), Norm(y), xs)) : {_ == Nat.add(Ev(x, xs), Ev(y, xs)) : Nat}
      %Equal.sym(Nat, Val(Norm(x), xs), Ev(x, xs), ev(x, xs)) : {Nat.add(_, Val(Norm(y), xs)) == Nat.add(Ev(x, xs), Ev(y, xs)) : Nat}
      %Equal.sym(Nat, Val(Norm(y), xs), Ev(y, xs), ev(y, xs)) : {Nat.add(Ev(x, xs), _) == Nat.add(Ev(x, xs), Ev(y, xs)) : Nat}
      {==}
    case T{+x}:
      %Equal.sym(Nat, Val(Terms.add(Norm(x), Norm(x)), xs), Nat.add(Val(Norm(x), xs), Val(Norm(x), xs)), val.add(Norm(x), Norm(x), xs)) : {_ == Nat.double(Ev(x, xs)) : Nat}
      %Equal.sym(Nat, Val(Norm(x), xs), Ev(x, xs), ev(x, xs)) : {Nat.add(_, _) == Nat.double(Ev(x, xs)) : Nat}
      twice(Ev(x, xs))
    case M{+n, +x}:
      %ev(x, xs) : {Val(Terms.mul(n, Norm(x)), xs) == Nat.mul(n, _) : Nat}
      val.mul(n, Norm(x), xs)
    case B{+n, +x}:
      %mul.flip(n, Ev(x, xs)) : {Val(Terms.mul(n, Norm(x)), xs) == _ : Nat}
      %ev(x, xs) : {Val(Terms.mul(n, Norm(x)), xs) == Nat.mul(n, _) : Nat}
      val.mul(n, Norm(x), xs)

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

# an order that is known; W: it counts n times
type Hy is Data:
  F{l: E, r: E}
  W{n: Nat, l: E, r: E}

def Lefts(hs: List<&2, Hy>) -> E:
  match hs:
    case Nil{}:
      C{0n}
    case Con{F{l, _}, rest}:
      P{l, Lefts(rest)}
    case Con{W{n, l, _}, rest}:
      P{M{n, l}, Lefts(rest)}

def Rights(hs: List<&2, Hy>) -> E:
  match hs:
    case Nil{}:
      C{0n}
    case Con{F{_, r}, rest}:
      P{r, Rights(rest)}
    case Con{W{n, _, r}, rest}:
      P{M{n, r}, Rights(rest)}

# each left side is no more than the right one
def Given(hs: List<&2, Hy>, +xs: List<&2, Nat>) -> Data:
  match hs:
    case Nil{}:
      {0n == 0n : Nat}
    case Con{F{l, r}, rest}:
      K.P2(Le(Ev(l, xs), Ev(r, xs)), Given(rest, xs))
    case Con{W{_, l, r}, rest}:
      K.P2(Le(Ev(l, xs), Ev(r, xs)), Given(rest, xs))

def le.times(n: Nat, +a: Nat, +b: Nat, +h: Le(a, b)) -> Le(Nat.mul(n, a), Nat.mul(n, b)):
  match n:
    case 0n:
      {==}
    case 1n++p:
      le.sum(a, b, Nat.mul(p, a), Nat.mul(p, b), h, le.times(p, a, b, h))

def given(hs: List<&2, Hy>, +xs: List<&2, Nat>, h: Given(hs, xs)) -> Le(Ev(Lefts(hs), xs), Ev(Rights(hs), xs)):
  match hs:
    case Nil{}:
      {==}
    case Con{F{+l, +r}, +rest}:
      (h1, h2) = h
      le.sum(Ev(l, xs), Ev(r, xs), Ev(Lefts(rest), xs), Ev(Rights(rest), xs), h1, given(rest, xs, h2))
    case Con{W{+n, +l, +r}, +rest}:
      (h1, h2) = h
      le.sum(Nat.mul(n, Ev(l, xs)), Nat.mul(n, Ev(r, xs)), Ev(Lefts(rest), xs), Ev(Rights(rest), xs), le.times(n, Ev(l, xs), Ev(r, xs), h1), given(rest, xs, h2))

def le.cancel(c: Nat, +a: Nat, +b: Nat, h: Le(Nat.add(c, a), Nat.add(c, b))) -> Le(a, b):
  match c:
    case 0n:
      h
    case 1n++p:
      le.cancel(p, a, b, h)

def Sound(+hs: List<&2, Hy>, +a: E, +b: E) -> Bool:
  Terms.less(Norm(P{Rights(hs), a}), Norm(P{Lefts(hs), b}))

def norm.le(+a: E, +b: E, +xs: List<&2, Nat>, h: {Terms.less(Norm(a), Norm(b)) == True{} : Bool}) -> Le(Ev(a, xs), Ev(b, xs)):
  %ev(a, xs) : Le(_, Ev(b, xs))
  %ev(b, xs) : Le(Val(Norm(a), xs), _)
  terms.less(Norm(a), Norm(b), xs, h)

def le.of(+xs: List<&2, Nat>, +hs: List<&2, Hy>, +a: E, +b: E, h: Given(hs, xs), c: {Sound(hs, a, b) == True{} : Bool}) -> Le(Ev(a, xs), Ev(b, xs)):
  le.cancel(Ev(Rights(hs), xs), Ev(a, xs), Ev(b, xs),
    K.le.trans(Nat.add(Ev(Rights(hs), xs), Ev(a, xs)), Nat.add(Ev(Lefts(hs), xs), Ev(b, xs)), Nat.add(Ev(Rights(hs), xs), Ev(b, xs)),
      norm.le(P{Rights(hs), a}, P{Lefts(hs), b}, xs, c),
      le.sum(Ev(Lefts(hs), xs), Ev(Rights(hs), xs), Ev(b, xs), Ev(b, xs), given(hs, xs, h), K.le.refl(Ev(b, xs)))))

# A where b computes to True
def When(b: Bool, A: Data) -> Data:
  match b:
    case True{}:
      A
    case False{}:
      Unit

def when(b: Bool, -A: Data, f: {b == True{} : Bool} -> A) -> When(b, A):
  match b:
    case True{}:
      f({==})
    case False{}:
      Unit{}

# a <= b, from the orders hs
def le(+xs: List<&2, Nat>, +hs: List<&2, Hy>, +a: E, +b: E, h: Given(hs, xs)) -> When(Sound(hs, a, b), Le(Ev(a, xs), Ev(b, xs))):
  when(Sound(hs, a, b), Le(Ev(a, xs), Ev(b, xs)), c => le.of(xs, hs, a, b, h, c))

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
def Equals(hs: List<&2, Hy>, +xs: List<&2, Nat>) -> Data:
  match hs:
    case Nil{}:
      {0n == 0n : Nat}
    case Con{F{l, r}, rest}:
      K.P2({Ev(l, xs) == Ev(r, xs) : Nat}, Equals(rest, xs))
    case Con{W{_, l, r}, rest}:
      K.P2({Ev(l, xs) == Ev(r, xs) : Nat}, Equals(rest, xs))

def Other(hs: List<&2, Hy>) -> List<&2, Hy>:
  match hs:
    case Nil{}:
      Nil{}
    case Con{F{l, r}, rest}:
      Con{F{r, l}, Other(rest)}
    case Con{W{n, l, r}, rest}:
      Con{W{n, r, l}, Other(rest)}

def equals.le(hs: List<&2, Hy>, +xs: List<&2, Nat>, h: Equals(hs, xs)) -> Given(hs, xs):
  match hs:
    case Nil{}:
      {==}
    case Con{F{+l, +r}, rest}:
      (h1, h2) = h
      (eq.le(Ev(l, xs), Ev(r, xs), h1), equals.le(rest, xs, h2))
    case Con{W{_, +l, +r}, rest}:
      (h1, h2) = h
      (eq.le(Ev(l, xs), Ev(r, xs), h1), equals.le(rest, xs, h2))

def equals.other(hs: List<&2, Hy>, +xs: List<&2, Nat>, h: Equals(hs, xs)) -> Given(Other(hs), xs):
  match hs:
    case Nil{}:
      {==}
    case Con{F{+l, +r}, rest}:
      (h1, h2) = h
      (eq.le(Ev(r, xs), Ev(l, xs), Equal.sym(Nat, Ev(l, xs), Ev(r, xs), h1)), equals.other(rest, xs, h2))
    case Con{W{_, +l, +r}, rest}:
      (h1, h2) = h
      (eq.le(Ev(r, xs), Ev(l, xs), Equal.sym(Nat, Ev(l, xs), Ev(r, xs), h1)), equals.other(rest, xs, h2))

def eq.of(+xs: List<&2, Nat>, +hs: List<&2, Hy>, +a: E, +b: E, +h: Equals(hs, xs), c: {Sound(hs, a, b) == True{} : Bool}, d: {Sound(Other(hs), b, a) == True{} : Bool}) -> {Ev(a, xs) == Ev(b, xs) : Nat}:
  le.eq(Ev(a, xs), Ev(b, xs), le.of(xs, hs, a, b, equals.le(hs, xs, h), c), le.of(xs, Other(hs), b, a, equals.other(hs, xs, h), d))

def eq(+xs: List<&2, Nat>, +hs: List<&2, Hy>, +a: E, +b: E, +h: Equals(hs, xs)) -> When(Bool.and(Sound(hs, a, b), Sound(Other(hs), b, a)), {Ev(a, xs) == Ev(b, xs) : Nat}):
  when(Bool.and(Sound(hs, a, b), Sound(Other(hs), b, a)), {Ev(a, xs) == Ev(b, xs) : Nat},
    +c => eq.of(xs, hs, a, b, h, K.and.l(Sound(hs, a, b), Sound(Other(hs), b, a), c), K.and.r(Sound(hs, a, b), Sound(Other(hs), b, a), c)))

def flip(-l: E, -r: E, -xs: List<&2, Nat>, h: {Ev(l, xs) == Ev(r, xs) : Nat}) -> {Ev(r, xs) == Ev(l, xs) : Nat}:
  Equal.sym(Nat, Ev(l, xs), Ev(r, xs), h)

def le.up(+b: Nat, +c: Nat) -> Le(c, Nat.add(b, c)):
  %K.add.comm(c, b) : Le(c, _)
  K.le.add(c, b)

def le.right(+a: Nat, +b: Nat, +c: Nat, h: Le(a, b)) -> Le(Nat.add(a, c), Nat.add(b, c)):
  le.sum(a, b, c, c, h, K.le.refl(c))

def le.rev(+b: Nat, -a: Nat, e: {a == b : Nat}) -> Le(b, a):
  %Equal.sym(Nat, a, b, e) : Le(b, _)
  K.le.refl(b)

def mul.mul(+n: Nat, +c: Nat, +x: Nat) -> {Nat.mul(n, Nat.mul(c, x)) == Nat.mul(Nat.mul(n, c), x) : Nat}:
  Equal.sym(Nat, Nat.mul(Nat.mul(n, c), x), Nat.mul(n, Nat.mul(c, x)), mul.assoc(n, c, x))

def mul.one(n: Nat) -> {Nat.mul(n, 1n) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, m => 1n+m, Nat.mul(p, 1n), p, mul.one(p))

def cancel(+c: Nat, +x: Nat, +y: Nat, +e: {Nat.add(x, c) == Nat.add(y, c) : Nat}) -> {x == y : Nat}:
  eq([x, y, c], [F{P{V{0n}, V{2n}}, P{V{1n}, V{2n}}}], V{0n}, V{1n}, (e, {==}))

# an order, with its difference
def D(-a: Nat, -b: Nat) -> Data:
  Sigma<&2, &2, Nat, d => {Nat.add(a, d) == b : Nat}>

def d.of(+a: Nat, +b: Nat, h: Le(a, b)) -> D(a, b):
  (Nat.sub(b, a), K.le.sub(a, b, h))

def d.trans(+a: Nat, -b: Nat, -c: Nat, p: D(a, b), q: D(b, c)) -> D(a, c):
  (+d, e) = p
  (+f, g) = q
  (Nat.add(d, f), (%g : {Nat.add(a, Nat.add(d, f)) == _ : Nat}; %e : {Nat.add(a, Nat.add(d, f)) == Nat.add(_, f) : Nat}; Equal.sym(Nat, Nat.add(Nat.add(a, d), f), Nat.add(a, Nat.add(d, f)), K.add.assoc(a, d, f)) : {Nat.add(a, Nat.add(d, f)) == c : Nat}))
