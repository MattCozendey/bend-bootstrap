# Facts about Nat: sums, differences, order, the largest and the smallest
# =======================================================================

import Base
import ./kit.bend as K
import ./lin.bend as L

# Sums
# ----

def add.both(-a: Nat, -b: Nat, -c: Nat, -d: Nat, e: {a == c : Nat}, g: {b == d : Nat}) -> {Nat.add(a, b) == Nat.add(c, d) : Nat}:
  %e : {Nat.add(a, b) == Nat.add(_, d) : Nat}
  %g : {Nat.add(a, b) == Nat.add(a, _) : Nat}
  {==}

# a + (b + c), with a and b changed
def add.turn(+a: Nat, +b: Nat, +c: Nat) -> {Nat.add(Nat.add(a, b), c) == Nat.add(b, Nat.add(a, c)) : Nat}:
  %Equal.sym(Nat, Nat.add(Nat.add(a, b), c), Nat.add(a, Nat.add(b, c)), K.add.assoc(a, b, c)) : {_ == Nat.add(b, Nat.add(a, c)) : Nat}
  K.add.swap(b, a, c)

def add.cut(n: Nat, -a: Nat, -b: Nat, h: {Nat.add(n, a) == Nat.add(n, b) : Nat}) -> {a == b : Nat}:
  match n:
    case 0n:
      h
    case 1n++p:
      add.cut(p, a, b, K.succ.inj(Nat.add(p, a), Nat.add(p, b), h))

def add.none.l(a: Nat, -b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {a == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      K.zero.succ({1n+p == 0n : Nat}, Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

def add.none.r(a: Nat, -b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> {b == 0n : Nat}:
  match a:
    case 0n:
      h
    case 1n++p:
      K.zero.succ({b == 0n : Nat}, Nat.add(p, b), Equal.sym(Nat, 1n+Nat.add(p, b), 0n, h))

def eq.add(a: Nat, b: Nat) -> {Nat.is_eq(a, Nat.add(a, b)) == Nat.is_eq(b, 0n) : Bool}:
  match a:
    case 0n:
      {\{Zero: {==}; \{Succ: _ => {==}; \{}}} : @b2: Nat -> {Nat.is_eq(0n, b2) == Nat.is_eq(b2, 0n) : Bool}}(b)
    case 1n+p:
      eq.add(p, b)

# Differences
# -----------

def sub.le(a: Nat, b: Nat) -> K.Yes(Nat.is_le(Nat.sub(a, b), a)):
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.le.refl(p)
    case 1n++p 1n++q:
      K.le.succ(Nat.sub(p, q), p, sub.le(p, q))

def sub.same(n: Nat) -> {Nat.sub(n, n) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      sub.same(p)

def sub.sub(a: Nat, b: Nat, c: Nat) -> {Nat.sub(Nat.sub(a, b), c) == Nat.sub(a, Nat.add(b, c)) : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {\{Zero: {==}; \{Succ: _ => {==}; \{}}} : @c2: Nat -> {Nat.sub(0n, c2) == 0n : Nat}}(c)
    case 1n+p 1n+q:
      sub.sub(p, q, c)

def sub.none(l: Nat, s: Nat, e: {Nat.sub(l, s) == 0n : Nat}) -> K.Yes(Nat.is_le(l, s)):
  match l s:
    case 0n p:
      K.le.of_zero(p)
    case 1n+q 0n:
      K.zero.succ(K.Yes(False{}), q, Equal.sym(Nat, 1n+q, 0n, e))
    case 1n+q 1n+p:
      sub.none(q, p, e)

def sub.some(l: Nat, s: Nat, +k: Nat, e: {Nat.sub(l, s) == 1n+k : Nat}) -> {l == Nat.add(s, 1n+k) : Nat}:
  match l s:
    case _ 0n:
      e
    case 0n 1n+p:
      K.zero.succ({0n == 1n+Nat.add(p, 1n+k) : Nat}, k, e)
    case 1n++q 1n++p:
      %sub.some(q, p, k, e) : {1n+q == 1n+_ : Nat}
      {==}

# Order
# -----

def le.next(+a: Nat) -> K.Yes(Nat.is_le(a, 1n+a)):
  K.le.succ(a, a, K.le.refl(a))

def lt.next(a: Nat) -> K.Yes(Nat.is_lt(a, 1n+a)):
  match a:
    case 0n:
      {==}
    case 1n+p:
      lt.next(p)

def lt.add(a: Nat, -b: Nat) -> K.Yes(Nat.is_lt(a, Nat.add(a, 1n+b))):
  match a:
    case 0n:
      {==}
    case 1n+p:
      lt.add(p, b)

def lt.sum(a: Nat, -b: Nat) -> K.Yes(Nat.is_lt(a, 1n+Nat.add(a, b))):
  match a:
    case 0n:
      {==}
    case 1n+p:
      lt.sum(p, b)

def lt.self(a: Nat) -> K.No(Nat.is_lt(a, a)):
  match a:
    case 0n:
      {==}
    case 1n+p:
      lt.self(p)

def lt.none(a: Nat) -> K.No(Nat.is_lt(a, 0n)):
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def lt.past(a: Nat, b: Nat) -> K.No(Nat.is_lt(Nat.add(a, b), a)):
  match a:
    case 0n:
      lt.none(b)
    case 1n+p:
      lt.past(p, b)

def lt.cut(n: Nat, -a: Nat, -b: Nat, h: K.Yes(Nat.is_lt(Nat.add(n, a), Nat.add(n, b)))) -> K.Yes(Nat.is_lt(a, b)):
  match n:
    case 0n:
      h
    case 1n+p:
      lt.cut(p, a, b, h)

# the largest and smallest part of a sum
def le.left(a: Nat, -b: Nat, c: Nat, h: K.Yes.of6(a, b, c)) -> K.Yes(Nat.is_le(a, c)):
  match a c:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      h
    case 1n+p 1n+q:
      le.left(p, b, q, h)

def le.back(+a: Nat, +b: Nat, +c: Nat, h: K.Yes.of6(a, b, c)) -> K.Yes(Nat.is_le(b, c)):
  L.trans.up3(b, a, c, h)

def le.to(-a: Nat, -b: Nat, -c: Nat, h: K.Yes(Nat.is_le(a, b)), e: {b == c : Nat}) -> K.Yes(Nat.is_le(a, c)):
  %e : K.Yes(Nat.is_le(a, _))
  h

def le.double(n: Nat) -> K.Yes(Nat.is_le(n, Nat.double(n))):
  match n:
    case 0n:
      {==}
    case 1n++p:
      K.le.succ(p, Nat.double(p), le.double(p))

# a sum of more than b is past b
def lt.back(+a: Nat, +b: Nat, +c: Nat, h: K.Yes(Nat.is_le(Nat.add(1n+a, b), c))) -> K.Yes(Nat.is_lt(b, c)):
  K.le.lt(b, c, le.back(a, 1n+b, c, (%Equal.sym(Nat, Nat.add(a, 1n+b), 1n+Nat.add(a, b), K.add.succ(a, b)) : K.Yes(Nat.is_le(_, c)); h)))

def le.more(+a: Nat, +b: Nat, -c: Nat, h: K.Yes(Nat.is_le(a, b)), e: {c == 1n+b : Nat}) -> K.Yes(Nat.is_le(a, c)):
  %Equal.sym(Nat, c, 1n+b, e) : K.Yes(Nat.is_le(a, _))
  K.le.succ(a, b, h)

def lt.gt(a: Nat, b: Nat) -> {Nat.is_lt(a, b) == Cmp.is_gt(Nat.cmp(b, a)) : Bool}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.gt(p, q)

# The largest
# -----------

def max.l(a: Nat, b: Nat) -> K.Yes(Nat.is_le(a, Nat.max(a, b))):
  match a b:
    case 0n b2:
      K.le.of_zero(b2)
    case 1n++p 0n:
      K.le.refl(p)
    case 1n+p 1n+q:
      max.l(p, q)

def max.r(a: Nat, b: Nat) -> K.Yes(Nat.is_le(b, Nat.max(a, b))):
  match a b:
    case 0n +b2:
      K.le.refl(b2)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      max.r(p, q)

def max.le(a: Nat, b: Nat, c: Nat, h: K.Yes(Nat.is_le(a, c)), g: K.Yes(Nat.is_le(b, c))) -> K.Yes(Nat.is_le(Nat.max(a, b), c)):
  match a b c:
    case 0n _ _:
      g
    case 1n+_ 0n _:
      h
    case 1n+_ 1n+_ 0n:
      h
    case 1n+p 1n+q 1n+r:
      max.le(p, q, r, h, g)

def max.is.r(+a: Nat, +b: Nat, -x: Nat, e: {x == b : Nat}) -> K.Yes(Nat.is_le(x, Nat.max(a, b))):
  %Equal.sym(Nat, x, b, e) : K.Yes(Nat.is_le(_, Nat.max(a, b)))
  max.r(a, b)

def max.zero(a: Nat) -> {Nat.max(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def max.same(a: Nat) -> {Nat.max(a, a) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n++p:
      %max.same(p) : {1n+Nat.max(p, p) == 1n+_ : Nat}
      {==}

def max.comm(a: Nat, b: Nat) -> {Nat.max(a, b) == Nat.max(b, a) : Nat}:
  match a b:
    case 0n b2:
      Equal.sym(Nat, Nat.max(b2, 0n), b2, max.zero(b2))
    case 1n+_ 0n:
      {==}
    case 1n++p 1n++q:
      %max.comm(p, q) : {1n+Nat.max(p, q) == 1n+_ : Nat}
      {==}

def max.assoc(a: Nat, b: Nat, c: Nat) -> {Nat.max(Nat.max(a, b), c) == Nat.max(a, Nat.max(b, c)) : Nat}:
  match a b c:
    case 0n _ _:
      {==}
    case 1n+_ 0n _:
      {==}
    case 1n+_ 1n+_ 0n:
      {==}
    case 1n++p 1n++q 1n++r:
      %max.assoc(p, q, r) : {1n+Nat.max(Nat.max(p, q), r) == 1n+_ : Nat}
      {==}

# The smallest
# ------------

def min.comm(a: Nat, b: Nat) -> {Nat.min(a, b) == Nat.min(b, a) : Nat}:
  match a b:
    case _ 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n++p 1n++q:
      %min.comm(p, q) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def min.l(a: Nat, b: Nat) -> K.Yes(Nat.is_le(Nat.min(a, b), a)):
  match a b:
    case 0n _:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      min.l(p, q)

def min.r(+a: Nat, +b: Nat) -> K.Yes(Nat.is_le(Nat.min(a, b), b)):
  %min.comm(b, a) : K.Yes(Nat.is_le(_, b))
  min.l(b, a)

def min.is(a: Nat, b: Nat, h: K.Yes(Nat.is_le(a, b))) -> {Nat.min(a, b) == a : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff({0n == 1n+p : Nat}, h)
    case 1n++p 1n++q:
      %min.is(p, q, h) : {1n+Nat.min(p, q) == 1n+_ : Nat}
      {==}

def max.is(a: Nat, b: Nat, h: K.Yes(Nat.is_le(a, b))) -> {Nat.max(a, b) == b : Nat}:
  match a b:
    case 0n _:
      {==}
    case 1n++p 0n:
      K.ff({1n+p == 0n : Nat}, h)
    case 1n++p 1n++q:
      %max.is(p, q, h) : {1n+Nat.max(p, q) == 1n+_ : Nat}
      {==}
