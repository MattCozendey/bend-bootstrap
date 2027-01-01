# Drive, codes: the tools of the proofs
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../Naive/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ./rel.bend as R

# Facts
# -----
#
# A lemma .use takes a fact apart: it proves a goal G from a function of its parts.

def p2.use(-A: Data, -B: Data, -G: Type, h: R.P2(A, B), f: @+a: A -> @+b: B -> G) -> G:
  (+a, +b) = h
  f(a, b)

def p3.use(-A: Data, -B: Data, -C: Data, -G: Type, h: R.P3(A, B, C), f: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  p2.use(A, R.P2(B, C), G, h, a => q => p2.use(B, C, G, q, b => c => f(a, b, c)))

def p4.use(-A: Data, -B: Data, -C: Data, -E: Data, -G: Type, h: R.P4(A, B, C, E), f: @+a: A -> @+b: B -> @+c: C -> @+e: E -> G) -> G:
  p2.use(A, R.P3(B, C, E), G, h, a => q => p3.use(B, C, E, G, q, b => c => e => f(a, b, c, e)))

def sig.use(-A: Data, -B: @-x: A -> Data, -G: Type, h: Sigma<&2, &2, A, B>, f: @+x: A -> @+p: B(x) -> G) -> G:
  (+x, +p) = h
  f(x, p)

def fst(-A: Data, -B: Data, p: R.P2(A, B)) -> A:
  (x, _) = p
  x

def snd(-A: Data, -B: Data, p: R.P2(A, B)) -> B:
  (_, y) = p
  y

# a fact that is used many times
def let(-A: Data, -G: Type, +x: A, f: @+a: A -> G) -> G:
  f(x)

# Maybe
# -----

def is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

def or_else(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def none.some(-A: Data, -G: Type, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> G:
  K.ff(G, Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), None{}, Some{x}, h))

def some.none(-A: Data, -G: Type, -x: A, h: {Some{x} == None{} : Maybe<&2, A>}) -> G:
  K.ft(G, Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), Some{x}, None{}, h))

def some.inj(-A: Data, -x: A, -y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => or_else(A, m, x), Some{x}, Some{y}, h)

# m has one value only
def some.one(-A: Data, -m: Maybe<&2, A>, -x: A, -y: A, h: {m == Some{x} : Maybe<&2, A>}, g: {m == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  some.inj(A, x, y, Equal.trans(Maybe<&2, A>, Some{x}, m, Some{y}, Equal.sym(Maybe<&2, A>, m, Some{x}, h), g))

# Numbers
# -------

def Le(-a: Nat, -b: Nat) -> Data:
  R.True(Nat.is_le(a, b))

def Lt(-a: Nat, -b: Nat) -> Data:
  R.True(Nat.is_lt(a, b))

def le.refl(a: Nat) -> Le(a, a):
  match a:
    case 0n:
      {==}
    case 1n+p:
      le.refl(p)

def le.trans(a: Nat, b: Nat, c: Nat, h: Le(a, b), g: Le(b, c)) -> Le(a, c):
  match a b c:
    case 0n _ 0n:
      {==}
    case 0n _ 1n+_:
      {==}
    case 1n+p 0n _:
      K.ff(Le(1n+p, c), h)
    case 1n+_ 1n+_ 0n:
      g
    case 1n+p 1n+q 1n+r:
      le.trans(p, q, r, h, g)

def le.up(a: Nat, b: Nat, h: Le(a, b)) -> Le(a, 1n+b):
  match a b:
    case 0n _:
      {==}
    case 1n+p 0n:
      K.ff(Le(1n+p, 1n), h)
    case 1n+p 1n+q:
      le.up(p, q, h)

# a < b, when 1 + a <= b
def lt.of(a: Nat, b: Nat, h: Le(1n+a, b)) -> Lt(a, b):
  match a b:
    case _ 0n:
      K.ff(Lt(a, 0n), h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.of(p, q, h)

def lt.le(a: Nat, b: Nat, h: Lt(a, b)) -> Le(1n+a, b):
  match a b:
    case 0n 0n:
      h
    case 1n+_ 0n:
      h
    case 0n 1n+q:
      Li.le.zero(q)
    case 1n+p 1n+q:
      lt.le(p, q, h)

def lt.next(+a: Nat) -> Lt(a, 1n+a):
  lt.of(a, 1n+a, le.refl(a))

def lt.up(+a: Nat, +b: Nat, h: Lt(a, b)) -> Lt(a, 1n+b):
  lt.of(a, 1n+b, le.up(1n+a, b, lt.le(a, b, h)))

def le.plus(+a: Nat, +b: Nat, +c: Nat, +d: Nat, h: Le(a, b), g: Le(c, d)) -> Le(Nat.add(a, c), Nat.add(b, d)):
  Li.le.of(Nat.add(a, c), Nat.add(b, d), Li.d.add(a, b, c, d, Li.d.of(a, b, h), Li.d.of(c, d, g)))

# a <= c + a
def le.after(c: Nat, +a: Nat) -> Le(a, Nat.add(c, a)):
  match c:
    case 0n:
      le.refl(a)
    case 1n+(+p):
      le.up(a, Nat.add(p, a), le.after(p, a))
