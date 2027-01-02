# Drive, codes: the tools of the proofs
# =====================================

import Base
import ../../../Shared/shared.bend as Sd
import ../../Code/impl.bend as Cd
import ../../../Shared/proofs/kit.bend as Kt
import ./rel.bend as R
import ../../Naive/proofs/kit.bend as K

# Facts
# -----
#
# A lemma .use takes a fact apart: it proves a goal G from a function of its parts.

def p3.use(-A: Data, -B: Data, -C: Data, -G: Type, h: Kt.P3(A, B, C), f: @+a: A -> @+b: B -> @+c: C -> G) -> G:
  Kt.both(A, Kt.P2(B, C), G, h, a => q => Kt.both(B, C, G, q, b => c => f(a, b, c)))

def p4.use(-A: Data, -B: Data, -C: Data, -E: Data, -G: Type, h: Kt.P4(A, B, C, E), f: @+a: A -> @+b: B -> @+c: C -> @+e: E -> G) -> G:
  Kt.both(A, Kt.P3(B, C, E), G, h, a => q => p3.use(B, C, E, G, q, b => c => e => f(a, b, c, e)))

def sig.use(-A: Data, -B: @-x: A -> Data, -G: Type, h: Sigma<&2, &2, A, B>, f: @+x: A -> @+p: B(x) -> G) -> G:
  (+x, p) = h
  f(x, p)

# a fact that is used many times
def let(-A: Data, -G: Type, +x: A, f: @+a: A -> G) -> G:
  f(x)

# Maybe
# -----

# Numbers
# -------

def Le(-a: Nat, -b: Nat) -> Data:
  Kt.Yes(Nat.is_le(a, b))

def Lt(-a: Nat, -b: Nat) -> Data:
  Kt.Yes(Nat.is_lt(a, b))

def fst(-A: Data, -B: Data, p: R.P2(A, B)) -> A:
  (x, _) = p
  x

def or_else(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case Some{x}:
      x
    case None{}:
      d

def snd(-A: Data, -B: Data, p: R.P2(A, B)) -> B:
  (_, y) = p
  y

# a < b, when 1 + a <= b
def lt.of(a: Nat, b: Nat, h: Le(1n+a, b)) -> Lt(a, b):
  match a b:
    case _ 0n:
      K.ff(Lt(a, 0n), h)
    case 0n 1n+_:
      {==}
    case 1n+p 1n+q:
      lt.of(p, q, h)

