# compiler: the memory that the law grants is enough
# ==================================================
#
# Program.need counts bytes: 64 for each node of the program's size and of the largest term,
# and 2^24. The run in the low language counts words of eight bytes (Select: Need.words).
# Here is that the first is more than the second. The large constants are variables: Bend
# would count to them.

import Base
import ../../Shared/proofs/kit.bend as Kt
import ../../Shared/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si

# a <= b, or b < a
def total(a: Nat, b: Nat) -> Li.Le(a, b) | Li.Le(1n+b, a):
  match a b:
    case 0n 0n:
      Inl{{==}}
    case 0n 1n+_:
      Inl{{==}}
    case 1n+p 0n:
      Inr{Kt.le.of_zero(p)}
    case 1n+p 1n+q:
      total(p, q)

def V(i: Nat) -> Li.E:
  Li.V{i}

def Sum(a: Li.E, b: Li.E) -> Li.E:
  Li.P{a, b}

def Mul(n: Nat, a: Li.E) -> Li.E:
  Li.M{n, a}

def no.less(n: Nat, -X: Type, h: Li.Le(1n+n, n)) -> X:
  match n:
    case 0n:
      Kt.ff(X, h)
    case 1n+p:
      no.less(p, X, h)

# half of a half of a half
def le.eighth(+a: Nat, +b: Nat, +h: Li.Le(Nat.mul(8n, a), Nat.mul(8n, b))) -> Li.Le(a, b):
  {\{Inl: g => g; \{Inr: g => no.less(Nat.mul(8n, b), Li.Le(a, b), Li.le([a, b], [Li.W{8n, Sum(Li.C{1n}, V(1n)), V(0n)}, Li.F{Mul(8n, V(0n)), Mul(8n, V(1n))}], Sum(Li.C{1n}, Mul(8n, V(1n))), Mul(8n, V(1n)), (g, (h, {==})))); \{}}} : @t2: Li.Le(a, b) | Li.Le(1n+b, a) -> Li.Le(a, b)}(total(a, b))
