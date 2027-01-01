# compiler: the memory that the law grants is enough
# ==================================================
#
# Program.need counts bytes: 64 for each node of the program's size and of the largest term,
# and 2^24. The run in the low language counts words of eight bytes (Select: Need.words).
# Here is that the first is more than the second. The large constants are variables: Bend
# would count to them.

import Base
import ../Naive/proofs/kit.bend as K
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
      K.ff(X, h)
    case 1n+p:
      no.less(p, X, h)

def le.eighth.of(+a: Nat, +b: Nat, +h: Li.Le(Nat.mul(8n, a), Nat.mul(8n, b)), t: Li.Le(a, b) | Li.Le(1n+b, a)) -> Li.Le(a, b):
  match t:
    case Inl{g}:
      g
    case Inr{+g}:
      no.less(Nat.mul(8n, b), Li.Le(a, b),
        Li.le([a, b], [Li.W{8n, Sum(Li.C{1n}, V(1n)), V(0n)}, Li.F{Mul(8n, V(0n)), Mul(8n, V(1n))}], Sum(Li.C{1n}, Mul(8n, V(1n))), Mul(8n, V(1n)), (g, (h, {==}))))

# half of a half of a half
def le.eighth(+a: Nat, +b: Nat, +h: Li.Le(Nat.mul(8n, a), Nat.mul(8n, b))) -> Li.Le(a, b):
  le.eighth.of(a, b, h, total(a, b))

# W: the most words that the run in Flow holds; R: the most that a block or an input asks
# for; S: the program's size; L: the largest term; I: the most that an input asks for. c, r
# and k: the constants of the law, of the optimizer (Room.limit) and of the collector
# (Need.words). Y: the bytes of the memory, and Z its words
def enough(+W: Nat, +R: Nat, +S: Nat, +L: Nat, +I: Nat, +c: Nat, +r: Nat, +k: Nat, +Y: Nat, +Z: Nat,
  hW: Li.Le(Nat.mul(2n, W), Nat.add(16n, Nat.mul(5n, L))),
  hR: Li.Le(R, Nat.add(Nat.add(r, Nat.mul(4n, S)), I)),
  hI: Li.Le(Nat.mul(8n, I), L),
  hc: Li.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, r), k))), c),
  hY: Li.Le(Nat.add(Nat.mul(64n, Nat.add(S, L)), c), Y),
  hZ: Li.Le(Y, Nat.mul(8n, Z))) -> Li.Le(Nat.add(Nat.mul(3n, W), Nat.add(Nat.mul(2n, R), k)), Z):
  le.eighth(Nat.add(Nat.mul(3n, W), Nat.add(Nat.mul(2n, R), k)), Z,
    Li.le([W, R, S, L, I, c, r, k, Y, Z], [Li.W{12n, Mul(2n, V(0n)), Sum(Li.C{16n}, Mul(5n, V(3n)))}, Li.W{16n, V(1n), Sum(Sum(V(6n), Mul(4n, V(2n))), V(4n))}, Li.W{2n, Mul(8n, V(4n)), V(3n)},
        Li.F{Mul(8n, Sum(Li.C{24n}, Sum(Mul(2n, V(6n)), V(7n)))), V(5n)}, Li.F{Sum(Mul(64n, Sum(V(2n), V(3n))), V(5n)), V(8n)}, Li.F{V(8n), Mul(8n, V(9n))}], Mul(8n, Sum(Mul(3n, V(0n)), Sum(Mul(2n, V(1n)), V(7n)))), Mul(8n, V(9n)), (hW, (hR, (hI, (hc, (hY, (hZ, {==}))))))))
