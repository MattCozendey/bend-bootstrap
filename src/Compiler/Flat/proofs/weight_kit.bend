# flat: small facts for the laws of weight_spec.bend
# ==================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as L
import ./bytes.bend as By
import ../../../Shared/proofs/arith.bend as A1
import ./words.bend as Swords

# a sum with the larger of a and b

# a sum with a, less n
def with.sub(q: Nat, +a: Nat, +n: Nat, m: Nat, h0: K.Yes(Nat.is_le(q, m)), h: K.Yes(Nat.is_le(Nat.add(q, a), Nat.add(n, m)))) -> K.Yes(Nat.is_le(Nat.add(q, Nat.sub(a, n)), m)):
  match q m:
    case 0n +m0:
      K.sub_le(n, a, m0, h)
    case 1n+(+p) 1n+(+m1):
      with.sub(p, a, n, m1, h0, %K.add.succ(n, m1) : K.Yes(Nat.is_le(1n+Nat.add(p, a), _)); h)
    case 1n+(+p) 0n:
      K.ff(K.Yes(Nat.is_le(Nat.add(1n+p, Nat.sub(a, n)), 0n)), h0)

def words.le(dead: Bool) -> K.Yes(Nat.is_le(Nat.mul(2n, By.Fun.words(dead)), 8n)):
  match dead:
    case False{}:
      {==}
    case True{}:
      {==}

# By.Fun.cost with b for its 5000 bytes. In sums b is a variable: the Lean kernel counts a number of
# 5000 down one by one where it compares two sums
def Cost(+b: Nat, +nw: Nat, x: Nat, m: Nat, y: Nat) -> Nat:
  Nat.max(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x)),
    Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), m)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, nw), y)), b)))

# a function of nw words in a sum: each of its three forms fits
def with.any(+b: Nat, +q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: K.Yes(Nat.is_le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))), m)), g: K.Yes(Nat.is_le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))), Nat.add(123n, m))), i: K.Yes(Nat.is_le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), Nat.add(b, m)))) -> K.Yes(Nat.is_le(Nat.add(q, Cost(b, nw, x, y, z)), m)):
  +a = Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))
  +c = Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))
  +d = Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))
  +h0 = A1.le.left(q, a, m, h)
  Swords.add.max(q, a, Nat.max(Nat.sub(c, 123n), Nat.sub(d, b)), m, h, Swords.add.max(q, Nat.sub(c, 123n), Nat.sub(d, b), m, with.sub(q, c, 123n, m, h0, g), with.sub(q, d, b, m, h0, i)))

# the same with 400 bytes for the largest form, which is enough nearly each time
def with.near(+q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: K.Yes(Nat.is_le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))), m)), g: K.Yes(Nat.is_le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))), Nat.add(123n, m))), i: K.Yes(Nat.is_le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), Nat.add(400n, m)))) -> K.Yes(Nat.is_le(Nat.add(q, By.Fun.cost(nw, x, y, z)), m)):
  with.any(5000n, q, nw, x, y, z, m, h, g, L.le([400n, 5000n, Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), m], [L.F{L.V{2n}, L.P{L.V{0n}, L.V{3n}}}, L.F{L.V{0n}, L.V{1n}}], L.V{2n}, L.P{L.V{1n}, L.V{3n}}, (i, ({==}, {==}))))

