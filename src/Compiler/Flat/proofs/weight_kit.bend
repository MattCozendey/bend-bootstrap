# flat: small facts for the laws of weight_spec.bend
# ==================================================

import Base
import ../../shared/wasm/kit.bend as K
import ../../Naive/proofs/lin.bend as Li
import ./asks.bend as A
import ./bytes.bend as By

def Le(a: Nat, b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

# a sum with the larger of a and b
def with.max(q: Nat, +a: Nat, +b: Nat, m: Nat, h: Le(Nat.add(q, a), m), g: Le(Nat.add(q, b), m)) -> Le(Nat.add(q, Nat.max(a, b)), m):
  match q m:
    case 0n +m0:
      A.max.le(a, b, m0, h, g)
    case 1n+(+p) 1n+(+m1):
      with.max(p, a, b, m1, h, g)
    case 1n+(+p) 0n:
      K.ff(Le(Nat.add(1n+p, Nat.max(a, b)), 0n), h)

def sub.most(n: Nat, a: Nat, +m: Nat, h: Le(a, Nat.add(n, m))) -> Le(Nat.sub(a, n), m):
  match n a:
    case 0n +a0:
      %Equal.sym(Nat, Nat.sub(a0, 0n), a0, K.sub.zero(a0)) : Le(_, m)
      h
    case 1n+(+p) 0n:
      K.le.of_zero(m)
    case 1n+(+p) 1n+(+b):
      sub.most(p, b, m, h)

# a sum with a, less n
def with.sub(q: Nat, +a: Nat, +n: Nat, m: Nat, h0: Le(q, m), h: Le(Nat.add(q, a), Nat.add(n, m))) -> Le(Nat.add(q, Nat.sub(a, n)), m):
  match q m:
    case 0n +m0:
      sub.most(n, a, m0, h)
    case 1n+(+p) 1n+(+m1):
      with.sub(p, a, n, m1, h0, %K.add.succ(n, m1) : Le(1n+Nat.add(p, a), _); h)
    case 1n+(+p) 0n:
      K.ff(Le(Nat.add(1n+p, Nat.sub(a, n)), 0n), h0)

def words.le(dead: Bool) -> Le(Nat.mul(2n, By.Fun.words(dead)), 8n):
  match dead:
    case False{}:
      {==}
    case True{}:
      {==}

def least.left(+a: Nat, +b: Nat, +m: Nat, h: Le(Nat.add(a, b), m)) -> Le(a, m):
  K.le.trans(a, Nat.add(a, b), m, K.le.add(a, b), h)

# a function of nw words in a sum: each of its three forms fits
def with.fun(+q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: Le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))), m), g: Le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))), Nat.add(123n, m)), i: Le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), Nat.add(5000n, m))) ->
  Le(Nat.add(q, By.Fun.cost(nw, x, y, z)), m):
  +a = Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))
  +b = Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))
  +c = Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))
  +h0 = least.left(q, a, m, h)
  with.max(q, a, Nat.max(Nat.sub(b, 123n), Nat.sub(c, 5000n)), m, h, with.max(q, Nat.sub(b, 123n), Nat.sub(c, 5000n), m, with.sub(q, b, 123n, m, h0, g), with.sub(q, c, 5000n, m, h0, i)))

def above(p: Nat, +m: Nat) -> Le(m, Nat.add(p, m)):
  match p:
    case 0n:
      K.le.refl(m)
    case 1n+(+r):
      K.le.succ(m, Nat.add(r, m), above(r, m))

# the same with 400 bytes for the largest form. It is enough each time, and a sum with 5000 takes the
# Lean kernel some seconds
def with.near(+q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: Le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))), m), g: Le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))), Nat.add(123n, m)), i: Le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), Nat.add(400n, m))) ->
  Le(Nat.add(q, By.Fun.cost(nw, x, y, z)), m):
  +c = Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z)))
  with.fun(q, nw, x, y, z, m, h, g, K.le.trans(c, Nat.add(400n, m), Nat.add(5000n, m), i, above(4600n, m)))

def max.l(+a: Nat, +b: Nat) -> Le(a, Nat.max(a, b)):
  A.max.l(a, b)
