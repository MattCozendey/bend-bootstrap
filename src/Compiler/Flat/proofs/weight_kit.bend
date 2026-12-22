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

# By.Fun.cost with b for its 5000 bytes. In sums b is a variable: the Lean kernel counts a number of
# 5000 down one by one where it compares two sums
def Cost(+b: Nat, +nw: Nat, x: Nat, m: Nat, y: Nat) -> Nat:
  Nat.max(Nat.add(42n, Nat.add(Nat.mul(2n, nw), x)),
    Nat.max(Nat.sub(Nat.add(47n, Nat.add(Nat.mul(2n, nw), m)), 123n), Nat.sub(Nat.add(61n, Nat.add(Nat.mul(2n, nw), y)), b)))

# a function of nw words in a sum: each of its three forms fits
def with.any(+b: Nat, +q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: Le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))), m), g: Le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))), Nat.add(123n, m)), i: Le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), Nat.add(b, m))) -> Le(Nat.add(q, Cost(b, nw, x, y, z)), m):
  +a = Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))
  +c = Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))
  +d = Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))
  +h0 = least.left(q, a, m, h)
  with.max(q, a, Nat.max(Nat.sub(c, 123n), Nat.sub(d, b)), m, h, with.max(q, Nat.sub(c, 123n), Nat.sub(d, b), m, with.sub(q, c, 123n, m, h0, g), with.sub(q, d, b, m, h0, i)))

def with.fun(+q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: Le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))), m), g: Le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))), Nat.add(123n, m)), i: Le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), Nat.add(5000n, m))) -> Le(Nat.add(q, By.Fun.cost(nw, x, y, z)), m):
  with.any(5000n, q, nw, x, y, z, m, h, g, i)

def up(+a: Nat, +b: Nat, +c: Nat, +m: Nat, h: Le(c, Nat.add(a, m)), e: Le(a, b)) -> Le(c, Nat.add(b, m)):
  Li.lin([a, b, c, m], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (h, (e, {==})))

# the same with 400 bytes for the largest form, which is enough nearly each time
def with.near(+q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: Le(Nat.add(q, Nat.add(42n, Nat.add(Nat.mul(2n, nw), x))), m), g: Le(Nat.add(q, Nat.add(47n, Nat.add(Nat.mul(2n, nw), y))), Nat.add(123n, m)), i: Le(Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), Nat.add(400n, m))) -> Le(Nat.add(q, By.Fun.cost(nw, x, y, z)), m):
  with.any(5000n, q, nw, x, y, z, m, h, g, up(400n, 5000n, Nat.add(q, Nat.add(61n, Nat.add(Nat.mul(2n, nw), z))), m, i, {==}))

def max.l(+a: Nat, +b: Nat) -> Le(a, Nat.max(a, b)):
  A.max.l(a, b)
