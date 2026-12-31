# flat: small facts for the laws of weight_spec.bend
# ==================================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/lin.bend as Li
import ./asks.bend as A
import ./bytes.bend as By
import ../../../Shared/proofs/nums.bend as Nu

# a sum with the larger of a and b
def with.max(q: Nat, +a: Nat, +b: Nat, m: Nat, h: {Nat.is_le(Nat.add(q, a), m) == True{} : Bool}, g: {Nat.is_le(Nat.add(q, b), m) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, Nat.max(a, b)), m) == True{} : Bool}:
  match q m:
    case 0n +m0:
      A.max.le(a, b, m0, h, g)
    case 1n+(+p) 1n+(+m1):
      with.max(p, a, b, m1, h, g)
    case 1n+(+p) 0n:
      K.ff({Nat.is_le(Nat.add(1n+p, Nat.max(a, b)), 0n) == True{} : Bool}, h)

def sub.most(n: Nat, a: Nat, +m: Nat, h: {Nat.is_le(a, Nat.add(n, m)) == True{} : Bool}) -> {Nat.is_le(Nat.sub(a, n), m) == True{} : Bool}:
  match n a:
    case 0n +a0:
      %Equal.sym(Nat, Nat.sub(a0, 0n), a0, K.sub.zero(a0)) : {Nat.is_le(_, m) == True{} : Bool}
      h
    case 1n+(+p) 0n:
      K.le.of_zero(m)
    case 1n+(+p) 1n+(+b):
      sub.most(p, b, m, h)

# a sum with a, less n
def with.sub(q: Nat, +a: Nat, +n: Nat, m: Nat, h0: {Nat.is_le(q, m) == True{} : Bool}, h: {Nat.is_le(Nat.add(q, a), Nat.add(n, m)) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, Nat.sub(a, n)), m) == True{} : Bool}:
  match q m:
    case 0n +m0:
      sub.most(n, a, m0, h)
    case 1n+(+p) 1n+(+m1):
      with.sub(p, a, n, m1, h0, %K.add.succ(n, m1) : {Nat.is_le(1n+Nat.add(p, a), _) == True{} : Bool}; h)
    case 1n+(+p) 0n:
      K.ff({Nat.is_le(Nat.add(1n+p, Nat.sub(a, n)), 0n) == True{} : Bool}, h0)

def words.le(dead: Bool) -> {Nat.is_le(Nat.mul(2n, By.Fun.words(dead)), 8n) == True{} : Bool}:
  match dead:
    case False{}:
      {==}
    case True{}:
      {==}

def least.left(+a: Nat, +b: Nat, +m: Nat, h: {Nat.is_le(Nat.add(a, b), m) == True{} : Bool}) -> {Nat.is_le(a, m) == True{} : Bool}:
  K.le.trans(a, Nat.add(a, b), m, K.le.add(a, b), h)

# By.Fun.cost with b for its 5000 bytes. In sums b is a variable: the Lean kernel counts a number of
# 5000 down one by one where it compares two sums
def Cost(+b: Nat, +nw: Nat, x: Nat, m: Nat, y: Nat) -> Nat:
  Nat.max(Nat.add(Nu.n42(), Nat.add(Nat.mul(2n, nw), x)),
    Nat.max(Nat.sub(Nat.add(Nu.n47(), Nat.add(Nat.mul(2n, nw), m)), Nu.n123()), Nat.sub(Nat.add(Nu.n61(), Nat.add(Nat.mul(2n, nw), y)), b)))

# a function of nw words in a sum: each of its three forms fits
def with.any(+b: Nat, +q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: {Nat.is_le(Nat.add(q, Nat.add(Nu.n42(), Nat.add(Nat.mul(2n, nw), x))), m) == True{} : Bool}, g: {Nat.is_le(Nat.add(q, Nat.add(Nu.n47(), Nat.add(Nat.mul(2n, nw), y))), Nat.add(Nu.n123(), m)) == True{} : Bool}, i: {Nat.is_le(Nat.add(q, Nat.add(Nu.n61(), Nat.add(Nat.mul(2n, nw), z))), Nat.add(b, m)) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, Cost(b, nw, x, y, z)), m) == True{} : Bool}:
  +a = Nat.add(Nu.n42(), Nat.add(Nat.mul(2n, nw), x))
  +c = Nat.add(Nu.n47(), Nat.add(Nat.mul(2n, nw), y))
  +d = Nat.add(Nu.n61(), Nat.add(Nat.mul(2n, nw), z))
  +h0 = least.left(q, a, m, h)
  with.max(q, a, Nat.max(Nat.sub(c, Nu.n123()), Nat.sub(d, b)), m, h, with.max(q, Nat.sub(c, Nu.n123()), Nat.sub(d, b), m, with.sub(q, c, Nu.n123(), m, h0, g), with.sub(q, d, b, m, h0, i)))

def with.fun(+q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: {Nat.is_le(Nat.add(q, Nat.add(Nu.n42(), Nat.add(Nat.mul(2n, nw), x))), m) == True{} : Bool}, g: {Nat.is_le(Nat.add(q, Nat.add(Nu.n47(), Nat.add(Nat.mul(2n, nw), y))), Nat.add(Nu.n123(), m)) == True{} : Bool}, i: {Nat.is_le(Nat.add(q, Nat.add(Nu.n61(), Nat.add(Nat.mul(2n, nw), z))), Nat.add(Nu.n5000(), m)) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, By.Fun.cost(nw, x, y, z)), m) == True{} : Bool}:
  with.any(Nu.n5000(), q, nw, x, y, z, m, h, g, i)

def up(+a: Nat, +b: Nat, +c: Nat, +m: Nat, h: {Nat.is_le(c, Nat.add(a, m)) == True{} : Bool}, e: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(c, Nat.add(b, m)) == True{} : Bool}:
  Li.lin([a, b, c, m], [Li.Hy{1n, Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{3n}}}, Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}], Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{3n}}, {==}, (h, (e, {==})))

# the same with 400 bytes for the largest form, which is enough nearly each time
def with.near(+q: Nat, +nw: Nat, +x: Nat, +y: Nat, +z: Nat, +m: Nat, +h: {Nat.is_le(Nat.add(q, Nat.add(Nu.n42(), Nat.add(Nat.mul(2n, nw), x))), m) == True{} : Bool}, g: {Nat.is_le(Nat.add(q, Nat.add(Nu.n47(), Nat.add(Nat.mul(2n, nw), y))), Nat.add(Nu.n123(), m)) == True{} : Bool}, i: {Nat.is_le(Nat.add(q, Nat.add(Nu.n61(), Nat.add(Nat.mul(2n, nw), z))), Nat.add(Nu.n400(), m)) == True{} : Bool}) -> {Nat.is_le(Nat.add(q, By.Fun.cost(nw, x, y, z)), m) == True{} : Bool}:
  with.any(Nu.n5000(), q, nw, x, y, z, m, h, g, up(Nu.n400(), Nu.n5000(), Nat.add(q, Nat.add(Nu.n61(), Nat.add(Nat.mul(2n, nw), z))), m, i, {==}))

def max.l(+a: Nat, +b: Nat) -> {Nat.is_le(a, Nat.max(a, b)) == True{} : Bool}:
  A.max.l(a, b)
