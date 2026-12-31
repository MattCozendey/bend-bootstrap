# A number from some parts
# ========================
#
# For the progress of the lanes (handover/progress.txt). The parts are the digits of a number, the one that counts most first, each below the base b. FACT falls: when one part falls and those before it stay,
# the number falls, whatever the parts after it become. FACT most: so the number is never more than Most, which knows only the base and how many parts there are. FACT push: a run with 1 + r steps left weighs 3^(1 + r). After
# a step it may have an offer with s steps, s <= r, and both together weigh less.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bits.bend as B

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def Ns() -> Data:
  List<&2, Nat>

# The number
# ----------

# p: the number of the parts before
def Num(ds: Ns(), +b: Nat, +p: Nat) -> Nat:
  match ds:
    case Nil{}:
      p
    case Con{d, r}:
      Num(r, b, Nat.add(d, Nat.mul(p, b)))

# as many parts, each below b
def Small(xs: Ns(), ys: Ns(), +b: Nat) -> Data:
  match xs ys:
    case Nil{} Nil{}:
      Unit
    case Con{x, r} Con{_, q}:
      K.P2(Le(1n+x, b), Small(r, q, b))
    case _ _:
      {False{} == True{} : Bool}

# a part of xs is less than that of ys, and those before it are the same. b: which part. True: this one
def Falls(ks: List<&2, Bool>, xs: Ns(), ys: Ns(), +b: Nat) -> Data:
  match ks xs ys:
    case Con{True{}, _} Con{x, r} Con{y, q}:
      K.P2(Le(1n+x, y), Small(r, q, b))
    case Con{False{}, ks2} Con{x, r} Con{y, q}:
      K.P2({x == y : Nat}, Falls(ks2, r, q, b))
    case _ _ _:
      {False{} == True{} : Bool}

# Products
# --------

def mul.le(p: Nat, q: Nat, +b: Nat, h: Le(p, q)) -> Le(Nat.mul(p, b), Nat.mul(q, b)):
  match p q:
    case 0n +q0:
      K.le.of_zero(Nat.mul(q0, b))
    case 1n+(+p0) 1n+(+q0):
      K.le.mono(b, Nat.mul(p0, b), Nat.mul(q0, b), mul.le(p0, q0, b, h))
    case 1n+(+p0) 0n:
      K.ff(Le(Nat.mul(1n+p0, b), Nat.mul(0n, b)), h)

# m is at most y + m
def right(y: Nat, +m: Nat) -> Le(m, Nat.add(y, m)):
  match y:
    case 0n:
      K.le.refl(m)
    case 1n+(+y0):
      K.le.succ(m, Nat.add(y0, m), right(y0, m))

def up(+x: Nat, +y: Nat, +p: Nat, +q: Nat, +b: Nat, h: Le(1n+p, q), l: Le(1n+x, b)) -> Le(1n+Nat.add(x, Nat.mul(p, b)), Nat.add(y, Nat.mul(q, b))):
  +m = Nat.mul(q, b)
  K.le.trans(1n+Nat.add(x, Nat.mul(p, b)), Nat.add(b, Nat.mul(p, b)), Nat.add(y, m), B.le.add2(1n+x, Nat.mul(p, b), b, Nat.mul(p, b), l, K.le.refl(Nat.mul(p, b))),
    K.le.trans(Nat.add(b, Nat.mul(p, b)), m, Nat.add(y, m), mul.le(1n+p, q, b, h), right(y, m)))

# The parts
# ---------

def less(xs: Ns(), ys: Ns(), +b: Nat, +p: Nat, +q: Nat, h: Le(1n+p, q), s: Small(xs, ys, b)) -> Le(1n+Num(xs, b, p), Num(ys, b, q)):
  match xs ys:
    case Nil{} Nil{}:
      h
    case Con{+x, +r} Con{+y, +z}:
      (l, s2) = s
      less(r, z, b, Nat.add(x, Nat.mul(p, b)), Nat.add(y, Nat.mul(q, b)), up(x, y, p, q, b, h, l), s2)
    case Nil{} Con{+y, +z}:
      K.ff(Le(1n+p, Num(Con{y, z}, b, q)), s)
    case Con{+x, +r} Nil{}:
      K.ff(Le(1n+Num(Con{x, r}, b, p), q), s)

# FACT
def falls(ks: List<&2, Bool>, xs: Ns(), ys: Ns(), +b: Nat, +p: Nat, h: Falls(ks, xs, ys, b)) -> Le(1n+Num(xs, b, p), Num(ys, b, p)):
  match ks xs ys:
    case Con{True{}, _} Con{+x, +r} Con{+y, +q}:
      (l, s) = h
      less(r, q, b, Nat.add(x, Nat.mul(p, b)), Nat.add(y, Nat.mul(p, b)), B.le.add2(1n+x, Nat.mul(p, b), y, Nat.mul(p, b), l, K.le.refl(Nat.mul(p, b))), s)
    case Con{False{}, +ks2} Con{+x, +r} Con{+y, +q}:
      (+e, s) = h
      (%e : Le(1n+Num(r, b, Nat.add(x, Nat.mul(p, b))), Num(q, b, Nat.add(_, Nat.mul(p, b)))); falls(ks2, r, q, b, Nat.add(x, Nat.mul(p, b)), s))
    case Nil{} +xs0 +ys0:
      K.ff(Le(1n+Num(xs0, b, p), Num(ys0, b, p)), h)
    case Con{True{}, _} Nil{} +ys0:
      K.ff(Le(1n+p, Num(ys0, b, p)), h)
    case Con{False{}, _} Nil{} +ys0:
      K.ff(Le(1n+p, Num(ys0, b, p)), h)
    case Con{True{}, _} Con{+x, +r} Nil{}:
      K.ff(Le(1n+Num(Con{x, r}, b, p), p), h)
    case Con{False{}, _} Con{+x, +r} Nil{}:
      K.ff(Le(1n+Num(Con{x, r}, b, p), p), h)

# n parts, each the base
def Tops(n: Nat, +b: Nat) -> Ns():
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      Con{b, Tops(m, b)}

# FACT: n parts below the base are less than this
def Most(+n: Nat, +b: Nat) -> Nat:
  Num(Tops(n, b), b, 1n)

def most(+n: Nat, xs: Ns(), +b: Nat, s: Small(xs, Tops(n, b), b)) -> Le(1n+Num(xs, b, 0n), Most(n, b)):
  less(xs, Tops(n, b), b, 0n, 1n, {==}, s)

# Weights
# -------

def Three(n: Nat) -> Nat:
  match n:
    case 0n:
      1n
    case 1n+(+m):
      Nat.add(Three(m), Nat.add(Three(m), Three(m)))

def three.one(n: Nat) -> Le(1n, Three(n)):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      K.le.trans(1n, Three(m), Three(1n+m), three.one(m), K.le.add(Three(m), Nat.add(Three(m), Three(m))))

def three.le(s: Nat, r: Nat, h: Le(s, r)) -> Le(Three(s), Three(r)):
  match s r:
    case 0n +r0:
      three.one(r0)
    case 1n+(+s0) 1n+(+r0):
      +i = {three.le(s0, r0, h) : Le(Three(s0), Three(r0))}
      B.le.add2(Three(s0), Nat.add(Three(s0), Three(s0)), Three(r0), Nat.add(Three(r0), Three(r0)), i, B.le.add2(Three(s0), Three(s0), Three(r0), Three(r0), i, i))
    case 1n+(+s0) 0n:
      K.ff(Le(Three(1n+s0), 1n), h)

# FACT: a step
def step(+r: Nat) -> Le(1n+Three(r), Three(1n+r)):
  B.le.add2(1n, Three(r), Three(r), Nat.add(Three(r), Three(r)), three.one(r), K.le.add(Three(r), Three(r)))

# FACT: a step with a new offer
def push(+r: Nat, +s: Nat, h: Le(s, r)) -> Le(1n+Nat.add(Three(s), Three(r)), Three(1n+r)):
  B.le.add2(1n, Nat.add(Three(s), Three(r)), Three(r), Nat.add(Three(r), Three(r)), three.one(r), B.le.add2(Three(s), Three(r), Three(r), Three(r), three.le(s, r, h), K.le.refl(Three(r))))
