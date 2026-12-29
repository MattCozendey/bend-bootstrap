import Base
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/lane.bend as L
import ../../../Shader/proofs/exp.bend as X
import ../../../Shader/proofs/code.bend as C
import ../../../Shader/proofs/loop.bend as Lo
import ../../../Shader/proofs/shader.bend as S

# How the steps of a shader grow with its turns
# =============================================

# d more after a piece of code are at most d more for all of it
def By(x: Nat, y: Nat, d: Nat) -> Data:
  L.Le(x, Nat.add(y, d))

def max.l(a: Nat, b: Nat) -> L.Le(a, Nat.max(a, b)):
  match a b:
    case 0n +b:
      K.le.of_zero(b)
    case 1n++p 0n:
      K.le.refl(p)
    case 1n+p 1n+q:
      max.l(p, q)

def max.r(a: Nat, b: Nat) -> L.Le(b, Nat.max(a, b)):
  match a b:
    case 0n +b:
      K.le.refl(b)
    case 1n++p 0n:
      K.le.of_zero(1n+p)
    case 1n+p 1n+q:
      max.r(p, q)

def max.le(a: Nat, b: Nat, c: Nat, h: L.Le(a, c), g: L.Le(b, c)) -> L.Le(Nat.max(a, b), c):
  match a b c:
    case 0n +b +c:
      g
    case 1n+p 0n +c:
      h
    case 1n+p 1n+q 0n:
      h
    case 1n+p 1n+q 1n+r:
      max.le(p, q, r, h, g)

def add.le(+x: Nat, +y: Nat, +d: Nat, h: L.Le(x, y)) -> L.Le(Nat.add(x, d), Nat.add(y, d)):
  %K.add.comm(d, x) : L.Le(_, Nat.add(y, d))
  %K.add.comm(d, y) : L.Le(Nat.add(d, x), _)
  K.le.mono(d, x, y, h)

def max.by(+a: Nat, +a2: Nat, +b: Nat, +b2: Nat, +d: Nat, h: By(a, b, d), g: By(a2, b2, d)) -> By(Nat.max(a, a2), Nat.max(b, b2), d):
  max.le(a, a2, Nat.add(Nat.max(b, b2), d), K.le.trans(a, Nat.add(b, d), Nat.add(Nat.max(b, b2), d), h, add.le(b, Nat.max(b, b2), d, max.l(b, b2))),
    K.le.trans(a2, Nat.add(b2, d), Nat.add(Nat.max(b, b2), d), g, add.le(b2, Nat.max(b, b2), d, max.r(b, b2))))

def bin.by(b: Bool, -x: Nat, -y: Nat, -d: Nat, h: By(x, y, d)) -> By(X.Bin.cost(b, x), X.Bin.cost(b, y), d):
  match b:
    case True{}:
      h
    case False{}:
      h

def exp.by(e: Sh.Exp, +x: Nat, +y: Nat, +d: Nat, h: By(x, y, d)) -> By(X.Exp.cost(e, x), X.Exp.cost(e, y), d):
  match e:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.at{_, i}:
      exp.by(i, 2n+x, 2n+y, d, h)
    case Sh.Exp.op{+o, a, +b}:
      exp.by(a, X.Exp.cost(b, X.Bin.cost(Sh.Bin.is_test(o), x)), X.Exp.cost(b, X.Bin.cost(Sh.Bin.is_test(o), y)), d,
        exp.by(b, X.Bin.cost(Sh.Bin.is_test(o), x), X.Bin.cost(Sh.Bin.is_test(o), y), d, bin.by(Sh.Bin.is_test(o), x, y, d, h)))
    case Sh.Exp.ones{a}:
      exp.by(a, 1n+x, 1n+y, d, h)
    case Sh.Exp.pick{c, +a, +b}:
      exp.by(c, 1n+X.Exp.cost(a, X.Exp.cost(b, 1n+x)), 1n+X.Exp.cost(a, X.Exp.cost(b, 1n+y)), d,
        exp.by(a, X.Exp.cost(b, 1n+x), X.Exp.cost(b, 1n+y), d, exp.by(b, 1n+x, 1n+y, d, h)))
    case Sh.Exp.lane{}:
      h

def code.by(c: Sh.Code, +x: Nat, +y: Nat, +d: Nat, +h: By(x, y, d)) -> By(C.Code.cost(c, x), C.Code.cost(c, y), d):
  match c:
    case Sh.Code.end{}:
      h
    case Sh.Code.set{_, e, +n}:
      exp.by(e, 1n+C.Code.cost(n, x), 1n+C.Code.cost(n, y), d, code.by(n, x, y, d, h))
    case Sh.Code.put{_, i, +e, +n}:
      exp.by(i, X.Exp.cost(e, 2n+C.Code.cost(n, x)), X.Exp.cost(e, 2n+C.Code.cost(n, y)), d, exp.by(e, 2n+C.Code.cost(n, x), 2n+C.Code.cost(n, y), d, code.by(n, x, y, d, h)))
    case Sh.Code.if{e, +a, +b, +n}:
      +z = C.Code.cost(n, x)
      +w = C.Code.cost(n, y)
      +g = code.by(n, x, y, d, h)
      exp.by(e, 2n+Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z)), 2n+Nat.max(C.Code.cost(a, 1n+w), C.Code.cost(b, 1n+w)), d,
        max.by(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z), C.Code.cost(a, 1n+w), C.Code.cost(b, 1n+w), d, code.by(a, 1n+z, 1n+w, d, g), code.by(b, 1n+z, 1n+w, d, g)))
    case Sh.Code.switch{e, +cs, +n}:
      exp.by(e, 1n+C.Code.cost(cs, C.Code.cost(n, x)), 1n+C.Code.cost(cs, C.Code.cost(n, y)), d,
        code.by(cs, C.Code.cost(n, x), C.Code.cost(n, y), d, code.by(n, x, y, d, h)))
    case Sh.Code.case{+a, +cs}:
      max.by(C.Code.cost(a, 1n+x), C.Code.cost(cs, x), C.Code.cost(a, 1n+y), C.Code.cost(cs, y), d, code.by(a, 1n+x, 1n+y, d, h), code.by(cs, x, y, d, h))

# what comes after is a part of it
def bin.low(b: Bool, +x: Nat, +y: Nat, h: L.Le(x, y)) -> L.Le(x, X.Bin.cost(b, y)):
  match b:
    case True{}:
      K.le.succ(x, 1n+y, K.le.succ(x, y, h))
    case False{}:
      K.le.succ(x, y, h)

def exp.low(e: Sh.Exp, +x: Nat, +y: Nat, h: L.Le(x, y)) -> L.Le(x, X.Exp.cost(e, y)):
  match e:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      K.le.succ(x, y, h)
    case Sh.Exp.at{_, i}:
      exp.low(i, x, 2n+y, K.le.succ(x, 1n+y, K.le.succ(x, y, h)))
    case Sh.Exp.op{+o, a, +b}:
      exp.low(a, x, X.Exp.cost(b, X.Bin.cost(Sh.Bin.is_test(o), y)), exp.low(b, x, X.Bin.cost(Sh.Bin.is_test(o), y), bin.low(Sh.Bin.is_test(o), x, y, h)))
    case Sh.Exp.ones{a}:
      exp.low(a, x, 1n+y, K.le.succ(x, y, h))
    case Sh.Exp.pick{c, +a, +b}:
      exp.low(c, x, 1n+X.Exp.cost(a, X.Exp.cost(b, 1n+y)), K.le.succ(x, X.Exp.cost(a, X.Exp.cost(b, 1n+y)), exp.low(a, x, X.Exp.cost(b, 1n+y), exp.low(b, x, 1n+y, K.le.succ(x, y, h)))))
    case Sh.Exp.lane{}:
      K.le.succ(x, 1n+y, K.le.succ(x, y, h))

def code.low(c: Sh.Code, +x: Nat, +y: Nat, h: L.Le(x, y)) -> L.Le(x, C.Code.cost(c, y)):
  match c:
    case Sh.Code.end{}:
      h
    case Sh.Code.set{_, e, +n}:
      exp.low(e, x, 1n+C.Code.cost(n, y), K.le.succ(x, C.Code.cost(n, y), code.low(n, x, y, h)))
    case Sh.Code.put{_, i, +e, +n}:
      exp.low(i, x, X.Exp.cost(e, 2n+C.Code.cost(n, y)), exp.low(e, x, 2n+C.Code.cost(n, y), K.le.succ(x, 1n+C.Code.cost(n, y), K.le.succ(x, C.Code.cost(n, y), code.low(n, x, y, h)))))
    case Sh.Code.if{e, +a, +b, +n}:
      +w = C.Code.cost(n, y)
      +m = Nat.max(C.Code.cost(a, 1n+w), C.Code.cost(b, 1n+w))
      exp.low(e, x, 2n+m, K.le.succ(x, 1n+m, K.le.succ(x, m, K.le.trans(x, C.Code.cost(a, 1n+w), m, code.low(a, x, 1n+w, K.le.succ(x, w, code.low(n, x, y, h))), max.l(C.Code.cost(a, 1n+w), C.Code.cost(b, 1n+w))))))
    case Sh.Code.switch{e, +cs, +n}:
      exp.low(e, x, 1n+C.Code.cost(cs, C.Code.cost(n, y)), K.le.succ(x, C.Code.cost(cs, C.Code.cost(n, y)), code.low(cs, x, C.Code.cost(n, y), code.low(n, x, y, h))))
    case Sh.Code.case{+a, +cs}:
      K.le.trans(x, C.Code.cost(cs, y), Nat.max(C.Code.cost(a, 1n+y), C.Code.cost(cs, y)), code.low(cs, x, y, h), max.r(C.Code.cost(a, 1n+y), C.Code.cost(cs, y)))

# Turns
# -----

# one turn more costs at most as much as a loop of one turn
def loop.next(k: Nat, +t: Sh.Exp, +b: Sh.Code, +r: Nat) -> By(Lo.Loop.cost(1n+k, t, b, r), Lo.Loop.cost(k, t, b, r), Lo.Loop.cost(1n, t, b, r)):
  match k:
    case 0n:
      Dv.le.right(Lo.Loop.cost(0n, t, b, r), Lo.Loop.cost(1n, t, b, r))
    case 1n++p:
      +x = Lo.Loop.cost(1n+p, t, b, r)
      +y = Lo.Loop.cost(p, t, b, r)
      +d = Lo.Loop.cost(1n, t, b, r)
      exp.by(t, 2n+Nat.max(C.Code.cost(b, 2n+x), r), 2n+Nat.max(C.Code.cost(b, 2n+y), r), d,
        max.by(C.Code.cost(b, 2n+x), r, C.Code.cost(b, 2n+y), r, d, code.by(b, 2n+x, 2n+y, d, loop.next(p, t, b, r)), K.le.add(r, d)))

def loop.first(+t: Sh.Exp, +b: Sh.Code, +r: Nat) -> By(Lo.Loop.cost(0n, t, b, r), Lo.Loop.cost(1n, t, b, r), 0n):
  +m = Nat.max(C.Code.cost(b, 2n+Lo.Loop.cost(0n, t, b, r)), r)
  exp.by(t, 2n+r, 2n+m, 0n, K.le.trans(r, m, Nat.add(m, 0n), max.r(C.Code.cost(b, 2n+Lo.Loop.cost(0n, t, b, r)), r), K.le.add(m, 0n)))

# LAW: each turn after the first one costs at most as much as a shader of one turn
def next(+k: Nat, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> By(S.Shader.cost(a, t, b, c, 1n+k), S.Shader.cost(a, t, b, c, k), S.Shader.cost(a, t, b, c, 1n)):
  +r = C.Code.cost(c, 1n)
  +d = Lo.Loop.cost(1n, t, b, r)
  +z = S.Shader.cost(a, t, b, c, k)
  K.le.trans(S.Shader.cost(a, t, b, c, 1n+k), Nat.add(z, d), Nat.add(z, S.Shader.cost(a, t, b, c, 1n)), code.by(a, 1n+Lo.Loop.cost(1n+k, t, b, r), 1n+Lo.Loop.cost(k, t, b, r), d, loop.next(k, t, b, r)),
    K.le.mono(z, d, S.Shader.cost(a, t, b, c, 1n), code.low(a, d, 1n+d, K.le.succ(d, d, K.le.refl(d)))))

def first(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code) -> L.Le(S.Shader.cost(a, t, b, c, 0n), S.Shader.cost(a, t, b, c, 1n)):
  +r = C.Code.cost(c, 1n)
  +z = S.Shader.cost(a, t, b, c, 1n)
  %K.add.zero(z) : L.Le(S.Shader.cost(a, t, b, c, 0n), _)
  code.by(a, 1n+Lo.Loop.cost(0n, t, b, r), 1n+Lo.Loop.cost(1n, t, b, r), 0n, loop.first(t, b, r))

# LAW: so k turns, of which there are 1 + n at most, cost at most 1 + n times as much as one
def turns(n: Nat, k: Nat, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, h: L.Le(k, 1n+n)) -> L.Le(S.Shader.cost(a, t, b, c, k), Nat.mul(1n+n, S.Shader.cost(a, t, b, c, 1n))):
  match n k:
    case +n 0n:
      +z = S.Shader.cost(a, t, b, c, 1n)
      K.le.trans(S.Shader.cost(a, t, b, c, 0n), z, Nat.add(z, Nat.mul(n, z)), first(a, t, b, c), K.le.add(z, Nat.mul(n, z)))
    case 0n 1n+0n:
      K.le.add(S.Shader.cost(a, t, b, c, 1n), 0n)
    case 0n 1n+(1n++p):
      K.ff(L.Le(S.Shader.cost(a, t, b, c, 2n+p), Nat.mul(1n, S.Shader.cost(a, t, b, c, 1n))), h)
    case 1n++m 1n++p:
      +z = S.Shader.cost(a, t, b, c, 1n)
      +y = S.Shader.cost(a, t, b, c, p)
      +w = Nat.mul(1n+m, z)
      K.le.trans(S.Shader.cost(a, t, b, c, 1n+p), Nat.add(y, z), Nat.add(z, w), next(p, a, t, b, c), (%K.add.comm(z, y) : L.Le(_, Nat.add(z, w)); K.le.mono(z, y, w, turns(m, p, a, t, b, c, h))))
