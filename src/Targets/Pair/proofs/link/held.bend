# How many blocks a side has
# ==========================
#
# num counts the numbers below n that a table has a row for. So it is never more than n, whatever the tree looks like, and it gets less when a row goes.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/amount.bend as Am
import ../../link.bend as L
import ./dues.bend as Du
import ./tables.bend as Tb
import ./outs.bend as Tu

def one(m: Maybe<&2, U32>) -> Nat:
  match m:
    case Some{_}:
      1n
    case None{}:
      0n

def num(n: Nat, +t: L.Dict(U32)) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+m):
      Nat.add(one(Tr.Tree.get(~U32, t, U32.from_nat(m))), num(m, t))

def one.most(m: Maybe<&2, U32>) -> Tu.Le(one(m), 1n):
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

# LAW
def num.most(n: Nat, +t: L.Dict(U32)) -> Tu.Le(num(n, t), n):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Tu.add.le(one(Tr.Tree.get(~U32, t, U32.from_nat(m))), num(m, t), 1n, m, one.most(Tr.Tree.get(~U32, t, U32.from_nat(m))), num.most(m, t))

def one.pick(b: Bool, +m: Maybe<&2, U32>) -> Tu.Le(one(Tb.pick(U32, b, None{}, m)), one(m)):
  match b:
    case True{}:
      K.le.of_zero(one(m))
    case False{}:
      K.le.refl(one(m))

def one.del(+t: L.Dict(U32), +k: U32, +j: U32) -> Tu.Le(one(Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j)), one(Tr.Tree.get(~U32, t, j))):
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), j), Tb.pick(U32, U32.is_eq(k, j), None{}, Tr.Tree.get(~U32, t, j)), Tb.dict.del(~U32, t, k, j)) : Tu.Le(one(_), one(Tr.Tree.get(~U32, t, j)))
  one.pick(U32.is_eq(k, j), Tr.Tree.get(~U32, t, j))

def del.le(n: Nat, +t: L.Dict(U32), +k: U32) -> Tu.Le(num(n, Tr.Tree.del(~U32, t, k)), num(n, t)):
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      +s = {Tr.Tree.del(~U32, t, k) : L.Dict(U32)}
      +j = {U32.from_nat(m) : U32}
      Tu.add.le(one(Tr.Tree.get(~U32, s, j)), num(m, s), one(Tr.Tree.get(~U32, t, j)), num(m, t), one.del(t, k, j), del.le(m, t, k))

def some.one(m: Maybe<&2, U32>, h: {Maybe.is_some(&2, U32, m) == True{} : Bool}) -> Tu.Le(1n, one(m)):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def less.of(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}, e: {Nat.is_eq(a, b) == False{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, e)
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.lt.zero({Nat.is_lt(1n+p, 0n) == True{} : Bool}, p, h)
    case 1n+(+p) 1n+(+q):
      less.of(p, q, h, e)

def gone(+t: L.Dict(U32), +k: U32) -> {Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), k) == None{} : Maybe<&2, U32>}:
  Tp.del.same(~U32, t, k)

# the row of k is that of the number m
def del.here(+t: L.Dict(U32), +k: U32, +m: Nat, e: {Nat.is_eq(U32.to_nat(k), m) == True{} : Bool}, h: {Maybe.is_some(&2, U32, Tr.Tree.get(~U32, t, k)) == True{} : Bool}) ->
  Tu.Le(1n+one(Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), U32.from_nat(m))), one(Tr.Tree.get(~U32, t, U32.from_nat(m)))):
  %K.eq.nat(U32.to_nat(k), m, e) : Tu.Le(1n+one(Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), U32.from_nat(_))), one(Tr.Tree.get(~U32, t, U32.from_nat(_))))
  %Equal.sym(U32, U32.from_nat(U32.to_nat(k)), k, Na.from.to(k)) : Tu.Le(1n+one(Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), _)), one(Tr.Tree.get(~U32, t, _)))
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.del(~U32, t, k), k), None{}, gone(t, k)) : Tu.Le(1n+one(_), one(Tr.Tree.get(~U32, t, k)))
  some.one(Tr.Tree.get(~U32, t, k), h)

def del.if(b: Bool, +n: Nat, +t: L.Dict(U32), +k: U32, +e: {Nat.is_eq(U32.to_nat(k), n) == b : Bool}, +g: {Nat.is_lt(U32.to_nat(k), 1n+n) == True{} : Bool}, +h: {Maybe.is_some(&2, U32, Tr.Tree.get(~U32, t, k)) == True{} : Bool},
  ih: {Nat.is_lt(U32.to_nat(k), n) == True{} : Bool} -> Tu.Le(1n+num(n, Tr.Tree.del(~U32, t, k)), num(n, t))) -> Tu.Le(1n+num(1n+n, Tr.Tree.del(~U32, t, k)), num(1n+n, t)):
  match b:
    case True{}:
      +s = {Tr.Tree.del(~U32, t, k) : L.Dict(U32)}
      +j = {U32.from_nat(n) : U32}
      Tu.add.le(1n+one(Tr.Tree.get(~U32, s, j)), num(n, s), one(Tr.Tree.get(~U32, t, j)), num(n, t), del.here(t, k, n, e, h), del.le(n, t, k))
    case False{}:
      +s = {Tr.Tree.del(~U32, t, k) : L.Dict(U32)}
      +j = {U32.from_nat(n) : U32}
      %K.add.succ(one(Tr.Tree.get(~U32, s, j)), num(n, s)) : Tu.Le(_, num(1n+n, t))
      Tu.add.le(one(Tr.Tree.get(~U32, s, j)), 1n+num(n, s), one(Tr.Tree.get(~U32, t, j)), num(n, t), one.del(t, k, j), ih(less.of(U32.to_nat(k), n, g, e)))

# LAW: a row that goes
def del.less(n: Nat, +t: L.Dict(U32), +k: U32, +g: {Nat.is_lt(U32.to_nat(k), n) == True{} : Bool}, +h: {Maybe.is_some(&2, U32, Tr.Tree.get(~U32, t, k)) == True{} : Bool}) -> Tu.Le(1n+num(n, Tr.Tree.del(~U32, t, k)), num(n, t)):
  match n:
    case 0n:
      K.lt.zero(Tu.Le(1n, 0n), U32.to_nat(k), g)
    case 1n+(+m):
      del.if(Nat.is_eq(U32.to_nat(k), m), m, t, k, {==}, g, h, i => del.less(m, t, k, i, h))

# more than each number
def top() -> Nat:
  Du.numbers()

def top.is(k: U32) -> {Nat.is_lt(U32.to_nat(k), top()) == True{} : Bool}:
  match k:
    case U32{+w}:
      Am.to.lt(Nu.n32(), w)

# The outside
# -----------

def has(l: L.Link) -> L.Dict(U32):
  L.View.has(L.Side.view(L.Link.side(l, L.Who.out{})))

def of(l: L.Link) -> Nat:
  num(top(), has(l))

# The number
# ----------
#
# w is what comes first, then b, then z. b is at most n, and z at most 1

def wide(+n: Nat) -> Nat:
  2n+Nat.add(n, n)

def order(+n: Nat, w: Nat, +b: Nat, +z: Nat) -> Nat:
  Nat.add(Nat.mul(w, wide(n)), Nat.add(Nat.add(b, b), z))

def mul.le(a: Nat, b: Nat, +k: Nat, h: Tu.Le(a, b)) -> Tu.Le(Nat.mul(a, k), Nat.mul(b, k)):
  match a b:
    case 0n +c:
      K.le.of_zero(Nat.mul(c, k))
    case 1n+(+p) 0n:
      K.ff(Tu.Le(Nat.mul(1n+p, k), 0n), h)
    case 1n+(+p) 1n+(+q):
      Tu.add.le(k, Nat.mul(p, k), k, Nat.mul(q, k), K.le.refl(k), mul.le(p, q, k, h))

def first.lin(+p: Nat, +q: Nat, +n: Nat, +b1: Nat, +b2: Nat, +z1: Nat, +z2: Nat, h: Tu.Le(Nat.add(2n+Nat.add(n, n), p), q), g: Tu.Le(b1, n), i: Tu.Le(z1, 1n)) -> Tu.Le(1n+Nat.add(p, Nat.add(Nat.add(b1, b1), z1)), Nat.add(q, Nat.add(Nat.add(b2, b2), z2))):
  Li.lin([p, q, n, b1, b2, z1, z2],
    [Li.Hy{1n, Li.Ex.add{Li.Ex.add{Li.Ex.k{2n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}}, Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{3n}, Li.Ex.v{2n}}, Li.Hy{1n, Li.Ex.v{5n}, Li.Ex.k{1n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{4n}, Li.Ex.v{4n}}, Li.Ex.v{6n}}}, {==}, Tuple{h, Tuple{g, Tuple{i, {==}}}})

def next.lin(+p: Nat, +q: Nat, +b1: Nat, +b2: Nat, +z1: Nat, +z2: Nat, h: Tu.Le(p, q), g: Tu.Le(1n+b1, b2), i: Tu.Le(z1, 1n)) -> Tu.Le(1n+Nat.add(p, Nat.add(Nat.add(b1, b1), z1)), Nat.add(q, Nat.add(Nat.add(b2, b2), z2))):
  Li.lin([p, q, b1, b2, z1, z2],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{2n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.v{4n}, Li.Ex.k{1n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}}, {==}, Tuple{h, Tuple{g, Tuple{i, {==}}}})

def last.lin(+p: Nat, +q: Nat, +b1: Nat, +b2: Nat, +z1: Nat, +z2: Nat, h: Tu.Le(p, q), g: Tu.Le(b1, b2), i: Tu.Le(1n+z1, z2)) -> Tu.Le(1n+Nat.add(p, Nat.add(Nat.add(b1, b1), z1)), Nat.add(q, Nat.add(Nat.add(b2, b2), z2))):
  Li.lin([p, q, b1, b2, z1, z2],
    [Li.Hy{1n, Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Hy{2n, Li.Ex.v{2n}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{4n}}, Li.Ex.v{5n}}],
    Li.Ex.add{Li.Ex.k{1n}, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{2n}}, Li.Ex.v{4n}}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.add{Li.Ex.v{3n}, Li.Ex.v{3n}}, Li.Ex.v{5n}}}, {==}, Tuple{h, Tuple{g, Tuple{i, {==}}}})

# LAW: w gets less
def order.first(+n: Nat, +w1: Nat, +w2: Nat, +b1: Nat, +b2: Nat, +z1: Nat, +z2: Nat, h: Tu.Le(1n+w1, w2), g: Tu.Le(b1, n), i: Tu.Le(z1, 1n)) -> {Nat.is_lt(order(n, w1, b1, z1), order(n, w2, b2, z2)) == True{} : Bool}:
  K.le.lt(order(n, w1, b1, z1), order(n, w2, b2, z2), first.lin(Nat.mul(w1, wide(n)), Nat.mul(w2, wide(n)), n, b1, b2, z1, z2, mul.le(1n+w1, w2, wide(n), h), g, i))

# LAW: w is not more, and b gets less
def order.next(+n: Nat, +w1: Nat, +w2: Nat, +b1: Nat, +b2: Nat, +z1: Nat, +z2: Nat, h: Tu.Le(w1, w2), g: Tu.Le(1n+b1, b2), i: Tu.Le(z1, 1n)) -> {Nat.is_lt(order(n, w1, b1, z1), order(n, w2, b2, z2)) == True{} : Bool}:
  K.le.lt(order(n, w1, b1, z1), order(n, w2, b2, z2), next.lin(Nat.mul(w1, wide(n)), Nat.mul(w2, wide(n)), b1, b2, z1, z2, mul.le(w1, w2, wide(n), h), g, i))

# LAW: only z gets less
def order.last(+n: Nat, +w1: Nat, +w2: Nat, +b1: Nat, +b2: Nat, +z1: Nat, +z2: Nat, h: Tu.Le(w1, w2), g: Tu.Le(b1, b2), i: Tu.Le(1n+z1, z2)) -> {Nat.is_lt(order(n, w1, b1, z1), order(n, w2, b2, z2)) == True{} : Bool}:
  K.le.lt(order(n, w1, b1, z1), order(n, w2, b2, z2), last.lin(Nat.mul(w1, wide(n)), Nat.mul(w2, wide(n)), b1, b2, z1, z2, mul.le(w1, w2, wide(n), h), g, i))

# LAW: the most
def order.most(+n: Nat, +w: Nat, +m: Nat, +b: Nat, +z: Nat, h: Tu.Le(w, m), +g: Tu.Le(b, n), i: Tu.Le(z, 1n)) -> Tu.Le(order(n, w, b, z), order(n, m, n, 1n)):
  Tu.add.le(Nat.mul(w, wide(n)), Nat.add(Nat.add(b, b), z), Nat.mul(m, wide(n)), Nat.add(Nat.add(n, n), 1n), mul.le(w, m, wide(n), h), Tu.add.le(Nat.add(b, b), z, Nat.add(n, n), 1n, Tu.add.le(b, b, n, n, g, g), i))
