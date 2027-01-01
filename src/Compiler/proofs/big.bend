# compiler: the constant of the law
# =================================
#
# Session.need has 16777216 bytes for what every program needs. Bend and the kernel can only
# count to such a number, one unit after the other, and the kernel takes at most 400,000,000
# steps for one def. So three defs count, once each, as far as the proof needs (first, second,
# third).
# All else speaks of U32 numbers, which nothing counts.

import Base
import ../Naive/proofs/kit.bend as K
import ../../Shared/proofs/lin.bend as Li
import ../Naive/proofs/size.bend as Si
import ../../Shared/proofs/half.bend as H
import ../Runtime/proofs/gc_num.bend as Nm
import ../../Shared/proofs/nums.bend as Nu

# Counting
# --------

# x without k times 32 units; 0 when it has fewer
def Drop(k: Nat, x: Nat) -> Nat:
  match k x:
    case 0n x0:
      x0
    case 1n+j 32n+y:
      Drop(j, y)
    case 1n+_ _:
      0n

def first() -> {Drop(U32.to_nat(131328), Nu.n16777216()) == Nu.n12574720() : Nat}:
  {==}

def second() -> {Drop(U32.to_nat(131328), Nu.n12574720()) == Nu.n8372224() : Nat}:
  {==}

def third() -> {Drop(U32.to_nat(131200), Nu.n8372224()) == Nu.n4173824() : Nat}:
  {==}

def is_more(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

# k times 32 units and the rest are in x
def drop.le(k: Nat, x: Nat, h: {is_more(Drop(k, x)) == True{} : Bool}) -> Li.Le(Nat.add(Nat.mul(Nu.n32(), k), Drop(k, x)), x):
  match k x:
    case 0n +x0:
      Si.le.refl(x0)
    case 1n+(+j) 32n+(+y):
      Li.lin([j, Drop(j, y), y], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}, Li.Ex.v{1n}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.add{Li.Ex.k{Nu.n32()}, Li.Ex.v{2n}}, {==}, (drop.le(j, y, h), {==}))
    case 1n+(+j) 0n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 0n), h)
    case 1n+(+j) 1n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 1n), h)
    case 1n+(+j) 2n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 2n), h)
    case 1n+(+j) 3n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 3n), h)
    case 1n+(+j) 4n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 4n), h)
    case 1n+(+j) 5n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 5n), h)
    case 1n+(+j) 6n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 6n), h)
    case 1n+(+j) 7n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 7n), h)
    case 1n+(+j) 8n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 8n), h)
    case 1n+(+j) 9n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 9n), h)
    case 1n+(+j) 10n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 10n), h)
    case 1n+(+j) 11n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 11n), h)
    case 1n+(+j) 12n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 12n), h)
    case 1n+(+j) 13n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 13n), h)
    case 1n+(+j) 14n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 14n), h)
    case 1n+(+j) 15n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), 15n), h)
    case 1n+(+j) 16n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n16()), h)
    case 1n+(+j) 17n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n17()), h)
    case 1n+(+j) 18n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n18()), h)
    case 1n+(+j) 19n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n19()), h)
    case 1n+(+j) 20n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n20()), h)
    case 1n+(+j) 21n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n21()), h)
    case 1n+(+j) 22n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n22()), h)
    case 1n+(+j) 23n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n23()), h)
    case 1n+(+j) 24n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n24()), h)
    case 1n+(+j) 25n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n25()), h)
    case 1n+(+j) 26n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n26()), h)
    case 1n+(+j) 27n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n27()), h)
    case 1n+(+j) 28n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n28()), h)
    case 1n+(+j) 29n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n29()), h)
    case 1n+(+j) 30n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n30()), h)
    case 1n+(+j) 31n:
      K.ff(Li.Le(Nat.add(Nat.mul(Nu.n32(), 1n+j), 0n), Nu.n31()), h)

def drop.at(+k: Nat, +x: Nat, +d: Nat, +e: {Drop(k, x) == d : Nat}, m: {is_more(d) == True{} : Bool}) -> Li.Le(Nat.add(Nat.mul(Nu.n32(), k), d), x):
  %e : Li.Le(Nat.add(Nat.mul(Nu.n32(), k), _), x)
  drop.le(k, x, (%Equal.sym(Nat, Drop(k, x), d, e) : {is_more(_) == True{} : Bool}; m : {is_more(Drop(k, x)) == True{} : Bool}))

# c has n times 32 units, when k times 32 leave d of it, l times 32 leave e of d, m times 32
# leave f of e, and k + l + m is n
def all(+k: Nat, +l: Nat, +m: Nat, +c: Nat, +d: Nat, +e: Nat, +f: Nat, +n: Nat, h: {Drop(k, c) == d : Nat}, g: {Drop(l, d) == e : Nat}, i: {Drop(m, e) == f : Nat}, p: {is_more(d) == True{} : Bool}, q: {is_more(e) == True{} : Bool}, r: {is_more(f) == True{} : Bool},
  s: {Nat.add(k, Nat.add(l, m)) == n : Nat}) -> Li.Le(Nat.mul(Nu.n32(), n), c):
  %s : Li.Le(Nat.mul(Nu.n32(), _), c)
  Li.lin([k, l, m, c, d, e, f], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nu.n32(), Li.Ex.v{0n}}, Li.Ex.v{4n}}, Li.Ex.v{3n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nu.n32(), Li.Ex.v{1n}}, Li.Ex.v{5n}}, Li.Ex.v{4n}}, Li.Hy{1n, Li.Ex.add{Li.Ex.mul{Nu.n32(), Li.Ex.v{2n}}, Li.Ex.v{6n}}, Li.Ex.v{5n}}],
    Li.Ex.mul{Nu.n32(), Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}}, Li.Ex.v{3n}, {==}, (drop.at(k, c, d, h, p), (drop.at(l, d, e, g, q), (drop.at(m, e, f, i, r), {==}))))

# U32 numbers
# -----------

# a and x, when x is the number r
def sum.one(+a: U32, +r: U32, +n: U32, +x: Nat, +e: {x == U32.to_nat(r) : Nat}, f: {H.carry(a, r) == False{} : Bool}, g: {U32.add(a, r) == n : U32}) -> {Nat.add(U32.to_nat(a), x) == U32.to_nat(n) : Nat}:
  %g : {Nat.add(U32.to_nat(a), x) == U32.to_nat(_) : Nat}
  %Equal.sym(Nat, x, U32.to_nat(r), e) : {Nat.add(U32.to_nat(a), _) == U32.to_nat(U32.add(a, r)) : Nat}
  Nm.lit.add(a, r, f)

# eight times the sum of a, 2 r and k is at most m. n: a, as a Nat
def sum.le(+a: U32, +r: U32, +k: U32, +m: U32, +n: Nat, e: {U32.to_nat(a) == n : Nat}, +f1: {Nm.Times.fits(2n, r) == True{} : Bool}, +f2: {H.carry(Nm.Times(2n, r), k) == False{} : Bool}, +f3: {H.carry(a, U32.add(Nm.Times(2n, r), k)) == False{} : Bool},
  +f4: {Nm.Times.fits(8n, U32.add(a, U32.add(Nm.Times(2n, r), k))) == True{} : Bool}, +le: {U32.is_le(Nm.Times(8n, U32.add(a, U32.add(Nm.Times(2n, r), k))), m) == True{} : Bool}) ->
  Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), U32.to_nat(m)):
  +r2 = Nm.Times(2n, r)
  +s = U32.add(r2, k)
  +t = U32.add(a, s)
  %e : Li.Le(Nat.mul(8n, Nat.add(_, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), U32.to_nat(m))
  %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(r)), U32.to_nat(r2), Nm.lit.mul(2n, r, f1)) : Li.Le(Nat.mul(8n, Nat.add(U32.to_nat(a), Nat.add(_, U32.to_nat(k)))), U32.to_nat(m))
  %Equal.sym(Nat, Nat.add(U32.to_nat(r2), U32.to_nat(k)), U32.to_nat(s), Nm.lit.add(r2, k, f2)) : Li.Le(Nat.mul(8n, Nat.add(U32.to_nat(a), _)), U32.to_nat(m))
  %Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(s)), U32.to_nat(t), Nm.lit.add(a, s, f3)) : Li.Le(Nat.mul(8n, _), U32.to_nat(m))
  %Equal.sym(Nat, Nat.mul(8n, U32.to_nat(t)), U32.to_nat(Nm.Times(8n, t)), Nm.lit.mul(8n, t, f4)) : Li.Le(_, U32.to_nat(m))
  Nm.lit.le(Nm.Times(8n, t), m, le)

# 32 times u, as 4 times 8 times u: so fewer sums tell that each has 32 bits
def Times32(+u: U32) -> U32:
  Nm.Times(4n, Nm.Times(8n, u))

def times32(+u: U32, f8: {Nm.Times.fits(8n, u) == True{} : Bool}, f4: {Nm.Times.fits(4n, Nm.Times(8n, u)) == True{} : Bool}) -> {Nat.mul(Nu.n32(), U32.to_nat(u)) == U32.to_nat(Times32(u)) : Nat}:
  %{Li.mul.mul(4n, 8n, U32.to_nat(u)) : {Nat.mul(4n, Nat.mul(8n, U32.to_nat(u))) == Nat.mul(Nu.n32(), U32.to_nat(u)) : Nat}} : {_ == U32.to_nat(Times32(u)) : Nat}
  %Equal.sym(Nat, Nat.mul(8n, U32.to_nat(u)), U32.to_nat(Nm.Times(8n, u)), Nm.lit.mul(8n, u, f8)) : {Nat.mul(4n, _) == U32.to_nat(Times32(u)) : Nat}
  Nm.lit.mul(4n, Nm.Times(8n, u), f4)

# the same with 32 times u for m, below c
def under(+a: U32, +r: U32, +k: U32, +u: U32, +n: Nat, +c: Nat, f8: {Nm.Times.fits(8n, u) == True{} : Bool}, f4: {Nm.Times.fits(4n, Nm.Times(8n, u)) == True{} : Bool}, le: Li.Le(Nat.mul(Nu.n32(), U32.to_nat(u)), c),
  h: Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), U32.to_nat(Times32(u)))) -> Li.Le(Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k)))), c):
  +x = Nat.mul(8n, Nat.add(n, Nat.add(Nat.mul(2n, U32.to_nat(r)), U32.to_nat(k))))
  Si.le.trans(x, Nat.mul(Nu.n32(), U32.to_nat(u)), c, (%Equal.sym(Nat, Nat.mul(Nu.n32(), U32.to_nat(u)), U32.to_nat(Times32(u)), times32(u, f8, f4)) : Li.Le(x, _); h : Li.Le(x, Nat.mul(Nu.n32(), U32.to_nat(u)))), le)

def counted() -> Li.Le(Nat.mul(Nu.n32(), U32.to_nat(393856)), Nu.n16777216()):
  all(U32.to_nat(131328), U32.to_nat(131328), U32.to_nat(131200), Nu.n16777216(), Nu.n12574720(), Nu.n8372224(), Nu.n4173824(), U32.to_nat(393856), first(), second(), third(), {==}, {==}, {==},
    sum.one(131328, 262528, 393856, Nat.add(U32.to_nat(131328), U32.to_nat(131200)), sum.one(131328, 131200, 262528, U32.to_nat(131200), {==}, {==}, {==}), {==}, {==}))

# what every run needs is in what every program gets. 262144: the room that the optimizer
# allows for a block (Build/program.bend: prog.room); 1051000: Select/proofs/spec.bend, Need.words
def enough() -> Li.Le(Nat.mul(8n, Nat.add(Nu.n24(), Nat.add(Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(1051000)))), Nu.n16777216()):
  under(24, 262144, 1051000, 393856, Nu.n24(), Nu.n16777216(), {==}, {==}, counted(), sum.le(24, 262144, 1051000, Times32(393856), Nu.n24(), {==}, {==}, {==}, {==}, {==}, {==}))
