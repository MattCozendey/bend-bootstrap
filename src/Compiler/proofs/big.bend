# compiler: the constant of the law
# =================================
#
# Program.need has 16777216 bytes for what every program needs. Bend and the kernel can only
# count to such a number, one unit after the other, and the kernel takes at most 400,000,000
# steps for one def. So three defs count, once each, as far as the proof needs (first, second,
# third).
# All else speaks of U32 numbers, which nothing counts.

import Base
import ../../Shared/proofs/lin.bend as L
import ../Naive/proofs/size.bend as Si
import ../../Shared/proofs/half.bend as H
import ../Runtime/proofs/gc_num.bend as Nm
import ../../Shared/proofs/kit.bend as K1

# Counting
# --------

# x without k times 32 units; 0 when it has fewer
def add.of2(j: Nat) -> Nat:
  Nat.add(Nat.mul(32n, 1n+j), 0n)

def Drop(k: Nat, x: Nat) -> Nat:
  match k x:
    case 0n x0:
      x0
    case 1n+j 32n+y:
      Drop(j, y)
    case 1n+_ _:
      0n

def first() -> {Drop(U32.to_nat(131328), 16777216n) == 12574720n : Nat}:
  {==}

def second() -> {Drop(U32.to_nat(131328), 12574720n) == 8372224n : Nat}:
  {==}

def third() -> {Drop(U32.to_nat(131200), 8372224n) == 4173824n : Nat}:
  {==}

def is_more(n: Nat) -> Bool:
  match n:
    case 0n:
      False{}
    case 1n+_:
      True{}

# k times 32 units and the rest are in x
def drop.le(k: Nat, x: Nat, h: K1.Yes(is_more(Drop(k, x)))) -> L.Le(Nat.add(Nat.mul(32n, k), Drop(k, x)), x):
  match k x:
    case 0n +x0:
      K1.le.refl(x0)
    case 1n+(+j) 32n+(+y):
      L.le([j, Drop(j, y), y], [L.F{L.P{L.M{32n, L.V{0n}}, L.V{1n}}, L.V{2n}}], L.P{L.m.P(), L.V{1n}}, L.P{L.C{32n}, L.V{2n}}, (drop.le(j, y, h), {==}))
    case 1n+(+j) 0n:
      K1.ff(L.Le(add.of2(j), 0n), h)
    case 1n+(+j) 1n:
      K1.ff(L.Le(add.of2(j), 1n), h)
    case 1n+(+j) 2n:
      K1.ff(L.Le(add.of2(j), 2n), h)
    case 1n+(+j) 3n:
      K1.ff(L.Le(add.of2(j), 3n), h)
    case 1n+(+j) 4n:
      K1.ff(L.Le(add.of2(j), 4n), h)
    case 1n+(+j) 5n:
      K1.ff(L.Le(add.of2(j), 5n), h)
    case 1n+(+j) 6n:
      K1.ff(L.Le(add.of2(j), 6n), h)
    case 1n+(+j) 7n:
      K1.ff(L.Le(add.of2(j), 7n), h)
    case 1n+(+j) 8n:
      K1.ff(L.Le(add.of2(j), 8n), h)
    case 1n+(+j) 9n:
      K1.ff(L.Le(add.of2(j), 9n), h)
    case 1n+(+j) 10n:
      K1.ff(L.Le(add.of2(j), 10n), h)
    case 1n+(+j) 11n:
      K1.ff(L.Le(add.of2(j), 11n), h)
    case 1n+(+j) 12n:
      K1.ff(L.Le(add.of2(j), 12n), h)
    case 1n+(+j) 13n:
      K1.ff(L.Le(add.of2(j), 13n), h)
    case 1n+(+j) 14n:
      K1.ff(L.Le(add.of2(j), 14n), h)
    case 1n+(+j) 15n:
      K1.ff(L.Le(add.of2(j), 15n), h)
    case 1n+(+j) 16n:
      K1.ff(L.Le(add.of2(j), 16n), h)
    case 1n+(+j) 17n:
      K1.ff(L.Le(add.of2(j), 17n), h)
    case 1n+(+j) 18n:
      K1.ff(L.Le(add.of2(j), 18n), h)
    case 1n+(+j) 19n:
      K1.ff(L.Le(add.of2(j), 19n), h)
    case 1n+(+j) 20n:
      K1.ff(L.Le(add.of2(j), 20n), h)
    case 1n+(+j) 21n:
      K1.ff(L.Le(add.of2(j), 21n), h)
    case 1n+(+j) 22n:
      K1.ff(L.Le(add.of2(j), 22n), h)
    case 1n+(+j) 23n:
      K1.ff(L.Le(add.of2(j), 23n), h)
    case 1n+(+j) 24n:
      K1.ff(L.Le(add.of2(j), 24n), h)
    case 1n+(+j) 25n:
      K1.ff(L.Le(add.of2(j), 25n), h)
    case 1n+(+j) 26n:
      K1.ff(L.Le(add.of2(j), 26n), h)
    case 1n+(+j) 27n:
      K1.ff(L.Le(add.of2(j), 27n), h)
    case 1n+(+j) 28n:
      K1.ff(L.Le(add.of2(j), 28n), h)
    case 1n+(+j) 29n:
      K1.ff(L.Le(add.of2(j), 29n), h)
    case 1n+(+j) 30n:
      K1.ff(L.Le(add.of2(j), 30n), h)
    case 1n+(+j) 31n:
      K1.ff(L.Le(add.of2(j), 31n), h)

def drop.at(+k: Nat, +x: Nat, +d: Nat, +e: {Drop(k, x) == d : Nat}, m: K1.Yes(is_more(d))) -> L.Le(Nat.add(Nat.mul(32n, k), d), x):
  %e : L.Le(Nat.add(Nat.mul(32n, k), _), x)
  drop.le(k, x, (%Equal.sym(Nat, Drop(k, x), d, e) : K1.Yes(is_more(_)); m : K1.Yes(is_more(Drop(k, x)))))

# U32 numbers
# -----------

# a and x, when x is the number r
def sum.one(+a: U32, +r: U32, +n: U32, +x: Nat, +e: {x == U32.to_nat(r) : Nat}, f: K1.No(H.carry(a, r)), g: {U32.add(a, r) == n : U32}) -> {Nat.add(U32.to_nat(a), x) == U32.to_nat(n) : Nat}:
  %g : {Nat.add(U32.to_nat(a), x) == U32.to_nat(_) : Nat}
  %Equal.sym(Nat, x, U32.to_nat(r), e) : {Nat.add(U32.to_nat(a), _) == U32.to_nat(U32.add(a, r)) : Nat}
  Nm.lit.add(a, r, f)

# 32 times u, as 4 times 8 times u: so fewer sums tell that each has 32 bits
def Times32(+u: U32) -> U32:
  Nm.Times(4n, Nm.Times(8n, u))

def times32(+u: U32, f8: K1.Yes(Nm.Times.fits(8n, u)), f4: K1.Yes(Nm.Times.fits(4n, Nm.Times(8n, u)))) -> {Nat.mul(32n, U32.to_nat(u)) == U32.to_nat(Times32(u)) : Nat}:
  %{L.mul.mul(4n, 8n, U32.to_nat(u)) : {Nat.mul(4n, Nat.mul(8n, U32.to_nat(u))) == Nat.mul(32n, U32.to_nat(u)) : Nat}} : {_ == U32.to_nat(Times32(u)) : Nat}
  %Equal.sym(Nat, Nat.mul(8n, U32.to_nat(u)), U32.to_nat(Nm.Times(8n, u)), Nm.lit.mul(8n, u, f8)) : {Nat.mul(4n, _) == U32.to_nat(Times32(u)) : Nat}
  Nm.lit.mul(4n, Nm.Times(8n, u), f4)

# what every run needs is in what every program gets. 262144: the room that the optimizer
# allows for a block (Build/program.bend: prog.room); 1051000: Select/proofs/spec.bend, Need.words
def enough() -> L.Le(Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(1051000)))), 16777216n):
  -t1 = U32.to_nat(Times32(393856))
  +x = Nat.mul(8n, Nat.add(24n, Nat.add(Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(1051000))))
  Si.le.trans(x, Nat.mul(32n, U32.to_nat(393856)), 16777216n, (%Equal.sym(Nat, Nat.mul(32n, U32.to_nat(393856)), t1, times32(393856, {==}, {==})) : L.Le(x, _); (+r2 = Nm.Times(2n, 262144); +s = U32.add(r2, 1051000); +t = U32.add(24, s); %{{==} : {U32.to_nat(24) == 24n : Nat}} : L.Le(Nat.mul(8n, Nat.add(_, Nat.add(Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(1051000)))), t1); %Equal.sym(Nat, Nat.mul(2n, U32.to_nat(262144)), U32.to_nat(r2), Nm.lit.mul(2n, 262144, {==})) : L.Le(Nat.mul(8n, Nat.add(U32.to_nat(24), Nat.add(_, U32.to_nat(1051000)))), t1); %Equal.sym(Nat, Nat.add(U32.to_nat(r2), U32.to_nat(1051000)), U32.to_nat(s), Nm.lit.add(r2, 1051000, {==})) : L.Le(Nat.mul(8n, Nat.add(U32.to_nat(24), _)), t1); %Equal.sym(Nat, Nat.add(U32.to_nat(24), U32.to_nat(s)), U32.to_nat(t), Nm.lit.add(24, s, {==})) : L.Le(Nat.mul(8n, _), t1); %Equal.sym(Nat, Nat.mul(8n, U32.to_nat(t)), U32.to_nat(Nm.Times(8n, t)), Nm.lit.mul(8n, t, {==})) : L.Le(_, t1); Nm.lit.le(Nm.Times(8n, t), Times32(393856), {==})) : L.Le(x, Nat.mul(32n, U32.to_nat(393856)))), (%sum.one(131328, 262528, 393856, Nat.add(U32.to_nat(131328), U32.to_nat(131200)), sum.one(131328, 131200, 262528, U32.to_nat(131200), {==}, {==}, {==}), {==}, {==}) : L.Le(Nat.mul(32n, _), 16777216n); L.le([U32.to_nat(131328), U32.to_nat(131328), U32.to_nat(131200), 16777216n, 12574720n, 8372224n, 4173824n], [L.F{L.P{L.M{32n, L.V{0n}}, L.V{4n}}, L.V{3n}}, L.F{L.P{L.M{32n, L.V{1n}}, L.V{5n}}, L.V{4n}}, L.F{L.P{L.M{32n, L.V{2n}}, L.V{6n}}, L.V{5n}}], L.M{32n, L.p.V()}, L.V{3n}, (drop.at(U32.to_nat(131328), 16777216n, 12574720n, first(), {==}), (drop.at(U32.to_nat(131328), 12574720n, 8372224n, second(), {==}), (drop.at(U32.to_nat(131200), 8372224n, 4173824n, third(), {==}), {==}))))))
