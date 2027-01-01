# roles: two large numbers have 32 bits
# =====================================
#
# {==} would count to 16,777,216 or 1,073,741,824 in ones, and the kernel in Lean stops at 400 million steps. Here the number is a power of two: a word with one
# bit has it.

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/half.bend as H
import ../../../../Shared/proofs/double.bend as Db
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_fits.bend as Ft
import ../../../Pair/tuning.bend as Tu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_layout.bend as Gl
import ../../../../Compiler/Select/proofs/layout.bend as Lm
import ../../../../Compiler/Select/proofs/valid.bend as V
import ../../../../Compiler/Runtime/proofs/gc_num.bend as Mu
import ../collect.bend as Co
import ../slots.bend as Ss
import ../pays.bend as Py
import ./valid_fine.bend as F
import ./field_write.bend as Fw

def Pow(k: Nat) -> Nat:
  match k:
    case 0n: 1n
    case 1n+p: Nat.double(Pow(p))

# the word with the bit k
def Bit(k: Nat) -> Word(1n+k):
  match k:
    case 0n: WCon{True{}, WNil{}}
    case 1n+(+p): WCon{False{}, Bit(p)}

def bit.nat(k: Nat) -> {N.to(1n+k, Bit(k)) == Pow(k) : Nat}:
  match k:
    case 0n: {==}
    case 1n+(+p): Equal.cong(Nat, Nat, x => Nat.double(x), N.to(1n+p, Bit(p)), Pow(p), bit.nat(p))

# a number with the bit k fits in more than k bits
def fits.wide(+k: Nat, +more: Nat) -> {N.fits(Nat.add(1n+k, more), Pow(k)) == True{} : Bool}:
  +w = {Sd.Word.pad(1n+k, more, Bit(k)) : Word(Nat.add(1n+k, more))}
  %Equal.trans(Nat, N.to(Nat.add(1n+k, more), w), N.to(1n+k, Bit(k)), Pow(k), N.to.pad(1n+k, more, Bit(k)), bit.nat(k)) : {N.fits(Nat.add(1n+k, more), _) == True{} : Bool}
  Db.fits.to(Nat.add(1n+k, more), w)

def pow.add(a: Nat, +b: Nat) -> {Nat.mul(Pow(a), Pow(b)) == Pow(Nat.add(a, b)) : Nat}:
  match a:
    case 0n: K.add.zero(Pow(b))
    case 1n+(+p): Equal.trans(Nat, Nat.mul(Nat.double(Pow(p)), Pow(b)), Nat.double(Nat.mul(Pow(p), Pow(b))), Nat.double(Pow(Nat.add(p, b))), Su.mul.even(Pow(p), Pow(b)),
      Equal.cong(Nat, Nat, x => Nat.double(x), Nat.mul(Pow(p), Pow(b)), Pow(Nat.add(p, b)), pow.add(p, b)))

# a product as the front end writes a large number: a * b + 0
def product(+i: Nat, +j: Nat, +a: Nat, +b: Nat, +ea: {Pow(i) == a : Nat}, +eb: {Pow(j) == b : Nat}) -> {Pow(Nat.add(i, j)) == Nat.add(Nat.mul(a, b), 0n) : Nat}:
  %ea : {Pow(Nat.add(i, j)) == Nat.add(Nat.mul(_, b), 0n) : Nat}
  %eb : {Pow(Nat.add(i, j)) == Nat.add(Nat.mul(Pow(i), _), 0n) : Nat}
  Equal.trans(Nat, Pow(Nat.add(i, j)), Nat.mul(Pow(i), Pow(j)), Nat.add(Nat.mul(Pow(i), Pow(j)), 0n), Equal.sym(Nat, Nat.mul(Pow(i), Pow(j)), Pow(Nat.add(i, j)), pow.add(i, j)),
    Equal.sym(Nat, Nat.add(Nat.mul(Pow(i), Pow(j)), 0n), Nat.mul(Pow(i), Pow(j)), K.add.zero(Nat.mul(Pow(i), Pow(j)))))

# n is the number with the bit k, and 32 bits hold it
def fits.of(+n: Nat, +k: Nat, +more: Nat, +w: {Nat.add(1n+k, more) == 32n : Nat}, +e: {Pow(k) == n : Nat}) -> F.Fits(n):
  Ft.fits.of(n, (%w : {N.fits(_, n) == True{} : Bool}; %e : {N.fits(Nat.add(1n+k, more), _) == True{} : Bool}; fits.wide(k, more)))

# the number, with its own name in place of the product
def named(+n: Nat, +m: Nat, +e: {n == m : Nat}, h: F.Fits(m)) -> F.Fits(n):
  %Equal.sym(Nat, n, m, e) : F.Fits(_)
  h

# FACT
def most() -> F.Fits(Py.Pays.most(Tu.pays())):
  named(Py.Pays.most(Tu.pays()), 16777216n, {==}, fits.of(16777216n, Nat.add(12n, 12n), 7n, {==}, product(12n, 12n, 4096n, 4096n, {==}, {==})))

# FACT: the number of the test of Collect.then (worker.bend)
def made() -> F.Fits(1073741824n):
  fits.of(1073741824n, Nat.add(Nat.add(6n, 12n), 12n), 1n, {==}, product(Nat.add(6n, 12n), 12n, 262144n, 4096n, product(6n, 12n, 64n, 4096n, {==}, {==}), {==}))

# The numbers of a role
# ---------------------

# a def with + parameters, since the kernel evaluates each of those once
def Sum(+d: U32, +w: U32) -> Bool:
  Gl.Sum.fits(d, w)

# the size of the slots
def Size() -> U32:
  U32.shl(Ss.Slots.count())

# three sums of the layout y with the slots of a role
def Rest(y: Rt.Layout) -> Data:
  match y:
    case Rt.Layout{+a, +n, +p, _, _, _, _, _}:
      K.P2(V.T(Sum(U32.add(a, Size()), U32.sub(n, Size()))), K.P2(V.T(Sum(U32.add(a, Size()), U32.shrn(U32.sub(U32.sub(n, Size()), p), 1n))), V.T(Sum(a, Ss.Slots.count()))))

def word(+w: U32) -> F.Fits(U32.to_nat(w)):
  Ft.fits.of(U32.to_nat(w), Db.fits.u32(w))

def two(+a: U32, +b: U32, +h: V.T(Gl.Sum.fits(a, b))) -> F.Fits(Nat.add(U32.to_nat(a), U32.to_nat(b))):
  %Gl.sum(a, b, U32.to_nat(a), U32.to_nat(b), h, {==}, {==}) : F.Fits(_)
  word(U32.add(a, b))

# FACT: Fine of valid_fine.bend for a role in the layout y. Its numbers are words, or sums of two
def fine(y: Rt.Layout, h: Rest(y)) -> F.Fine(Ss.Layout.role(y), Ss.Slots.of(y)):
  match y h:
    case Rt.Layout{+a, +n, +p, +s, +g, +w, +i, +x} Tuple{+old, Tuple{half, slots}}:
      +c = U32.add(a, Size())
      +m = U32.sub(n, Size())
      ((word(c), (Fw.fits.less(Nat.sub(Nat.add(U32.to_nat(c), U32.to_nat(m)), U32.to_nat(p)), Nat.add(U32.to_nat(c), U32.to_nat(m)), K.sub.le(Nat.add(U32.to_nat(c), U32.to_nat(m)), U32.to_nat(p)), two(c, m, old)),
        (word(p), (two(c, m, old), (word(i), (two(c, U32.shrn(U32.sub(m, p), 1n), half), word(U32.shrn(m, 4n)))))))), (word(a), (two(a, Ss.Slots.count(), slots), word(Ss.Slots.count()))))

# The sums of a layout
# --------------------

# Times.fits with the multiple t of a that it has come to, so that the kernel does not make each one from the start
def Up(n: Nat, +a: U32, +t: U32) -> Bool:
  match n:
    case 0n: True{}
    case 1n+p: Bool.not(H.carry(a, t)) && Up(p, a, U32.add(a, t))

def up(n: Nat, +a: U32, +k: Nat, +h: V.T(Up(n, a, Mu.Times(k, a))), g: V.T(Mu.Times.fits(k, a))) -> V.T(Mu.Times.fits(Nat.add(n, k), a)):
  match n h:
    case 0n _: g
    case 1n+(+p) +h:
      +c = Bool.not(H.carry(a, Mu.Times(k, a)))
      %K.add.succ(p, k) : V.T(Mu.Times.fits(_, a))
      up(p, a, 1n+k, K.and.r(c, Up(p, a, Mu.Times(1n+k, a)), h), K.and.i(c, Mu.Times.fits(k, a), K.and.l(c, Up(p, a, Mu.Times(1n+k, a)), h), g))

def times(+n: Nat, +a: U32, h: V.T(Up(n, a, Mu.Times(0n, a)))) -> V.T(Mu.Times.fits(n, a)):
  %K.add.zero(n) : V.T(Mu.Times.fits(_, a))
  up(n, a, 0n, h, {==})

def Sums(y: Rt.Layout) -> Data:
  match y:
    case Rt.Layout{+a, +b, _, +d, _, +f, _, +extra}: K.P2(V.T(Sum(a, b)), K.P2(V.T(Sum(d, U32.add(a, b))), V.T(Up(Nat.mul(1n+extra, U32.to_nat(f)), 8192, Mu.Times(0n, 8192)))))

def sums(y: Rt.Layout, h: Sums(y)) -> V.T(Lm.Layout.sums(y)):
  match y h:
    case Rt.Layout{+a, +b, _, +d, _, +f, _, +extra} Tuple{p, Tuple{q, r}}:
      K.and.i(Gl.Sum.fits(a, b), Gl.Sum.fits(d, U32.add(a, b)) && Mu.Times.fits(Nat.mul(1n+extra, U32.to_nat(f)), 8192), p,
        K.and.i(Gl.Sum.fits(d, U32.add(a, b)), Mu.Times.fits(Nat.mul(1n+extra, U32.to_nat(f)), 8192), q, times(Nat.mul(1n+extra, U32.to_nat(f)), 8192, r)))

def fits(+y: Rt.Layout, h: Sums(y), g: V.T(Gl.Again.test(y, 4294967295))) -> V.T(Lm.Layout.fits(y)):
  K.and.i(Lm.Layout.sums(y), Gl.Again.test(y, 4294967295), sums(y, h), g)

# The layout of a target as a template argument
# ---------------------------------------------

# a template puts the layout itself in the place of its name. With these the kernel compares the two layouts, and does not run the tests again
def fits.at(~memory: Rt.Layout, +y: Rt.Layout, +e: {y == memory : Rt.Layout}, h: V.T(Lm.Layout.fits(Ss.Layout.role(y)))) -> V.T(Lm.Layout.fits(Ss.Layout.role(memory))):
  %e : V.T(Lm.Layout.fits(Ss.Layout.role(_)))
  h

def fine.at(~memory: Rt.Layout, +y: Rt.Layout, +e: {y == memory : Rt.Layout}, h: F.Fine(Ss.Layout.role(y), Ss.Slots.of(y))) -> F.Fine(Ss.Layout.role(memory), Ss.Slots.of(memory)):
  %e : F.Fine(Ss.Layout.role(_), Ss.Slots.of(_))
  h
