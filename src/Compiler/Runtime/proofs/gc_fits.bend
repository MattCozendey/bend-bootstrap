# collector: numbers that a word holds
# ====================================
#
# An address is less than the words of 2^16 pages; a sum of two of them and of the
# words that a function may ask for has 32 bits.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/num.bend as N
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_num.bend as M
import ../../../Shared/proofs/lin.bend as L

def fits.of(+n: Nat, h: {N.fits(32n, n) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(32n, n)}, N.u32.from(n)) : {Nat.is_eq(U32.to_nat(_), n) == True{} : Bool}
  h

# a number that is at most k
def fits.le(+n: Nat, +k: U32, +h: Sp.Le(n, U32.to_nat(k))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  fits.of(n, N.fits.le(32n, n, U32.to_nat(k), h, M.lit.fits(k)))

# the two ways to say that n is at most l
def upto.le(+n: Nat, +l: U32, h: Sp.Upto(n, l)) -> Sp.Le(n, U32.to_nat(l)):
  (+f, e) = h
  %K.eq.nat(U32.to_nat(U32.from_nat(n)), n, f) : Sp.Le(_, U32.to_nat(l))
  M.lit.le(U32.from_nat(n), l, e)

def upto.of(+n: Nat, +l: U32, +h: Sp.Le(n, U32.to_nat(l))) -> Sp.Upto(n, l):
  +f = fits.le(n, l, h)
  (f, (%Equal.sym(Cmp, U32.cmp(U32.from_nat(n), l), Nat.cmp(U32.to_nat(U32.from_nat(n)), U32.to_nat(l)), M.lit.cmp(U32.from_nat(n), l)) : {Cmp.is_le(_) == True{} : Bool};
    %Equal.sym(Nat, U32.to_nat(U32.from_nat(n)), n, K.eq.nat(U32.to_nat(U32.from_nat(n)), n, f)) : Sp.Le(_, U32.to_nat(l));
    h))

# The largest memory
# ------------------
#
# Each fact is proven for any number of pages k and any bound a, from a test that
# Bend evaluates for Pages.most() and Ask.most() (gc_layout.bend says why).

# cap is at most the words of k pages
def Cap(+k: U32, +cap: Nat) -> Data:
  Sp.Le(cap, Nat.mul(U32.to_nat(k), Nt.Page.words()))

def words.eq(+k: U32, +h: {M.Twice.fits(13n, k) == True{} : Bool}) -> {U32.to_nat(M.Twice(13n, k)) == Nat.mul(U32.to_nat(k), Nt.Page.words()) : Nat}:
  Equal.trans(Nat, U32.to_nat(M.Twice(13n, k)), M.Nat.twice(13n, U32.to_nat(k)), Nat.mul(U32.to_nat(k), Nt.Page.words()), M.lit.twice(13n, k, h), M.pages.twice(U32.to_nat(k)))

def cap.le(+k: U32, +cap: Nat, +t: {M.Twice.fits(13n, k) == True{} : Bool}, c: Cap(k, cap)) -> Sp.Le(cap, U32.to_nat(M.Twice(13n, k))):
  %Equal.sym(Nat, U32.to_nat(M.Twice(13n, k)), Nat.mul(U32.to_nat(k), Nt.Page.words()), words.eq(k, t)) : {Nat.is_le(cap, _) == True{} : Bool}
  c

# the words of a memory of at most k pages
def cap.of(+k: U32, +n: Nat, h: Sp.Le(n, U32.to_nat(k))) -> Cap(k, Nat.mul(n, Nt.Page.words())):
  L.le.mul(n, U32.to_nat(k), Nt.Page.words(), h)

def Words(+n: Nat) -> Nat:
  Nat.mul(n, Nt.Page.words())

# b is the words of k pages, as a literal: a kernel that evaluates without sharing doubles
# k 13 times in each place where M.Twice(13n, k) stands
def Near.test(+a: U32, +b: U32) -> Bool:
  Bool.not(H.carry(b, b)) && Bool.not(H.carry(a, U32.add(b, b)))

def near.of(+k: U32, +a: U32, +b: U32, +n: Nat, +cap: Nat, +hb: {M.Twice(13n, k) == b : U32}, +f: {M.Twice.fits(13n, k) == True{} : Bool}, +t: {Near.test(a, b) == True{} : Bool}, +c: Cap(k, cap),
  +h: Sp.Le(n, Nat.add(U32.to_nat(a), Nat.add(cap, cap)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  +t1 = Bool.not(H.carry(b, b))
  +t2 = Bool.not(H.carry(a, U32.add(b, b)))
  +most = {(%hb : Sp.Le(cap, U32.to_nat(_)); cap.le(k, cap, f, c)) : Sp.Le(cap, U32.to_nat(b))}
  fits.le(n, U32.add(a, U32.add(b, b)),
    (%M.lit.add(a, U32.add(b, b), K.not.t(H.carry(a, U32.add(b, b)), K.and.r(t1, t2, t))) : Sp.Le(n, _);
     %M.lit.add(b, b, K.not.t(H.carry(b, b), K.and.l(t1, t2, t))) : Sp.Le(n, Nat.add(U32.to_nat(a), _));
     L.le([n, U32.to_nat(a), cap, U32.to_nat(b)], [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{2n}}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}], L.V{0n}, L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, (h, (most, (most, {==}))))
     : Sp.Le(n, U32.to_nat(U32.add(a, U32.add(b, b))))))

# These numbers stand alone: the kernel in Lean computes them once, but anew at each place in a
# goal with a variable
def most.twice() -> {M.Twice(13n, Sp.Pages.most()) == 536870912 : U32}:
  {==}

def most.fits() -> {M.Twice.fits(13n, Sp.Pages.most()) == True{} : Bool}:
  {==}

# a sum of two addresses and of the words that a function may ask for
def near(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(cap, cap)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near.of(Sp.Pages.most(), Sp.Ask.most(), 536870912, n, cap, most.twice(), most.fits(), {==}, c, h)

# the same for five addresses
def Far.test(+a: U32, +b: U32) -> Bool:
  +two = U32.add(b, b)
  +four = U32.add(two, two)
  Bool.not(H.carry(b, b)) && (Bool.not(H.carry(two, two)) && (Bool.not(H.carry(b, four)) && Bool.not(H.carry(a, U32.add(b, four)))))

def Five(+a: Nat, +b: Nat) -> Nat:
  Nat.add(a, Nat.add(b, Nat.add(Nat.add(b, b), Nat.add(b, b))))

def far.test() -> {Far.test(Sp.Ask.most(), 536870912) == True{} : Bool}:
  {==}

def cap.ask(+cap: Nat, +c: Cap(Sp.Pages.most(), cap)) -> Sp.Le(cap, U32.to_nat(Sp.Ask.most())):
  K.le.trans(cap, U32.to_nat(536870912), U32.to_nat(Sp.Ask.most()), (%most.twice() : Sp.Le(cap, U32.to_nat(_)); cap.le(Sp.Pages.most(), cap, most.fits(), c)), M.lit.le(536870912, Sp.Ask.most(), {==}))

def far(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Five(U32.to_nat(Sp.Ask.most()), cap))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  +most = {(%most.twice() : Sp.Le(cap, U32.to_nat(_)); cap.le(Sp.Pages.most(), cap, most.fits(), c)) : Sp.Le(cap, U32.to_nat(536870912))}
  +x = {L.P{L.V{2n}, L.V{2n}} : L.E}
  +z = {L.P{L.V{3n}, L.V{3n}} : L.E}
  +two = U32.add(536870912, 536870912)
  +four = U32.add(two, two)
  +five = U32.add(536870912, four)
  +t1 = Bool.not(H.carry(536870912, 536870912))
  +t2 = Bool.not(H.carry(two, two))
  +t3 = Bool.not(H.carry(536870912, four))
  +t4 = Bool.not(H.carry(Sp.Ask.most(), five))
  +r1 = {K.and.r(t1, t2 && (t3 && t4), far.test()) : {t2 && (t3 && t4) == True{} : Bool}}
  +r2 = {K.and.r(t2, t3 && t4, r1) : {t3 && t4 == True{} : Bool}}
  fits.le(n, U32.add(Sp.Ask.most(), five), (%M.lit.add(Sp.Ask.most(), five, K.not.t(H.carry(Sp.Ask.most(), five), K.and.r(t3, t4, r2))) : Sp.Le(n, _); %M.lit.add(536870912, four, K.not.t(H.carry(536870912, four), K.and.l(t3, t4, r2))) : Sp.Le(n, Nat.add(U32.to_nat(Sp.Ask.most()), _)); %M.lit.add(two, two, K.not.t(H.carry(two, two), K.and.l(t2, t3 && t4, r1))) : Sp.Le(n, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(U32.to_nat(536870912), _))); %M.lit.add(536870912, 536870912, K.not.t(H.carry(536870912, 536870912), K.and.l(t1, t2 && (t3 && t4), far.test()))) : Sp.Le(n, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(U32.to_nat(536870912), Nat.add(_, _)))); L.le([n, U32.to_nat(Sp.Ask.most()), cap, U32.to_nat(536870912)], [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{x, x}}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}], L.V{0n}, L.P{L.V{1n}, L.P{L.V{3n}, L.P{z, z}}}, (h, (most, (most, (most, (most, (most, {==}))))))) : Sp.Le(n, U32.to_nat(U32.add(Sp.Ask.most(), five)))))

def le.double(+a: Nat, +b: Nat, +h: Sp.Le(a, b)) -> Sp.Le(Nat.double(a), Nat.double(b)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), M.double.add(a)) : {Nat.is_le(_, Nat.double(b)) == True{} : Bool}
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), M.double.add(b)) : {Nat.is_le(Nat.add(a, a), _) == True{} : Bool}
  L.le.sum(a, b, a, b, h, h)

def Eight.test(+k: U32, +p: U32) -> Bool:
  M.Twice.fits(13n, k) && (Bool.not(H.carry(1, p)) && (U32.is_le(M.Twice(13n, k), U32.add(1, p)) && M.Twice.fits(3n, p)))

def eight.test() -> {Eight.test(Sp.Pages.most(), 536870911) == True{} : Bool}:
  {==}

# the address of a word of the memory
def eight(+a: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(1n+a, cap)) -> {Nt.Nat.fits8(a) == True{} : Bool}:
  +t1 = M.Twice.fits(13n, Sp.Pages.most())
  +t2 = Bool.not(H.carry(1, 536870911))
  +t3 = U32.is_le(M.Twice(13n, Sp.Pages.most()), U32.add(1, 536870911))
  +t4 = M.Twice.fits(3n, 536870911)
  +r1 = K.and.r(t1, t2 && (t3 && t4), eight.test())
  +r2 = K.and.r(t2, t3 && t4, r1)
  +top = K.le.trans(1n+a, cap, U32.to_nat(U32.add(1, 536870911)), h, K.le.trans(cap, U32.to_nat(M.Twice(13n, Sp.Pages.most())), U32.to_nat(U32.add(1, 536870911)), cap.le(Sp.Pages.most(), cap, K.and.l(t1, t2 && (t3 && t4), eight.test()), c), M.lit.le(M.Twice(13n, Sp.Pages.most()), U32.add(1, 536870911), K.and.l(t3, t4, r2))))
  +low = {(%Equal.sym(Nat, Nat.add(1n, U32.to_nat(536870911)), U32.to_nat(U32.add(1, 536870911)), M.lit.add(1, 536870911, K.not.t(H.carry(1, 536870911), K.and.l(t2, t3 && t4, r1)))) : Sp.Le(1n+a, _); top) : Sp.Le(a, U32.to_nat(536870911))}
  fits.le(M.Nat.twice(3n, a), M.Twice(3n, 536870911), (%Equal.sym(Nat, U32.to_nat(M.Twice(3n, 536870911)), M.Nat.twice(3n, U32.to_nat(536870911)), M.lit.twice(3n, 536870911, K.and.r(t3, t4, r2))) : Sp.Le(M.Nat.twice(3n, a), _); le.double(Nat.double(Nat.double(a)), Nat.double(Nat.double(U32.to_nat(536870911))), le.double(Nat.double(a), Nat.double(U32.to_nat(536870911)), le.double(a, U32.to_nat(536870911), low))) : Sp.Le(M.Nat.twice(3n, a), U32.to_nat(M.Twice(3n, 536870911)))))

# what is below the end of a memory
def below(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), h: Sp.Le(n, cap)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near(n, cap, c, L.le([n, cap, U32.to_nat(Sp.Ask.most())], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.V{2n}, L.P{L.V{1n}, L.V{1n}}}, (h, {==})))

def below.cap(+n: Nat, +c: Cap(Sp.Pages.most(), n)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  below(n, n, c, K.le.refl(n))

def asked(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), h: Sp.Le(n, U32.to_nat(Sp.Ask.most()))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near(n, cap, c, L.le([n, cap, U32.to_nat(Sp.Ask.most())], [L.F{L.V{0n}, L.V{2n}}], L.V{0n}, L.P{L.V{2n}, L.P{L.V{1n}, L.V{1n}}}, (h, {==})))

# the most that Rt.gather adds to two addresses
def Wide.most() -> U32:
  U32.add(Sp.Again.most(), U32.add(Sp.Ask.most(), Sp.Ask.most()))

def wide.twice(+x: Nat, +m: Nat, +hx: Sp.Le(x, U32.to_nat(Sp.Again.most())), +hm: Sp.Le(m, U32.to_nat(Sp.Ask.most()))) -> Sp.Le(Nat.add(x, Nat.add(m, m)), U32.to_nat(Wide.most())):
  %{{==} : {U32.add(Sp.Again.most(), U32.add(Sp.Ask.most(), Sp.Ask.most())) == Wide.most() : U32}} : Sp.Le(Nat.add(x, Nat.add(m, m)), U32.to_nat(_))
  %M.lit.add(Sp.Again.most(), U32.add(Sp.Ask.most(), Sp.Ask.most()), {==}) : Sp.Le(Nat.add(x, Nat.add(m, m)), _)
  %M.lit.add(Sp.Ask.most(), Sp.Ask.most(), {==}) : Sp.Le(Nat.add(x, Nat.add(m, m)), Nat.add(U32.to_nat(Sp.Again.most()), _))
  L.le([x, m, U32.to_nat(Sp.Again.most()), U32.to_nat(Sp.Ask.most())], [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}], L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{3n}}}, (hx, (hm, (hm, {==}))))

def wide(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Nat.add(U32.to_nat(Wide.most()), Nat.add(cap, cap)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near.of(Sp.Pages.most(), Wide.most(), 536870912, n, cap, most.twice(), most.fits(), {==}, c, h)
