# collector: numbers that a word holds
# ====================================
#
# An address is less than the words of 2^16 pages; a sum of two of them and of the
# words that a function may ask for has 32 bits.

import Base
import ../../../Shared/proofs/nat.bend as Na
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../../Shared/proofs/num.bend as N
import ../../Native/impl.bend as Nt
import ./gc_spec.bend as Sp
import ./gc_num.bend as M
import ./gc_lin.bend as L
import ../../../Shared/proofs/nums.bend as Nu

def fits.of(+n: Nat, h: {N.fits(Nu.n32(), n) == True{} : Bool}) -> {Nt.Nat.fits(n) == True{} : Bool}:
  %Equal.sym(U32, U32.from_nat(n), U32{N.from(Nu.n32(), n)}, N.u32.from(n)) : {Nat.is_eq(U32.to_nat(_), n) == True{} : Bool}
  h

# a number that is at most k
def fits.le(+n: Nat, +k: U32, +h: Sp.Le(n, U32.to_nat(k))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  fits.of(n, N.fits.le(Nu.n32(), n, U32.to_nat(k), h, Na.to.fits(k)))

# the two ways to say that n is at most l
def upto.le(+n: Nat, +l: U32, h: Sp.Upto(n, l)) -> Sp.Le(n, U32.to_nat(l)):
  (+f, e) = h
  %K.eq.nat(U32.to_nat(U32.from_nat(n)), n, f) : Sp.Le(_, U32.to_nat(l))
  M.lit.le(U32.from_nat(n), l, e)

def upto.of(+n: Nat, +l: U32, +h: Sp.Le(n, U32.to_nat(l))) -> Sp.Upto(n, l):
  +f = fits.le(n, l, h)
  (f, (%Equal.sym(Cmp, U32.cmp(U32.from_nat(n), l), Nat.cmp(U32.to_nat(U32.from_nat(n)), U32.to_nat(l)), Na.cmp.to(U32.from_nat(n), l)) : {Cmp.is_le(_) == True{} : Bool};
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
     L.lin([n, U32.to_nat(a), cap, U32.to_nat(b)], L.V{0n}, L.P{L.V{1n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.V{2n}}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}],
       (h, (most, (most, Unit{}))), {==})
     : Sp.Le(n, U32.to_nat(U32.add(a, U32.add(b, b))))))

# These numbers stand alone: the kernel in Lean computes them once, but anew at each place in a
# goal with a variable
def most.twice() -> {M.Twice(13n, Sp.Pages.most()) == 536870912 : U32}:
  {==}

def most.fits() -> {M.Twice.fits(13n, Sp.Pages.most()) == True{} : Bool}:
  {==}

def near.test() -> {Near.test(Sp.Ask.most(), 536870912) == True{} : Bool}:
  {==}

# a sum of two addresses and of the words that a function may ask for
def near(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Nat.add(U32.to_nat(Sp.Ask.most()), Nat.add(cap, cap)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near.of(Sp.Pages.most(), Sp.Ask.most(), 536870912, n, cap, most.twice(), most.fits(), near.test(), c, h)

# such a sum, with a variable for the bound ask: with the number itself the kernel counts to it
def near.sum(+a: Nat, +b: Nat, +ask: Nat, +cap: Nat, x: Sp.Le(a, ask), y: Sp.Le(b, cap)) -> Sp.Le(Nat.add(a, b), Nat.add(ask, Nat.add(cap, cap))):
  L.lin([a, b, ask, cap], L.P{L.V{0n}, L.V{1n}}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}], (x, (y, Unit{})), {==})

def ask.is() -> {1073741824 == Sp.Ask.most() : U32}:
  {==}

# the bound by its number, and by its name
def ask.le(+n: Nat, h: Sp.Le(n, U32.to_nat(1073741824))) -> Sp.Le(n, U32.to_nat(Sp.Ask.most())):
  %ask.is() : Sp.Le(n, U32.to_nat(_))
  h

# a bound for lemmas on the room that a collection makes: a function asks for at most Sp.Ask.most, and some code of a target adds a few words
# to it (roles/worker.bend: Collect.room). The laws do not name it
def Ask.wide() -> U32:
  1073741888

def near.wide.test() -> {Near.test(Ask.wide(), 536870912) == True{} : Bool}:
  {==}

def near.wide(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Nat.add(U32.to_nat(Ask.wide()), Nat.add(cap, cap)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near.of(Sp.Pages.most(), Ask.wide(), 536870912, n, cap, most.twice(), most.fits(), near.wide.test(), c, h)

# the same for five addresses
def Far.test(+a: U32, +b: U32) -> Bool:
  +two = U32.add(b, b)
  +four = U32.add(two, two)
  Bool.not(H.carry(b, b)) && (Bool.not(H.carry(two, two)) && (Bool.not(H.carry(b, four)) && Bool.not(H.carry(a, U32.add(b, four)))))

def Five(+a: Nat, +b: Nat) -> Nat:
  Nat.add(a, Nat.add(b, Nat.add(Nat.add(b, b), Nat.add(b, b))))

def far.sum(+a: U32, +b: U32, +n: Nat, +t: {Far.test(a, b) == True{} : Bool}, +h: Sp.Le(n, Five(U32.to_nat(a), U32.to_nat(b)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  +two = U32.add(b, b)
  +four = U32.add(two, two)
  +five = U32.add(b, four)
  +t1 = Bool.not(H.carry(b, b))
  +t2 = Bool.not(H.carry(two, two))
  +t3 = Bool.not(H.carry(b, four))
  +t4 = Bool.not(H.carry(a, five))
  +r1 = {K.and.r(t1, t2 && (t3 && t4), t) : {t2 && (t3 && t4) == True{} : Bool}}
  +r2 = {K.and.r(t2, t3 && t4, r1) : {t3 && t4 == True{} : Bool}}
  fits.le(n, U32.add(a, five),
    (%M.lit.add(a, five, K.not.t(H.carry(a, five), K.and.r(t3, t4, r2))) : Sp.Le(n, _);
     %M.lit.add(b, four, K.not.t(H.carry(b, four), K.and.l(t3, t4, r2))) : Sp.Le(n, Nat.add(U32.to_nat(a), _));
     %M.lit.add(two, two, K.not.t(H.carry(two, two), K.and.l(t2, t3 && t4, r1))) : Sp.Le(n, Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(b), _)));
     %M.lit.add(b, b, K.not.t(H.carry(b, b), K.and.l(t1, t2 && (t3 && t4), t))) : Sp.Le(n, Nat.add(U32.to_nat(a), Nat.add(U32.to_nat(b), Nat.add(_, _))));
     h
     : Sp.Le(n, U32.to_nat(U32.add(a, five)))))

def far.of(+k: U32, +a: U32, +b: U32, +n: Nat, +cap: Nat, +hb: {M.Twice(13n, k) == b : U32}, +f: {M.Twice.fits(13n, k) == True{} : Bool}, +t: {Far.test(a, b) == True{} : Bool}, +c: Cap(k, cap),
  +h: Sp.Le(n, Five(U32.to_nat(a), cap))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  +most = {(%hb : Sp.Le(cap, U32.to_nat(_)); cap.le(k, cap, f, c)) : Sp.Le(cap, U32.to_nat(b))}
  +x = {L.P{L.V{2n}, L.V{2n}} : L.E}
  +z = {L.P{L.V{3n}, L.V{3n}} : L.E}
  far.sum(a, b, n, t, L.lin([n, U32.to_nat(a), cap, U32.to_nat(b)], L.V{0n}, L.P{L.V{1n}, L.P{L.V{3n}, L.P{z, z}}}, [L.F{L.V{0n}, L.P{L.V{1n}, L.P{L.V{2n}, L.P{x, x}}}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}, L.F{L.V{2n}, L.V{3n}}],
    (h, (most, (most, (most, (most, (most, Unit{})))))), {==}))

def far.test() -> {Far.test(Sp.Ask.most(), 536870912) == True{} : Bool}:
  {==}

# the end of a memory is no more than what a function may ask for
def cap.ask.of(+k: U32, +a: U32, +b: U32, +cap: Nat, +hb: {M.Twice(13n, k) == b : U32}, +f: {M.Twice.fits(13n, k) == True{} : Bool}, +t: {U32.is_le(b, a) == True{} : Bool}, +c: Cap(k, cap)) -> Sp.Le(cap, U32.to_nat(a)):
  L.tr(cap, U32.to_nat(b), U32.to_nat(a), (%hb : Sp.Le(cap, U32.to_nat(_)); cap.le(k, cap, f, c)), M.lit.le(b, a, t))

def cap.ask(+cap: Nat, +c: Cap(Sp.Pages.most(), cap)) -> Sp.Le(cap, U32.to_nat(Sp.Ask.most())):
  cap.ask.of(Sp.Pages.most(), Sp.Ask.most(), 536870912, cap, most.twice(), most.fits(), {==}, c)

def far(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Five(U32.to_nat(Sp.Ask.most()), cap))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  far.of(Sp.Pages.most(), Sp.Ask.most(), 536870912, n, cap, most.twice(), most.fits(), far.test(), c, h)

def le.double(+a: Nat, +b: Nat, +h: Sp.Le(a, b)) -> Sp.Le(Nat.double(a), Nat.double(b)):
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), M.double.add(a)) : {Nat.is_le(_, Nat.double(b)) == True{} : Bool}
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), M.double.add(b)) : {Nat.is_le(Nat.add(a, a), _) == True{} : Bool}
  L.le.both(a, b, a, b, h, h)

def Eight.test(+k: U32, +p: U32) -> Bool:
  M.Twice.fits(13n, k) && (Bool.not(H.carry(1, p)) && (U32.is_le(M.Twice(13n, k), U32.add(1, p)) && M.Twice.fits(3n, p)))

def eight.of(+k: U32, +p: U32, +a: Nat, +cap: Nat, +t: {Eight.test(k, p) == True{} : Bool}, +c: Cap(k, cap), +h: Sp.Le(1n+a, cap)) -> {Nt.Nat.fits8(a) == True{} : Bool}:
  +t1 = M.Twice.fits(13n, k)
  +t2 = Bool.not(H.carry(1, p))
  +t3 = U32.is_le(M.Twice(13n, k), U32.add(1, p))
  +t4 = M.Twice.fits(3n, p)
  +r1 = K.and.r(t1, t2 && (t3 && t4), t)
  +r2 = K.and.r(t2, t3 && t4, r1)
  +top = K.le.trans(1n+a, cap, U32.to_nat(U32.add(1, p)), h, K.le.trans(cap, U32.to_nat(M.Twice(13n, k)), U32.to_nat(U32.add(1, p)), cap.le(k, cap, K.and.l(t1, t2 && (t3 && t4), t), c),
    M.lit.le(M.Twice(13n, k), U32.add(1, p), K.and.l(t3, t4, r2))))
  +low = {(%Equal.sym(Nat, Nat.add(1n, U32.to_nat(p)), U32.to_nat(U32.add(1, p)), M.lit.add(1, p, K.not.t(H.carry(1, p), K.and.l(t2, t3 && t4, r1)))) : Sp.Le(1n+a, _); top) : Sp.Le(a, U32.to_nat(p))}
  fits.le(M.Nat.twice(3n, a), M.Twice(3n, p),
    (%Equal.sym(Nat, U32.to_nat(M.Twice(3n, p)), M.Nat.twice(3n, U32.to_nat(p)), M.lit.twice(3n, p, K.and.r(t3, t4, r2))) : Sp.Le(M.Nat.twice(3n, a), _);
     le.double(Nat.double(Nat.double(a)), Nat.double(Nat.double(U32.to_nat(p))), le.double(Nat.double(a), Nat.double(U32.to_nat(p)), le.double(a, U32.to_nat(p), low)))
     : Sp.Le(M.Nat.twice(3n, a), U32.to_nat(M.Twice(3n, p)))))

def eight.test() -> {Eight.test(Sp.Pages.most(), 536870911) == True{} : Bool}:
  {==}

# the address of a word of the memory
def eight(+a: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(1n+a, cap)) -> {Nt.Nat.fits8(a) == True{} : Bool}:
  eight.of(Sp.Pages.most(), 536870911, a, cap, eight.test(), c, h)

# a sum is stated for any number ask: with the large one Bend would count
def below.sum(+n: Nat, +cap: Nat, +ask: Nat, +h: Sp.Le(n, cap)) -> Sp.Le(n, Nat.add(ask, Nat.add(cap, cap))):
  L.lin([n, cap, ask], L.V{0n}, L.P{L.V{2n}, L.P{L.V{1n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (h, Unit{}), {==})

# what is below the end of a memory
def below(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), h: Sp.Le(n, cap)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near(n, cap, c, below.sum(n, cap, U32.to_nat(Sp.Ask.most()), h))

def below.cap(+n: Nat, +c: Cap(Sp.Pages.most(), n)) -> {Nt.Nat.fits(n) == True{} : Bool}:
  below(n, n, c, K.le.refl(n))

# what a function may ask for
def asked.sum(+n: Nat, +cap: Nat, +ask: Nat, +h: Sp.Le(n, ask)) -> Sp.Le(n, Nat.add(ask, Nat.add(cap, cap))):
  L.lin([n, cap, ask], L.V{0n}, L.P{L.V{2n}, L.P{L.V{1n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{2n}}], (h, Unit{}), {==})

def asked(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), h: Sp.Le(n, U32.to_nat(Sp.Ask.most()))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near(n, cap, c, asked.sum(n, cap, U32.to_nat(Sp.Ask.most()), h))

# x and twice m, below literals p and q
def twice.sum(+x: Nat, +m: Nat, +p: Nat, +q: Nat, +hx: Sp.Le(x, p), +hm: Sp.Le(m, q)) -> Sp.Le(Nat.add(x, Nat.add(m, m)), Nat.add(p, Nat.add(q, q))):
  L.lin([x, m, p, q], L.P{L.V{0n}, L.P{L.V{1n}, L.V{1n}}}, L.P{L.V{2n}, L.P{L.V{3n}, L.V{3n}}}, [L.F{L.V{0n}, L.V{2n}}, L.F{L.V{1n}, L.V{3n}}, L.F{L.V{1n}, L.V{3n}}], (hx, (hm, (hm, Unit{}))), {==})

def twice.le(+x: Nat, +m: Nat, +p: U32, +q: U32, +t1: {H.carry(q, q) == False{} : Bool}, +t2: {H.carry(p, U32.add(q, q)) == False{} : Bool}, +hx: Sp.Le(x, U32.to_nat(p)), +hm: Sp.Le(m, U32.to_nat(q))) ->
  Sp.Le(Nat.add(x, Nat.add(m, m)), U32.to_nat(U32.add(p, U32.add(q, q)))):
  %M.lit.add(p, U32.add(q, q), t2) : Sp.Le(Nat.add(x, Nat.add(m, m)), _)
  %M.lit.add(q, q, t1) : Sp.Le(Nat.add(x, Nat.add(m, m)), Nat.add(U32.to_nat(p), _))
  twice.sum(x, m, U32.to_nat(p), U32.to_nat(q), hx, hm)

# the most that Rt.gather adds to two addresses
def Wide.most() -> U32:
  U32.add(Sp.Again.most(), U32.add(Sp.Ask.most(), Sp.Ask.most()))

def wide.eq() -> {U32.add(Sp.Again.most(), U32.add(Sp.Ask.most(), Sp.Ask.most())) == Wide.most() : U32}:
  {==}

def wide.twice(+x: Nat, +m: Nat, +hx: Sp.Le(x, U32.to_nat(Sp.Again.most())), +hm: Sp.Le(m, U32.to_nat(Sp.Ask.most()))) -> Sp.Le(Nat.add(x, Nat.add(m, m)), U32.to_nat(Wide.most())):
  %wide.eq() : Sp.Le(Nat.add(x, Nat.add(m, m)), U32.to_nat(_))
  twice.le(x, m, Sp.Again.most(), Sp.Ask.most(), {==}, {==}, hx, hm)

def wide.test() -> {Near.test(Wide.most(), 536870912) == True{} : Bool}:
  {==}

def wide(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Nat.add(U32.to_nat(Wide.most()), Nat.add(cap, cap)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near.of(Sp.Pages.most(), Wide.most(), 536870912, n, cap, most.twice(), most.fits(), wide.test(), c, h)

# the same with the wider bound
def wide.up(+a: Nat, h: Sp.Le(a, U32.to_nat(Sp.Ask.most()))) -> Sp.Le(a, U32.to_nat(Ask.wide())):
  K.le.trans(a, U32.to_nat(Sp.Ask.most()), U32.to_nat(Ask.wide()), h, M.lit.le(Sp.Ask.most(), Ask.wide(), {==}))

def Wider.most() -> U32:
  U32.add(Sp.Again.most(), U32.add(Ask.wide(), Ask.wide()))

def wider.eq() -> {U32.add(Sp.Again.most(), U32.add(Ask.wide(), Ask.wide())) == Wider.most() : U32}:
  {==}

def wider.twice(+x: Nat, +m: Nat, +hx: Sp.Le(x, U32.to_nat(Sp.Again.most())), +hm: Sp.Le(m, U32.to_nat(Ask.wide()))) -> Sp.Le(Nat.add(x, Nat.add(m, m)), U32.to_nat(Wider.most())):
  %wider.eq() : Sp.Le(Nat.add(x, Nat.add(m, m)), U32.to_nat(_))
  twice.le(x, m, Sp.Again.most(), Ask.wide(), {==}, {==}, hx, hm)

def wider.test() -> {Near.test(Wider.most(), 536870912) == True{} : Bool}:
  {==}

def wider(+n: Nat, +cap: Nat, +c: Cap(Sp.Pages.most(), cap), +h: Sp.Le(n, Nat.add(U32.to_nat(Wider.most()), Nat.add(cap, cap)))) -> {Nt.Nat.fits(n) == True{} : Bool}:
  near.of(Sp.Pages.most(), Wider.most(), 536870912, n, cap, most.twice(), most.fits(), wider.test(), c, h)

def wide.sum() -> {U32.add(64, Sp.Ask.most()) == Ask.wide() : U32}:
  {==}

# a few words more than a function asks for
def wide.more(+n: Nat, +a: Nat, +few: Sp.Le(n, U32.to_nat(64)), h: Sp.Le(a, U32.to_nat(Sp.Ask.most()))) -> Sp.Le(Nat.add(n, a), U32.to_nat(Ask.wide())):
  %wide.sum() : Sp.Le(Nat.add(n, a), U32.to_nat(_))
  %M.lit.add(64, Sp.Ask.most(), {==}) : Sp.Le(Nat.add(n, a), _)
  L.le.both(n, U32.to_nat(64), a, U32.to_nat(Sp.Ask.most()), few, h)
