# selection: the numbers of the memory law
# =========================================
#
# w: the most words in a state of Flow, r: the most room that a block or an input asks for. The
# bounds for the collector (Gc.Lim.most) are a little more: a call has 36 words besides those of
# the state before it, and Rt.eval asks for 35.

import Base
import ../../shared/wasm/kit.bend as K
import ../../shared/wasm/half.bend as H
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../Runtime/proofs/gc_lin.bend as L
import ../../Runtime/proofs/gc_num.bend as Nm
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_mem.bend as M
import ./spec.bend as Sp
import ./sim_spec.bend as Ss
import ./run_flow.bend as Rf
import ./run_goes.bend as Rg
import ./run_answers.bend as An

def Bounds(+w: Nat, +r: Nat) -> Gc.Lim:
  Gc.Lim.most{Nat.add(36n, w), Nat.add(35n, r)}

# Numbers
# -------

# no number is counted here: each fact is for any numbers, and Bend compares those of 32 bits
def sum.le(+a: U32, +b: U32, +c: U32, +k: Nat, e: {U32.to_nat(a) == k : Nat}, t: {H.carry(a, b) == False{} : Bool}, h: {U32.is_le(U32.add(a, b), c) == True{} : Bool}) -> Gc.Le(Nat.add(k, U32.to_nat(b)), U32.to_nat(c)):
  %e : Gc.Le(Nat.add(_, U32.to_nat(b)), U32.to_nat(c))
  %Equal.sym(Nat, Nat.add(U32.to_nat(a), U32.to_nat(b)), U32.to_nat(U32.add(a, b)), Nm.lit.add(a, b, t)) : Gc.Le(_, U32.to_nat(c))
  Nm.lit.le(U32.add(a, b), c, h)

def fixed.le() -> Gc.Le(Nat.add(178n, U32.to_nat(1050000)), U32.to_nat(1051000)):
  sum.le(178, 1050000, 1051000, 178n, {==}, {==}, {==})

# what follows from the words that a memory of m words has at least
def part.w(+w: Nat, +r: Nat, +k: Nat, +m: Nat, h: Gc.Le(Sp.Need.words(w, r, k), m)) -> Gc.Le(w, m):
  L.lin([w, r, k, m], L.V{0n}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}}, L.V{3n}}], (h, Unit{}), {==})

def part.r(+w: Nat, +r: Nat, +k: Nat, +m: Nat, h: Gc.Le(Sp.Need.words(w, r, k), m)) -> Gc.Le(r, m):
  L.lin([w, r, k, m], L.V{1n}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}}, L.V{3n}}], (h, Unit{}), {==})

def part.k(+w: Nat, +r: Nat, +k: Nat, +m: Nat, h: Gc.Le(Sp.Need.words(w, r, k), m)) -> Gc.Le(k, m):
  L.lin([w, r, k, m], L.V{2n}, L.V{3n}, [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}}, L.V{3n}}], (h, Unit{}), {==})

def grants.of(+y: Rt.Layout, +w: Nat, +r: Nat, +max: Nat, +a: Nat, +k: Nat, big: Gc.Le(Sp.Need.words(w, r, k), Nat.mul(max, Nt.Page.words())), few: Gc.Le(Gc.Need.fixed(y), a), le: Gc.Le(Nat.add(178n, a), k)) -> Gc.Lim.grants(y, Bounds(w, r), max, Nil{}):
  ({==}, L.lin([w, r, k, Nat.mul(max, Nt.Page.words()), Gc.Need.fixed(y), a],
    L.P{L.P{L.P{L.C{36n}, L.V{0n}}, L.P{L.P{L.C{36n}, L.V{0n}}, L.P{L.P{L.C{36n}, L.V{0n}}, L.C{0n}}}}, L.P{L.P{L.P{L.C{35n}, L.V{1n}}, L.P{L.P{L.C{35n}, L.V{1n}}, L.C{0n}}}, L.V{4n}}}, L.V{3n},
    [L.F{L.P{L.P{L.V{0n}, L.P{L.V{0n}, L.P{L.V{0n}, L.C{0n}}}}, L.P{L.P{L.V{1n}, L.P{L.V{1n}, L.C{0n}}}, L.V{2n}}}, L.V{3n}}, L.F{L.V{4n}, L.V{5n}}, L.F{L.P{L.C{178n}, L.V{5n}}, L.V{2n}}], (big, (few, (le, Unit{}))), {==}))

# LAW: the collector has its memory
def grants(+w: Nat, +r: Nat, +max: Nat, big: Gc.Le(Sp.Need.words(w, r, U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()))) -> Gc.Lim.grants(Rt.Layout.main(), Bounds(w, r), max, Nil{}):
  grants.of(Rt.Layout.main(), w, r, max, U32.to_nat(1050000), U32.to_nat(1051000), big,
    L.snd(Gc.Layout.fine(Rt.Layout.main()), Gc.Le(Gc.Need.fixed(Rt.Layout.main()), U32.to_nat(1050000)), Gc.layout()), fixed.le())

def three(+a: Nat, +b: Nat, +c: Nat, h: Gc.Le(a, b)) -> Gc.Le(a, Nat.add(c, Nat.add(b, b))):
  L.lin([a, b, c], L.V{0n}, L.P{L.V{2n}, L.P{L.V{1n}, L.V{1n}}}, [L.F{L.V{0n}, L.V{1n}}], (h, Unit{}), {==})

# LAW: what is not more than a memory has 32 bits
def part.fits(+a: Nat, +max: Nat, +most: Gc.Le(max, U32.to_nat(Gc.Pages.most())), le: Gc.Le(a, Nat.mul(max, Nt.Page.words()))) -> Ss.T(Nt.Nat.fits(a)):
  Ft.near(a, Nat.mul(max, Nt.Page.words()), Ft.cap.of(Gc.Pages.most(), max, most), three(a, Nat.mul(max, Nt.Page.words()), U32.to_nat(Gc.Ask.most()), le))

def lt.no(a: Nat, h: Gc.Lt(a, a)) -> Empty:
  match a:
    case 0n:
      K.ff(Empty, h)
    case 1n+p:
      lt.no(p, h)

# max pages of w words have b words, and k pages have no more than a, which is less
def few.no(+k: Nat, +max: Nat, +w: Nat, +a: Nat, +b: Nat, e: {a == Nat.mul(k, w) : Nat}, lt: Gc.Lt(a, b), le: Gc.Le(b, Nat.mul(max, w)), few: Gc.Le(max, k)) -> Empty:
  lt.no(a, K.lt.le.lt(a, b, a, lt, K.le.trans(b, Nat.mul(max, w), a, le, (%Equal.sym(Nat, a, Nat.mul(k, w), e) : Gc.Le(Nat.mul(max, w), _); L.le.mul(max, k, w, few)))))

# two tests of numbers, without parameters: there the Lean kernel shares what it computes
def pages.fit() -> {Nm.Twice.fits(13n, 16) == True{} : Bool}:
  {==}

def pages.less() -> {U32.is_lt(Nm.Twice(13n, 16), 1051000) == True{} : Bool}:
  {==}

def pages.or(+max: Nat, le: Gc.Le(U32.to_nat(1051000), Nat.mul(max, Nt.Page.words())), o: Gc.Alt(Gc.Le(1n+U32.to_nat(16), max), Gc.Le(1n+max, 1n+U32.to_nat(16)))) -> Gc.Le(1n+U32.to_nat(16), max):
  match o:
    case Inl{g}:
      g
    case Inr{few}:
      Empty.absurd(Gc.Le(1n+U32.to_nat(16), max), few.no(U32.to_nat(16), max, Nt.Page.words(), U32.to_nat(Nm.Twice(13n, 16)), U32.to_nat(1051000), Ft.words.eq(16, pages.fit()), Nm.lit.lt(Nm.Twice(13n, 16), 1051000, pages.less()), le, few))

# LAW: a module starts with 17 pages
def pages(+w: Nat, +r: Nat, +max: Nat, big: Gc.Le(Sp.Need.words(w, r, U32.to_nat(1051000)), Nat.mul(max, Nt.Page.words()))) -> Gc.Le(1n+U32.to_nat(16), max):
  pages.or(max, part.k(w, r, U32.to_nat(1051000), Nat.mul(max, Nt.Page.words()), big), M.le.or(1n+U32.to_nat(16), max))

# What is known of the memory
# ---------------------------

def max.le(a: Nat, b: Nat, m: Nat, h: Gc.Le(a, m), g: Gc.Le(b, m)) -> Gc.Le(Nat.max(a, b), m):
  match a b m:
    case 0n _ _:
      g
    case 1n+_ 0n _:
      h
    case 1n+(+p) 1n+(+q) 0n:
      h
    case 1n+p 1n+q 1n+k:
      max.le(p, q, k, h, g)

# LAW: it allows for w words in each state of Flow, and for the room r
def room(+y: Rt.Layout, +w: Nat, +r: Nat, +max: Nat, +st: List<&2, Fl.Block>, +ps: List<&2, Fs.Part>, +le: Gc.Le(Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), r), fits: Ss.T(Nt.Nat.fits(w))) -> Rg.Lim.room(Ss.Fix{y, Bounds(w, r), max, st, ps}, w):
  (K.le.refl(Nat.add(36n, w)), (max.le(Nat.add(3n, Fl.Split.room()), Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), Nat.add(35n, r), K.le.add(35n, r), K.le.trans(Fs.Blocks.room(Fs.Prog.blocks(Fs.Prog{st, ps})), r, Nat.add(35n, r), le, L.le.up(35n, r))), fits))

# LAW: and for the inputs
def known(+w: Nat, +r: Nat, +is0: List<&2, List<&2, Word(8n)>>, +le: Gc.Le(Fs.Inputs.room(is0), r), fits: Ss.T(Nt.Nat.fits(Fs.Inputs.room(is0)))) -> An.Known(Bounds(w, r), w, is0):
  (L.le.up(36n, w), (K.le.trans(Fs.Inputs.room(is0), r, Nat.add(35n, r), le, L.le.up(35n, r)), fits))
