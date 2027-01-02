# selection: the numbers of the memory law
# =========================================
#
# w: the most words in a state of Flow, r: the most room that a block or an input asks for. The
# bounds for the collector (Gc.Lim.most) are a little more: a call has 36 words besides those of
# the state before it, and Rt.eval asks for 35.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/half.bend as H
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Flow/spec.bend as Fs
import ../../Runtime/impl.bend as Rt
import ../../Runtime/proofs/gc_spec.bend as Gc
import ../../../Shared/proofs/lin.bend as L
import ../../Runtime/proofs/gc_num.bend as Nm
import ../../Runtime/proofs/gc_fits.bend as Ft
import ../../Runtime/proofs/gc_mem.bend as M
import ./spec.bend as Sp
import ./sim_spec.bend as Ss
import ./run_goes.bend as Rg
import ./run_answers.bend as An
import ./join_ok.bend as Sjoin_o

# Numbers
# -------


# LAW: what is not more than a memory has 32 bits
def part.fits(+a: Nat, +max: Nat, +most: Gc.le.most(max), le: Gc.le.words(a, max)) -> K.Yes(Nt.Nat.fits(a)):
  Ft.near(a, Nat.mul(max, Nt.Page.words()), Ft.cap.of(Gc.Pages.most(), max, most), L.le([a, Nat.mul(max, Nt.Page.words()), U32.to_nat(Gc.Ask.most())], [L.F{L.V{0n}, L.V{1n}}], L.V{0n}, L.P{L.V{2n}, L.P{L.V{1n}, L.V{1n}}}, (le, {==})))

def lt.no(a: Nat, h: Gc.Lt(a, a)) -> Empty:
  match a:
    case 0n:
      K.ff(Empty, h)
    case 1n+p:
      lt.no(p, h)
