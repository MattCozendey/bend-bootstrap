# selection: the first word of a cell
# ===================================
#
# Bend would count up to Nt.Cell.limit() to compare two types that have it and are not
# written alike. So a proof that uses these facts must write their types as they are here.

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Native/proofs/head.bend as Nh
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./valid.bend as V
import ./terms.bend as Te

def hold.eq(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat) ->
  {Fl.Atoms.hold(Con{a, rest}, i) == Bool.and(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), Nat.is_le(Nat.add(i, 1n+Te.length.of3(rest)), Nt.Cell.limit())) : Bool}:
  +b = Bool.and(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), Nat.is_le(Nat.add(i, 1n+Te.length.of3(rest)), Nt.Cell.limit()))
  K.unfold.eq(Fl.Atoms.hold(Con{a, rest}, i), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b))

# a cell holds i words and the values a and rest
def hold.con(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat, +h: K.Yes(Fl.Atoms.hold(Con{a, rest}, i))) ->
  K.P2(K.Yes(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(i, 1n+Te.length.of3(rest)), Nt.Cell.limit())):
  +n = Nat.add(i, 1n+Te.length.of3(rest))
  (K.and.l(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), Nat.is_le(n, Nt.Cell.limit()), (%hold.eq(a, rest, i) : K.Yes(_); h)), K.and.r(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), Nat.is_le(n, Nt.Cell.limit()), (%hold.eq(a, rest, i) : K.Yes(_); h)))
