# selection: the first word of a cell
# ===================================
#
# A file of its own, since Bend counts up to Nt.Cell.limit() for each fact here: two
# types that are not written alike are compared once more with all defs unfolded. So a
# proof that uses these facts must write their types as they are here.

import Base
import ../../shared/wasm/kit.bend as K
import ../../Native/impl.bend as Nt
import ../../Flow/impl.bend as Fl
import ../../Runtime/proofs/gc_spec.bend as Gc
import ./valid.bend as V

def and.le(+a: Bool, -x: Nat, -y: Nat, +h: V.T(Bool.and(a, Nat.is_le(x, y)))) -> K.P2(V.T(a), Gc.Le(x, y)):
  (K.and.l(a, Nat.is_le(x, y), h), K.and.r(a, Nat.is_le(x, y), h))

# a cell holds i words and the values a and rest
def hold.con(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat, h: V.T(Fl.Atoms.hold(Con{a, rest}, i))) ->
  K.P2(V.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(i, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())):
  and.le(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), Nat.add(i, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit(), h)

# a code may have the first word of a cell of m words
def const.hdr(+m: Nat, +f: Nt.Fn, +n: Nat, h: Gc.Le(m, Nt.Cell.limit())) -> V.Exp.ok(Nt.Exp.imm{Nt.Wd.hdr{m, f}}, n):
  h
