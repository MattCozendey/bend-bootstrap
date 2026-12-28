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

def and.le(+a: Bool, -x: Nat, -y: Nat, +h: V.T(Bool.and(a, Nat.is_le(x, y)))) -> K.P2(V.T(a), Gc.Le(x, y)):
  (K.and.l(a, Nat.is_le(x, y), h), K.and.r(a, Nat.is_le(x, y), h))

def le.ok(-x: Nat, -y: Nat, h: Gc.Le(x, y)) -> V.T(Nat.is_le(x, y)):
  h

def exp.ok(+w: Nt.Wd, +n: Nat, h: V.T(Nt.Wd.is_const(w))) -> V.Exp.ok(Nt.Exp.imm{w}, n):
  h

def hold.eq(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat) ->
  {Fl.Atoms.hold(Con{a, rest}, i) == Bool.and(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), Nat.is_le(Nat.add(i, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())) : Bool}:
  +b = Bool.and(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), Nat.is_le(Nat.add(i, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit()))
  K.unfold.eq(Fl.Atoms.hold(Con{a, rest}, i), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b))

# a cell holds i words and the values a and rest
def hold.con(+a: Fl.Atom, +rest: List<&2, Fl.Atom>, +i: Nat, h: V.T(Fl.Atoms.hold(Con{a, rest}, i))) ->
  K.P2(V.T(Fl.Atom.fits(a) && Fl.Atoms.fit(rest)), Gc.Le(Nat.add(i, 1n+List.length(&2, Fl.Atom, rest)), Nt.Cell.limit())):
  +n = Nat.add(i, 1n+List.length(&2, Fl.Atom, rest))
  and.le(Fl.Atom.fits(a) && Fl.Atoms.fit(rest), n, Nt.Cell.limit(), (%hold.eq(a, rest, i) : V.T(_); h))

# a code may have the first word of a cell of m words
def const.hdr(+m: Nat, +f: Nt.Fn, +n: Nat, h: Gc.Le(m, Nt.Cell.limit())) -> V.Exp.ok(Nt.Exp.imm{Nt.Wd.hdr{m, f}}, n):
  exp.ok(Nt.Wd.hdr{m, f}, n, (%Equal.sym(Bool, Nt.Wd.is_const(Nt.Wd.hdr{m, f}), Nat.is_le(m, Nt.Cell.limit()), Nh.is_const.hdr(m, f)) : V.T(_); le.ok(m, Nt.Cell.limit(), h)))
