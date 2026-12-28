# collector: Native's test of a cell with a header
# ================================================
#
# Bend does not count up to Cell.limit() here (K.Unfold).

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../Native/impl.bend as Nt

def eq.cmp(+m: Nat, +x: Bool, +y: Bool) -> {Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), x), y) == Bool.and(Bool.and(Nat.is_eq(m, m), x), y) : Bool}:
  {==}

def test.fun(+m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.fun{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool}:
  +b = Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit()))
  Equal.trans(Bool, Nt.Cell.fits(Nt.Cell.fun{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())),
    K.unfold.eq(Nt.Cell.fits(Nt.Cell.fun{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b)), eq.cmp(m, Nat.is_lt(1n, m), Nat.is_le(m, Nt.Cell.limit())))

def test.exp(+m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.exp{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool}:
  +b = Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit()))
  Equal.trans(Bool, Nt.Cell.fits(Nt.Cell.exp{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())),
    K.unfold.eq(Nt.Cell.fits(Nt.Cell.exp{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b)), eq.cmp(m, Nat.is_lt(1n, m), Nat.is_le(m, Nt.Cell.limit())))

def test.frame(+m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.frame{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool}:
  +b = Bool.and(Bool.and(Cmp.is_eq(Nat.cmp(m, m)), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit()))
  Equal.trans(Bool, Nt.Cell.fits(Nt.Cell.frame{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())),
    K.unfold.eq(Nt.Cell.fits(Nt.Cell.frame{}, m, Con{Nt.Wd.hdr{m, f}, rest}), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b)), eq.cmp(m, Nat.is_lt(1n, m), Nat.is_le(m, Nt.Cell.limit())))
