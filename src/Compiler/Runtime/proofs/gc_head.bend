# collector: Native's test of a cell with a header
# ================================================
#
# A file of its own, since Bend counts up to Cell.limit() for each fact here.

import Base
import ../../Native/impl.bend as Nt

def test.fun(+m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.fun{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool}:
  {==}

def test.exp(+m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.exp{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool}:
  {==}

def test.frame(+m: Nat, +f: Nt.Fn, +rest: List<&2, Nt.Wd>) ->
  {Nt.Cell.fits(Nt.Cell.frame{}, m, Con{Nt.Wd.hdr{m, f}, rest}) == Bool.and(Bool.and(Nat.is_eq(m, m), Nat.is_lt(1n, m)), Nat.is_le(m, Nt.Cell.limit())) : Bool}:
  {==}
