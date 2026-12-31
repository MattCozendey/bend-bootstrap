# native code: the first word of a cell
# ====================================

import Base
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../impl.bend as Nt
import ../../../Shared/proofs/nums.bend as Nu

# a code may have the first word of a cell of n words when n is at most the limit, which Bend
# does not count up to here
def is_const.hdr(+n: Nat, +f: Nt.Fn) -> {Nt.Wd.is_const(Nt.Wd.hdr{n, f}) == Nat.is_le(n, Nt.Cell.limit()) : Bool}:
  Equal.trans(Bool, Nt.Wd.is_const(Nt.Wd.hdr{n, f}), Cmp.is_le(Nat.cmp(n, Nt.Cell.limit())), Nat.is_le(n, Nt.Cell.limit()),
    K.unfold.eq(Nt.Wd.is_const(Nt.Wd.hdr{n, f}), Cmp.is_le(Nat.cmp(n, Nt.Cell.limit())), e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), Cmp.is_le(Nat.cmp(n, Nt.Cell.limit())))),
    K.le.cmp(n, Nt.Cell.limit()))

# the functions of a program: Bend does not count up to Fun.limit() either
def limit.is() -> {U32.to_nat(32768) == Nt.Fun.limit() : Nat}:
  K.prev.eq(U32.to_nat(32768), Nt.Fun.limit(), {==})

def limit.fits() -> {N.fits(Nu.n16(), 2n+Nt.Fun.limit()) == True{} : Bool}:
  {==}

def limit.fits.at(+k: Nat) -> {N.fits(Nat.add(Nu.n16(), k), 2n+Nt.Fun.limit()) == True{} : Bool}:
  N.fits.more(Nu.n16(), k, 2n+Nt.Fun.limit(), limit.fits())

def all.con(+f: Nt.Fn, +n: Nat, +c: Nt.Ins, +rest: List<&2, Nt.Fun>, +fs: List<&2, Nt.Fun>, +ds: List<&2, Nat>) ->
  {Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds) == (Nat.is_lt(n, Nt.Fun.limit()) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)) && Nt.Fun.all_valid(rest, fs, ds)) : Bool}:
  +b = Cmp.is_lt(Nat.cmp(n, Nt.Fun.limit())) && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)) && Nt.Fun.all_valid(rest, fs, ds)
  %K.lt.cmp(n, Nt.Fun.limit()) : {Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds) == (_ && Nt.Ins.is_valid(c, n, fs, ds, Nt.Fn.depth(f, ds)) && Nt.Fun.all_valid(rest, fs, ds)) : Bool}
  K.unfold.eq(Nt.Fun.all_valid(Con{Nt.Fun{f, n, c}, rest}, fs, ds), b, e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), b))
