# native code: the first word of a cell
# ====================================

import Base
import ../../shared/wasm/kit.bend as K
import ../impl.bend as Nt

# a code may have the first word of a cell of n words when n is at most the limit, which Bend
# does not count up to here
def is_const.hdr(+n: Nat, +f: Nt.Fn) -> {Nt.Wd.is_const(Nt.Wd.hdr{n, f}) == Nat.is_le(n, Nt.Cell.limit()) : Bool}:
  Equal.trans(Bool, Nt.Wd.is_const(Nt.Wd.hdr{n, f}), Cmp.is_le(Nat.cmp(n, Nt.Cell.limit())), Nat.is_le(n, Nt.Cell.limit()),
    K.unfold.eq(Nt.Wd.is_const(Nt.Wd.hdr{n, f}), Cmp.is_le(Nat.cmp(n, Nt.Cell.limit())), e => %e : K.Unfold(Bool.not(False{}), _); K.unfold.refl(Bool.not(False{}), Cmp.is_le(Nat.cmp(n, Nt.Cell.limit())))),
    K.le.cmp(n, Nt.Cell.limit()))
