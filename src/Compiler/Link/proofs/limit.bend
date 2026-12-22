# Link: the most words of a cell fit in 18 bits
# =============================================
#
# A file of its own, since Bend counts up to Nt.Cell.limit() here.

import Base
import ../../../Shared/shared.bend as Sd
import ../../Native/impl.bend as Nt
import ../../shared/wasm/word.bend as W
import ../../shared/wasm/num.bend as N
import ../../shared/wasm/access.bend as A

def limit.of(+w: Word(18n)) -> {N.fits(18n, U32.to_nat(U32{Sd.Word.pad(18n, 14n, w)})) == True{} : Bool}:
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(18n, 14n, w)), N.to(18n, w), N.to.pad(18n, 14n, w)) : {N.fits(18n, _) == True{} : Bool}
  A.fits.to(18n, w)

# a code may have the first word of a cell of n words
def head(+n: Nat, -f: Nt.Fn, h: {Nt.Wd.is_const(Nt.Wd.hdr{n, f}) == True{} : Bool}) -> {N.fits(18n, n) == True{} : Bool}:
  +w = W.ones(18n)
  N.fits.le(18n, n, U32.to_nat(U32{Sd.Word.pad(18n, 14n, w)}), h, limit.of(w))
