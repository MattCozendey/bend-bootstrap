# Link: the most words of a cell fit in 18 bits
# =============================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../Native/impl.bend as Nt
import ../../../Native/proofs/head.bend as Nh
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/double.bend as Dou

# a code may have the first word of a cell of n words
def head(+n: Nat, +f: Nt.Fn, h: {Nt.Wd.is_const(Nt.Wd.hdr{n, f}) == True{} : Bool}) -> {N.fits(18n, n) == True{} : Bool}:
  N.fits.le(18n, n, U32.to_nat(262143), (%K.prev.eq(Nt.Cell.limit(), U32.to_nat(262143), {==}) : {Nat.is_le(n, _) == True{} : Bool}; %Nh.is_const.hdr(n, f) : {_ == True{} : Bool}; h), (%{{==} : {U32{Sd.Word.pad(18n, 14n, W.ones(18n))} == 262143 : U32}} : {N.fits(18n, U32.to_nat(_)) == True{} : Bool}; %Equal.sym(Nat, N.to(32n, Sd.Word.pad(18n, 14n, W.ones(18n))), N.to(18n, W.ones(18n)), N.to.pad(18n, 14n, W.ones(18n))) : {N.fits(18n, _) == True{} : Bool}; Dou.fits.to(18n, W.ones(18n))))
