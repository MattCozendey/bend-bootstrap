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
def head(+n: Nat, +f: Nt.Fn, h: K.Yes(Nt.Wd.is_const(Nt.Wd.hdr{n, f}))) -> K.Yes(N.fits(18n, n)):
  N.fits.le(18n, n, U32.to_nat(262143), (%K.prev.eq(Nt.Cell.limit(), U32.to_nat(262143), {==}) : K.Yes(Nat.is_le(n, _)); %Nh.is_const.hdr(n, f) : K.Yes(_); h), (%{{==} : {U32{Sd.Word.pad(18n, 14n, W.ones(18n))} == 262143 : U32}} : K.Yes(N.fits(18n, U32.to_nat(_))); %Equal.sym(Nat, N.to(32n, Sd.Word.pad(18n, 14n, W.ones(18n))), N.to(18n, W.ones(18n)), N.to.pad(18n, 14n, W.ones(18n))) : K.Yes(N.fits(18n, _)); Dou.fits.to(18n, W.ones(18n))))
