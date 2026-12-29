# Link: the most words of a cell fit in 18 bits
# =============================================

import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/head.bend as Nh
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/word.bend as W
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/double.bend as Dou

def limit.of(+w: Word(18n)) -> {N.fits(18n, U32.to_nat(U32{Sd.Word.pad(18n, 14n, w)})) == True{} : Bool}:
  %Equal.sym(Nat, N.to(32n, Sd.Word.pad(18n, 14n, w)), N.to(18n, w), N.to.pad(18n, 14n, w)) : {N.fits(18n, _) == True{} : Bool}
  Dou.fits.to(18n, w)

# The limit, whose bits are ones. This stands alone: the kernel in Lean counts it up where its two
# sides are not the same text
def ones.is() -> {U32{Sd.Word.pad(18n, 14n, W.ones(18n))} == 262143 : U32}:
  {==}

def limit.is() -> {Nt.Cell.limit() == U32.to_nat(262143) : Nat}:
  K.prev.eq(Nt.Cell.limit(), U32.to_nat(262143), {==})

def limit.fits() -> {N.fits(18n, U32.to_nat(262143)) == True{} : Bool}:
  %ones.is() : {N.fits(18n, U32.to_nat(_)) == True{} : Bool}
  limit.of(W.ones(18n))

# a code may have the first word of a cell of n words
def head(+n: Nat, +f: Nt.Fn, h: {Nt.Wd.is_const(Nt.Wd.hdr{n, f}) == True{} : Bool}) -> {N.fits(18n, n) == True{} : Bool}:
  N.fits.le(18n, n, U32.to_nat(262143), (%limit.is() : {Nat.is_le(n, _) == True{} : Bool}; %Nh.is_const.hdr(n, f) : {_ == True{} : Bool}; h), limit.fits())
