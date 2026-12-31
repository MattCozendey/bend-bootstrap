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
import ../../../../Shared/proofs/nums.bend as Nu

def limit.of(+w: Word(Nu.n18())) -> {N.fits(Nu.n18(), U32.to_nat(U32{Sd.Word.pad(Nu.n18(), 14n, w)})) == True{} : Bool}:
  %Equal.sym(Nat, N.to(Nu.n32(), Sd.Word.pad(Nu.n18(), 14n, w)), N.to(Nu.n18(), w), N.to.pad(Nu.n18(), 14n, w)) : {N.fits(Nu.n18(), _) == True{} : Bool}
  Dou.fits.to(Nu.n18(), w)

# The limit, whose bits are ones. This stands alone: the kernel in Lean counts it up where its two
# sides are not the same text
def ones.is() -> {U32{Sd.Word.pad(Nu.n18(), 14n, W.ones(Nu.n18()))} == 262143 : U32}:
  {==}

def limit.is() -> {Nt.Cell.limit() == U32.to_nat(262143) : Nat}:
  K.prev.eq(Nt.Cell.limit(), U32.to_nat(262143), {==})

def limit.fits() -> {N.fits(Nu.n18(), U32.to_nat(262143)) == True{} : Bool}:
  %ones.is() : {N.fits(Nu.n18(), U32.to_nat(_)) == True{} : Bool}
  limit.of(W.ones(Nu.n18()))

def limit.cell() -> {N.fits(Nu.n18(), Nt.Cell.limit()) == True{} : Bool}:
  %Equal.sym(Nat, Nt.Cell.limit(), U32.to_nat(262143), limit.is()) : {N.fits(Nu.n18(), _) == True{} : Bool}
  limit.fits()

# a code may have the first word of a cell of n words
def head(+n: Nat, +f: Nt.Fn, h: {Nt.Wd.is_const(Nt.Wd.hdr{n, f}) == True{} : Bool}) -> {N.fits(Nu.n18(), n) == True{} : Bool}:
  N.fits.le(Nu.n18(), n, U32.to_nat(262143), (%limit.is() : {Nat.is_le(n, _) == True{} : Bool}; %Nh.is_const.hdr(n, f) : {_ == True{} : Bool}; h), limit.fits())
