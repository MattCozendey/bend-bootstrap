# The pages of a buffer after a grow
# ==================================
#
# This file is alone, since the lemmas on Spirv.grown are in the big proof of the start of a program.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/decode_prog.bend as Dp
import ../../Link/proofs/grow.bend as Gw
import ../impl.bend as S
import ./up.bend as Up

def Low(-n: U32) -> Data:
  {U32.is_lt(n, 65536) == True{} : Bool}

# n pages are whole pages
def paged(+n: U32, +h: Low(n)) -> Up.Paged(U32.mul(n, 16384)):
  +e = {(%Na.from.to(n) : {U32.div(U32.mul(_, 16384), 16384) == _ : U32}; Gw.div.mul.page(U32.to_nat(n), Bo.u32.lt_most.fits16(n, h))) : {U32.div(U32.mul(n, 16384), 16384) == n : U32}}
  ((%Equal.sym(U32, U32.div(U32.mul(n, 16384), 16384), n, e) : Low(_); h),
    (%Equal.sym(U32, U32.div(U32.mul(n, 16384), 16384), n, e) : {U32.mul(_, 16384) == U32.mul(n, 16384) : U32}; {==}))

def grown.of(+u: U32, +n: U32, +hu: Up.Paged(u), g: K.P2({U32.is_le(U32.div(u, 16384), n) == True{} : Bool}, Low(n))) ->
  K.P2({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(n, 16384))) == True{} : Bool}, Up.Paged(U32.mul(n, 16384))):
  (_, +e) = hu
  (+le, +lt) = g
  ((%e : {Nat.is_le(U32.to_nat(_), U32.to_nat(U32.mul(n, 16384))) == True{} : Bool};
     Q.le.nat(U32.mul(U32.div(u, 16384), 16384), U32.mul(n, 16384), Bo.u32.mul.page.le(U32.div(u, 16384), n, le, lt))), paged(n, lt))

# LEMMA: a grow does not make a buffer shorter, and leaves whole pages
def grown(+x: Maybe<&2, Nat>, +u: U32, +req: U32, +most: U32, +hu: Up.Paged(u), +hm: Low(most)) ->
  K.P2({Nat.is_le(U32.to_nat(u), U32.to_nat(U32.mul(S.Spirv.grown(x, U32.div(u, 16384), req, most), 16384))) == True{} : Bool}, Up.Paged(U32.mul(S.Spirv.grown(x, U32.div(u, 16384), req, most), 16384))):
  grown.of(u, S.Spirv.grown(x, U32.div(u, 16384), req, most), hu,
    Bo.grown.ge.lt(x, U32.div(u, 16384), req, most, K.p2.fst(Low(U32.div(u, 16384)), {U32.mul(U32.div(u, 16384), 16384) == u : U32}, hu), hm))

# LEMMA: the most pages that the host lets a buffer have
def most(+m: Word(64n)) -> Low(S.Spirv.most(m)):
  Dp.most.lt65536(m)
