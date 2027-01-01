# The pages of control for the slice of one lane
# ==============================================
#
# Slice.pages of ../group.bend. LEMMA slice: they hold the slice (Slice.size of ../../Machine/proofs/group.bend), for frames of top values. LEMMA frames: and so the frames, as frames.pages.end of ../../Link/proofs/boot.bend has it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nms
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/sums.bend as Su
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Link/proofs/boot.bend as Bt
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/writes.bend as Wr
import ../../Machine/proofs/floats/numbers.bend as Nu
import ../../Machine/proofs/operand.bend as O
import ../group.bend as Bg

def Words(+top: Nat) -> Nat:
  Nat.add(255n, Nat.mul(top, 64n))

def half.of(top: Nat) -> {Q.half(1n+Nat.mul(top, 64n)) == Nat.mul(top, 32n) : Nat}:
  match top:
    case 0n:
      {==}
    case 1n++p:
      Equal.cong(Nat, Nat, x => Nat.add(32n, x), Q.half(1n+Nat.mul(p, 64n)), Nat.mul(p, 32n), half.of(p))

def halves(+top: Nat) -> {Q.half(Words(top)) == Nat.add(127n, Nat.mul(top, 32n)) : Nat}:
  Equal.cong(Nat, Nat, x => Nat.add(127n, x), Q.half(1n+Nat.mul(top, 64n)), Nat.mul(top, 32n), half.of(top))

def fits(+top: Nat, +ht: {N.fits(Nms.n24(), top) == True{} : Bool}) -> {N.fits(Nms.n31(), Words(top)) == True{} : Bool}:
  Su.fits.sum(255n, Nat.mul(top, 64n), Nms.n30(), {==}, (%Equal.sym(Nat, Nat.mul(top, 64n), Q.times2(6n, top), Fr.mul.times2(6n, top)) : {N.fits(Nms.n30(), _) == True{} : Bool}; Dou.fits.times2(6n, Nms.n24(), top, ht)))

def sum(+top: Nat) -> {U32.add(255, U32.mul(64, U32.from_nat(top))) == Gr.U(Words(top)) : U32}:
  +m = Nat.mul(top, 64n)
  +e : {U32.mul(64, U32.from_nat(top)) == Gr.U(m) : U32} = (%Equal.sym(Nat, Nat.mul(top, 64n), Nat.mul(64n, top), Li.mul.flip(top, 64n)) : {U32.mul(64, U32.from_nat(top)) == Gr.U(_) : U32}; Wr.u32.mul.nat(64n, top, {==}))
  %Equal.sym(U32, U32.mul(64, U32.from_nat(top)), Gr.U(m), e) : {U32.add(255, _) == Gr.U(Words(top)) : U32}
  Equal.sym(U32, Gr.U(Words(top)), U32.add(Gr.U(255n), Gr.U(m)), Gr.nat(255n, m))

# LEMMA
def pages(+top: Nat, +ht: {N.fits(Nms.n24(), top) == True{} : Bool}) -> {U32.to_nat(Bg.Slice.pages(U32.from_nat(top))) == 1n+Q.halved(14n, Words(top)) : Nat}:
  +k = Words(top)
  +h = Q.halved(14n, k)
  +fk = {fits(top, ht) : {N.fits(Nms.n31(), k) == True{} : Bool}}
  +f32 = Nu.small(Nms.n31(), k, {==}, fk)
  +sh : {U32.shrn(Gr.U(k), 14n) == Gr.U(h) : U32} = Equal.trans(U32, U32.shrn(Gr.U(k), 14n), O.Right(Gr.U(k), 14n), Gr.U(h), Bt.u32.shrn.eq(14n, Gr.U(k)), Nu.right(14n, k, f32))
  +hp : {Bg.Slice.pages(U32.from_nat(top)) == U32.from_nat(1n+h) : U32} =
    (%Equal.sym(U32, U32.add(255, U32.mul(64, U32.from_nat(top))), Gr.U(k), sum(top)) : {U32.inc(U32.shrn(_, 14n)) == U32.from_nat(1n+h) : U32};
     %Equal.sym(U32, U32.shrn(Gr.U(k), 14n), Gr.U(h), sh) : {U32.inc(_) == U32.from_nat(1n+h) : U32};
     %Equal.sym(U32, U32.from_nat(1n+h), Gr.U(1n+h), N.u32.from(1n+h)) : {U32.inc(Gr.U(h)) == _ : U32}; {==})
  +f1 : {N.fits(Nms.n32(), 1n+h) == True{} : Bool} = Su.fits.sum(1n, h, Nms.n31(), {==}, N.fits.le(Nms.n31(), h, k, Bt.halved.le(14n, k), fk))
  Equal.trans(Nat, U32.to_nat(Bg.Slice.pages(U32.from_nat(top))), U32.to_nat(U32.from_nat(1n+h)), 1n+h,
    Equal.cong(U32, Nat, u => U32.to_nat(u), Bg.Slice.pages(U32.from_nat(top)), U32.from_nat(1n+h), hp), U321.to.from(1n+h, f1))

# LEMMA
def slice(+top: Nat, +ht: {N.fits(Nms.n24(), top) == True{} : Bool}) -> Li.Le(Nat.add(256n, Nat.mul(top, 64n)), Q.times2(14n, U32.to_nat(Bg.Slice.pages(U32.from_nat(top))))):
  %Equal.sym(Nat, U32.to_nat(Bg.Slice.pages(U32.from_nat(top))), 1n+Q.halved(14n, Words(top)), pages(top, ht)) : Li.Le(Nat.add(256n, Nat.mul(top, 64n)), Q.times2(14n, _))
  Bt.halved.bound(14n, Words(top))

# LEMMA
def frames(+top: Nat, +ht: {N.fits(Nms.n24(), top) == True{} : Bool}) -> Li.Le(Fr.Frame.end(top), Q.times2(13n, U32.to_nat(Bg.Slice.pages(U32.from_nat(top))))):
  +m = Nat.mul(top, 32n)
  %Equal.sym(Nat, U32.to_nat(Bg.Slice.pages(U32.from_nat(top))), 1n+Q.halved(14n, Words(top)), pages(top, ht)) : Li.Le(Fr.Frame.end(top), Q.times2(13n, _))
  %Equal.sym(Nat, Q.half(Words(top)), Nat.add(127n, m), halves(top)) : Li.Le(Fr.Frame.end(top), Q.times2(13n, 1n+Q.halved(13n, _)))
  %Bt.mul32.dbl(top) : Li.Le(Nat.add(Nms.n64(), _), Q.times2(13n, 1n+Q.halved(13n, Nat.add(127n, m))))
  %Li.mul.flip(top, 32n) : Li.Le(Nat.add(Nms.n64(), _), Q.times2(13n, 1n+Q.halved(13n, Nat.add(127n, m))))
  K.le.trans(Nat.add(64n, m), Nat.add(128n, m), Q.times2(13n, 1n+Q.halved(13n, Nat.add(127n, m))), Li.le([m], [], Li.E.a{Li.E.k{64n}, Li.E.v{0n}}, Li.E.a{Li.E.k{128n}, Li.E.v{0n}}, Unit{}, {==}), Bt.halved.bound(13n, Nat.add(127n, m)))
