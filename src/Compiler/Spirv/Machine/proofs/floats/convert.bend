import Base
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../../../../../Shared/proofs/lin.bend as L
import ./group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./round.bend as Ro
import ./rounded.bend as Rd
import ./state.bend as St
import ./rround.bend as Rr
import ./law.bend as Lw
import ./floats.bend as Fls
import ../../../../../Shared/proofs/split.bend as By
import ../../../../../Shared/proofs/double.bend as Dou
import ../../../../../Shared/proofs/divide.bend as Dv

# Conversion of a U32 to F32
# ==========================

def pos.of(+m: Nat, +c: Nat, +fm: Nu.Fits(m), +hc: {c == U32.to_nat(65536) : Nat}, h: Dg.Some(32n, m)) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(32n, m))} : U32}:
  match h:
    case (+k, (+top, +le)):
      %Equal.sym(Word(32n), Fl.Float.round(23n, 8n, 32n, Fl.Float.Real{False{}, N.from(32n, m), 65536}), Ne.Near(False{}, k, m, 65536), Ne.round(31n, False{}, m, 65536, k, top, fm, le)) : {Ro.Round(0, 158, Gr.U(m)) == U32{_} : U32}
      Rd.round(False{}, 65536, m, k, Nat.add(c, k), top, le, Su.fits.sum(c, k, 30n, (%Equal.sym(Nat, c, U32.to_nat(65536), hc) : Ne.Fits(30n, _); Dg.fits.halved(30n, 0n, U32.to_nat(65536), (%Rd.zero.of(Q.halved(30n, U32.to_nat(65536)), N.fits.le(32n, Q.halved(30n, U32.to_nat(65536)), U32.to_nat(65536), Dou.halved.le(30n, U32.to_nat(65536)), Dou.fits.u32(65536)), (%Nu.right(30n, U32.to_nat(65536), Dou.fits.u32(65536)) : {0 == _ : U32}; %Dv.U32.nat(65536) : {0 == O.Right(_, 30n) : U32}; {==})) : Ne.Fits(0n, _); {==}))), N.fits.le(30n, k, 31n, le, {==})), (%Equal.sym(U32, 65536, Gr.U(c), (%Equal.sym(Nat, c, U32.to_nat(65536), hc) : {65536 == Gr.U(_) : U32}; Dv.U32.nat(65536))) : {U32.add(_, Gr.U(k)) == Gr.U(Nat.add(c, k)) : U32}; Equal.sym(U32, Gr.U(Nat.add(c, k)), U32.add(Gr.U(c), Gr.U(k)), Gr.nat(c, k))))
