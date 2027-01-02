import Base
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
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

# Conversion of a U32 to F32
# ==========================

def pos.of(+m: Nat, +c: Nat, +fm: Nu.Fits(m), +hc: {c == U32.to_nat(65536) : Nat}, h: Dg.Some(32n, m)) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(32n, m))} : U32}:
  match h:
    case (+k, (+top, +le)):
      Equal.trans(U32, Ro.Round(0, 158, Gr.U(m)), U32{Ne.Near(False{}, k, m, 65536)}, U32{F32.Float32.convert(N.from(32n, m))}, Rd.round(False{}, 65536, m, k, Nat.add(c, k), top, le, Su.fits.sum(c, k, 30n, (%Equal.sym(Nat, c, U32.to_nat(65536), hc) : Ne.Fits(30n, _); Dg.fits.halved(30n, 0n, U32.to_nat(65536), (%Rd.zero.of(Q.halved(30n, U32.to_nat(65536)), N.fits.le(32n, Q.halved(30n, U32.to_nat(65536)), U32.to_nat(65536), Ro.halved.le(30n, U32.to_nat(65536)), Nu.to.fits(65536)), (%Nu.right(30n, U32.to_nat(65536), Nu.to.fits(65536)) : {0 == _ : U32}; %Nu.of(65536) : {0 == O.Right(_, 30n) : U32}; {==})) : Ne.Fits(0n, _); {==}))), N.fits.le(30n, k, 31n, le, {==})), (%Equal.sym(U32, 65536, Gr.U(c), (%Equal.sym(Nat, c, U32.to_nat(65536), hc) : {65536 == Gr.U(_) : U32}; Nu.of(65536))) : {U32.add(_, Gr.U(k)) == Gr.U(Nat.add(c, k)) : U32}; Equal.sym(U32, Gr.U(Nat.add(c, k)), U32.add(Gr.U(c), Gr.U(k)), Gr.nat(c, k)))), Equal.cong(Word(32n), U32, w => U32{w}, Ne.Near(False{}, k, m, 65536), F32.Float32.convert(N.from(32n, m)), Equal.sym(Word(32n), Fl.Float.round(23n, 8n, 32n, Fl.Float.Real{False{}, N.from(32n, m), 65536}), Ne.Near(False{}, k, m, 65536), Ne.round(31n, False{}, m, 65536, k, top, fm, le))))

# LAW: convert gives Float32.convert
def convert() -> Lw.Law(F32.Flo.convert{}):
  Fls.turn(F32.Flo.convert{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => _ =>
    Rr.round(o, m, x1, x2, y1, y2, x1, u, w, 0, 158, x1, Lw.Bits(F32.Flo.convert{}, x1, y1), (%Equal.sym(Word(32n), Me.Word.of(x1), N.from(32n, U32.to_nat(x1)), Equal.cong(U32, Word(32n), w2 => Me.Word.of(w2), x1, Gr.U(U32.to_nat(x1)), Nu.of(x1))) : {Ro.Round(0, 158, x1) == U32{F32.Float32.convert(_)} : U32}; %Equal.sym(U32, x1, Gr.U(U32.to_nat(x1)), Nu.of(x1)) : {Ro.Round(0, 158, _) == U32{F32.Float32.convert(N.from(32n, U32.to_nat(x1)))} : U32}; By.nat(U32.to_nat(x1), m2 => @+fm2: Nu.Fits(m2) -> {Ro.Round(0, 158, Gr.U(m2)) == U32{F32.Float32.convert(N.from(32n, m2))} : U32}, +fm2 => {==}, +p => +fm2 => pos.of(1n+p, U32.to_nat(65536), fm2, {==}, Dg.some(32n, p, fm2)))(Nu.to.fits(x1)))))
