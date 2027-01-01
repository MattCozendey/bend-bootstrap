import Base
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./round.bend as Ro
import ./rounded.bend as Rd
import ./state.bend as St
import ./rround.bend as Rr
import ./law.bend as Lw
import ./floats.bend as Fls
import ./common.bend as Cm
import ../../../../../Shared/proofs/nums.bend as Nms

# Conversion of a U32 to F32
# ==========================

def sum.fits(+c: Nat, +k: Nat, +hc: {c == U32.to_nat(65536) : Nat}, l: Li.Le(k, Nms.n31())) -> Ne.Fits(Nms.n31(), Nat.add(c, k)):
  Su.fits.sum(c, k, Nms.n30(), Cm.k.fits30(65536, c, hc, {==}), N.fits.le(Nms.n30(), k, Nms.n31(), l, {==}))

def off.sum(+c: Nat, +k: Nat, +e: {65536 == Gr.U(c) : U32}) -> {U32.add(65536, Gr.U(k)) == Gr.U(Nat.add(c, k)) : U32}:
  %Equal.sym(U32, 65536, Gr.U(c), e) : {U32.add(_, Gr.U(k)) == Gr.U(Nat.add(c, k)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(c, k)), U32.add(Gr.U(c), Gr.U(k)), Gr.nat(c, k))

def pos.at(+m: Nat, +c: Nat, +fm: Nu.Fits(m), +hc: {c == U32.to_nat(65536) : Nat}, +k: Nat, +top: Dg.Top(k, m), +le: Li.Le(1n+k, Nms.n32())) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(Nms.n32(), m))} : U32}:
  Equal.trans(U32, Ro.Round(0, 158, Gr.U(m)), U32{Ne.Near(False{}, k, m, 65536)}, U32{F32.Float32.convert(N.from(Nms.n32(), m))},
    Rd.round(False{}, 65536, m, k, Nat.add(c, k), top, le, sum.fits(c, k, hc, le), off.sum(c, k, Cm.k.eq(65536, c, hc))),
    Equal.cong(Word(Nms.n32()), U32, w => U32{w}, Ne.Near(False{}, k, m, 65536), F32.Float32.convert(N.from(Nms.n32(), m)),
      Equal.sym(Word(Nms.n32()), Fl.Float.round(Nms.n23(), 8n, Nms.n32(), Fl.Float.Real{False{}, N.from(Nms.n32(), m), 65536}), Ne.Near(False{}, k, m, 65536),
        Ne.round(Nms.n31(), False{}, m, 65536, k, top, fm, le))))

def pos.of(+m: Nat, +c: Nat, +fm: Nu.Fits(m), +hc: {c == U32.to_nat(65536) : Nat}, h: Dg.Some(Nms.n32(), m)) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(Nms.n32(), m))} : U32}:
  match h:
    case (+k, (top, le)): pos.at(m, c, fm, hc, k, top, le)

def nat.eq(m: Nat, +fm: Nu.Fits(m)) -> {Ro.Round(0, 158, Gr.U(m)) == U32{F32.Float32.convert(N.from(Nms.n32(), m))} : U32}:
  match m:
    case 0n: {==}
    case 1n++p: pos.of(1n+p, U32.to_nat(65536), fm, {==}, Dg.some(Nms.n32(), p, fm))

def pure(+x: U32) -> {Ro.Round(0, 158, x) == U32{F32.Float32.convert(Me.Word.of(x))} : U32}:
  %Equal.sym(Word(Nms.n32()), Me.Word.of(x), N.from(Nms.n32(), U32.to_nat(x)), Equal.cong(U32, Word(Nms.n32()), w => Me.Word.of(w), x, Gr.U(U32.to_nat(x)), Nu.of(x))) : {Ro.Round(0, 158, x) == U32{F32.Float32.convert(_)} : U32}
  %Equal.sym(U32, x, Gr.U(U32.to_nat(x)), Nu.of(x)) : {Ro.Round(0, 158, _) == U32{F32.Float32.convert(N.from(Nms.n32(), U32.to_nat(x)))} : U32}
  nat.eq(U32.to_nat(x), Nu.to.fits(x))

# LAW: convert gives Float32.convert
def convert() -> Lw.Law(F32.Flo.convert{}):
  Fls.turn(F32.Flo.convert{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => _ =>
    Rr.round(o, m, x1, x2, y1, y2, x1, u, w, 0, 158, x1, Lw.Bits(F32.Flo.convert{}, x1, y1), pure(x1)))
