import Base
import ../../../../../Shared/f32.bend as F32
import ./law.bend as Lw
import ./add.bend as Ad
import ./mul.bend as Mu
import ./div.bend as Dv
import ./root.bend as Rt
import ./whole.bend as Wh
import ./convert.bend as Cv
import ./floats.bend as Flo
import ../operand.bend as Ope
import ../../../Shader/proofs/meaning.bend as Mea
import ../../../../../Shared/proofs/logic.bend as Log
import ../../../../../Shared/num/float.bend as Flo2
import ../../../../../Shared/proofs/word.bend as Wor
import ../../../../../Shared/shared.bend as Sha
import ./view.bend as Vie
import ./times.bend as Tim
import ./state.bend as Sta
import ../run.bend as Run
import ../../impl.bend as Imp
import ./rround.bend as Rro
import ../../../Shader/impl.bend as Imp2
import ./round.bend as Rou
import ../../../../../Shared/proofs/split.bend as Spl
import ./finish.bend as Fin
import ../../../../../Shared/proofs/num.bend as Num
import ../../../../../Shared/proofs/numop.bend as Num2
import ../../../../../Shared/proofs/kit.bend as Kit
import ./class.bend as Cla
import ./meet.bend as Mee
import ./group.bend as Gro
import ../../../../../Shared/proofs/divide.bend as Div
import ./digits.bend as Dig
import ./nearest.bend as Nea
import ./numbers.bend as Num3
import ../../../../../Shared/proofs/double.bend as Dou
import ../terms.bend as Te

# All nine float operations
# =========================

# LAW: every float operation of the machine matches Shared/f32.bend
def flo(f: F32.Flo) -> Lw.Law(f):
  match f:
    case F32.Flo.add{}:
      Flo.turn(F32.Flo.add{}, o => m => +x1 => x2 => +y1 => y2 => u => w => fs => fe => fm => hc => (+t1 = Lw.Bits(F32.Flo.add{}, x1, y1); Ad.run.body(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 71, hc, t1, (%Equal.sym(U32, Ope.Left(Mea.Bit(U32.is_eq(71, 72)), 31n), 0, {==}) : {Ad.Add(x1, U32.xor(y1, _)) == t1 : U32}; %Equal.sym(U32, U32.xor(y1, 0), y1, {\{U32: +w2 => (%Log.xor.zero(32n, w2) : {U32{Word.xor(32n, w2, Word.zero(32n))} == U32{_} : U32}; {==}); \{}} : @x22: U32 -> {U32.xor(x22, 0) == x22 : U32}}(y1)) : {Ad.Add(x1, _) == t1 : U32}; Equal.trans(U32, Ad.Add(x1, y1), U32{Te.add.bits(x1, y1)}, t1, Ad.pure.add(x1, y1), {==})))))
    case F32.Flo.sub{}:
      Ad.sub()
    case F32.Flo.mul{}:
      Mu.mul()
    case F32.Flo.div{}:
      Dv.div()
    case F32.Flo.sqrt{}:
      Rt.sqrt()
    case F32.Flo.floor{}:
      Flo.turn(F32.Flo.floor{}, o => m => +x1 => x2 => +y1 => y2 => u => w => fs => fe => fm => hc => Wh.run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 76, Lw.Bits(F32.Flo.floor{}, x1, y1), hc, Wh.pure(Flo2.Float.Dir.floor{}, x1, Wh.no.floor, Wh.no.floor)))
    case F32.Flo.ceil{}:
      Flo.turn(F32.Flo.ceil{}, o => m => +x1 => x2 => +y1 => y2 => u => w => fs => fe => fm => hc => Wh.run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 77, Lw.Bits(F32.Flo.ceil{}, x1, y1), hc, Wh.pure(Flo2.Float.Dir.ceil{}, x1, Wh.no.ceil, Wh.no.ceil)))
    case F32.Flo.trunc{}:
      Flo.turn(F32.Flo.trunc{}, o => m => +x1 => x2 => +y1 => y2 => u => w => fs => fe => fm => hc => Wh.run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 78, Lw.Bits(F32.Flo.trunc{}, x1, y1), hc, Wh.pure(Flo2.Float.Dir.trunc{}, x1, Wh.no.trunc, Wh.no.trunc)))
    case F32.Flo.convert{}:
      Flo.turn(F32.Flo.convert{}, o => m => +x1 => x2 => +y1 => y2 => u => w => fs => fe => fm => _ => Rro.round(o, m, x1, x2, y1, y2, x1, u, w, 0, 158, x1, Lw.Bits(F32.Flo.convert{}, x1, y1), (%Equal.sym(Word(32n), F32.Float32.bits(x1), Num.from(32n, U32.to_nat(x1)), (%Div.U32.nat(x1) : {F32.Float32.bits(x1) == F32.Float32.bits(_) : Word(32n)}; {==})) : {Rou.Round(0, 158, x1) == U32{F32.Float32.convert(_)} : U32}; %Equal.sym(U32, x1, Gro.U(U32.to_nat(x1)), Div.U32.nat(x1)) : {Rou.Round(0, 158, _) == U32{F32.Float32.convert(Num.from(32n, U32.to_nat(x1)))} : U32}; Spl.nat(U32.to_nat(x1), m2 => @+fm2: Num3.Fits(m2) -> {Rou.Round(0, 158, Gro.U(m2)) == U32{F32.Float32.convert(Num.from(32n, m2))} : U32}, +fm2 => {==}, +p => +fm2 => Cv.pos.of(1n+p, U32.to_nat(65536), fm2, {==}, Dig.some(32n, p, fm2)))(Dou.fits.u32(x1)))))
