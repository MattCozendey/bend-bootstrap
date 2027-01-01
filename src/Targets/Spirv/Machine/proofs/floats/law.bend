import Base
import ../../../../../Shared/f32.bend as F32
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../tail.bend as T
import ../step.bend as S
import ../may.bend as My

# The operations on floats
# ========================

# the bits that the operation f gives
def Bits(f: F32.Flo, x: U32, y: U32) -> U32:
  U32{F32.Flo.run(f, Me.Word.of(x), Me.Word.of(y))}

# LAW: the turn of the operation f gives the bits that ../../../../../Shared/f32.bend says, with the
# high half of x, and changes nothing else. The local d is a place where a turn may write
def Law(+f: F32.Flo) -> Type:
  @+two: U32 -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+e: U32 -> @+d: U32 -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 -> @+m: Mm.Buffers -> @+m2: Mm.Buffers ->
    S.Ins(two, m, pc, fp, Ma.Op.number(Ma.Op.flo{f}), e, d, x1, x2, y1, y2) -> {T.Puts(m, 0, S.Place(fp, d), Bits(f, x1, y1), x2) == Some{m2} : Maybe<&2, Mm.Buffers>} ->
    My.Yes(My.Puts(two, S.Place(fp, d))) ->
    S.Turns(two, pc, fp, alt, sp, acc, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, m2)
