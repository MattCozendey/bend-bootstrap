import Base
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./operand.bend as O
import ./step.bend as S
import ./may.bend as My
import ../../../../Shared/proofs/nums.bend as Nu

# Operations that give a word
# ===========================

# n gives rl and rh on x and y, and changes nothing else
def Value(+n: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +rl: U32, +rh: U32) -> Type:
  @+two: U32 -> @+pc: U32 -> @+fp: U32 -> @+alt: U32 -> @+sp: U32 -> @+acc: U32 -> @+e: U32 -> @+d: U32 -> S.Does(n, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, rl, rh, fp, 1, m)

def move(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(6, x1, x2, y1, y2, m, x1, x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(6, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def add(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(7, x1, x2, y1, y2, m, U32.add(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(7, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def sub(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(8, x1, x2, y1, y2, m, U32.sub(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(8, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def mul(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(9, x1, x2, y1, y2, m, U32.mul(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(9, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def and(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(12, x1, x2, y1, y2, m, U32.and(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(12, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def or(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(13, x1, x2, y1, y2, m, U32.or(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(13, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def xor(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(14, x1, x2, y1, y2, m, U32.xor(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(14, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def tag(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(23, x1, x2, y1, y2, m, x1, U32.add(U32.and(x2, y1), y2)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(23, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def half(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(24, x1, x2, y1, y2, m, O.Right(x1, 1n), U32.add(U32.and(x2, y1), y2)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(24, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def with_low(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(25, x1, x2, y1, y2, m, y1, x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(25, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def slot(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(26, x1, x2, y1, y2, m, x1, y1):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w, ({==},
      S.Op.quiet(26, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def plus(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(27, x1, x2, y1, y2, m, U32.add(x1, O.Left(y1, 3n)), U32.add(U32.add(x2, O.Right(y1, Nu.n29())), Me.Bit(U32.is_lt(U32.add(x1, O.Left(y1, 3n)), x1)))):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(x1, O.Left(y1, 3n)), (w, ({==},
      S.Op.quiet(27, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def minus(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> Value(28, x1, x2, y1, y2, m, U32.sub(x1, O.Left(y1, 3n)), U32.sub(U32.sub(x2, O.Right(y1, Nu.n29())), Me.Bit(U32.is_lt(x1, U32.sub(x1, O.Left(y1, 3n)))))):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.sub(x1, O.Left(y1, 3n)), (w, ({==},
      S.Op.quiet(28, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))
