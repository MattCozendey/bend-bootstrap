import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./operand.bend as O
import ./tail.bend as T
import ./step.bend as S
import ./may.bend as My
import ./words.bend as W
import ./values.bend as V
import ../../../../Shared/proofs/nums.bend as Nu

# More operations that give a word
# ================================

def div(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(10, x1, x2, y1, y2, m, U32.div(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, U32.div(x1, y1), x2, 1, fp, ok, u, w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Ma.Pick(Ma.Y(), Ma.Div(Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1))), Ma.K(0)), Ma.Give(), 10, 10, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.div(x1, y1), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.Pick(Ma.Y(), Ma.Div(Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1))), Ma.K(0)), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{Me.Pick(y1, U32.div(x1, W.One(y1)), 0)}, Some{U32.div(x1, y1)}, R.pick(Ma.Y(), Ma.Div(Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1))), Ma.K(0), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, y1, U32.div(x1, W.One(y1)), 0, {==}, R.bin(Sh.Bin.div{}, Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, W.One(y1), U32.div(x1, W.One(y1)), {==}, {==}, W.over(x1, y1)), {==}), R.some(Me.Pick(y1, U32.div(x1, W.One(y1)), 0), U32.div(x1, y1), W.div.if(U32.is_ne(y1, 0), x1, y1, {==}))), {==}),
      S.Op.quiet(10, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def mod(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(11, x1, x2, y1, y2, m, U32.mod(x1, y1), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, U32.mod(x1, y1), x2, 1, fp, ok, u, w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Ma.Pick(Ma.Y(), Ma.Mod(Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1))), Ma.X()), Ma.Give(), 11, 11, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.mod(x1, y1), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.Pick(Ma.Y(), Ma.Mod(Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1))), Ma.X()), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{Me.Pick(y1, U32.mod(x1, W.One(y1)), x1)}, Some{U32.mod(x1, y1)}, R.pick(Ma.Y(), Ma.Mod(Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1))), Ma.X(), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, y1, U32.mod(x1, W.One(y1)), x1, {==}, R.bin(Sh.Bin.mod{}, Ma.X(), Ma.Pick(Ma.Y(), Ma.Y(), Ma.K(1)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, W.One(y1), U32.mod(x1, W.One(y1)), {==}, {==}, W.under(x1, y1)), {==}), R.some(Me.Pick(y1, U32.mod(x1, W.One(y1)), x1), U32.mod(x1, y1), W.mod.if(U32.is_ne(y1, 0), x1, y1, {==}))), {==}),
      S.Op.quiet(11, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def shl(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(15, x1, x2, y1, y2, m, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Left(x1, W.Bits(y1)), 0), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Left(x1, W.Bits(y1)), 0), x2, 1, fp, ok, u, w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Ma.Pick(Ma.Lt(Ma.Y(), Ma.K(32)), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.Y()), Ma.K(0)), Ma.Give(), 15, 15, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Left(x1, W.Bits(y1)), 0), R.pick(Ma.Lt(Ma.Y(), Ma.K(32)), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.Y()), Ma.K(0), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_lt(y1, 32)), O.Left(x1, W.Bits(y1)), 0, {==}, R.bin(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.Y(), Ma.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, U32.and(y1, 31), O.Left(x1, W.Bits(y1)), {==}, {==}, W.shl(x1, y1)), {==}), {==}),
      S.Op.quiet(15, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def shr(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(16, x1, x2, y1, y2, m, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Right(x1, W.Bits(y1)), 0), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Right(x1, W.Bits(y1)), 0), x2, 1, fp, ok, u, w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Ma.Pick(Ma.Lt(Ma.Y(), Ma.K(32)), Ma.Shift(Sh.Bin.shr{}, Ma.X(), Ma.Y()), Ma.K(0)), Ma.Give(), 16, 16, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Right(x1, W.Bits(y1)), 0), R.pick(Ma.Lt(Ma.Y(), Ma.K(32)), Ma.Shift(Sh.Bin.shr{}, Ma.X(), Ma.Y()), Ma.K(0), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_lt(y1, 32)), O.Right(x1, W.Bits(y1)), 0, {==}, R.bin(Sh.Bin.shr{}, Ma.X(), Ma.And(Ma.Y(), Ma.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, U32.and(y1, 31), O.Right(x1, W.Bits(y1)), {==}, {==}, W.shr(x1, y1)), {==}), {==}),
      S.Op.quiet(16, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def ones(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(17, x1, x2, y1, y2, m, Me.Ones(x1), y2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(17, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def zeros(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(18, x1, x2, y1, y2, m, Me.Ones(U32.sub(U32.and(x1, U32.sub(0, x1)), 1)), y2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(18, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def log(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(19, x1, x2, y1, y2, m, Me.Ones(O.Right(U32.or(U32.or(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), O.Right(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), 8n)), O.Right(U32.or(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), O.Right(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), 8n)), Nu.n16())), 1n)), y2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.or(U32.or(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), O.Right(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), 8n)), O.Right(U32.or(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), O.Right(U32.or(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), O.Right(U32.or(U32.or(x1, O.Right(x1, 1n)), O.Right(U32.or(x1, O.Right(x1, 1n)), 2n)), 4n)), 8n)), Nu.n16())), (w,
    ({==},
      S.Op.quiet(19, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def nat_add(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(20, x1, x2, y1, y2, m, Me.Pick(Me.Bit(U32.is_ge(U32.add(x1, y1), x1)), U32.add(x1, y1), 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(x1, y1), x1)), x2, 4294967295)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(x1, y1), (w,
    ({==},
      S.Op.quiet(20, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def nat_mul(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(21, x1, x2, y1, y2, m, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), x2, 4294967295)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.mul(x1, y1), (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), x2, 4294967295), 1, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Ma.Pick(Ma.Join(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y())), Ma.V(Ma.U()), Ma.K(4294967295)), Ma.Let(Ma.RH(), Ma.Pick(Ma.Join(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y())), Ma.XH(), Ma.K(4294967295)), Ma.Give()), 21, 21, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), R.pick(Ma.Join(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y())), Ma.V(Ma.U()), Ma.K(4294967295), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295, R.bin(Sh.Bin.or{}, Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1)), U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), {==}, R.bin(Sh.Bin.eq{}, Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y(), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.div(U32.mul(x1, y1), W.One(x1)), y1, Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1)), R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.mul(x1, y1), W.One(x1), U32.div(U32.mul(x1, y1), W.One(x1)), {==}, {==}, W.over(U32.mul(x1, y1), x1)), {==}, {==}), {==}), {==}, {==}),
    R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), x2, 4294967295), 1, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m}} : R.End()}, Ma.RH(), Ma.Pick(Ma.Join(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y())), Ma.XH(), Ma.K(4294967295)), Ma.Give(), 21, 21, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), x2, 4294967295), R.pick(Ma.Join(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y())), Ma.XH(), Ma.K(4294967295), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), x2, 4294967295, R.bin(Sh.Bin.or{}, Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1)), U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), {==}, R.bin(Sh.Bin.eq{}, Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1))), Ma.Y(), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.div(U32.mul(x1, y1), W.One(x1)), y1, Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1)), R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), Ma.Pick(Ma.X(), Ma.X(), Ma.K(1)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, Me.Pick(U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))), U32.mul(x1, y1), 4294967295), x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.mul(x1, y1), W.One(x1), U32.div(U32.mul(x1, y1), W.One(x1)), {==}, {==}, W.over(U32.mul(x1, y1), x1)), {==}, {==}), {==}), {==}, {==}), {==})),
      S.Op.quiet(21, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def nat_sub(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(22, x1, x2, y1, y2, m, Me.Pick(Me.Bit(U32.is_ge(x1, y1)), U32.sub(x1, y1), 0), x2):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(22, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def span(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(29, x1, x2, y1, y2, m, U32.or(O.Right(U32.sub(x1, y1), 3n), O.Left(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), Nu.n29())), O.Right(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 3n)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), (w,
    ({==},
      S.Op.quiet(29, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def at(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(30, x1, x2, y1, y2, m, U32.and(U32.add(x1, y1), 4294967288), U32.add(x2, Me.Bit(U32.is_lt(U32.add(x1, y1), x1)))):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(x1, y1), (w,
    ({==},
      S.Op.quiet(30, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def words(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(31, x1, x2, y1, y2, m, U32.or(O.Right(U32.add(x1, 7), 3n), O.Left(Me.Bit(U32.is_lt(U32.add(x1, 7), 7)), Nu.n29())), 0):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(x1, 7), (w,
    ({==},
      S.Op.quiet(31, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def keep(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(32, x1, x2, y1, y2, m, x1, U32.and(x2, U32.or(y2, 4294967231))):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(32, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def own(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(33, x1, x2, y1, y2, m, x1, U32.or(x2, U32.and(y2, 64))):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(33, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def cons(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(34, x1, x2, y1, y2, m, U32.or(O.Left(y1, 1n), Me.Bit(U32.is_eq(x2, Wo.Word.true()))), U32.add(y2, 128)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(34, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def snoc(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(35, x1, x2, y1, y2, m, U32.or(y1, O.Left(Me.Bit(U32.is_eq(x2, Wo.Word.true())), W.Bits(U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n))))), U32.add(y2, 128)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 35, e, pa, pb, d, x1, x2, y1, y2, U32.or(y1, O.Left(Me.Bit(U32.is_eq(x2, Wo.Word.true())), W.Bits(U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n))))), U32.add(y2, 128), 1, fp, ok, u, w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Ma.Join(Ma.Y(), Ma.Shift(Sh.Bin.shl{}, Ma.Eq(Ma.XH(), Ma.K(Wo.Word.true())), Ma.Sub(Ma.Shr(Ma.YH(), 7), Ma.K(Wo.Kind.word(0n))))), Ma.Let(Ma.RH(), Ma.Add(Ma.YH(), Ma.K(128)), Ma.Give()), 35, 35, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 35, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.or(y1, O.Left(Me.Bit(U32.is_eq(x2, Wo.Word.true())), W.Bits(U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n))))), R.bin(Sh.Bin.or{}, Ma.Y(), Ma.Shift(Sh.Bin.shl{}, Ma.Eq(Ma.XH(), Ma.K(Wo.Word.true())), Ma.Sub(Ma.Shr(Ma.YH(), 7), Ma.K(Wo.Kind.word(0n)))), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 35, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, y1, O.Left(Me.Bit(U32.is_eq(x2, Wo.Word.true())), W.Bits(U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n)))), U32.or(y1, O.Left(Me.Bit(U32.is_eq(x2, Wo.Word.true())), W.Bits(U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n))))), {==}, R.bin(Sh.Bin.shl{}, Ma.Eq(Ma.XH(), Ma.K(Wo.Word.true())), Ma.And(Ma.Sub(Ma.Shr(Ma.YH(), 7), Ma.K(Wo.Kind.word(0n))), Ma.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 35, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_eq(x2, Wo.Word.true())), U32.and(U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n)), 31), O.Left(Me.Bit(U32.is_eq(x2, Wo.Word.true())), W.Bits(U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n)))), {==}, {==}, W.shl(Me.Bit(U32.is_eq(x2, Wo.Word.true())), U32.sub(O.Right(y2, 7n), Wo.Kind.word(0n)))), {==}), {==}),
      S.Op.quiet(35, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def bool(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(36, x1, x2, y1, y2, m, 0, Me.Pick(U32.and(x1, 1), Wo.Word.true(), Wo.Word.false())):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(36, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def label(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(37, x1, x2, y1, y2, m, O.Right(x2, 7n), Wo.High(Wo.Kind.lab(), 16)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(37, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def build(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(38, x1, x2, y1, y2, m, 0, U32.add(O.Left(x1, 7n), Me.Pick(y1, U32.or(y1, 32), 16))):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(38, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def odd(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(39, x1, x2, y1, y2, m, 0, O.Left(x1, 7n)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(39, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def size(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(40, x1, x2, y1, y2, m, Me.Pick(U32.and(y2, 15), U32.and(y2, 15), O.Right(x2, 13n)), 0):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(y2, 15), (w,
    ({==},
      S.Op.quiet(40, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def load(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +l: U32, +h: U32, +g: F.At(m, 1, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), l), +q: F.At(m, 1, U32.add(U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), 1), h)) -> V.Value(41, x1, x2, y1, y2, m, l, h):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, h, 1, fp, ok, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Sh.Exp.at{1, Ma.V(Ma.U())}, Ma.Let(Ma.RH(), Sh.Exp.at{1, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.Give()), 41, 41, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), w, fs, fe, fm], m, l, R.at(1, Ma.V(Ma.U()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), w, fs, fe, fm], m, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), l, {==}, g),
    R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, h, 1, fp, ok, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), w, fs, fe, fm], m}} : R.End()}, Ma.RH(), Sh.Exp.at{1, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.Give(), 41, 41, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), w, fs, fe, fm], m, h, R.at(1, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), w, fs, fe, fm], m, U32.add(U32.add(O.Right(x1, 2n), O.Left(y1, 1n)), 1), h, {==}, q), {==})),
      S.Op.quiet(41, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def byte(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +l: U32, +g: F.At(m, 1, O.Right(U32.add(x1, y1), 2n), l)) -> V.Value(42, x1, x2, y1, y2, m, U32.and(O.Right(l, W.Bits(O.Left(U32.add(x1, y1), 3n))), 255), Wo.High(Wo.Kind.word(8n), 16)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.add(x1, y1), (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, U32.and(O.Right(l, W.Bits(O.Left(U32.add(x1, y1), 3n))), 255), Wo.High(Wo.Kind.word(8n), 16), 1, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Ma.And(Ma.Shift(Sh.Bin.shr{}, Sh.Exp.at{1, Ma.Shr(Ma.V(Ma.U()), 2)}, Ma.Shl(Ma.V(Ma.U()), 3)), Ma.K(255)), Ma.Let(Ma.RH(), Ma.K(Wo.High(Wo.Kind.word(8n), 16)), Ma.Give()), 42, 42, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m, U32.and(O.Right(l, W.Bits(O.Left(U32.add(x1, y1), 3n))), 255), R.bin(Sh.Bin.and{}, Ma.Shift(Sh.Bin.shr{}, Sh.Exp.at{1, Ma.Shr(Ma.V(Ma.U()), 2)}, Ma.Shl(Ma.V(Ma.U()), 3)), Ma.K(255), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m, O.Right(l, W.Bits(O.Left(U32.add(x1, y1), 3n))), 255, U32.and(O.Right(l, W.Bits(O.Left(U32.add(x1, y1), 3n))), 255), R.bin(Sh.Bin.shr{}, Sh.Exp.at{1, Ma.Shr(Ma.V(Ma.U()), 2)}, Ma.And(Ma.Shl(Ma.V(Ma.U()), 3), Ma.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m, l, U32.and(O.Left(U32.add(x1, y1), 3n), 31), O.Right(l, W.Bits(O.Left(U32.add(x1, y1), 3n))), R.at(1, Ma.Shr(Ma.V(Ma.U()), 2), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 42, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(x1, y1), w, fs, fe, fm], m, O.Right(U32.add(x1, y1), 2n), l, {==}, g), {==}, W.shr(l, O.Left(U32.add(x1, y1), 3n))), {==}, {==}), {==}),
      S.Op.quiet(42, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def flat_get(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +l: U32, +h: U32, +g: F.At(m, 2, O.Right(x1, 2n), l), +q: F.At(m, 2, U32.add(O.Right(x1, 2n), 1), h)) -> V.Value(43, x1, x2, y1, y2, m, l, h):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (O.Right(x1, 2n), (w,
    (R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, h, 1, fp, ok, O.Right(x1, 2n), w, fs, fe, fm], m}} : R.End()}, Ma.RL(), Sh.Exp.at{2, Ma.V(Ma.U())}, Ma.Let(Ma.RH(), Sh.Exp.at{2, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.Give()), 43, 43, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, O.Right(x1, 2n), w, fs, fe, fm], m, l, R.at(2, Ma.V(Ma.U()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, O.Right(x1, 2n), w, fs, fe, fm], m, O.Right(x1, 2n), l, {==}, g),
    R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, h, 1, fp, ok, O.Right(x1, 2n), w, fs, fe, fm], m}} : R.End()}, Ma.RH(), Sh.Exp.at{2, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.Give(), 43, 43, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, O.Right(x1, 2n), w, fs, fe, fm], m, h, R.at(2, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, O.Right(x1, 2n), w, fs, fe, fm], m, U32.add(O.Right(x1, 2n), 1), h, {==}, q), {==})),
      S.Op.quiet(43, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def left(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(44, x1, x2, y1, y2, m, x1, U32.and(U32.sub(x2, O.Left(U32.and(U32.and(O.Right(x2, 7n), 16777215), U32.sub(0, U32.and(O.Right(x2, 7n), 16777215))), 6n)), 4294967231)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(O.Right(x2, 7n), 16777215), (w,
    ({==},
      S.Op.quiet(44, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def right(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(45, x1, x2, y1, y2, m, x1, U32.and(U32.add(x2, O.Left(U32.and(U32.and(O.Right(x2, 7n), 16777215), U32.sub(0, U32.and(O.Right(x2, 7n), 16777215))), 6n)), 4294967231)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(O.Right(x2, 7n), 16777215), (w,
    ({==},
      S.Op.quiet(45, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def from(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(46, x1, x2, y1, y2, m, O.Right(U32.and(U32.and(O.Right(x2, 7n), 16777215), U32.sub(U32.and(O.Right(x2, 7n), 16777215), 1)), 1n), 0):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(O.Right(x2, 7n), 16777215), (w,
    ({==},
      S.Op.quiet(46, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def count(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(47, x1, x2, y1, y2, m, U32.and(U32.and(O.Right(x2, 7n), 16777215), U32.sub(0, U32.and(O.Right(x2, 7n), 16777215))), Wo.High(Wo.Kind.u32(), 16)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (U32.and(O.Right(x2, 7n), 16777215), (w,
    ({==},
      S.Op.quiet(47, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))

def arr(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(48, x1, x2, y1, y2, m, x1, U32.add(O.Left(U32.or(y1, 16777216), 7n), 80)):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    ({==},
      S.Op.quiet(48, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, {==}))))
