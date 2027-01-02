import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./operand.bend as O
import ./tail.bend as T
import ./step.bend as S

# After the operation
# ===================

def plain(-P: R.End() -> Data, +n: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: S.Plain(n), go: P(R.Then(R.Run(Ma.Given(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), T.Last(), 0, 0))) ->
  P(R.Run(Ma.Tested(T.Last()), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  (h1, h2) = h
  %Equal.sym(Bool, U32.is_lt(U32.and(n, 127), 6), False{}, h1) : P(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(_), 0), R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), R.Run(Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)), T.Last(), 0, 0))
  %Equal.sym(Bool, U32.is_lt(U32.and(n, 127), 71), True{}, h2) : P(R.Then(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(_), 0), Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m}}, R.Run(Ma.Floats(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)), Ma.Given(), 0, 0), T.Last(), 0, 0))
  go

def Left(stop: Bool, +run: U32, +left: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, m: Mm.Buffers) -> T.Kept:
  T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next, fp, alt, sp, two, acc, m}
