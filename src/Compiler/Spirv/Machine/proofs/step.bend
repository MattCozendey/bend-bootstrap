import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./operand.bend as O
import ./tail.bend as T

# A turn
# ======
#
# n: the first 8 bits of the instruction, the number of its operation.

# the instruction at pc is n, with e, d and the operands x and y
def Ins(-m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, b => Sigma<&2, &2, O.Mode, p => Sigma<&2, &2, O.Mode, q =>
    K.P2(K.P2(F.At(m, 3, pc, c), K.P2(F.At(m, 3, U32.add(pc, 1), a), K.P2(F.At(m, 3, U32.add(pc, 2), b), F.At(m, 3, U32.add(pc, 3), d)))),
      K.P2(K.P2({U32.and(c, 255) == n : U32}, K.P2({O.Right(c, 12n) == e : U32}, K.P2({U32.and(O.Right(c, 8n), 3) == O.Mode.number(p) : U32}, {U32.and(O.Right(c, 10n), 3) == O.Mode.number(q) : U32}))),
        K.P2(O.Arg(p, a, e, pc, fp, m, xl, xh), O.Arg(q, b, e, pc, fp, m, yl, yh))))>>>>>

# one turn goes from a state to another one, whatever the other variables are; stop: it is the last one
def Turns(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +m: Mm.Buffers, +stop: Bool, +pc2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +m2: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+next: U32 -> @+code: U32 -> @+pe: U32 -> @+pa: U32 -> @+pb: U32 -> @+pd: U32 -> @+xl: U32 -> @+xh: U32 -> @+yl: U32 -> @+yh: U32 -> @+rl: U32 -> @+rh: U32 -> @+many: U32 -> @+to: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> T.Is(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), pc2, fp2, alt2, sp2, two, acc2, m2})

# the operation n in its place: its operands are there
def Op.run(+n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) -> R.End():
  R.Run(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, xl, xh, yl, yh, xl, xh, 0, fp, ok, u, w, fs, fe, fm], m)

def turn(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +z: T.Kept, +run: U32, +left: U32, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, i: Ins(m, pc, fp, n, e1, d1, x1, x2, y1, y2),
  go: @+pa: U32 -> @+pb: U32 -> @+u: U32 -> @+w: U32 -> T.Is(R.Then(Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0), z)) -> T.Is(R.Run(Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), z):
  (+c, i1) = i
  (+a, i2) = i1
  (+b, i3) = i2
  (+p, i4) = i3
  (+q, i5) = i4
  (i6, i7) = i5
  (h0, i8) = i6
  (h1, i9) = i8
  (h2, h3) = i9
  (j0, j1) = i7
  (+k0, j2) = j0
  (k1, j3) = j2
  (k2, k3) = j3
  (g0, g1) = j1
  F.fetch(e0 => T.Is(e0, z), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(T.Last())}))))), 0, 0, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, c, a, b, d1, e1, h0, h1, h2, h3, R.some(O.Right(c, 12n), e1, k1),
    O.x(e0 => T.Is(e0, z), p, Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(T.Last())})))), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, 0, fp, ok, u, w, fs, fe, fm, x1, x2, k2, g0, +u3 => +w3 =>
      O.y(e0 => T.Is(e0, z), q, Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(T.Last())}))), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, yl, yh, rl, rh, 0, fp, ok, u3, w3, fs, fe, fm, y1, y2, k3, g1, +u4 => +w4 =>
        R.set(e0 => T.Is(e0, z), Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(T.Last())}, 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], m, n, R.some(U32.and(c, 255), n, k0),
          go(a)(b)(u4)(w4)))))

# What an operation does
# ----------------------
#
# After it: stop, the last turn; next2 and so on, the variables; m2, the buffers; and it gives many
# words, rl and rh and then y, to the locals from d2 on of the frame to.

def Does(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +many: U32, +m2: Mm.Buffers) -> Type:
  @+run: U32 -> @+left: U32 -> @+pa: U32 -> @+pb: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> Sigma<&2, &2, U32, u2 => Sigma<&2, &2, U32, w2 => {Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[Bool.pick(U32, stop, 0, run), left, pc, next2, fp2, alt2, sp2, two, acc2, n, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, many, to, ok, u2, w2, fs, fe, fm], m2}} : R.End()}>>

# the number n is of an operation that is no test and not on floats
def Plain(-n: U32) -> Data:
  K.P2({U32.is_lt(U32.and(n, 127), 6) == False{} : Bool}, {U32.is_lt(U32.and(n, 127), 71) == True{} : Bool})

def Place(to: U32, d: U32) -> U32:
  O.Left(U32.add(to, d), 1n)
