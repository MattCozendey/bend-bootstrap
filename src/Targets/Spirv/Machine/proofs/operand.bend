import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./may.bend as My
import ../../../../Shared/proofs/nums.bend as Nu

# The operands of an instruction
# ==============================

# x shifted by n bits, as the shader does it
def Left(x: U32, n: Nat) -> U32:
  U32{Sd.Word.shl_by(Nu.n32(), n, Me.Word.of(x))}

def Right(x: U32, n: Nat) -> U32:
  U32{Sd.Word.shr_by(Nu.n32(), n, Me.Word.of(x))}

# where an operand is; p: the low half of the pointer in the local
type Mode is Data:
  Mode.local{}
  Mode.const{}
  Mode.cell{p: U32}
  Mode.reg{}

def Mode.number(o: Mode) -> U32:
  match o:
    case Mode.local{}:
      0
    case Mode.const{}:
      1
    case Mode.cell{_}:
      2
    case Mode.reg{}:
      3

# the words i and i + 1 of the buffer b are l and h
def Two(-m: Mm.Buffers, -b: U32, -i: U32, -l: U32, -h: U32) -> Data:
  K.P2(F.At(m, b, i, l), F.At(m, b, U32.add(i, 1), h))

# the operand a, which is where o says, has the halves l and h; and it is no word of control that a turn may not read
def Arg(o: Mode, -two: U32, -a: U32, -e: U32, -pc: U32, -fp: U32, -m: Mm.Buffers, -l: U32, -h: U32) -> Data:
  match o:
    case Mode.local{}:
      K.P2(My.Yes(My.Loads.in(two, Left(U32.add(a, fp), 1n))), Two(m, 0, Left(U32.add(a, fp), 1n), l, h))
    case Mode.const{}:
      Two(m, 3, U32.add(pc, a), l, h)
    case Mode.cell{p}:
      K.P2(My.Yes(My.Reads.in(two, Left(U32.add(fp, a), 1n))), K.P2(F.At(m, 0, Left(U32.add(fp, a), 1n), p), Two(m, 1, U32.add(Right(p, 2n), Left(e, 1n)), l, h)))
    case Mode.reg{}:
      K.P2(My.Yes(My.Loads.in(two, Left(U32.add(a, 0), 1n))), Two(m, 0, Left(U32.add(a, 0), 1n), l, h))

# the words u and u + 1 of the buffer b go to the operand x
def load.x(-P: R.End() -> Data, +b: U32, +k: U32, +i: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +l: U32, +h: U32, g: F.At(m, b, u, l), q: F.At(m, b, U32.add(u, 1), h),
  go: P(Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, l, h, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m}})) -> P(R.Run(Ma.Load(b, Ma.U(), Ma.XL(), Ma.XHi()), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  R.set(P, Ma.XL(), Sh.Exp.at{b, Ma.V(Ma.U())}, Ma.Let(Ma.XHi(), Sh.Exp.at{b, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.End()), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, l, g,
    R.set(P, Ma.XHi(), Sh.Exp.at{b, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.End(), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, l, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, h, q, go))

def x(-P: R.End() -> Data, o: Mode, +c: Sh.Code, +k: U32, +i: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +l: U32, +h: U32,
  e: {U32.and(Right(code, 8n), 3) == Mode.number(o) : U32}, g: Arg(o, two, pa, pe, pc, fp, m, l, h), go: @+u2: U32 -> @+w2: U32 -> P(R.Run(c, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, l, h, yl, yh, rl, rh, many, to, ok, u2, w2, fs, fe, fm], m))) ->
  P(R.Run(Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), c), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  match o:
    case Mode.local{}:
      (_, g1) = g
      (g2, g3) = g1
      +i0 = {Left(U32.add(pa, fp), 1n) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PA())), Ma.Load(3, Ma.U(), Ma.XL(), Ma.XHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PA())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.XL(), Ma.XHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PA()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.XL(), Ma.XHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 0, R.some(U32.and(Right(code, 8n), 3), 0, e),
        load.x(e2 => P(R.Then(R.Then(e2, Ma.End(), k, i), c, k, i)), 0, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 0, fs, fe, fm, l, h, g2, g3, go(i0)(0)))
    case Mode.const{}:
      (g2, g3) = g
      +i0 = {U32.add(pc, pa) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PA())), Ma.Load(3, Ma.U(), Ma.XL(), Ma.XHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PA())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.XL(), Ma.XHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PA()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.XL(), Ma.XHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 1, R.some(U32.and(Right(code, 8n), 3), 1, e),
        load.x(e2 => P(R.Then(e2, c, k, i)), 3, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 1, fs, fe, fm, l, h, g2, g3, go(i0)(1)))
    case Mode.cell{+p}:
      (_, g4) = g
      (g0, g1) = g4
      (g2, g3) = g1
      +i0 = {U32.add(Right(p, 2n), Left(pe, 1n)) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PA())), Ma.Load(3, Ma.U(), Ma.XL(), Ma.XHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PA())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.XL(), Ma.XHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PA()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.XL(), Ma.XHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 2, R.some(U32.and(Right(code, 8n), 3), 2, e),
        R.back(U32, q => P(R.Then(R.Then(Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, q, a => Me.Bin.eval(Sh.Bin.shr{}, a, 2)), +a => Maybe.bind(&2, U32, U32, Some{Left(pe, 1n)}, b => Some{U32.add(a, b)})), x => Me.Code.run(Ma.Load(1, Ma.U(), Ma.XL(), Ma.XHi()), 0, k, i, Me.With(U32, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, 2, fs, fe, fm], Ma.U(), 0, x), m)), Ma.End(), k, i), c, k, i)), Me.Read(m, 0, Left(U32.add(fp, pa), 1n)), p, g0,
        load.x(e2 => P(R.Then(R.Then(e2, Ma.End(), k, i), c, k, i)), 1, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 2, fs, fe, fm, l, h, g2, g3, go(i0)(2))))
    case Mode.reg{}:
      (_, g1) = g
      (g2, g3) = g1
      +i0 = {Left(U32.add(pa, 0), 1n) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PA())), Ma.Load(3, Ma.U(), Ma.XL(), Ma.XHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PA())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.XL(), Ma.XHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PA()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.XL(), Ma.XHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 3, R.some(U32.and(Right(code, 8n), 3), 3, e),
        load.x(e2 => P(R.Then(R.Then(e2, Ma.End(), k, i), c, k, i)), 0, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 3, fs, fe, fm, l, h, g2, g3, go(i0)(3)))

# the words u and u + 1 of the buffer b go to the operand y
def load.y(-P: R.End() -> Data, +b: U32, +k: U32, +i: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +l: U32, +h: U32, g: F.At(m, b, u, l), q: F.At(m, b, U32.add(u, 1), h),
  go: P(Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, l, h, rl, rh, many, to, ok, u, w, fs, fe, fm], m}})) -> P(R.Run(Ma.Load(b, Ma.U(), Ma.YL(), Ma.YHi()), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  R.set(P, Ma.YL(), Sh.Exp.at{b, Ma.V(Ma.U())}, Ma.Let(Ma.YHi(), Sh.Exp.at{b, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.End()), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, l, g,
    R.set(P, Ma.YHi(), Sh.Exp.at{b, Ma.Add(Ma.V(Ma.U()), Ma.K(1))}, Ma.End(), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, l, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, h, q, go))

def y(-P: R.End() -> Data, o: Mode, +c: Sh.Code, +k: U32, +i: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +l: U32, +h: U32,
  e: {U32.and(Right(code, 10n), 3) == Mode.number(o) : U32}, g: Arg(o, two, pb, pe, pc, fp, m, l, h), go: @+u2: U32 -> @+w2: U32 -> P(R.Run(c, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, l, h, rl, rh, many, to, ok, u2, w2, fs, fe, fm], m))) ->
  P(R.Run(Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), c), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  match o:
    case Mode.local{}:
      (_, g1) = g
      (g2, g3) = g1
      +i0 = {Left(U32.add(pb, fp), 1n) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PB())), Ma.Load(3, Ma.U(), Ma.YL(), Ma.YHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PB())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.YL(), Ma.YHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PB()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.YL(), Ma.YHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 0, R.some(U32.and(Right(code, 10n), 3), 0, e),
        load.y(e2 => P(R.Then(R.Then(e2, Ma.End(), k, i), c, k, i)), 0, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 0, fs, fe, fm, l, h, g2, g3, go(i0)(0)))
    case Mode.const{}:
      (g2, g3) = g
      +i0 = {U32.add(pc, pb) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PB())), Ma.Load(3, Ma.U(), Ma.YL(), Ma.YHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PB())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.YL(), Ma.YHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PB()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.YL(), Ma.YHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 1, R.some(U32.and(Right(code, 10n), 3), 1, e),
        load.y(e2 => P(R.Then(e2, c, k, i)), 3, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 1, fs, fe, fm, l, h, g2, g3, go(i0)(1)))
    case Mode.cell{+p}:
      (_, g4) = g
      (g0, g1) = g4
      (g2, g3) = g1
      +i0 = {U32.add(Right(p, 2n), Left(pe, 1n)) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PB())), Ma.Load(3, Ma.U(), Ma.YL(), Ma.YHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PB())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.YL(), Ma.YHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PB()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.YL(), Ma.YHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 2, R.some(U32.and(Right(code, 10n), 3), 2, e),
        R.back(U32, q => P(R.Then(R.Then(Maybe.bind(&2, U32, Me.St, Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, q, a => Me.Bin.eval(Sh.Bin.shr{}, a, 2)), +a => Maybe.bind(&2, U32, U32, Some{Left(pe, 1n)}, b => Some{U32.add(a, b)})), x => Me.Code.run(Ma.Load(1, Ma.U(), Ma.YL(), Ma.YHi()), 0, k, i, Me.With(U32, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, 2, fs, fe, fm], Ma.U(), 0, x), m)), Ma.End(), k, i), c, k, i)), Me.Read(m, 0, Left(U32.add(fp, pb), 1n)), p, g0,
        load.y(e2 => P(R.Then(R.Then(e2, Ma.End(), k, i), c, k, i)), 1, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 2, fs, fe, fm, l, h, g2, g3, go(i0)(2))))
    case Mode.reg{}:
      (_, g1) = g
      (g2, g3) = g1
      +i0 = {Left(U32.add(pb, 0), 1n) : U32}
      R.set(P, Ma.W(), Ma.And(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.K(3)), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(1)), Ma.Let(Ma.U(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PB())), Ma.Load(3, Ma.U(), Ma.YL(), Ma.YHi())), Sh.Code.if{Ma.Eq(Ma.V(Ma.W()), Ma.K(2)), Ma.Let(Ma.U(), Ma.Add(Ma.Shr(Sh.Exp.at{0, Ma.Shl(Ma.Add(Ma.V(Ma.Fp()), Ma.V(Ma.PB())), 1)}, 2), Ma.Shl(Ma.V(Ma.PE()), 1)), Ma.Load(1, Ma.U(), Ma.YL(), Ma.YHi())), Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.PB()), Ma.Pick(Ma.V(Ma.W()), Ma.K(0), Ma.V(Ma.Fp()))), 1), Ma.Load(0, Ma.U(), Ma.YL(), Ma.YHi())), Ma.End()}, c}, k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, 3, R.some(U32.and(Right(code, 10n), 3), 3, e),
        load.y(e2 => P(R.Then(R.Then(e2, Ma.End(), k, i), c, k, i)), 0, k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, i0, 3, fs, fe, fm, l, h, g2, g3, go(i0)(3)))
