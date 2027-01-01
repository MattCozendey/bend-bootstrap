import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./operand.bend as O
import ./tail.bend as T
import ./may_memory.bend as My
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./operand_memory.bend as Om
import ./answers.bend as An
import ./pages.bend as Pa
import ./arrays.bend as Aa
import ./together.bend as T0

# GENERATED from step.bend by handover/tools/ruled/memory.py: the same for the words of the memory (./may_memory.bend)

def Ins(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, b => Sigma<&2, &2, O.Mode, p => Sigma<&2, &2, O.Mode, q =>
    K.P2(K.P2(F.At(m, 3, pc, c), K.P2(F.At(m, 3, U32.add(pc, 1), a), K.P2(F.At(m, 3, U32.add(pc, 2), b), F.At(m, 3, U32.add(pc, 3), d)))),
      K.P2(K.P2({U32.and(c, 255) == n : U32}, K.P2({O.Right(c, 12n) == e : U32}, K.P2({U32.and(O.Right(c, 8n), 3) == O.Mode.number(p) : U32}, {U32.and(O.Right(c, 10n), 3) == O.Mode.number(q) : U32}))),
        K.P2(K.P2(O.Arg(p, two, a, e, pc, fp, m, xl, xh), Om.Arg.fine(p, zo, e)), K.P2(O.Arg(q, two, b, e, pc, fp, m, yl, yh), Om.Arg.fine(q, zo, e)))))>>>>>

def Ins.got(+zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, b => Sigma<&2, &2, O.Mode, p => Sigma<&2, &2, O.Mode, q =>
    K.P2(K.P2(F.At(m, 3, pc, c), K.P2(F.At(m, 3, U32.add(pc, 1), a), K.P2(F.At(m, 3, U32.add(pc, 2), b), F.At(m, 3, U32.add(pc, 3), d)))),
      K.P2(K.P2({U32.and(c, 255) == n : U32}, K.P2({O.Right(c, 12n) == e : U32}, K.P2({U32.and(O.Right(c, 8n), 3) == O.Mode.number(p) : U32}, {U32.and(O.Right(c, 10n), 3) == O.Mode.number(q) : U32}))),
        K.P2(K.P2(Om.Got(p, a, e, pc, fp, m, xl, xh), Om.Arg.fine(p, zo, e)), K.P2(Om.Got(q, b, e, pc, fp, m, yl, yh), Om.Arg.fine(q, zo, e)))))>>>>>

# the instruction of a turn that may read the answer of the host
def Ins.answer(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, b => Sigma<&2, &2, O.Mode, p => Sigma<&2, &2, O.Mode, q =>
    K.P2(K.P2(F.At(m, 3, pc, c), K.P2(F.At(m, 3, U32.add(pc, 1), a), K.P2(F.At(m, 3, U32.add(pc, 2), b), F.At(m, 3, U32.add(pc, 3), d)))),
      K.P2(K.P2({U32.and(c, 255) == n : U32}, K.P2({O.Right(c, 12n) == e : U32}, K.P2({U32.and(O.Right(c, 8n), 3) == O.Mode.number(p) : U32}, {U32.and(O.Right(c, 10n), 3) == O.Mode.number(q) : U32}))),
        K.P2(K.P2(An.operand_Arg(two, p, a, e, pc, fp, m, xl, xh), Om.Arg.fine(p, zo, e)), K.P2(An.operand_Arg(two, q, b, e, pc, fp, m, yl, yh), Om.Arg.fine(q, zo, e)))))>>>>>

# the instruction of a turn that may read how many pages there are
def Ins.pages(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, b => Sigma<&2, &2, O.Mode, p => Sigma<&2, &2, O.Mode, q =>
    K.P2(K.P2(F.At(m, 3, pc, c), K.P2(F.At(m, 3, U32.add(pc, 1), a), K.P2(F.At(m, 3, U32.add(pc, 2), b), F.At(m, 3, U32.add(pc, 3), d)))),
      K.P2(K.P2({U32.and(c, 255) == n : U32}, K.P2({O.Right(c, 12n) == e : U32}, K.P2({U32.and(O.Right(c, 8n), 3) == O.Mode.number(p) : U32}, {U32.and(O.Right(c, 10n), 3) == O.Mode.number(q) : U32}))),
        K.P2(K.P2(Pa.operand_Arg(two, p, a, e, pc, fp, m, xl, xh), Om.Arg.fine(p, zo, e)), K.P2(Pa.operand_Arg(two, q, b, e, pc, fp, m, yl, yh), Om.Arg.fine(q, zo, e)))))>>>>>

# the instruction of a turn that may read how many pages the arrays have
def Ins.arrays(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32) -> Data:
  Sigma<&2, &2, U32, c => Sigma<&2, &2, U32, a => Sigma<&2, &2, U32, b => Sigma<&2, &2, O.Mode, p => Sigma<&2, &2, O.Mode, q =>
    K.P2(K.P2(F.At(m, 3, pc, c), K.P2(F.At(m, 3, U32.add(pc, 1), a), K.P2(F.At(m, 3, U32.add(pc, 2), b), F.At(m, 3, U32.add(pc, 3), d)))),
      K.P2(K.P2({U32.and(c, 255) == n : U32}, K.P2({O.Right(c, 12n) == e : U32}, K.P2({U32.and(O.Right(c, 8n), 3) == O.Mode.number(p) : U32}, {U32.and(O.Right(c, 10n), 3) == O.Mode.number(q) : U32}))),
        K.P2(K.P2(Aa.operand_Arg(two, p, a, e, pc, fp, m, xl, xh), Om.Arg.fine(p, zo, e)), K.P2(Aa.operand_Arg(two, q, b, e, pc, fp, m, yl, yh), Om.Arg.fine(q, zo, e)))))>>>>>

def ins.got(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Ins(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Ins.got(zo, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, zx), (y, zy))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, ((Om.got(two, p, a, e, pc, fp, m, xl, xh, x), zx), (Om.got(two, q, b, e, pc, fp, m, yl, yh, y), zy)))))))))

def answer.got(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Ins.answer(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Ins.got(zo, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, zx), (y, zy))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, ((Om.got.answer(two, p, a, e, pc, fp, m, xl, xh, x), zx), (Om.got.answer(two, q, b, e, pc, fp, m, yl, yh, y), zy)))))))))

def pages.got(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Ins.pages(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Ins.got(zo, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, zx), (y, zy))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, ((Om.got.pages(two, p, a, e, pc, fp, m, xl, xh, x), zx), (Om.got.pages(two, q, b, e, pc, fp, m, yl, yh, y), zy)))))))))

def arrays.got(+two: U32, +zo: Ck.Rule, -m: Mm.Buffers, -pc: U32, -fp: U32, -n: U32, -e: U32, -d: U32, -xl: U32, -xh: U32, -yl: U32, -yh: U32, i: Ins.arrays(two, zo, m, pc, fp, n, e, d, xl, xh, yl, yh)) -> Ins.got(zo, m, pc, fp, n, e, d, xl, xh, yl, yh):
  (+c, (+a, (+b, (+p, (+q, (h, (g, ((x, zx), (y, zy))))))))) = i
  (c, (a, (b, (p, (q, (h, (g, ((Om.got.arrays(two, p, a, e, pc, fp, m, xl, xh, x), zx), (Om.got.arrays(two, q, b, e, pc, fp, m, yl, yh, y), zy)))))))))

def Op.memory(+zo: Ck.Rule, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) -> Data:
  My.Fine(zo, Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, xl, xh, yl, yh, xl, xh, 0, fp, ok, u, w, fs, fe, fm], m)

def Op.quiet(+zo: Ck.Rule, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: My.Yes(My.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0))) -> Op.memory(zo, n, pc, fp, alt, sp, two, acc, e, d, xl, xh, yl, yh, m, run, left, pa, pb, ok, u, w, fs, fe, fm):
  My.chain(Ma.Ops.cases(Ma.Ops.all()), zo, U32.and(n, 127), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, xl, xh, yl, yh, xl, xh, 0, fp, ok, u, w, fs, fe, fm], m, h)

def Rest() -> Sh.Code:
  Sh.Code.switch{Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.Ops.cases(Ma.Ops.all()), Ma.Tested(T.Last())}

def Rest.memory(+zo: Ck.Rule, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) -> Data:
  My.Fine(zo, Rest(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, xl, xh, yl, yh, xl, xh, 0, fp, ok, u, w, fs, fe, fm], m)

def last(+zo: Ck.Rule, +vs: List<&2, U32>, +m: Mm.Buffers) -> My.Fine(zo, Ma.Tested(T.Last()), 0, 0, vs, m):
  My.quiet(Ma.Tested(T.Last()), zo, 0, 0, vs, m, {==}, {==})

# what comes after the operation touches no word of the memory, however it ends
def rest(+zo: Ck.Rule, +n: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +e: U32, +d: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: Op.memory(zo, n, pc, fp, alt, sp, two, acc, e, d, xl, xh, yl, yh, m, run, left, pa, pb, ok, u, w, fs, fe, fm)) -> Rest.memory(zo, n, pc, fp, alt, sp, two, acc, e, d, xl, xh, yl, yh, m, run, left, pa, pb, ok, u, w, fs, fe, fm):
  +vs : List<&2, U32> = [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, xl, xh, yl, yh, xl, xh, 0, fp, ok, u, w, fs, fe, fm]
  +cs = Ma.Ops.cases(Ma.Ops.all())
  +k = U32.and(n, 127)
  My.next.is(Me.Exp.eval(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), 0, vs, m), +x => T0.Both(T0.Code.touches(cs, 0, x, 0, vs, m), T0.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T0.Code.touches(Ma.Tested(T.Last()), 0, 0, 0, ws, ds))), zo, k, {==},
    My.both(T0.Code.touches(cs, 0, k, 0, vs, m), T0.After(Me.Code.run(cs, 0, k, 0, vs, m), ws => ds => T0.Code.touches(Ma.Tested(T.Last()), 0, 0, 0, ws, ds)), zo, h,
      My.after(Me.Code.run(cs, 0, k, 0, vs, m), ws => ds => T0.Code.touches(Ma.Tested(T.Last()), 0, 0, 0, ws, ds), zo, +ws => +ds => _ => last(zo, ws, ds))))

def turn(+zo: Ck.Rule, +n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +next: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, i: Ins.got(zo, m, pc, fp, n, e1, d1, x1, x2, y1, y2),
  go: @+pa: U32 -> @+pb: U32 -> @+u: U32 -> @+w: U32 -> K.P2(Unit, Rest.memory(zo, n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm))) -> K.P2(Unit, My.Fine(zo, Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  (+c, i1) = i
  (+a, i2) = i1
  (+b, i3) = i2
  (+p, i4) = i3
  (+q, i5) = i4
  (i6, i7) = i5
  (+h0, i8) = i6
  (+h1, i9) = i8
  (+h2, +h3) = i9
  (j0, j1) = i7
  (+k0, j2) = j0
  (+k1, j3) = j2
  (k2, k3) = j3
  ((g0, z0), (g1, z1)) = j1
  My.map(Unit, My.Fine(zo, Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()))))), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, 0, fp, ok, u, w, fs, fe, fm], m),
    Unit, My.Fine(zo, Ma.Turn(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m),
    Om.x(zo, p, _ => Unit, Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest())))), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, 0, fp, ok, u, w, fs, fe, fm, x1, x2, k2, g0, z0, +u3 => +w3 =>
      Om.y(zo, q, _ => Unit, Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()))), 0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, yl, yh, rl, rh, 0, fp, ok, u3, w3, fs, fe, fm, y1, y2, k3, g1, z1, +u4 => +w4 =>
        My.map(Unit, Rest.memory(zo, n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, a, b, ok, u4, w4, fs, fe, fm),
          Unit, My.Fine(zo, Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()))), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, rl, rh, 0, fp, ok, u4, w4, fs, fe, fm], m), go(a)(b)(u4)(w4),
          r => r,
          f => My.set.is(zo, Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest())), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, rl, rh, 0, fp, ok, u4, w4, fs, fe, fm], m, x1, {==}, {==},
        My.set.is(zo, Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, x1, rh, 0, fp, ok, u4, w4, fs, fe, fm], m, x2, {==}, {==},
        My.set.is(zo, Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, x1, x2, y1, y2, x1, x2, 0, fp, ok, u4, w4, fs, fe, fm], m, n, R.some(U32.and(c, 255), n, k0), {==},
        f)))))),
    r => r,
    f => My.set.is(zo, Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest())))))))))))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, c, h0, {==},
        My.set.is(zo, Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()))))))))))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, c, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, a, h1, {==},
        My.set.is(zo, Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest())))))))))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, c, pe, a, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, b, h2, {==},
        My.set.is(zo, Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()))))))))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, c, pe, a, b, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, d1, h3, {==},
        My.set.is(zo, Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest())))))))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, c, pe, a, b, d1, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, e1, R.some(O.Right(c, 12n), e1, k1), {==},
        My.set.is(zo, Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()))))))), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, U32.add(pc, 4), {==}, {==},
        My.set.is(zo, Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest())))))), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, fp, {==}, {==},
        My.set.is(zo, Ma.Many.var(), Ma.K(0), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(), Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Rest()))))), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c, e1, a, b, d1, xl, xh, yl, yh, rl, rh, many, fp, ok, u, w, fs, fe, fm], m, 0, {==}, {==},
        f)))))))))
