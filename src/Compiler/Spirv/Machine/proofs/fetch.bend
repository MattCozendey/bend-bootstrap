import Base
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R

# The start of a turn
# ===================
#
# The variables of the machine are a list of 28 words here, in the order of ../impl.bend.

# the word i of the buffer b is x
def At(m: Mm.Buffers, b: U32, i: U32, x: U32) -> Data:
  {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}

# n bits further down; the bits that x and y have
def Down(x: U32, n: U32, y: U32) -> Data:
  {Me.Bin.eval(Sh.Bin.shr{}, x, n) == Some{y} : Maybe<&2, U32>}

# the words of the instruction at the place pc, and then c
def Fetch(c: Sh.Code) -> Sh.Code:
  Ma.Let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))},
    Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()),
      Ma.Let(Ma.Many.var(), Ma.K(0), c))))))))

def fetch(-P: R.End() -> Data, +c: Sh.Code, +k: U32, +i: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +c0: U32, +a: U32, +b: U32, +d: U32, +e: U32,
  h0: At(m, 3, pc, c0), h1: At(m, 3, U32.add(pc, 1), a), h2: At(m, 3, U32.add(pc, 2), b), h3: At(m, 3, U32.add(pc, 3), d), h4: Down(c0, 12, e),
  go: P(R.Run(c, k, i, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c0, e, a, b, d, xl, xh, yl, yh, rl, rh, 0, fp, ok, u, w, fs, fe, fm], m))) -> P(R.Run(Fetch(c), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  R.set(P, Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), c))))))), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, c0, h0,
    R.set(P, Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), c)))))), k, i, [run, left, pc, next, fp, alt, sp, two, acc, c0, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, a, h1,
    R.set(P, Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), c))))), k, i, [run, left, pc, next, fp, alt, sp, two, acc, c0, pe, a, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, b, h2,
    R.set(P, Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))}, Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), c)))), k, i, [run, left, pc, next, fp, alt, sp, two, acc, c0, pe, a, b, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, d, h3,
    R.set(P, Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), c))), k, i, [run, left, pc, next, fp, alt, sp, two, acc, c0, pe, a, b, d, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, e, h4,
    R.set(P, Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), c)), k, i, [run, left, pc, next, fp, alt, sp, two, acc, c0, e, a, b, d, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, U32.add(pc, 4), {==},
    R.set(P, Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0), c), k, i, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c0, e, a, b, d, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m, fp, {==},
    R.set(P, Ma.Many.var(), Ma.K(0), c, k, i, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, c0, e, a, b, d, xl, xh, yl, yh, rl, rh, many, fp, ok, u, w, fs, fe, fm], m, 0, {==},
      go))))))))
