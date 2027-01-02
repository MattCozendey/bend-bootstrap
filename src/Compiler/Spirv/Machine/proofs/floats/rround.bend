import Base
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ./state.bend as St
import ./length.bend as Le
import ./round.bend as Ro

# The runs of the rounding
# ========================

# the variable i, which holds x, without the last n digits, when n is in U
def lose(-P: R.End() -> Data, +i: U32, +c: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, +n: U32,
  hv: R.Is(Ma.V(i), vs, m, x), hu: R.Is(Ma.V(Ma.U()), vs, m, n),
  +hw: R.Is(Ma.V(Ma.W()), Me.With(U32, vs, Ma.W(), 0, O.Right(x, Wo.Bits(n))), m, O.Right(x, Wo.Bits(n))),
  hv2: R.Is(Ma.V(i), Me.With(U32, vs, Ma.W(), 0, O.Right(x, Wo.Bits(n))), m, x), hu2: R.Is(Ma.V(Ma.U()), Me.With(U32, vs, Ma.W(), 0, O.Right(x, Wo.Bits(n))), m, n),
  next: P(R.Run(c, 0, 0, Me.With(U32, Me.With(U32, vs, Ma.W(), 0, O.Right(x, Wo.Bits(n))), i, 0, Ro.Lose.by(x, Wo.Bits(n))), m))) ->
  P(R.Run(Ma.Let(Ma.W(), Ma.Shift(Sh.Bin.shr{}, Ma.V(i), Ma.V(Ma.U())), Ma.Let(i, Ma.Join(Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(i))), c)), 0, 0, vs, m)):
  +k = Wo.Bits(n)
  +r = O.Right(x, k)
  +v2 = Me.With(U32, vs, Ma.W(), 0, r)
  R.set(P, Ma.W(), Ma.Shift(Sh.Bin.shr{}, Ma.V(i), Ma.V(Ma.U())), Ma.Let(i, Ma.Join(Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(i))), c), 0, 0, vs, m, r,
    R.bin(Sh.Bin.shr{}, Ma.V(i), Ma.And(Ma.V(Ma.U()), Ma.K(31)), vs, m, x, U32.and(n, 31), r, hv, R.bin(Sh.Bin.and{}, Ma.V(Ma.U()), Ma.K(31), vs, m, n, 31, U32.and(n, 31), hu, {==}, {==}), Wo.shr(x, n)),
  R.set(P, i, Ma.Join(Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(i))), c, 0, 0, v2, m, Ro.Lose.by(x, k),
    R.bin(Sh.Bin.or{}, Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(i)), v2, m, r, Me.Bit(U32.is_ne(O.Left(r, k), x)), Ro.Lose.by(x, k), hw,
      R.bin(Sh.Bin.ne{}, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(i), v2, m, O.Left(r, k), x, Me.Bit(U32.is_ne(O.Left(r, k), x)),
        R.bin(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.And(Ma.V(Ma.U()), Ma.K(31)), v2, m, r, U32.and(n, 31), O.Left(r, k), hw, R.bin(Sh.Bin.and{}, Ma.V(Ma.U()), Ma.K(31), v2, m, n, 31, U32.and(n, 31), hu2, {==}, {==}), Wo.shl(r, n)), hv2, {==}), {==}),
  next))

def To.rl() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.Pick(Ma.Lt(Ma.V(Ma.FE()), Ma.K(254)),
    Ma.Add(Ma.Add(Ma.Shl(Ma.V(Ma.FE()), 23), Ma.Shr(Ma.V(Ma.FM()), 8)), Ma.Lt(Ma.K(128), Ma.Add(Ma.And(Ma.V(Ma.FM()), Ma.K(255)), Ma.And(Ma.Shr(Ma.V(Ma.FM()), 8), Ma.K(1))))), Ma.Inf()), Ma.End())

def Small() -> Sh.Code:
  Ma.Lose(Ma.FM(), Ma.Sub(Ma.K(0), Ma.V(Ma.FE())), Ma.Let(Ma.FE(), Ma.K(0), Ma.End()))

def If.small() -> Sh.Code:
  Sh.Code.if{Ma.Ge(Ma.V(Ma.FE()), Ma.Sign()), Small(), Ma.End(), To.rl()}

def First() -> Sh.Code:
  Ma.Length(Ma.FM(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(32), Ma.V(Ma.U())), Ma.Let(Ma.FM(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.FM()), Ma.V(Ma.U())), Ma.Let(Ma.FE(), Ma.Sub(Ma.Sub(Ma.V(Ma.FE()), Ma.V(Ma.U())), Ma.K(1)), If.small()))))

def Signed() -> Sh.Code:
  Ma.Let(Ma.RL(), Ma.Join(Ma.V(Ma.RL()), Ma.V(Ma.FS())), Ma.End())

# FACT: Float.round computes Round
def round(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +e: {Ro.Round(fs, fe, fm) == r : U32}) -> St.Ends(o, m, r, R.Run(Ma.Float.round(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +n = Ro.Shift(fm)
  +f = O.Left(fm, Wo.Bits(n))
  +g = U32.sub(U32.sub(fe, n), 1)
  +last = Ro.Last(fs, g, f)
  +k = Ro.Few(U32.sub(0, g))
  +z = O.Right(f, Wo.Bits(k))
  St.if.word(z => St.Ends(o, m, r, z), Ma.V(Ma.FM()), First(), Ma.Let(Ma.RL(), Ma.K(0), Ma.End()), Signed(), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, fm, {==},
    +y =>
      +e1 = St.pick.yes(U32.is_ne(fm, 0), last, U32.or(0, fs), r, y, e)
      St.shift(z => St.Ends(o, m, r, R.Then(z, Signed(), 0, 0)), Ma.FM(), Ma.V(Ma.FM()), Ma.V(Ma.U()), Ma.Let(Ma.FE(), Ma.Sub(Ma.Sub(Ma.V(Ma.FE()), Ma.V(Ma.U())), Ma.K(1)), If.small()),
        St.V(o, xl, xh, yl, yh, rl, n, w, fs, fe, fm), m, fm, n, {==}, {==},
      St.if.bit(z => St.Ends(o, m, r, R.Then(z, Signed(), 0, 0)), Ma.Ge(Ma.V(Ma.FE()), Ma.Sign()), Small(), Ma.End(), To.rl(), St.V(o, xl, xh, yl, yh, rl, n, w, fs, g, f), m, U32.is_ge(g, 2147483648), {==},
        +y1 => lose(z => St.Ends(o, m, r, R.Then(R.Then(z, To.rl(), 0, 0), Signed(), 0, 0)), Ma.FM(), Ma.Let(Ma.FE(), Ma.K(0), Ma.End()), St.V(o, xl, xh, yl, yh, rl, k, w, fs, g, f), m, f, k, {==}, {==}, {==}, {==}, {==},
          St.ends(o, m, xl, xh, yl, yh, U32.or(Ro.Put(0, Ro.Lose.by(f, Wo.Bits(k))), fs), k, z, fs, 0, Ro.Lose.by(f, Wo.Bits(k)), r, St.pick.yes(U32.is_ge(g, 2147483648), U32.or(Ro.Put(0, Ro.Lose.by(f, Wo.Bits(k))), fs), U32.or(Ro.Put(g, f), fs), r, y1, e1))),
        +y1 => St.ends(o, m, xl, xh, yl, yh, U32.or(Ro.Put(g, f), fs), n, w, fs, g, f, r, St.pick.no(U32.is_ge(g, 2147483648), U32.or(Ro.Put(0, Ro.Lose.by(f, Wo.Bits(k))), fs), U32.or(Ro.Put(g, f), fs), r, y1, e1)))),
    +y => St.ends(o, m, xl, xh, yl, yh, U32.or(0, fs), u, w, fs, fe, fm, r, St.pick.no(U32.is_ne(fm, 0), last, U32.or(0, fs), r, y, e)))
