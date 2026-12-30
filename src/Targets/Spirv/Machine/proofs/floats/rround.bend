import Base
import ../../../Model/shared/memory.bend as Mm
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

# how many bits fm / xl / yl needs (all 5 steps in Ma.Length reduce definitionally)
def length.fm(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, Le.Len(fm), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Length(Ma.FM(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  next

def length.xl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, Le.Len(xl), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Length(Ma.XL(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  next

def length.yl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, Le.Len(yl), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Length(Ma.YL(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  next

# fm without the last n digits
def lose.fm(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +k: Sh.Exp, +n: U32, +hk: R.Is(k, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, n), next: @+u2: U32 -> @+w2: U32 -> P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u2, w2, fs, fe, Ro.Lose(fm, n)), m))) ->
  P(R.Run(Ma.Lose(Ma.FM(), k, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +f = Ro.Few(n)
  +q = O.Right(fm, Wo.Bits(f))
  +c3 = Ma.Let(Ma.FM(), Ma.Join(Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.FM()))), c)
  +c2 = Ma.Let(Ma.W(), Ma.Shift(Sh.Bin.shr{}, Ma.V(Ma.FM()), Ma.V(Ma.U())), c3)
  +c1 = Ma.Let(Ma.U(), Ma.Pick(Ma.Lt(Ma.V(Ma.U()), Ma.K(31)), Ma.V(Ma.U()), Ma.K(31)), c2)
  R.set(P, Ma.U(), k, c1, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, n, hk,
  R.set(P, Ma.W(), Ma.Shift(Sh.Bin.shr{}, Ma.V(Ma.FM()), Ma.V(Ma.U())), c3, 0, 0, St.V(o, xl, xh, yl, yh, rl, f, w, fs, fe, fm), m, q,
    R.bin(Sh.Bin.shr{}, Ma.V(Ma.FM()), Ma.And(Ma.V(Ma.U()), Ma.K(31)), St.V(o, xl, xh, yl, yh, rl, f, w, fs, fe, fm), m, fm, U32.and(f, 31), q, {==}, {==}, Wo.shr(fm, f)),
  R.set(P, Ma.FM(), Ma.Join(Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.FM()))), c, 0, 0, St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, Ro.Lose(fm, n),
    R.bin(Sh.Bin.or{}, Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.FM())), St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, q, Me.Bit(U32.is_ne(O.Left(q, Wo.Bits(f)), fm)), Ro.Lose(fm, n), {==},
      R.bin(Sh.Bin.ne{}, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.FM()), St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, O.Left(q, Wo.Bits(f)), fm, Me.Bit(U32.is_ne(O.Left(q, Wo.Bits(f)), fm)),
        R.bin(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.And(Ma.V(Ma.U()), Ma.K(31)), St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, q, U32.and(f, 31), O.Left(q, Wo.Bits(f)), {==}, {==}, Wo.shl(q, f)), {==}, {==}), {==}),
  next(f)(q))))

# yl without the last n digits
def lose.yl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +k: Sh.Exp, +n: U32, +hk: R.Is(k, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, n), next: @+u2: U32 -> @+w2: U32 -> P(R.Run(c, 0, 0, St.V(o, xl, xh, Ro.Lose(yl, n), yh, rl, u2, w2, fs, fe, fm), m))) ->
  P(R.Run(Ma.Lose(Ma.YL(), k, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +f = Ro.Few(n)
  +q = O.Right(yl, Wo.Bits(f))
  +c3 = Ma.Let(Ma.YL(), Ma.Join(Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.YL()))), c)
  +c2 = Ma.Let(Ma.W(), Ma.Shift(Sh.Bin.shr{}, Ma.V(Ma.YL()), Ma.V(Ma.U())), c3)
  +c1 = Ma.Let(Ma.U(), Ma.Pick(Ma.Lt(Ma.V(Ma.U()), Ma.K(31)), Ma.V(Ma.U()), Ma.K(31)), c2)
  R.set(P, Ma.U(), k, c1, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, n, hk,
  R.set(P, Ma.W(), Ma.Shift(Sh.Bin.shr{}, Ma.V(Ma.YL()), Ma.V(Ma.U())), c3, 0, 0, St.V(o, xl, xh, yl, yh, rl, f, w, fs, fe, fm), m, q,
    R.bin(Sh.Bin.shr{}, Ma.V(Ma.YL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)), St.V(o, xl, xh, yl, yh, rl, f, w, fs, fe, fm), m, yl, U32.and(f, 31), q, {==}, {==}, Wo.shr(yl, f)),
  R.set(P, Ma.YL(), Ma.Join(Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.YL()))), c, 0, 0, St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, Ro.Lose(yl, n),
    R.bin(Sh.Bin.or{}, Ma.V(Ma.W()), Ma.Ne(Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.YL())), St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, q, Me.Bit(U32.is_ne(O.Left(q, Wo.Bits(f)), yl)), Ro.Lose(yl, n), {==},
      R.bin(Sh.Bin.ne{}, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.V(Ma.U())), Ma.V(Ma.YL()), St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, O.Left(q, Wo.Bits(f)), yl, Me.Bit(U32.is_ne(O.Left(q, Wo.Bits(f)), yl)),
        R.bin(Sh.Bin.shl{}, Ma.V(Ma.W()), Ma.And(Ma.V(Ma.U()), Ma.K(31)), St.V(o, xl, xh, yl, yh, rl, f, q, fs, fe, fm), m, q, U32.and(f, 31), O.Left(q, Wo.Bits(f)), {==}, {==}, Wo.shl(q, f)), {==}, {==}), {==}),
  next(f)(q))))

# FACT: Float.round computes Round
def round(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +e: {Ro.Round(fs, fe, fm) == r : U32}) -> St.Ends(o, m, r, R.Run(Ma.Float.round(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +sh = Ro.Shift(fm)
  +m1 = O.Left(fm, Wo.Bits(sh))
  +e1 = U32.sub(U32.sub(fe, sh), 1)
  +c_put = Ma.Let(Ma.RL(), Ma.Pick(Ma.Lt(Ma.V(Ma.FE()), Ma.K(254)), Ma.Add(Ma.Add(Ma.Shl(Ma.V(Ma.FE()), 23), Ma.Shr(Ma.V(Ma.FM()), 8)), Ma.Lt(Ma.K(128), Ma.Add(Ma.And(Ma.V(Ma.FM()), Ma.K(255)), Ma.And(Ma.Shr(Ma.V(Ma.FM()), 8), Ma.K(1))))), Ma.K(2139095040)), Ma.End())
  +c_sub = Ma.Lose(Ma.FM(), Ma.Sub(Ma.K(0), Ma.V(Ma.FE())), Ma.Let(Ma.FE(), Ma.K(0), Ma.End()))
  +c_if : Sh.Code = Sh.Code.if{Ma.Ge(Ma.V(Ma.FE()), Ma.K(2147483648)), c_sub, Ma.End(), c_put}
  +c_fe = Ma.Let(Ma.FE(), Ma.Sub(Ma.Sub(Ma.V(Ma.FE()), Ma.V(Ma.U())), Ma.K(1)), c_if)
  +c_end = Ma.Let(Ma.RL(), Ma.Join(Ma.V(Ma.RL()), Ma.V(Ma.FS())), Ma.End())
  +c_nz = Ma.Length(Ma.FM(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(32), Ma.V(Ma.U())), Ma.Let(Ma.FM(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.FM()), Ma.V(Ma.U())), c_fe)))
  St.if.word(e0 => St.Ends(o, m, r, e0), Ma.V(Ma.FM()), c_nz, Ma.Let(Ma.RL(), Ma.K(0), Ma.End()), c_end, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, fm, {==},
    +y0 =>
      R.set(e0 => St.Ends(o, m, r, R.Then(e0, c_end, 0, 0)), Ma.FM(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.FM()), Ma.V(Ma.U())), c_fe, 0, 0, St.V(o, xl, xh, yl, yh, rl, sh, w, fs, fe, fm), m, m1,
        R.bin(Sh.Bin.shl{}, Ma.V(Ma.FM()), Ma.And(Ma.V(Ma.U()), Ma.K(31)), St.V(o, xl, xh, yl, yh, rl, sh, w, fs, fe, fm), m, fm, U32.and(sh, 31), m1, {==}, {==}, Wo.shl(fm, sh)),
      St.if.bit(e0 => St.Ends(o, m, r, R.Then(e0, c_end, 0, 0)), Ma.Ge(Ma.V(Ma.FE()), Ma.K(2147483648)), c_sub, Ma.End(), c_put, St.V(o, xl, xh, yl, yh, rl, sh, w, fs, e1, m1), m, U32.is_ge(e1, 2147483648), {==},
        +y1 =>
          lose.fm(e1_ => St.Ends(o, m, r, R.Then(R.Then(e1_, c_put, 0, 0), c_end, 0, 0)), o, m, Ma.Let(Ma.FE(), Ma.K(0), Ma.End()), xl, xh, yl, yh, rl, sh, w, fs, e1, m1, Ma.Sub(Ma.K(0), Ma.V(Ma.FE())), U32.sub(0, e1), {==},
            +u4 => +w4 =>
              +m2 = Ro.Lose(m1, U32.sub(0, e1))
              St.ends(o, m, xl, xh, yl, yh, U32.or(Ro.Put(0, m2), fs), u4, w4, fs, 0, m2, r,
                St.pick.yes(U32.is_ge(e1, 2147483648), U32.or(Ro.Put(0, m2), fs), U32.or(Ro.Put(e1, m1), fs), r, y1,
                  St.pick.yes(U32.is_ne(fm, 0), Ro.Last(fs, e1, m1), U32.or(0, fs), r, y0, e)))),
        +y1 =>
          St.ends(o, m, xl, xh, yl, yh, U32.or(Ro.Put(e1, m1), fs), sh, w, fs, e1, m1, r,
            St.pick.no(U32.is_ge(e1, 2147483648), U32.or(Ro.Put(0, Ro.Lose(m1, U32.sub(0, e1))), fs), U32.or(Ro.Put(e1, m1), fs), r, y1,
              St.pick.yes(U32.is_ne(fm, 0), Ro.Last(fs, e1, m1), U32.or(0, fs), r, y0, e))))),
    +y0 =>
      St.ends(o, m, xl, xh, yl, yh, U32.or(0, fs), u, w, fs, fe, fm, r,
        St.pick.no(U32.is_ne(fm, 0), Ro.Last(fs, e1, m1), U32.or(0, fs), r, y0, e)))
