import Base
import ../../../../../Shared/shared.bend as Sd
import ../../../../../Shared/num/float.bend as Fl
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../../../Shared/proofs/num.bend as N
import ../../../../../Shared/proofs/numop.bend as Q
import ../../../../../Shared/proofs/word.bend as W
import ../../../../../Shared/proofs/half.bend as H
import ../../../../../Shared/proofs/double.bend as D
import ../../../../../Shared/proofs/divide.bend as Dv
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ./linear.bend as Li
import ./group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./length.bend as Le
import ./round.bend as Ro
import ./rounded.bend as Rd
import ./meet.bend as Mt
import ./class.bend as Cl
import ./view.bend as Vi
import ./state.bend as St
import ./rround.bend as Rr
import ./law.bend as Lw
import ./floats.bend as Fls

# Multiplication of F32
# =====================

# Pure model of Float.times(d) with d = 0 (mul)
# ---------------------------------------------

def Sign.xor(+x: U32, +y: U32) -> U32:
  U32.and(U32.xor(x, y), 2147483648)

def Is.nan(+ax: U32, +ay: U32) -> U32:
  U32.or(Me.Bit(U32.is_lt(2139095040, ax)),
    U32.or(Me.Bit(U32.is_lt(2139095040, ay)),
      U32.or(U32.and(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 0))),
        U32.and(Me.Bit(U32.is_eq(ax, 0)), Me.Bit(U32.is_eq(ay, 2139095040))))))

def Is.inf(+ax: U32, +ay: U32) -> U32:
  U32.or(Me.Bit(U32.is_eq(ax, 2139095040)), Me.Bit(U32.is_eq(ay, 2139095040)))

def Both.nz(+ax: U32, +ay: U32) -> U32:
  U32.and(Me.Bit(U32.is_ne(ax, 0)), Me.Bit(U32.is_ne(ay, 0)))

def Shift24(+x: U32) -> U32:
  U32.sub(24, Le.Len(Vi.DigV(x)))

def AllV(+x: U32) -> U32:
  O.Left(Vi.DigV(x), Wo.Bits(Shift24(x)))

def AllE(+x: U32) -> U32:
  U32.sub(Vi.DigE(x), Shift24(x))

def Mul.u(+x: U32, +y: U32) -> U32:
  U32.mul(x, U32.and(y, 255))

def Mul.w(+x: U32, +y: U32) -> U32:
  U32.add(O.Right(Mul.u(x, y), 8n), U32.mul(x, U32.and(O.Right(y, 8n), 255)))

def Mul.m(+x: U32, +y: U32) -> U32:
  U32.or(U32.add(O.Right(Mul.w(x, y), 8n), U32.mul(x, O.Right(y, 16n))),
    Me.Bit(U32.is_ne(U32.and(U32.or(Mul.u(x, y), Mul.w(x, y)), 255), 0)))

def Mul.e(+ex: U32, +ey: U32) -> U32:
  U32.sub(U32.add(ex, ey), 126)

def Mul.num(+x: U32, +y: U32) -> U32:
  Ro.Round(Sign.xor(x, y), Mul.e(AllE(Vi.Abs(x)), AllE(Vi.Abs(y))), Mul.m(AllV(Vi.Abs(x)), AllV(Vi.Abs(y))))

def Mul(+x: U32, +y: U32) -> U32:
  +ax = Vi.Abs(x)
  +ay = Vi.Abs(y)
  Bool.pick(U32, U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(Sign.xor(x, y), 1000, 1),
      Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Mul.num(x, y), Sign.xor(x, y))))

# Run of Float.times for mul
# --------------------------

def word.zero.and(n: Nat, w: Word(n)) -> {Word.and(n, Word.zero(n), w) == Word.zero(n) : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{_, +t}:
      W.con.eq(p, False{}, Word.and(p, Word.zero(p), t), Word.zero(p), word.zero.and(p, t))

def zero.and(x: U32) -> {U32.and(0, x) == 0 : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Word.zero(32n), w), Word.zero(32n), word.zero.and(32n, w))

def d.zero(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  hc: {St.Frame.code(o) == 73 : U32}) ->
  R.Is(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, 0):
  %Equal.sym(U32, St.Frame.code(o), 73, hc) : {Some{Me.Bit(U32.is_eq(_, 74))} == Some{0} : Maybe<&2, U32>}
  {==}

def code.eq(-P: R.End() -> Data, +c1: Sh.Code, +c2: Sh.Code, +vs: List<&2, U32>, +m: Mm.Buffers,
  e: {c1 == c2 : Sh.Code}, h: P(R.Run(c1, 0, 0, vs, m))) -> P(R.Run(c2, 0, 0, vs, m)):
  %e : P(R.Run(_, 0, 0, vs, m))
  h

def set.xl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, x, xh, yl, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.XL(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.XL(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.xh(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, x, yl, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.XHi(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.XHi(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.yl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, x, yh, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.YL(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.YL(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.yh(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, x, rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.YHi(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.YHi(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.rl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, x, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.RL(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.RL(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.u(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, x, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.U(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.U(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.w(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, x, fs, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.W(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.W(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fs(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, x, fe, fm), m))) ->
  P(R.Run(Ma.Let(Ma.FS(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FS(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fe(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, x, fm), m))) ->
  P(R.Run(Ma.Let(Ma.FE(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FE(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def set.fm(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +e: Sh.Exp, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x: U32, h: R.Is(e, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x),
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, x), m))) ->
  P(R.Run(Ma.Let(Ma.FM(), e, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  R.set(P, Ma.FM(), e, c, 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, x, h, next)

def run.nan(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(Ma.End(), 0, 0, St.V(o, xl, xh, yl, yh, 2143289344, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Float.nan(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P, Ma.Let(Ma.RL(), Ma.K(2143289344), Ma.End()), Ma.Float.nan(),
    St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
    set.rl(P, o, m, Ma.K(2143289344), Ma.End(), xl, xh, yl, yh, rl, u, w, fs, fe, fm, 2143289344, {==}, next))

def run.inf(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(Ma.Float.round(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, 1000, 1), m))) ->
  P(R.Run(Ma.Float.inf(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P, Ma.Let(Ma.FE(), Ma.K(1000), Ma.Let(Ma.FM(), Ma.K(1), Ma.Float.round())), Ma.Float.inf(),
    St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
    set.fe(P, o, m, Ma.K(1000), Ma.Let(Ma.FM(), Ma.K(1), Ma.Float.round()), xl, xh, yl, yh, rl, u, w, fs, fe, fm, 1000, {==},
      set.fm(P, o, m, Ma.K(1), Ma.Float.round(), xl, xh, yl, yh, rl, u, w, fs, 1000, fm, 1, {==}, next)))

def C.nz.body() -> Sh.Code:
  Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()}))

def C.if.nz() -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.nz.body(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End()}

def C.if.inf() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.if.nz(), Ma.End()}

def C.if.nan() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))), Ma.Float.nan(), C.if.inf(), Ma.End()}

def digits.all.x(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, AllV(xl), AllE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.XHi(), Ma.And(Ma.Shr(Ma.V(Ma.XL()), 23), Ma.K(255)),
      Ma.Let(Ma.XL(), Ma.Join(Ma.And(Ma.V(Ma.XL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.XHi()), Ma.K(0)), 23)),
        Ma.Let(Ma.XHi(), Ma.Or1(Ma.V(Ma.XHi())),
          Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
            Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
              Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))))))),
    Ma.Digits.all(Ma.XL(), Ma.XHi(), c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.xh(P, o, m, Ma.And(Ma.Shr(Ma.V(Ma.XL()), 23), Ma.K(255)),
    Ma.Let(Ma.XL(), Ma.Join(Ma.And(Ma.V(Ma.XL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.XHi()), Ma.K(0)), 23)),
      Ma.Let(Ma.XHi(), Ma.Or1(Ma.V(Ma.XHi())),
        Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
          Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
            Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)))))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, Vi.Field(xl), {==},
  set.xl(P, o, m, Ma.Join(Ma.And(Ma.V(Ma.XL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.XHi()), Ma.K(0)), 23)),
    Ma.Let(Ma.XHi(), Ma.Or1(Ma.V(Ma.XHi())),
      Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
        Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
          Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))))),
    xl, Vi.Field(xl), yl, yh, rl, u, w, fs, fe, fm, Vi.DigV(xl), {==},
  set.xh(P, o, m, Ma.Or1(Ma.V(Ma.XHi())),
    Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
        Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)))),
    Vi.DigV(xl), Vi.Field(xl), yl, yh, rl, u, w, fs, fe, fm, Vi.DigE(xl), {==},
  Rr.length.xl(P, o, m,
    Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
        Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))),
    Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, u, w, fs, fe, fm,
  set.u(P, o, m, Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
    Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
      Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)),
    Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, Le.Len(Vi.DigV(xl)), w, fs, fe, fm, Shift24(xl), {==},
  set.xl(P, o, m, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
    Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c),
    Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm, AllV(xl),
    R.bin(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)),
      St.V(o, Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm), m,
      Vi.DigV(xl), U32.and(Shift24(xl), 31), AllV(xl), {==}, {==}, Wo.shl(Vi.DigV(xl), Shift24(xl))),
  set.xh(P, o, m, Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c,
    AllV(xl), Vi.DigE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm, AllE(xl), {==},
  next))))))))

def digits.all.y(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, AllV(yl), AllE(yl), rl, Shift24(yl), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.YL(), Ma.YHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.YHi(), Ma.And(Ma.Shr(Ma.V(Ma.YL()), 23), Ma.K(255)),
      Ma.Let(Ma.YL(), Ma.Join(Ma.And(Ma.V(Ma.YL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
        Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())),
          Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
            Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
              Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c))))))),
    Ma.Digits.all(Ma.YL(), Ma.YHi(), c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.yh(P, o, m, Ma.And(Ma.Shr(Ma.V(Ma.YL()), 23), Ma.K(255)),
    Ma.Let(Ma.YL(), Ma.Join(Ma.And(Ma.V(Ma.YL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
      Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())),
        Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
          Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
            Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c)))))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, Vi.Field(yl), {==},
  set.yl(P, o, m, Ma.Join(Ma.And(Ma.V(Ma.YL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
    Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())),
      Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
        Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
          Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c))))),
    xl, xh, yl, Vi.Field(yl), rl, u, w, fs, fe, fm, Vi.DigV(yl), {==},
  set.yh(P, o, m, Ma.Or1(Ma.V(Ma.YHi())),
    Ma.Length(Ma.YL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
        Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c)))),
    xl, xh, Vi.DigV(yl), Vi.Field(yl), rl, u, w, fs, fe, fm, Vi.DigE(yl), {==},
  Rr.length.yl(P, o, m,
    Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
        Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c))),
    xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, u, w, fs, fe, fm,
  set.u(P, o, m, Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
    Ma.Let(Ma.YL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
      Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c)),
    xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, Le.Len(Vi.DigV(yl)), w, fs, fe, fm, Shift24(yl), {==},
  set.yl(P, o, m, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.V(Ma.U())),
    Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c),
    xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, Shift24(yl), w, fs, fe, fm, AllV(yl),
    R.bin(Sh.Bin.shl{}, Ma.V(Ma.YL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)),
      St.V(o, xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, Shift24(yl), w, fs, fe, fm), m,
      Vi.DigV(yl), U32.and(Shift24(yl), 31), AllV(yl), {==}, {==}, Wo.shl(Vi.DigV(yl), Shift24(yl))),
  set.yh(P, o, m, Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), c,
    xl, xh, AllV(yl), Vi.DigE(yl), rl, Shift24(yl), w, fs, fe, fm, AllE(yl), {==},
  next))))))))

def digits.mul(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(St.At(o, m, xl, xh, yl, yh, rl, Mul.u(xl, yl), Mul.w(xl, yl), fs, Mul.e(xh, yh), Mul.m(xl, yl)))) ->
  P(R.Run(Ma.Digits.mul(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.U(), Ma.Mul(Ma.X(), Ma.And(Ma.Y(), Ma.K(255))),
      Ma.Let(Ma.W(), Ma.Add(Ma.Shr(Ma.V(Ma.U()), 8), Ma.Mul(Ma.X(), Ma.And(Ma.Shr(Ma.Y(), 8), Ma.K(255)))),
        Ma.Let(Ma.FM(), Ma.Join(Ma.Add(Ma.Shr(Ma.V(Ma.W()), 8), Ma.Mul(Ma.X(), Ma.Shr(Ma.Y(), 16))), Ma.Ne(Ma.And(Ma.Join(Ma.V(Ma.U()), Ma.V(Ma.W())), Ma.K(255)), Ma.K(0))),
          Ma.Let(Ma.FE(), Ma.Sub(Ma.Add(Ma.XH(), Ma.YH()), Ma.K(126)), Ma.End())))),
    Ma.Digits.mul(), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.u(P, o, m, Ma.Mul(Ma.X(), Ma.And(Ma.Y(), Ma.K(255))),
    Ma.Let(Ma.W(), Ma.Add(Ma.Shr(Ma.V(Ma.U()), 8), Ma.Mul(Ma.X(), Ma.And(Ma.Shr(Ma.Y(), 8), Ma.K(255)))),
      Ma.Let(Ma.FM(), Ma.Join(Ma.Add(Ma.Shr(Ma.V(Ma.W()), 8), Ma.Mul(Ma.X(), Ma.Shr(Ma.Y(), 16))), Ma.Ne(Ma.And(Ma.Join(Ma.V(Ma.U()), Ma.V(Ma.W())), Ma.K(255)), Ma.K(0))),
        Ma.Let(Ma.FE(), Ma.Sub(Ma.Add(Ma.XH(), Ma.YH()), Ma.K(126)), Ma.End()))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, Mul.u(xl, yl), {==},
  set.w(P, o, m, Ma.Add(Ma.Shr(Ma.V(Ma.U()), 8), Ma.Mul(Ma.X(), Ma.And(Ma.Shr(Ma.Y(), 8), Ma.K(255)))),
    Ma.Let(Ma.FM(), Ma.Join(Ma.Add(Ma.Shr(Ma.V(Ma.W()), 8), Ma.Mul(Ma.X(), Ma.Shr(Ma.Y(), 16))), Ma.Ne(Ma.And(Ma.Join(Ma.V(Ma.U()), Ma.V(Ma.W())), Ma.K(255)), Ma.K(0))),
      Ma.Let(Ma.FE(), Ma.Sub(Ma.Add(Ma.XH(), Ma.YH()), Ma.K(126)), Ma.End())),
    xl, xh, yl, yh, rl, Mul.u(xl, yl), w, fs, fe, fm, Mul.w(xl, yl), {==},
  set.fm(P, o, m, Ma.Join(Ma.Add(Ma.Shr(Ma.V(Ma.W()), 8), Ma.Mul(Ma.X(), Ma.Shr(Ma.Y(), 16))), Ma.Ne(Ma.And(Ma.Join(Ma.V(Ma.U()), Ma.V(Ma.W())), Ma.K(255)), Ma.K(0))),
    Ma.Let(Ma.FE(), Ma.Sub(Ma.Add(Ma.XH(), Ma.YH()), Ma.K(126)), Ma.End()),
    xl, xh, yl, yh, rl, Mul.u(xl, yl), Mul.w(xl, yl), fs, fe, fm, Mul.m(xl, yl), {==},
  set.fe(P, o, m, Ma.Sub(Ma.Add(Ma.XH(), Ma.YH()), Ma.K(126)), Ma.End(),
    xl, xh, yl, yh, rl, Mul.u(xl, yl), Mul.w(xl, yl), fs, fe, Mul.m(xl, yl), Mul.e(xh, yh), {==},
  next)))))

def mul.pick.eq(+xl: U32, +yl: U32, +ax: U32, +ay: U32, +sf: U32,
  hax: {Vi.Abs(xl) == ax : U32}, hay: {Vi.Abs(yl) == ay : U32}, hsf: {Sign.xor(xl, yl) == sf : U32}) ->
  {Bool.pick(U32, U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
      Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf))) == Mul(xl, yl) : U32}:
  %hsf : {Bool.pick(U32, U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(_, 1000, 1),
      Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(_, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), _))) == Mul(xl, yl) : U32}
  %hax : {Bool.pick(U32, U32.is_ne(Is.nan(_, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Is.inf(_, ay), 0), Ro.Round(Sign.xor(xl, yl), 1000, 1),
      Bool.pick(U32, U32.is_ne(Both.nz(_, ay), 0), Ro.Round(Sign.xor(xl, yl), Mul.e(AllE(_), AllE(ay)), Mul.m(AllV(_), AllV(ay))), Sign.xor(xl, yl)))) == Mul(xl, yl) : U32}
  %hay : {Bool.pick(U32, U32.is_ne(Is.nan(Vi.Abs(xl), _), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Is.inf(Vi.Abs(xl), _), 0), Ro.Round(Sign.xor(xl, yl), 1000, 1),
      Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(xl), _), 0), Ro.Round(Sign.xor(xl, yl), Mul.e(AllE(Vi.Abs(xl)), AllE(_)), Mul.m(AllV(Vi.Abs(xl)), AllV(_))), Sign.xor(xl, yl)))) == Mul(xl, yl) : U32}
  {==}

def run.nz.yes.of(+o: St.Frame, +m: Mm.Buffers,
  +xv: U32, +xe: U32, +yv: U32, +ye: U32, +rl: U32, +u: U32, +w: U32, +sf: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 73 : U32},
  +e: {Ro.Round(sf, Mul.e(xe, ye), Mul.m(xv, yv)) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()},
    0, 0, St.V(o, xv, xe, yv, ye, rl, u, w, sf, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  R.if.no(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round(), 0, 0,
    St.V(o, xv, xe, yv, ye, rl, u, w, sf, fe, fm), m, 0,
    d.zero(o, m, xv, xe, yv, ye, rl, u, w, sf, fe, fm, hc), {==},
  digits.mul(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Then(e0, Ma.Float.round(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    xv, xe, yv, ye, rl, u, w, sf, fe, fm,
  St.after(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m, r,
    R.Run(Ma.Float.round(), 0, 0, St.V(o, xv, xe, yv, ye, rl, Mul.u(xv, yv), Mul.w(xv, yv), sf, Mul.e(xe, ye), Mul.m(xv, yv)), m),
    Rr.round(o, m, xv, xe, yv, ye, rl, Mul.u(xv, yv), Mul.w(xv, yv), sf, Mul.e(xe, ye), Mul.m(xv, yv), r, e),
    +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
      St.ends(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2, r, {==}))))

def run.nz.yes(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +sf: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 73 : U32},
  +e: {Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(C.nz.body(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  code.eq(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()})),
    C.nz.body(), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, {==},
  digits.all.x(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.Digits.all(Ma.YL(), Ma.YHi(), Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()}),
    ax, xh, ay, yh, rl, u, w, sf, fe, fm,
  digits.all.y(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()},
    AllV(ax), AllE(ax), ay, yh, rl, Shift24(ax), w, sf, fe, fm,
  run.nz.yes.of(o, m, AllV(ax), AllE(ax), AllV(ay), AllE(ay), rl, Shift24(ay), w, sf, fe, fm, r, hc, e))))

def run.nz(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +sf: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 73 : U32},
  +e: {Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Run(C.if.nz(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  code.eq(e0 => St.Ends(o, m, r, R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Sh.Code.if{Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.nz.body(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End()},
    C.if.nz(), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, {==},
  St.if.word(e0 => St.Ends(o, m, r, R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0)),
    Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), C.nz.body(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End(),
    St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, Both.nz(ax, ay), {==},
    +y2 =>
      run.nz.yes(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, r, hc,
        St.pick.yes(U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf, r, y2, e)),
    +y2 =>
      set.rl(e0 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
        Ma.V(Ma.FS()), Ma.End(), ax, xh, ay, yh, rl, u, w, sf, fe, fm, sf, {==},
        St.ends(o, m, ax, xh, ay, yh, sf, u, w, sf, fe, fm, r,
          St.pick.no(U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf, r, y2, e)))))

def run.inf.or(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +sf: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 73 : U32},
  +e: {Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
    Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf)) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(C.if.inf(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m), Ma.End(), 0, 0)):
  code.eq(e0 => St.Ends(o, m, r, R.Then(e0, Ma.End(), 0, 0)),
    Sh.Code.if{Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.if.nz(), Ma.End()},
    C.if.inf(), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, {==},
  St.if.word(e0 => St.Ends(o, m, r, R.Then(e0, Ma.End(), 0, 0)),
    Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), C.if.nz(), Ma.End(),
    St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, Is.inf(ax, ay), {==},
    +y1 =>
      run.inf(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
        ax, xh, ay, yh, rl, u, w, sf, fe, fm,
        St.after(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m, r,
          R.Run(Ma.Float.round(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, 1000, 1), m),
          Rr.round(o, m, ax, xh, ay, yh, rl, u, w, sf, 1000, 1, r,
            St.pick.yes(U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
              Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf), r, y1, e)),
          +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
            St.ends(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2, r, {==}))),
    +y1 =>
      run.nz(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, r, hc,
        St.pick.no(U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
          Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf), r, y1, e))))

def run.nan.or(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +xh: U32, +ay: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +sf: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 73 : U32},
  +e: {Bool.pick(U32, U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
    Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
      Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf))) == r : U32}) ->
  St.Ends(o, m, r, R.Run(C.if.nan(), 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m)):
  code.eq(e0 => St.Ends(o, m, r, e0),
    Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))),
      Ma.Float.nan(), C.if.inf(), Ma.End()},
    C.if.nan(), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, {==},
  St.if.word(e0 => St.Ends(o, m, r, e0),
    Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))),
    Ma.Float.nan(), C.if.inf(), Ma.End(),
    St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, Is.nan(ax, ay), {==},
    +y0 =>
      run.nan(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
        ax, xh, ay, yh, rl, u, w, sf, fe, fm,
        St.ends(o, m, ax, xh, ay, yh, 2143289344, u, w, sf, fe, fm, r,
          St.pick.yes(U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
            Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
              Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf)), r, y0, e))),
    +y0 =>
      run.inf.or(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, r, hc,
        St.pick.no(U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
          Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
            Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf)), r, y0, e))))

def run.times.prep(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +ax: U32, +ay: U32, +sf: U32,
  hax: {Vi.Abs(xl) == ax : U32}, hay: {Vi.Abs(yl) == ay : U32}, hsf: {Sign.xor(xl, yl) == sf : U32},
  +hc: {St.Frame.code(o) == 73 : U32},
  next: P(R.Run(c, 0, 0, St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m))) ->
  P(R.Run(
    Ma.Let(Ma.FS(), Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()),
    Ma.Let(Ma.XL(), Ma.Abs(Ma.X()),
    Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c)))),
    0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  set.fs(P, o, m, Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()),
    Ma.Let(Ma.XL(), Ma.Abs(Ma.X()), Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, sf, R.some(Sign.xor(xl, yl), sf, hsf),
  set.xl(P, o, m, Ma.Abs(Ma.X()),
    Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()), Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c)),
    xl, xh, yl, yh, rl, u, w, sf, fe, fm, ax, R.some(Vi.Abs(xl), ax, hax),
  set.yl(P, o, m, Ma.Abs(Ma.Y()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), c),
    ax, xh, yl, yh, rl, u, w, sf, fe, fm, ay, R.some(Vi.Abs(yl), ay, hay),
  set.yl(P, o, m, Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())),
    c, ax, xh, ay, yh, rl, u, w, sf, fe, fm, ay,
    R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y()),
      St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, 2139095040, ay,
      R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0)), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, Me.Bit(U32.is_eq(ay, 0)), 0,
        d.zero(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, hc), {==}, R.some(U32.and(0, Me.Bit(U32.is_eq(ay, 0))), 0, zero.and(Me.Bit(U32.is_eq(ay, 0))))),
      {==},
      R.pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y(),
        St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, 0, ay,
        R.bin(Sh.Bin.and{}, Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf()), St.V(o, ax, xh, ay, yh, rl, u, w, sf, fe, fm), m, 0, Me.Bit(U32.is_eq(ay, 2139095040)), 0,
          d.zero(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, hc), {==}, R.some(U32.and(0, Me.Bit(U32.is_eq(ay, 2139095040))), 0, zero.and(Me.Bit(U32.is_eq(ay, 2139095040))))),
        {==}, {==})),
  next))))

def run.of(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +ax: U32, +ay: U32, +sf: U32, +r: U32,
  +hax: {Vi.Abs(xl) == ax : U32}, +hay: {Vi.Abs(yl) == ay : U32}, +hsf: {Sign.xor(xl, yl) == sf : U32},
  +hc: {St.Frame.code(o) == 73 : U32}, +e: {Mul(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(e0 => St.Ends(o, m, r, e0),
    Ma.Let(Ma.FS(), Ma.And(Ma.Xor(Ma.X(), Ma.Y()), Ma.Sign()),
    Ma.Let(Ma.XL(), Ma.Abs(Ma.X()),
    Ma.Let(Ma.YL(), Ma.Abs(Ma.Y()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.Inf(),
      Ma.Pick(Ma.And(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.K(0), Ma.Y())), C.if.nan())))),
    Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  run.times.prep(e0 => St.Ends(o, m, r, e0), o, m, C.if.nan(), xl, xh, yl, yh, rl, u, w, fs, fe, fm, ax, ay, sf, hax, hay, hsf, hc,
    run.nan.or(o, m, ax, xh, ay, yh, rl, u, w, sf, fe, fm, r, hc,
      Equal.trans(U32,
        Bool.pick(U32, U32.is_ne(Is.nan(ax, ay), 0), 2143289344,
          Bool.pick(U32, U32.is_ne(Is.inf(ax, ay), 0), Ro.Round(sf, 1000, 1),
            Bool.pick(U32, U32.is_ne(Both.nz(ax, ay), 0), Ro.Round(sf, Mul.e(AllE(ax), AllE(ay)), Mul.m(AllV(ax), AllV(ay))), sf))),
        Mul(xl, yl), r, mul.pick.eq(xl, yl, ax, ay, sf, hax, hay, hsf), e))))

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +hc: {St.Frame.code(o) == 73 : U32}, +e: {Mul(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.of(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, Vi.Abs(xl), Vi.Abs(yl), Sign.xor(xl, yl), r, {==}, {==}, {==}, hc, e)

# Bit, Word and U32 helpers
# -------------------------

def xor.sign.go(n: Nat, a: Word(n), b: Word(n), +sa: Bool, +sb: Bool) ->
  {Word.and(Nat.add(n, 1n), Word.xor(Nat.add(n, 1n), Sd.Word.cat(n, 1n, a, WCon{sa, WNil{}}), Sd.Word.cat(n, 1n, b, WCon{sb, WNil{}})), Sd.Word.cat(n, 1n, Word.zero(n), WCon{True{}, WNil{}})) == Sd.Word.cat(n, 1n, Word.zero(n), WCon{Bool.xor(sa, sb), WNil{}}) : Word(Nat.add(n, 1n))}:
  match n a b:
    case 0n WNil{} WNil{}:
      W.con2.eq(0n, Bool.and(Bool.xor(sa, sb), True{}), Bool.xor(sa, sb), WNil{}, WNil{}, K.and.t(Bool.xor(sa, sb)), {==})
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      W.con2.eq(Nat.add(p, 1n), Bool.and(Bool.xor(x, y), False{}), False{},
        Word.and(Nat.add(p, 1n), Word.xor(Nat.add(p, 1n), Sd.Word.cat(p, 1n, t, WCon{sa, WNil{}}), Sd.Word.cat(p, 1n, u, WCon{sb, WNil{}})), Sd.Word.cat(p, 1n, Word.zero(p), WCon{True{}, WNil{}})),
        Sd.Word.cat(p, 1n, Word.zero(p), WCon{Bool.xor(sa, sb), WNil{}}),
        K.and.f(Bool.xor(x, y)), xor.sign.go(p, t, u, sa, sb))

def xor.sign(+a: Word(31n), +b: Word(31n), +sa: Bool, +sb: Bool) ->
  {Sign.xor(U32{Sd.Word.cat(31n, 1n, a, WCon{sa, WNil{}})}, U32{Sd.Word.cat(31n, 1n, b, WCon{sb, WNil{}})}) == Ro.Sign(Bool.xor(sa, sb)) : U32}:
  Equal.cong(Word(32n), U32, v => U32{v},
    Word.and(32n, Word.xor(32n, Sd.Word.cat(31n, 1n, a, WCon{sa, WNil{}}), Sd.Word.cat(31n, 1n, b, WCon{sb, WNil{}})), Sd.Word.cat(31n, 1n, Word.zero(31n), WCon{True{}, WNil{}})),
    Sd.Word.cat(31n, 1n, Word.zero(31n), WCon{Bool.xor(sa, sb), WNil{}}),
    xor.sign.go(31n, a, b, sa, sb))

def inf.cat(s: Bool) -> {U32{Fi.Inf(s)} == U32{Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n)), WCon{s, WNil{}})} : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def fin.tf(c: Cmp) -> {Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) == False{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def or.one.l(b: U32) -> {U32.is_ne(U32.or(1, b), 0) == True{} : Bool}:
  match b:
    case U32{WCon{_, +t}}:
      Equal.cong(Bool, Bool, x => Bool.not(x), Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(31n, Word.or(31n, Word.zero(31n), t), Word.zero(31n)))), False{},
        fin.tf(Word.cmp(31n, Word.or(31n, Word.zero(31n), t), Word.zero(31n))))

def or.one.r(a: U32) -> {U32.is_ne(U32.or(a, 1), 0) == True{} : Bool}:
  match a:
    case U32{WCon{+x, +t}}:
      %Equal.sym(Bool, Bool.or(x, True{}), True{}, K.or.t(x)) : {Bool.not(Cmp.is_eq(Word.cmp.fin(_, False{}, Word.cmp(31n, Word.or(31n, t, Word.zero(31n)), Word.zero(31n))))) == True{} : Bool}
      Equal.cong(Bool, Bool, z => Bool.not(z), Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(31n, Word.or(31n, t, Word.zero(31n)), Word.zero(31n)))), False{},
        fin.tf(Word.cmp(31n, Word.or(31n, t, Word.zero(31n)), Word.zero(31n))))

def or.mid.one(a: U32, c: U32) -> {U32.is_ne(U32.or(a, U32.or(1, c)), 0) == True{} : Bool}:
  match a c:
    case U32{WCon{+x, +t}} U32{WCon{_, +u}}:
      %Equal.sym(Bool, Bool.or(x, True{}), True{}, K.or.t(x)) : {Bool.not(Cmp.is_eq(Word.cmp.fin(_, False{}, Word.cmp(31n, Word.or(31n, t, Word.or(31n, Word.zero(31n), u)), Word.zero(31n))))) == True{} : Bool}
      Equal.cong(Bool, Bool, z => Bool.not(z), Cmp.is_eq(Word.cmp.fin(True{}, False{}, Word.cmp(31n, Word.or(31n, t, Word.or(31n, Word.zero(31n), u)), Word.zero(31n)))), False{},
        fin.tf(Word.cmp(31n, Word.or(31n, t, Word.or(31n, Word.zero(31n), u)), Word.zero(31n))))

def nat.cmp.gt.lt(a: Nat, b: Nat, h: {Nat.cmp(a, b) == GT{} : Cmp}) -> {Nat.cmp(b, a) == LT{} : Cmp}:
  match a b:
    case 0n 0n:
      K.ff({EQ{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), EQ{}, GT{}, h))
    case 0n 1n+_:
      K.ff({GT{} == LT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), LT{}, GT{}, h))
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.cmp.gt.lt(p, q, h)

def nat.cmp.lt.gt(a: Nat, b: Nat, h: {Nat.cmp(a, b) == LT{} : Cmp}) -> {Nat.cmp(b, a) == GT{} : Cmp}:
  match a b:
    case 0n 0n:
      K.ff({EQ{} == GT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), EQ{}, LT{}, h))
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      K.ff({LT{} == GT{} : Cmp}, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), GT{}, LT{}, h))
    case 1n+p 1n+q:
      nat.cmp.lt.gt(p, q, h)

def u32.gt.lt(a: U32, b: U32, h: {U32.cmp(a, b) == GT{} : Cmp}) -> {U32.is_lt(b, a) == True{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, y, x), Nat.cmp(N.to(32n, y), N.to(32n, x)), Q.cmp.to(32n, y, x)) : {Cmp.is_lt(_) == True{} : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(N.to(32n, y), N.to(32n, x)), LT{},
        nat.cmp.gt.lt(N.to(32n, x), N.to(32n, y), Equal.trans(Cmp, Nat.cmp(N.to(32n, x), N.to(32n, y)), Word.cmp(32n, x, y), GT{}, Equal.sym(Cmp, Word.cmp(32n, x, y), Nat.cmp(N.to(32n, x), N.to(32n, y)), Q.cmp.to(32n, x, y)), h)))

def u32.lt.nlt(a: U32, b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.is_lt(b, a) == False{} : Bool}:
  match a b:
    case U32{+x} U32{+y}:
      %Equal.sym(Cmp, Word.cmp(32n, y, x), Nat.cmp(N.to(32n, y), N.to(32n, x)), Q.cmp.to(32n, y, x)) : {Cmp.is_lt(_) == False{} : Bool}
      Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Nat.cmp(N.to(32n, y), N.to(32n, x)), GT{},
        nat.cmp.lt.gt(N.to(32n, x), N.to(32n, y), Equal.trans(Cmp, Nat.cmp(N.to(32n, x), N.to(32n, y)), Word.cmp(32n, x, y), LT{}, Equal.sym(Cmp, Word.cmp(32n, x, y), Nat.cmp(N.to(32n, x), N.to(32n, y)), Q.cmp.to(32n, x, y)), h)))

def u32.lt.ne(+a: U32, +b: U32, h: {U32.cmp(a, b) == LT{} : Cmp}) -> {U32.is_eq(a, b) == False{} : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(a, b), LT{}, h)

def bool.and.comm(a: Bool, b: Bool) -> {Bool.and(a, b) == Bool.and(b, a) : Bool}:
  match a b:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def bool.and.or(a: Bool, b: Bool, c: Bool) -> {Bool.and(Bool.or(a, b), c) == Bool.or(Bool.and(a, c), Bool.and(b, c)) : Bool}:
  match a b c:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def word.and.or(n: Nat, a: Word(n), b: Word(n), m: Word(n)) -> {Word.and(n, Word.or(n, a, b), m) == Word.or(n, Word.and(n, a, m), Word.and(n, b, m)) : Word(n)}:
  match n a b m:
    case 0n WNil{} WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u} WCon{+z, +v}:
      W.con2.eq(p, Bool.and(Bool.or(x, y), z), Bool.or(Bool.and(x, z), Bool.and(y, z)),
        Word.and(p, Word.or(p, t, u), v), Word.or(p, Word.and(p, t, v), Word.and(p, u, v)),
        bool.and.or(x, y, z), word.and.or(p, t, u, v))

def u32.and.or(a: U32, b: U32, m: U32) -> {U32.and(U32.or(a, b), m) == U32.or(U32.and(a, m), U32.and(b, m)) : U32}:
  match a b m:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, v => U32{v}, Word.and(32n, Word.or(32n, x, y), z), Word.or(32n, Word.and(32n, x, z), Word.and(32n, y, z)), word.and.or(32n, x, y, z))

def is_zero.con(+p: Nat, b: Bool, +t: Word(p)) -> {Sd.Word.is_zero(1n+p, WCon{b, t}) == Bool.and(Bool.not(b), Sd.Word.is_zero(p, t)) : Bool}:
  match b:
    case True{}:
      fin.tf(Word.cmp(p, t, Word.zero(p)))
    case False{}:
      Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), Word.cmp.fin(False{}, False{}, Word.cmp(p, t, Word.zero(p))), Word.cmp(p, t, Word.zero(p)), Q.fin.same(False{}, Word.cmp(p, t, Word.zero(p))))

def bool.zero.or(x: Bool, y: Bool, a: Bool, b: Bool) ->
  {Bool.and(Bool.not(Bool.or(x, y)), Bool.and(a, b)) == Bool.and(Bool.and(Bool.not(x), a), Bool.and(Bool.not(y), b)) : Bool}:
  match x y:
    case False{} False{}:
      {==}
    case False{} True{}:
      Equal.sym(Bool, Bool.and(a, False{}), False{}, K.and.f(a))
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def is_zero.or(n: Nat, a: Word(n), b: Word(n)) -> {Sd.Word.is_zero(n, Word.or(n, a, b)) == Bool.and(Sd.Word.is_zero(n, a), Sd.Word.is_zero(n, b)) : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, WCon{Bool.or(x, y), Word.or(p, t, u)}), Bool.and(Bool.not(Bool.or(x, y)), Sd.Word.is_zero(p, Word.or(p, t, u))), is_zero.con(p, Bool.or(x, y), Word.or(p, t, u))) :
        {_ == Bool.and(Sd.Word.is_zero(1n+p, WCon{x, t}), Sd.Word.is_zero(1n+p, WCon{y, u})) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, WCon{x, t}), Bool.and(Bool.not(x), Sd.Word.is_zero(p, t)), is_zero.con(p, x, t)) :
        {Bool.and(Bool.not(Bool.or(x, y)), Sd.Word.is_zero(p, Word.or(p, t, u))) == Bool.and(_, Sd.Word.is_zero(1n+p, WCon{y, u})) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(1n+p, WCon{y, u}), Bool.and(Bool.not(y), Sd.Word.is_zero(p, u)), is_zero.con(p, y, u)) :
        {Bool.and(Bool.not(Bool.or(x, y)), Sd.Word.is_zero(p, Word.or(p, t, u))) == Bool.and(Bool.and(Bool.not(x), Sd.Word.is_zero(p, t)), _) : Bool}
      %Equal.sym(Bool, Sd.Word.is_zero(p, Word.or(p, t, u)), Bool.and(Sd.Word.is_zero(p, t), Sd.Word.is_zero(p, u)), is_zero.or(p, t, u)) :
        {Bool.and(Bool.not(Bool.or(x, y)), _) == Bool.and(Bool.and(Bool.not(x), Sd.Word.is_zero(p, t)), Bool.and(Bool.not(y), Sd.Word.is_zero(p, u))) : Bool}
      bool.zero.or(x, y, Sd.Word.is_zero(p, t), Sd.Word.is_zero(p, u))

def u32.or.zero(+a: Nat, +b: Nat, +ha: Nu.Fits(a), +hb: Nu.Fits(b)) ->
  {U32.is_eq(U32.or(Gr.U(a), Gr.U(b)), 0) == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}:
  %Equal.sym(Bool, Sd.Word.is_zero(32n, Word.or(32n, N.from(32n, a), N.from(32n, b))), Bool.and(Sd.Word.is_zero(32n, N.from(32n, a)), Sd.Word.is_zero(32n, N.from(32n, b))), is_zero.or(32n, N.from(32n, a), N.from(32n, b))) :
    {_ == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}
  %Equal.sym(Bool, Sd.Word.is_zero(32n, N.from(32n, a)), Nat.is_eq(a, 0n), Cl.zero.nat(32n, a, ha)) : {Bool.and(_, Sd.Word.is_zero(32n, N.from(32n, b))) == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}
  Equal.cong(Bool, Bool, z => Bool.and(Nat.is_eq(a, 0n), z), Sd.Word.is_zero(32n, N.from(32n, b)), Nat.is_eq(b, 0n), Cl.zero.nat(32n, b, hb))

# Nat arithmetic and 8-bit decomposition
# --------------------------------------

def mul.zero.r(a: Nat) -> Dg.Eq(Nat.mul(a, 0n), 0n):
  match a:
    case 0n:
      {==}
    case 1n+p:
      mul.zero.r(p)

def mul.succ.r(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, 1n+b), Nat.add(a, Nat.mul(a, b))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mul.succ.r(p, b)) : Dg.Eq(1n+Nat.add(b, _), 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))))
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))), K.add.swap(p, b, Nat.mul(p, b)))

def mul.comm(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, b), Nat.mul(b, a)):
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, mul.zero.r(b))
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), mul.succ.r(b, p)) : Dg.Eq(Nat.add(b, Nat.mul(p, b)), _)
      Equal.cong(Nat, Nat, x => Nat.add(b, x), Nat.mul(p, b), Nat.mul(b, p), mul.comm(p, b))

def mul.add.r(+x: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(x, Nat.add(a, b)), Nat.add(Nat.mul(x, a), Nat.mul(x, b))):
  %Equal.sym(Nat, Nat.mul(x, Nat.add(a, b)), Nat.mul(Nat.add(a, b), x), mul.comm(x, Nat.add(a, b))) : Dg.Eq(_, Nat.add(Nat.mul(x, a), Nat.mul(x, b)))
  %Equal.sym(Nat, Nat.mul(Nat.add(a, b), x), Nat.add(Nat.mul(a, x), Nat.mul(b, x)), Li.mul.add(a, b, x)) : Dg.Eq(_, Nat.add(Nat.mul(x, a), Nat.mul(x, b)))
  %Equal.sym(Nat, Nat.mul(a, x), Nat.mul(x, a), mul.comm(a, x)) : Dg.Eq(Nat.add(_, Nat.mul(b, x)), Nat.add(Nat.mul(x, a), Nat.mul(x, b)))
  Equal.cong(Nat, Nat, n => Nat.add(Nat.mul(x, a), n), Nat.mul(b, x), Nat.mul(x, b), mul.comm(b, x))

def mul.times2.l(k: Nat, +x: Nat, +y: Nat) -> Dg.Eq(Nat.mul(Q.times2(k, x), y), Q.times2(k, Nat.mul(x, y))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Q.times2(p, Nat.double(x)), y), Q.times2(p, Nat.mul(Nat.double(x), y)), mul.times2.l(p, Nat.double(x), y)) : Dg.Eq(_, Q.times2(p, Nat.double(Nat.mul(x, y))))
      Equal.cong(Nat, Nat, n => Q.times2(p, n), Nat.mul(Nat.double(x), y), Nat.double(Nat.mul(x, y)), Su.mul.even(x, y))

def mul.times2.r(k: Nat, +x: Nat, +y: Nat) -> Dg.Eq(Nat.mul(x, Q.times2(k, y)), Q.times2(k, Nat.mul(x, y))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(x, Q.times2(p, Nat.double(y))), Q.times2(p, Nat.mul(x, Nat.double(y))), mul.times2.r(p, x, Nat.double(y))) : Dg.Eq(_, Q.times2(p, Nat.double(Nat.mul(x, y))))
      Equal.cong(Nat, Nat, n => Q.times2(p, n), Nat.mul(x, Nat.double(y)), Nat.double(Nat.mul(x, y)), D.mul.double(x, y))

def mul.times2.both(+dx: Nat, +dy: Nat, +gx: Nat, +gy: Nat) -> Dg.Eq(Nat.mul(Q.times2(dx, gx), Q.times2(dy, gy)), Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy))):
  %Equal.sym(Nat, Nat.mul(Q.times2(dx, gx), Q.times2(dy, gy)), Q.times2(dx, Nat.mul(gx, Q.times2(dy, gy))), mul.times2.l(dx, gx, Q.times2(dy, gy))) : Dg.Eq(_, Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy)))
  %Equal.sym(Nat, Nat.mul(gx, Q.times2(dy, gy)), Q.times2(dy, Nat.mul(gx, gy)), mul.times2.r(dy, gx, gy)) : Dg.Eq(Q.times2(dx, _), Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy)))
  %Dg.times2.add(dy, dx, Nat.mul(gx, gy)) : Dg.Eq(_, Q.times2(Nat.add(dx, dy), Nat.mul(gx, gy)))
  Equal.cong(Nat, Nat, k => Q.times2(k, Nat.mul(gx, gy)), Nat.add(dy, dx), Nat.add(dx, dy), K.add.comm(dy, dx))

def mul.nonzero(x: Nat, y: Nat, hx: {Nat.is_eq(x, 0n) == False{} : Bool}, hy: {Nat.is_eq(y, 0n) == False{} : Bool}) -> {Nat.is_eq(Nat.mul(x, y), 0n) == False{} : Bool}:
  match x y:
    case 0n _:
      K.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, hx)
    case 1n+_ 0n:
      K.ft({Nat.is_eq(Nat.mul(x, 0n), 0n) == False{} : Bool}, hy)
    case 1n+_ 1n+_:
      {==}

def mul.mono.l(x: Nat, y: Nat, +b: Nat, h: Li.Le(x, y)) -> Li.Le(Nat.mul(x, b), Nat.mul(y, b)):
  match x y:
    case 0n +y0:
      K.le.of_zero(Nat.mul(y0, b))
    case 1n+_ 0n:
      K.ff(Li.Le(Nat.mul(x, b), 0n), h)
    case 1n++p 1n++q:
      K.le.mono(b, Nat.mul(p, b), Nat.mul(q, b), mul.mono.l(p, q, b, h))

def le.double.bit(o: Bool, +m: Nat) -> Li.Le(Nat.double(m), Q.bit(o, m)):
  match o:
    case False{}:
      K.le.refl(Nat.double(m))
    case True{}:
      K.le.succ(Nat.double(m), Nat.double(m), K.le.refl(Nat.double(m)))

def le.double.half(+a: Nat) -> Li.Le(Nat.double(Q.half(a)), a):
  %Q.halves(a) : Li.Le(Nat.double(Q.half(a)), _)
  le.double.bit(Q.odd(a), Q.half(a))

def half.mul.l(+a: Nat, +b: Nat) -> Li.Le(Nat.mul(Q.half(a), b), Q.half(Nat.mul(a, b))):
  %Dg.half.double(Nat.mul(Q.half(a), b)) : Li.Le(_, Q.half(Nat.mul(a, b)))
  Dg.half.mono(Nat.double(Nat.mul(Q.half(a), b)), Nat.mul(a, b),
    (%Su.mul.even(Q.half(a), b) : Li.Le(_, Nat.mul(a, b));
     mul.mono.l(Nat.double(Q.half(a)), a, b, le.double.half(a))))

def halved.mul.l(u: Nat, +a: Nat, +b: Nat) -> Li.Le(Nat.mul(Q.halved(u, a), b), Q.halved(u, Nat.mul(a, b))):
  match u:
    case 0n:
      K.le.refl(Nat.mul(a, b))
    case 1n++p:
      K.le.trans(Nat.mul(Q.halved(p, Q.half(a)), b), Q.halved(p, Nat.mul(Q.half(a), b)), Q.halved(p, Q.half(Nat.mul(a, b))),
        halved.mul.l(p, Q.half(a), b), Dg.halved.mono(p, Nat.mul(Q.half(a), b), Q.half(Nat.mul(a, b)), half.mul.l(a, b)))

def halved.mul(+u: Nat, +v: Nat, +a: Nat, +b: Nat) -> Li.Le(Nat.mul(Q.halved(u, a), Q.halved(v, b)), Q.halved(Nat.add(u, v), Nat.mul(a, b))):
  %Equal.sym(Nat, Q.halved(Nat.add(u, v), Nat.mul(a, b)), Q.halved(v, Q.halved(u, Nat.mul(a, b))), Dg.halved.add(u, v, Nat.mul(a, b))) : Li.Le(Nat.mul(Q.halved(u, a), Q.halved(v, b)), _)
  K.le.trans(Nat.mul(Q.halved(u, a), Q.halved(v, b)), Q.halved(v, Nat.mul(Q.halved(u, a), b)), Q.halved(v, Q.halved(u, Nat.mul(a, b))),
    (%Equal.sym(Nat, Nat.mul(Q.halved(u, a), Q.halved(v, b)), Nat.mul(Q.halved(v, b), Q.halved(u, a)), mul.comm(Q.halved(u, a), Q.halved(v, b))) : Li.Le(_, Q.halved(v, Nat.mul(Q.halved(u, a), b)));
     %Equal.sym(Nat, Nat.mul(Q.halved(u, a), b), Nat.mul(b, Q.halved(u, a)), mul.comm(Q.halved(u, a), b)) : Li.Le(Nat.mul(Q.halved(v, b), Q.halved(u, a)), Q.halved(v, _));
     halved.mul.l(v, b, Q.halved(u, a))),
    Dg.halved.mono(v, Nat.mul(Q.halved(u, a), b), Q.halved(u, Nat.mul(a, b)), halved.mul.l(u, a, b)))

def top.le.if(c: Bool, +p: Nat, +n: Nat, +q: Nat, +top: Dg.Top(p, n), +h: Li.Le(1n, Q.halved(q, n)), +e: {Nat.is_lt(p, q) == c : Bool}) -> Li.Le(q, p):
  match c:
    case False{}:
      K.lt.not(p, q, e)
    case True{}:
      +d = Nat.sub(q, 1n+p)
      +eq = {K.le.sub(1n+p, q, K.lt.le(p, q, e)) : Dg.Eq(Nat.add(1n+p, d), q)}
      +z = {(%eq : Dg.Eq(Q.halved(_, n), 0n);
             %K.add.succ(p, d) : Dg.Eq(Q.halved(_, n), 0n);
             %Equal.sym(Nat, Q.halved(Nat.add(p, 1n+d), n), Q.halved(1n+d, Q.halved(p, n)), Dg.halved.add(p, 1n+d, n)) : Dg.Eq(_, 0n);
             %Equal.sym(Nat, Q.halved(p, n), 1n, top) : Dg.Eq(Q.halved(1n+d, _), 0n);
             Dg.halved.zero(d)) : Dg.Eq(Q.halved(q, n), 0n)}
      K.ff(Li.Le(q, p), (%z : Li.Le(1n, _); h))

def top.mul.ge(+a: Nat, +b: Nat, +p: Nat, +ha: Dg.Top(23n, a), +hb: Dg.Top(23n, b), +hp: Dg.Top(p, Nat.mul(a, b))) -> Li.Le(46n, p):
  +h1 = {(%ha : Li.Le(Nat.mul(_, 1n), Q.halved(46n, Nat.mul(a, b)));
          %hb : Li.Le(Nat.mul(Q.halved(23n, a), _), Q.halved(46n, Nat.mul(a, b)));
          halved.mul(23n, 23n, a, b)) : Li.Le(1n, Q.halved(46n, Nat.mul(a, b)))}
  top.le.if(Nat.is_lt(p, 46n), p, Nat.mul(a, b), 46n, hp, h1, {==})

# Decomposition mod 2^k
# -------------------

def Rem(+k: Nat, +n: Nat) -> Nat:
  N.to(k, N.from(k, n))

def rem.fits(+k: Nat, +n: Nat) -> Ne.Fits(k, Rem(k, n)):
  D.fits.to(k, N.from(k, n))

def add.double.bit(o: Bool, +a: Nat, +b: Nat) -> Dg.Eq(Nat.add(Nat.double(a), Q.bit(o, b)), Q.bit(o, Nat.add(a, b))):
  match o:
    case False{}:
      Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), D.double.add(a, b))
    case True{}:
      %Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(b)), 1n+Nat.add(Nat.double(a), Nat.double(b)), K.add.succ(Nat.double(a), Nat.double(b))) : Dg.Eq(_, 1n+Nat.double(Nat.add(a, b)))
      Equal.cong(Nat, Nat, x => 1n+x, Nat.add(Nat.double(a), Nat.double(b)), Nat.double(Nat.add(a, b)), Equal.sym(Nat, Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), D.double.add(a, b)))

def split(k: Nat, +n: Nat) -> Dg.Eq(Nat.add(Q.times2(k, Q.halved(k, n)), Rem(k, n)), n):
  match k:
    case 0n:
      K.add.zero(n)
    case 1n++p:
      %Q.times2.out(p, Q.halved(p, Q.half(n))) : Dg.Eq(Nat.add(_, Rem(1n+p, n)), n)
      %Equal.sym(Word(1n+p), N.from(1n+p, n), WCon{Q.odd(n), N.from(p, Q.half(n))}, Q.from.half(n, p)) : Dg.Eq(Nat.add(Nat.double(Q.times2(p, Q.halved(p, Q.half(n)))), N.to(1n+p, _)), n)
      %Equal.sym(Nat, N.to(1n+p, WCon{Q.odd(n), N.from(p, Q.half(n))}), Q.bit(Q.odd(n), Rem(p, Q.half(n))), Q.to.bit(p, Q.odd(n), N.from(p, Q.half(n)))) : Dg.Eq(Nat.add(Nat.double(Q.times2(p, Q.halved(p, Q.half(n)))), _), n)
      %Equal.sym(Nat, Nat.add(Nat.double(Q.times2(p, Q.halved(p, Q.half(n)))), Q.bit(Q.odd(n), Rem(p, Q.half(n)))), Q.bit(Q.odd(n), Nat.add(Q.times2(p, Q.halved(p, Q.half(n))), Rem(p, Q.half(n)))),
        add.double.bit(Q.odd(n), Q.times2(p, Q.halved(p, Q.half(n))), Rem(p, Q.half(n)))) : Dg.Eq(_, n)
      %Equal.sym(Nat, Nat.add(Q.times2(p, Q.halved(p, Q.half(n))), Rem(p, Q.half(n))), Q.half(n), split(p, Q.half(n))) : Dg.Eq(Q.bit(Q.odd(n), _), n)
      Q.halves(n)

def u32.mask8(+n: Nat) -> {U32.and(Gr.U(n), 255) == Gr.U(Rem(8n, n)) : U32}:
  %split(8n, n) : {U32.and(Gr.U(_), 255) == Gr.U(Rem(8n, n)) : U32}
  Equal.cong(Word(32n), U32, w => U32{w}, Word.and(32n, N.from(32n, Nat.add(Q.times2(8n, Q.halved(8n, n)), Rem(8n, n))), W.cat(8n, 24n, W.ones(8n), Word.zero(24n))), N.from(32n, Rem(8n, n)),
    Vi.mask(8n, 24n, Q.halved(8n, n), Rem(8n, n), rem.fits(8n, n)))

def u32.mul(+x: Nat, +y: Nat, +hx: Nu.Fits(x)) -> {U32.mul(Gr.U(x), Gr.U(y)) == Gr.U(Nat.mul(x, y)) : U32}:
  Equal.cong(Word(32n), U32, w => U32{w}, Word.mul(32n, N.from(32n, x), N.from(32n, y)), N.from(32n, Nat.mul(x, y)), Su.mul(32n, x, y, hx))

def eq.add.zero(a: Nat, b: Nat) -> {Nat.is_eq(Nat.add(a, b), 0n) == Bool.and(Nat.is_eq(a, 0n), Nat.is_eq(b, 0n)) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+_ 1n+_:
      {==}

def eq.double.zero(a: Nat) -> {Nat.is_eq(Nat.double(a), 0n) == Nat.is_eq(a, 0n) : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+_:
      {==}

def eq.times2.zero(k: Nat, +a: Nat) -> {Nat.is_eq(Q.times2(k, a), 0n) == Nat.is_eq(a, 0n) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      Equal.trans(Bool, Nat.is_eq(Q.times2(p, Nat.double(a)), 0n), Nat.is_eq(Nat.double(a), 0n), Nat.is_eq(a, 0n), eq.times2.zero(p, Nat.double(a)), eq.double.zero(a))

def eq.self.add(z: Nat, r: Nat) -> {Nat.is_eq(z, Nat.add(z, r)) == Nat.is_eq(r, 0n) : Bool}:
  match z:
    case 0n:
      Q.neq.sym(0n, r)
    case 1n+p:
      eq.self.add(p, r)

def lost.rem(+k: Nat, +n: Nat, +hi: Nat, +r: Nat, +hr: Ne.Fits(k, r), +e: Dg.Eq(Nat.add(Q.times2(k, hi), r), n)) -> {Dg.Lost(k, n) == Bool.not(Nat.is_eq(r, 0n)) : Bool}:
  +hh = {(%e : Dg.Eq(Q.halved(k, _), hi); Cl.upper(k, hi, r, hr)) : Dg.Eq(Q.halved(k, n), hi)}
  +nl = {(%Equal.sym(Nat, Nat.add(Q.times2(k, hi), r), n, e) : {Nat.is_eq(Q.times2(k, hi), _) == Bool.not(Dg.Lost(k, n)) : Bool};
          %hh : {Nat.is_eq(Q.times2(k, _), n) == Bool.not(Dg.Lost(k, n)) : Bool};
          Ro.lost(k, n)) : {Nat.is_eq(Q.times2(k, hi), Nat.add(Q.times2(k, hi), r)) == Bool.not(Dg.Lost(k, n)) : Bool}}
  +bl = {Equal.trans(Bool, Bool.not(Dg.Lost(k, n)), Nat.is_eq(Q.times2(k, hi), Nat.add(Q.times2(k, hi), r)), Nat.is_eq(r, 0n),
           Equal.sym(Bool, Nat.is_eq(Q.times2(k, hi), Nat.add(Q.times2(k, hi), r)), Bool.not(Dg.Lost(k, n)), nl), eq.self.add(Q.times2(k, hi), r)) :
         {Bool.not(Dg.Lost(k, n)) == Nat.is_eq(r, 0n) : Bool}}
  Equal.trans(Bool, Dg.Lost(k, n), Bool.not(Bool.not(Dg.Lost(k, n))), Bool.not(Nat.is_eq(r, 0n)),
    Equal.sym(Bool, Bool.not(Bool.not(Dg.Lost(k, n))), Dg.Lost(k, n), Su.not.not(Dg.Lost(k, n))),
    Equal.cong(Bool, Bool, x => Bool.not(x), Bool.not(Dg.Lost(k, n)), Nat.is_eq(r, 0n), bl))

# Correctness of Digits.mul on 24-bit inputs
# ------------------------------------------

def mul.m.eq(+a: Nat, +b: Nat, +fa: Ne.Fits(24n, a), +fb: Ne.Fits(24n, b)) ->
  {Mul.m(Gr.U(a), Gr.U(b)) == Gr.U(Dg.Lose(16n, Nat.mul(a, b))) : U32}:
  +fa32 = {N.fits.more(24n, 8n, a, fa) : Nu.Fits(a)}
  +fb32 = {N.fits.more(24n, 8n, b, fb) : Nu.Fits(b)}
  +b_hi = Q.halved(8n, b)
  +fb_hi = {Dg.halved.fits(8n, 16n, b, fb) : Ne.Fits(16n, b_hi)}
  +b0 = Rem(8n, b)
  +fb0 = {rem.fits(8n, b) : Ne.Fits(8n, b0)}
  +b1 = Rem(8n, b_hi)
  +fb1 = {rem.fits(8n, b_hi) : Ne.Fits(8n, b1)}
  +b2 = Q.halved(8n, b_hi)
  +fb2 = {Dg.halved.fits(8n, 8n, b_hi, fb_hi) : Ne.Fits(8n, b2)}
  +b01 = Nat.add(Q.times2(8n, b1), b0)
  +fb01 = {Cl.fits.join(8n, 8n, b1, b0, fb0, fb1) : Ne.Fits(16n, b01)}
  # b = 2^16 * b2 + b01
  +eb = {(%split(8n, b_hi) : Dg.Eq(Nat.add(Q.times2(8n, _), b0), Nat.add(Q.times2(16n, b2), b01));
          %Equal.sym(Nat, Q.times2(8n, Nat.add(Q.times2(8n, b2), b1)), Nat.add(Q.times2(8n, Q.times2(8n, b2)), Q.times2(8n, b1)), Cl.times2.sum(8n, Q.times2(8n, b2), b1)) : Dg.Eq(Nat.add(_, b0), Nat.add(Q.times2(16n, b2), b01));
          %Dg.times2.add(8n, 8n, b2) : Dg.Eq(Nat.add(Nat.add(_, Q.times2(8n, b1)), b0), Nat.add(Q.times2(16n, b2), b01));
          K.add.assoc(Q.times2(16n, b2), Q.times2(8n, b1), b0)) : Dg.Eq(Nat.add(Q.times2(8n, b_hi), b0), Nat.add(Q.times2(16n, b2), b01))}
  +b_eq = {Equal.trans(Nat, Nat.add(Q.times2(16n, b2), b01), Nat.add(Q.times2(8n, b_hi), b0), b, Equal.sym(Nat, Nat.add(Q.times2(8n, b_hi), b0), Nat.add(Q.times2(16n, b2), b01), eb), split(8n, b)) :
           Dg.Eq(Nat.add(Q.times2(16n, b2), b01), b)}
  # u = a * b0
  +u = Nat.mul(a, b0)
  +fu = {Su.fits.mul(24n, 8n, a, b0, fa, fb0) : Nu.Fits(u)}
  +u_hi = Q.halved(8n, u)
  +u_lo = Rem(8n, u)
  +fu_lo = {rem.fits(8n, u) : Ne.Fits(8n, u_lo)}
  +hu = {(%Equal.sym(U32, U32.and(Gr.U(b), 255), Gr.U(b0), u32.mask8(b)) : {U32.mul(Gr.U(a), _) == Gr.U(u) : U32};
          u32.mul(a, b0, fa32)) : {Mul.u(Gr.U(a), Gr.U(b)) == Gr.U(u) : U32}}
  # w = u_hi + a * b1, and 2^8 * w + u_lo = a * b01
  +w = Nat.add(u_hi, Nat.mul(a, b1))
  +ab01 = {(%Equal.sym(Nat, Nat.mul(a, b01), Nat.add(Nat.mul(a, Q.times2(8n, b1)), u), mul.add.r(a, Q.times2(8n, b1), b0)) : Dg.Eq(Nat.add(Q.times2(8n, w), u_lo), _);
            %Equal.sym(Nat, Nat.mul(a, Q.times2(8n, b1)), Q.times2(8n, Nat.mul(a, b1)), mul.times2.r(8n, a, b1)) : Dg.Eq(Nat.add(Q.times2(8n, w), u_lo), Nat.add(_, u));
            %Equal.sym(Nat, Q.times2(8n, w), Nat.add(Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1))), Cl.times2.sum(8n, u_hi, Nat.mul(a, b1))) : Dg.Eq(Nat.add(_, u_lo), Nat.add(Q.times2(8n, Nat.mul(a, b1)), u));
            %split(8n, u) : Dg.Eq(Nat.add(Nat.add(Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1))), u_lo), Nat.add(Q.times2(8n, Nat.mul(a, b1)), _));
            Li.eq([Q.times2(8n, u_hi), Q.times2(8n, Nat.mul(a, b1)), u_lo], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}, Unit{}, {==}, {==})) :
           Dg.Eq(Nat.add(Q.times2(8n, w), u_lo), Nat.mul(a, b01))}
  +fw = {(%Cl.upper(8n, w, u_lo, fu_lo) : Ne.Fits(32n, _);
          %Equal.sym(Nat, Nat.add(Q.times2(8n, w), u_lo), Nat.mul(a, b01), ab01) : Ne.Fits(32n, Q.halved(8n, _));
          Dg.halved.fits(8n, 32n, Nat.mul(a, b01), Su.fits.mul(24n, 16n, a, b01, fa, fb01))) : Nu.Fits(w)}
  +hw = {(%Equal.sym(U32, Mul.u(Gr.U(a), Gr.U(b)), Gr.U(u), hu) : {U32.add(O.Right(_, 8n), U32.mul(Gr.U(a), U32.and(O.Right(Gr.U(b), 8n), 255))) == Gr.U(w) : U32};
          %Equal.sym(U32, O.Right(Gr.U(u), 8n), Gr.U(u_hi), Nu.right(8n, u, fu)) : {U32.add(_, U32.mul(Gr.U(a), U32.and(O.Right(Gr.U(b), 8n), 255))) == Gr.U(w) : U32};
          %Equal.sym(U32, O.Right(Gr.U(b), 8n), Gr.U(b_hi), Nu.right(8n, b, fb32)) : {U32.add(Gr.U(u_hi), U32.mul(Gr.U(a), U32.and(_, 255))) == Gr.U(w) : U32};
          %Equal.sym(U32, U32.and(Gr.U(b_hi), 255), Gr.U(b1), u32.mask8(b_hi)) : {U32.add(Gr.U(u_hi), U32.mul(Gr.U(a), _)) == Gr.U(w) : U32};
          %Equal.sym(U32, U32.mul(Gr.U(a), Gr.U(b1)), Gr.U(Nat.mul(a, b1)), u32.mul(a, b1, fa32)) : {U32.add(Gr.U(u_hi), _) == Gr.U(w) : U32};
          Equal.sym(U32, Gr.U(w), U32.add(Gr.U(u_hi), Gr.U(Nat.mul(a, b1))), Gr.nat(u_hi, Nat.mul(a, b1)))) :
         {Mul.w(Gr.U(a), Gr.U(b)) == Gr.U(w) : U32}}
  # hi = w_hi + a * b2, rem16 = 2^8 * w_lo + u_lo, and 2^16 * hi + rem16 = a * b
  +w_hi = Q.halved(8n, w)
  +w_lo = Rem(8n, w)
  +fw_lo = {rem.fits(8n, w) : Ne.Fits(8n, w_lo)}
  +hi = Nat.add(w_hi, Nat.mul(a, b2))
  +rem16 = Nat.add(Q.times2(8n, w_lo), u_lo)
  +frem16 = {Cl.fits.join(8n, 8n, w_lo, u_lo, fu_lo, fw_lo) : Ne.Fits(16n, rem16)}
  +ab_eq = {(%b_eq : Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), Nat.mul(a, _));
             %Equal.sym(Nat, Nat.mul(a, Nat.add(Q.times2(16n, b2), b01)), Nat.add(Nat.mul(a, Q.times2(16n, b2)), Nat.mul(a, b01)), mul.add.r(a, Q.times2(16n, b2), b01)) : Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), _);
             %Equal.sym(Nat, Nat.mul(a, Q.times2(16n, b2)), Q.times2(16n, Nat.mul(a, b2)), mul.times2.r(16n, a, b2)) : Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), Nat.add(_, Nat.mul(a, b01)));
             %ab01 : Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), Nat.add(Q.times2(16n, Nat.mul(a, b2)), _));
             %split(8n, w) : Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(Q.times2(8n, _), u_lo)));
             %Equal.sym(Nat, Q.times2(8n, Nat.add(Q.times2(8n, w_hi), w_lo)), Nat.add(Q.times2(8n, Q.times2(8n, w_hi)), Q.times2(8n, w_lo)), Cl.times2.sum(8n, Q.times2(8n, w_hi), w_lo)) :
               Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(_, u_lo)));
             %Dg.times2.add(8n, 8n, w_hi) : Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(Nat.add(_, Q.times2(8n, w_lo)), u_lo)));
             %Equal.sym(Nat, Q.times2(16n, hi), Nat.add(Q.times2(16n, w_hi), Q.times2(16n, Nat.mul(a, b2))), Cl.times2.sum(16n, w_hi, Nat.mul(a, b2))) :
               Dg.Eq(Nat.add(_, rem16), Nat.add(Q.times2(16n, Nat.mul(a, b2)), Nat.add(Nat.add(Q.times2(16n, w_hi), Q.times2(8n, w_lo)), u_lo)));
             Li.eq([Q.times2(16n, w_hi), Q.times2(16n, Nat.mul(a, b2)), Q.times2(8n, w_lo), u_lo], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}}, Unit{}, {==}, {==})) :
            Dg.Eq(Nat.add(Q.times2(16n, hi), rem16), Nat.mul(a, b))}
  +h_hi_nat = {(%ab_eq : Dg.Eq(Q.halved(16n, _), hi); Cl.upper(16n, hi, rem16, frem16)) : Dg.Eq(Q.halved(16n, Nat.mul(a, b)), hi)}
  +b2_eq = {Equal.sym(Nat, Q.halved(16n, b), b2, Dg.halved.add(8n, 8n, b)) : Dg.Eq(b2, Q.halved(16n, b))}
  +h_hi = {(%Equal.sym(U32, Mul.w(Gr.U(a), Gr.U(b)), Gr.U(w), hw) : {U32.add(O.Right(_, 8n), U32.mul(Gr.U(a), O.Right(Gr.U(b), 16n))) == Gr.U(hi) : U32};
            %Equal.sym(U32, O.Right(Gr.U(w), 8n), Gr.U(w_hi), Nu.right(8n, w, fw)) : {U32.add(_, U32.mul(Gr.U(a), O.Right(Gr.U(b), 16n))) == Gr.U(hi) : U32};
            %Equal.sym(U32, O.Right(Gr.U(b), 16n), Gr.U(Q.halved(16n, b)), Nu.right(16n, b, fb32)) : {U32.add(Gr.U(w_hi), U32.mul(Gr.U(a), _)) == Gr.U(hi) : U32};
            %b2_eq : {U32.add(Gr.U(w_hi), U32.mul(Gr.U(a), Gr.U(_))) == Gr.U(hi) : U32};
            %Equal.sym(U32, U32.mul(Gr.U(a), Gr.U(b2)), Gr.U(Nat.mul(a, b2)), u32.mul(a, b2, fa32)) : {U32.add(Gr.U(w_hi), _) == Gr.U(hi) : U32};
            Equal.sym(U32, Gr.U(hi), U32.add(Gr.U(w_hi), Gr.U(Nat.mul(a, b2))), Gr.nat(w_hi, Nat.mul(a, b2)))) :
           {U32.add(O.Right(Mul.w(Gr.U(a), Gr.U(b)), 8n), U32.mul(Gr.U(a), O.Right(Gr.U(b), 16n))) == Gr.U(hi) : U32}}
  # sticky bit = Dg.Lost(16n, a * b)
  +h_rem_eq = {(%Equal.sym(Bool, Nat.is_eq(rem16, 0n), Bool.and(Nat.is_eq(Q.times2(8n, w_lo), 0n), Nat.is_eq(u_lo, 0n)), eq.add.zero(Q.times2(8n, w_lo), u_lo)) : {_ == Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)) : Bool};
                %Equal.sym(Bool, Nat.is_eq(Q.times2(8n, w_lo), 0n), Nat.is_eq(w_lo, 0n), eq.times2.zero(8n, w_lo)) : {Bool.and(_, Nat.is_eq(u_lo, 0n)) == Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)) : Bool};
                bool.and.comm(Nat.is_eq(w_lo, 0n), Nat.is_eq(u_lo, 0n))) :
               {Nat.is_eq(rem16, 0n) == Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)) : Bool}}
  +h_lost = {(%Equal.sym(U32, Mul.u(Gr.U(a), Gr.U(b)), Gr.U(u), hu) : {U32.is_ne(U32.and(U32.or(_, Mul.w(Gr.U(a), Gr.U(b))), 255), 0) == Dg.Lost(16n, Nat.mul(a, b)) : Bool};
              %Equal.sym(U32, Mul.w(Gr.U(a), Gr.U(b)), Gr.U(w), hw) : {U32.is_ne(U32.and(U32.or(Gr.U(u), _), 255), 0) == Dg.Lost(16n, Nat.mul(a, b)) : Bool};
              %Equal.sym(U32, U32.and(U32.or(Gr.U(u), Gr.U(w)), 255), U32.or(U32.and(Gr.U(u), 255), U32.and(Gr.U(w), 255)), u32.and.or(Gr.U(u), Gr.U(w), 255)) : {U32.is_ne(_, 0) == Dg.Lost(16n, Nat.mul(a, b)) : Bool};
              %Equal.sym(U32, U32.and(Gr.U(u), 255), Gr.U(u_lo), u32.mask8(u)) : {U32.is_ne(U32.or(_, U32.and(Gr.U(w), 255)), 0) == Dg.Lost(16n, Nat.mul(a, b)) : Bool};
              %Equal.sym(U32, U32.and(Gr.U(w), 255), Gr.U(w_lo), u32.mask8(w)) : {U32.is_ne(U32.or(Gr.U(u_lo), _), 0) == Dg.Lost(16n, Nat.mul(a, b)) : Bool};
              %Equal.sym(Bool, U32.is_eq(U32.or(Gr.U(u_lo), Gr.U(w_lo)), 0), Bool.and(Nat.is_eq(u_lo, 0n), Nat.is_eq(w_lo, 0n)), u32.or.zero(u_lo, w_lo, N.fits.more(8n, 24n, u_lo, fu_lo), N.fits.more(8n, 24n, w_lo, fw_lo))) :
                {Bool.not(_) == Dg.Lost(16n, Nat.mul(a, b)) : Bool};
              %h_rem_eq : {Bool.not(_) == Dg.Lost(16n, Nat.mul(a, b)) : Bool};
              Equal.sym(Bool, Dg.Lost(16n, Nat.mul(a, b)), Bool.not(Nat.is_eq(rem16, 0n)), lost.rem(16n, Nat.mul(a, b), hi, rem16, frem16, ab_eq))) :
             {U32.is_ne(U32.and(U32.or(Mul.u(Gr.U(a), Gr.U(b)), Mul.w(Gr.U(a), Gr.U(b))), 255), 0) == Dg.Lost(16n, Nat.mul(a, b)) : Bool}}
  %Equal.sym(U32, U32.add(O.Right(Mul.w(Gr.U(a), Gr.U(b)), 8n), U32.mul(Gr.U(a), O.Right(Gr.U(b), 16n))), Gr.U(hi), h_hi) :
    {U32.or(_, Me.Bit(U32.is_ne(U32.and(U32.or(Mul.u(Gr.U(a), Gr.U(b)), Mul.w(Gr.U(a), Gr.U(b))), 255), 0))) == Gr.U(Dg.Lose(16n, Nat.mul(a, b))) : U32}
  %Equal.sym(Bool, U32.is_ne(U32.and(U32.or(Mul.u(Gr.U(a), Gr.U(b)), Mul.w(Gr.U(a), Gr.U(b))), 255), 0), Dg.Lost(16n, Nat.mul(a, b)), h_lost) :
    {U32.or(Gr.U(hi), Me.Bit(_)) == Gr.U(Dg.Lose(16n, Nat.mul(a, b))) : U32}
  %h_hi_nat : {U32.or(Gr.U(_), Me.Bit(Dg.Lost(16n, Nat.mul(a, b)))) == Gr.U(Dg.Lose(16n, Nat.mul(a, b))) : U32}
  %Equal.sym(Nat, Dg.Lose(16n, Nat.mul(a, b)), Dg.Jam(Dg.Lost(16n, Nat.mul(a, b)), Q.halved(16n, Nat.mul(a, b))), Dg.lose.is(15n, Nat.mul(a, b))) :
    {U32.or(Gr.U(Q.halved(16n, Nat.mul(a, b))), Me.Bit(Dg.Lost(16n, Nat.mul(a, b)))) == Gr.U(_) : U32}
  Ro.or.bit(Dg.Lost(16n, Nat.mul(a, b)), Q.halved(16n, Nat.mul(a, b)))

# Normalizing digits to 24 bits (Digits.all)
# ------------------------------------------

def shift24.eq(+x: U32, +g: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), 23n)) ->
  {Shift24(x) == Gr.U(d) : U32}:
  %Equal.sym(U32, Vi.DigV(x), Gr.U(g), hv) : {U32.sub(24, Le.Len(_)) == Gr.U(d) : U32}
  %Equal.sym(U32, Le.Len(Gr.U(g)), Gr.U(1n+k), Le.len(k, g, top, Li.le([k, d], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{23n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [k, d]), Li.Ev(Li.E.k{23n}, [k, d]), kd), Unit{}), {==}))) : {U32.sub(24, _) == Gr.U(d) : U32}
  %(Gr.eq([d, k], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.v{0n}}, {==})) : {U32.sub(24, Gr.U(1n+k)) == _ : U32}
  %Equal.sym(Nat, Nat.add(d, k), 23n, kd) : {U32.sub(24, Gr.U(1n+k)) == U32.sub(Gr.U(1n+_), Gr.U(1n+k)) : U32}
  {==}

def allv.eq(+x: U32, +g: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), 23n)) ->
  {AllV(x) == Gr.U(Q.times2(d, g)) : U32}:
  %Equal.sym(U32, Shift24(x), Gr.U(d), shift24.eq(x, g, k, d, hv, top, kd)) : {O.Left(Vi.DigV(x), Wo.Bits(_)) == Gr.U(Q.times2(d, g)) : U32}
  %Equal.sym(U32, Vi.DigV(x), Gr.U(g), hv) : {O.Left(_, Wo.Bits(Gr.U(d))) == Gr.U(Q.times2(d, g)) : U32}
  %Equal.sym(Nat, Wo.Bits(Gr.U(d)), d, Ro.amount(d, K.le.lt(d, 32n, Li.le([d, k], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{23n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [d, k]), Li.Ev(Li.E.k{23n}, [d, k]), kd), Unit{}), {==})))) : {O.Left(Gr.U(g), _) == Gr.U(Q.times2(d, g)) : U32}
  Nu.left(d, g)

def alle.eq(+x: U32, +g: Nat, +e: Nat, +k: Nat, +d: Nat, +hv: {Vi.DigV(x) == Gr.U(g) : U32}, +he: {Vi.DigE(x) == Gr.U(1n+e) : U32}, +top: Dg.Top(k, g), +kd: Dg.Eq(Nat.add(d, k), 23n)) ->
  {AllE(x) == U32.sub(Gr.U(1n+e), Gr.U(d)) : U32}:
  %Equal.sym(U32, Vi.DigE(x), Gr.U(1n+e), he) : {U32.sub(_, Shift24(x)) == U32.sub(Gr.U(1n+e), Gr.U(d)) : U32}
  Equal.cong(U32, U32, u => U32.sub(Gr.U(1n+e), u), Shift24(x), Gr.U(d), shift24.eq(x, g, k, d, hv, top, kd))

# Exponent offset 65238 = 65387 + 65387 - 65536
# ---------------------------------------------

def c0.fits.of(+c: Nat, +fc: Nu.Fits(c), +e: {65238 == Gr.U(c) : U32}) -> Ne.Fits(30n, c):
  Dg.fits.halved(30n, 0n, c,
    (%Rd.zero.of(Q.halved(30n, c), N.fits.le(32n, Q.halved(30n, c), c, Ro.halved.le(30n, c), fc),
      (%Nu.right(30n, c, fc) : {0 == _ : U32};
       %e : {0 == O.Right(_, 30n) : U32};
       {==})) : Ne.Fits(0n, _); {==}))

def c0.eq(+c: Nat, h: {c == U32.to_nat(65238) : Nat}) -> {65238 == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(65238), h) : {65238 == Gr.U(_) : U32}
  Nu.of(65238)

def c0.fits(+c: Nat, h: {c == U32.to_nat(65238) : Nat}) -> Ne.Fits(30n, c):
  %Equal.sym(Nat, c, U32.to_nat(65238), h) : Ne.Fits(30n, _)
  c0.fits.of(U32.to_nat(65238), Nu.to.fits(65238), Nu.of(65238))

def fits.bound() -> Ne.Fits(30n, 553n):
  N.fits.more(10n, 20n, 553n, {==})

# Product of two numbers
# ----------------------

def digits.eq(+k: Nat, +g: Nat, +dxy: Nat, +j: Nat, +r: Nat, +jr: Dg.Eq(Nat.add(25n, r), j), +pk: Dg.Eq(Nat.add(16n, j), Nat.add(k, dxy))) ->
  Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, Dg.Lose(16n, Q.times2(dxy, g)))):
  +m = Dg.Lose(16n, Q.times2(dxy, g))
  %jr : Dg.Eq(Dg.Lose(k, Q.times2(25n, g)), Dg.Lose(_, Q.times2(25n, m)))
  %Equal.sym(Nat, Dg.Lose(Nat.add(25n, r), Q.times2(25n, m)), Dg.Lose(r, m), Dg.lose.scale(r, 25n, m)) : Dg.Eq(Dg.Lose(k, Q.times2(25n, g)), _)
  %Dg.lose.add(16n, r, Q.times2(dxy, g)) : Dg.Eq(Dg.Lose(k, Q.times2(25n, g)), _)
  Dg.lose.move(k, 25n, Nat.add(16n, r), dxy, g, Li.eq([k, dxy, r, j], [Li.Two{Li.E.v{3n}, Li.E.a{Li.E.k{25n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{16n}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{16n}, Li.E.v{2n}}, Li.E.k{25n}}, (Li.flip(Li.E.a{Li.E.k{25n}, Li.E.v{2n}}, Li.E.v{3n}, [k, dxy, r, j], jr), (Li.flip(Li.E.a{Li.E.k{16n}, Li.E.v{3n}}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [k, dxy, r, j], pk), Unit{})), {==}, {==}))

def some.nz(w: Nat, n: Nat, +f: Ne.Fits(w, n), +z: {Nat.is_eq(n, 0n) == False{} : Bool}) -> Dg.Some(w, n):
  match n:
    case 0n:
      K.ft(Dg.Some(w, 0n), z)
    case 1n+p:
      Dg.some(w, p, f)

def top.le.of(+w: Nat, +n: Nat, +p: Nat, +tp: Dg.Top(p, n), s: Dg.Some(w, n)) -> Li.Le(1n+p, w):
  (+q, r0) = s
  (+tq, +lq) = r0
  %Equal.sym(Nat, p, q, Dg.top.same(p, q, n, tp, tq)) : Li.Le(1n+_, w)
  lq

def num.at(+x: U32, +y: U32, +sx: Bool, +ex: Nat, +gx: Nat, +sy: Bool, +ey: Nat, +gy: Nat,
  +mex: Li.Le(ex, 253n), +mey: Li.Le(ey, 253n), +fgx: Ne.Fits(24n, gx), +fgy: Ne.Fits(24n, gy),
  +digx: K.P2({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}),
  +digy: K.P2({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}),
  +hs: {Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32},
  +kx: Nat, +tkx: Dg.Top(kx, gx), +lkx: Li.Le(1n+kx, 24n),
  +ky: Nat, +tky: Dg.Top(ky, gy), +lky: Li.Le(1n+ky, 24n),
  +k: Nat, +tk: Dg.Top(k, Nat.mul(gx, gy)), +lk: Li.Le(1n+k, 48n),
  +c0: Nat, +hc0: {c0 == U32.to_nat(65238) : Nat}) ->
  {Mul.num(x, y) == Mt.Out(48n, Mt.Num(47n, Bool.xor(sx, sy), Nat.mul(gx, gy), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536))) : U32}:
  (+hvx, +hex) = digx
  (+hvy, +hey) = digy
  +s = Bool.xor(sx, sy)
  +g = Nat.mul(gx, gy)
  +fg = {Su.fits.mul(24n, 24n, gx, gy, fgx, fgy) : Ne.Fits(48n, g)}
  +dx = Nat.sub(23n, kx)
  +dy = Nat.sub(23n, ky)
  +kdx = {Rd.sum.is(kx, dx, 23n, K.le.sub(kx, 23n, lkx)) : Dg.Eq(Nat.add(dx, kx), 23n)}
  +kdy = {Rd.sum.is(ky, dy, 23n, K.le.sub(ky, 23n, lky)) : Dg.Eq(Nat.add(dy, ky), 23n)}
  +a = Q.times2(dx, gx)
  +b = Q.times2(dy, gy)
  +ta = {(%kdx : Dg.Top(_, a); %K.add.comm(kx, dx) : Dg.Top(_, a); Dg.top.times2(kx, dx, gx, tkx)) : Dg.Top(23n, a)}
  +tb = {(%kdy : Dg.Top(_, b); %K.add.comm(ky, dy) : Dg.Top(_, b); Dg.top.times2(ky, dy, gy, tky)) : Dg.Top(23n, b)}
  +fa = {Dg.fits.of(23n, a, ta) : Ne.Fits(24n, a)}
  +fb = {Dg.fits.of(23n, b, tb) : Ne.Fits(24n, b)}
  +dxy = Nat.add(dx, dy)
  +ab_eq = {mul.times2.both(dx, dy, gx, gy) : Dg.Eq(Nat.mul(a, b), Q.times2(dxy, g))}
  +p = Nat.add(k, dxy)
  +tp_q = {Dg.top.times2(k, dxy, g, tk) : Dg.Top(p, Q.times2(dxy, g))}
  +tp = {(%Equal.sym(Nat, Nat.mul(a, b), Q.times2(dxy, g), ab_eq) : Dg.Top(p, _); tp_q) : Dg.Top(p, Nat.mul(a, b))}
  +p_ge = {top.mul.ge(a, b, p, ta, tb, tp) : Li.Le(46n, p)}
  +ab_nz = {mul.nonzero(a, b, Vi.some.of(a, ta), Vi.some.of(b, tb)) : {Nat.is_eq(Nat.mul(a, b), 0n) == False{} : Bool}}
  +p_le = {top.le.of(48n, Nat.mul(a, b), p, tp, some.nz(48n, Nat.mul(a, b), Su.fits.mul(24n, 24n, a, b, fa, fb), ab_nz)) : Li.Le(1n+p, 48n)}
  +j = Nat.sub(p, 16n)
  +j1 = Nat.sub(p, 17n)
  +r = Nat.sub(j, 25n)
  +pj = {K.le.sub(16n, p, Li.le([p], [Li.Two{Li.E.k{46n}, Li.E.v{0n}}], Li.E.k{16n}, Li.E.v{0n}, (p_ge, Unit{}), {==})) : Dg.Eq(Nat.add(16n, j), p)}
  +pj1 = {K.le.sub(17n, p, Li.le([p], [Li.Two{Li.E.k{46n}, Li.E.v{0n}}], Li.E.k{17n}, Li.E.v{0n}, (p_ge, Unit{}), {==})) : Dg.Eq(Nat.add(17n, j1), p)}
  +jr = {K.le.sub(25n, j, Li.le([j, p], [Li.Two{Li.E.k{46n}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.a{Li.E.k{16n}, Li.E.v{0n}}}], Li.E.k{25n}, Li.E.v{0n}, (p_ge, (Li.eq.le(Li.Ev(Li.E.v{1n}, [j, p]), Li.Ev(Li.E.a{Li.E.k{16n}, Li.E.v{0n}}, [j, p]), Li.flip(Li.E.a{Li.E.k{16n}, Li.E.v{0n}}, Li.E.v{1n}, [j, p], pj)), Unit{})), {==})) : Dg.Eq(Nat.add(25n, r), j)}
  +m = Dg.Lose(16n, Nat.mul(a, b))
  +hm = {(%Li.eq([j1, j, p], [Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{16n}, Li.E.v{1n}}}, Li.Two{Li.E.a{Li.E.k{17n}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (Li.flip(Li.E.a{Li.E.k{16n}, Li.E.v{1n}}, Li.E.v{2n}, [j1, j, p], pj), (pj1, Unit{})), {==}, {==}) : Dg.Top(_, m);
          Dg.top.lose(j1, 16n, Nat.mul(a, b), (%Equal.sym(Nat, 1n+Nat.add(j1, 16n), p, Li.eq([j1, p], [Li.Two{Li.E.a{Li.E.k{17n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{16n}}}, Li.E.v{1n}, (pj1, Unit{}), {==}, {==})) : Dg.Top(_, Nat.mul(a, b)); tp))) : Dg.Top(j, m)}
  +lm = {Li.le([j, p], [Li.Two{Li.E.a{Li.E.k{16n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{48n}}], Li.E.v{0n}, Li.E.k{31n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{16n}, Li.E.v{0n}}, [j, p]), Li.Ev(Li.E.v{1n}, [j, p]), pj), (p_le, Unit{})), {==}) : Li.Le(j, 31n)}
  +q = U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536)
  +fe = Mul.e(U32.sub(Gr.U(1n+ex), Gr.U(dx)), U32.sub(Gr.U(1n+ey), Gr.U(dy)))
  +exeyk = Nat.add(Nat.add(ex, ey), k)
  +x_exp = Nat.add(c0, exeyk)
  +fx = {Su.fits.sum(c0, exeyk, 30n, c0.fits(c0, hc0), N.fits.le(30n, exeyk, 553n, Li.le([ex, ey, k], [Li.Two{Li.E.v{0n}, Li.E.k{253n}}, Li.Two{Li.E.v{1n}, Li.E.k{253n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{48n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.k{553n}, (mex, (mey, (lk, Unit{}))), {==}), fits.bound())) : Ne.Fits(31n, x_exp)}
  +hc0u = {c0.eq(c0, hc0) : {65238 == Gr.U(c0) : U32}}
  +c0sum = {(%Equal.sym(U32, 65238, Gr.U(c0), hc0u) : {U32.add(_, Gr.U(exeyk)) == Gr.U(x_exp) : U32};
             Equal.sym(U32, Gr.U(x_exp), U32.add(Gr.U(c0), Gr.U(exeyk)), Gr.nat(c0, exeyk))) : {U32.add(65238, Gr.U(exeyk)) == Gr.U(x_exp) : U32}}
  +eq_q = {Equal.trans(U32, U32.add(q, Gr.U(k)), U32.add(65238, Gr.U(exeyk)), Gr.U(x_exp),
             Gr.eq([ex, ey, k], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.k{65387}}}, Gr.G.k{65536}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.a{Gr.G.k{65238}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}}}, {==}), c0sum) :
           {U32.add(q, Gr.U(k)) == Gr.U(x_exp) : U32}}
  +eq_fe = {Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)), U32.add(65238, Gr.U(exeyk)), Gr.U(x_exp),
              Equal.trans(U32, U32.add(U32.add(fe, 65378), Gr.U(j)),
                U32.add(U32.sub(U32.add(65238, U32.add(Gr.U(ex), Gr.U(ey))), U32.add(Gr.U(dx), Gr.U(dy))), Gr.U(Nat.add(16n, j))),
                U32.add(65238, Gr.U(exeyk)),
                Gr.eq([ex, dx, ey, dy, j], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.k{126}}, Gr.G.k{65378}}, Gr.G.n{Li.E.v{4n}}}, Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65238}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{2n}}}}, Gr.G.a{Gr.G.n{Li.E.v{1n}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.n{Li.E.a{Li.E.k{16n}, Li.E.v{4n}}}}, {==}),
                (%Equal.sym(Nat, Nat.add(16n, j), Nat.add(k, Nat.add(dx, dy)), pj) :
                  {U32.add(U32.sub(U32.add(65238, U32.add(Gr.U(ex), Gr.U(ey))), U32.add(Gr.U(dx), Gr.U(dy))), Gr.U(_)) == U32.add(65238, Gr.U(exeyk)) : U32};
                 Gr.eq([ex, ey, dx, dy, k], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.k{65238}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}}, Gr.G.a{Gr.G.n{Li.E.v{2n}}, Gr.G.n{Li.E.v{3n}}}}, Gr.G.n{Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Gr.G.a{Gr.G.k{65238}, Gr.G.n{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{4n}}}}, {==}))),
              c0sum) :
            {U32.add(U32.add(fe, 65378), Gr.U(j)) == Gr.U(x_exp) : U32}}
  +hd = {(%Equal.sym(Nat, Nat.mul(a, b), Q.times2(dxy, g), ab_eq) : Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, Dg.Lose(16n, _)));
          digits.eq(k, g, dxy, j, r, jr, pj)) : Dg.Eq(Mt.Digits(k, g), Mt.Digits(j, m))}
  %Equal.sym(U32, Sign.xor(x, y), Ro.Sign(s), hs) : {Ro.Round(_, Mul.e(AllE(Vi.Abs(x)), AllE(Vi.Abs(y))), Mul.m(AllV(Vi.Abs(x)), AllV(Vi.Abs(y)))) == Mt.Out(48n, Mt.Num(47n, s, g, q)) : U32}
  %Equal.sym(U32, AllV(Vi.Abs(x)), Gr.U(a), allv.eq(Vi.Abs(x), gx, kx, dx, hvx, tkx, kdx)) : {Ro.Round(Ro.Sign(s), Mul.e(AllE(Vi.Abs(x)), AllE(Vi.Abs(y))), Mul.m(_, AllV(Vi.Abs(y)))) == Mt.Out(48n, Mt.Num(47n, s, g, q)) : U32}
  %Equal.sym(U32, AllV(Vi.Abs(y)), Gr.U(b), allv.eq(Vi.Abs(y), gy, ky, dy, hvy, tky, kdy)) : {Ro.Round(Ro.Sign(s), Mul.e(AllE(Vi.Abs(x)), AllE(Vi.Abs(y))), Mul.m(Gr.U(a), _)) == Mt.Out(48n, Mt.Num(47n, s, g, q)) : U32}
  %Equal.sym(U32, AllE(Vi.Abs(x)), U32.sub(Gr.U(1n+ex), Gr.U(dx)), alle.eq(Vi.Abs(x), gx, ex, kx, dx, hvx, hex, tkx, kdx)) : {Ro.Round(Ro.Sign(s), Mul.e(_, AllE(Vi.Abs(y))), Mul.m(Gr.U(a), Gr.U(b))) == Mt.Out(48n, Mt.Num(47n, s, g, q)) : U32}
  %Equal.sym(U32, AllE(Vi.Abs(y)), U32.sub(Gr.U(1n+ey), Gr.U(dy)), alle.eq(Vi.Abs(y), gy, ey, ky, dy, hvy, hey, tky, kdy)) : {Ro.Round(Ro.Sign(s), Mul.e(U32.sub(Gr.U(1n+ex), Gr.U(dx)), _), Mul.m(Gr.U(a), Gr.U(b))) == Mt.Out(48n, Mt.Num(47n, s, g, q)) : U32}
  %Equal.sym(U32, Mul.m(Gr.U(a), Gr.U(b)), Gr.U(m), mul.m.eq(a, b, fa, fb)) : {Ro.Round(Ro.Sign(s), fe, _) == Mt.Out(48n, Mt.Num(47n, s, g, q)) : U32}
  Mt.meet(47n, s, g, q, k, x_exp, m, fe, j, tk, fg, lk, fx, eq_q, hm, lm, eq_fe, hd)

def num.open(+x: U32, +y: U32, +sx: Bool, +ex: Nat, +gx: Nat, +sy: Bool, +ey: Nat, +gy: Nat,
  +mex: Li.Le(ex, 253n), +mey: Li.Le(ey, 253n), +fgx: Ne.Fits(24n, gx), +fgy: Ne.Fits(24n, gy),
  +digx: K.P2({Vi.DigV(Vi.Abs(x)) == Gr.U(gx) : U32}, {Vi.DigE(Vi.Abs(x)) == Gr.U(1n+ex) : U32}),
  +digy: K.P2({Vi.DigV(Vi.Abs(y)) == Gr.U(gy) : U32}, {Vi.DigE(Vi.Abs(y)) == Gr.U(1n+ey) : U32}),
  +hs: {Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32},
  sx0: Dg.Some(24n, gx), sy0: Dg.Some(24n, gy), sg0: Dg.Some(48n, Nat.mul(gx, gy))) ->
  {Mul.num(x, y) == Mt.Out(48n, Mt.Num(47n, Bool.xor(sx, sy), Nat.mul(gx, gy), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536))) : U32}:
  (+kx, rx) = sx0
  (+tkx, +lkx) = rx
  (+ky, ry) = sy0
  (+tky, +lky) = ry
  (+k, rg) = sg0
  (+tk, +lk) = rg
  num.at(x, y, sx, ex, gx, sy, ey, gy, mex, mey, fgx, fgy, digx, digy, hs, kx, tkx, lkx, ky, tky, lky, k, tk, lk, U32.to_nat(65238), {==})

def real.mul.eq(+s: Bool, +sx: Bool, +gx: Nat, +qx: U32, +sy: Bool, +gy: Nat, +qy: U32, +fgx: Ne.Fits(24n, gx), +fgy: Ne.Fits(24n, gy)) ->
  {Fl.Float.Real.mul(24n, s, Fl.Float.Real{sx, N.from(24n, gx), qx}, Fl.Float.Real{sy, N.from(24n, gy), qy}) == Fl.Float.Real{s, N.from(48n, Nat.mul(gx, gy)), U32.sub(U32.add(qx, qy), 65536)} : Fl.Float.Real<48n>}:
  %Equal.sym(Word(48n), Sd.Word.resize(24n, 48n, N.from(24n, gx)), N.from(48n, gx), Ne.pad(24n, 48n, gx, fgx, {==})) :
    {Fl.Float.Real{s, Word.mul(48n, _, Sd.Word.resize(24n, 48n, N.from(24n, gy))), U32.sub(U32.add(qx, qy), 65536)} == Fl.Float.Real{s, N.from(48n, Nat.mul(gx, gy)), U32.sub(U32.add(qx, qy), 65536)} : Fl.Float.Real<48n>}
  %Equal.sym(Word(48n), Sd.Word.resize(24n, 48n, N.from(24n, gy)), N.from(48n, gy), Ne.pad(24n, 48n, gy, fgy, {==})) :
    {Fl.Float.Real{s, Word.mul(48n, N.from(48n, gx), _), U32.sub(U32.add(qx, qy), 65536)} == Fl.Float.Real{s, N.from(48n, Nat.mul(gx, gy)), U32.sub(U32.add(qx, qy), 65536)} : Fl.Float.Real<48n>}
  Equal.cong(Word(48n), Fl.Float.Real<48n>, w => Fl.Float.Real{s, w, U32.sub(U32.add(qx, qy), 65536)},
    Word.mul(48n, N.from(48n, gx), N.from(48n, gy)), N.from(48n, Nat.mul(gx, gy)),
    Su.mul(48n, gx, gy, N.fits.more(24n, 24n, gx, fgx)))

# All 16 cases of View x View
# ---------------------------

def zero.class(s: Bool) -> {Cl.Class(Me.Word.of(Ro.Sign(s))) == Fl.Float.Class.zero{s} : Fl.Float.Class<24n>}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def zero.abs(s: Bool) -> {Vi.Abs(Ro.Sign(s)) == 0 : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def inf.class(s: Bool) -> {Cl.Class(Me.Word.of(U32{Fi.Inf(s)})) == Fl.Float.Class.inf{s} : Fl.Float.Class<24n>}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def inf.abs(s: Bool) -> {Vi.Abs(U32{Fi.Inf(s)}) == 2139095040 : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def round.inf(s: Bool) -> {Ro.Round(Ro.Sign(s), 1000, 1) == U32.or(2139095040, Ro.Sign(s)) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def num.abs.nz(+x: U32, +s: Bool, +e: Nat, +g: Nat, +sz: {x == Vi.X(s, Cl.Size(e, g)) : U32}, +all: Ne.Fits(31n, Cl.Size(e, g)), +some: {Nat.is_eq(g, 0n) == False{} : Bool}) ->
  {U32.is_eq(Vi.Abs(x), 0) == False{} : Bool}:
  +nz = {(%Equal.sym(Bool, Nat.is_eq(Cl.Size(e, g), 0n), Bool.and(Nat.is_eq(Q.times2(23n, e), 0n), Nat.is_eq(g, 0n)), eq.add.zero(Q.times2(23n, e), g)) : {_ == False{} : Bool};
          %Equal.sym(Bool, Nat.is_eq(g, 0n), False{}, some) : {Bool.and(Nat.is_eq(Q.times2(23n, e), 0n), _) == False{} : Bool};
          K.and.f(Nat.is_eq(Q.times2(23n, e), 0n))) : {Nat.is_eq(Cl.Size(e, g), 0n) == False{} : Bool}}
  %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), sz) : {U32.is_eq(Vi.Abs(_), 0) == False{} : Bool}
  %Equal.sym(U32, Vi.Abs(Vi.X(s, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(s, Cl.Size(e, g), all)) : {U32.is_eq(_, 0) == False{} : Bool}
  Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{}, Nu.eq(Cl.Size(e, g), 0n, N.fits.more(31n, 1n, Cl.Size(e, g), all), {==}), nz)

def mul.class.nan.l(+cx: Bool, b: Fl.Float.Class<24n>) -> {Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.nan{cx}, b)) == 2143289344 : U32}:
  match b:
    case Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.num{_}:
      {==}

def mul.class.nan.r(a: Fl.Float.Class<24n>, +cy: Bool) -> {Mt.Out(48n, Fl.Float.mul.class(24n, a, Fl.Float.Class.nan{cy})) == 2143289344 : U32}:
  match a:
    case Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.num{_}:
      {==}

def pure.nan.l(+x: U32, +y: U32, +cx: Bool, +clx: {Cl.Class(Me.Word.of(x)) == Fl.Float.Class.nan{cx} : Fl.Float.Class<24n>}, +gtx: {U32.cmp(Vi.Abs(x), 2139095040) == GT{} : Cmp}) ->
  {Mul(x, y) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(y))} : U32}:
  +ylt = {u32.gt.lt(Vi.Abs(x), 2139095040, gtx) : {U32.is_lt(2139095040, Vi.Abs(x)) == True{} : Bool}}
  +rest = U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(y))), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))
  +ynan = {(%Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), True{}, ylt) : {U32.is_ne(U32.or(Me.Bit(_), rest), 0) == True{} : Bool};
            or.one.l(rest)) :
           {U32.is_ne(Is.nan(Vi.Abs(x), Vi.Abs(y)), 0) == True{} : Bool}}
  %Equal.sym(Bool, U32.is_ne(Is.nan(Vi.Abs(x), Vi.Abs(y)), 0), True{}, ynan) :
    {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
  %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cx}, clx) : {2143289344 == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(Me.Word.of(y)))) : U32}
  Equal.sym(U32, Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.nan{cx}, Cl.Class(Me.Word.of(y)))), 2143289344, mul.class.nan.l(cx, Cl.Class(Me.Word.of(y))))

def pure.nan.r(+x: U32, +y: U32, +cy: Bool, +cly: {Cl.Class(Me.Word.of(y)) == Fl.Float.Class.nan{cy} : Fl.Float.Class<24n>}, +gty: {U32.cmp(Vi.Abs(y), 2139095040) == GT{} : Cmp}) ->
  {Mul(x, y) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(y))} : U32}:
  +ylt = {u32.gt.lt(Vi.Abs(y), 2139095040, gty) : {U32.is_lt(2139095040, Vi.Abs(y)) == True{} : Bool}}
  +rest = U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))))
  +ynan = {(%Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), True{}, ylt) : {U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(x))), U32.or(Me.Bit(_), rest)), 0) == True{} : Bool};
            or.mid.one(Me.Bit(U32.is_lt(2139095040, Vi.Abs(x))), rest)) :
           {U32.is_ne(Is.nan(Vi.Abs(x), Vi.Abs(y)), 0) == True{} : Bool}}
  %Equal.sym(Bool, U32.is_ne(Is.nan(Vi.Abs(x), Vi.Abs(y)), 0), True{}, ynan) :
    {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
  %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Fl.Float.Class.nan{cy}, cly) : {2143289344 == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), _)) : U32}
  Equal.sym(U32, Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{cy})), 2143289344, mul.class.nan.r(Cl.Class(Me.Word.of(x)), cy))

def pure.zero.zero(sx: Bool, sy: Bool) ->
  {Mul(Ro.Sign(sx), Ro.Sign(sy)) == U32{F32.Float32.mul(Me.Word.of(Ro.Sign(sx)), Me.Word.of(Ro.Sign(sy)))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pure.inf.inf(sx: Bool, sy: Bool) ->
  {Mul(U32{Fi.Inf(sx)}, U32{Fi.Inf(sy)}) == U32{F32.Float32.mul(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(U32{Fi.Inf(sy)}))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pure.inf.zero(sx: Bool, sy: Bool) ->
  {Mul(U32{Fi.Inf(sx)}, Ro.Sign(sy)) == U32{F32.Float32.mul(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(Ro.Sign(sy)))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pure.zero.inf(sx: Bool, sy: Bool) ->
  {Mul(Ro.Sign(sx), U32{Fi.Inf(sy)}) == U32{F32.Float32.mul(Me.Word.of(Ro.Sign(sx)), Me.Word.of(U32{Fi.Inf(sy)}))} : U32}:
  match sx sy:
    case False{} False{}:
      {==}
    case False{} True{}:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      {==}

def pure.zero.num(+sx: Bool, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Mul(Ro.Sign(sx), y) == U32{F32.Float32.mul(Me.Word.of(Ro.Sign(sx)), Me.Word.of(y))} : U32}:
  match hy:
    case Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, _, +lessy}:
      +hs = {(%Equal.sym(U32, y, Vi.X(sy, Cl.Size(ey, gy)), szy) : {Sign.xor(Ro.Sign(sx), _) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              xor.sign(Word.zero(31n), N.from(31n, Cl.Size(ey, gy)), sx, sy)) : {Sign.xor(Ro.Sign(sx), y) == Ro.Sign(Bool.xor(sx, sy)) : U32}}
      %Equal.sym(U32, Vi.Abs(Ro.Sign(sx)), 0, zero.abs(sx)) :
        {Bool.pick(U32, U32.is_ne(Is.nan(_, Vi.Abs(y)), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(_, Vi.Abs(y)), 0), Ro.Round(Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(_, Vi.Abs(y)), 0), Mul.num(Ro.Sign(sx), y), Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, u32.lt.nlt(Vi.Abs(y), 2139095040, lessy)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Mul.num(Ro.Sign(sx), y), Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, u32.lt.ne(Vi.Abs(y), 2139095040, lessy)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(1, Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Mul.num(Ro.Sign(sx), y), Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), 0, zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 0)))) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(_, 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Sign.xor(Ro.Sign(sx), y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Mul.num(Ro.Sign(sx), y), Sign.xor(Ro.Sign(sx), y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0, zero.and(Me.Bit(U32.is_ne(Vi.Abs(y), 0)))) :
        {Bool.pick(U32, U32.is_ne(_, 0), Mul.num(Ro.Sign(sx), y), Sign.xor(Ro.Sign(sx), y)) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(Ro.Sign(sx))), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(Ro.Sign(sx))), Fl.Float.Class.zero{sx}, zero.class(sx)) :
        {Sign.xor(Ro.Sign(sx), y) == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {Sign.xor(Ro.Sign(sx), y) == Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.zero{sx}, _)) : U32}
      Equal.trans(U32, Sign.xor(Ro.Sign(sx), y), Ro.Sign(Bool.xor(sx, sy)), Mt.Out(48n, Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        hs, Equal.sym(U32, Mt.Out(48n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(48n, Bool.xor(sx, sy))))

def pure.num.zero(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +sy: Bool) ->
  {Mul(x, Ro.Sign(sy)) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(Ro.Sign(sy)))} : U32}:
  match hx:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, _, +lessx}:
      +hs = {(%Equal.sym(U32, x, Vi.X(sx, Cl.Size(ex, gx)), szx) : {Sign.xor(_, Ro.Sign(sy)) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              xor.sign(N.from(31n, Cl.Size(ex, gx)), Word.zero(31n), sx, sy)) : {Sign.xor(x, Ro.Sign(sy)) == Ro.Sign(Bool.xor(sx, sy)) : U32}}
      %Equal.sym(U32, Vi.Abs(Ro.Sign(sy)), 0, zero.abs(sy)) :
        {Bool.pick(U32, U32.is_ne(Is.nan(Vi.Abs(x), _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(Vi.Abs(x), _), 0), Ro.Round(Sign.xor(x, Ro.Sign(sy)), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), _), 0), Mul.num(x, Ro.Sign(sy)), Sign.xor(x, Ro.Sign(sy))))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), False{}, u32.lt.nlt(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), 1), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), 0), 0), Ro.Round(Sign.xor(x, Ro.Sign(sy)), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(Vi.Abs(x), 0)), 0), 0), Mul.num(x, Ro.Sign(sy)), Sign.xor(x, Ro.Sign(sy))))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, u32.lt.ne(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 1), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), 0)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 0), 0), Ro.Round(Sign.xor(x, Ro.Sign(sy)), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(Vi.Abs(x), 0)), 0), 0), Mul.num(x, Ro.Sign(sy)), Sign.xor(x, Ro.Sign(sy))))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, num.abs.nz(x, sx, ex, gx, szx, allx, somex)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Sign.xor(x, Ro.Sign(sy)), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 0), 0), Mul.num(x, Ro.Sign(sy)), Sign.xor(x, Ro.Sign(sy))))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {Sign.xor(x, Ro.Sign(sy)) == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(Me.Word.of(Ro.Sign(sy))))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(Ro.Sign(sy))), Fl.Float.Class.zero{sy}, zero.class(sy)) :
        {Sign.xor(x, Ro.Sign(sy)) == Mt.Out(48n, Fl.Float.mul.class(24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      Equal.trans(U32, Sign.xor(x, Ro.Sign(sy)), Ro.Sign(Bool.xor(sx, sy)), Mt.Out(48n, Fl.Float.Class.zero{Bool.xor(sx, sy)}),
        hs, Equal.sym(U32, Mt.Out(48n, Fl.Float.Class.zero{Bool.xor(sx, sy)}), Ro.Sign(Bool.xor(sx, sy)), Mt.out.zero(48n, Bool.xor(sx, sy))))

def pure.inf.num(+sx: Bool, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Mul(U32{Fi.Inf(sx)}, y) == U32{F32.Float32.mul(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(y))} : U32}:
  match hy:
    case Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, _, +lessy}:
      +hs = {(%Equal.sym(U32, U32{Fi.Inf(sx)}, U32{Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n)), WCon{sx, WNil{}})}, inf.cat(sx)) : {Sign.xor(_, y) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              %Equal.sym(U32, y, Vi.X(sy, Cl.Size(ey, gy)), szy) : {Sign.xor(U32{Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n)), WCon{sx, WNil{}})}, _) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              xor.sign(Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n)), N.from(31n, Cl.Size(ey, gy)), sx, sy)) : {Sign.xor(U32{Fi.Inf(sx)}, y) == Ro.Sign(Bool.xor(sx, sy)) : U32}}
      %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sx)}), 2139095040, inf.abs(sx)) :
        {Bool.pick(U32, U32.is_ne(Is.nan(_, Vi.Abs(y)), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(_, Vi.Abs(y)), 0), Ro.Round(Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(_, Vi.Abs(y)), 0), Mul.num(U32{Fi.Inf(sx)}, y), Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, u32.lt.nlt(Vi.Abs(y), 2139095040, lessy)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(1, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Mul.num(U32{Fi.Inf(sx)}, y), Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, num.abs.nz(y, sy, ey, gy, szy, ally, somey)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(1, Me.Bit(_)), U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Mul.num(U32{Fi.Inf(sx)}, y), Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0, zero.and(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, _))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Bool.pick(U32, True{}, Mul.num(U32{Fi.Inf(sx)}, y), Sign.xor(U32{Fi.Inf(sx)}, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_ne(U32.or(1, Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), True{}, or.one.l(Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))) :
        {Bool.pick(U32, _, Ro.Round(Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1), Mul.num(U32{Fi.Inf(sx)}, y)) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(U32{Fi.Inf(sx)})), Fl.Float.Class.inf{sx}, inf.class(sx)) :
        {Ro.Round(Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {Ro.Round(Sign.xor(U32{Fi.Inf(sx)}, y), 1000, 1) == Mt.Out(48n, Fl.Float.mul.class(24n, Fl.Float.Class.inf{sx}, _)) : U32}
      %Equal.sym(U32, Sign.xor(U32{Fi.Inf(sx)}, y), Ro.Sign(Bool.xor(sx, sy)), hs) :
        {Ro.Round(_, 1000, 1) == Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(48n, Bool.xor(sx, sy))))

def pure.num.inf(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +sy: Bool) ->
  {Mul(x, U32{Fi.Inf(sy)}) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(U32{Fi.Inf(sy)}))} : U32}:
  match hx:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, _, +lessx}:
      +hs = {(%Equal.sym(U32, U32{Fi.Inf(sy)}, U32{Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n)), WCon{sy, WNil{}})}, inf.cat(sy)) : {Sign.xor(x, _) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              %Equal.sym(U32, x, Vi.X(sx, Cl.Size(ex, gx)), szx) : {Sign.xor(_, U32{Sd.Word.cat(31n, 1n, Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n)), WCon{sy, WNil{}})}) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              xor.sign(N.from(31n, Cl.Size(ex, gx)), Sd.Word.cat(23n, 8n, Word.zero(23n), W.ones(8n)), sx, sy)) : {Sign.xor(x, U32{Fi.Inf(sy)}) == Ro.Sign(Bool.xor(sx, sy)) : U32}}
      %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sy)}), 2139095040, inf.abs(sy)) :
        {Bool.pick(U32, U32.is_ne(Is.nan(Vi.Abs(x), _), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(Vi.Abs(x), _), 0), Ro.Round(Sign.xor(x, U32{Fi.Inf(sy)}), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), _), 0), Mul.num(x, U32{Fi.Inf(sy)}), Sign.xor(x, U32{Fi.Inf(sy)})))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), False{}, u32.lt.nlt(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(0, U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), 0), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), 1), 0), Ro.Round(Sign.xor(x, U32{Fi.Inf(sy)}), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(Vi.Abs(x), 0)), 1), 0), Mul.num(x, U32{Fi.Inf(sy)}), Sign.xor(x, U32{Fi.Inf(sy)})))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, u32.lt.ne(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), 0), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), 1)))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), 1), 0), Ro.Round(Sign.xor(x, U32{Fi.Inf(sy)}), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(U32.is_ne(Vi.Abs(x), 0)), 1), 0), Mul.num(x, U32{Fi.Inf(sy)}), Sign.xor(x, U32{Fi.Inf(sy)})))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, num.abs.nz(x, sx, ex, gx, szx, allx, somex)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(0, U32.and(Me.Bit(_), 1)))), 0), 2143289344, Bool.pick(U32, True{}, Ro.Round(Sign.xor(x, U32{Fi.Inf(sy)}), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), 1), 0), Mul.num(x, U32{Fi.Inf(sy)}), Sign.xor(x, U32{Fi.Inf(sy)})))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {Ro.Round(Sign.xor(x, U32{Fi.Inf(sy)}), 1000, 1) == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(U32{Fi.Inf(sy)})), Fl.Float.Class.inf{sy}, inf.class(sy)) :
        {Ro.Round(Sign.xor(x, U32{Fi.Inf(sy)}), 1000, 1) == Mt.Out(48n, Fl.Float.mul.class(24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(U32, Sign.xor(x, U32{Fi.Inf(sy)}), Ro.Sign(Bool.xor(sx, sy)), hs) :
        {Ro.Round(_, 1000, 1) == Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)}) : U32}
      Equal.trans(U32, Ro.Round(Ro.Sign(Bool.xor(sx, sy)), 1000, 1), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)}),
        round.inf(Bool.xor(sx, sy)), Equal.sym(U32, Mt.Out(48n, Fl.Float.Class.inf{Bool.xor(sx, sy)}), U32.or(2139095040, Ro.Sign(Bool.xor(sx, sy))), Mt.out.inf(48n, Bool.xor(sx, sy))))

def pure.num.num(+x: U32, +sx: Bool, +ex: Nat, +gx: Nat, +hx: Vi.Number<x, sx, ex, gx>, +y: U32, +sy: Bool, +ey: Nat, +gy: Nat, +hy: Vi.Number<y, sy, ey, gy>) ->
  {Mul(x, y) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match hx hy:
    case Vi.Number{+szx, +clx, +fgx, +mex, +allx, +somex, _, _, +digx, +lessx} Vi.Number{+szy, +cly, +fgy, +mey, +ally, +somey, _, _, +digy, +lessy}:
      +hs = {(%Equal.sym(U32, x, Vi.X(sx, Cl.Size(ex, gx)), szx) : {Sign.xor(_, y) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              %Equal.sym(U32, y, Vi.X(sy, Cl.Size(ey, gy)), szy) : {Sign.xor(Vi.X(sx, Cl.Size(ex, gx)), _) == Ro.Sign(Bool.xor(sx, sy)) : U32};
              xor.sign(N.from(31n, Cl.Size(ex, gx)), N.from(31n, Cl.Size(ey, gy)), sx, sy)) : {Sign.xor(x, y) == Ro.Sign(Bool.xor(sx, sy)) : U32}}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(x)), False{}, u32.lt.nlt(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(y))), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(y)), False{}, u32.lt.nlt(Vi.Abs(y), 2139095040, lessy)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(Me.Bit(_), U32.or(U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 2139095040)), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(Is.inf(Vi.Abs(x), Vi.Abs(y)), 0), Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 2139095040), False{}, u32.lt.ne(Vi.Abs(x), 2139095040, lessx)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(Me.Bit(_), Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040)))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), Me.Bit(U32.is_eq(Vi.Abs(y), 2139095040))), 0), Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 2139095040), False{}, u32.lt.ne(Vi.Abs(y), 2139095040, lessy)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(x), 0)), Me.Bit(_))))), 0), 2143289344, Bool.pick(U32, U32.is_ne(U32.or(0, Me.Bit(_)), 0), Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(Both.nz(Vi.Abs(x), Vi.Abs(y)), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, num.abs.nz(x, sx, ex, gx, szx, allx, somex)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(U32.is_eq(Vi.Abs(y), 0))), U32.and(Me.Bit(_), 0)))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(Me.Bit(Bool.not(_)), Me.Bit(U32.is_ne(Vi.Abs(y), 0))), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(y), 0), False{}, num.abs.nz(y, sy, ey, gy, szy, ally, somey)) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.or(0, U32.or(U32.and(0, Me.Bit(_)), 0))), 0), 2143289344, Bool.pick(U32, False{}, Ro.Round(Sign.xor(x, y), 1000, 1), Bool.pick(U32, U32.is_ne(U32.and(1, Me.Bit(Bool.not(_))), 0), Mul.num(x, y), Sign.xor(x, y)))) == Mt.Out(48n, Fl.Float.mul.class(24n, Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, sx, gx, Vi.Low(ex)), clx) :
        {Mul.num(x, y) == Mt.Out(48n, Fl.Float.mul.class(24n, _, Cl.Class(Me.Word.of(y)))) : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(y)), Mt.Num(23n, sy, gy, Vi.Low(ey)), cly) :
        {Mul.num(x, y) == Mt.Out(48n, Fl.Float.mul.class(24n, Mt.Num(23n, sx, gx, Vi.Low(ex)), _)) : U32}
      %Equal.sym(Fl.Float.Real<48n>, Fl.Float.Real.mul(24n, Bool.xor(sx, sy), Fl.Float.Real{sx, N.from(24n, gx), Vi.Low(ex)}, Fl.Float.Real{sy, N.from(24n, gy), Vi.Low(ey)}),
        Fl.Float.Real{Bool.xor(sx, sy), N.from(48n, Nat.mul(gx, gy)), U32.sub(U32.add(Vi.Low(ex), Vi.Low(ey)), 65536)},
        real.mul.eq(Bool.xor(sx, sy), sx, gx, Vi.Low(ex), sy, gy, Vi.Low(ey), fgx, fgy)) :
        {Mul.num(x, y) == Mt.Out(48n, Fl.Float.Class.num{_}) : U32}
      num.open(x, y, sx, ex, gx, sy, ey, gy, mex, mey, fgx, fgy, digx, digy, hs,
        some.nz(24n, gx, fgx, somex), some.nz(24n, gy, fgy, somey),
        some.nz(48n, Nat.mul(gx, gy), Su.fits.mul(24n, 24n, gx, gy, fgx, fgy), mul.nonzero(gx, gy, somex, somey)))

def pure.view(+x: U32, +y: U32, vx: Vi.View<x>, vy: Vi.View<y>) ->
  {Mul(x, y) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match vx vy:
    case Vi.View.nan{+cx, +clx, +gtx} _:
      pure.nan.l(x, y, cx, clx, gtx)
    case _ Vi.View.nan{+cy, +cly, +gty}:
      pure.nan.r(x, y, cy, cly, gty)
    case Vi.View.zero{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(Ro.Sign(sx), _) == U32{F32.Float32.mul(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.zero.zero(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.mul(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.inf.inf(sx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(U32{Fi.Inf(sx)}, _) == U32{F32.Float32.mul(Me.Word.of(U32{Fi.Inf(sx)}), Me.Word.of(_))} : U32}
      pure.inf.zero(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(Ro.Sign(sx), _) == U32{F32.Float32.mul(Me.Word.of(Ro.Sign(sx)), Me.Word.of(_))} : U32}
      pure.zero.inf(sx, sy)
    case Vi.View.zero{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, Ro.Sign(sx), hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      pure.zero.num(sx, y, sy, ey, gy, hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.zero{+sy, +hy}:
      %Equal.sym(U32, y, Ro.Sign(sy), hy) : {Mul(x, _) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(_))} : U32}
      pure.num.zero(x, sx, ex, gx, hx, sy)
    case Vi.View.inf{+sx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      %Equal.sym(U32, x, U32{Fi.Inf(sx)}, hx) : {Mul(_, y) == U32{F32.Float32.mul(Me.Word.of(_), Me.Word.of(y))} : U32}
      pure.inf.num(sx, y, sy, ey, gy, hy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.inf{+sy, +hy}:
      %Equal.sym(U32, y, U32{Fi.Inf(sy)}, hy) : {Mul(x, _) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(_))} : U32}
      pure.num.inf(x, sx, ex, gx, hx, sy)
    case Vi.View.number{+sx, +ex, +gx, +hx} Vi.View.number{+sy, +ey, +gy, +hy}:
      pure.num.num(x, sx, ex, gx, hx, y, sy, ey, gy, hy)

def pure(+x: U32, +y: U32) -> {Mul(x, y) == U32{F32.Float32.mul(Me.Word.of(x), Me.Word.of(y))} : U32}:
  pure.view(x, y, Vi.view(x), Vi.view(y))

# LAW: mul gives Float32.mul
def mul() -> Lw.Law(F32.Flo.mul{}):
  Fls.turn(F32.Flo.mul{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => +hc =>
    code.eq(e0 => St.Ends(o, m, Lw.Bits(F32.Flo.mul{}, x1, y1), e0),
      Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))),
      Fls.Body(F32.Flo.mul{}), St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, {==},
      run(o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, Lw.Bits(F32.Flo.mul{}, x1, y1), hc, pure(x1, y1))))
