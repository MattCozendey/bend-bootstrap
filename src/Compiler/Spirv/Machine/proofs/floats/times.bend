import Base
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ./length.bend as Le
import ./round.bend as Ro
import ./view.bend as Vi
import ./state.bend as St
import ./rround.bend as Rr

# The run of Float.times: of x * y and of x / y
# =============================================

def Shift24(+x: U32) -> U32:
  U32.sub(24, Le.Len(Vi.DigV(x)))

def AllV(+x: U32) -> U32:
  O.Left(Vi.DigV(x), Wo.Bits(Shift24(x)))

def AllE(+x: U32) -> U32:
  U32.sub(Vi.DigE(x), Shift24(x))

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

# the result, when that of two numbers is n
def Some.of(+n: U32, +s: U32, +a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_ne(Both.nz(a, b), 0), n, s)

def Less.of(+n: U32, +s: U32, +a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_ne(Is.inf(a, b), 0), Ro.Round(s, 1000, 1), Some.of(n, s, a, b))

def Out.of(+n: U32, +s: U32, +a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_ne(Is.nan(a, b), 0), 2143289344, Less.of(n, s, a, b))

# y, with 0 and the infinity exchanged when c says a division
def Turned(+c: U32, +y: U32) -> U32:
  Me.Pick(U32.and(Me.Bit(U32.is_eq(c, 74)), Me.Bit(U32.is_eq(y, 0))), 2139095040, Me.Pick(U32.and(Me.Bit(U32.is_eq(c, 74)), Me.Bit(U32.is_eq(y, 2139095040))), 0, y))

def Op() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)), Ma.Digits.div(), Ma.Digits.mul(), Ma.Float.round()}

def Both() -> Sh.Code:
  Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Digits.all(Ma.YL(), Ma.YHi(), Op()))

def If.some() -> Sh.Code:
  Sh.Code.if{Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), Both(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End()}

def If.inf() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), If.some(), Ma.End()}

def If.nan() -> Sh.Code:
  Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))), Ma.Float.nan(), If.inf(), Ma.End()}

# 24 digits of x, then c
def digits(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, AllV(xl), AllE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  St.shift(P, Ma.XL(), Ma.V(Ma.XL()), Ma.V(Ma.U()), Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c),
    St.V(o, Vi.DigV(xl), Vi.DigE(xl), yl, yh, rl, Shift24(xl), w, fs, fe, fm), m, Vi.DigV(xl), Shift24(xl), {==}, {==}, next)

def both(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(Op(), 0, 0, St.V(o, AllV(xl), AllE(xl), AllV(yl), AllE(yl), rl, Shift24(yl), w, fs, fe, fm), m))) ->
  P(R.Run(Both(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  digits(P, o, m, Ma.Digits.all(Ma.YL(), Ma.YHi(), Op()), xl, xh, yl, yh, rl, u, w, fs, fe, fm,
  St.shift(P, Ma.YL(), Ma.V(Ma.YL()), Ma.V(Ma.U()), Ma.Let(Ma.YHi(), Ma.Sub(Ma.V(Ma.YHi()), Ma.V(Ma.U())), Op()),
    St.V(o, AllV(xl), AllE(xl), Vi.DigV(yl), Vi.DigE(yl), rl, Shift24(yl), w, fs, fe, fm), m, Vi.DigV(yl), Shift24(yl), {==}, {==}, next))

# FACT: Float.times gives r when it gives r for two numbers
def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +b: U32, +n: U32,
  hb: {b == Turned(St.Frame.code(o), Vi.Abs(yl)) : U32},
  num: {n == r : U32} -> {U32.is_ne(Is.nan(Vi.Abs(xl), b), 0) == False{} : Bool} -> {U32.is_ne(Is.inf(Vi.Abs(xl), b), 0) == False{} : Bool} -> {U32.is_ne(Both.nz(Vi.Abs(xl), b), 0) == True{} : Bool} -> St.Ends(o, m, r, R.Run(Both(), 0, 0, St.V(o, Vi.Abs(xl), xh, b, yh, rl, u, w, Sign.xor(xl, yl), fe, fm), m)),
  +e: {Out.of(n, Sign.xor(xl, yl), Vi.Abs(xl), b) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74))), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +a = Vi.Abs(xl)
  +s = Sign.xor(xl, yl)
  +vs = St.V(o, a, xh, b, yh, rl, u, w, s, fe, fm)
  %hb : St.Ends(o, m, r, R.Run(If.nan(), 0, 0, St.V(o, a, xh, _, yh, rl, u, w, s, fe, fm), m))
  St.if.word(z => St.Ends(o, m, r, z), Ma.Join(Ma.Lt(Ma.Inf(), Ma.X()), Ma.Join(Ma.Lt(Ma.Inf(), Ma.Y()), Ma.Join(Ma.And(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.K(0))), Ma.And(Ma.Eq(Ma.X(), Ma.K(0)), Ma.Eq(Ma.Y(), Ma.Inf()))))),
    Ma.Float.nan(), If.inf(), Ma.End(), vs, m, Is.nan(a, b), {==},
    +y0 => St.ends(o, m, a, xh, b, yh, 2143289344, u, w, s, fe, fm, r, St.pick.yes(U32.is_ne(Is.nan(a, b), 0), 2143289344, Less.of(n, s, a, b), r, y0, e)),
    +y0 =>
      +e1 = St.pick.no(U32.is_ne(Is.nan(a, b), 0), 2143289344, Less.of(n, s, a, b), r, y0, e)
      St.after.end(o, m, r, R.Run(If.inf(), 0, 0, vs, m),
      St.if.word(z => St.Ends(o, m, r, z), Ma.Join(Ma.Eq(Ma.X(), Ma.Inf()), Ma.Eq(Ma.Y(), Ma.Inf())), Ma.Float.inf(), If.some(), Ma.End(), vs, m, Is.inf(a, b), {==},
        +y1 => St.after.end(o, m, r, R.Run(Ma.Float.inf(), 0, 0, vs, m),
          Rr.round(o, m, a, xh, b, yh, rl, u, w, s, 1000, 1, r, St.pick.yes(U32.is_ne(Is.inf(a, b), 0), Ro.Round(s, 1000, 1), Some.of(n, s, a, b), r, y1, e1))),
        +y1 =>
          +e2 = St.pick.no(U32.is_ne(Is.inf(a, b), 0), Ro.Round(s, 1000, 1), Some.of(n, s, a, b), r, y1, e1)
          St.after.end(o, m, r, R.Run(If.some(), 0, 0, vs, m),
          St.if.word(z => St.Ends(o, m, r, z), Ma.And(Ma.Ne(Ma.X(), Ma.K(0)), Ma.Ne(Ma.Y(), Ma.K(0))), Both(), Ma.Let(Ma.RL(), Ma.V(Ma.FS()), Ma.End()), Ma.End(), vs, m, Both.nz(a, b), {==},
            +y2 => St.after.end(o, m, r, R.Run(Both(), 0, 0, vs, m), num(St.pick.yes(U32.is_ne(Both.nz(a, b), 0), n, s, r, y2, e2), y0, y1, y2)),
            +y2 => St.ends(o, m, a, xh, b, yh, s, u, w, s, fe, fm, r, St.pick.no(U32.is_ne(Both.nz(a, b), 0), n, s, r, y2, e2)))))))
