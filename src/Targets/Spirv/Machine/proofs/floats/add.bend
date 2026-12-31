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
import ../../../../../Shared/proofs/amount.bend as Am
import ../../../../../Shared/proofs/sums.bend as Su
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../operand.bend as O
import ../words.bend as Wo
import ../../../../../Shared/proofs/lin.bend as Li
import ../../../../../Shared/proofs/u32_group.bend as Gr
import ./digits.bend as Dg
import ./numbers.bend as Nu
import ./nearest.bend as Ne
import ./finish.bend as Fi
import ./round.bend as Ro
import ./put.bend as Pu
import ./rounded.bend as Rd
import ./meet.bend as Mt
import ./class.bend as Cl
import ./view.bend as Vi
import ./state.bend as St
import ./rround.bend as Rr
import ./law.bend as Lw
import ./floats.bend as Fls
import ./common.bend as Cm
import ../../../../../Shared/proofs/nums.bend as Nms

# Addition and subtraction of F32
# ===============================

# What Float.add computes
# -----------------------

def Add.fin.of(+fs0: U32, +diff: U32, +ax: U32, +ae: U32, +bx: U32, +be: U32) -> U32:
  +by = Ro.Lose(O.Left(bx, 6n), U32.sub(ae, be))
  +fm = Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by))
  +fe = U32.add(ae, 2)
  +fs = Me.Pick(U32.or(fm, Me.Bit(U32.is_eq(diff, 0))), fs0, 0)
  Ro.Round(fs, fe, fm)

def Add.fin(+a: U32, +b: U32) -> U32:
  Add.fin.of(Vi.Sig(a), O.Right(U32.xor(a, b), Nms.n31()), Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b))

def Add.big(+a: U32, +b: U32) -> U32:
  Bool.pick(U32,
    U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(a))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), 0),
    2143289344,
    Ro.Round(Vi.Sig(a), 1000, 1))

def Add.ord(+a: U32, +b: U32) -> U32:
  Bool.pick(U32, U32.is_lt(Vi.Abs(a), 2139095040), Add.fin(a, b), Add.big(a, b))

def Add(+x: U32, +y: U32) -> U32:
  +sw = Me.Bit(U32.is_lt(O.Left(x, 1n), O.Left(y, 1n)))
  Add.ord(Me.Pick(sw, y, x), Me.Pick(sw, x, y))

# Run of Float.add (definitional Let/Digits/nan/inf elision)
# ----------------------------------------------------------

# the run of an add. a and b, the larger and the smaller word, are variables, so that a checker does not write them out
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

def run.digits.xl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, Vi.DigV(xl), xh, yl, yh, rl, u, w, fs, Vi.DigE(xl), fm), m))) ->
  P(R.Run(Ma.Digits(Ma.XL(), Ma.FE(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.FE(), Ma.And(Ma.Shr(Ma.X(), 23), Ma.K(255)),
      Ma.Let(Ma.XL(), Ma.Join(Ma.And(Ma.X(), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.FE()), Ma.K(0)), 23)),
        Ma.Let(Ma.FE(), Ma.Or1(Ma.V(Ma.FE())), c))),
    Ma.Digits(Ma.XL(), Ma.FE(), c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.fe(P, o, m, Ma.And(Ma.Shr(Ma.X(), 23), Ma.K(255)),
    Ma.Let(Ma.XL(), Ma.Join(Ma.And(Ma.X(), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.FE()), Ma.K(0)), 23)),
      Ma.Let(Ma.FE(), Ma.Or1(Ma.V(Ma.FE())), c)),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, Vi.Field(xl), {==},
  set.xl(P, o, m, Ma.Join(Ma.And(Ma.X(), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.FE()), Ma.K(0)), 23)),
    Ma.Let(Ma.FE(), Ma.Or1(Ma.V(Ma.FE())), c),
    xl, xh, yl, yh, rl, u, w, fs, Vi.Field(xl), fm, Vi.DigV(xl), {==},
  set.fe(P, o, m, Ma.Or1(Ma.V(Ma.FE())), c,
    Vi.DigV(xl), xh, yl, yh, rl, u, w, fs, Vi.Field(xl), fm, Vi.DigE(xl), {==},
  next))))

def run.digits.yl(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, xl, xh, Vi.DigV(yl), Vi.DigE(yl), rl, u, w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits(Ma.YL(), Ma.YHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.YHi(), Ma.And(Ma.Shr(Ma.Y(), 23), Ma.K(255)),
      Ma.Let(Ma.YL(), Ma.Join(Ma.And(Ma.Y(), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
        Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())), c))),
    Ma.Digits(Ma.YL(), Ma.YHi(), c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.yh(P, o, m, Ma.And(Ma.Shr(Ma.Y(), 23), Ma.K(255)),
    Ma.Let(Ma.YL(), Ma.Join(Ma.And(Ma.Y(), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
      Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())), c)),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, Vi.Field(yl), {==},
  set.yl(P, o, m, Ma.Join(Ma.And(Ma.Y(), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.YHi()), Ma.K(0)), 23)),
    Ma.Let(Ma.YHi(), Ma.Or1(Ma.V(Ma.YHi())), c),
    xl, xh, yl, Vi.Field(yl), rl, u, w, fs, fe, fm, Vi.DigV(yl), {==},
  set.yh(P, o, m, Ma.Or1(Ma.V(Ma.YHi())), c,
    xl, xh, Vi.DigV(yl), Vi.Field(yl), rl, u, w, fs, fe, fm, Vi.DigE(yl), {==},
  next))))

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

def add.fin.of.eq(+fs0: U32, +diff: U32, +ax: U32, +ae: U32, +bx: U32, +be: U32,
  +by: U32, +fm2: U32, +fe2: U32, +fs2: U32,
  hby: {Ro.Lose(O.Left(bx, 6n), U32.sub(ae, be)) == by : U32},
  hfm: {Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by)) == fm2 : U32},
  hfe: {U32.add(ae, 2) == fe2 : U32},
  hfs: {Me.Pick(U32.or(fm2, Me.Bit(U32.is_eq(diff, 0))), fs0, 0) == fs2 : U32}) ->
  {Ro.Round(fs2, fe2, fm2) == Add.fin.of(fs0, diff, ax, ae, bx, be) : U32}:
  %hfs : {Ro.Round(_, fe2, fm2) == Add.fin.of(fs0, diff, ax, ae, bx, be) : U32}
  %hfe : {Ro.Round(Me.Pick(U32.or(fm2, Me.Bit(U32.is_eq(diff, 0))), fs0, 0), _, fm2) == Add.fin.of(fs0, diff, ax, ae, bx, be) : U32}
  %hfm : {Ro.Round(Me.Pick(U32.or(_, Me.Bit(U32.is_eq(diff, 0))), fs0, 0), U32.add(ae, 2), _) == Add.fin.of(fs0, diff, ax, ae, bx, be) : U32}
  %hby : {Ro.Round(Me.Pick(U32.or(Me.Pick(diff, U32.sub(O.Left(ax, 6n), _), U32.add(O.Left(ax, 6n), _)), Me.Bit(U32.is_eq(diff, 0))), fs0, 0), U32.add(ae, 2), Me.Pick(diff, U32.sub(O.Left(ax, 6n), _), U32.add(O.Left(ax, 6n), _))) == Add.fin.of(fs0, diff, ax, ae, bx, be) : U32}
  {==}

def add.fin.eq(+a: U32, +b: U32, +fs0: U32, +diff: U32,
  hfs0: {Vi.Sig(a) == fs0 : U32}, hdiff: {O.Right(U32.xor(a, b), 31n) == diff : U32}) ->
  {Add.fin.of(fs0, diff, Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Add.fin(a, b) : U32}:
  %hfs0 : {Add.fin.of(_, diff, Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Add.fin(a, b) : U32}
  %hdiff : {Add.fin.of(Vi.Sig(a), _, Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Add.fin(a, b) : U32}
  {==}

def add.big.eq(+a: U32, +b: U32, +fs0: U32, +bc: U32,
  hfs0: {Vi.Sig(a) == fs0 : U32},
  hbc: {U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(a))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))) == bc : U32}) ->
  {Bool.pick(U32, U32.is_ne(bc, 0), 2143289344, Ro.Round(fs0, 1000, 1)) == Add.big(a, b) : U32}:
  %hfs0 : {Bool.pick(U32, U32.is_ne(bc, 0), 2143289344, Ro.Round(_, 1000, 1)) == Add.big(a, b) : U32}
  %hbc : {Bool.pick(U32, U32.is_ne(_, 0), 2143289344, Ro.Round(Vi.Sig(a), 1000, 1)) == Add.big(a, b) : U32}
  {==}

def run.ord.fin.round(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +diff: U32, +by: U32, +be: U32, +rl: U32, +u2: U32, +w2: U32, +fs2: U32, +fe2: U32, +fm2: U32,
  +r: U32, +he: {Ro.Round(fs2, fe2, fm2) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(Ma.Float.round(), 0, 0, St.V(o, ax, diff, by, be, rl, u2, w2, fs2, fe2, fm2), m), Ma.End(), 0, 0)):
  St.after(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m, r,
    R.Run(Ma.Float.round(), 0, 0, St.V(o, ax, diff, by, be, rl, u2, w2, fs2, fe2, fm2), m),
    Rr.round(o, m, ax, diff, by, be, rl, u2, w2, fs2, fe2, fm2, r, he),
    +xl3 => +xh3 => +yl3 => +yh3 => +u3 => +w3 => +fs3 => +fe3 => +fm3 =>
      St.ends(o, m, xl3, xh3, yl3, yh3, r, u3, w3, fs3, fe3, fm3, r, {==}))

def run.ord.fin.fs(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +diff: U32, +bx: U32, +by: U32, +be: U32, +rl: U32, +u2: U32, +w2: U32, +fs0: U32, +ae: U32, +fm2: U32, +fe2: U32, +r: U32,
  hby: {Ro.Lose(O.Left(bx, 6n), U32.sub(ae, be)) == by : U32},
  hfm: {Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by)) == fm2 : U32},
  hfe: {U32.add(ae, 2) == fe2 : U32},
  +e: {Add.fin.of(fs0, diff, ax, ae, bx, be) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round()),
    0, 0, St.V(o, ax, diff, by, be, rl, u2, w2, fs0, fe2, fm2), m), Ma.End(), 0, 0)):
  set.fs(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)),
    Ma.Float.round(),
    ax, diff, by, be, rl, u2, w2, fs0, fe2, fm2,
    Me.Pick(U32.or(fm2, Me.Bit(U32.is_eq(diff, 0))), fs0, 0), {==},
    run.ord.fin.round(o, m, ax, diff, by, be, rl, u2, w2,
      Me.Pick(U32.or(fm2, Me.Bit(U32.is_eq(diff, 0))), fs0, 0), fe2, fm2, r,
      Equal.trans(U32, Ro.Round(Me.Pick(U32.or(fm2, Me.Bit(U32.is_eq(diff, 0))), fs0, 0), fe2, fm2), Add.fin.of(fs0, diff, ax, ae, bx, be), r,
        add.fin.of.eq(fs0, diff, ax, ae, bx, be, by, fm2, fe2, Me.Pick(U32.or(fm2, Me.Bit(U32.is_eq(diff, 0))), fs0, 0), hby, hfm, hfe, {==}), e)))

def run.ord.fin.fe(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +diff: U32, +bx: U32, +by: U32, +be: U32, +rl: U32, +u2: U32, +w2: U32, +fs0: U32, +ae: U32, +fm2: U32, +r: U32,
  hby: {Ro.Lose(O.Left(bx, 6n), U32.sub(ae, be)) == by : U32},
  hfm: {Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by)) == fm2 : U32},
  +e: {Add.fin.of(fs0, diff, ax, ae, bx, be) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round())),
    0, 0, St.V(o, ax, diff, by, be, rl, u2, w2, fs0, ae, fm2), m), Ma.End(), 0, 0)):
  set.fe(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round()),
    ax, diff, by, be, rl, u2, w2, fs0, ae, fm2,
    U32.add(ae, 2), {==},
    run.ord.fin.fs(o, m, ax, diff, bx, by, be, rl, u2, w2, fs0, ae, fm2, U32.add(ae, 2), r, hby, hfm, {==}, e))

def run.ord.fin.fm(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +diff: U32, +bx: U32, +by: U32, +be: U32, +rl: U32, +u2: U32, +w2: U32, +fs0: U32, +ae: U32, +fm: U32, +r: U32,
  hby: {Ro.Lose(O.Left(bx, 6n), U32.sub(ae, be)) == by : U32},
  +e: {Add.fin.of(fs0, diff, ax, ae, bx, be) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round()))),
    0, 0, St.V(o, ax, diff, by, be, rl, u2, w2, fs0, ae, fm), m), Ma.End(), 0, 0)):
  set.fm(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round())),
    ax, diff, by, be, rl, u2, w2, fs0, ae, fm,
    Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by)), {==},
    run.ord.fin.fe(o, m, ax, diff, bx, by, be, rl, u2, w2, fs0, ae,
      Me.Pick(diff, U32.sub(O.Left(ax, 6n), by), U32.add(O.Left(ax, 6n), by)), r, hby, {==}, e))

def run.ord.fin.lose(+o: St.Frame, +m: Mm.Buffers,
  +ax: U32, +diff: U32, +bx: U32, +be: U32, +rl: U32, +u: U32, +w: U32, +fs0: U32, +ae: U32, +fm: U32, +r: U32,
  +e: {Add.fin.of(fs0, diff, ax, ae, bx, be) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(
    Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
    Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round()))))),
    0, 0, St.V(o, ax, diff, bx, be, rl, u, w, fs0, ae, fm), m), Ma.End(), 0, 0)):
  set.yl(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Shl(Ma.Y(), 6),
    Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round())))),
    ax, diff, bx, be, rl, u, w, fs0, ae, fm, O.Left(bx, 6n), {==},
  Rr.lose.yl(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round()))),
    ax, diff, O.Left(bx, 6n), be, rl, u, w, fs0, ae, fm,
    Ma.Sub(Ma.V(Ma.FE()), Ma.YH()), U32.sub(ae, be), {==}, +u2 => +w2 =>
    run.ord.fin.fm(o, m, ax, diff, bx, Ro.Lose(O.Left(bx, 6n), U32.sub(ae, be)), be, rl, u2, w2, fs0, ae, fm, r, {==}, e)))

def run.ord.fin.of(+o: St.Frame, +m: Mm.Buffers,
  +a: U32, +xh: U32, +b: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs0: U32, +fe: U32, +fm: U32, +diff: U32, +r: U32,
  +hfs0: {Vi.Sig(a) == fs0 : U32}, +hdiff: {O.Right(U32.xor(a, b), 31n) == diff : U32},
  +e: {Add.fin(a, b) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(
    Ma.Let(Ma.XHi(), Ma.Shr(Ma.Xor(Ma.X(), Ma.Y()), 31),
    Ma.Digits(Ma.XL(), Ma.FE(),
    Ma.Digits(Ma.YL(), Ma.YHi(),
    Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
    Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round())))))))),
    0, 0, St.V(o, a, xh, b, yh, rl, u, w, fs0, fe, fm), m), Ma.End(), 0, 0)):
  set.xh(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Shr(Ma.Xor(Ma.X(), Ma.Y()), 31),
    Ma.Digits(Ma.XL(), Ma.FE(),
    Ma.Digits(Ma.YL(), Ma.YHi(),
    Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
    Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round()))))))),
    a, xh, b, yh, rl, u, w, fs0, fe, fm, diff, R.some(O.Right(U32.xor(a, b), 31n), diff, hdiff),
  run.digits.xl(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Digits(Ma.YL(), Ma.YHi(),
    Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
    Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round())))))),
    a, diff, b, yh, rl, u, w, fs0, fe, fm,
  run.digits.yl(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), o, m,
    Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
    Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)), Ma.Float.round()))))),
    Vi.DigV(a), diff, b, yh, rl, u, w, fs0, Vi.DigE(a), fm,
  run.ord.fin.lose(o, m, Vi.DigV(a), diff, Vi.DigV(b), Vi.DigE(b), rl, u, w, fs0, Vi.DigE(a), fm, r,
    Equal.trans(U32, Add.fin.of(fs0, diff, Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)), Add.fin(a, b), r,
      add.fin.eq(a, b, fs0, diff, hfs0, hdiff), e)))))

def run.ord.big.of(+o: St.Frame, +m: Mm.Buffers,
  +a: U32, +xh: U32, +b: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs0: U32, +fe: U32, +fm: U32, +bc: U32, +r: U32,
  +hfs0: {Vi.Sig(a) == fs0 : U32},
  +hbc: {U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(a))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))) == bc : U32},
  +e: {Add.big(a, b) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Run(
    Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))),
      Ma.Float.nan(), Ma.Float.inf(), Ma.End()},
    0, 0, St.V(o, a, xh, b, yh, rl, u, w, fs0, fe, fm), m), Ma.End(), 0, 0)):
  St.if.word(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)),
    Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))),
    Ma.Float.nan(), Ma.Float.inf(), Ma.End(),
    St.V(o, a, xh, b, yh, rl, u, w, fs0, fe, fm), m, bc,
    R.some(U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(a))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), bc, hbc),
    +y1 =>
      run.nan(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
        a, xh, b, yh, rl, u, w, fs0, fe, fm,
        St.ends(o, m, a, xh, b, yh, 2143289344, u, w, fs0, fe, fm, r,
          St.pick.yes(U32.is_ne(bc, 0), 2143289344, Ro.Round(fs0, 1000, 1), r, y1,
            Equal.trans(U32, Bool.pick(U32, U32.is_ne(bc, 0), 2143289344, Ro.Round(fs0, 1000, 1)), Add.big(a, b), r,
              add.big.eq(a, b, fs0, bc, hfs0, hbc), e)))),
    +y1 =>
      run.inf(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
        a, xh, b, yh, rl, u, w, fs0, fe, fm,
        St.after(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m, r,
          R.Run(Ma.Float.round(), 0, 0, St.V(o, a, xh, b, yh, rl, u, w, fs0, 1000, 1), m),
          Rr.round(o, m, a, xh, b, yh, rl, u, w, fs0, 1000, 1, r,
            St.pick.no(U32.is_ne(bc, 0), 2143289344, Ro.Round(fs0, 1000, 1), r, y1,
              Equal.trans(U32, Bool.pick(U32, U32.is_ne(bc, 0), 2143289344, Ro.Round(fs0, 1000, 1)), Add.big(a, b), r,
                add.big.eq(a, b, fs0, bc, hfs0, hbc), e))),
          +xl3 => +xh3 => +yl3 => +yh3 => +u3 => +w3 => +fs3 => +fe3 => +fm3 =>
            St.ends(o, m, xl3, xh3, yl3, yh3, r, u3, w3, fs3, fe3, fm3, r, {==}))))

def run.ord(+o: St.Frame, +m: Mm.Buffers, +a: U32, +xh: U32, +b: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fe: U32, +fm: U32, +r: U32, +e: {Add.ord(a, b) == r : U32}) ->
  St.Ends(o, m, r, R.Run(
    Sh.Code.if{Ma.Lt(Ma.Abs(Ma.X()), Ma.Inf()),
      Ma.Let(Ma.XHi(), Ma.Shr(Ma.Xor(Ma.X(), Ma.Y()), 31),
      Ma.Digits(Ma.XL(), Ma.FE(),
      Ma.Digits(Ma.YL(), Ma.YHi(),
      Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
      Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
      Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
      Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
      Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)),
      Ma.Float.round())))))))),
      Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))),
        Ma.Float.nan(), Ma.Float.inf(), Ma.End()},
      Ma.End()},
    0, 0, St.V(o, a, xh, b, yh, rl, u, w, Vi.Sig(a), fe, fm), m)):
  St.if.bit(e0 => St.Ends(o, m, r, e0), Ma.Lt(Ma.Abs(Ma.X()), Ma.Inf()),
    Ma.Let(Ma.XHi(), Ma.Shr(Ma.Xor(Ma.X(), Ma.Y()), 31),
    Ma.Digits(Ma.XL(), Ma.FE(),
    Ma.Digits(Ma.YL(), Ma.YHi(),
    Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
    Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
    Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
    Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
    Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)),
    Ma.Float.round())))))))),
    Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))),
      Ma.Float.nan(), Ma.Float.inf(), Ma.End()},
    Ma.End(), St.V(o, a, xh, b, yh, rl, u, w, Vi.Sig(a), fe, fm), m, U32.is_lt(Vi.Abs(a), 2139095040), {==},
    +y0 =>
      run.ord.fin.of(o, m, a, xh, b, yh, rl, u, w, Vi.Sig(a), fe, fm, O.Right(U32.xor(a, b), 31n), r, {==}, {==},
        St.pick.yes(U32.is_lt(Vi.Abs(a), 2139095040), Add.fin(a, b), Add.big(a, b), r, y0, e)),
    +y0 =>
      run.ord.big.of(o, m, a, xh, b, yh, rl, u, w, Vi.Sig(a), fe, fm,
        U32.or(Me.Bit(U32.is_lt(2139095040, Vi.Abs(a))), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), r,
        {==}, {==},
        St.pick.no(U32.is_lt(Vi.Abs(a), 2139095040), Add.fin(a, b), Add.big(a, b), r, y0, e)))

def add.ord.eq(+xl: U32, +yl: U32, +sw: U32, +a: U32, +b: U32,
  hsw: {Me.Bit(U32.is_lt(O.Left(xl, 1n), O.Left(yl, 1n))) == sw : U32},
  ha: {Me.Pick(sw, yl, xl) == a : U32},
  hb: {Me.Pick(sw, xl, yl) == b : U32}) ->
  {Add.ord(a, b) == Add(xl, yl) : U32}:
  %ha : {Add.ord(_, b) == Add(xl, yl) : U32}
  %hb : {Add.ord(Me.Pick(sw, yl, xl), _) == Add(xl, yl) : U32}
  %hsw : {Add.ord(Me.Pick(_, yl, xl), Me.Pick(_, xl, yl)) == Add(xl, yl) : U32}
  {==}

def run.add.steps(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +sw: U32, +a: U32, +b: U32,
  hsw: {Me.Bit(U32.is_lt(O.Left(xl, 1n), O.Left(yl, 1n))) == sw : U32},
  ha: {Me.Pick(sw, yl, xl) == a : U32},
  hb: {Me.Pick(sw, xl, yl) == b : U32},
  next: P(R.Run(c, 0, 0, St.V(o, a, xh, b, yh, rl, sw, xl, Vi.Sig(a), fe, fm), m))) ->
  P(R.Run(
    Ma.Let(Ma.U(), Ma.Lt(Ma.Shl(Ma.X(), 1), Ma.Shl(Ma.Y(), 1)),
    Ma.Let(Ma.W(), Ma.X(),
    Ma.Let(Ma.XL(), Ma.Pick(Ma.V(Ma.U()), Ma.Y(), Ma.X()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.V(Ma.U()), Ma.V(Ma.W()), Ma.Y()),
    Ma.Let(Ma.FS(), Ma.And(Ma.X(), Ma.Sign()), c))))),
    0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  set.u(P, o, m, Ma.Lt(Ma.Shl(Ma.X(), 1), Ma.Shl(Ma.Y(), 1)),
    Ma.Let(Ma.W(), Ma.X(), Ma.Let(Ma.XL(), Ma.Pick(Ma.V(Ma.U()), Ma.Y(), Ma.X()), Ma.Let(Ma.YL(), Ma.Pick(Ma.V(Ma.U()), Ma.V(Ma.W()), Ma.Y()), Ma.Let(Ma.FS(), Ma.And(Ma.X(), Ma.Sign()), c)))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, sw, R.some(Me.Bit(U32.is_lt(O.Left(xl, 1n), O.Left(yl, 1n))), sw, hsw),
  set.w(P, o, m, Ma.X(),
    Ma.Let(Ma.XL(), Ma.Pick(Ma.V(Ma.U()), Ma.Y(), Ma.X()), Ma.Let(Ma.YL(), Ma.Pick(Ma.V(Ma.U()), Ma.V(Ma.W()), Ma.Y()), Ma.Let(Ma.FS(), Ma.And(Ma.X(), Ma.Sign()), c))),
    xl, xh, yl, yh, rl, sw, w, fs, fe, fm, xl, {==},
  set.xl(P, o, m, Ma.Pick(Ma.V(Ma.U()), Ma.Y(), Ma.X()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.V(Ma.U()), Ma.V(Ma.W()), Ma.Y()), Ma.Let(Ma.FS(), Ma.And(Ma.X(), Ma.Sign()), c)),
    xl, xh, yl, yh, rl, sw, xl, fs, fe, fm, a, R.some(Me.Pick(sw, yl, xl), a, ha),
  set.yl(P, o, m, Ma.Pick(Ma.V(Ma.U()), Ma.V(Ma.W()), Ma.Y()),
    Ma.Let(Ma.FS(), Ma.And(Ma.X(), Ma.Sign()), c),
    a, xh, yl, yh, rl, sw, xl, fs, fe, fm, b, R.some(Me.Pick(sw, xl, yl), b, hb),
  set.fs(P, o, m, Ma.And(Ma.X(), Ma.Sign()), c,
    a, xh, b, yh, rl, sw, xl, fs, fe, fm, Vi.Sig(a), {==},
  next)))))

def run.add.of(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +sw: U32, +a: U32, +b: U32, +r: U32,
  +hsw: {Me.Bit(U32.is_lt(O.Left(xl, 1n), O.Left(yl, 1n))) == sw : U32},
  +ha: {Me.Pick(sw, yl, xl) == a : U32},
  +hb: {Me.Pick(sw, xl, yl) == b : U32},
  +e: {Add(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.add(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(e0 => St.Ends(o, m, r, e0),
    Ma.Let(Ma.U(), Ma.Lt(Ma.Shl(Ma.X(), 1), Ma.Shl(Ma.Y(), 1)),
    Ma.Let(Ma.W(), Ma.X(),
    Ma.Let(Ma.XL(), Ma.Pick(Ma.V(Ma.U()), Ma.Y(), Ma.X()),
    Ma.Let(Ma.YL(), Ma.Pick(Ma.V(Ma.U()), Ma.V(Ma.W()), Ma.Y()),
    Ma.Let(Ma.FS(), Ma.And(Ma.X(), Ma.Sign()),
      Sh.Code.if{Ma.Lt(Ma.Abs(Ma.X()), Ma.Inf()),
        Ma.Let(Ma.XHi(), Ma.Shr(Ma.Xor(Ma.X(), Ma.Y()), 31),
        Ma.Digits(Ma.XL(), Ma.FE(),
        Ma.Digits(Ma.YL(), Ma.YHi(),
        Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
        Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
        Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
        Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
        Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)),
        Ma.Float.round())))))))),
        Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))),
          Ma.Float.nan(), Ma.Float.inf(), Ma.End()},
        Ma.End()}))))),
    Ma.Float.add(), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
    run.add.steps(e0 => St.Ends(o, m, r, e0), o, m,
      Sh.Code.if{Ma.Lt(Ma.Abs(Ma.X()), Ma.Inf()),
        Ma.Let(Ma.XHi(), Ma.Shr(Ma.Xor(Ma.X(), Ma.Y()), 31),
        Ma.Digits(Ma.XL(), Ma.FE(),
        Ma.Digits(Ma.YL(), Ma.YHi(),
        Ma.Let(Ma.YL(), Ma.Shl(Ma.Y(), 6),
        Ma.Lose(Ma.YL(), Ma.Sub(Ma.V(Ma.FE()), Ma.YH()),
        Ma.Let(Ma.FM(), Ma.Pick(Ma.XH(), Ma.Sub(Ma.Shl(Ma.X(), 6), Ma.Y()), Ma.Add(Ma.Shl(Ma.X(), 6), Ma.Y())),
        Ma.Let(Ma.FE(), Ma.Add(Ma.V(Ma.FE()), Ma.K(2)),
        Ma.Let(Ma.FS(), Ma.Pick(Ma.Join(Ma.V(Ma.FM()), Ma.Eq(Ma.XH(), Ma.K(0))), Ma.V(Ma.FS()), Ma.K(0)),
        Ma.Float.round())))))))),
        Sh.Code.if{Ma.Join(Ma.Lt(Ma.Inf(), Ma.Abs(Ma.X())), Ma.And(Ma.Eq(Ma.Abs(Ma.Y()), Ma.Inf()), Ma.Ne(Ma.X(), Ma.Y()))),
          Ma.Float.nan(), Ma.Float.inf(), Ma.End()},
        Ma.End()},
      xl, xh, yl, yh, rl, u, w, fs, fe, fm, sw, a, b, hsw, ha, hb,
      run.ord(o, m, a, xh, b, yh, rl, sw, xl, fe, fm, r,
        Equal.trans(U32, Add.ord(a, b), Add(xl, yl), r, add.ord.eq(xl, yl, sw, a, b, hsw, ha, hb), e))))

def run.add.sw(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +sw: U32, +r: U32, hsw: {Me.Bit(U32.is_lt(O.Left(xl, 1n), O.Left(yl, 1n))) == sw : U32}, +e: {Add(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.add(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.add.of(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, sw, Me.Pick(sw, yl, xl), Me.Pick(sw, xl, yl), r, hsw, {==}, {==}, e)

def run.add(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +e: {Add(xl, yl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.add(), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.add.sw(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, Me.Bit(U32.is_lt(O.Left(xl, 1n), O.Left(yl, 1n))), r, {==}, e)

# Bitwise and word helpers
# ------------------------

def xor.zero.w(n: Nat, w: Word(n)) -> {Word.xor(n, w, Word.zero(n)) == w : Word(n)}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n++p WCon{False{}, +t}:
      W.con.eq(p, False{}, Word.xor(p, t, Word.zero(p)), t, xor.zero.w(p, t))
    case 1n++p WCon{True{}, +t}:
      W.con.eq(p, True{}, Word.xor(p, t, Word.zero(p)), t, xor.zero.w(p, t))

def xor.zero(x: U32) -> {U32.xor(x, 0) == x : U32}:
  match x:
    case U32{+w}:
      Equal.cong(Word(Nms.n32()), U32, v => U32{v}, Word.xor(Nms.n32(), w, Word.zero(Nms.n32())), w, xor.zero.w(Nms.n32(), w))

def cat.assoc23(f: Word(Nms.n23()), +e: Word(8n), +z: Word(1n)) ->
  {W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, z)) == W.cat(Nms.n31(), 1n, W.cat(Nms.n23(), 8n, f, e), z) : Word(Nms.n32())}:
  match f:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def msb.cat31(w: Word(Nms.n31()), +s: Bool) -> {Sd.Word.msb(Nms.n32(), W.cat(Nms.n31(), 1n, w, WCon{s, WNil{}})) == s : Bool}:
  match w:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def xor.true(s: Bool) -> {Bool.xor(s, True{}) == Bool.not(s) : Bool}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def neg.parts(+s: Bool, +f: Word(Nms.n23()), +e: Word(8n)) ->
  {Word.xor(Nms.n32(), W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}})), W.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{True{}, WNil{}})) ==
    Fl.Float.neg(Nms.n23(), 8n, W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(Nms.n32())}:
  +m = W.cat(Nms.n23(), 8n, f, e)
  +ca = cat.assoc23(f, e, WCon{s, WNil{}})
  %Equal.sym(Word(Nms.n32()), W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}})), W.cat(Nms.n31(), 1n, m, WCon{s, WNil{}}), ca) :
    {Word.xor(Nms.n32(), _, W.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{True{}, WNil{}})) == Fl.Float.neg(Nms.n23(), 8n, W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(Nms.n32())}
  %Equal.sym(Word(Nms.n32()), Word.xor(Nms.n32(), W.cat(Nms.n31(), 1n, m, WCon{s, WNil{}}), W.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{True{}, WNil{}})),
    W.cat(Nms.n31(), 1n, Word.xor(Nms.n31(), m, Word.zero(Nms.n31())), WCon{Bool.xor(s, True{}), WNil{}}),
    W.xor.cat(Nms.n31(), 1n, m, Word.zero(Nms.n31()), WCon{s, WNil{}}, WCon{True{}, WNil{}})) : {_ == Fl.Float.neg(Nms.n23(), 8n, W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(Nms.n32())}
  %Equal.sym(Word(Nms.n31()), Word.xor(Nms.n31(), m, Word.zero(Nms.n31())), m, xor.zero.w(Nms.n31(), m)) :
    {W.cat(Nms.n31(), 1n, _, WCon{Bool.xor(s, True{}), WNil{}}) == Fl.Float.neg(Nms.n23(), 8n, W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(Nms.n32())}
  %Equal.sym(Bool, Bool.xor(s, True{}), Bool.not(s), xor.true(s)) :
    {W.cat(Nms.n31(), 1n, m, WCon{_, WNil{}}) == Fl.Float.neg(Nms.n23(), 8n, W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) : Word(Nms.n32())}
  %Equal.sym(Word(Nms.n23()) & Word(9n), Sd.Word.split(Nms.n23(), 9n, W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))), (f, W.cat(8n, 1n, e, WCon{s, WNil{}})), Cl.low.is(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))) :
    {W.cat(Nms.n31(), 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.with_sign(Nms.n23(), 8n, Fl.Float.unpack.of(Nms.n23(), 8n, _), Bool.not(Sd.Word.msb(Nms.n32(), W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))))) : Word(Nms.n32())}
  %Equal.sym(Word(8n) & Word(1n), Sd.Word.split(8n, 1n, W.cat(8n, 1n, e, WCon{s, WNil{}})), (e, WCon{s, WNil{}}), Cl.low.is(8n, 1n, e, WCon{s, WNil{}})) :
    {W.cat(Nms.n31(), 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.with_sign(Nms.n23(), 8n, Fl.Float.unpack.sign(Nms.n23(), 8n, f, _), Bool.not(Sd.Word.msb(Nms.n32(), W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}}))))) : Word(Nms.n32())}
  %Equal.sym(Word(Nms.n32()), W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, WCon{s, WNil{}})), W.cat(Nms.n31(), 1n, m, WCon{s, WNil{}}), ca) :
    {W.cat(Nms.n31(), 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.pack(Nms.n23(), 8n, Bool.not(Sd.Word.msb(Nms.n32(), _)), m) : Word(Nms.n32())}
  %Equal.sym(Bool, Sd.Word.msb(Nms.n32(), W.cat(Nms.n31(), 1n, m, WCon{s, WNil{}})), s, msb.cat31(m, s)) :
    {W.cat(Nms.n31(), 1n, m, WCon{Bool.not(s), WNil{}}) == Fl.Float.pack(Nms.n23(), 8n, Bool.not(_), m) : Word(Nms.n32())}
  Equal.sym(Word(Nms.n32()), Fl.Float.pack(Nms.n23(), 8n, Bool.not(s), m), W.cat(Nms.n31(), 1n, m, WCon{Bool.not(s), WNil{}}), Fi.pack(Bool.not(s), m))

def neg.sign(b: Word(1n), +f: Word(Nms.n23()), +e: Word(8n)) ->
  {Word.xor(Nms.n32(), W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, b)), W.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{True{}, WNil{}})) ==
    Fl.Float.neg(Nms.n23(), 8n, W.cat(Nms.n23(), 9n, f, W.cat(8n, 1n, e, b))) : Word(Nms.n32())}:
  match b:
    case WCon{+s, WNil{}}:
      neg.parts(s, f, e)

def neg.word(y: U32) -> {Me.Word.of(U32.xor(y, 2147483648)) == Fl.Float.neg(Nms.n23(), 8n, Me.Word.of(y)) : Word(Nms.n32())}:
  match y:
    case U32{+w}:
      %W.cat.eta(Nms.n23(), 9n, w) : {Word.xor(Nms.n32(), _, W.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{True{}, WNil{}})) == Fl.Float.neg(Nms.n23(), 8n, _) : Word(Nms.n32())}
      %W.cat.eta(8n, 1n, Sd.Word.high(Nms.n23(), 9n, w)) : {Word.xor(Nms.n32(), W.cat(Nms.n23(), 9n, Sd.Word.low(Nms.n23(), 9n, w), _), W.cat(Nms.n31(), 1n, Word.zero(Nms.n31()), WCon{True{}, WNil{}})) == Fl.Float.neg(Nms.n23(), 8n, W.cat(Nms.n23(), 9n, Sd.Word.low(Nms.n23(), 9n, w), _)) : Word(Nms.n32())}
      neg.sign(Sd.Word.high(8n, 1n, Sd.Word.high(Nms.n23(), 9n, w)), Sd.Word.low(Nms.n23(), 9n, w), Sd.Word.low(8n, 1n, Sd.Word.high(Nms.n23(), 9n, w)))

# Shift left by 1 compares magnitudes
def shl1.put31(+c: Bool, lo: Word(Nms.n31()), +s: Bool) -> {Word.shl.put(Nms.n32(), c, W.cat(Nms.n31(), 1n, lo, WCon{s, WNil{}})) == WCon{c, lo} : Word(Nms.n32())}:
  match lo:
    case WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WCon{_, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def shl1.cmp.parts(+lx: Word(Nms.n31()), +sx: Bool, +ly: Word(Nms.n31()), +sy: Bool) ->
  {U32.is_lt(O.Left(U32{W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})}, 1n), O.Left(U32{W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})}, 1n)) ==
    U32.is_lt(Vi.Abs(U32{W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})}), Vi.Abs(U32{W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})})) : Bool}:
  %Equal.sym(Word(Nms.n32()), Word.shl(Nms.n32(), W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})), WCon{False{}, lx},
    Equal.trans(Word(Nms.n32()), Word.shl(Nms.n32(), W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})), Word.shl.put(Nms.n32(), False{}, W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})), WCon{False{}, lx},
      Q.shl.put(Nms.n32(), W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})), shl1.put31(False{}, lx, sx))) :
    {U32.is_lt(U32{_}, O.Left(U32{W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})}, 1n)) == U32.is_lt(Vi.Abs(U32{W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})}), Vi.Abs(U32{W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})})) : Bool}
  %Equal.sym(Word(Nms.n32()), Word.shl(Nms.n32(), W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})), WCon{False{}, ly},
    Equal.trans(Word(Nms.n32()), Word.shl(Nms.n32(), W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})), Word.shl.put(Nms.n32(), False{}, W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})), WCon{False{}, ly},
      Q.shl.put(Nms.n32(), W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})), shl1.put31(False{}, ly, sy))) :
    {U32.is_lt(U32{WCon{False{}, lx}}, U32{_}) == U32.is_lt(Vi.Abs(U32{W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}})}), Vi.Abs(U32{W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})})) : Bool}
  %Equal.sym(Word(Nms.n32()), Word.and(Nms.n32(), W.cat(Nms.n31(), 1n, lx, WCon{sx, WNil{}}), W.cat(Nms.n31(), 1n, W.ones(Nms.n31()), WCon{False{}, WNil{}})), W.cat(Nms.n31(), 1n, lx, WCon{False{}, WNil{}}),
    W.mask.low(Nms.n31(), 1n, lx, WCon{sx, WNil{}})) :
    {Cmp.is_lt(Word.cmp.fin(False{}, False{}, Word.cmp(Nms.n31(), lx, ly))) == U32.is_lt(U32{_}, Vi.Abs(U32{W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}})})) : Bool}
  %Equal.sym(Word(Nms.n32()), Word.and(Nms.n32(), W.cat(Nms.n31(), 1n, ly, WCon{sy, WNil{}}), W.cat(Nms.n31(), 1n, W.ones(Nms.n31()), WCon{False{}, WNil{}})), W.cat(Nms.n31(), 1n, ly, WCon{False{}, WNil{}}),
    W.mask.low(Nms.n31(), 1n, ly, WCon{sy, WNil{}})) :
    {Cmp.is_lt(Word.cmp.fin(False{}, False{}, Word.cmp(Nms.n31(), lx, ly))) == U32.is_lt(U32{W.cat(Nms.n31(), 1n, lx, WCon{False{}, WNil{}})}, U32{_}) : Bool}
  %Equal.sym(Cmp, Word.cmp(Nms.n32(), W.cat(Nms.n31(), 1n, lx, WCon{False{}, WNil{}}), W.cat(Nms.n31(), 1n, ly, WCon{False{}, WNil{}})), W.seq(EQ{}, Word.cmp(Nms.n31(), lx, ly)),
    W.cmp.cat(Nms.n31(), 1n, lx, ly, WCon{False{}, WNil{}}, WCon{False{}, WNil{}})) :
    {Cmp.is_lt(Word.cmp.fin(False{}, False{}, Word.cmp(Nms.n31(), lx, ly))) == Cmp.is_lt(_) : Bool}
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), Word.cmp.fin(False{}, False{}, Word.cmp(Nms.n31(), lx, ly)), Word.cmp(Nms.n31(), lx, ly), Q.fin.same(False{}, Word.cmp(Nms.n31(), lx, ly)))

def shl1.cmp.hi(+lx: Word(Nms.n31()), bx: Word(1n), +ly: Word(Nms.n31()), by: Word(1n)) ->
  {U32.is_lt(O.Left(U32{W.cat(Nms.n31(), 1n, lx, bx)}, 1n), O.Left(U32{W.cat(Nms.n31(), 1n, ly, by)}, 1n)) ==
    U32.is_lt(Vi.Abs(U32{W.cat(Nms.n31(), 1n, lx, bx)}), Vi.Abs(U32{W.cat(Nms.n31(), 1n, ly, by)})) : Bool}:
  match bx by:
    case WCon{+sx, WNil{}} WCon{+sy, WNil{}}:
      shl1.cmp.parts(lx, sx, ly, sy)

def shl1.cmp(x: U32, y: U32) -> {U32.is_lt(O.Left(x, 1n), O.Left(y, 1n)) == U32.is_lt(Vi.Abs(x), Vi.Abs(y)) : Bool}:
  match x y:
    case U32{+wx} U32{+wy}:
      %W.cat.eta(Nms.n31(), 1n, wx) : {U32.is_lt(O.Left(U32{_}, 1n), O.Left(U32{wy}, 1n)) == U32.is_lt(Vi.Abs(U32{_}), Vi.Abs(U32{wy})) : Bool}
      %W.cat.eta(Nms.n31(), 1n, wy) : {U32.is_lt(O.Left(U32{W.cat(Nms.n31(), 1n, Sd.Word.low(Nms.n31(), 1n, wx), Sd.Word.high(Nms.n31(), 1n, wx))}, 1n), O.Left(U32{_}, 1n)) == U32.is_lt(Vi.Abs(U32{W.cat(Nms.n31(), 1n, Sd.Word.low(Nms.n31(), 1n, wx), Sd.Word.high(Nms.n31(), 1n, wx))}), Vi.Abs(U32{_})) : Bool}
      shl1.cmp.hi(Sd.Word.low(Nms.n31(), 1n, wx), Sd.Word.high(Nms.n31(), 1n, wx), Sd.Word.low(Nms.n31(), 1n, wy), Sd.Word.high(Nms.n31(), 1n, wy))

# Sign xor shift right 31
def sign.xor(+sa: Bool, +ma: Nat, +sb: Bool, +mb: Nat) -> {O.Right(U32.xor(Vi.X(sa, ma), Vi.X(sb, mb)), Nms.n31()) == Me.Bit(Bool.xor(sa, sb)) : U32}:
  %Equal.sym(Word(Nms.n32()), Word.xor(Nms.n32(), Fi.Float(sa, ma), Fi.Float(sb, mb)), W.cat(Nms.n31(), 1n, Word.xor(Nms.n31(), N.from(Nms.n31(), ma), N.from(Nms.n31(), mb)), WCon{Bool.xor(sa, sb), WNil{}}),
    W.xor.cat(Nms.n31(), 1n, N.from(Nms.n31(), ma), N.from(Nms.n31(), mb), WCon{sa, WNil{}}, WCon{sb, WNil{}})) : {O.Right(U32{_}, Nms.n31()) == Me.Bit(Bool.xor(sa, sb)) : U32}
  Cm.shr31.bit(Bool.xor(sa, sb), Word.xor(Nms.n31(), N.from(Nms.n31(), ma), N.from(Nms.n31(), mb)))

# Commutativity of Float32.add
# ----------------------------

def Cmp.flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def fin.flip(x: Bool, y: Bool, c: Cmp) -> {Word.cmp.fin(y, x, Cmp.flip(c)) == Cmp.flip(Word.cmp.fin(x, y, c)) : Cmp}:
  match x y c:
    case False{} False{} LT{}:
      {==}
    case False{} False{} EQ{}:
      {==}
    case False{} False{} GT{}:
      {==}
    case False{} True{} LT{}:
      {==}
    case False{} True{} EQ{}:
      {==}
    case False{} True{} GT{}:
      {==}
    case True{} False{} LT{}:
      {==}
    case True{} False{} EQ{}:
      {==}
    case True{} False{} GT{}:
      {==}
    case True{} True{} LT{}:
      {==}
    case True{} True{} EQ{}:
      {==}
    case True{} True{} GT{}:
      {==}

def word.cmp.flip(n: Nat, a: Word(n), b: Word(n)) -> {Word.cmp(n, b, a) == Cmp.flip(Word.cmp(n, a, b)) : Cmp}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{+x, +t} WCon{+y, +u}:
      Equal.trans(Cmp, Word.cmp.fin(y, x, Word.cmp(p, u, t)), Word.cmp.fin(y, x, Cmp.flip(Word.cmp(p, t, u))), Cmp.flip(Word.cmp.fin(x, y, Word.cmp(p, t, u))),
        Equal.cong(Cmp, Cmp, c => Word.cmp.fin(y, x, c), Word.cmp(p, u, t), Cmp.flip(Word.cmp(p, t, u)), word.cmp.flip(p, t, u)),
        fin.flip(x, y, Word.cmp(p, t, u)))

def u32.cmp.flip(a: U32, b: U32) -> {U32.cmp(b, a) == Cmp.flip(U32.cmp(a, b)) : Cmp}:
  match a b:
    case U32{+x} U32{+y}:
      word.cmp.flip(Nms.n32(), x, y)

def word.add.comm(+n: Nat, +a: Word(n), +b: Word(n)) -> {Word.add(n, a, b) == Word.add(n, b, a) : Word(n)}:
  %Q.inc.to(n, a) : {Word.add(n, _, b) == Word.add(n, b, _) : Word(n)}
  %Q.inc.to(n, b) : {Word.add(n, N.from(n, N.to(n, a)), _) == Word.add(n, _, N.from(n, N.to(n, a))) : Word(n)}
  %Equal.sym(Word(n), Word.add(n, N.from(n, N.to(n, a)), N.from(n, N.to(n, b))), N.from(n, Nat.add(N.to(n, a), N.to(n, b))), N.add(N.to(n, a), N.to(n, b), n)) : {_ == Word.add(n, N.from(n, N.to(n, b)), N.from(n, N.to(n, a))) : Word(n)}
  %Equal.sym(Word(n), Word.add(n, N.from(n, N.to(n, b)), N.from(n, N.to(n, a))), N.from(n, Nat.add(N.to(n, b), N.to(n, a))), N.add(N.to(n, b), N.to(n, a), n)) : {N.from(n, Nat.add(N.to(n, a), N.to(n, b))) == _ : Word(n)}
  Equal.cong(Nat, Word(n), k => N.from(n, k), Nat.add(N.to(n, a), N.to(n, b)), Nat.add(N.to(n, b), N.to(n, a)), K.add.comm(N.to(n, a), N.to(n, b)))

def sum.diff.comm(+n: Nat, c: Cmp, sa: Bool, sb: Bool, +a: Word(1n+n), +b: Word(1n+n), +q: U32, +hc: {Word.cmp(1n+n, a, b) == c : Cmp}) ->
  {Fl.Float.sum.diff(n, c, sa, sb, a, b, q) == Fl.Float.sum.diff(n, Cmp.flip(c), sb, sa, b, a, q) : Fl.Float.Real<1n+n>}:
  match c:
    case GT{}:
      {==}
    case LT{}:
      {==}
    case EQ{}:
      {==}

def sum.eq.comm(+n: Nat, sa: Bool, sb: Bool, +a: Word(1n+n), +b: Word(1n+n), +q: U32) ->
  {Fl.Float.sum.signed(n, Bool.xor(sa, sb), sa, sb, a, b, q) == Fl.Float.sum.signed(n, Bool.xor(sb, sa), sb, sa, b, a, q) : Fl.Float.Real<1n+n>}:
  match sa sb:
    case False{} False{}:
      Equal.cong(Word(1n+n), Fl.Float.Real<1n+n>, w => Fl.Float.Real{False{}, w, q}, Word.add(1n+n, a, b), Word.add(1n+n, b, a), word.add.comm(1n+n, a, b))
    case True{} True{}:
      Equal.cong(Word(1n+n), Fl.Float.Real<1n+n>, w => Fl.Float.Real{True{}, w, q}, Word.add(1n+n, a, b), Word.add(1n+n, b, a), word.add.comm(1n+n, a, b))
    case False{} True{}:
      %Equal.sym(Cmp, Word.cmp(1n+n, b, a), Cmp.flip(Word.cmp(1n+n, a, b)), word.cmp.flip(1n+n, a, b)) :
        {Fl.Float.sum.diff(n, Word.cmp(1n+n, a, b), False{}, True{}, a, b, q) == Fl.Float.sum.diff(n, _, True{}, False{}, b, a, q) : Fl.Float.Real<1n+n>}
      sum.diff.comm(n, Word.cmp(1n+n, a, b), False{}, True{}, a, b, q, {==})
    case True{} False{}:
      %Equal.sym(Cmp, Word.cmp(1n+n, b, a), Cmp.flip(Word.cmp(1n+n, a, b)), word.cmp.flip(1n+n, a, b)) :
        {Fl.Float.sum.diff(n, Word.cmp(1n+n, a, b), True{}, False{}, a, b, q) == Fl.Float.sum.diff(n, _, False{}, True{}, b, a, q) : Fl.Float.Real<1n+n>}
      sum.diff.comm(n, Word.cmp(1n+n, a, b), True{}, False{}, a, b, q, {==})

def min0.if(b: Bool, +u: U32, h: {U32.is_lt(0, u) == b : Bool}) -> {Bool.pick(U32, b, 0, u) == 0 : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      %Equal.sym(U32, u, Gr.U(U32.to_nat(u)), Nu.of(u)) : {_ == 0 : U32}
      +h2 = {(%Nu.lt(0n, U32.to_nat(u), {==}, Nu.to.fits(u)) : {_ == False{} : Bool};
             %Nu.of(u) : {U32.is_lt(0, _) == False{} : Bool}; h) : {Nat.is_lt(0n, U32.to_nat(u)) == False{} : Bool}}
      %Equal.sym(Nat, U32.to_nat(u), 0n, K.le.zero(U32.to_nat(u), K.lt.not(0n, U32.to_nat(u), h2))) : {Gr.U(_) == 0 : U32}
      {==}

def min0(u: U32) -> {U32.min(0, u) == 0 : U32}:
  match u:
    case U32{+w}:
      min0.if(U32.is_lt(0, U32{w}), U32{w}, {==})

def sum.of.comm.c(+n: Nat, c: Cmp, +sa: Bool, +ga: Word(n), +qa: U32, +sb: Bool, +gb: Word(n), +qb: U32, +hc: {U32.cmp(qa, qb) == c : Cmp}) ->
  {Fl.Float.sum.of(n, Fl.Float.Real{sa, ga, qa}, Fl.Float.Real{sb, gb, qb}) == Fl.Float.sum.of(n, Fl.Float.Real{sb, gb, qb}, Fl.Float.Real{sa, ga, qa}) : Fl.Float.Real<1n+n>}:
  match c:
    case GT{}:
      +hf = Equal.trans(Cmp, U32.cmp(qb, qa), Cmp.flip(U32.cmp(qa, qb)), LT{}, u32.cmp.flip(qa, qb), Equal.cong(Cmp, Cmp, k => Cmp.flip(k), U32.cmp(qa, qb), GT{}, hc))
      %Equal.sym(Cmp, U32.cmp(qa, qb), GT{}, hc) :
        {Fl.Float.sum.order(Cmp.is_ge(_), n, sa, ga, qa, sb, gb, qb) ==
         Fl.Float.sum.order(U32.is_ge(qb, qa), n, sb, gb, qb, sa, ga, qa) : Fl.Float.Real<1n+n>}
      %Equal.sym(Cmp, U32.cmp(qb, qa), LT{}, hf) :
        {Fl.Float.sum.align(n, sa, ga, qa, sb, gb, qb) == Fl.Float.sum.order(Cmp.is_ge(_), n, sb, gb, qb, sa, ga, qa) : Fl.Float.Real<1n+n>}
      {==}
    case LT{}:
      +hf = Equal.trans(Cmp, U32.cmp(qb, qa), Cmp.flip(U32.cmp(qa, qb)), GT{}, u32.cmp.flip(qa, qb), Equal.cong(Cmp, Cmp, k => Cmp.flip(k), U32.cmp(qa, qb), LT{}, hc))
      %Equal.sym(Cmp, U32.cmp(qa, qb), LT{}, hc) :
        {Fl.Float.sum.order(Cmp.is_ge(_), n, sa, ga, qa, sb, gb, qb) ==
         Fl.Float.sum.order(U32.is_ge(qb, qa), n, sb, gb, qb, sa, ga, qa) : Fl.Float.Real<1n+n>}
      %Equal.sym(Cmp, U32.cmp(qb, qa), GT{}, hf) :
        {Fl.Float.sum.align(n, sb, gb, qb, sa, ga, qa) == Fl.Float.sum.order(Cmp.is_ge(_), n, sb, gb, qb, sa, ga, qa) : Fl.Float.Real<1n+n>}
      {==}
    case EQ{}:
      +eq = Q.eq.of(qa, qb, Equal.cong(Cmp, Bool, k => Cmp.is_eq(k), U32.cmp(qa, qb), EQ{}, hc))
      %eq :
        {Fl.Float.sum.of(n, Fl.Float.Real{sa, ga, qa}, Fl.Float.Real{sb, gb, _}) == Fl.Float.sum.of(n, Fl.Float.Real{sb, gb, _}, Fl.Float.Real{sa, ga, qa}) : Fl.Float.Real<1n+n>}
      %Equal.sym(Bool, U32.is_ge(qa, qa), True{}, Equal.cong(Cmp, Bool, k => Cmp.is_ge(k), U32.cmp(qa, qa), EQ{}, (%Equal.sym(U32, qa, qb, eq) : {U32.cmp(qa, _) == EQ{} : Cmp}; hc))) :
        {Fl.Float.sum.order(_, n, sa, ga, qa, sb, gb, qa) ==
         Fl.Float.sum.order(_, n, sb, gb, qa, sa, ga, qa) : Fl.Float.Real<1n+n>}
      %Equal.sym(U32, U32.sub(qa, qa), 0, Gr.eq([], [qa], Gr.G.s{Gr.G.v{0n}, Gr.G.v{0n}}, Gr.G.k{0}, {==})) :
        {Fl.Float.sum.signed(n, Bool.xor(sa, sb), sa, sb, Sd.Word.resize(n, 1n+n, ga), Fl.Float.shr_jam(U32.to_nat(U32.min(_, U32.from_nat(1n+n))), 1n+n, Sd.Word.resize(n, 1n+n, gb)), qa) ==
         Fl.Float.sum.signed(n, Bool.xor(sb, sa), sb, sa, Sd.Word.resize(n, 1n+n, gb), Fl.Float.shr_jam(U32.to_nat(U32.min(_, U32.from_nat(1n+n))), 1n+n, Sd.Word.resize(n, 1n+n, ga)), qa) : Fl.Float.Real<1n+n>}
      %Equal.sym(U32, U32.min(0, U32.from_nat(1n+n)), 0, min0(U32.from_nat(1n+n))) :
        {Fl.Float.sum.signed(n, Bool.xor(sa, sb), sa, sb, Sd.Word.resize(n, 1n+n, ga), Fl.Float.shr_jam(U32.to_nat(_), 1n+n, Sd.Word.resize(n, 1n+n, gb)), qa) ==
         Fl.Float.sum.signed(n, Bool.xor(sb, sa), sb, sa, Sd.Word.resize(n, 1n+n, gb), Fl.Float.shr_jam(U32.to_nat(_), 1n+n, Sd.Word.resize(n, 1n+n, ga)), qa) : Fl.Float.Real<1n+n>}
      sum.eq.comm(n, sa, sb, Sd.Word.resize(n, 1n+n, ga), Sd.Word.resize(n, 1n+n, gb), qa)

def sum.of.comm(+n: Nat, x: Fl.Float.Real<n>, y: Fl.Float.Real<n>) -> {Fl.Float.sum.of(n, x, y) == Fl.Float.sum.of(n, y, x) : Fl.Float.Real<1n+n>}:
  match x y:
    case Fl.Float.Real{+sa, +ga, +qa} Fl.Float.Real{+sb, +gb, +qb}:
      sum.of.comm.c(n, U32.cmp(qa, qb), sa, ga, qa, sb, gb, qb, {==})

def sum.comm(+n: Nat, x: Fl.Float.Real<n>, y: Fl.Float.Real<n>) -> {Fl.Float.sum(n, x, y) == Fl.Float.sum(n, y, x) : Fl.Float.Real<1n+n>}:
  match x y:
    case Fl.Float.Real{sa, ga, qa} Fl.Float.Real{sb, gb, qb}:
      sum.of.comm(n, Fl.Float.normalize(n, n, sa, ga, qa), Fl.Float.normalize(n, n, sb, gb, qb))

def class.add.comm(a: Fl.Float.Class<Nms.n24()>, b: Fl.Float.Class<Nms.n24()>) ->
  {Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), a, b)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), b, a)) : U32}:
  match a b:
    case Fl.Float.Class.nan{_} Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.nan{_} Fl.Float.Class.inf{_}: {==}
    case Fl.Float.Class.nan{_} Fl.Float.Class.zero{_}: {==}
    case Fl.Float.Class.nan{_} Fl.Float.Class.num{_}: {==}
    case Fl.Float.Class.inf{_} Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.zero{_} Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.num{_} Fl.Float.Class.nan{_}: {==}
    case Fl.Float.Class.inf{True{}} Fl.Float.Class.inf{True{}}: {==}
    case Fl.Float.Class.inf{True{}} Fl.Float.Class.inf{False{}}: {==}
    case Fl.Float.Class.inf{False{}} Fl.Float.Class.inf{True{}}: {==}
    case Fl.Float.Class.inf{False{}} Fl.Float.Class.inf{False{}}: {==}
    case Fl.Float.Class.inf{_} Fl.Float.Class.zero{_}: {==}
    case Fl.Float.Class.inf{_} Fl.Float.Class.num{_}: {==}
    case Fl.Float.Class.zero{_} Fl.Float.Class.inf{_}: {==}
    case Fl.Float.Class.num{_} Fl.Float.Class.inf{_}: {==}
    case Fl.Float.Class.zero{True{}} Fl.Float.Class.zero{True{}}: {==}
    case Fl.Float.Class.zero{True{}} Fl.Float.Class.zero{False{}}: {==}
    case Fl.Float.Class.zero{False{}} Fl.Float.Class.zero{True{}}: {==}
    case Fl.Float.Class.zero{False{}} Fl.Float.Class.zero{False{}}: {==}
    case Fl.Float.Class.zero{_} Fl.Float.Class.num{_}: {==}
    case Fl.Float.Class.num{_} Fl.Float.Class.zero{_}: {==}
    case Fl.Float.Class.num{+x} Fl.Float.Class.num{+y}:
      Equal.cong(Fl.Float.Real<Nms.n28()>, U32, z => Mt.Out(Nms.n28(), Fl.Float.Class.num{z}),
        Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), x, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), y, Nms.n27())),
        Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), y, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), x, Nms.n27())),
        sum.comm(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), x, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), y, Nms.n27())))

def add.comm(+x: U32, +y: U32) -> {U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} == U32{F32.Float32.add(Me.Word.of(y), Me.Word.of(x))} : U32}:
  class.add.comm(Cl.Class(Me.Word.of(x)), Cl.Class(Me.Word.of(y)))

# Nat, Fits and Lose arithmetic
# -----------------------------

def double.sub(a: Nat, b: Nat) -> Dg.Eq(Nat.sub(Nat.double(a), Nat.double(b)), Nat.double(Nat.sub(a, b))):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      double.sub(p, q)

def times2.sub(k: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.sub(Q.times2(k, a), Q.times2(k, b)), Q.times2(k, Nat.sub(a, b))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %double.sub(a, b) : Dg.Eq(Nat.sub(Q.times2(p, Nat.double(a)), Q.times2(p, Nat.double(b))), Q.times2(p, _))
      times2.sub(p, Nat.double(a), Nat.double(b))

def times2.lt(k: Nat, +b: Nat, +a: Nat, +h: Li.Le(1n+b, a)) -> Li.Le(1n+Q.times2(k, b), Q.times2(k, a)):
  match k:
    case 0n:
      h
    case 1n+p:
      times2.lt(p, Nat.double(b), Nat.double(a), Li.le([b, a], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (h, (h, Unit{})), {==}))

def lose.zero.nat(k: Nat) -> Dg.Eq(Dg.Lose(k, 0n), 0n):
  match k:
    case 0n:
      {==}
    case 1n+p:
      lose.zero.nat(p)

def lose.zero(+d: U32) -> {Ro.Lose(0, d) == 0 : U32}:
  %Equal.sym(U32, d, Gr.U(U32.to_nat(d)), Nu.of(d)) : {Ro.Lose(0, _) == 0 : U32}
  %Equal.sym(U32, Ro.Lose(Gr.U(0n), Gr.U(U32.to_nat(d))), Gr.U(Dg.Lose(Ro.Least(U32.to_nat(d), Nms.n31()), 0n)), Ro.lose(0n, U32.to_nat(d), {==}, Nu.to.fits(d))) : {_ == 0 : U32}
  Equal.cong(Nat, U32, x => Gr.U(x), Dg.Lose(Ro.Least(U32.to_nat(d), Nms.n31()), 0n), 0n, lose.zero.nat(Ro.Least(U32.to_nat(d), Nms.n31())))

def lost.sum(k: Nat, +a: Nat, +b: Nat) -> {Dg.Lost(k, Nat.add(Q.times2(k, a), b)) == Dg.Lost(k, b) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Q.times2.out(p, a) : {Bool.or(Q.odd(Nat.add(_, b)), Dg.Lost(p, Q.half(Nat.add(_, b)))) == Bool.or(Q.odd(b), Dg.Lost(p, Q.half(b))) : Bool}
      %Equal.sym(Bool, Q.odd(Nat.add(Nat.double(Q.times2(p, a)), b)), Q.odd(b), Dg.odd.sum(Q.times2(p, a), b)) :
        {Bool.or(_, Dg.Lost(p, Q.half(Nat.add(Nat.double(Q.times2(p, a)), b)))) == Bool.or(Q.odd(b), Dg.Lost(p, Q.half(b))) : Bool}
      %Equal.sym(Nat, Q.half(Nat.add(Nat.double(Q.times2(p, a)), b)), Nat.add(Q.times2(p, a), Q.half(b)), Dg.half.sum(Q.times2(p, a), b)) :
        {Bool.or(Q.odd(b), Dg.Lost(p, _)) == Bool.or(Q.odd(b), Dg.Lost(p, Q.half(b))) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Q.odd(b), x), Dg.Lost(p, Nat.add(Q.times2(p, a), Q.half(b))), Dg.Lost(p, Q.half(b)), lost.sum(p, a, Q.half(b)))

def jam.add.even(l: Bool, +a: Nat, +q: Nat) -> Dg.Eq(Dg.Jam(l, Nat.add(Nat.double(a), q)), Nat.add(Nat.double(a), Dg.Jam(l, q))):
  match l:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Nat, Q.half(Nat.add(Nat.double(a), q)), Nat.add(a, Q.half(q)), Dg.half.sum(a, q)) : Dg.Eq(1n+Nat.double(_), Nat.add(Nat.double(a), 1n+Nat.double(Q.half(q))))
      %Equal.sym(Nat, Nat.double(Nat.add(a, Q.half(q))), Nat.add(Nat.double(a), Nat.double(Q.half(q))), D.double.add(a, Q.half(q))) : Dg.Eq(1n+_, Nat.add(Nat.double(a), 1n+Nat.double(Q.half(q))))
      Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(Q.half(q))), 1n+Nat.add(Nat.double(a), Nat.double(Q.half(q))), K.add.succ(Nat.double(a), Nat.double(Q.half(q))))

def lose.add.even(+a: Nat, +b: Nat) -> Dg.Eq(Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Nat.add(Nat.double(a), Dg.Lose(3n, b))):
  %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Dg.Jam(Dg.Lost(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b))), Dg.lose.is(2n, Nat.add(Q.times2(3n, Nat.double(a)), b))) :
    Dg.Eq(_, Nat.add(Nat.double(a), Dg.Lose(3n, b)))
  %Equal.sym(Nat, Dg.Lose(3n, b), Dg.Jam(Dg.Lost(3n, b), Q.halved(3n, b)), Dg.lose.is(2n, b)) :
    Dg.Eq(Dg.Jam(Dg.Lost(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b))), Nat.add(Nat.double(a), _))
  %Equal.sym(Bool, Dg.Lost(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Dg.Lost(3n, b), lost.sum(3n, Nat.double(a), b)) :
    Dg.Eq(Dg.Jam(_, Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b))), Nat.add(Nat.double(a), Dg.Jam(Dg.Lost(3n, b), Q.halved(3n, b))))
  %Equal.sym(Nat, Q.halved(3n, Nat.add(Q.times2(3n, Nat.double(a)), b)), Nat.add(Nat.double(a), Q.halved(3n, b)), Dg.halved.sum(3n, Nat.double(a), b)) :
    Dg.Eq(Dg.Jam(Dg.Lost(3n, b), _), Nat.add(Nat.double(a), Dg.Jam(Dg.Lost(3n, b), Q.halved(3n, b))))
  jam.add.even(Dg.Lost(3n, b), a, Q.halved(3n, b))

# Subtraction under Lose(3n, -)
def double.lt(x: Nat, y: Nat, h: Li.Le(1n+Nat.double(x), Nat.double(y))) -> Li.Le(1n+x, y):
  match x y:
    case 0n 0n:
      h
    case 0n 1n+q:
      K.le.of_zero(q)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      double.lt(p, q, h)

def double.le(x: Nat, y: Nat, h: Li.Le(Nat.double(x), Nat.double(y))) -> Li.Le(x, y):
  match x y:
    case 0n +y0:
      K.le.of_zero(y0)
    case 1n+p 0n:
      h
    case 1n+p 1n+q:
      double.le(p, q, h)

def Rem3(b0: Bool, b1: Bool, b2: Bool) -> Nat:
  Q.bit(b0, Q.bit(b1, Q.bit(b2, 0n)))

def rem3.split(b0: Bool, b1: Bool, b2: Bool, +q: Nat) -> Dg.Eq(Q.bit(b0, Q.bit(b1, Q.bit(b2, q))), Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2))):
  match b0 b1 b2:
    case False{} False{} False{}:
      Li.eq([q], [], Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{0n}}, Unit{}, {==}, {==})
    case False{} False{} True{}:
      Li.eq([q], [], Li.E.d{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{4n}}, Unit{}, {==}, {==})
    case False{} True{} False{}:
      Li.eq([q], [], Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.v{0n}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{2n}}, Unit{}, {==}, {==})
    case False{} True{} True{}:
      Li.eq([q], [], Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{6n}}, Unit{}, {==}, {==})
    case True{} False{} False{}:
      Li.eq([q], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{1n}}, Unit{}, {==}, {==})
    case True{} False{} True{}:
      Li.eq([q], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{5n}}, Unit{}, {==}, {==})
    case True{} True{} False{}:
      Li.eq([q], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.v{0n}}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{3n}}, Unit{}, {==}, {==})
    case True{} True{} True{}:
      Li.eq([q], [], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.k{7n}}, Unit{}, {==}, {==})

def rem3.info(r: Nat, h1: Li.Le(1n, r), h7: Li.Le(r, 7n)) -> K.P2(Dg.Eq(Q.halved(3n, r), 0n), {Dg.Lost(3n, r) == True{} : Bool}):
  match r:
    case 0n:
      K.ff(K.P2(Dg.Eq(0n, 0n), {False{} == True{} : Bool}), h1)
    case 1n:
      ({==}, {==})
    case 2n:
      ({==}, {==})
    case 3n:
      ({==}, {==})
    case 4n:
      ({==}, {==})
    case 5n:
      ({==}, {==})
    case 6n:
      ({==}, {==})
    case 7n:
      ({==}, {==})
    case 8n+p:
      K.ff(K.P2(Dg.Eq(Q.halved(3n, 8n+p), 0n), {Dg.Lost(3n, 8n+p) == True{} : Bool}), h7)

def lose3.pos(+x: Nat, +r: Nat, +h1: Li.Le(1n, r), +h7: Li.Le(r, 7n)) -> Dg.Eq(Dg.Lose(3n, Nat.add(Q.times2(3n, x), r)), Dg.Jam(True{}, x)):
  +p = rem3.info(r, h1, h7)
  %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, x), r)), Dg.Jam(Dg.Lost(3n, Nat.add(Q.times2(3n, x), r)), Q.halved(3n, Nat.add(Q.times2(3n, x), r))), Dg.lose.is(2n, Nat.add(Q.times2(3n, x), r))) :
    Dg.Eq(_, Dg.Jam(True{}, x))
  %Equal.sym(Bool, Dg.Lost(3n, Nat.add(Q.times2(3n, x), r)), Dg.Lost(3n, r), lost.sum(3n, x, r)) :
    Dg.Eq(Dg.Jam(_, Q.halved(3n, Nat.add(Q.times2(3n, x), r))), Dg.Jam(True{}, x))
  %Equal.sym(Bool, Dg.Lost(3n, r), True{}, K.p2.snd(Dg.Eq(Q.halved(3n, r), 0n), {Dg.Lost(3n, r) == True{} : Bool}, p)) :
    Dg.Eq(Dg.Jam(_, Q.halved(3n, Nat.add(Q.times2(3n, x), r))), Dg.Jam(True{}, x))
  %Equal.sym(Nat, Q.halved(3n, Nat.add(Q.times2(3n, x), r)), Nat.add(x, Q.halved(3n, r)), Dg.halved.sum(3n, x, r)) :
    Dg.Eq(Dg.Jam(True{}, _), Dg.Jam(True{}, x))
  %Equal.sym(Nat, Q.halved(3n, r), 0n, K.p2.fst(Dg.Eq(Q.halved(3n, r), 0n), {Dg.Lost(3n, r) == True{} : Bool}, p)) :
    Dg.Eq(Dg.Jam(True{}, Nat.add(x, _)), Dg.Jam(True{}, x))
  Equal.cong(Nat, Nat, z => Dg.Jam(True{}, z), Nat.add(x, 0n), x, K.add.zero(x))

def sub.add.cancel(+x: Nat, +y: Nat) -> Dg.Eq(Nat.sub(Nat.add(y, x), y), x):
  K.sub.add(y, x)

def lose.sub.rem.par(qb: Bool, +a: Nat, +u: Nat, +r: Nat, +h1: Li.Le(1n, r), +h7: Li.Le(r, 7n), +hl: Li.Le(1n+Q.bit(qb, u), Nat.double(a))) ->
  Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, Q.bit(qb, u)), r))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, Q.bit(qb, u)), r)))):
  match qb:
    case False{}:
      +r2 = Nat.sub(8n, r)
      +er = K.le.sub(r, 8n, Li.le([r], [Li.Two{Li.E.v{0n}, Li.E.k{7n}}], Li.E.v{0n}, Li.E.k{8n}, (h7, Unit{}), {==}))
      +hr21 = Li.le([r2, r], [Li.Two{Li.E.k{8n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.Two{Li.E.v{1n}, Li.E.k{7n}}], Li.E.k{1n}, Li.E.v{0n}, (Li.eq.le(Li.Ev(Li.E.k{8n}, [r2, r]), Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [r2, r]), Li.flip(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{8n}, [r2, r], er)), (h7, Unit{})), {==})
      +hr27 = Li.le([r2, r], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.k{7n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [r2, r]), Li.Ev(Li.E.k{8n}, [r2, r]), er), (h1, Unit{})), {==})
      +lu = double.lt(u, a, hl)
      +c = Nat.sub(a, 1n+u)
      +ea = K.le.sub(1n+u, a, lu)
      %ea :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(_)), Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(_), Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(u)), r))))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(u)), r)), Dg.Jam(True{}, Nat.double(u)), lose3.pos(Nat.double(u), r, h1, h7)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), _))
      %Equal.sym(Nat, Q.half(Nat.double(u)), u, Dg.half.double(u)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(_)))
      +es1 = Li.eq([u, c, r, r2], [Li.Two{Li.E.k{8n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}], Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}}}}, Li.E.a{Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}, Li.E.v{2n}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}}}}, Li.E.v{3n}}}, (Li.flip(Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.k{8n}, [u, c, r, r2], er), Unit{}), {==}, {==})
      %Equal.sym(Nat, Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Nat.add(Q.times2(3n, Nat.double(u)), r), Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2)), es1) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(_, Nat.add(Q.times2(3n, Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Nat.sub(Nat.add(Nat.add(Q.times2(3n, Nat.double(u)), r), Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2)), Nat.add(Q.times2(3n, Nat.double(u)), r)), Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2),
        sub.add.cancel(Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2), Nat.add(Q.times2(3n, Nat.double(u)), r))) :
        Dg.Eq(Dg.Lose(3n, _), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, 1n+Nat.double(c)), r2)), Dg.Jam(True{}, 1n+Nat.double(c)), lose3.pos(1n+Nat.double(c), r2, hr21, hr27)) :
        Dg.Eq(_, Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Q.half(1n+Nat.double(c)), c, Q.bit.half(True{}, c)) :
        Dg.Eq(1n+Nat.double(_), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      +es2 = Li.eq([u, c], [], Li.E.d{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}}, Unit{}, {==}, {==})
      %Equal.sym(Nat, Nat.double(Nat.add(1n+u, c)), Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), es2) :
        Dg.Eq(1n+Nat.double(c), Nat.sub(_, 1n+Nat.double(u)))
      Equal.sym(Nat, Nat.sub(Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), 1n+Nat.double(u)), 1n+Nat.double(c), sub.add.cancel(1n+Nat.double(c), 1n+Nat.double(u)))
    case True{}:
      +r2 = Nat.sub(8n, r)
      +er = K.le.sub(r, 8n, Li.le([r], [Li.Two{Li.E.v{0n}, Li.E.k{7n}}], Li.E.v{0n}, Li.E.k{8n}, (h7, Unit{}), {==}))
      +hr21 = Li.le([r2, r], [Li.Two{Li.E.k{8n}, Li.E.a{Li.E.v{1n}, Li.E.v{0n}}}, Li.Two{Li.E.v{1n}, Li.E.k{7n}}], Li.E.k{1n}, Li.E.v{0n}, (Li.eq.le(Li.Ev(Li.E.k{8n}, [r2, r]), Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [r2, r]), Li.flip(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{8n}, [r2, r], er)), (h7, Unit{})), {==})
      +hr27 = Li.le([r2, r], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.k{1n}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.k{7n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [r2, r]), Li.Ev(Li.E.k{8n}, [r2, r]), er), (h1, Unit{})), {==})
      +lu = double.le(1n+u, a, Li.le([u, a], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}, Li.E.d{Li.E.v{1n}}}], Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (hl, Unit{}), {==}))
      +c = Nat.sub(a, 1n+u)
      +ea = K.le.sub(1n+u, a, lu)
      %ea :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(_)), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(_), Dg.Lose(3n, Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, 1n+Nat.double(u)), r)), Dg.Jam(True{}, 1n+Nat.double(u)), lose3.pos(1n+Nat.double(u), r, h1, h7)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), _))
      %Equal.sym(Nat, Q.half(1n+Nat.double(u)), u, Q.bit.half(True{}, u)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(_)))
      +es1 = Li.eq([u, c, r, r2], [Li.Two{Li.E.k{8n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}], Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}}}}, Li.E.a{Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}}}, Li.E.v{2n}}, Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{1n}}}}}, Li.E.v{3n}}}, (Li.flip(Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.k{8n}, [u, c, r, r2], er), Unit{}), {==}, {==})
      %Equal.sym(Nat, Q.times2(3n, Nat.double(Nat.add(1n+u, c))), Nat.add(Nat.add(Q.times2(3n, 1n+Nat.double(u)), r), Nat.add(Q.times2(3n, Nat.double(c)), r2)), es1) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(_, Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Nat.sub(Nat.add(Nat.add(Q.times2(3n, 1n+Nat.double(u)), r), Nat.add(Q.times2(3n, Nat.double(c)), r2)), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r)), Nat.add(Q.times2(3n, Nat.double(c)), r2),
        sub.add.cancel(Nat.add(Q.times2(3n, Nat.double(c)), r2), Nat.add(Q.times2(3n, 1n+Nat.double(u)), r))) :
        Dg.Eq(Dg.Lose(3n, _), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Dg.Lose(3n, Nat.add(Q.times2(3n, Nat.double(c)), r2)), Dg.Jam(True{}, Nat.double(c)), lose3.pos(Nat.double(c), r2, hr21, hr27)) :
        Dg.Eq(_, Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      %Equal.sym(Nat, Q.half(Nat.double(c)), c, Dg.half.double(c)) :
        Dg.Eq(1n+Nat.double(_), Nat.sub(Nat.double(Nat.add(1n+u, c)), 1n+Nat.double(u)))
      +es2 = Li.eq([u, c], [], Li.E.d{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}}, Unit{}, {==}, {==})
      %Equal.sym(Nat, Nat.double(Nat.add(1n+u, c)), Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), es2) :
        Dg.Eq(1n+Nat.double(c), Nat.sub(_, 1n+Nat.double(u)))
      Equal.sym(Nat, Nat.sub(Nat.add(1n+Nat.double(u), 1n+Nat.double(c)), 1n+Nat.double(u)), 1n+Nat.double(c), sub.add.cancel(1n+Nat.double(c), 1n+Nat.double(u)))

def lose.sub.rem(+a: Nat, +q: Nat, +r: Nat, +h1: Li.Le(1n, r), +h7: Li.Le(r, 7n), +h: Li.Le(Nat.add(Q.times2(3n, q), r), Q.times2(3n, Nat.double(a)))) ->
  Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, q), r))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, q), r)))):
  +l1 = Li.le([q, a, r], [Li.Two{Li.E.a{Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}, Li.E.v{2n}}, Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{1n}}}}}}, Li.Two{Li.E.k{1n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.d{Li.E.v{0n}}}}}, Li.E.d{Li.E.d{Li.E.d{Li.E.d{Li.E.v{1n}}}}}, (h, (h1, Unit{})), {==})
  +l2 = double.lt(q, Nat.double(a), double.lt(Nat.double(q), Nat.double(Nat.double(a)), double.lt(Nat.double(Nat.double(q)), Nat.double(Nat.double(Nat.double(a))), l1)))
  %Q.halves(q) : Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, _), r))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, _), r))))
  lose.sub.rem.par(Q.odd(q), a, Q.half(q), r, h1, h7, (%Equal.sym(Nat, Q.bit(Q.odd(q), Q.half(q)), q, Q.halves(q)) : Li.Le(1n+_, Nat.double(a)); l2))

def lose.sub.bits(b0: Bool, b1: Bool, b2: Bool, +a: Nat, +q: Nat, +h: Li.Le(Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)), Q.times2(3n, Nat.double(a)))) ->
  Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)))), Nat.sub(Nat.double(a), Dg.Lose(3n, Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2))))):
  match b0 b1 b2:
    case False{} False{} False{}:
      %Equal.sym(Nat, Nat.add(Q.times2(3n, q), 0n), Q.times2(3n, q), K.add.zero(Q.times2(3n, q))) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), _)), Nat.sub(Nat.double(a), Dg.Lose(3n, _)))
      %Equal.sym(Nat, Dg.Lose(3n, Q.times2(3n, q)), q, Dg.lose.times2(3n, q)) :
        Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), Q.times2(3n, q))), Nat.sub(Nat.double(a), _))
      %Equal.sym(Nat, Nat.sub(Q.times2(3n, Nat.double(a)), Q.times2(3n, q)), Q.times2(3n, Nat.sub(Nat.double(a), q)), times2.sub(3n, Nat.double(a), q)) :
        Dg.Eq(Dg.Lose(3n, _), Nat.sub(Nat.double(a), q))
      Dg.lose.times2(3n, Nat.sub(Nat.double(a), q))
    case False{} False{} True{}:
      lose.sub.rem(a, q, 4n, {==}, {==}, h)
    case False{} True{} False{}:
      lose.sub.rem(a, q, 2n, {==}, {==}, h)
    case False{} True{} True{}:
      lose.sub.rem(a, q, 6n, {==}, {==}, h)
    case True{} False{} False{}:
      lose.sub.rem(a, q, 1n, {==}, {==}, h)
    case True{} False{} True{}:
      lose.sub.rem(a, q, 5n, {==}, {==}, h)
    case True{} True{} False{}:
      lose.sub.rem(a, q, 3n, {==}, {==}, h)
    case True{} True{} True{}:
      lose.sub.rem(a, q, 7n, {==}, {==}, h)

def lose.sub.even(+a: Nat, +b: Nat, +h: Li.Le(b, Q.times2(3n, Nat.double(a)))) ->
  Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), b)), Nat.sub(Nat.double(a), Dg.Lose(3n, b))):
  +b0 = Q.odd(b)
  +b1 = Q.odd(Q.half(b))
  +b2 = Q.odd(Q.half(Q.half(b)))
  +q = Q.halved(3n, b)
  +eb = {(%Q.halves(b) : Dg.Eq(_, Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)));
         %Q.halves(Q.half(b)) : Dg.Eq(Q.bit(b0, _), Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)));
         %Q.halves(Q.half(Q.half(b))) : Dg.Eq(Q.bit(b0, Q.bit(b1, _)), Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)));
         rem3.split(b0, b1, b2, q)) : Dg.Eq(b, Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)))}
  %Equal.sym(Nat, b, Nat.add(Q.times2(3n, q), Rem3(b0, b1, b2)), eb) :
    Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, Nat.double(a)), _)), Nat.sub(Nat.double(a), Dg.Lose(3n, _)))
  lose.sub.bits(b0, b1, b2, a, q, (%eb : Li.Le(_, Q.times2(3n, Nat.double(a))); h))

# Magnitude ordering helpers
# --------------------------

def num.high(+e: Nat, +g: Nat, +h: {Bool.or(Nat.is_eq(e, 0n), Nat.is_eq(Q.halved(Nms.n23(), g), 1n)) == True{} : Bool}, +l: Li.Le(1n, e)) -> Dg.Top(Nms.n23(), g):
  K.eq.nat(Q.halved(Nms.n23(), g), 1n, (%Vi.is.zero.no(e, l) : {Bool.or(_, Nat.is_eq(Q.halved(Nms.n23(), g), 1n)) == True{} : Bool}; h))

def fits24.h23(+g: Nat, +f: Ne.Fits(Nms.n24(), g)) -> Li.Le(Q.halved(Nms.n23(), g), 1n):
  Pu.fits.one(Q.halved(Nms.n23(), g), Dg.halved.fits(Nms.n23(), 1n, g, f))

def size.eb.le.arith(+eb: Nat, +ea: Nat, +hga: Nat, +x: Nat, +y: Nat, hm: Li.Le(x, y), h1: Dg.Eq(x, Nat.add(eb, 1n)), h2: Dg.Eq(y, Nat.add(ea, hga)), h3: Li.Le(hga, 1n)) -> Li.Le(eb, ea):
  Li.le([eb, ea, x, y, hga], [Li.Two{Li.E.v{2n}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.v{1n}, Li.E.v{4n}}}, Li.Two{Li.E.v{4n}, Li.E.k{1n}}], Li.E.v{0n}, Li.E.v{1n}, (hm, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, [eb, ea, x, y, hga]), Li.Ev(Li.E.v{2n}, [eb, ea, x, y, hga]), Li.flip(Li.E.v{2n}, Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, [eb, ea, x, y, hga], h1)), (Li.eq.le(Li.Ev(Li.E.v{3n}, [eb, ea, x, y, hga]), Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{4n}}, [eb, ea, x, y, hga]), h2), (h3, Unit{})))), {==})

def size.eb.le.pos(+ea: Nat, +ga: Nat, +eb: Nat, +gb: Nat, +fa: Ne.Fits(Nms.n24(), ga), +tb: Dg.Top(Nms.n23(), gb), +le: Li.Le(Cl.Size(eb, gb), Cl.Size(ea, ga))) -> Li.Le(eb, ea):
  +hm = Dg.halved.mono(Nms.n23(), Cl.Size(eb, gb), Cl.Size(ea, ga), le)
  +h1 = Equal.trans(Nat, Q.halved(Nms.n23(), Cl.Size(eb, gb)), Nat.add(eb, Q.halved(Nms.n23(), gb)), Nat.add(eb, 1n), Dg.halved.sum(Nms.n23(), eb, gb), Equal.cong(Nat, Nat, x => Nat.add(eb, x), Q.halved(Nms.n23(), gb), 1n, tb))
  +h2 = Dg.halved.sum(Nms.n23(), ea, ga)
  +h3 = fits24.h23(ga, fa)
  size.eb.le.arith(eb, ea, Q.halved(Nms.n23(), ga), Q.halved(Nms.n23(), Cl.Size(eb, gb)), Q.halved(Nms.n23(), Cl.Size(ea, ga)), hm, h1, h2, h3)

def size.eb.le(+ea: Nat, +ga: Nat, +eb: Nat, +gb: Nat, +fa: Ne.Fits(Nms.n24(), ga), +fullb: {Bool.or(Nat.is_eq(eb, 0n), Nat.is_eq(Q.halved(Nms.n23(), gb), 1n)) == True{} : Bool}, +le: Li.Le(Cl.Size(eb, gb), Cl.Size(ea, ga))) -> Li.Le(eb, ea):
  match eb:
    case 0n:
      K.le.of_zero(ea)
    case 1n++p:
      size.eb.le.pos(ea, ga, 1n+p, gb, fa, num.high(1n+p, gb, fullb, K.le.of_zero(p)), le)

def add.le.cancel(x: Nat, +a: Nat, +b: Nat, h: Li.Le(Nat.add(x, a), Nat.add(x, b))) -> Li.Le(a, b):
  match x:
    case 0n:
      h
    case 1n+p:
      add.le.cancel(p, a, b, h)

def size.same.gb(+e: Nat, +ga: Nat, +gb: Nat, +le: Li.Le(Cl.Size(e, gb), Cl.Size(e, ga))) -> Li.Le(gb, ga):
  add.le.cancel(Q.times2(Nms.n23(), e), gb, ga, le)

def top.mono.k.if(c: Bool, +ka: Nat, +ga: Nat, +kb: Nat, +gb: Nat, +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +le: Li.Le(gb, ga), +e: {Nat.is_lt(ka, kb) == c : Bool}) -> Li.Le(kb, ka):
  match c:
    case False{}:
      K.lt.not(ka, kb, e)
    case True{}:
      +d = Nat.sub(kb, 1n+ka)
      +ed = Li.eq([ka, d, kb], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.v{2n}, (K.le.sub(1n+ka, kb, K.lt.le(ka, kb, e)), Unit{}), {==}, {==})
      +h0 = Dg.halved.mono(kb, gb, ga, le)
      +hz = {(%ed : Dg.Eq(Q.halved(_, ga), 0n);
              %Equal.sym(Nat, Q.halved(Nat.add(ka, 1n+d), ga), Q.halved(1n+d, Q.halved(ka, ga)), Dg.halved.add(ka, 1n+d, ga)) : Dg.Eq(_, 0n);
              %Equal.sym(Nat, Q.halved(ka, ga), 1n, ta) : Dg.Eq(Q.halved(1n+d, _), 0n);
              Dg.halved.zero(d)) : Dg.Eq(Q.halved(kb, ga), 0n)}
      K.ff(Li.Le(kb, ka), (%tb : Li.Le(_, 0n); %hz : Li.Le(Q.halved(kb, gb), _); h0))

def top.mono.k(+ka: Nat, +ga: Nat, +kb: Nat, +gb: Nat, +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +le: Li.Le(gb, ga)) -> Li.Le(kb, ka):
  top.mono.k.if(Nat.is_lt(ka, kb), ka, ga, kb, gb, ta, tb, le, {==})

def exp.top.le(ea: Nat, +ga: Nat, +ka: Nat, +eb: Nat, +gb: Nat, +kb: Nat,
  +fa: Ne.Fits(Nms.n24(), ga), +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +lkb: Li.Le(kb, Nms.n23()),
  +fulla: {Bool.or(Nat.is_eq(ea, 0n), Nat.is_eq(Q.halved(Nms.n23(), ga), 1n)) == True{} : Bool},
  +fullb: {Bool.or(Nat.is_eq(eb, 0n), Nat.is_eq(Q.halved(Nms.n23(), gb), 1n)) == True{} : Bool},
  +le: Li.Le(Cl.Size(eb, gb), Cl.Size(ea, ga))) -> Li.Le(Nat.add(eb, kb), Nat.add(ea, ka)):
  match ea:
    case 0n:
      +leb = size.eb.le(0n, ga, eb, gb, fa, fullb, le)
      +ez = K.le.zero(eb, leb)
      %Equal.sym(Nat, eb, 0n, ez) : Li.Le(Nat.add(_, kb), ka)
      top.mono.k(ka, ga, kb, gb, ta, tb, size.same.gb(0n, ga, gb, (%ez : Li.Le(Cl.Size(_, gb), Cl.Size(0n, ga)); le)))
    case 1n++pa:
      +leb = size.eb.le(1n+pa, ga, eb, gb, fa, fullb, le)
      +t23 = num.high(1n+pa, ga, fulla, K.le.of_zero(pa))
      +eka = Dg.top.same(ka, Nms.n23(), ga, ta, t23)
      Li.le([eb, kb, pa, ka], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.k{Nms.n23()}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{3n}}, (leb, (lkb, (Li.eq.le(Li.Ev(Li.E.k{Nms.n23()}, [eb, kb, pa, ka]), Li.Ev(Li.E.v{3n}, [eb, kb, pa, ka]), Li.flip(Li.E.v{3n}, Li.E.k{Nms.n23()}, [eb, kb, pa, ka], eka)), Unit{}))), {==})

# Tight upper/lower comparisons from Top / Fits
def fits.lt.top.if(c: Bool, +k: Nat, +a: Nat, +b: Nat, +fb: Ne.Fits(k, b), +ta: Dg.Top(k, a), +e: {Nat.is_lt(b, a) == c : Bool}) -> Li.Le(1n+b, a):
  match c:
    case True{}:
      K.lt.le(b, a, e)
    case False{}:
      +hm = Dg.halved.mono(k, a, b, K.lt.not(b, a, e))
      +hz = Cl.none(k, b, fb)
      K.ff(Li.Le(1n+b, a), (%ta : Li.Le(_, 0n); %hz : Li.Le(Q.halved(k, a), _); hm))

def fits.lt.top(+k: Nat, +a: Nat, +b: Nat, +fb: Ne.Fits(k, b), +ta: Dg.Top(k, a)) -> Li.Le(1n+b, a):
  fits.lt.top.if(Nat.is_lt(b, a), k, a, b, fb, ta, {==})

def half.lt.double.bit(b: Bool, +h: Nat, +m: Nat, l: Li.Le(1n+Q.bit(b, h), Nat.double(m))) -> Li.Le(1n+h, m):
  match b:
    case False{}:
      double.lt(h, m, l)
    case True{}:
      double.le(1n+h, m, Li.le([h, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}, Li.E.d{Li.E.v{1n}}}], Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (l, Unit{}), {==}))

def half.lt.double(+n: Nat, +m: Nat, h: Li.Le(1n+n, Nat.double(m))) -> Li.Le(1n+Q.half(n), m):
  half.lt.double.bit(Q.odd(n), Q.half(n), m, (%Equal.sym(Nat, Q.bit(Q.odd(n), Q.half(n)), n, Q.halves(n)) : Li.Le(1n+_, Nat.double(m)); h))

def halved.lt.times2(k: Nat, +n: Nat, +m: Nat, h: Li.Le(1n+n, Q.times2(k, m))) -> Li.Le(1n+Q.halved(k, n), m):
  match k:
    case 0n:
      h
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, m)), Q.times2(1n+p, m), Q.times2.out(p, m)) : Li.Le(1n+n, _); h) : Li.Le(1n+n, Nat.double(Q.times2(p, m)))}
      halved.lt.times2(p, Q.half(n), m, half.lt.double(n, Q.times2(p, m), h1))

def halved.upper.bit(b: Bool, +h: Nat, +m: Nat, -n: Nat, e: {Q.bit(b, h) == n : Nat}, +l: Li.Le(1n+h, m)) -> Li.Le(1n+n, Nat.double(m)):
  match b:
    case False{}:
      %e : Li.Le(1n+_, Nat.double(m))
      Li.le([h, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.v{1n}}, (l, (l, Unit{})), {==})
    case True{}:
      %e : Li.Le(1n+_, Nat.double(m))
      Li.le([h, m], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}}, Li.E.d{Li.E.v{1n}}, (l, (l, Unit{})), {==})

def halved.upper(k: Nat, +n: Nat) -> Li.Le(1n+n, Q.times2(k, 1n+Q.halved(k, n))):
  match k:
    case 0n:
      K.le.refl(1n+n)
    case 1n++p:
      %Q.times2.out(p, 1n+Q.halved(p, Q.half(n))) : Li.Le(1n+n, _)
      halved.upper.bit(Q.odd(n), Q.half(n), Q.times2(p, 1n+Q.halved(p, Q.half(n))), n, Q.halves(n), halved.upper(p, Q.half(n)))

def halved.add.le.tight(+k: Nat, +a: Nat, +b: Nat) -> Li.Le(Q.halved(k, Nat.add(a, b)), 1n+Nat.add(Q.halved(k, a), Q.halved(k, b))):
  +ha = halved.upper(k, a)
  +hb = halved.upper(k, b)
  +hsum = Li.le([a, b, Q.times2(k, 1n+Q.halved(k, a)), Q.times2(k, 1n+Q.halved(k, b))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{3n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (ha, (hb, Unit{})), {==})
  +hlt = halved.lt.times2(k, Nat.add(a, b), Nat.add(1n+Q.halved(k, a), 1n+Q.halved(k, b)),
    (%Equal.sym(Nat, Q.times2(k, Nat.add(1n+Q.halved(k, a), 1n+Q.halved(k, b))), Nat.add(Q.times2(k, 1n+Q.halved(k, a)), Q.times2(k, 1n+Q.halved(k, b))), Cl.times2.sum(k, 1n+Q.halved(k, a), 1n+Q.halved(k, b))) : Li.Le(1n+Nat.add(a, b), _); hsum))
  Li.le([Q.halved(k, Nat.add(a, b)), Q.halved(k, a), Q.halved(k, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}], Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, (hlt, Unit{}), {==})

def bit.ge2(b: Bool) -> Li.Le(2n, Q.bit(b, 1n)):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sub.top25(+a: Nat, +b: Nat, +ta: Dg.Top(Nms.n26(), a), +fb: Ne.Fits(Nms.n25(), b)) -> Li.Le(1n, Q.halved(Nms.n25(), Nat.sub(a, b))):
  +lba = fits.lt.top(Nms.n26(), a, b, N.fits.more(Nms.n25(), 1n, b, fb), ta)
  +es = K.le.sub(b, a, Li.le([b, a], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (lba, Unit{}), {==}))
  +ha25 = {(%Dg.halved.add(Nms.n25(), 1n, a) : Dg.Eq(_, 1n); ta) : Dg.Eq(Q.half(Q.halved(Nms.n25(), a)), 1n)}
  +ha25ge = {(%Q.halves(Q.halved(Nms.n25(), a)) : Li.Le(2n, _); %Equal.sym(Nat, Q.half(Q.halved(Nms.n25(), a)), 1n, ha25) : Li.Le(2n, Q.bit(Q.odd(Q.halved(Nms.n25(), a)), _));
               bit.ge2(Q.odd(Q.halved(Nms.n25(), a)))) : Li.Le(2n, Q.halved(Nms.n25(), a))}
  +hb25 = Cl.none(Nms.n25(), b, fb)
  +hsum = halved.add.le.tight(Nms.n25(), b, Nat.sub(a, b))
  +ha2 = {(%es : Li.Le(Q.halved(Nms.n25(), _), 1n+Nat.add(Q.halved(Nms.n25(), b), Q.halved(Nms.n25(), Nat.sub(a, b)))); hsum) :
          Li.Le(Q.halved(Nms.n25(), a), 1n+Nat.add(Q.halved(Nms.n25(), b), Q.halved(Nms.n25(), Nat.sub(a, b))))}
  Li.le([Q.halved(Nms.n25(), Nat.sub(a, b)), Q.halved(Nms.n25(), a), Q.halved(Nms.n25(), b)], [Li.Two{Li.E.k{2n}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{0n}}}}, Li.Two{Li.E.v{2n}, Li.E.k{0n}}], Li.E.k{1n}, Li.E.v{0n}, (ha25ge, (ha2, (Li.eq.le(Li.Ev(Li.E.v{2n}, [Q.halved(Nms.n25(), Nat.sub(a, b)), Q.halved(Nms.n25(), a), Q.halved(Nms.n25(), b)]), Li.Ev(Li.E.k{0n}, [Q.halved(Nms.n25(), Nat.sub(a, b)), Q.halved(Nms.n25(), a), Q.halved(Nms.n25(), b)]), hb25), Unit{}))), {==})

# Branch 2: Inf and NaN (|a| >= Inf, |b| <= |a|)
# ----------------------------------------------

def cmp.lt.of(c: Cmp, h: {c == LT{} : Cmp}) -> {Cmp.is_lt(c) == True{} : Bool}:
  %Equal.sym(Cmp, c, LT{}, h) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def cmp.gt.lt(+x: U32, +y: U32, h: {U32.cmp(x, y) == GT{} : Cmp}) -> {U32.is_lt(y, x) == True{} : Bool}:
  %Equal.sym(Cmp, U32.cmp(y, x), Cmp.flip(U32.cmp(x, y)), u32.cmp.flip(x, y)) : {Cmp.is_lt(_) == True{} : Bool}
  %Equal.sym(Cmp, U32.cmp(x, y), GT{}, h) : {Cmp.is_lt(Cmp.flip(_)) == True{} : Bool}
  {==}

def or.nz.fin(c: Cmp) -> {Bool.not(Cmp.is_eq(Word.cmp.fin(True{}, False{}, c))) == True{} : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def round.inf(s: Bool) -> {Ro.Round(Ro.Sign(s), 1000, 1) == U32{Fi.Inf(s)} : U32}:
  {==}

def inf.sig(s: Bool) -> {Vi.Sig(U32{Fi.Inf(s)}) == Ro.Sign(s) : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def inf.class(s: Bool) -> {Cl.Class(Fi.Inf(s)) == Fl.Float.Class.inf{s} : Fl.Float.Class<Nms.n24()>}:
  {==}

def add.class.nan(+c: Bool, b: Fl.Float.Class<Nms.n24()>) -> {Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.nan{c}, b)) == 2143289344 : U32}:
  match b:
    case Fl.Float.Class.nan{_}:
      {==}
    case Fl.Float.Class.inf{_}:
      {==}
    case Fl.Float.Class.zero{_}:
      {==}
    case Fl.Float.Class.num{_}:
      {==}

def pure.big.inf.zero(sa: Bool, sb: Bool) ->
  {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(Ro.Sign(sb)), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, Ro.Sign(sb))))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}:
  match sa sb:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def pure.big.inf.inf(sa: Bool, sb: Bool) ->
  {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(U32{Fi.Inf(sb)}), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, U32{Fi.Inf(sb)})))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(U32{Fi.Inf(sb)})))) : U32}:
  match sa sb:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def and.zero.l(x: U32) -> {U32.and(0, x) == 0 : U32}:
  Cm.zero.and(x)

def pure.big.inf.num(sa: Bool) -> {U32{Fi.Inf(sa)} == Mt.Out(Nms.n28(), Fl.Float.Class.inf{sa}) : U32}:
  match sa:
    case True{}:
      {==}
    case False{}:
      {==}

def pure.big.inf.of(+sa: Bool, +b: U32, vb: Vi.View<b>, +hord: {U32.is_lt(Vi.Abs(U32{Fi.Inf(sa)}), Vi.Abs(b)) == False{} : Bool}) ->
  {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}:
  match vb:
    case Vi.View.zero{sb, hb}:
      %Equal.sym(U32, b, Ro.Sign(sb), hb) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(_), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, _)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(_)))) : U32}
      pure.big.inf.zero(sa, sb)
    case Vi.View.inf{sb, hb}:
      %Equal.sym(U32, b, U32{Fi.Inf(sb)}, hb) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(_), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, _)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(_)))) : U32}
      pure.big.inf.inf(sa, sb)
    case Vi.View.nan{_, _, hmore}:
      +hlt = cmp.gt.lt(Vi.Abs(b), 2139095040, hmore)
      +hcon = {(%Cm.abs.inf(sa) : {U32.is_lt(_, Vi.Abs(b)) == False{} : Bool}; hord) : {U32.is_lt(2139095040, Vi.Abs(b)) == False{} : Bool}}
      K.ft({Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32},
        Equal.trans(Bool, True{}, U32.is_lt(2139095040, Vi.Abs(b)), False{}, Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(b)), True{}, hlt), hcon))
    case Vi.View.number{sb, eb, gb, Vi.Number{_, hcb, _, _, _, _, _, _, _, hless}}:
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(b)), Mt.Num(Nms.n23(), sb, gb, Vi.Low(eb)), hcb) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, _)) : U32}
      %Equal.sym(Cmp, U32.cmp(Vi.Abs(b), 2139095040), LT{}, hless) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(Cmp.is_eq(_)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.Class.inf{sa}) : U32}
      %Equal.sym(U32, U32.and(0, Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b))), 0, and.zero.l(Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))) :
        {Bool.pick(U32, U32.is_ne(U32.or(0, _), 0), 2143289344, U32{Fi.Inf(sa)}) == Mt.Out(Nms.n28(), Fl.Float.Class.inf{sa}) : U32}
      pure.big.inf.num(sa)

def pure.big.inf(+sa: Bool, +b: U32, vb: Vi.View<b>, +hord: {U32.is_lt(Vi.Abs(U32{Fi.Inf(sa)}), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.big(U32{Fi.Inf(sa)}, b) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}:
  %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sa)}), 2139095040, Cm.abs.inf(sa)) :
    {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(U32.is_lt(2139095040, _)), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, Ro.Round(Vi.Sig(U32{Fi.Inf(sa)}), 1000, 1)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}
  %Equal.sym(U32, Vi.Sig(U32{Fi.Inf(sa)}), Ro.Sign(sa), inf.sig(sa)) :
    {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, Ro.Round(_, 1000, 1)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}
  %Equal.sym(U32, Ro.Round(Ro.Sign(sa), 1000, 1), U32{Fi.Inf(sa)}, round.inf(sa)) :
    {Bool.pick(U32, U32.is_ne(U32.or(0, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(U32{Fi.Inf(sa)}, b)))), 0), 2143289344, _) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.inf{sa}, Cl.Class(Me.Word.of(b)))) : U32}
  pure.big.inf.of(sa, b, vb, hord)

def pure.big.nan(+a: U32, +b: U32, +ca: Bool, hca: {Cl.Class(Me.Word.of(a)) == Fl.Float.Class.nan{ca} : Fl.Float.Class<Nms.n24()>}, hmore: {U32.cmp(Vi.Abs(a), 2139095040) == GT{} : Cmp}) ->
  {Add.big(a, b) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Cl.Class(Me.Word.of(a)), Cl.Class(Me.Word.of(b)))) : U32}:
  %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(a)), Fl.Float.Class.nan{ca}, hca) :
    {Add.big(a, b) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), _, Cl.Class(Me.Word.of(b)))) : U32}
  %Equal.sym(U32, Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Fl.Float.Class.nan{ca}, Cl.Class(Me.Word.of(b)))), 2143289344, add.class.nan(ca, Cl.Class(Me.Word.of(b)))) :
    {Add.big(a, b) == _ : U32}
  %Equal.sym(Bool, U32.is_lt(2139095040, Vi.Abs(a)), True{}, cmp.gt.lt(Vi.Abs(a), 2139095040, hmore)) :
    {Bool.pick(U32, U32.is_ne(U32.or(Me.Bit(_), U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), 0), 2143289344, Ro.Round(Vi.Sig(a), 1000, 1)) == 2143289344 : U32}
  %Equal.sym(Bool, U32.is_ne(U32.or(1, U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b)))), 0), True{},
    Cm.or.one.l(U32.and(Me.Bit(U32.is_eq(Vi.Abs(b), 2139095040)), Me.Bit(U32.is_ne(a, b))))) :
    {Bool.pick(U32, _, 2143289344, Ro.Round(Vi.Sig(a), 1000, 1)) == 2143289344 : U32}
  {==}

# Branch 1: Zeros and Numbers (|b| <= |a| < Inf)
# ----------------------------------------------

def pure.zz(sa: Bool, sb: Bool) ->
  {Add.fin(Ro.Sign(sa), Ro.Sign(sb)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Cl.Class(Me.Word.of(Ro.Sign(sa))), Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}:
  match sa sb:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def pos.lt.zero(g: Nat, h: {Nat.is_eq(g, 0n) == False{} : Bool}) -> Li.Le(1n, g):
  match g:
    case 0n:
      K.ft(Li.Le(1n, 0n), h)
    case 1n+p:
      K.le.of_zero(p)

def pure.zn(-G: Type, sa: Bool, +b: U32, +sb: Bool, +eb: Nat, +gb: Nat, +hb: Vi.Number<b, sb, eb, gb>, +hord: {U32.is_lt(Vi.Abs(Ro.Sign(sa)), Vi.Abs(b)) == False{} : Bool}) -> G:
  match hb:
    case Vi.Number{+szb, _, _, _, +allb, +someb, _, _, _, _}:
      +h1 = {(%Equal.sym(U32, b, Vi.X(sb, Cl.Size(eb, gb)), szb) : {Vi.Abs(_) == Gr.U(Cl.Size(eb, gb)) : U32}; Vi.abs(sb, Cl.Size(eb, gb), allb)) : {Vi.Abs(b) == Gr.U(Cl.Size(eb, gb)) : U32}}
      +h2 = {(%h1 : {U32.is_lt(0, _) == False{} : Bool};
              %Cm.abs.zero(sa) : {U32.is_lt(_, Vi.Abs(b)) == False{} : Bool}; hord) : {U32.is_lt(0, Gr.U(Cl.Size(eb, gb))) == False{} : Bool}}
      +hl = Li.le([Cl.Size(eb, gb), gb], [Li.Two{Li.E.k{1n}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (pos.lt.zero(gb, someb), (K.le.right(Q.times2(Nms.n23(), eb), gb), Unit{})), {==})
      +ht = Nu.lt.yes(0n, Cl.Size(eb, gb), {==}, Nu.small(Nms.n31(), Cl.Size(eb, gb), {==}, allb), hl)
      K.ft(G, Equal.trans(Bool, True{}, U32.is_lt(0, Gr.U(Cl.Size(eb, gb))), False{}, Equal.sym(Bool, U32.is_lt(0, Gr.U(Cl.Size(eb, gb))), True{}, ht), h2))

def pick.same(b: Bool, +x: U32) -> {Bool.pick(U32, b, x, x) == x : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.zero(c: U32, +x: U32) -> {Me.Pick(c, U32.sub(x, 0), U32.add(x, 0)) == x : U32}:
  %Equal.sym(U32, U32.sub(x, 0), x, H.u32.sub.zero(x)) : {Me.Pick(c, _, U32.add(x, 0)) == x : U32}
  %Equal.sym(U32, U32.add(x, 0), x, H.u32.add.zero(x)) : {Me.Pick(c, x, _) == x : U32}
  pick.same(U32.is_ne(c, 0), x)

def or.nz.w(n: Nat, x: Word(n), y: Word(n), h: {Bool.not(Cmp.is_eq(Word.cmp(n, x, Word.zero(n)))) == True{} : Bool}) ->
  {Bool.not(Cmp.is_eq(Word.cmp(n, Word.or(n, x, y), Word.zero(n)))) == True{} : Bool}:
  match n x y:
    case 0n WNil{} WNil{}:
      h
    case 1n++p WCon{True{}, +tx} WCon{_, +ty}:
      or.nz.fin(Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)))
    case 1n++p WCon{False{}, +tx} WCon{True{}, +ty}:
      or.nz.fin(Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)))
    case 1n++p WCon{False{}, +tx} WCon{False{}, +ty}:
      %Equal.sym(Cmp, Word.cmp.fin(False{}, False{}, Word.cmp(p, Word.or(p, tx, ty), Word.zero(p))), Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)), Q.fin.same(False{}, Word.cmp(p, Word.or(p, tx, ty), Word.zero(p)))) :
        {Bool.not(Cmp.is_eq(_)) == True{} : Bool}
      or.nz.w(p, tx, ty, (%Q.fin.same(False{}, Word.cmp(p, tx, Word.zero(p))) : {Bool.not(Cmp.is_eq(_)) == True{} : Bool}; h))

def or.nz.l(x: U32, y: U32, h: {U32.is_ne(x, 0) == True{} : Bool}) -> {U32.is_ne(U32.or(x, y), 0) == True{} : Bool}:
  match x y:
    case U32{+wx} U32{+wy}:
      or.nz.w(Nms.n32(), wx, wy, h)

def nz.top(+k: Nat, +m: Nat, +h: Dg.Top(k, m), +fm: Nu.Fits(m)) -> {U32.is_ne(Gr.U(m), 0) == True{} : Bool}:
  Equal.cong(Bool, Bool, b => Bool.not(b), U32.is_eq(Gr.U(m), 0), False{}, Rd.not.zero(k, m, h, fm))

def low.sum.fits(+c0: Nat, +n: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat}, +ln: Li.Le(n, Nms.n300())) -> Ne.Fits(Nms.n31(), Nat.add(c0, n)):
  Su.fits.sum(c0, n, Nms.n30(), Cm.k.fits30(65387, c0, hc0, {==}), N.fits.le(Nms.n30(), n, Nms.n300(), ln, {==}))

def low.sum.eq(+c0: Nat, +e: Nat, +k: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat}) -> {U32.add(Vi.Low(e), Gr.U(k)) == Gr.U(Nat.add(c0, Nat.add(e, k))) : U32}:
  %Equal.sym(U32, 65387, Gr.U(c0), Cm.k.eq(65387, c0, hc0)) : {U32.add(U32.add(Gr.U(e), _), Gr.U(k)) == Gr.U(Nat.add(c0, Nat.add(e, k))) : U32}
  Gr.eq([e, c0, k], [], Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{2n}}}}, {==})

def meet.scaled.em(+c0: Nat, +ea: Nat, +k0: Nat, +hc0: {65387 == Gr.U(c0) : U32}) ->
  {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(k0, 6n))) == Gr.U(Nat.add(c0, Nat.add(ea, k0))) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(c0, Nat.add(ea, k0))), U32.add(Gr.U(c0), Gr.U(Nat.add(ea, k0))), Gr.nat(c0, Nat.add(ea, k0))) : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(k0, 6n))) == _ : U32}
  %hc0 : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(k0, 6n))) == U32.add(_, Gr.U(Nat.add(ea, k0))) : U32}
  Gr.eq([ea, k0], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{2}}, Gr.G.k{65378}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.k{6n}}}}, Gr.G.a{Gr.G.k{65387}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})

def pure.nz.at(+sa: Bool, +ea: Nat, +ga: Nat, +ka: Nat, +c0: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat},
  +fa: Ne.Fits(Nms.n24(), ga), +ma: Li.Le(ea, Nms.n253()), +ta: Dg.Top(ka, ga), +lka: Li.Le(1n+ka, Nms.n24())) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(6n, ga))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, ga, Vi.Low(ea))) : U32}:
  +x = Nat.add(c0, Nat.add(ea, ka))
  +fx = low.sum.fits(c0, Nat.add(ea, ka), hc0, Li.le([ea, ka], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.k{Nms.n24()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n300()}, (ma, (lka, Unit{})), {==}))
  +fe = U32.add(Gr.U(1n+ea), 2)
  +j = Nat.add(ka, 6n)
  +m = Q.times2(6n, ga)
  Mt.meet(Nms.n27(), sa, ga, Vi.Low(ea), ka, x, m, fe, j,
    ta, N.fits.more(Nms.n24(), 4n, ga, fa), Li.le([ka], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n24()}}], Li.E.v{0n}, Li.E.k{Nms.n27()}, (lka, Unit{}), {==}), fx, low.sum.eq(c0, ea, ka, hc0),
    Dg.top.times2(ka, 6n, ga, ta), Li.le([ka], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n24()}}], Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.k{Nms.n31()}, (lka, Unit{}), {==}),
    meet.scaled.em(c0, ea, ka, Cm.k.eq(65387, c0, hc0)),
    (%Equal.sym(Nat, Q.times2(Nms.n25(), Q.times2(6n, ga)), Q.times2(Nms.n31(), ga), Equal.sym(Nat, Q.times2(Nms.n31(), ga), Q.times2(Nms.n25(), Q.times2(6n, ga)), Dg.times2.add(6n, Nms.n25(), ga))) :
      Dg.Eq(Dg.Lose(ka, Q.times2(Nms.n25(), ga)), Dg.Lose(j, _));
     Dg.lose.move(ka, Nms.n25(), j, Nms.n31(), ga, Li.eq([ka], [], Li.E.a{Li.E.v{0n}, Li.E.k{Nms.n31()}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.k{Nms.n25()}}, Unit{}, {==}, {==}))))

def some.use(-w: Nat, -n: Nat, -G: Type, r: Dg.Some(w, n), f: @+k: Nat -> @+t: Dg.Top(k, n) -> @+l: Li.Le(1n+k, w) -> G) -> G:
  (+k, r1) = r
  (+t, +l) = r1
  f(k)(t)(l)

def zero.digv(s: Bool) -> {Vi.DigV(Ro.Sign(s)) == 0 : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def add.fin.of.zero(+fs0: U32, +d: U32, +ga: Nat, +ea: Nat, +be: U32,
  +hnz: {U32.is_ne(Gr.U(Q.times2(6n, ga)), 0) == True{} : Bool}) ->
  {Add.fin.of(fs0, d, Gr.U(ga), Gr.U(1n+ea), 0, be) == Ro.Round(fs0, U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(6n, ga))) : U32}:
  +am = Q.times2(6n, ga)
  +by = Ro.Lose(O.Left(0, 6n), U32.sub(Gr.U(1n+ea), be))
  +eby : {by == 0 : U32} = lose.zero(U32.sub(Gr.U(1n+ea), be))
  +eax : {O.Left(Gr.U(ga), 6n) == Gr.U(am) : U32} = Nu.left(6n, ga)
  +fm = Me.Pick(d, U32.sub(O.Left(Gr.U(ga), 6n), by), U32.add(O.Left(Gr.U(ga), 6n), by))
  +efm : {fm == Gr.U(am) : U32} =
    (%Equal.sym(U32, by, 0, eby) : {Me.Pick(d, U32.sub(O.Left(Gr.U(ga), 6n), _), U32.add(O.Left(Gr.U(ga), 6n), _)) == Gr.U(am) : U32};
     %Equal.sym(U32, O.Left(Gr.U(ga), 6n), Gr.U(am), eax) : {Me.Pick(d, U32.sub(_, 0), U32.add(_, 0)) == Gr.U(am) : U32};
     pick.zero(d, Gr.U(am)))
  +fs = Me.Pick(U32.or(fm, Me.Bit(U32.is_eq(d, 0))), fs0, 0)
  +efs : {fs == fs0 : U32} =
    (%Equal.sym(U32, fm, Gr.U(am), efm) : {Me.Pick(U32.or(_, Me.Bit(U32.is_eq(d, 0))), fs0, 0) == fs0 : U32};
     %Equal.sym(Bool, U32.is_ne(U32.or(Gr.U(am), Me.Bit(U32.is_eq(d, 0))), 0), True{}, or.nz.l(Gr.U(am), Me.Bit(U32.is_eq(d, 0)), hnz)) :
       {Bool.pick(U32, _, fs0, 0) == fs0 : U32};
     {==})
  %Equal.sym(U32, fs, fs0, efs) : {Ro.Round(_, U32.add(Gr.U(1n+ea), 2), fm) == Ro.Round(fs0, U32.add(Gr.U(1n+ea), 2), Gr.U(am)) : U32}
  %Equal.sym(U32, fm, Gr.U(am), efm) : {Ro.Round(fs0, U32.add(Gr.U(1n+ea), 2), _) == Ro.Round(fs0, U32.add(Gr.U(1n+ea), 2), Gr.U(am)) : U32}
  {==}

def pure.nz(+a: U32, +sa: Bool, +ea: Nat, +ga: Nat, +ha: Vi.Number<a, sa, ea, ga>, +sb: Bool) ->
  {Add.fin(a, Ro.Sign(sb)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Cl.Class(Me.Word.of(a)), Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}:
  match ha:
    case Vi.Number{+sza, +hca, +fa, +ma, _, +somea, _, +diga, _, _}:
      +d = O.Right(U32.xor(a, Ro.Sign(sb)), Nms.n31())
      some.use(Nms.n24(), ga, {Add.fin(a, Ro.Sign(sb)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Cl.Class(Me.Word.of(a)), Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}, Cm.some.nz(Nms.n24(), ga, fa, somea), +ka0 => +ta0 => +lka0 =>
        +am = Q.times2(6n, ga)
        +fam = Nu.small(Nms.n30(), am, {==}, D.fits.times2(6n, Nms.n24(), ga, fa))
        +hnz = nz.top(Nat.add(ka0, 6n), am, Dg.top.times2(ka0, 6n, ga, ta0), fam)
        %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(a)), Mt.Num(Nms.n23(), sa, ga, Vi.Low(ea)), hca) :
          {Add.fin(a, Ro.Sign(sb)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), _, Cl.Class(Me.Word.of(Ro.Sign(sb))))) : U32}
        %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(Ro.Sign(sb))), Fl.Float.Class.zero{sb}, Cm.zero.class(sb)) :
          {Add.fin(a, Ro.Sign(sb)) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Mt.Num(Nms.n23(), sa, ga, Vi.Low(ea)), _)) : U32}
        %Equal.sym(Word(Nms.n28()), Sd.Word.resize(Nms.n24(), Nms.n28(), N.from(Nms.n24(), ga)), N.from(Nms.n28(), ga), Ne.pad(Nms.n24(), Nms.n28(), ga, fa, {==})) :
          {Add.fin(a, Ro.Sign(sb)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.Real{sa, _, Vi.Low(ea)}}) : U32}
        %Equal.sym(U32, Vi.Sig(a), Ro.Sign(sa), (%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {Vi.Sig(_) == Ro.Sign(sa) : U32}; Vi.sign(sa, Cl.Size(ea, ga)))) :
          {Add.fin.of(_, d, Vi.DigV(a), Vi.DigE(a), Vi.DigV(Ro.Sign(sb)), Vi.DigE(Ro.Sign(sb))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, ga, Vi.Low(ea))) : U32}
        %Equal.sym(U32, Vi.DigV(a), Gr.U(ga), K.p2.fst({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) :
          {Add.fin.of(Ro.Sign(sa), d, _, Vi.DigE(a), Vi.DigV(Ro.Sign(sb)), Vi.DigE(Ro.Sign(sb))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, ga, Vi.Low(ea))) : U32}
        %Equal.sym(U32, Vi.DigE(a), Gr.U(1n+ea), K.p2.snd({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) :
          {Add.fin.of(Ro.Sign(sa), d, Gr.U(ga), _, Vi.DigV(Ro.Sign(sb)), Vi.DigE(Ro.Sign(sb))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, ga, Vi.Low(ea))) : U32}
        %Equal.sym(U32, Vi.DigV(Ro.Sign(sb)), 0, zero.digv(sb)) :
          {Add.fin.of(Ro.Sign(sa), d, Gr.U(ga), Gr.U(1n+ea), _, Vi.DigE(Ro.Sign(sb))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, ga, Vi.Low(ea))) : U32}
        Equal.trans(U32, Add.fin.of(Ro.Sign(sa), d, Gr.U(ga), Gr.U(1n+ea), 0, Vi.DigE(Ro.Sign(sb))),
          Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(am)), Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, ga, Vi.Low(ea))),
          add.fin.of.zero(Ro.Sign(sa), d, ga, ea, Vi.DigE(Ro.Sign(sb)), hnz),
          pure.nz.at(sa, ea, ga, ka0, U32.to_nat(65387), {==}, fa, ma, ta0, lka0)))

# Subcase 1d: Number + Number (|b| <= |a|)
# ----------------------------------------

def qa.fits(+c1: Nat, +e: Nat, +k: Nat, +hc1: {c1 == U32.to_nat(65361) : Nat}, +le: Li.Le(e, Nms.n253()), +lk: Li.Le(k, Nms.n23())) -> Ne.Fits(Nms.n31(), Nat.add(c1, Nat.add(e, k))):
  Su.fits.sum(c1, Nat.add(e, k), Nms.n30(), Cm.k.fits30(65361, c1, hc1, {==}), N.fits.le(Nms.n30(), Nat.add(e, k), Nms.n276(), Li.le([e, k], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n276()}, (le, (lk, Unit{})), {==}), {==}))

def qa.eq.of(+c1: Nat, +e: Nat, +k: Nat, +d: Nat, +hc1: {65361 == Gr.U(c1) : U32}, +ed: Dg.Eq(Nat.add(k, d), Nms.n26())) ->
  {U32.sub(Vi.Low(e), Gr.U(d)) == Gr.U(Nat.add(c1, Nat.add(e, k))) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(c1, Nat.add(e, k))), U32.add(Gr.U(c1), Gr.U(Nat.add(e, k))), Gr.nat(c1, Nat.add(e, k))) : {U32.sub(U32.add(Gr.U(e), 65387), Gr.U(d)) == _ : U32}
  %hc1 : {U32.sub(U32.add(Gr.U(e), 65387), Gr.U(d)) == U32.add(_, Gr.U(Nat.add(e, k))) : U32}
  %Equal.sym(U32, U32.add(Gr.U(e), 65387), U32.add(U32.add(65361, Gr.U(e)), Gr.U(Nms.n26())), Gr.eq([e], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.a{Gr.G.a{Gr.G.k{65361}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.k{Nms.n26()}}}, {==})) :
    {U32.sub(_, Gr.U(d)) == U32.add(65361, Gr.U(Nat.add(e, k))) : U32}
  %ed : {U32.sub(U32.add(U32.add(65361, Gr.U(e)), Gr.U(_)), Gr.U(d)) == U32.add(65361, Gr.U(Nat.add(e, k))) : U32}
  Gr.eq([e, k, d], [], Gr.G.s{Gr.G.a{Gr.G.a{Gr.G.k{65361}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.a{Gr.G.k{65361}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})

def qa.eq(+c1: Nat, +e: Nat, +k: Nat, +hc1: {c1 == U32.to_nat(65361) : Nat}, +lk: Li.Le(k, Nms.n26())) ->
  {U32.sub(Vi.Low(e), Gr.U(Nat.sub(Nms.n26(), k))) == Gr.U(Nat.add(c1, Nat.add(e, k))) : U32}:
  qa.eq.of(c1, e, k, Nat.sub(Nms.n26(), k), Cm.k.eq(65361, c1, hc1), K.le.sub(k, Nms.n26(), lk))

def min28.if(b: Bool, +d: Nat, +f: Nu.Fits(d)) -> {U32.to_nat(Bool.pick(U32, b, Gr.U(d), 28)) == Bool.pick(Nat, b, d, Nms.n28()) : Nat}:
  match b:
    case True{}:
      Nu.to(d, f)
    case False{}:
      {==}

def min28(+d: Nat, +f: Nu.Fits(d)) -> {U32.to_nat(U32.min(Gr.U(d), 28)) == Ro.Least(d, Nms.n28()) : Nat}:
  %Equal.sym(Bool, U32.is_lt(Gr.U(d), 28), Nat.is_lt(d, Nms.n28()), Nu.lt(d, Nms.n28(), f, {==})) : {U32.to_nat(Bool.pick(U32, _, Gr.U(d), 28)) == Ro.Least(d, Nms.n28()) : Nat}
  min28.if(Nat.is_lt(d, Nms.n28()), d, f)

def spec.sum.norm(+sa: Bool, +ea: Nat, +ga: Nat, +ka: Nat, +sb: Bool, +eb: Nat, +gb: Nat, +kb: Nat, +c1: Nat, +hc1: {c1 == U32.to_nat(65361) : Nat},
  +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ma: Li.Le(ea, Nms.n253()), +mb: Li.Le(eb, Nms.n253()),
  +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +lka: Li.Le(ka, Nms.n23()), +lkb: Li.Le(kb, Nms.n23()),
  +lge: Li.Le(Nat.add(eb, kb), Nat.add(ea, ka))) ->
  {Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27())) ==
    Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb,
      N.from(Nms.n28(), Q.times2(Nat.sub(Nms.n26(), ka), ga)),
      N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea, ka), Nat.add(eb, kb)), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))),
      U32.sub(Vi.Low(ea), Gr.U(Nat.sub(Nms.n26(), ka)))) : Fl.Float.Real<Nms.n28()>}:
  +da = Nat.sub(Nms.n26(), ka)
  +db = Nat.sub(Nms.n26(), kb)
  +eda = Li.eq([da, ka], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{Nms.n26()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}, (K.le.sub(ka, Nms.n26(), Li.le([ka], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lka, Unit{}), {==})), Unit{}), {==}, {==})
  +edb = Li.eq([db, kb], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{Nms.n26()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}, (K.le.sub(kb, Nms.n26(), Li.le([kb], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lkb, Unit{}), {==})), Unit{}), {==}, {==})
  +na = Ne.normal(da, 1n+ka, Nms.n26(), ka, sa, ga, Vi.Low(ea), ta, eda)
  +nb = Ne.normal(db, 1n+kb, Nms.n26(), kb, sb, gb, Vi.Low(eb), tb, edb)
  +qa = U32.sub(Vi.Low(ea), Gr.U(da))
  +qb = U32.sub(Vi.Low(eb), Gr.U(db))
  +eqa = qa.eq(c1, ea, ka, hc1, Li.le([ka], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lka, Unit{}), {==}))
  +eqb = qa.eq(c1, eb, kb, hc1, Li.le([kb], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lkb, Unit{}), {==}))
  +fqa = qa.fits(c1, ea, ka, hc1, ma, lka)
  +fqb = qa.fits(c1, eb, kb, hc1, mb, lkb)
  +hge = {(%Equal.sym(U32, qa, Gr.U(Nat.add(c1, Nat.add(ea, ka))), eqa) : {U32.is_ge(_, qb) == True{} : Bool};
           %Equal.sym(U32, qb, Gr.U(Nat.add(c1, Nat.add(eb, kb))), eqb) : {U32.is_ge(Gr.U(Nat.add(c1, Nat.add(ea, ka))), _) == True{} : Bool};
           Nu.ge.yes(Nat.add(c1, Nat.add(ea, ka)), Nat.add(c1, Nat.add(eb, kb)), Nu.small(Nms.n31(), Nat.add(c1, Nat.add(ea, ka)), {==}, fqa), Nu.small(Nms.n31(), Nat.add(c1, Nat.add(eb, kb)), {==}, fqb),
             Li.le([c1, eb, kb, ea, ka], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, (lge, Unit{}), {==}))) : {U32.is_ge(qa, qb) == True{} : Bool}}
  +del = Nat.sub(Nat.add(ea, ka), Nat.add(eb, kb))
  +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, ka), lge)
  +esub = {(%Equal.sym(U32, qa, Gr.U(Nat.add(c1, Nat.add(ea, ka))), eqa) : {U32.sub(_, qb) == Gr.U(del) : U32};
            %Equal.sym(U32, qb, Gr.U(Nat.add(c1, Nat.add(eb, kb))), eqb) : {U32.sub(Gr.U(Nat.add(c1, Nat.add(ea, ka))), _) == Gr.U(del) : U32};
            %edel : {U32.sub(Gr.U(Nat.add(c1, _)), Gr.U(Nat.add(c1, Nat.add(eb, kb)))) == Gr.U(del) : U32};
            Gr.eq([c1, eb, kb, del], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.v{3n}}}}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}}, Gr.G.n{Li.E.v{3n}}, {==})) : {U32.sub(qa, qb) == Gr.U(del) : U32}}
  +fdel = Nu.small(Nms.n31(), del, {==}, N.fits.le(Nms.n31(), del, Nms.n276(), Li.le([del, eb, kb, ea, ka], [Li.Two{Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.v{0n}}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, Li.Two{Li.E.v{3n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.v{4n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n276()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.v{0n}}, [del, eb, kb, ea, ka]), Li.Ev(Li.E.a{Li.E.v{3n}, Li.E.v{4n}}, [del, eb, kb, ea, ka]), edel), (ma, (lka, Unit{}))), {==}), {==}))
  +fan = Dg.fits.of(Nms.n26(), Q.times2(da, ga), (%eda : Dg.Top(_, Q.times2(da, ga)); %K.add.comm(ka, da) : Dg.Top(_, Q.times2(da, ga)); Dg.top.times2(ka, da, ga, ta)))
  +fbn = Dg.fits.of(Nms.n26(), Q.times2(db, gb), (%edb : Dg.Top(_, Q.times2(db, gb)); %K.add.comm(kb, db) : Dg.Top(_, Q.times2(db, gb)); Dg.top.times2(kb, db, gb, tb)))
  %Equal.sym(Word(Nms.n27()), Sd.Word.resize(Nms.n24(), Nms.n27(), N.from(Nms.n24(), ga)), N.from(Nms.n27(), ga), Ne.pad(Nms.n24(), Nms.n27(), ga, fa, {==})) :
    {Fl.Float.sum(Nms.n27(), Fl.Float.Real{sa, _, Vi.Low(ea)}, Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27())) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Word(Nms.n27()), Sd.Word.resize(Nms.n24(), Nms.n27(), N.from(Nms.n24(), gb)), N.from(Nms.n27(), gb), Ne.pad(Nms.n24(), Nms.n27(), gb, fb, {==})) :
    {Fl.Float.sum(Nms.n27(), Fl.Float.Real{sa, N.from(Nms.n27(), ga), Vi.Low(ea)}, Fl.Float.Real{sb, _, Vi.Low(eb)}) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %(Li.eq([da, ka], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n27()}, (eda, Unit{}), {==}, {==})) :
    {Fl.Float.sum.of(Nms.n27(), Fl.Float.normalize(_, Nms.n27(), sa, N.from(Nms.n27(), ga), Vi.Low(ea)), Fl.Float.normalize(Nms.n27(), Nms.n27(), sb, N.from(Nms.n27(), gb), Vi.Low(eb))) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %(Li.eq([db, kb], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n27()}, (edb, Unit{}), {==}, {==})) :
    {Fl.Float.sum.of(Nms.n27(), Fl.Float.normalize(Nat.add(da, 1n+ka), Nms.n27(), sa, N.from(Nms.n27(), ga), Vi.Low(ea)), Fl.Float.normalize(_, Nms.n27(), sb, N.from(Nms.n27(), gb), Vi.Low(eb))) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Fl.Float.Real<Nms.n27()>, Fl.Float.normalize(Nat.add(da, 1n+ka), Nms.n27(), sa, N.from(Nms.n27(), ga), Vi.Low(ea)), Fl.Float.Real{sa, N.from(Nms.n27(), Q.times2(da, ga)), qa}, na) :
    {Fl.Float.sum.of(Nms.n27(), _, Fl.Float.normalize(Nat.add(db, 1n+kb), Nms.n27(), sb, N.from(Nms.n27(), gb), Vi.Low(eb))) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Fl.Float.Real<Nms.n27()>, Fl.Float.normalize(Nat.add(db, 1n+kb), Nms.n27(), sb, N.from(Nms.n27(), gb), Vi.Low(eb)), Fl.Float.Real{sb, N.from(Nms.n27(), Q.times2(db, gb)), qb}, nb) :
    {Fl.Float.sum.of(Nms.n27(), Fl.Float.Real{sa, N.from(Nms.n27(), Q.times2(da, ga)), qa}, _) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Bool, U32.is_ge(qa, qb), True{}, hge) :
    {Fl.Float.sum.order(_, Nms.n27(), sa, N.from(Nms.n27(), Q.times2(da, ga)), qa, sb, N.from(Nms.n27(), Q.times2(db, gb)), qb) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Word(Nms.n28()), Sd.Word.resize(Nms.n27(), Nms.n28(), N.from(Nms.n27(), Q.times2(da, ga))), N.from(Nms.n28(), Q.times2(da, ga)), Ne.pad(Nms.n27(), Nms.n28(), Q.times2(da, ga), fan, {==})) :
    {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, _, Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(qa, qb), 28)), Nms.n28(), Sd.Word.resize(Nms.n27(), Nms.n28(), N.from(Nms.n27(), Q.times2(db, gb)))), qa) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Word(Nms.n28()), Sd.Word.resize(Nms.n27(), Nms.n28(), N.from(Nms.n27(), Q.times2(db, gb))), N.from(Nms.n28(), Q.times2(db, gb)), Ne.pad(Nms.n27(), Nms.n28(), Q.times2(db, gb), fbn, {==})) :
    {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), Fl.Float.shr_jam(U32.to_nat(U32.min(U32.sub(qa, qb), 28)), Nms.n28(), _), qa) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(U32, U32.sub(qa, qb), Gr.U(del), esub) :
    {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), Fl.Float.shr_jam(U32.to_nat(U32.min(_, 28)), Nms.n28(), N.from(Nms.n28(), Q.times2(db, gb))), qa) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Nat, U32.to_nat(U32.min(Gr.U(del), 28)), Ro.Least(del, Nms.n28()), min28(del, fdel)) :
    {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), Fl.Float.shr_jam(_, Nms.n28(), N.from(Nms.n28(), Q.times2(db, gb))), qa) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Word(Nms.n28()), Fl.Float.shr_jam(Ro.Least(del, Nms.n28()), Nms.n28(), N.from(Nms.n28(), Q.times2(db, gb))), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))),
    Ne.lose.word(Ro.Least(del, Nms.n28()), Nms.n27(), Q.times2(db, gb), N.fits.more(Nms.n27(), 1n, Q.times2(db, gb), fbn))) :
    {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), _, qa) ==
     Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), qa) : Fl.Float.Real<Nms.n28()>}
  {==}

def nat.cmp.flip(a: Nat, b: Nat) -> {Nat.cmp(b, a) == Cmp.flip(Nat.cmp(a, b)) : Cmp}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.cmp.flip(p, q)

def sum.signed.add(+sa: Bool, +sb: Bool, +A: Nat, +B: Nat, +q: U32, h: {Bool.xor(sa, sb) == False{} : Bool}) ->
  {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), B), q) == Fl.Float.Real{sa, N.from(Nms.n28(), Nat.add(A, B)), q} : Fl.Float.Real<Nms.n28()>}:
  %Equal.sym(Bool, Bool.xor(sa, sb), False{}, h) : {Fl.Float.sum.signed(Nms.n27(), _, sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), B), q) == Fl.Float.Real{sa, N.from(Nms.n28(), Nat.add(A, B)), q} : Fl.Float.Real<Nms.n28()>}
  Equal.cong(Word(Nms.n28()), Fl.Float.Real<Nms.n28()>, w => Fl.Float.Real{sa, w, q}, Word.add(Nms.n28(), N.from(Nms.n28(), A), N.from(Nms.n28(), B)), N.from(Nms.n28(), Nat.add(A, B)), N.add(A, B, Nms.n28()))

def sum.signed.sub.gt(+sa: Bool, +sb: Bool, +A: Nat, +B: Nat, +q: U32, h: {Bool.xor(sa, sb) == True{} : Bool}, +fa: Ne.Fits(Nms.n28(), A), +fb: Ne.Fits(Nms.n28(), B), +lt: Li.Le(1n+B, A)) ->
  {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), B), q) == Fl.Float.Real{sa, N.from(Nms.n28(), Nat.sub(A, B)), q} : Fl.Float.Real<Nms.n28()>}:
  %Equal.sym(Bool, Bool.xor(sa, sb), True{}, h) : {Fl.Float.sum.signed(Nms.n27(), _, sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), B), q) == Fl.Float.Real{sa, N.from(Nms.n28(), Nat.sub(A, B)), q} : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Cmp, Word.cmp(Nms.n28(), N.from(Nms.n28(), A), N.from(Nms.n28(), B)), Nat.cmp(A, B), Q.cmp(Nms.n28(), A, B, fa, fb)) :
    {Fl.Float.sum.diff(Nms.n27(), _, sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), B), q) == Fl.Float.Real{sa, N.from(Nms.n28(), Nat.sub(A, B)), q} : Fl.Float.Real<Nms.n28()>}
  +hgt = {(%Equal.sym(Cmp, Nat.cmp(A, B), Cmp.flip(Nat.cmp(B, A)), nat.cmp.flip(B, A)) : {_ == GT{} : Cmp};
           %Equal.sym(Cmp, Nat.cmp(B, A), LT{}, Vi.lt.cmp(B, A, lt)) : {Cmp.flip(_) == GT{} : Cmp}; {==}) : {Nat.cmp(A, B) == GT{} : Cmp}}
  %Equal.sym(Cmp, Nat.cmp(A, B), GT{}, hgt) :
    {Fl.Float.sum.diff(Nms.n27(), _, sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), B), q) == Fl.Float.Real{sa, N.from(Nms.n28(), Nat.sub(A, B)), q} : Fl.Float.Real<Nms.n28()>}
  Equal.cong(Word(Nms.n28()), Fl.Float.Real<Nms.n28()>, w => Fl.Float.Real{sa, w, q}, Word.sub(Nms.n28(), N.from(Nms.n28(), A), N.from(Nms.n28(), B)), N.from(Nms.n28(), Nat.sub(A, B)), N.sub.le(A, B, Nms.n28(), Li.le([B, A], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (lt, Unit{}), {==})))

def sum.signed.sub.eq(+sa: Bool, +sb: Bool, +A: Nat, +q: U32, h: {Bool.xor(sa, sb) == True{} : Bool}) ->
  {Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), A), q) == Fl.Float.Real{False{}, Word.zero(Nms.n28()), q} : Fl.Float.Real<Nms.n28()>}:
  %Equal.sym(Bool, Bool.xor(sa, sb), True{}, h) : {Fl.Float.sum.signed(Nms.n27(), _, sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), A), q) == Fl.Float.Real{False{}, Word.zero(Nms.n28()), q} : Fl.Float.Real<Nms.n28()>}
  %Equal.sym(Cmp, Word.cmp(Nms.n28(), N.from(Nms.n28(), A), N.from(Nms.n28(), A)), EQ{}, W.cmp.same(Nms.n28(), N.from(Nms.n28(), A))) :
    {Fl.Float.sum.diff(Nms.n27(), _, sa, sb, N.from(Nms.n28(), A), N.from(Nms.n28(), A), q) == Fl.Float.Real{False{}, Word.zero(Nms.n28()), q} : Fl.Float.Real<Nms.n28()>}
  {==}

def Add.fin.step(+fs0: U32, +df: Bool, +ax6: U32, +ae: U32, +by: U32) -> U32:
  +diff = Me.Bit(df)
  +fm = Me.Pick(diff, U32.sub(ax6, by), U32.add(ax6, by))
  +fe = U32.add(ae, 2)
  +fs = Me.Pick(U32.or(fm, Me.Bit(U32.is_eq(diff, 0))), fs0, 0)
  Ro.Round(fs, fe, fm)

def Fin.nat(+sa: Bool, +df: Bool, +ea: Nat, +am: Nat, +bm: Nat) -> U32:
  Add.fin.step(Ro.Sign(sa), df, Gr.U(am), Gr.U(1n+ea), Gr.U(bm))

def fin.reduce(+sa: Bool, +ea: Nat, +ga: Nat, +sb: Bool, +eb: Nat, +gb: Nat, +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ma: Li.Le(ea, Nms.n253()), +leb: Li.Le(eb, ea)) ->
  {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), Gr.U(1n+ea), Gr.U(gb), Gr.U(1n+eb)) ==
    Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), Nms.n31()), Q.times2(6n, gb))) : U32}:
  +d = Nat.sub(ea, eb)
  +ed = K.le.sub(eb, ea, leb)
  +esub = {(%ed : {U32.sub(Gr.U(1n+_), Gr.U(1n+eb)) == Gr.U(d) : U32};
            Gr.eq([eb, d], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.v{1n}}, {==})) : {U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)) == Gr.U(d) : U32}}
  +fd = Nu.small(8n, d, {==}, N.fits.le(8n, d, Nms.n253(), Li.le([d, eb, ea], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.k{Nms.n253()}}], Li.E.v{0n}, Li.E.k{Nms.n253()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [d, eb, ea]), Li.Ev(Li.E.v{2n}, [d, eb, ea]), ed), (ma, Unit{})), {==}), {==}))
  +fb6 = Nu.small(Nms.n30(), Q.times2(6n, gb), {==}, D.fits.times2(6n, Nms.n24(), gb, fb))
  %Equal.sym(U32, O.Left(Gr.U(ga), 6n), Gr.U(Q.times2(6n, ga)), Nu.left(6n, ga)) :
    {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), _, Gr.U(1n+ea), Ro.Lose(O.Left(Gr.U(gb), 6n), U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)))) ==
     Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, Nms.n31()), Q.times2(6n, gb))) : U32}
  %Equal.sym(U32, O.Left(Gr.U(gb), 6n), Gr.U(Q.times2(6n, gb)), Nu.left(6n, gb)) :
    {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), Gr.U(Q.times2(6n, ga)), Gr.U(1n+ea), Ro.Lose(_, U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)))) ==
     Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, Nms.n31()), Q.times2(6n, gb))) : U32}
  %Equal.sym(U32, U32.sub(Gr.U(1n+ea), Gr.U(1n+eb)), Gr.U(d), esub) :
    {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), Gr.U(Q.times2(6n, ga)), Gr.U(1n+ea), Ro.Lose(Gr.U(Q.times2(6n, gb)), _)) ==
     Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, Nms.n31()), Q.times2(6n, gb))) : U32}
  %Equal.sym(U32, Ro.Lose(Gr.U(Q.times2(6n, gb)), Gr.U(d)), Gr.U(Dg.Lose(Ro.Least(d, Nms.n31()), Q.times2(6n, gb))), Ro.lose(Q.times2(6n, gb), d, fb6, fd)) :
    {Add.fin.step(Ro.Sign(sa), Bool.xor(sa, sb), Gr.U(Q.times2(6n, ga)), Gr.U(1n+ea), _) ==
     Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, Nms.n31()), Q.times2(6n, gb))) : U32}
  {==}

def fin.nat.add(+sa: Bool, +ea: Nat, +am: Nat, +bm: Nat) ->
  {Fin.nat(sa, False{}, ea, am, bm) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) : U32}:
  %Equal.sym(U32, U32.add(Gr.U(am), Gr.U(bm)), Gr.U(Nat.add(am, bm)), Equal.sym(U32, Gr.U(Nat.add(am, bm)), U32.add(Gr.U(am), Gr.U(bm)), Gr.nat(am, bm))) :
    {Ro.Round(Me.Pick(U32.or(_, 1), Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), _) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) : U32}
  %Equal.sym(Bool, U32.is_ne(U32.or(Gr.U(Nat.add(am, bm)), 1), 0), True{}, Cm.or.one.r(Gr.U(Nat.add(am, bm)))) :
    {Ro.Round(Bool.pick(U32, _, Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(am, bm))) : U32}
  {==}

def fin.nat.sub.gt(+sa: Bool, +ea: Nat, +am: Nat, +bm: Nat, +k: Nat, +top: Dg.Top(k, Nat.sub(am, bm)), +fm: Nu.Fits(Nat.sub(am, bm)), +le: Li.Le(bm, am)) ->
  {Fin.nat(sa, True{}, ea, am, bm) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}:
  %Equal.sym(U32, U32.sub(Gr.U(am), Gr.U(bm)), Gr.U(Nat.sub(am, bm)), Cm.nat.sub(am, bm, le)) :
    {Ro.Round(Me.Pick(U32.or(_, 0), Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), _) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}
  %Equal.sym(U32, U32.or(Gr.U(Nat.sub(am, bm)), 0), Gr.U(Nat.sub(am, bm)), H.u32.or.zero(Gr.U(Nat.sub(am, bm)))) :
    {Ro.Round(Me.Pick(_, Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}
  %Equal.sym(Bool, U32.is_ne(Gr.U(Nat.sub(am, bm)), 0), True{}, nz.top(k, Nat.sub(am, bm), top, fm)) :
    {Ro.Round(Bool.pick(U32, _, Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) == Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(am, bm))) : U32}
  {==}

def fin.nat.sub.eq(+sa: Bool, +ea: Nat, +am: Nat) -> {Fin.nat(sa, True{}, ea, am, am) == Ro.Sign(False{}) : U32}:
  %Equal.sym(U32, U32.sub(Gr.U(am), Gr.U(am)), 0, Gr.eq([am], [], Gr.G.s{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.k{0}, {==})) :
    {Ro.Round(Me.Pick(U32.or(_, 0), Ro.Sign(sa), 0), U32.add(Gr.U(1n+ea), 2), _) == Ro.Sign(False{}) : U32}
  {==}

def top.some(k: Nat, g: Nat, h: Dg.Top(k, g)) -> {Nat.is_eq(g, 0n) == False{} : Bool}:
  match g:
    case 0n:
      K.zero.succ({Nat.is_eq(0n, 0n) == False{} : Bool}, 0n, (%Dg.halved.zero(k) : Dg.Eq(_, 1n); h))
    case 1n+_:
      {==}

def pos.add.nz(a: Nat, +b: Nat, h: Li.Le(1n, a)) -> {Nat.is_eq(Nat.add(a, b), 0n) == False{} : Bool}:
  match a:
    case 0n:
      K.ff({Nat.is_eq(b, 0n) == False{} : Bool}, h)
    case 1n+_:
      {==}

def sub.nz(a: Nat, b: Nat, h: Li.Le(1n+b, a)) -> {Nat.is_eq(Nat.sub(a, b), 0n) == False{} : Bool}:
  match a b:
    case 0n +b0:
      K.ff({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      sub.nz(p, q, h)

def le.ne.lt(a: Nat, b: Nat, le: Li.Le(b, a), ne: {Nat.is_eq(a, b) == False{} : Bool}) -> Li.Le(1n+b, a):
  match a b:
    case 0n 0n:
      K.ft(Li.Le(1n, 0n), ne)
    case 0n 1n+q:
      K.ff(Li.Le(2n+q, 0n), le)
    case 1n+p 0n:
      K.le.of_zero(p)
    case 1n+p 1n+q:
      le.ne.lt(p, q, le, ne)

# Bridge for scaled exact result: spec has (2^ds * M, Low(ea) - ds), machine has (2^6 * M, Low(ea) - 6)
def meet.scaled(+sa: Bool, +ea: Nat, +M: Nat, +ds: Nat, +k0: Nat, +c0: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat},
  +ma: Li.Le(ea, Nms.n253()), +t0: Dg.Top(k0, M), +ls: Li.Le(Nat.add(k0, ds), Nms.n27()), +lm: Li.Le(Nat.add(k0, 6n), Nms.n31())) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Q.times2(ds, M), U32.sub(Vi.Low(ea), Gr.U(ds)))) : U32}:
  +ks = Nat.add(k0, ds)
  +km = Nat.add(k0, 6n)
  +ts = Dg.top.times2(k0, ds, M, t0)
  +tm = Dg.top.times2(k0, 6n, M, t0)
  +fs = {(%K.le.sub(1n+ks, Nms.n28(), ls) : Ne.Fits(_, Q.times2(ds, M)); N.fits.more(1n+ks, Nat.sub(Nms.n28(), 1n+ks), Q.times2(ds, M), Dg.fits.of(ks, Q.times2(ds, M), ts))) : Ne.Fits(Nms.n28(), Q.times2(ds, M))}
  +x = Nat.add(c0, Nat.add(ea, k0))
  +fx = low.sum.fits(c0, Nat.add(ea, k0), hc0, Li.le([ea, k0], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.a{Li.E.v{1n}, Li.E.k{6n}}, Li.E.k{Nms.n31()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n300()}, (ma, (lm, Unit{})), {==}))
  +fe = U32.add(Gr.U(1n+ea), 2)
  +es = {(%Equal.sym(U32, 65387, Gr.U(c0), Cm.k.eq(65387, c0, hc0)) : {U32.add(U32.sub(U32.add(Gr.U(ea), _), Gr.U(ds)), Gr.U(ks)) == Gr.U(x) : U32};
          Gr.eq([ea, c0, ds, k0], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{2n}}}, Gr.G.n{Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{3n}}}}, {==})) : {U32.add(U32.sub(Vi.Low(ea), Gr.U(ds)), Gr.U(ks)) == Gr.U(x) : U32}}
  +em = meet.scaled.em(c0, ea, k0, Cm.k.eq(65387, c0, hc0))
  +edig = {(%Equal.sym(Nat, Q.times2(Nms.n25(), Q.times2(ds, M)), Q.times2(Nat.add(ds, Nms.n25()), M), Equal.sym(Nat, Q.times2(Nat.add(ds, Nms.n25()), M), Q.times2(Nms.n25(), Q.times2(ds, M)), Dg.times2.add(ds, Nms.n25(), M))) :
            Dg.Eq(Dg.Lose(ks, _), Dg.Lose(km, Q.times2(Nms.n25(), Q.times2(6n, M))));
            %Equal.sym(Nat, Q.times2(Nms.n25(), Q.times2(6n, M)), Q.times2(Nms.n31(), M), Equal.sym(Nat, Q.times2(Nms.n31(), M), Q.times2(Nms.n25(), Q.times2(6n, M)), Dg.times2.add(6n, Nms.n25(), M))) :
            Dg.Eq(Dg.Lose(ks, Q.times2(Nat.add(ds, Nms.n25()), M)), Dg.Lose(km, _));
            Dg.lose.move(ks, Nat.add(ds, Nms.n25()), km, Nms.n31(), M, Li.eq([k0, ds], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n31()}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n25()}}}, Unit{}, {==}, {==}))) : Dg.Eq(Mt.Digits(ks, Q.times2(ds, M)), Mt.Digits(km, Q.times2(6n, M)))}
  Mt.meet(Nms.n27(), sa, Q.times2(ds, M), U32.sub(Vi.Low(ea), Gr.U(ds)), ks, x, Q.times2(6n, M), fe, km, ts, fs, ls, fx, es, tm, lm, em, edig)

# Bridge for Lose(3n, -) shifted result: R_s = Dg.Lose(3n, R_m) with k_s >= 25
def meet.lost3.fs(+Rs: Nat, +ks: Nat, +ts: Dg.Top(ks, Rs), +l27: Li.Le(ks, Nms.n27())) -> Ne.Fits(Nms.n28(), Rs):
  %K.le.sub(1n+ks, Nms.n28(), l27) : Ne.Fits(_, Rs)
  N.fits.more(1n+ks, Nat.sub(Nms.n28(), 1n+ks), Rs, Dg.fits.of(ks, Rs, ts))

def meet.lost3.tm(+d: Nat, +Rm: Nat, +Rs: Nat, +ks: Nat, +ks1: Nat, +ts: Dg.Top(ks, Rs), +eRs: Dg.Eq(Dg.Lose(d, Rm), Rs), +ek1: Dg.Eq(1n+ks1, ks)) ->
  Dg.Top(Nat.add(ks, d), Rm):
  %Equal.cong(Nat, Nat, n => Nat.add(n, d), 1n+ks1, ks, ek1) : Dg.Eq(Q.halved(_, Rm), 1n)
  %Dg.halved.lose(ks1, d, Rm) : Dg.Eq(_, 1n)
  %Equal.sym(Nat, 1n+ks1, ks, ek1) : Dg.Eq(Q.halved(_, Dg.Lose(d, Rm)), 1n)
  %Equal.sym(Nat, Dg.Lose(d, Rm), Rs, eRs) : Dg.Eq(Q.halved(ks, _), 1n)
  ts

def meet.lost3.fx(+c0: Nat, +ea: Nat, +ks: Nat, +kbase: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat},
  +ma: Li.Le(ea, Nms.n253()), +l27: Li.Le(ks, Nms.n27()), +ekb: Dg.Eq(Nat.add(3n, kbase), ks)) ->
  Ne.Fits(Nms.n31(), Nat.add(c0, Nat.add(ea, kbase))):
  low.sum.fits(c0, Nat.add(ea, kbase), hc0,
    Li.le([ea, kbase], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n27()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n300()},
      (ma, (K.le.trans(kbase, ks, Nms.n27(), (%ekb : Li.Le(kbase, _); %K.add.comm(kbase, 3n) : Li.Le(kbase, _); K.le.add(kbase, 3n)), l27), Unit{})), {==}))

def meet.lost3.es(+c0: Nat, +ea: Nat, +ks: Nat, +kbase: Nat, +ec0: {65387 == Gr.U(c0) : U32}, +ekb: Dg.Eq(Nat.add(3n, kbase), ks)) ->
  {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(ks)) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}:
  %ekb : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(_)) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}
  %Equal.sym(U32, Gr.U(Nat.add(c0, Nat.add(ea, kbase))), U32.add(Gr.U(c0), Gr.U(Nat.add(ea, kbase))), Gr.nat(c0, Nat.add(ea, kbase))) :
    {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(Nat.add(3n, kbase))) == _ : U32}
  %ec0 : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(Nat.add(3n, kbase))) == U32.add(_, Gr.U(Nat.add(ea, kbase))) : U32}
  Gr.eq([ea, kbase], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.k{3}}, Gr.G.n{Li.E.a{Li.E.k{3n}, Li.E.v{1n}}}}, Gr.G.a{Gr.G.k{65387}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})

def meet.lost3.em(+c0: Nat, +ea: Nat, +ks: Nat, +kbase: Nat, +ec0: {65387 == Gr.U(c0) : U32}, +ekb: Dg.Eq(Nat.add(3n, kbase), ks)) ->
  {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(ks, 3n))) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}:
  %ekb : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(_, 3n))) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}
  %K.add.comm(kbase, 3n) : {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(Nat.add(_, 3n))) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}
  %Equal.sym(Nat, Nat.add(Nat.add(kbase, 3n), 3n), Nat.add(kbase, 6n), K.add.assoc(kbase, 3n, 3n)) :
    {U32.add(U32.add(U32.add(Gr.U(1n+ea), 2), 65378), Gr.U(_)) == Gr.U(Nat.add(c0, Nat.add(ea, kbase))) : U32}
  meet.scaled.em(c0, ea, kbase, ec0)

def meet.lost3.edig.c(+c: Nat, +d: Nat, +Rm: Nat, +Rs: Nat, +ks: Nat, +r: Nat,
  +eRs: Dg.Eq(Dg.Lose(d, Rm), Rs), +er: Dg.Eq(Nat.add(c, r), ks)) ->
  Dg.Eq(Dg.Lose(ks, Q.times2(c, Rs)), Dg.Lose(Nat.add(ks, d), Q.times2(c, Rm))):
  %er : Dg.Eq(Dg.Lose(_, Q.times2(c, Rs)), Dg.Lose(Nat.add(ks, d), Q.times2(c, Rm)))
  %Equal.sym(Nat, Dg.Lose(Nat.add(c, r), Q.times2(c, Rs)), Dg.Lose(r, Rs), Dg.lose.scale(r, c, Rs)) : Dg.Eq(_, Dg.Lose(Nat.add(ks, d), Q.times2(c, Rm)))
  %eRs : Dg.Eq(Dg.Lose(r, _), Dg.Lose(Nat.add(ks, d), Q.times2(c, Rm)))
  %Dg.lose.add(d, r, Rm) : Dg.Eq(_, Dg.Lose(Nat.add(ks, d), Q.times2(c, Rm)))
  %er : Dg.Eq(Dg.Lose(Nat.add(d, r), Rm), Dg.Lose(Nat.add(_, d), Q.times2(c, Rm)))
  %Equal.sym(Nat, Nat.add(Nat.add(c, r), d), Nat.add(c, Nat.add(r, d)), K.add.assoc(c, r, d)) : Dg.Eq(Dg.Lose(Nat.add(d, r), Rm), Dg.Lose(_, Q.times2(c, Rm)))
  %K.add.comm(d, r) : Dg.Eq(Dg.Lose(Nat.add(d, r), Rm), Dg.Lose(Nat.add(c, _), Q.times2(c, Rm)))
  Equal.sym(Nat, Dg.Lose(Nat.add(c, Nat.add(d, r)), Q.times2(c, Rm)), Dg.Lose(Nat.add(d, r), Rm), Dg.lose.scale(Nat.add(d, r), c, Rm))

def meet.lost3.edig(+Rm: Nat, +Rs: Nat, +ks: Nat, +r: Nat, +eRs: Dg.Eq(Dg.Lose(3n, Rm), Rs), +er: Dg.Eq(Nat.add(Nms.n25(), r), ks)) ->
  Dg.Eq(Mt.Digits(ks, Rs), Mt.Digits(Nat.add(ks, 3n), Rm)):
  meet.lost3.edig.c(Nms.n25(), 3n, Rm, Rs, ks, r, eRs, er)

def meet.lost3.of(+sa: Bool, +ea: Nat, +Rm: Nat, +Rs: Nat, +ks: Nat, +c0: Nat, +r: Nat, +ks1: Nat, +kbase: Nat,
  +hc0: {c0 == U32.to_nat(65387) : Nat}, +ma: Li.Le(ea, Nms.n253()), +ts: Dg.Top(ks, Rs), +l27: Li.Le(ks, Nms.n27()),
  +eRs: Dg.Eq(Dg.Lose(3n, Rm), Rs), +er: Dg.Eq(Nat.add(Nms.n25(), r), ks), +ek1: Dg.Eq(1n+ks1, ks), +ekb: Dg.Eq(Nat.add(3n, kbase), ks),
  +ec0: {65387 == Gr.U(c0) : U32}) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}:
  Mt.meet(Nms.n27(), sa, Rs, U32.sub(Vi.Low(ea), 3), ks, Nat.add(c0, Nat.add(ea, kbase)), Rm, U32.add(Gr.U(1n+ea), 2), Nat.add(ks, 3n),
    ts,
    meet.lost3.fs(Rs, ks, ts, l27),
    l27,
    meet.lost3.fx(c0, ea, ks, kbase, hc0, ma, l27, ekb),
    meet.lost3.es(c0, ea, ks, kbase, ec0, ekb),
    meet.lost3.tm(3n, Rm, Rs, ks, ks1, ts, eRs, ek1),
    K.le.trans(Nat.add(ks, 3n), Nms.n30(), Nms.n31(), (%K.add.comm(3n, ks) : Li.Le(_, Nms.n30()); K.le.mono(3n, ks, Nms.n27(), l27)), {==}),
    meet.lost3.em(c0, ea, ks, kbase, ec0, ekb),
    meet.lost3.edig(Rm, Rs, ks, r, eRs, er))

def meet.lost3(+sa: Bool, +ea: Nat, +Rm: Nat, +ks: Nat, +c0: Nat, +hc0: {c0 == U32.to_nat(65387) : Nat},
  +ma: Li.Le(ea, Nms.n253()), +ts: Dg.Top(ks, Dg.Lose(3n, Rm)), +l25: Li.Le(Nms.n25(), ks), +l27: Li.Le(ks, Nms.n27())) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Dg.Lose(3n, Rm), U32.sub(Vi.Low(ea), 3))) : U32}:
  meet.lost3.of(sa, ea, Rm, Dg.Lose(3n, Rm), ks, c0, Nat.sub(ks, Nms.n25()), Nat.sub(ks, 1n), Nat.sub(ks, 3n),
    hc0, ma, ts, l27, {==},
    K.le.sub(Nms.n25(), ks, l25),
    K.le.sub(1n, ks, K.le.trans(1n, Nms.n25(), ks, {==}, l25)),
    K.le.sub(3n, ks, K.le.trans(3n, Nms.n25(), ks, {==}, l25)),
    Cm.k.eq(65387, c0, hc0))

# Subcase 1d-1: ea == 0 (so eb == 0, gb <= ga)
def pure.nn.zero.sub(eq: Bool, +sa: Bool, +ga: Nat, +ka: Nat, +sb: Bool, +gb: Nat, +da: Nat,
  +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ta: Dg.Top(ka, ga), +lka: Li.Le(ka, Nms.n23()), +lgb: Li.Le(gb, ga),
  +eda: Dg.Eq(Nat.add(ka, da), Nms.n26()), +hdf: {Bool.xor(sa, sb) == True{} : Bool}, +heq: {Nat.is_eq(ga, gb) == eq : Bool}) ->
  {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}:
  match eq:
    case True{}:
      +eab = K.eq.nat(ga, gb, heq)
      %eab :
        {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, _)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Q.times2(da, _)), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Q.times2(da, ga)), U32.sub(Vi.Low(0n), Gr.U(da))),
        Fl.Float.Real{False{}, Word.zero(Nms.n28()), U32.sub(Vi.Low(0n), Gr.U(da))}, sum.signed.sub.eq(sa, sb, Q.times2(da, ga), U32.sub(Vi.Low(0n), Gr.U(da)), hdf)) :
        {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, ga)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      %Equal.sym(U32, Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), False{}, 0n, U32.sub(Vi.Low(0n), Gr.U(da)))), Ro.Sign(False{}), Mt.out.none(Nms.n27(), False{}, U32.sub(Vi.Low(0n), Gr.U(da)))) :
        {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, ga)) == _ : U32}
      fin.nat.sub.eq(sa, 0n, Q.times2(6n, ga))
    case False{}:
      +lt = le.ne.lt(ga, gb, lgb, heq)
      +M = Nat.sub(ga, gb)
      +fM = N.fits.le(1n+ka, M, ga, Li.le([M, ga, gb], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [M, ga, gb]), Li.Ev(Li.E.v{1n}, [M, ga, gb]), K.le.sub(gb, ga, lgb)), Unit{}), {==}), Dg.fits.of(ka, ga, ta))
      +sm = Cm.some.nz(1n+ka, M, fM, sub.nz(ga, gb, lt))
      +fAs = N.fits.more(Nms.n27(), 1n, Q.times2(da, ga), Dg.fits.of(Nms.n26(), Q.times2(da, ga), (%eda : Dg.Top(_, Q.times2(da, ga)); Dg.top.times2(ka, da, ga, ta))))
      +fBs = N.fits.le(Nms.n28(), Q.times2(da, gb), Q.times2(da, ga), D.times2.le(da, gb, ga, lgb), fAs)
      +ltD = times2.lt(da, gb, ga, lt)
      +hsub = sum.signed.sub.gt(sa, sb, Q.times2(da, ga), Q.times2(da, gb), U32.sub(Vi.Low(0n), Gr.U(da)), hdf, fAs, fBs, ltD)
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da))),
        Fl.Float.Real{sa, N.from(Nms.n28(), Nat.sub(Q.times2(da, ga), Q.times2(da, gb))), U32.sub(Vi.Low(0n), Gr.U(da))}, hsub) :
        {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      some.use(1n+ka, M, {Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}, sm, +k0 => +t0 => +lk0 =>
        +tm = {(%Equal.sym(Nat, Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, M), times2.sub(6n, ga, gb)) : Dg.Top(Nat.add(k0, 6n), _); Dg.top.times2(k0, 6n, M, t0)) : Dg.Top(Nat.add(k0, 6n), Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)))}
        +fm = Nu.small(Nms.n30(), Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), {==},
          N.fits.le(Nms.n30(), Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga),
            Li.le([Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga), Q.times2(6n, gb)], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga), Q.times2(6n, gb)]), Li.Ev(Li.E.v{1n}, [Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, ga), Q.times2(6n, gb)]), K.le.sub(Q.times2(6n, gb), Q.times2(6n, ga), D.times2.le(6n, gb, ga, lgb))), Unit{}), {==}),
            D.fits.times2(6n, Nms.n24(), ga, fa)))
        %Equal.sym(U32, Fin.nat(sa, True{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)))),
          fin.nat.sub.gt(sa, 0n, Q.times2(6n, ga), Q.times2(6n, gb), Nat.add(k0, 6n), tm, fm, D.times2.le(6n, gb, ga, lgb))) :
          {_ == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}
        %Equal.sym(Nat, Nat.sub(Q.times2(6n, ga), Q.times2(6n, gb)), Q.times2(6n, M), times2.sub(6n, ga, gb)) :
          {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(_)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}
        %Equal.sym(Nat, Nat.sub(Q.times2(da, ga), Q.times2(da, gb)), Q.times2(da, M), times2.sub(da, ga, gb)) :
          {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, _, U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}
        meet.scaled(sa, 0n, M, da, k0, U32.to_nat(65387), {==}, {==}, t0,
          Li.le([k0, da, ka], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n27()}, (lk0, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, [k0, da, ka]), Li.Ev(Li.E.k{Nms.n26()}, [k0, da, ka]), eda), Unit{})), {==}),
          Li.le([k0, ka], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.k{Nms.n31()}, (lk0, (lka, Unit{})), {==})))

def pure.nn.zero.sign(df: Bool, +sa: Bool, +ga: Nat, +ka: Nat, +sb: Bool, +gb: Nat, +kb: Nat, +da: Nat,
  +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +lka: Li.Le(ka, Nms.n23()), +lgb: Li.Le(gb, ga),
  +eda: Dg.Eq(Nat.add(ka, da), Nms.n26()), +hdf: {Bool.xor(sa, sb) == df : Bool}) ->
  {Fin.nat(sa, df, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}:
  match df:
    case False{}:
      +M = Nat.add(ga, gb)
      +hadd = sum.signed.add(sa, sb, Q.times2(da, ga), Q.times2(da, gb), U32.sub(Vi.Low(0n), Gr.U(da)), hdf)
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da))),
        Fl.Float.Real{sa, N.from(Nms.n28(), Nat.add(Q.times2(da, ga), Q.times2(da, gb))), U32.sub(Vi.Low(0n), Gr.U(da))}, hadd) :
        {Fin.nat(sa, False{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      %Equal.sym(U32, Fin.nat(sa, False{}, 0n, Q.times2(6n, ga), Q.times2(6n, gb)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Nat.add(Q.times2(6n, ga), Q.times2(6n, gb)))),
        fin.nat.add(sa, 0n, Q.times2(6n, ga), Q.times2(6n, gb))) : {_ == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Nat.add(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}
      %Cl.times2.sum(6n, ga, gb) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(_)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Nat.add(Q.times2(da, ga), Q.times2(da, gb)), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}
      %Cl.times2.sum(da, ga, gb) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, _, U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}
      +fM = Su.fits.sum(ga, gb, 1n+ka, Dg.fits.of(ka, ga, ta), N.fits.le(1n+ka, gb, ga, lgb, Dg.fits.of(ka, ga, ta)))
      +nzM = pos.add.nz(ga, gb, pos.lt.zero(ga, top.some(ka, ga, ta)))
      +sm = Cm.some.nz(2n+ka, M, fM, nzM)
      some.use(2n+ka, M, {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n), 2), Gr.U(Q.times2(6n, M))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Q.times2(da, M), U32.sub(Vi.Low(0n), Gr.U(da)))) : U32}, sm, +k0 => +t0 => +lk0 =>
        meet.scaled(sa, 0n, M, da, k0, U32.to_nat(65387), {==}, {==}, t0,
          Li.le([k0, da, ka], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n27()}, (lk0, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, [k0, da, ka]), Li.Ev(Li.E.k{Nms.n26()}, [k0, da, ka]), eda), Unit{})), {==}),
          Li.le([k0, ka], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.v{1n}}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.k{Nms.n31()}, (lk0, (lka, Unit{})), {==})))
    case True{}:
      pure.nn.zero.sub(Nat.is_eq(ga, gb), sa, ga, ka, sb, gb, da, fa, fb, ta, lka, lgb, eda, hdf, {==})

def pure.nn.zero(+sa: Bool, +ga: Nat, +ka: Nat, +sb: Bool, +gb: Nat, +kb: Nat,
  +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +lka: Li.Le(ka, Nms.n23()), +lkb: Li.Le(kb, Nms.n23()), +lgb: Li.Le(gb, ga)) ->
  {Fin.nat(sa, Bool.xor(sa, sb), 0n, Q.times2(6n, ga), Dg.Lose(Ro.Least(0n, Nms.n31()), Q.times2(6n, gb))) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb,
      N.from(Nms.n28(), Q.times2(Nat.sub(Nms.n26(), ka), ga)),
      N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(ka, kb), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))),
      U32.sub(Vi.Low(0n), Gr.U(Nat.sub(Nms.n26(), ka))))}) : U32}:
  +da = Nat.sub(Nms.n26(), ka)
  +db = Nat.sub(Nms.n26(), kb)
  +eda = K.le.sub(ka, Nms.n26(), Li.le([ka], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lka, Unit{}), {==}))
  +edb = K.le.sub(kb, Nms.n26(), Li.le([kb], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lkb, Unit{}), {==}))
  +lkba = top.mono.k(ka, ga, kb, gb, ta, tb, lgb)
  +del = Nat.sub(ka, kb)
  +edel = K.le.sub(kb, ka, lkba)
  +hlt28 = K.le.lt(del, Nms.n28(), Li.le([del, kb, ka], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n28()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [del, kb, ka]), Li.Ev(Li.E.v{2n}, [del, kb, ka]), edel), (lka, Unit{})), {==}))
  +eBs = {(%Equal.sym(Bool, Nat.is_lt(del, Nms.n28()), True{}, hlt28) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, Nms.n28()), Q.times2(db, gb)), Q.times2(da, gb));
           Dg.lose.move(del, db, 0n, da, gb, Li.eq([del, da, db, kb, ka], [Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{0n}}, Li.E.v{4n}}, Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}}, Li.Two{Li.E.k{Nms.n26()}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{0n}, Li.E.v{2n}}, (edel, (eda, (Li.flip(Li.E.a{Li.E.v{3n}, Li.E.v{2n}}, Li.E.k{Nms.n26()}, [del, da, db, kb, ka], edb), Unit{}))), {==}, {==}))) :
          Dg.Eq(Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Q.times2(da, gb))}
  %Equal.sym(Nat, Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Q.times2(da, gb), eBs) :
    {Fin.nat(sa, Bool.xor(sa, sb), 0n, Q.times2(6n, ga), Q.times2(6n, gb)) ==
     Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(da, ga)), N.from(Nms.n28(), _), U32.sub(Vi.Low(0n), Gr.U(da)))}) : U32}
  pure.nn.zero.sign(Bool.xor(sa, sb), sa, ga, ka, sb, gb, kb, da, fa, fb, ta, tb, lka, lgb, eda, {==})

# Subcase 1d-2: ea >= 1 (so ka == 23, da == 3), d <= 1 (exact!)
def meet.times3.c(+sa: Bool, +ea: Nat, +M: Nat, +k0: Nat, +c2: Nat, +hc2: {c2 == U32.to_nat(65384) : Nat},
  +ma: Li.Le(ea, Nms.n253()), +t0: Dg.Top(k0, M), +fM: Ne.Fits(Nms.n28(), M), +lk0: Li.Le(k0, Nms.n27()), +tm: Dg.Top(Nat.add(k0, 3n), Q.times2(3n, M))) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(3n, M))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}:
  +km = Nat.add(k0, 3n)
  +x = Nat.add(c2, Nat.add(ea, k0))
  +fx = Su.fits.sum(c2, Nat.add(ea, k0), Nms.n30(), Cm.k.fits30(65384, c2, hc2, {==}), N.fits.le(Nms.n30(), Nat.add(ea, k0), Nms.n280(), Li.le([ea, k0], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n253()}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n27()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.k{Nms.n280()}, (ma, (lk0, Unit{})), {==}), {==}))
  +fe = U32.add(Gr.U(1n+ea), 2)
  +ec2 = Cm.k.eq(65384, c2, hc2)
  +es = {(%Equal.sym(U32, Gr.U(x), U32.add(Gr.U(c2), Gr.U(Nat.add(ea, k0))), Gr.nat(c2, Nat.add(ea, k0))) : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(k0)) == _ : U32};
          %ec2 : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(k0)) == U32.add(_, Gr.U(Nat.add(ea, k0))) : U32};
          Gr.eq([ea, k0], [], Gr.G.a{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.k{3}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.a{Gr.G.k{65384}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})) : {U32.add(U32.sub(Vi.Low(ea), 3), Gr.U(k0)) == Gr.U(x) : U32}}
  +em = {(%Equal.sym(U32, Gr.U(x), U32.add(Gr.U(c2), Gr.U(Nat.add(ea, k0))), Gr.nat(c2, Nat.add(ea, k0))) : {U32.add(U32.add(fe, 65378), Gr.U(km)) == _ : U32};
          %ec2 : {U32.add(U32.add(fe, 65378), Gr.U(km)) == U32.add(_, Gr.U(Nat.add(ea, k0))) : U32};
          Gr.eq([ea, k0], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.k{2}}, Gr.G.k{65378}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.k{3n}}}}, Gr.G.a{Gr.G.k{65384}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})) : {U32.add(U32.add(fe, 65378), Gr.U(km)) == Gr.U(x) : U32}}
  +edig = {(%Equal.sym(Nat, Q.times2(Nms.n25(), Q.times2(3n, M)), Q.times2(Nms.n28(), M), Equal.sym(Nat, Q.times2(Nms.n28(), M), Q.times2(Nms.n25(), Q.times2(3n, M)), Dg.times2.add(3n, Nms.n25(), M))) :
            Dg.Eq(Dg.Lose(k0, Q.times2(Nms.n25(), M)), Dg.Lose(km, _));
            Dg.lose.move(k0, Nms.n25(), km, Nms.n28(), M, Li.eq([k0], [], Li.E.a{Li.E.v{0n}, Li.E.k{Nms.n28()}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Li.E.k{Nms.n25()}}, Unit{}, {==}, {==}))) : Dg.Eq(Mt.Digits(k0, M), Mt.Digits(km, Q.times2(3n, M)))}
  Mt.meet(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3), k0, x, Q.times2(3n, M), fe, km, t0, fM, lk0, fx, es, tm, Li.le([k0], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n27()}}], Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Li.E.k{Nms.n31()}, (lk0, Unit{}), {==}), em, edig)

def meet.times3(+sa: Bool, +ea: Nat, +M: Nat, +k0: Nat, +ma: Li.Le(ea, Nms.n253()), +t0: Dg.Top(k0, M), +lk0: Li.Le(k0, Nms.n27())) ->
  {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(3n, M))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}:
  +fM = {(%K.le.sub(1n+k0, Nms.n28(), lk0) : Ne.Fits(_, M); N.fits.more(1n+k0, Nat.sub(Nms.n28(), 1n+k0), M, Dg.fits.of(k0, M, t0))) : Ne.Fits(Nms.n28(), M)}
  +tm = Dg.top.times2(k0, 3n, M, t0)
  meet.times3.c(sa, ea, M, k0, U32.to_nat(65384), {==}, ma, t0, fM, lk0, tm)

def pure.nn.near.sub(eq: Bool, +sa: Bool, +ea: Nat, +sb: Bool, +As: Nat, +Bs: Nat, +ma: Li.Le(ea, Nms.n253()),
  +tAs: Dg.Top(Nms.n26(), As), +fAs27: Ne.Fits(Nms.n27(), As), +fAs28: Ne.Fits(Nms.n28(), As), +fBs28: Ne.Fits(Nms.n28(), Bs),
  +lBA: Li.Le(Bs, As), +hdf: {Bool.xor(sa, sb) == True{} : Bool}, +heq: {Nat.is_eq(As, Bs) == eq : Bool}) ->
  {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), Bs), U32.sub(Vi.Low(ea), 3))}) : U32}:
  match eq:
    case True{}:
      +eab = K.eq.nat(As, Bs, heq)
      %eab :
        {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, _)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), _), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), As), U32.sub(Vi.Low(ea), 3)),
        Fl.Float.Real{False{}, Word.zero(Nms.n28()), U32.sub(Vi.Low(ea), 3)}, sum.signed.sub.eq(sa, sb, As, U32.sub(Vi.Low(ea), 3), hdf)) :
        {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, As)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      %Equal.sym(U32, Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), False{}, 0n, U32.sub(Vi.Low(ea), 3))), Ro.Sign(False{}), Mt.out.none(Nms.n27(), False{}, U32.sub(Vi.Low(ea), 3))) :
        {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, As)) == _ : U32}
      fin.nat.sub.eq(sa, ea, Q.times2(3n, As))
    case False{}:
      +lt = le.ne.lt(As, Bs, lBA, heq)
      +M = Nat.sub(As, Bs)
      +fM27 = N.fits.le(Nms.n27(), M, As, Li.le([M, As, Bs], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [M, As, Bs]), Li.Ev(Li.E.v{1n}, [M, As, Bs]), K.le.sub(Bs, As, lBA)), Unit{}), {==}), fAs27)
      +sm = Cm.some.nz(Nms.n27(), M, fM27, sub.nz(As, Bs, lt))
      +hsub = sum.signed.sub.gt(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf, fAs28, fBs28, lt)
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), Bs), U32.sub(Vi.Low(ea), 3)),
        Fl.Float.Real{sa, N.from(Nms.n28(), M), U32.sub(Vi.Low(ea), 3)}, hsub) :
        {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      some.use(Nms.n27(), M, {Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}, sm, +k0 => +t0 => +lk0 =>
        +tm = {(%Equal.sym(Nat, Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, M), times2.sub(3n, As, Bs)) : Dg.Top(Nat.add(k0, 3n), _); Dg.top.times2(k0, 3n, M, t0)) : Dg.Top(Nat.add(k0, 3n), Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)))}
        +fm = Nu.small(Nms.n30(), Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), {==},
          N.fits.le(Nms.n30(), Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As),
            Li.le([Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As), Q.times2(3n, Bs)], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As), Q.times2(3n, Bs)]), Li.Ev(Li.E.v{1n}, [Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, As), Q.times2(3n, Bs)]), K.le.sub(Q.times2(3n, Bs), Q.times2(3n, As), D.times2.le(3n, Bs, As, lBA))), Unit{}), {==}),
            D.fits.times2(3n, Nms.n27(), As, fAs27)))
        %Equal.sym(U32, Fin.nat(sa, True{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)))),
          fin.nat.sub.gt(sa, ea, Q.times2(3n, As), Q.times2(3n, Bs), Nat.add(k0, 3n), tm, fm, D.times2.le(3n, Bs, As, lBA))) :
          {_ == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}
        %Equal.sym(Nat, Nat.sub(Q.times2(3n, As), Q.times2(3n, Bs)), Q.times2(3n, M), times2.sub(3n, As, Bs)) :
          {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(_)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}
        meet.times3(sa, ea, M, k0, ma, t0, Li.le([k0], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n27()}}], Li.E.v{0n}, Li.E.k{Nms.n27()}, (lk0, Unit{}), {==})))

def pure.nn.near.of(df: Bool, +sa: Bool, +ea: Nat, +sb: Bool, +As: Nat, +Bs: Nat, +ma: Li.Le(ea, Nms.n253()),
  +tAs: Dg.Top(Nms.n26(), As), +lBA: Li.Le(Bs, As), +hdf: {Bool.xor(sa, sb) == df : Bool}) ->
  {Fin.nat(sa, df, ea, Q.times2(3n, As), Q.times2(3n, Bs)) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), Bs), U32.sub(Vi.Low(ea), 3))}) : U32}:
  match df:
    case False{}:
      +fAs27 = Dg.fits.of(Nms.n26(), As, tAs)
      +fBs27 = N.fits.le(Nms.n27(), Bs, As, lBA, fAs27)
      +M = Nat.add(As, Bs)
      +hadd = sum.signed.add(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf)
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), Bs), U32.sub(Vi.Low(ea), 3)),
        Fl.Float.Real{sa, N.from(Nms.n28(), M), U32.sub(Vi.Low(ea), 3)}, hadd) :
        {Fin.nat(sa, False{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      %Equal.sym(U32, Fin.nat(sa, False{}, ea, Q.times2(3n, As), Q.times2(3n, Bs)), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Nat.add(Q.times2(3n, As), Q.times2(3n, Bs)))),
        fin.nat.add(sa, ea, Q.times2(3n, As), Q.times2(3n, Bs))) : {_ == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}
      %Cl.times2.sum(3n, As, Bs) : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(_)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}
      +fM = Su.fits.sum(As, Bs, Nms.n27(), fAs27, fBs27)
      +sm = Cm.some.nz(Nms.n28(), M, fM, pos.add.nz(As, Bs, pos.lt.zero(As, top.some(Nms.n26(), As, tAs))))
      some.use(Nms.n28(), M, {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Q.times2(3n, M))) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, M, U32.sub(Vi.Low(ea), 3))) : U32}, sm, +k0 => +t0 => +lk0 =>
        meet.times3(sa, ea, M, k0, ma, t0, Li.le([k0], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n28()}}], Li.E.v{0n}, Li.E.k{Nms.n27()}, (lk0, Unit{}), {==})))
    case True{}:
      +fAs27 = Dg.fits.of(Nms.n26(), As, tAs)
      +fAs28 = N.fits.more(Nms.n27(), 1n, As, fAs27)
      +fBs27 = N.fits.le(Nms.n27(), Bs, As, lBA, fAs27)
      +fBs28 = N.fits.more(Nms.n27(), 1n, Bs, fBs27)
      pure.nn.near.sub(Nat.is_eq(As, Bs), sa, ea, sb, As, Bs, ma, tAs, fAs27, fAs28, fBs28, lBA, hdf, {==})

# Subcase 1d-3: ea >= 1 (so ka == 23, da == 3), d >= 2
def least31.ge(b: Bool, +d: Nat, +kb: Nat, +del: Nat, +lkb: Li.Le(kb, Nms.n23()), +edel: Dg.Eq(Nat.add(kb, del), Nat.add(d, Nms.n23())), +ldel: Li.Le(Nms.n28(), del), +hb: {Nat.is_lt(d, Nms.n31()) == b : Bool}) ->
  Li.Le(Nat.add(kb, 6n), Nat.add(Bool.pick(Nat, b, d, Nms.n31()), 3n)):
  match b:
    case True{}:
      Li.le([kb, d, del], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n23()}}}, Li.Two{Li.E.k{Nms.n28()}, Li.E.v{2n}}], Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.v{1n}, Li.E.k{3n}}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, [kb, d, del]), Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n23()}}, [kb, d, del]), edel), (ldel, Unit{})), {==})
    case False{}:
      Li.le([kb], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.k{Nms.n31()}, Li.E.k{3n}}, (lkb, Unit{}), {==})

def least31.ge2(b: Bool, +d: Nat, +l2: Li.Le(2n, d), +hb: {Nat.is_lt(d, Nms.n31()) == b : Bool}) -> Li.Le(2n, Bool.pick(Nat, b, d, Nms.n31())):
  match b:
    case True{}:
      l2
    case False{}:
      {==}

def bs.eq.lose3.lt(c: Bool, +d: Nat, +gb: Nat, +kb: Nat, +db: Nat, +del: Nat,
  +tb: Dg.Top(kb, gb), +lkb: Li.Le(kb, Nms.n23()), +edb: Dg.Eq(Nat.add(kb, db), Nms.n26()), +edel: Dg.Eq(Nat.add(kb, del), Nat.add(d, Nms.n23())),
  +hc: {Nat.is_lt(del, Nms.n28()) == c : Bool}) ->
  Dg.Eq(Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Dg.Lose(3n, Dg.Lose(Ro.Least(d, Nms.n31()), Q.times2(6n, gb)))):
  match c:
    case True{}:
      +dm = Ro.Least(d, Nms.n31())
      %Dg.lose.add(dm, 3n, Q.times2(6n, gb)) : Dg.Eq(Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), _)
      %Equal.sym(Bool, Nat.is_lt(del, Nms.n28()), True{}, hc) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, Nms.n28()), Q.times2(db, gb)), Dg.Lose(Nat.add(dm, 3n), Q.times2(6n, gb)))
      +ld31 = K.le.lt(d, Nms.n31(), Li.le([d, kb, del], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{Nms.n23()}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.k{Nms.n28()}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n31()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.k{Nms.n23()}}, [d, kb, del]), Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, [d, kb, del]), Li.flip(Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.v{0n}, Li.E.k{Nms.n23()}}, [d, kb, del], edel)), (lkb, (K.lt.le(del, Nms.n28(), hc), Unit{}))), {==}))
      %Equal.sym(Bool, Nat.is_lt(d, Nms.n31()), True{}, ld31) : Dg.Eq(Dg.Lose(del, Q.times2(db, gb)), Dg.Lose(Nat.add(Bool.pick(Nat, _, d, Nms.n31()), 3n), Q.times2(6n, gb)))
      Dg.lose.move(del, db, Nat.add(d, 3n), 6n, gb, Li.eq([del, d, db, kb], [Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{Nms.n23()}}}, Li.Two{Li.E.k{Nms.n26()}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.k{6n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.k{3n}}, Li.E.v{2n}}, (edel, (Li.flip(Li.E.a{Li.E.v{3n}, Li.E.v{2n}}, Li.E.k{Nms.n26()}, [del, d, db, kb], edb), Unit{})), {==}, {==}))
    case False{}:
      +dm = Ro.Least(d, Nms.n31())
      %Dg.lose.add(dm, 3n, Q.times2(6n, gb)) : Dg.Eq(Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), _)
      %Equal.sym(Bool, Nat.is_lt(del, Nms.n28()), False{}, hc) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, Nms.n28()), Q.times2(db, gb)), Dg.Lose(Nat.add(dm, 3n), Q.times2(6n, gb)))
      +tbn = {(%edb : Dg.Top(_, Q.times2(db, gb)); Dg.top.times2(kb, db, gb, tb)) : Dg.Top(Nms.n26(), Q.times2(db, gb))}
      +e1 = Dg.lose.all(Nms.n26(), 2n, Q.times2(db, gb), tbn)
      +ldel = K.lt.not(del, Nms.n28(), hc)
      +ldm = least31.ge(Nat.is_lt(d, Nms.n31()), d, kb, del, lkb, edel, ldel, {==})
      +tb6 = Dg.top.times2(kb, 6n, gb, tb)
      +r = Nat.sub(Nat.add(dm, 3n), Nat.add(kb, 6n))
      +er = K.le.sub(Nat.add(kb, 6n), Nat.add(dm, 3n), ldm)
      +e2 = {(%er : Dg.Eq(Dg.Lose(_, Q.times2(6n, gb)), 1n); Dg.lose.all(Nat.add(kb, 6n), r, Q.times2(6n, gb), tb6)) : Dg.Eq(Dg.Lose(Nat.add(dm, 3n), Q.times2(6n, gb)), 1n)}
      Equal.trans(Nat, Dg.Lose(Nms.n28(), Q.times2(db, gb)), 1n, Dg.Lose(Nat.add(dm, 3n), Q.times2(6n, gb)), e1, Equal.sym(Nat, Dg.Lose(Nat.add(dm, 3n), Q.times2(6n, gb)), 1n, e2))

def top.ge25.if(c: Bool, +ks: Nat, +Rs: Nat, +ts: Dg.Top(ks, Rs), +h25: Li.Le(1n, Q.halved(Nms.n25(), Rs)), +e: {Nat.is_lt(ks, Nms.n25()) == c : Bool}) -> Li.Le(Nms.n25(), ks):
  match c:
    case False{}:
      K.lt.not(ks, Nms.n25(), e)
    case True{}:
      +d = Nat.sub(Nms.n25(), 1n+ks)
      +ed = Li.eq([ks, d], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{Nms.n25()}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.k{Nms.n25()}, (K.le.sub(1n+ks, Nms.n25(), K.lt.le(ks, Nms.n25(), e)), Unit{}), {==}, {==})
      +hz = {(%ed : Dg.Eq(Q.halved(_, Rs), 0n);
              %Equal.sym(Nat, Q.halved(Nat.add(ks, 1n+d), Rs), Q.halved(1n+d, Q.halved(ks, Rs)), Dg.halved.add(ks, 1n+d, Rs)) : Dg.Eq(_, 0n);
              %Equal.sym(Nat, Q.halved(ks, Rs), 1n, ts) : Dg.Eq(Q.halved(1n+d, _), 0n);
              Dg.halved.zero(d)) : Dg.Eq(Q.halved(Nms.n25(), Rs), 0n)}
      K.ff(Li.Le(Nms.n25(), ks), (%hz : Li.Le(1n, _); h25))

def top.ge25(+ks: Nat, +Rs: Nat, +ts: Dg.Top(ks, Rs), +h25: Li.Le(1n, Q.halved(Nms.n25(), Rs))) -> Li.Le(Nms.n25(), ks):
  top.ge25.if(Nat.is_lt(ks, Nms.n25()), ks, Rs, ts, h25, {==})

def pure.nn.far.sign(df: Bool, +sa: Bool, +ea: Nat, +ga: Nat, +sb: Bool, +bm: Nat,
  +ma: Li.Le(ea, Nms.n253()), +ta23: Dg.Top(Nms.n23(), ga), +fbm28: Ne.Fits(Nms.n28(), bm), +hdf: {Bool.xor(sa, sb) == df : Bool}) ->
  {Fin.nat(sa, df, ea, Q.times2(6n, ga), bm) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), Dg.Lose(3n, bm)), U32.sub(Vi.Low(ea), 3))}) : U32}:
  match df:
    case False{}:
      +As = Q.times2(3n, ga)
      +Bs = Dg.Lose(3n, bm)
      +tAs = Dg.top.times2(Nms.n23(), 3n, ga, ta23)
      +fAs27 = Dg.fits.of(Nms.n26(), As, tAs)
      +fBs25 = Rd.lose.fits(3n, Nms.n24(), bm, fbm28)
      +fBs27 = N.fits.more(Nms.n25(), 2n, Bs, fBs25)
      +am = Q.times2(6n, ga)
      +eam = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga))
      +eAs2 = Equal.sym(Nat, Q.times2(3n, ga), Nat.double(Q.times2(2n, ga)), Q.times2.out(2n, ga))
      +Rs = Nat.add(As, Bs)
      +Rm = Nat.add(am, bm)
      +hadd = sum.signed.add(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf)
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), Bs), U32.sub(Vi.Low(ea), 3)),
        Fl.Float.Real{sa, N.from(Nms.n28(), Rs), U32.sub(Vi.Low(ea), 3)}, hadd) :
        {Fin.nat(sa, False{}, ea, am, bm) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      %Equal.sym(U32, Fin.nat(sa, False{}, ea, am, bm), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)), fin.nat.add(sa, ea, am, bm)) :
        {_ == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}
      +eL = {(%eam : Dg.Eq(Dg.Lose(3n, Nat.add(_, bm)), Rs);
              %eAs2 : Dg.Eq(Dg.Lose(3n, Nat.add(Q.times2(3n, _), bm)), Nat.add(_, Bs));
              lose.add.even(Q.times2(2n, ga), bm)) : Dg.Eq(Dg.Lose(3n, Rm), Rs)}
      +fRs = Su.fits.sum(As, Bs, Nms.n27(), fAs27, fBs27)
      +sm = Cm.some.nz(Nms.n28(), Rs, fRs, pos.add.nz(As, Bs, pos.lt.zero(As, top.some(Nms.n26(), As, tAs))))
      some.use(Nms.n28(), Rs, {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}, sm, +ks => +ts => +lks =>
        +l26 = top.mono.k(ks, Rs, Nms.n26(), As, ts, tAs, K.le.add(As, Bs))
        %eL : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, _, U32.sub(Vi.Low(ea), 3))) : U32}
        meet.lost3(sa, ea, Rm, ks, U32.to_nat(65387), {==}, ma, (%Equal.sym(Nat, Dg.Lose(3n, Rm), Rs, eL) : Dg.Top(ks, _); ts), Li.le([ks], [Li.Two{Li.E.k{Nms.n26()}, Li.E.v{0n}}], Li.E.k{Nms.n25()}, Li.E.v{0n}, (l26, Unit{}), {==}), Li.le([ks], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n28()}}], Li.E.v{0n}, Li.E.k{Nms.n27()}, (lks, Unit{}), {==})))
    case True{}:
      +As = Q.times2(3n, ga)
      +Bs = Dg.Lose(3n, bm)
      +tAs = Dg.top.times2(Nms.n23(), 3n, ga, ta23)
      +fAs27 = Dg.fits.of(Nms.n26(), As, tAs)
      +fAs28 = N.fits.more(Nms.n27(), 1n, As, fAs27)
      +fBs25 = Rd.lose.fits(3n, Nms.n24(), bm, fbm28)
      +fBs27 = N.fits.more(Nms.n25(), 2n, Bs, fBs25)
      +fBs28 = N.fits.more(Nms.n27(), 1n, Bs, fBs27)
      +tam = Dg.top.times2(Nms.n23(), 6n, ga, ta23)
      +am = Q.times2(6n, ga)
      +eam = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga))
      +eAs2 = Equal.sym(Nat, Q.times2(3n, ga), Nat.double(Q.times2(2n, ga)), Q.times2.out(2n, ga))
      +Rs = Nat.sub(As, Bs)
      +Rm = Nat.sub(am, bm)
      +ltS = fits.lt.top(Nms.n26(), As, Bs, N.fits.more(Nms.n25(), 1n, Bs, fBs25), tAs)
      +ltM = fits.lt.top(Nms.n29(), am, bm, N.fits.more(Nms.n28(), 1n, bm, fbm28), tam)
      +leM = Li.le([bm, am], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (ltM, Unit{}), {==})
      +hsub = sum.signed.sub.gt(sa, sb, As, Bs, U32.sub(Vi.Low(ea), 3), hdf, fAs28, fBs28, ltS)
      %Equal.sym(Fl.Float.Real<Nms.n28()>, Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), As), N.from(Nms.n28(), Bs), U32.sub(Vi.Low(ea), 3)),
        Fl.Float.Real{sa, N.from(Nms.n28(), Rs), U32.sub(Vi.Low(ea), 3)}, hsub) :
        {Fin.nat(sa, True{}, ea, am, bm) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
      +eL = {(%eam : Dg.Eq(Dg.Lose(3n, Nat.sub(_, bm)), Rs);
              %eAs2 : Dg.Eq(Dg.Lose(3n, Nat.sub(Q.times2(3n, _), bm)), Nat.sub(_, Bs));
              lose.sub.even(Q.times2(2n, ga), bm, (%Equal.sym(Nat, Nat.double(Q.times2(2n, ga)), Q.times2(3n, ga), eAs2) : Li.Le(bm, Q.times2(3n, _)); %Equal.sym(Nat, Q.times2(3n, Q.times2(3n, ga)), Q.times2(6n, ga), eam) : Li.Le(bm, _); leM))) : Dg.Eq(Dg.Lose(3n, Rm), Rs)}
      +fRs = N.fits.le(Nms.n27(), Rs, As, Li.le([Rs, As, Bs], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [Rs, As, Bs]), Li.Ev(Li.E.v{1n}, [Rs, As, Bs]), K.le.sub(Bs, As, Li.le([Bs, As], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (ltS, Unit{}), {==}))), Unit{}), {==}), fAs27)
      +sm = Cm.some.nz(Nms.n27(), Rs, fRs, sub.nz(As, Bs, ltS))
      some.use(Nms.n27(), Rs, {Fin.nat(sa, True{}, ea, am, bm) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}, sm, +ks => +ts => +lks =>
        +h25 = sub.top25(As, Bs, tAs, fBs25)
        +l25 = top.ge25(ks, Rs, ts, h25)
        +ks1 = Nat.sub(ks, 1n)
        +ek1 = K.le.sub(1n, ks, Li.le([ks], [Li.Two{Li.E.k{Nms.n25()}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.v{0n}, (l25, Unit{}), {==}))
        +tm = {(%Li.eq([ks1, ks], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.k{3n}}}, Li.E.a{Li.E.v{1n}, Li.E.k{3n}}, (ek1, Unit{}), {==}, {==}) : Dg.Eq(Q.halved(_, Rm), 1n);
                %Dg.halved.lose(ks1, 3n, Rm) : Dg.Eq(_, 1n);
                %Equal.sym(Nat, 1n+ks1, ks, ek1) : Dg.Eq(Q.halved(_, Dg.Lose(3n, Rm)), 1n);
                %Equal.sym(Nat, Dg.Lose(3n, Rm), Rs, eL) : Dg.Top(ks, _); ts) : Dg.Top(Nat.add(ks, 3n), Rm)}
        +fRm = Nu.small(Nms.n30(), Rm, {==}, N.fits.le(Nms.n30(), Rm, am, Li.le([Rm, am, bm], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, [Rm, am, bm]), Li.Ev(Li.E.v{1n}, [Rm, am, bm]), K.le.sub(bm, am, leM)), Unit{}), {==}), Dg.fits.of(Nms.n29(), am, tam)))
        %Equal.sym(U32, Fin.nat(sa, True{}, ea, am, bm), Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)), fin.nat.sub.gt(sa, ea, am, bm, Nat.add(ks, 3n), tm, fRm, leM)) :
          {_ == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, Rs, U32.sub(Vi.Low(ea), 3))) : U32}
        %eL : {Ro.Round(Ro.Sign(sa), U32.add(Gr.U(1n+ea), 2), Gr.U(Rm)) == Mt.Out(Nms.n28(), Mt.Num(Nms.n27(), sa, _, U32.sub(Vi.Low(ea), 3))) : U32}
        meet.lost3(sa, ea, Rm, ks, U32.to_nat(65387), {==}, ma, (%Equal.sym(Nat, Dg.Lose(3n, Rm), Rs, eL) : Dg.Top(ks, _); ts), l25, Li.le([ks], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n27()}}], Li.E.v{0n}, Li.E.k{Nms.n27()}, (lks, Unit{}), {==})))

# Dispatch ea >= 1 by d = ea - eb (0, 1, or >= 2)
def pure.nn.pos.d(d: Nat, +sa: Bool, +ea: Nat, +ga: Nat, +sb: Bool, +eb: Nat, +gb: Nat, +kb: Nat,
  +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ma: Li.Le(ea, Nms.n253()), +ta23: Dg.Top(Nms.n23(), ga), +tb: Dg.Top(kb, gb), +lkb: Li.Le(kb, Nms.n23()),
  +leb: Li.Le(eb, ea), +le: Li.Le(Cl.Size(eb, gb), Cl.Size(ea, ga)), +hd: Dg.Eq(Nat.sub(ea, eb), d)) ->
  {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(d, Nms.n31()), Q.times2(6n, gb))) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb,
      N.from(Nms.n28(), Q.times2(3n, ga)),
      N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea, Nms.n23()), Nat.add(eb, kb)), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))),
      U32.sub(Vi.Low(ea), 3))}) : U32}:
  match d:
    case 0n:
      +ed = {(%hd : Dg.Eq(Nat.add(eb, _), ea); K.le.sub(eb, ea, leb)) : Dg.Eq(Nat.add(eb, 0n), ea)}
      +db = Nat.sub(Nms.n26(), kb)
      +edb = K.le.sub(kb, Nms.n26(), Li.le([kb], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lkb, Unit{}), {==}))
      +del = Nat.sub(Nat.add(ea, Nms.n23()), Nat.add(eb, kb))
      +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, Nms.n23()), Li.le([eb, kb, ea], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{Nms.n23()}}, (leb, (lkb, Unit{})), {==}))
      +edel2 = Li.eq([kb, del, eb, ea], [Li.Two{Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.v{3n}, Li.E.k{Nms.n23()}}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.v{2n}, Li.E.k{0n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{0n}, Li.E.k{Nms.n23()}}, (edel, (Li.flip(Li.E.a{Li.E.v{2n}, Li.E.k{0n}}, Li.E.v{3n}, [kb, del, eb, ea], ed), Unit{})), {==}, {==})
      +tAs = Dg.top.times2(Nms.n23(), 3n, ga, ta23)
      +eam = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga))
      +eeb = Li.eq([eb, ea], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (ed, Unit{}), {==}, {==})
      +lgb = size.same.gb(ea, ga, gb, (%eeb : Li.Le(Cl.Size(_, gb), Cl.Size(ea, ga)); le))
      +hlt28 = K.le.lt(del, Nms.n28(), Li.le([del, kb], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{0n}, Li.E.k{Nms.n23()}}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n28()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [del, kb]), Li.Ev(Li.E.a{Li.E.k{0n}, Li.E.k{Nms.n23()}}, [del, kb]), edel2), Unit{}), {==}))
      +eBs = {(%Equal.sym(Bool, Nat.is_lt(del, Nms.n28()), True{}, hlt28) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, Nms.n28()), Q.times2(db, gb)), Q.times2(3n, gb));
               Dg.lose.move(del, db, 0n, 3n, gb, Li.eq([del, db, kb], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{0n}, Li.E.k{Nms.n23()}}}, Li.Two{Li.E.k{Nms.n26()}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}], Li.E.a{Li.E.v{0n}, Li.E.k{3n}}, Li.E.a{Li.E.k{0n}, Li.E.v{1n}}, (edel2, (Li.flip(Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}, [del, db, kb], edb), Unit{})), {==}, {==}))) :
              Dg.Eq(Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Q.times2(3n, gb))}
      +ebm = Equal.sym(Nat, Q.times2(6n, gb), Q.times2(3n, Q.times2(3n, gb)), Dg.times2.add(3n, 3n, gb))
      %Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), eam) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, _, Q.times2(6n, gb)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Q.times2(6n, gb), Q.times2(3n, Q.times2(3n, gb)), ebm) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), _) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Q.times2(3n, gb), eBs) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), Q.times2(3n, Q.times2(3n, gb))) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), _), U32.sub(Vi.Low(ea), 3))}) : U32}
      pure.nn.near.of(Bool.xor(sa, sb), sa, ea, sb, Q.times2(3n, ga), Q.times2(3n, gb), ma, tAs, D.times2.le(3n, gb, ga, lgb), {==})
    case 1n:
      +ed = {(%hd : Dg.Eq(Nat.add(eb, _), ea); K.le.sub(eb, ea, leb)) : Dg.Eq(Nat.add(eb, 1n), ea)}
      +db = Nat.sub(Nms.n26(), kb)
      +edb = K.le.sub(kb, Nms.n26(), Li.le([kb], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lkb, Unit{}), {==}))
      +del = Nat.sub(Nat.add(ea, Nms.n23()), Nat.add(eb, kb))
      +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, Nms.n23()), Li.le([eb, kb, ea], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{Nms.n23()}}, (leb, (lkb, Unit{})), {==}))
      +edel2 = Li.eq([kb, del, eb, ea], [Li.Two{Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.v{3n}, Li.E.k{Nms.n23()}}}, Li.Two{Li.E.v{3n}, Li.E.a{Li.E.v{2n}, Li.E.k{1n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{1n}, Li.E.k{Nms.n23()}}, (edel, (Li.flip(Li.E.a{Li.E.v{2n}, Li.E.k{1n}}, Li.E.v{3n}, [kb, del, eb, ea], ed), Unit{})), {==}, {==})
      +tAs = Dg.top.times2(Nms.n23(), 3n, ga, ta23)
      +eam = Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), Dg.times2.add(3n, 3n, ga))
      +hlt28 = K.le.lt(del, Nms.n28(), Li.le([del, kb], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.k{Nms.n23()}}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n28()}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [del, kb]), Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.k{Nms.n23()}}, [del, kb]), edel2), Unit{}), {==}))
      +eBs = {(%Equal.sym(Bool, Nat.is_lt(del, Nms.n28()), True{}, hlt28) : Dg.Eq(Dg.Lose(Bool.pick(Nat, _, del, Nms.n28()), Q.times2(db, gb)), Q.times2(2n, gb));
               Dg.lose.move(del, db, 0n, 2n, gb, Li.eq([del, db, kb], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.k{Nms.n23()}}}, Li.Two{Li.E.k{Nms.n26()}, Li.E.a{Li.E.v{2n}, Li.E.v{1n}}}], Li.E.a{Li.E.v{0n}, Li.E.k{2n}}, Li.E.a{Li.E.k{0n}, Li.E.v{1n}}, (edel2, (Li.flip(Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.k{Nms.n26()}, [del, db, kb], edb), Unit{})), {==}, {==}))) :
              Dg.Eq(Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Q.times2(2n, gb))}
      +ebm1 = Dg.lose.move(1n, 6n, 0n, 5n, gb, {==})
      +ebm2 = Equal.sym(Nat, Q.times2(5n, gb), Q.times2(3n, Q.times2(2n, gb)), Dg.times2.add(2n, 3n, gb))
      +ebm = Equal.trans(Nat, Dg.Lose(1n, Q.times2(6n, gb)), Q.times2(5n, gb), Q.times2(3n, Q.times2(2n, gb)), ebm1, ebm2)
      +lBA = Li.le([Q.times2(2n, gb), Q.times2(3n, ga)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (fits.lt.top(Nms.n26(), Q.times2(3n, ga), Q.times2(2n, gb), D.fits.times2(2n, Nms.n24(), gb, fb), tAs), Unit{}), {==})
      %Equal.sym(Nat, Q.times2(6n, ga), Q.times2(3n, Q.times2(3n, ga)), eam) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, _, Dg.Lose(1n, Q.times2(6n, gb))) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Dg.Lose(1n, Q.times2(6n, gb)), Q.times2(3n, Q.times2(2n, gb)), ebm) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), _) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb))), U32.sub(Vi.Low(ea), 3))}) : U32}
      %Equal.sym(Nat, Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Q.times2(2n, gb), eBs) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(3n, Q.times2(3n, ga)), Q.times2(3n, Q.times2(2n, gb))) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), _), U32.sub(Vi.Low(ea), 3))}) : U32}
      pure.nn.near.of(Bool.xor(sa, sb), sa, ea, sb, Q.times2(3n, ga), Q.times2(2n, gb), ma, tAs, lBA, {==})
    case 2n++p:
      +d2 = Nat.add(2n, p)
      +ed = {(%hd : Dg.Eq(Nat.add(eb, _), ea); K.le.sub(eb, ea, leb)) : Dg.Eq(Nat.add(eb, d2), ea)}
      +db = Nat.sub(Nms.n26(), kb)
      +edb = K.le.sub(kb, Nms.n26(), Li.le([kb], [Li.Two{Li.E.v{0n}, Li.E.k{Nms.n23()}}], Li.E.v{0n}, Li.E.k{Nms.n26()}, (lkb, Unit{}), {==}))
      +del = Nat.sub(Nat.add(ea, Nms.n23()), Nat.add(eb, kb))
      +edel = K.le.sub(Nat.add(eb, kb), Nat.add(ea, Nms.n23()), Li.le([eb, kb, ea], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.k{Nms.n23()}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{Nms.n23()}}, (leb, (lkb, Unit{})), {==}))
      +edel2 = Li.eq([kb, del, d2, eb, ea], [Li.Two{Li.E.a{Li.E.a{Li.E.v{3n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.v{4n}, Li.E.k{Nms.n23()}}}, Li.Two{Li.E.v{4n}, Li.E.a{Li.E.v{3n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{Nms.n23()}}, (edel, (Li.flip(Li.E.a{Li.E.v{3n}, Li.E.v{2n}}, Li.E.v{4n}, [kb, del, d2, eb, ea], ed), Unit{})), {==}, {==})
      +dm = Ro.Least(d2, Nms.n31())
      +bm = Dg.Lose(dm, Q.times2(6n, gb))
      +eBs = bs.eq.lose3.lt(Nat.is_lt(del, Nms.n28()), d2, gb, kb, db, del, tb, lkb, edb, edel2, {==})
      +l2 = least31.ge2(Nat.is_lt(d2, Nms.n31()), d2, K.le.of_zero(p), {==})
      +fbm28 = {(%K.le.sub(2n, dm, l2) : Ne.Fits(Nms.n28(), Dg.Lose(_, Q.times2(6n, gb)));
                 %Equal.sym(Nat, Dg.Lose(Nat.add(2n, Nat.sub(dm, 2n)), Q.times2(6n, gb)), Dg.Lose(Nat.sub(dm, 2n), Dg.Lose(2n, Q.times2(6n, gb))), Dg.lose.add(2n, Nat.sub(dm, 2n), Q.times2(6n, gb))) : Ne.Fits(Nms.n28(), _);
                 Ne.lose.fits(Nat.sub(dm, 2n), Nms.n27(), Dg.Lose(2n, Q.times2(6n, gb)), Rd.lose.fits(2n, Nms.n27(), Q.times2(6n, gb), D.fits.times2(6n, Nms.n24(), gb, fb)))) : Ne.Fits(Nms.n28(), bm)}
      %Equal.sym(Nat, Dg.Lose(Ro.Least(del, Nms.n28()), Q.times2(db, gb)), Dg.Lose(3n, bm), eBs) :
        {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), bm) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(3n, ga)), N.from(Nms.n28(), _), U32.sub(Vi.Low(ea), 3))}) : U32}
      pure.nn.far.sign(Bool.xor(sa, sb), sa, ea, ga, sb, bm, ma, ta23, fbm28, {==})

def pure.nn.pos(+sa: Bool, +ea: Nat, +ga: Nat, +sb: Bool, +eb: Nat, +gb: Nat, +kb: Nat,
  +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ma: Li.Le(ea, Nms.n253()), +ta23: Dg.Top(Nms.n23(), ga), +tb: Dg.Top(kb, gb), +lkb: Li.Le(kb, Nms.n23()),
  +leb: Li.Le(eb, ea), +le: Li.Le(Cl.Size(eb, gb), Cl.Size(ea, ga))) ->
  {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), Nms.n31()), Q.times2(6n, gb))) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb,
      N.from(Nms.n28(), Q.times2(3n, ga)),
      N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea, Nms.n23()), Nat.add(eb, kb)), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))),
      U32.sub(Vi.Low(ea), 3))}) : U32}:
  pure.nn.pos.d(Nat.sub(ea, eb), sa, ea, ga, sb, eb, gb, kb, fa, fb, ma, ta23, tb, lkb, leb, le, {==})

def pure.nn.dispatch(+sa: Bool, ea: Nat, +ga: Nat, +ka: Nat, +sb: Bool, +eb: Nat, +gb: Nat, +kb: Nat,
  +fa: Ne.Fits(Nms.n24(), ga), +fb: Ne.Fits(Nms.n24(), gb), +ma: Li.Le(ea, Nms.n253()), +mb: Li.Le(eb, Nms.n253()),
  +ta: Dg.Top(ka, ga), +tb: Dg.Top(kb, gb), +lka: Li.Le(ka, Nms.n23()), +lkb: Li.Le(kb, Nms.n23()),
  +fulla: {Bool.or(Nat.is_eq(ea, 0n), Nat.is_eq(Q.halved(Nms.n23(), ga), 1n)) == True{} : Bool},
  +fullb: {Bool.or(Nat.is_eq(eb, 0n), Nat.is_eq(Q.halved(Nms.n23(), gb), 1n)) == True{} : Bool},
  +le: Li.Le(Cl.Size(eb, gb), Cl.Size(ea, ga))) ->
  {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), Nms.n31()), Q.times2(6n, gb))) ==
    Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb,
      N.from(Nms.n28(), Q.times2(Nat.sub(Nms.n26(), ka), ga)),
      N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea, ka), Nat.add(eb, kb)), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))),
      U32.sub(Vi.Low(ea), Gr.U(Nat.sub(Nms.n26(), ka))))}) : U32}:
  match ea:
    case 0n:
      +leb = size.eb.le(0n, ga, eb, gb, fa, fullb, le)
      +ez = K.le.zero(eb, leb)
      %Equal.sym(Nat, eb, 0n, ez) :
        {Fin.nat(sa, Bool.xor(sa, sb), 0n, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(0n, _), Nms.n31()), Q.times2(6n, gb))) ==
         Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(Nat.sub(Nms.n26(), ka), ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(ka, Nat.add(_, kb)), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))), U32.sub(Vi.Low(0n), Gr.U(Nat.sub(Nms.n26(), ka))))}) : U32}
      pure.nn.zero(sa, ga, ka, sb, gb, kb, fa, fb, ta, tb, lka, lkb, size.same.gb(0n, ga, gb, (%ez : Li.Le(Cl.Size(_, gb), Cl.Size(0n, ga)); le)))
    case 1n++pa:
      +leb = size.eb.le(1n+pa, ga, eb, gb, fa, fullb, le)
      +t23 = num.high(1n+pa, ga, fulla, K.le.of_zero(pa))
      +eka = Dg.top.same(ka, Nms.n23(), ga, ta, t23)
      %Equal.sym(Nat, ka, Nms.n23(), eka) :
        {Fin.nat(sa, Bool.xor(sa, sb), 1n+pa, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(1n+pa, eb), Nms.n31()), Q.times2(6n, gb))) ==
         Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(Nat.sub(Nms.n26(), _), ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(Nat.add(1n+pa, _), Nat.add(eb, kb)), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))), U32.sub(Vi.Low(1n+pa), Gr.U(Nat.sub(Nms.n26(), _))))}) : U32}
      pure.nn.pos(sa, 1n+pa, ga, sb, eb, gb, kb, fa, fb, ma, t23, tb, lkb, leb, le)

def pure.nn(+a: U32, +sa: Bool, +ea: Nat, +ga: Nat, +ha: Vi.Number<a, sa, ea, ga>, +b: U32, +sb: Bool, +eb: Nat, +gb: Nat, +hb: Vi.Number<b, sb, eb, gb>,
  +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.fin(a, b) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Cl.Class(Me.Word.of(a)), Cl.Class(Me.Word.of(b)))) : U32}:
  match ha hb:
    case Vi.Number{+sza, +hca, +fa, +ma, +alla, +somea, +fulla, +diga, _, _} Vi.Number{+szb, +hcb, +fb, +mb, +allb, +someb, +fullb, +digb, _, _}:
      +absa = {(%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {Vi.Abs(_) == Gr.U(Cl.Size(ea, ga)) : U32}; Vi.abs(sa, Cl.Size(ea, ga), alla)) : {Vi.Abs(a) == Gr.U(Cl.Size(ea, ga)) : U32}}
      +absb = {(%Equal.sym(U32, b, Vi.X(sb, Cl.Size(eb, gb)), szb) : {Vi.Abs(_) == Gr.U(Cl.Size(eb, gb)) : U32}; Vi.abs(sb, Cl.Size(eb, gb), allb)) : {Vi.Abs(b) == Gr.U(Cl.Size(eb, gb)) : U32}}
      +hnlt = {(%absb : {U32.is_lt(Gr.U(Cl.Size(ea, ga)), _) == False{} : Bool};
                %absa : {U32.is_lt(_, Vi.Abs(b)) == False{} : Bool}; hord) :
               {U32.is_lt(Gr.U(Cl.Size(ea, ga)), Gr.U(Cl.Size(eb, gb))) == False{} : Bool}}
      +le = K.lt.not(Cl.Size(ea, ga), Cl.Size(eb, gb),
        Equal.trans(Bool, Nat.is_lt(Cl.Size(ea, ga), Cl.Size(eb, gb)), U32.is_lt(Gr.U(Cl.Size(ea, ga)), Gr.U(Cl.Size(eb, gb))), False{},
          Equal.sym(Bool, U32.is_lt(Gr.U(Cl.Size(ea, ga)), Gr.U(Cl.Size(eb, gb))), Nat.is_lt(Cl.Size(ea, ga), Cl.Size(eb, gb)),
            Nu.lt(Cl.Size(ea, ga), Cl.Size(eb, gb), Nu.small(Nms.n31(), Cl.Size(ea, ga), {==}, alla), Nu.small(Nms.n31(), Cl.Size(eb, gb), {==}, allb))), hnlt))
      +leb = size.eb.le(ea, ga, eb, gb, fa, fullb, le)
      +hdiff = {(%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {O.Right(U32.xor(_, b), Nms.n31()) == Me.Bit(Bool.xor(sa, sb)) : U32};
                 %Equal.sym(U32, b, Vi.X(sb, Cl.Size(eb, gb)), szb) : {O.Right(U32.xor(Vi.X(sa, Cl.Size(ea, ga)), _), Nms.n31()) == Me.Bit(Bool.xor(sa, sb)) : U32};
                 sign.xor(sa, Cl.Size(ea, ga), sb, Cl.Size(eb, gb))) : {O.Right(U32.xor(a, b), Nms.n31()) == Me.Bit(Bool.xor(sa, sb)) : U32}}
      +hsiga = {(%Equal.sym(U32, a, Vi.X(sa, Cl.Size(ea, ga)), sza) : {Vi.Sig(_) == Ro.Sign(sa) : U32}; Vi.sign(sa, Cl.Size(ea, ga))) : {Vi.Sig(a) == Ro.Sign(sa) : U32}}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(a)), Mt.Num(Nms.n23(), sa, ga, Vi.Low(ea)), hca) :
        {Add.fin(a, b) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), _, Cl.Class(Me.Word.of(b)))) : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Me.Word.of(b)), Mt.Num(Nms.n23(), sb, gb, Vi.Low(eb)), hcb) :
        {Add.fin(a, b) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), Mt.Num(Nms.n23(), sa, ga, Vi.Low(ea)), _)) : U32}
      %Equal.sym(U32, Vi.Sig(a), Ro.Sign(sa), hsiga) :
        {Add.fin.of(_, O.Right(U32.xor(a, b), Nms.n31()), Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}
      %Equal.sym(U32, O.Right(U32.xor(a, b), Nms.n31()), Me.Bit(Bool.xor(sa, sb)), hdiff) :
        {Add.fin.of(Ro.Sign(sa), _, Vi.DigV(a), Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}
      %Equal.sym(U32, Vi.DigV(a), Gr.U(ga), K.p2.fst({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) :
        {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), _, Vi.DigE(a), Vi.DigV(b), Vi.DigE(b)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}
      %Equal.sym(U32, Vi.DigE(a), Gr.U(1n+ea), K.p2.snd({Vi.DigV(a) == Gr.U(ga) : U32}, {Vi.DigE(a) == Gr.U(1n+ea) : U32}, diga)) :
        {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), _, Vi.DigV(b), Vi.DigE(b)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}
      %Equal.sym(U32, Vi.DigV(b), Gr.U(gb), K.p2.fst({Vi.DigV(b) == Gr.U(gb) : U32}, {Vi.DigE(b) == Gr.U(1n+eb) : U32}, digb)) :
        {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), Gr.U(1n+ea), _, Vi.DigE(b)) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}
      %Equal.sym(U32, Vi.DigE(b), Gr.U(1n+eb), K.p2.snd({Vi.DigV(b) == Gr.U(gb) : U32}, {Vi.DigE(b) == Gr.U(1n+eb) : U32}, digb)) :
        {Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), Gr.U(1n+ea), Gr.U(gb), _) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}
      %Equal.sym(U32, Add.fin.of(Ro.Sign(sa), Me.Bit(Bool.xor(sa, sb)), Gr.U(ga), Gr.U(1n+ea), Gr.U(gb), Gr.U(1n+eb)), Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), Nms.n31()), Q.times2(6n, gb))),
        fin.reduce(sa, ea, ga, sb, eb, gb, fa, fb, ma, leb)) :
        {_ == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}
      +sma = Cm.some.nz(Nms.n24(), ga, fa, somea)
      +smb = Cm.some.nz(Nms.n24(), gb, fb, someb)
      some.use(Nms.n24(), ga, {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), Nms.n31()), Q.times2(6n, gb))) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}, sma, +ka => +ta => +lka =>
      some.use(Nms.n24(), gb, {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), Nms.n31()), Q.times2(6n, gb))) == Mt.Out(Nms.n28(), Fl.Float.Class.num{Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27()))}) : U32}, smb, +kb => +tb => +lkb =>
        +lka23 = Li.le([ka], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n24()}}], Li.E.v{0n}, Li.E.k{Nms.n23()}, (lka, Unit{}), {==})
        +lkb23 = Li.le([kb], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{Nms.n24()}}], Li.E.v{0n}, Li.E.k{Nms.n23()}, (lkb, Unit{}), {==})
        +lge = exp.top.le(ea, ga, ka, eb, gb, kb, fa, ta, tb, lkb23, fulla, fullb, le)
        %Equal.sym(Fl.Float.Real<Nms.n28()>,
          Fl.Float.sum(Nms.n27(), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sa, N.from(Nms.n24(), ga), Vi.Low(ea)}, Nms.n27()), Fl.Float.Real.resize(Nms.n24(), Fl.Float.Real{sb, N.from(Nms.n24(), gb), Vi.Low(eb)}, Nms.n27())),
          Fl.Float.sum.signed(Nms.n27(), Bool.xor(sa, sb), sa, sb, N.from(Nms.n28(), Q.times2(Nat.sub(Nms.n26(), ka), ga)), N.from(Nms.n28(), Dg.Lose(Ro.Least(Nat.sub(Nat.add(ea, ka), Nat.add(eb, kb)), Nms.n28()), Q.times2(Nat.sub(Nms.n26(), kb), gb))), U32.sub(Vi.Low(ea), Gr.U(Nat.sub(Nms.n26(), ka)))),
          spec.sum.norm(sa, ea, ga, ka, sb, eb, gb, kb, U32.to_nat(65361), {==}, fa, fb, ma, mb, ta, tb, lka23, lkb23, lge)) :
          {Fin.nat(sa, Bool.xor(sa, sb), ea, Q.times2(6n, ga), Dg.Lose(Ro.Least(Nat.sub(ea, eb), Nms.n31()), Q.times2(6n, gb))) == Mt.Out(Nms.n28(), Fl.Float.Class.num{_}) : U32}
        pure.nn.dispatch(sa, ea, ga, ka, sb, eb, gb, kb, fa, fb, ma, mb, ta, tb, lka23, lkb23, fulla, fullb, le)))

# Ordered case: |b| <= |a|
# ------------------------

def fin.not.big.u(-G: Type, +x: U32, +y: U32, +k: U32, +hlt: {U32.is_lt(x, k) == True{} : Bool}, +hge: {U32.is_lt(y, k) == False{} : Bool}, +hord: {U32.is_lt(x, y) == False{} : Bool}) -> G:
  +ha = K.lt.le(U32.to_nat(x), U32.to_nat(k),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(k))), True{},
      Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(k))), Nat.is_lt(U32.to_nat(x), U32.to_nat(k)), Nu.lt(U32.to_nat(x), U32.to_nat(k), Nu.to.fits(x), Nu.to.fits(k))),
      (%Nu.of(x) : {U32.is_lt(_, Gr.U(U32.to_nat(k))) == True{} : Bool}; %Nu.of(k) : {U32.is_lt(x, _) == True{} : Bool}; hlt)))
  +hb = K.lt.not(U32.to_nat(y), U32.to_nat(k),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(y), U32.to_nat(k)), U32.is_lt(Gr.U(U32.to_nat(y)), Gr.U(U32.to_nat(k))), False{},
      Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(y)), Gr.U(U32.to_nat(k))), Nat.is_lt(U32.to_nat(y), U32.to_nat(k)), Nu.lt(U32.to_nat(y), U32.to_nat(k), Nu.to.fits(y), Nu.to.fits(k))),
      (%Nu.of(y) : {U32.is_lt(_, Gr.U(U32.to_nat(k))) == False{} : Bool}; %Nu.of(k) : {U32.is_lt(y, _) == False{} : Bool}; hge)))
  +hba = K.lt.not(U32.to_nat(x), U32.to_nat(y),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(y))), False{},
      Equal.sym(Bool, U32.is_lt(Gr.U(U32.to_nat(x)), Gr.U(U32.to_nat(y))), Nat.is_lt(U32.to_nat(x), U32.to_nat(y)), Nu.lt(U32.to_nat(x), U32.to_nat(y), Nu.to.fits(x), Nu.to.fits(y))),
      (%Nu.of(x) : {U32.is_lt(_, Gr.U(U32.to_nat(y))) == False{} : Bool}; %Nu.of(y) : {U32.is_lt(x, _) == False{} : Bool}; hord)))
  K.ff(G, Li.le([U32.to_nat(x), U32.to_nat(k), U32.to_nat(y)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.k{0n}, (ha, (hb, (hba, Unit{}))), {==}))

def fin.not.big(-G: Type, +a: U32, +b: U32, +hlt: {U32.is_lt(Vi.Abs(a), 2139095040) == True{} : Bool}, +hge: {U32.is_lt(Vi.Abs(b), 2139095040) == False{} : Bool}, +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) -> G:
  fin.not.big.u(G, Vi.Abs(a), Vi.Abs(b), 2139095040, hlt, hge, hord)

def pure.ord.zero(+sa: Bool, +b: U32, vb: Vi.View<b>, +hlt: {U32.is_lt(Vi.Abs(Ro.Sign(sa)), 2139095040) == True{} : Bool}, +hord: {U32.is_lt(Vi.Abs(Ro.Sign(sa)), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}:
  match vb:
    case Vi.View.zero{sb, hb}:
      %Equal.sym(U32, b, Ro.Sign(sb), hb) : {Add.fin(Ro.Sign(sa), _) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(_))} : U32}
      pure.zz(sa, sb)
    case Vi.View.number{sb, eb, gb, hb}:
      pure.zn({Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}, sa, b, sb, eb, gb, hb, hord)
    case Vi.View.inf{sb, hb}:
      +hge = {(%Equal.sym(U32, b, U32{Fi.Inf(sb)}, hb) : {U32.is_lt(Vi.Abs(_), 2139095040) == False{} : Bool}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sb)}), 2139095040, Cm.abs.inf(sb)) : {U32.is_lt(_, 2139095040) == False{} : Bool}; {==}) : {U32.is_lt(Vi.Abs(b), 2139095040) == False{} : Bool}}
      fin.not.big({Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}, Ro.Sign(sa), b, hlt, hge, hord)
    case Vi.View.nan{_, _, hmore}:
      fin.not.big({Add.fin(Ro.Sign(sa), b) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}, Ro.Sign(sa), b, hlt, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(b), 2139095040), GT{}, hmore), hord)

def pure.ord.num(+a: U32, +sa: Bool, +ea: Nat, +ga: Nat, +ha: Vi.Number<a, sa, ea, ga>, +b: U32, vb: Vi.View<b>, +hlt: {U32.is_lt(Vi.Abs(a), 2139095040) == True{} : Bool}, +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.fin(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}:
  match vb:
    case Vi.View.zero{sb, hb}:
      %Equal.sym(U32, b, Ro.Sign(sb), hb) : {Add.fin(a, _) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(_))} : U32}
      pure.nz(a, sa, ea, ga, ha, sb)
    case Vi.View.number{sb, eb, gb, hb}:
      pure.nn(a, sa, ea, ga, ha, b, sb, eb, gb, hb, hord)
    case Vi.View.inf{sb, hb}:
      +hge = {(%Equal.sym(U32, b, U32{Fi.Inf(sb)}, hb) : {U32.is_lt(Vi.Abs(_), 2139095040) == False{} : Bool}; %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sb)}), 2139095040, Cm.abs.inf(sb)) : {U32.is_lt(_, 2139095040) == False{} : Bool}; {==}) : {U32.is_lt(Vi.Abs(b), 2139095040) == False{} : Bool}}
      fin.not.big({Add.fin(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}, a, b, hlt, hge, hord)
    case Vi.View.nan{_, _, hmore}:
      fin.not.big({Add.fin(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}, a, b, hlt, Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(b), 2139095040), GT{}, hmore), hord)

def num.lt(+a: U32, -sa: Bool, -ea: Nat, -ga: Nat, h: Vi.Number<a, sa, ea, ga>) -> {U32.is_lt(Vi.Abs(a), 2139095040) == True{} : Bool}:
  match h:
    case Vi.Number{_, _, _, _, _, _, _, _, _, hless}:
      cmp.lt.of(U32.cmp(Vi.Abs(a), 2139095040), hless)

def pure.ord.view(+a: U32, +b: U32, va: Vi.View<a>, vb: Vi.View<b>, +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.ord(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}:
  match va:
    case Vi.View.nan{ca, hca, +hmore}:
      +hnlt = Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(a), 2139095040), GT{}, hmore)
      %Equal.sym(Bool, U32.is_lt(Vi.Abs(a), 2139095040), False{}, hnlt) : {Bool.pick(U32, _, Add.fin(a, b), Add.big(a, b)) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}
      pure.big.nan(a, b, ca, hca, hmore)
    case Vi.View.inf{+sa, +ha}:
      %Equal.sym(U32, a, U32{Fi.Inf(sa)}, ha) : {Add.ord(_, b) == U32{F32.Float32.add(Me.Word.of(_), Me.Word.of(b))} : U32}
      %Equal.sym(U32, Vi.Abs(U32{Fi.Inf(sa)}), 2139095040, Cm.abs.inf(sa)) : {Bool.pick(U32, U32.is_lt(_, 2139095040), Add.fin(U32{Fi.Inf(sa)}, b), Add.big(U32{Fi.Inf(sa)}, b)) == U32{F32.Float32.add(Fi.Inf(sa), Me.Word.of(b))} : U32}
      %Equal.sym(Fl.Float.Class<Nms.n24()>, Cl.Class(Fi.Inf(sa)), Fl.Float.Class.inf{sa}, inf.class(sa)) : {Add.big(U32{Fi.Inf(sa)}, b) == Mt.Out(Nms.n28(), Fl.Float.add.class(Nms.n24(), _, Cl.Class(Me.Word.of(b)))) : U32}
      pure.big.inf(sa, b, vb, (%ha : {U32.is_lt(Vi.Abs(_), Vi.Abs(b)) == False{} : Bool}; hord))
    case Vi.View.zero{+sa, +ha}:
      %Equal.sym(U32, a, Ro.Sign(sa), ha) : {Add.ord(_, b) == U32{F32.Float32.add(Me.Word.of(_), Me.Word.of(b))} : U32}
      +hord2 = {(%ha : {U32.is_lt(Vi.Abs(_), Vi.Abs(b)) == False{} : Bool}; hord) : {U32.is_lt(Vi.Abs(Ro.Sign(sa)), Vi.Abs(b)) == False{} : Bool}}
      +hlt = {(%Equal.sym(U32, Vi.Abs(Ro.Sign(sa)), 0, Cm.abs.zero(sa)) : {U32.is_lt(_, 2139095040) == True{} : Bool}; {==}) : {U32.is_lt(Vi.Abs(Ro.Sign(sa)), 2139095040) == True{} : Bool}}
      %Equal.sym(Bool, U32.is_lt(Vi.Abs(Ro.Sign(sa)), 2139095040), True{}, hlt) : {Bool.pick(U32, _, Add.fin(Ro.Sign(sa), b), Add.big(Ro.Sign(sa), b)) == U32{F32.Float32.add(Me.Word.of(Ro.Sign(sa)), Me.Word.of(b))} : U32}
      pure.ord.zero(sa, b, vb, hlt, hord2)
    case Vi.View.number{+sa, +ea, +ga, +ha}:
      +hlt = num.lt(a, sa, ea, ga, ha)
      %Equal.sym(Bool, U32.is_lt(Vi.Abs(a), 2139095040), True{}, hlt) : {Bool.pick(U32, _, Add.fin(a, b), Add.big(a, b)) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}
      pure.ord.num(a, sa, ea, ga, ha, b, vb, hlt, hord)

def pure.ord(+a: U32, +b: U32, +hord: {U32.is_lt(Vi.Abs(a), Vi.Abs(b)) == False{} : Bool}) ->
  {Add.ord(a, b) == U32{F32.Float32.add(Me.Word.of(a), Me.Word.of(b))} : U32}:
  pure.ord.view(a, b, Vi.view(a), Vi.view(b), hord)

# Pure theorem: Add matches Float32.add
# -------------------------------------

def pick.bit.false(+y: U32, +x: U32) -> {Me.Pick(Me.Bit(False{}), y, x) == x : U32}:
  {==}

def pick.bit.true(+y: U32, +x: U32) -> {Me.Pick(Me.Bit(True{}), y, x) == y : U32}:
  {==}

def pure.add.if(sw: Bool, +x: U32, +y: U32, +hsw: {U32.is_lt(Vi.Abs(x), Vi.Abs(y)) == sw : Bool}) ->
  {Add.ord(Me.Pick(Me.Bit(sw), y, x), Me.Pick(Me.Bit(sw), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}:
  match sw:
    case False{}:
      %Equal.sym(U32, Me.Pick(Me.Bit(False{}), y, x), x, pick.bit.false(y, x)) :
        {Add.ord(_, Me.Pick(Me.Bit(False{}), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}
      %Equal.sym(U32, Me.Pick(Me.Bit(False{}), x, y), y, pick.bit.false(x, y)) :
        {Add.ord(x, _) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}
      pure.ord(x, y, hsw)
    case True{}:
      %Equal.sym(U32, Me.Pick(Me.Bit(True{}), y, x), y, pick.bit.true(y, x)) :
        {Add.ord(_, Me.Pick(Me.Bit(True{}), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}
      %Equal.sym(U32, Me.Pick(Me.Bit(True{}), x, y), x, pick.bit.true(x, y)) :
        {Add.ord(y, _) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}
      Equal.trans(U32, Add.ord(y, x), U32{F32.Float32.add(Me.Word.of(y), Me.Word.of(x))}, U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))},
        pure.ord(y, x, Q.lt.not(Vi.Abs(x), Vi.Abs(y), hsw)),
        add.comm(y, x))

def pure.add(+x: U32, +y: U32) -> {Add(x, y) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}:
  %Equal.sym(Bool, U32.is_lt(O.Left(x, 1n), O.Left(y, 1n)), U32.is_lt(Vi.Abs(x), Vi.Abs(y)), shl1.cmp(x, y)) :
    {Add.ord(Me.Pick(Me.Bit(_), y, x), Me.Pick(Me.Bit(_), x, y)) == U32{F32.Float32.add(Me.Word.of(x), Me.Word.of(y))} : U32}
  pure.add.if(U32.is_lt(Vi.Abs(x), Vi.Abs(y)), x, y, {==})

# Laws
# ----

# the word that turns the sign, for add and for sub
def turn.add() -> {0 == O.Left(Me.Bit(U32.is_eq(71, 72)), Nms.n31()) : U32}:
  {==}

def turn.sub() -> {2147483648 == O.Left(Me.Bit(U32.is_eq(72, 72)), Nms.n31()) : U32}:
  {==}

def bits.sub(+x: U32, +y: U32) -> {U32{F32.Float32.add(Me.Word.of(x), Fl.Float.neg(Nms.n23(), 8n, Me.Word.of(y)))} == Lw.Bits(F32.Flo.sub{}, x, y) : U32}:
  {==}

def run.body(+o: St.Frame, +m: Mm.Buffers, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +c: U32, +hc: {St.Frame.code(o) == c : U32}, +r: U32, +e: {Add(x1, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(c, 72)), Nms.n31()))) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Let(Ma.YL(), Ma.Xor(Ma.Y(), Ma.Shl(Ma.Eq(Ma.V(Ma.Code()), Ma.K(72)), 31)), Ma.Float.add()), 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)):
  R.set(e0 => St.Ends(o, m, r, e0), Ma.YL(), Ma.Xor(Ma.Y(), Ma.Shl(Ma.Eq(Ma.V(Ma.Code()), Ma.K(72)), 31)), Ma.Float.add(), 0, 0,
    St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(c, 72)), Nms.n31())),
    (%Equal.sym(U32, St.Frame.code(o), c, hc) : {Some{U32.xor(y1, O.Left(Me.Bit(U32.is_eq(_, 72)), Nms.n31()))} == Some{U32.xor(y1, O.Left(Me.Bit(U32.is_eq(c, 72)), Nms.n31()))} : Maybe<&2, U32>}; {==}),
    St.with.yl(e0 => St.Ends(o, m, r, e0), o, x1, x2, y1, y2, x1, u, w, fs, fe, fm, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(c, 72)), Nms.n31())), m, Ma.Float.add(),
      run.add(o, m, x1, x2, U32.xor(y1, O.Left(Me.Bit(U32.is_eq(c, 72)), Nms.n31())), y2, x1, u, w, fs, fe, fm, r, e)))

# LAW: add gives Float32.add
def add() -> Lw.Law(F32.Flo.add{}):
  Fls.turn(F32.Flo.add{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => hc =>
    run.body(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 71, hc, Lw.Bits(F32.Flo.add{}, x1, y1),
      (%turn.add() : {Add(x1, U32.xor(y1, _)) == Lw.Bits(F32.Flo.add{}, x1, y1) : U32};
       %Equal.sym(U32, U32.xor(y1, 0), y1, xor.zero(y1)) : {Add(x1, _) == Lw.Bits(F32.Flo.add{}, x1, y1) : U32}; pure.add(x1, y1))))

# LAW: sub gives Float32.sub
def sub() -> Lw.Law(F32.Flo.sub{}):
  Fls.turn(F32.Flo.sub{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => hc =>
    run.body(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, 72, hc, Lw.Bits(F32.Flo.sub{}, x1, y1),
      (%turn.sub() : {Add(x1, U32.xor(y1, _)) == Lw.Bits(F32.Flo.sub{}, x1, y1) : U32};
       %bits.sub(x1, y1) : {Add(x1, U32.xor(y1, 2147483648)) == _ : U32};
       %neg.word(y1) : {Add(x1, U32.xor(y1, 2147483648)) == U32{F32.Float32.add(Me.Word.of(x1), _)} : U32}; pure.add(x1, U32.xor(y1, 2147483648)))))
