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

# Square root of an F32
# =====================

# Pure function matching Ma.Float.root()
# --------------------------------------

def Root.go(n: Nat, +r: U32, +x: U32, +fm: U32) -> U32 & U32:
  match n:
    case 0n:
      (x, fm)
    case 1n+p:
      +x1 = O.Left(x, 1n)
      +u = U32.add(O.Left(fm, 1n), r)
      +w = Me.Bit(U32.is_ge(x1, u))
      Root.go(p, U32.shrn(r, 1n), U32.sub(x1, Me.Pick(w, u, 0)), U32.add(fm, Me.Pick(w, r, 0)))

def Root.fin(xf: U32 & U32, +e2: U32) -> U32:
  match xf:
    case (+x3, +fm3):
      Ro.Round(0, U32.sub(O.Right(e2, 1n), 367), U32.or(O.Left(fm3, 1n), Me.Bit(U32.is_ne(x3, 0))))

def Root.num(n: Nat, +x: U32) -> U32:
  +v0 = Vi.DigV(x)
  +e0 = Vi.DigE(x)
  +sh = U32.sub(24, Le.Len(v0))
  +v1 = O.Left(v0, Wo.Bits(sh))
  +e2 = U32.add(U32.sub(e0, sh), 873)
  +v2 = O.Left(v1, Wo.Bits(U32.and(e2, 1)))
  Root.fin(Root.go(n, 16777216, v2, 0), e2)

def Root(n: Nat, +x: U32) -> U32:
  Bool.pick(U32, U32.is_eq(Vi.Abs(x), 0), x,
    Bool.pick(U32, U32.is_lt(2139095040, x), 2143289344,
      Bool.pick(U32, U32.is_eq(x, 2139095040), x, Root.num(n, x))))

# Run of Ma.Float.root()
# ----------------------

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

def run.digits.all.of(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +f0: U32, +v0: U32, +e0: U32, +sh: U32,
  hf0: {Vi.Field(xl) == f0 : U32},
  hv0: {U32.or(U32.and(xl, 8388607), O.Left(Me.Bit(U32.is_ne(f0, 0)), 23n)) == v0 : U32},
  he0: {Me.Pick(f0, f0, 1) == e0 : U32},
  hsh: {U32.sub(24, Le.Len(v0)) == sh : U32},
  next: P(R.Run(c, 0, 0, St.V(o, O.Left(v0, Wo.Bits(sh)), U32.sub(e0, sh), yl, yh, rl, sh, w, fs, fe, fm), m))) ->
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
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, f0, R.some(Vi.Field(xl), f0, hf0),
  set.xl(P, o, m, Ma.Join(Ma.And(Ma.V(Ma.XL()), Ma.K(8388607)), Ma.Shl(Ma.Ne(Ma.V(Ma.XHi()), Ma.K(0)), 23)),
    Ma.Let(Ma.XHi(), Ma.Or1(Ma.V(Ma.XHi())),
      Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
        Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
          Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))))),
    xl, f0, yl, yh, rl, u, w, fs, fe, fm, v0, R.some(U32.or(U32.and(xl, 8388607), O.Left(Me.Bit(U32.is_ne(f0, 0)), 23n)), v0, hv0),
  set.xh(P, o, m, Ma.Or1(Ma.V(Ma.XHi())),
    Ma.Length(Ma.XL(), Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
        Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)))),
    v0, f0, yl, yh, rl, u, w, fs, fe, fm, e0, R.some(Me.Pick(f0, f0, 1), e0, he0),
  Rr.length.xl(P, o, m,
    Ma.Let(Ma.U(), Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
      Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
        Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c))),
    v0, e0, yl, yh, rl, u, w, fs, fe, fm,
  set.u(P, o, m, Ma.Sub(Ma.K(24), Ma.V(Ma.U())),
    Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
      Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c)),
    v0, e0, yl, yh, rl, Le.Len(v0), w, fs, fe, fm, sh, R.some(U32.sub(24, Le.Len(v0)), sh, hsh),
  set.xl(P, o, m, Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.U())),
    Ma.Let(Ma.XHi(), Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c),
    v0, e0, yl, yh, rl, sh, w, fs, fe, fm, O.Left(v0, Wo.Bits(sh)),
    R.bin(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.And(Ma.V(Ma.U()), Ma.K(31)), St.V(o, v0, e0, yl, yh, rl, sh, w, fs, fe, fm), m, v0, U32.and(sh, 31), O.Left(v0, Wo.Bits(sh)), {==}, {==}, Wo.shl(v0, sh)),
  set.xh(P, o, m, Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.U())), c,
    O.Left(v0, Wo.Bits(sh)), e0, yl, yh, rl, sh, w, fs, fe, fm, U32.sub(e0, sh), {==},
    next))))))))

def run.digits.all(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: P(R.Run(c, 0, 0, St.V(o, O.Left(Vi.DigV(xl), Wo.Bits(U32.sub(24, Le.Len(Vi.DigV(xl))))), U32.sub(Vi.DigE(xl), U32.sub(24, Le.Len(Vi.DigV(xl)))), yl, yh, rl, U32.sub(24, Le.Len(Vi.DigV(xl))), w, fs, fe, fm), m))) ->
  P(R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  run.digits.all.of(P, o, m, c, xl, xh, yl, yh, rl, u, w, fs, fe, fm,
    Vi.Field(xl), Vi.DigV(xl), Vi.DigE(xl), U32.sub(24, Le.Len(Vi.DigV(xl))), {==}, {==}, {==}, {==}, next)

def root.go.step.eq(+p: Nat, +r: U32, +xl: U32, +fm: U32, +x1: U32, +u1: U32, +w1: U32, +x2: U32, +f2: U32,
  hx1: {O.Left(xl, 1n) == x1 : U32}, hu1: {U32.add(O.Left(fm, 1n), r) == u1 : U32},
  hw1: {Me.Bit(U32.is_ge(x1, u1)) == w1 : U32},
  hx2: {U32.sub(x1, Me.Pick(w1, u1, 0)) == x2 : U32},
  hf2: {U32.add(fm, Me.Pick(w1, r, 0)) == f2 : U32}) ->
  {Root.go(p, U32.shrn(r, 1n), x2, f2) == Root.go(1n+p, r, xl, fm) : U32 & U32}:
  %hx2 : {Root.go(p, U32.shrn(r, 1n), _, f2) == Root.go(1n+p, r, xl, fm) : U32 & U32}
  %hf2 : {Root.go(p, U32.shrn(r, 1n), U32.sub(x1, Me.Pick(w1, u1, 0)), _) == Root.go(1n+p, r, xl, fm) : U32 & U32}
  %hw1 : {Root.go(p, U32.shrn(r, 1n), U32.sub(x1, Me.Pick(_, u1, 0)), U32.add(fm, Me.Pick(_, r, 0))) == Root.go(1n+p, r, xl, fm) : U32 & U32}
  %hu1 : {Root.go(p, U32.shrn(r, 1n), U32.sub(x1, Me.Pick(Me.Bit(U32.is_ge(x1, _)), _, 0)), U32.add(fm, Me.Pick(Me.Bit(U32.is_ge(x1, _)), r, 0))) == Root.go(1n+p, r, xl, fm) : U32 & U32}
  %hx1 : {Root.go(p, U32.shrn(r, 1n), U32.sub(_, Me.Pick(Me.Bit(U32.is_ge(_, U32.add(O.Left(fm, 1n), r))), U32.add(O.Left(fm, 1n), r), 0)), U32.add(fm, Me.Pick(Me.Bit(U32.is_ge(_, U32.add(O.Left(fm, 1n), r))), r, 0))) == Root.go(1n+p, r, xl, fm) : U32 & U32}
  {==}

def run.digits.root.step(+p: Nat, -P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +r: U32,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +x1: U32, +u1: U32, +w1: U32, +x2: U32, +f2: U32,
  hx1: {O.Left(xl, 1n) == x1 : U32}, hu1: {U32.add(O.Left(fm, 1n), r) == u1 : U32},
  hw1: {Me.Bit(U32.is_ge(x1, u1)) == w1 : U32},
  hx2: {U32.sub(x1, Me.Pick(w1, u1, 0)) == x2 : U32},
  hf2: {U32.add(fm, Me.Pick(w1, r, 0)) == f2 : U32},
  cont: P(R.Run(Ma.Digits.root(p, U32.shrn(r, 1n), c), 0, 0, St.V(o, x2, xh, yl, yh, rl, u1, w1, fs, fe, f2), m))) ->
  P(R.Run(Ma.Digits.root(1n+p, r, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  code.eq(P,
    Ma.Let(Ma.XL(), Ma.Shl(Ma.X(), 1),
      Ma.Let(Ma.U(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.K(r)),
        Ma.Let(Ma.W(), Ma.Ge(Ma.X(), Ma.V(Ma.U())),
          Ma.Let(Ma.XL(), Ma.Sub(Ma.X(), Ma.Or0(Ma.V(Ma.W()), Ma.V(Ma.U()))),
            Ma.Let(Ma.FM(), Ma.Add(Ma.V(Ma.FM()), Ma.Or0(Ma.V(Ma.W()), Ma.K(r))),
              Ma.Digits.root(p, U32.shrn(r, 1n), c)))))),
    Ma.Digits.root(1n+p, r, c), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, {==},
  set.xl(P, o, m, Ma.Shl(Ma.X(), 1),
    Ma.Let(Ma.U(), Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.K(r)),
      Ma.Let(Ma.W(), Ma.Ge(Ma.X(), Ma.V(Ma.U())),
        Ma.Let(Ma.XL(), Ma.Sub(Ma.X(), Ma.Or0(Ma.V(Ma.W()), Ma.V(Ma.U()))),
          Ma.Let(Ma.FM(), Ma.Add(Ma.V(Ma.FM()), Ma.Or0(Ma.V(Ma.W()), Ma.K(r))),
            Ma.Digits.root(p, U32.shrn(r, 1n), c))))),
    xl, xh, yl, yh, rl, u, w, fs, fe, fm, x1, R.some(O.Left(xl, 1n), x1, hx1),
  set.u(P, o, m, Ma.Add(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.K(r)),
    Ma.Let(Ma.W(), Ma.Ge(Ma.X(), Ma.V(Ma.U())),
      Ma.Let(Ma.XL(), Ma.Sub(Ma.X(), Ma.Or0(Ma.V(Ma.W()), Ma.V(Ma.U()))),
        Ma.Let(Ma.FM(), Ma.Add(Ma.V(Ma.FM()), Ma.Or0(Ma.V(Ma.W()), Ma.K(r))),
          Ma.Digits.root(p, U32.shrn(r, 1n), c)))),
    x1, xh, yl, yh, rl, u, w, fs, fe, fm, u1, R.some(U32.add(O.Left(fm, 1n), r), u1, hu1),
  set.w(P, o, m, Ma.Ge(Ma.X(), Ma.V(Ma.U())),
    Ma.Let(Ma.XL(), Ma.Sub(Ma.X(), Ma.Or0(Ma.V(Ma.W()), Ma.V(Ma.U()))),
      Ma.Let(Ma.FM(), Ma.Add(Ma.V(Ma.FM()), Ma.Or0(Ma.V(Ma.W()), Ma.K(r))),
        Ma.Digits.root(p, U32.shrn(r, 1n), c))),
    x1, xh, yl, yh, rl, u1, w, fs, fe, fm, w1, R.some(Me.Bit(U32.is_ge(x1, u1)), w1, hw1),
  set.xl(P, o, m, Ma.Sub(Ma.X(), Ma.Or0(Ma.V(Ma.W()), Ma.V(Ma.U()))),
    Ma.Let(Ma.FM(), Ma.Add(Ma.V(Ma.FM()), Ma.Or0(Ma.V(Ma.W()), Ma.K(r))),
      Ma.Digits.root(p, U32.shrn(r, 1n), c)),
    x1, xh, yl, yh, rl, u1, w1, fs, fe, fm, x2, R.some(U32.sub(x1, Me.Pick(w1, u1, 0)), x2, hx2),
  set.fm(P, o, m, Ma.Add(Ma.V(Ma.FM()), Ma.Or0(Ma.V(Ma.W()), Ma.K(r))),
    Ma.Digits.root(p, U32.shrn(r, 1n), c),
    x2, xh, yl, yh, rl, u1, w1, fs, fe, fm, f2, R.some(U32.add(fm, Me.Pick(w1, r, 0)), f2, hf2),
    cont))))))

def run.digits.root.go(-P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code,
  +xh: U32, +yl: U32, +yh: U32, +rl: U32, +fs: U32, +fe: U32, -a: U32 & U32, -b: U32 & U32,
  eq: {a == b : U32 & U32},
  next: @+u2: U32 -> @+w2: U32 -> P(R.Run(c, 0, 0, St.V(o, Pair.fst(U32, U32, b), xh, yl, yh, rl, u2, w2, fs, fe, Pair.snd(U32, U32, b)), m))) ->
  @+u2: U32 -> @+w2: U32 -> P(R.Run(c, 0, 0, St.V(o, Pair.fst(U32, U32, a), xh, yl, yh, rl, u2, w2, fs, fe, Pair.snd(U32, U32, a)), m)):
  +u2 => +w2 =>
    %Equal.sym(U32 & U32, a, b, eq) : P(R.Run(c, 0, 0, St.V(o, Pair.fst(U32, U32, _), xh, yl, yh, rl, u2, w2, fs, fe, Pair.snd(U32, U32, _)), m))
    next(u2)(w2)

def run.digits.root(n: Nat, -P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +r: U32,
  +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: @+u2: U32 -> @+w2: U32 -> P(R.Run(c, 0, 0, St.V(o, Pair.fst(U32, U32, Root.go(n, r, xl, fm)), xh, yl, yh, rl, u2, w2, fs, fe, Pair.snd(U32, U32, Root.go(n, r, xl, fm))), m))) ->
  P(R.Run(Ma.Digits.root(n, r, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  match n:
    case 0n:
      next(u)(w)
    case 1n++p:
      run.digits.root.step(p, P, o, m, c, r, xl, xh, yl, yh, rl, u, w, fs, fe, fm,
        O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r), Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))),
        U32.sub(O.Left(xl, 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), U32.add(O.Left(fm, 1n), r), 0)),
        U32.add(fm, Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), r, 0)),
        {==}, {==}, {==}, {==}, {==},
        run.digits.root(p, P, o, m, c, U32.shrn(r, 1n),
          U32.sub(O.Left(xl, 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), U32.add(O.Left(fm, 1n), r), 0)),
          xh, yl, yh, rl, U32.add(O.Left(fm, 1n), r), Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), fs, fe,
          U32.add(fm, Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), r, 0)),
          run.digits.root.go(P, o, m, c, xh, yl, yh, rl, fs, fe,
            Root.go(p, U32.shrn(r, 1n),
              U32.sub(O.Left(xl, 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), U32.add(O.Left(fm, 1n), r), 0)),
              U32.add(fm, Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), r, 0))),
            Root.go(1n+p, r, xl, fm),
            root.go.step.eq(p, r, xl, fm,
              O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r), Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))),
              U32.sub(O.Left(xl, 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), U32.add(O.Left(fm, 1n), r), 0)),
              U32.add(fm, Me.Pick(Me.Bit(U32.is_ge(O.Left(xl, 1n), U32.add(O.Left(fm, 1n), r))), r, 0)),
              {==}, {==}, {==}, {==}, {==}),
            next)))

def root.fin.pair(xf: U32 & U32, +e2: U32) ->
  {Ro.Round(0, U32.sub(O.Right(e2, 1n), 367), U32.or(O.Left(Pair.snd(U32, U32, xf), 1n), Me.Bit(U32.is_ne(Pair.fst(U32, U32, xf), 0)))) == Root.fin(xf, e2) : U32}:
  match xf:
    case (x3, fm3):
      {==}

def run.num.round(+o: St.Frame, +m: Mm.Buffers,
  +x3: U32, +e2: U32, +yl: U32, +yh: U32, +xl: U32, +u4: U32, +w4: U32, +fe4: U32, +fm4: U32, +r: U32,
  +he: {Ro.Round(0, fe4, fm4) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(Ma.Float.round(), 0, 0, St.V(o, x3, e2, yl, yh, xl, u4, w4, 0, fe4, fm4), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  St.after(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m, r,
    R.Run(Ma.Float.round(), 0, 0, St.V(o, x3, e2, yl, yh, xl, u4, w4, 0, fe4, fm4), m),
    Rr.round(o, m, x3, e2, yl, yh, xl, u4, w4, 0, fe4, fm4, r, he),
    +xl5 => +xh5 => +yl5 => +yh5 => +u5 => +w5 => +fs5 => +fe5 => +fm5 =>
      St.ends(o, m, xl5, xh5, yl5, yh5, r, u5, w5, fs5, fe5, fm5, r, {==}))

def run.num.fe(+o: St.Frame, +m: Mm.Buffers,
  +x3: U32, +e2: U32, +yl: U32, +yh: U32, +xl: U32, +u4: U32, +w4: U32, +fe: U32, +fm4: U32, +r: U32,
  +he: {Ro.Round(0, U32.sub(O.Right(e2, 1n), 367), fm4) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(
    Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()),
    0, 0, St.V(o, x3, e2, yl, yh, xl, u4, w4, 0, fe, fm4), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  set.fe(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round(),
    x3, e2, yl, yh, xl, u4, w4, 0, fe, fm4, U32.sub(O.Right(e2, 1n), 367), {==},
    run.num.round(o, m, x3, e2, yl, yh, xl, u4, w4, U32.sub(O.Right(e2, 1n), 367), fm4, r, he))

def run.num.tail(+o: St.Frame, +m: Mm.Buffers,
  +x3: U32, +fm3: U32, +e2: U32, +yl: U32, +yh: U32, +xl: U32, +u4: U32, +w4: U32, +fe: U32, +r: U32,
  +he: {Ro.Round(0, U32.sub(O.Right(e2, 1n), 367), U32.or(O.Left(fm3, 1n), Me.Bit(U32.is_ne(x3, 0)))) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(
    Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
      Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())),
    0, 0, St.V(o, x3, e2, yl, yh, xl, u4, w4, 0, fe, fm3), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  set.fm(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
    Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()),
    x3, e2, yl, yh, xl, u4, w4, 0, fe, fm3,
    U32.or(O.Left(fm3, 1n), Me.Bit(U32.is_ne(x3, 0))), {==},
    run.num.fe(o, m, x3, e2, yl, yh, xl, u4, w4, fe,
      U32.or(O.Left(fm3, 1n), Me.Bit(U32.is_ne(x3, 0))), r, he))

def run.num.fs(+n: Nat, +r0: U32, +o: St.Frame, +m: Mm.Buffers,
  +v2: U32, +e2: U32, +yl: U32, +yh: U32, +xl: U32, +sh: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +e: {Root.fin(Root.go(n, r0, v2, 0), e2) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(
    Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0,
      Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
        Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()))))),
    0, 0, St.V(o, v2, e2, yl, yh, xl, sh, w, fs, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  set.fm(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0,
      Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
        Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())))),
    v2, e2, yl, yh, xl, sh, w, fs, fe, fm, 0, {==},
  set.fs(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.K(0), Ma.Digits.root(n, r0,
      Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
        Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()))),
    v2, e2, yl, yh, xl, sh, w, fs, fe, 0, 0, {==},
  run.digits.root(n, e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
      Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())),
    r0, v2, e2, yl, yh, xl, sh, w, 0, fe, 0, +u4 => +w4 =>
    run.num.tail(o, m, Pair.fst(U32, U32, Root.go(n, r0, v2, 0)), Pair.snd(U32, U32, Root.go(n, r0, v2, 0)), e2, yl, yh, xl, u4, w4, fe, r,
      Equal.trans(U32, Ro.Round(0, U32.sub(O.Right(e2, 1n), 367), U32.or(O.Left(Pair.snd(U32, U32, Root.go(n, r0, v2, 0)), 1n), Me.Bit(U32.is_ne(Pair.fst(U32, U32, Root.go(n, r0, v2, 0)), 0)))), Root.fin(Root.go(n, r0, v2, 0), e2), r, root.fin.pair(Root.go(n, r0, v2, 0), e2), e)))))

def run.num.shift(+n: Nat, +r0: U32, +o: St.Frame, +m: Mm.Buffers,
  +v1: U32, +e2: U32, +yl: U32, +yh: U32, +xl: U32, +sh: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +e: {Root.fin(Root.go(n, r0, O.Left(v1, Wo.Bits(U32.and(e2, 1))), 0), e2) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(
    Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))),
      Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0,
        Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
          Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())))))),
    0, 0, St.V(o, v1, e2, yl, yh, xl, sh, w, fs, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  set.xl(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))),
    Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0,
      Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
        Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()))))),
    v1, e2, yl, yh, xl, sh, w, fs, fe, fm, O.Left(v1, Wo.Bits(U32.and(e2, 1))),
    R.bin(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.And(Ma.XH(), Ma.K(1)), Ma.K(31)), St.V(o, v1, e2, yl, yh, xl, sh, w, fs, fe, fm), m, v1, U32.and(U32.and(e2, 1), 31), O.Left(v1, Wo.Bits(U32.and(e2, 1))), {==}, {==}, Wo.shl(v1, U32.and(e2, 1))),
    run.num.fs(n, r0, o, m, O.Left(v1, Wo.Bits(U32.and(e2, 1))), e2, yl, yh, xl, sh, w, fs, fe, fm, r, e))

def run.num.add(+n: Nat, +r0: U32, +o: St.Frame, +m: Mm.Buffers,
  +v1: U32, +e1: U32, +yl: U32, +yh: U32, +xl: U32, +sh: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +e: {Root.fin(Root.go(n, r0, O.Left(v1, Wo.Bits(U32.and(U32.add(e1, 873), 1))), 0), U32.add(e1, 873)) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(
    Ma.Let(Ma.XHi(), Ma.Add(Ma.XH(), Ma.K(873)), Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))),
      Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0,
        Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
          Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()))))))),
    0, 0, St.V(o, v1, e1, yl, yh, xl, sh, w, fs, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  set.xh(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.Add(Ma.XH(), Ma.K(873)),
    Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))),
      Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0,
        Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))),
          Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())))))),
    v1, e1, yl, yh, xl, sh, w, fs, fe, fm, U32.add(e1, 873), {==},
    run.num.shift(n, r0, o, m, v1, U32.add(e1, 873), yl, yh, xl, sh, w, fs, fe, fm, r, e))

def run.num(+n: Nat, +r0: U32, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +e: {Root.fin(Root.go(n, r0, O.Left(O.Left(Vi.DigV(xl), Wo.Bits(U32.sub(24, Le.Len(Vi.DigV(xl))))), Wo.Bits(U32.and(U32.add(U32.sub(Vi.DigE(xl), U32.sub(24, Le.Len(Vi.DigV(xl)))), 873), 1))), 0), U32.add(U32.sub(Vi.DigE(xl), U32.sub(24, Le.Len(Vi.DigV(xl)))), 873)) == r : U32}) ->
  St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(
    Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Let(Ma.XHi(), Ma.Add(Ma.XH(), Ma.K(873)), Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))), Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0, Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())))))))),
    0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)):
  run.digits.all(e3 => St.Ends(o, m, r, R.Then(R.Then(R.Then(e3, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
    Ma.Let(Ma.XHi(), Ma.Add(Ma.XH(), Ma.K(873)), Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))), Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, r0, Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()))))))),
    xl, xh, yl, yh, xl, u, w, fs, fe, fm,
    run.num.add(n, r0, o, m,
      O.Left(Vi.DigV(xl), Wo.Bits(U32.sub(24, Le.Len(Vi.DigV(xl))))),
      U32.sub(Vi.DigE(xl), U32.sub(24, Le.Len(Vi.DigV(xl)))),
      yl, yh, xl, U32.sub(24, Le.Len(Vi.DigV(xl))), w, fs, fe, fm, r, e))

def Root.code(n: Nat) -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.Abs(Ma.X()), Ma.K(0)), Ma.End(),
    Sh.Code.if{Ma.Lt(Ma.Inf(), Ma.X()), Ma.Float.nan(),
      Sh.Code.if{Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(),
        Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Let(Ma.XHi(), Ma.Add(Ma.XH(), Ma.K(873)), Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))), Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0),
          Ma.Digits.root(n, 16777216, Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())))))))), Ma.End()}, Ma.End()}, Ma.End()}

def run.n.of(+n: Nat, +c_num: Sh.Code, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +e: {Root(n, xl) == r : U32},
  go_num: {Root.num(n, xl) == r : U32} -> St.Ends(o, m, r, R.Then(R.Then(R.Then(R.Run(c_num, 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0))) ->
  St.Ends(o, m, r, R.Run(
    Sh.Code.if{Ma.Eq(Ma.Abs(Ma.X()), Ma.K(0)), Ma.End(),
      Sh.Code.if{Ma.Lt(Ma.Inf(), Ma.X()), Ma.Float.nan(),
        Sh.Code.if{Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(), c_num, Ma.End()}, Ma.End()}, Ma.End()},
    0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m)):
  St.if.bit(e0 => St.Ends(o, m, r, e0), Ma.Eq(Ma.Abs(Ma.X()), Ma.K(0)), Ma.End(),
    Sh.Code.if{Ma.Lt(Ma.Inf(), Ma.X()), Ma.Float.nan(), Sh.Code.if{Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(), c_num, Ma.End()}, Ma.End()}, Ma.End(),
    St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, U32.is_eq(Vi.Abs(xl), 0), {==},
    +y0 =>
      St.ends(o, m, xl, xh, yl, yh, xl, u, w, fs, fe, fm, r,
        St.pick.yes(U32.is_eq(Vi.Abs(xl), 0), xl,
          Bool.pick(U32, U32.is_lt(2139095040, xl), 2143289344, Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, Root.num(n, xl))), r, y0, e)),
    +y0 =>
      St.if.bit(e1 => St.Ends(o, m, r, R.Then(e1, Ma.End(), 0, 0)), Ma.Lt(Ma.Inf(), Ma.X()), Ma.Float.nan(),
        Sh.Code.if{Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(), c_num, Ma.End()}, Ma.End(),
        St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, U32.is_lt(2139095040, xl), {==},
        +y1 =>
          run.nan(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), o, m,
            xl, xh, yl, yh, xl, u, w, fs, fe, fm,
            St.ends(o, m, xl, xh, yl, yh, 2143289344, u, w, fs, fe, fm, r,
              St.pick.yes(U32.is_lt(2139095040, xl), 2143289344, Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, Root.num(n, xl)), r, y1,
                St.pick.no(U32.is_eq(Vi.Abs(xl), 0), xl,
                  Bool.pick(U32, U32.is_lt(2139095040, xl), 2143289344, Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, Root.num(n, xl))), r, y0, e)))),
        +y1 =>
          St.if.bit(e2 => St.Ends(o, m, r, R.Then(R.Then(e2, Ma.End(), 0, 0), Ma.End(), 0, 0)), Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(), c_num, Ma.End(),
            St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, U32.is_eq(xl, 2139095040), {==},
            +y2 =>
              St.ends(o, m, xl, xh, yl, yh, xl, u, w, fs, fe, fm, r,
                St.pick.yes(U32.is_eq(xl, 2139095040), xl, Root.num(n, xl), r, y2,
                  St.pick.no(U32.is_lt(2139095040, xl), 2143289344, Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, Root.num(n, xl)), r, y1,
                    St.pick.no(U32.is_eq(Vi.Abs(xl), 0), xl,
                      Bool.pick(U32, U32.is_lt(2139095040, xl), 2143289344, Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, Root.num(n, xl))), r, y0, e)))),
            +y2 =>
              go_num(
                St.pick.no(U32.is_eq(xl, 2139095040), xl, Root.num(n, xl), r, y2,
                  St.pick.no(U32.is_lt(2139095040, xl), 2143289344, Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, Root.num(n, xl)), r, y1,
                    St.pick.no(U32.is_eq(Vi.Abs(xl), 0), xl,
                      Bool.pick(U32, U32.is_lt(2139095040, xl), 2143289344, Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, Root.num(n, xl))), r, y0, e)))))))

def run.n(+n: Nat, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  +e: {Root(n, xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Root.code(n), 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m)):
  code.eq(e0 => St.Ends(o, m, r, e0),
    Sh.Code.if{Ma.Eq(Ma.Abs(Ma.X()), Ma.K(0)), Ma.End(),
      Sh.Code.if{Ma.Lt(Ma.Inf(), Ma.X()), Ma.Float.nan(),
        Sh.Code.if{Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(),
          Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Let(Ma.XHi(), Ma.Add(Ma.XH(), Ma.K(873)), Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))), Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0),
            Ma.Digits.root(n, 16777216, Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())))))))), Ma.End()}, Ma.End()}, Ma.End()},
    Root.code(n), St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, {==},
    run.n.of(n,
      Ma.Digits.all(Ma.XL(), Ma.XHi(), Ma.Let(Ma.XHi(), Ma.Add(Ma.XH(), Ma.K(873)), Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))), Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0),
        Ma.Digits.root(n, 16777216, Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round())))))))),
      o, m, xl, xh, yl, yh, u, w, fs, fe, fm, r, e,
      en => run.num(n, 16777216, o, m, xl, xh, yl, yh, u, w, fs, fe, fm, r, en)))

def root.code.eq() -> {Root.code(25n) == Ma.Float.root() : Sh.Code}:
  {==}

def run.of2(+n: Nat, +hn: {25n == n : Nat}, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  go: @+n: Nat -> {25n == n : Nat} -> {Root(n, xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.root(), 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m)):
  code.eq(e0 => St.Ends(o, m, r, e0), Root.code(25n), Ma.Float.root(),
    St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m, root.code.eq(),
    (%Equal.sym(Nat, 25n, n, hn) : St.Ends(o, m, r, R.Run(Root.code(_), 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m));
     run.n(n, o, m, xl, xh, yl, yh, u, w, fs, fe, fm, r, go(n)(hn))))

def run.of(p: Sigma<&2, &2, Nat, n => {25n == n : Nat}>, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  go: @+n: Nat -> {25n == n : Nat} -> {Root(n, xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.root(), 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m)):
  (+n, hn) = p
  run.of2(n, hn, o, m, xl, xh, yl, yh, u, w, fs, fe, fm, r, go)

def run(+o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  go: @+n: Nat -> {25n == n : Nat} -> {Root(n, xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Float.root(), 0, 0, St.V(o, xl, xh, yl, yh, xl, u, w, fs, fe, fm), m)):
  run.of((25n, {==}), o, m, xl, xh, yl, yh, u, w, fs, fe, fm, r, go)

# Multiplication and integer square roots on Nat
# ----------------------------------------------

def mul.zero(a: Nat) -> Dg.Eq(Nat.mul(a, 0n), 0n):
  match a:
    case 0n:
      {==}
    case 1n+p:
      mul.zero(p)

def mul.succ(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, 1n+b), Nat.add(a, Nat.mul(a, b))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(p, 1n+b), Nat.add(p, Nat.mul(p, b)), mul.succ(p, b)) : Dg.Eq(1n+Nat.add(b, _), 1n+Nat.add(p, Nat.add(b, Nat.mul(p, b))))
      Equal.cong(Nat, Nat, n => 1n+n, Nat.add(b, Nat.add(p, Nat.mul(p, b))), Nat.add(p, Nat.add(b, Nat.mul(p, b))), K.add.swap(p, b, Nat.mul(p, b)))

def mul.comm(a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, b), Nat.mul(b, a)):
  match a:
    case 0n:
      Equal.sym(Nat, Nat.mul(b, 0n), 0n, mul.zero(b))
    case 1n++p:
      Equal.trans(Nat, Nat.add(b, Nat.mul(p, b)), Nat.add(b, Nat.mul(b, p)), Nat.mul(b, 1n+p),
        Equal.cong(Nat, Nat, n => Nat.add(b, n), Nat.mul(p, b), Nat.mul(b, p), mul.comm(p, b)),
        Equal.sym(Nat, Nat.mul(b, 1n+p), Nat.add(b, Nat.mul(b, p)), mul.succ(b, p)))

def mul.add.l(a: Nat, +b: Nat, +c: Nat) -> Dg.Eq(Nat.mul(Nat.add(a, b), c), Nat.add(Nat.mul(a, c), Nat.mul(b, c))):
  match a:
    case 0n:
      {==}
    case 1n++p:
      %Equal.sym(Nat, Nat.mul(Nat.add(p, b), c), Nat.add(Nat.mul(p, c), Nat.mul(b, c)), mul.add.l(p, b, c)) : Dg.Eq(Nat.add(c, _), Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)))
      Equal.sym(Nat, Nat.add(Nat.add(c, Nat.mul(p, c)), Nat.mul(b, c)), Nat.add(c, Nat.add(Nat.mul(p, c), Nat.mul(b, c))), K.add.assoc(c, Nat.mul(p, c), Nat.mul(b, c)))

def mul.add.r(+a: Nat, +b: Nat, +c: Nat) -> Dg.Eq(Nat.mul(a, Nat.add(b, c)), Nat.add(Nat.mul(a, b), Nat.mul(a, c))):
  %Equal.sym(Nat, Nat.mul(a, Nat.add(b, c)), Nat.mul(Nat.add(b, c), a), mul.comm(a, Nat.add(b, c))) : Dg.Eq(_, Nat.add(Nat.mul(a, b), Nat.mul(a, c)))
  %Equal.sym(Nat, Nat.mul(Nat.add(b, c), a), Nat.add(Nat.mul(b, a), Nat.mul(c, a)), mul.add.l(b, c, a)) : Dg.Eq(_, Nat.add(Nat.mul(a, b), Nat.mul(a, c)))
  %Equal.sym(Nat, Nat.mul(b, a), Nat.mul(a, b), mul.comm(b, a)) : Dg.Eq(Nat.add(_, Nat.mul(c, a)), Nat.add(Nat.mul(a, b), Nat.mul(a, c)))
  Equal.cong(Nat, Nat, n => Nat.add(Nat.mul(a, b), n), Nat.mul(c, a), Nat.mul(a, c), mul.comm(c, a))

def mul.times2.l(k: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(Q.times2(k, a), b), Q.times2(k, Nat.mul(a, b))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %Su.mul.even(a, b) : Dg.Eq(Nat.mul(Q.times2(p, Nat.double(a)), b), Q.times2(p, _))
      mul.times2.l(p, Nat.double(a), b)

def mul.times2.r(k: Nat, +a: Nat, +b: Nat) -> Dg.Eq(Nat.mul(a, Q.times2(k, b)), Q.times2(k, Nat.mul(a, b))):
  match k:
    case 0n:
      {==}
    case 1n++p:
      %D.mul.double(a, b) : Dg.Eq(Nat.mul(a, Q.times2(p, Nat.double(b))), Q.times2(p, _))
      mul.times2.r(p, a, Nat.double(b))

def mul.one(+a: Nat, +b: Nat, hb: Dg.Eq(1n, b)) -> Dg.Eq(Nat.mul(b, a), a):
  %hb : Dg.Eq(Nat.mul(_, a), a)
  K.add.zero(a)

def mul.pow(+k: Nat, +b: Nat, +a: Nat, hb: Dg.Eq(1n, b)) -> Dg.Eq(Nat.mul(Q.times2(k, b), a), Q.times2(k, a)):
  %Equal.sym(Nat, Nat.mul(Q.times2(k, b), a), Q.times2(k, Nat.mul(b, a)), mul.times2.l(k, b, a)) : Dg.Eq(_, Q.times2(k, a))
  Equal.cong(Nat, Nat, z => Q.times2(k, z), Nat.mul(b, a), a, mul.one(a, b, hb))

def sq.times2(+k: Nat, +a: Nat) -> Dg.Eq(Nat.mul(Q.times2(k, a), Q.times2(k, a)), Q.times2(Nat.double(k), Nat.mul(a, a))):
  %Equal.sym(Nat, Nat.mul(Q.times2(k, a), Q.times2(k, a)), Q.times2(k, Nat.mul(a, Q.times2(k, a))), mul.times2.l(k, a, Q.times2(k, a))) : Dg.Eq(_, Q.times2(Nat.double(k), Nat.mul(a, a)))
  %Equal.sym(Nat, Nat.mul(a, Q.times2(k, a)), Q.times2(k, Nat.mul(a, a)), mul.times2.r(k, a, a)) : Dg.Eq(Q.times2(k, _), Q.times2(Nat.double(k), Nat.mul(a, a)))
  %Dg.times2.add(k, k, Nat.mul(a, a)) : Dg.Eq(_, Q.times2(Nat.double(k), Nat.mul(a, a)))
  Equal.cong(Nat, Nat, n => Q.times2(n, Nat.mul(a, a)), Nat.add(k, k), Nat.double(k), Equal.sym(Nat, Nat.double(k), Nat.add(k, k), Q.twice(k)))

def sq.step(+f: Nat, +r: Nat) -> Dg.Eq(Nat.mul(Nat.add(f, r), Nat.add(f, r)), Nat.add(Nat.mul(f, f), Nat.mul(r, Nat.add(Nat.double(f), r)))):
  %Equal.sym(Nat, Nat.mul(Nat.add(f, r), Nat.add(f, r)), Nat.add(Nat.mul(f, Nat.add(f, r)), Nat.mul(r, Nat.add(f, r))), mul.add.l(f, r, Nat.add(f, r))) : Dg.Eq(_, Nat.add(Nat.mul(f, f), Nat.mul(r, Nat.add(Nat.double(f), r))))
  %Equal.sym(Nat, Nat.mul(f, Nat.add(f, r)), Nat.add(Nat.mul(f, f), Nat.mul(f, r)), mul.add.r(f, f, r)) : Dg.Eq(Nat.add(_, Nat.mul(r, Nat.add(f, r))), Nat.add(Nat.mul(f, f), Nat.mul(r, Nat.add(Nat.double(f), r))))
  %Equal.sym(Nat, Nat.mul(r, Nat.add(f, r)), Nat.add(Nat.mul(r, f), Nat.mul(r, r)), mul.add.r(r, f, r)) : Dg.Eq(Nat.add(Nat.add(Nat.mul(f, f), Nat.mul(f, r)), _), Nat.add(Nat.mul(f, f), Nat.mul(r, Nat.add(Nat.double(f), r))))
  %Equal.sym(Nat, Nat.mul(f, r), Nat.mul(r, f), mul.comm(f, r)) : Dg.Eq(Nat.add(Nat.add(Nat.mul(f, f), _), Nat.add(Nat.mul(r, f), Nat.mul(r, r))), Nat.add(Nat.mul(f, f), Nat.mul(r, Nat.add(Nat.double(f), r))))
  %Equal.sym(Nat, Nat.mul(r, Nat.add(Nat.double(f), r)), Nat.add(Nat.mul(r, Nat.double(f)), Nat.mul(r, r)), mul.add.r(r, Nat.double(f), r)) : Dg.Eq(Nat.add(Nat.add(Nat.mul(f, f), Nat.mul(r, f)), Nat.add(Nat.mul(r, f), Nat.mul(r, r))), Nat.add(Nat.mul(f, f), _))
  %Equal.sym(Nat, Nat.mul(r, Nat.double(f)), Nat.double(Nat.mul(r, f)), D.mul.double(r, f)) : Dg.Eq(Nat.add(Nat.add(Nat.mul(f, f), Nat.mul(r, f)), Nat.add(Nat.mul(r, f), Nat.mul(r, r))), Nat.add(Nat.mul(f, f), Nat.add(_, Nat.mul(r, r))))
  Li.eq([Nat.mul(f, f), Nat.mul(r, f), Nat.mul(r, r)], [], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Unit{}, {==}, {==})

def mul.mono.l(a: Nat, +b: Nat, +c: Nat, +h: Li.Le(b, c)) -> Li.Le(Nat.mul(a, b), Nat.mul(a, c)):
  match a:
    case 0n:
      {==}
    case 1n++p:
      +ih = mul.mono.l(p, b, c, h)
      Li.le([b, Nat.mul(p, b), c, Nat.mul(p, c)], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, (h, (ih, Unit{})), {==})

def mul.mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat, ha: Li.Le(a, b), hc: Li.Le(c, d)) -> Li.Le(Nat.mul(a, c), Nat.mul(b, d)):
  K.le.trans(Nat.mul(a, c), Nat.mul(a, d), Nat.mul(b, d), mul.mono.l(a, c, d, hc),
    (%Equal.sym(Nat, Nat.mul(a, d), Nat.mul(d, a), mul.comm(a, d)) : Li.Le(_, Nat.mul(b, d)); %Equal.sym(Nat, Nat.mul(b, d), Nat.mul(d, b), mul.comm(b, d)) : Li.Le(Nat.mul(d, a), _); mul.mono.l(d, a, b, ha)))

def sq.succ(+r: Nat) -> Dg.Eq(Nat.mul(1n+r, 1n+r), 1n+Nat.add(Nat.mul(r, r), Nat.double(r))):
  %Equal.sym(Nat, Nat.mul(r, 1n+r), Nat.add(r, Nat.mul(r, r)), mul.succ(r, r)) : Dg.Eq(1n+Nat.add(r, _), 1n+Nat.add(Nat.mul(r, r), Nat.double(r)))
  Li.eq([r, Nat.mul(r, r)], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.d{Li.E.v{0n}}}}, Unit{}, {==}, {==})

def sq.double(+r: Nat) -> Dg.Eq(Nat.mul(Nat.double(r), Nat.double(r)), Nat.double(Nat.double(Nat.mul(r, r)))):
  %Equal.sym(Nat, Nat.mul(Nat.double(r), Nat.double(r)), Nat.double(Nat.mul(r, Nat.double(r))), Su.mul.even(r, Nat.double(r))) : Dg.Eq(_, Nat.double(Nat.double(Nat.mul(r, r))))
  Equal.cong(Nat, Nat, n => Nat.double(n), Nat.mul(r, Nat.double(r)), Nat.double(Nat.mul(r, r)), D.mul.double(r, r))

def sq.bit(b: Bool, +r: Nat) -> Dg.Eq(Nat.mul(Q.bit(b, r), Q.bit(b, r)),
  Bool.pick(Nat, b, Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Q.bit(True{}, Nat.double(r))), Nat.double(Nat.double(Nat.mul(r, r))))):
  match b:
    case False{}:
      sq.double(r)
    case True{}:
      %Equal.sym(Nat, Nat.mul(1n+Nat.double(r), 1n+Nat.double(r)), 1n+Nat.add(Nat.mul(Nat.double(r), Nat.double(r)), Nat.double(Nat.double(r))), sq.succ(Nat.double(r))) :
        Dg.Eq(_, Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), 1n+Nat.double(Nat.double(r))))
      %Equal.sym(Nat, Nat.mul(Nat.double(r), Nat.double(r)), Nat.double(Nat.double(Nat.mul(r, r))), sq.double(r)) :
        Dg.Eq(1n+Nat.add(_, Nat.double(Nat.double(r))), Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), 1n+Nat.double(Nat.double(r))))
      Li.eq([Nat.mul(r, r), r], [], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.d{Li.E.v{0n}}}, Li.E.d{Li.E.d{Li.E.v{1n}}}}}, Li.E.a{Li.E.d{Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.v{1n}}}}}, Unit{}, {==}, {==})

# Integer square root predicate: r^2 + t = n and t <= 2r
def Isqrt(-n: Nat, -r: Nat, -t: Nat) -> Data:
  K.P2(Dg.Eq(Nat.add(Nat.mul(r, r), t), n), Li.Le(t, Nat.double(r)))

# Powers of 2 and fits
# --------------------

def pow.pos(k: Nat, +b: Nat, hb: Dg.Eq(1n, b)) -> Li.Le(1n, Q.times2(k, b)):
  match k:
    case 0n:
      %hb : Li.Le(1n, _)
      {==}
    case 1n++p:
      %Q.times2.out(p, b) : Li.Le(1n, _)
      +ih = pow.pos(p, b, hb)
      Li.le([Q.times2(p, b)], [Li.Two{Li.E.k{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.d{Li.E.v{0n}}, (ih, Unit{}), {==})

def half.lt.double(+m: Nat, +k: Nat, h: Li.Le(1n+m, Nat.double(k))) -> Li.Le(1n+Q.half(m), k):
  K.lt.le(Q.half(m), k, D.lt.unbit(Q.odd(m), Q.half(m), k,
    (%Equal.sym(Nat, Q.bit(Q.odd(m), Q.half(m)), m, Q.halves(m)) : {Nat.is_lt(_, Nat.double(k)) == True{} : Bool}; K.le.lt(m, Nat.double(k), h))))

def fits.lt.pow(k: Nat, +m: Nat, +b: Nat, +hb: Dg.Eq(1n, b), h: Li.Le(1n+m, Q.times2(k, b))) -> Ne.Fits(k, m):
  match k:
    case 0n:
      +m0 = K.le.zero(m, (%Equal.sym(Nat, 1n, b, hb) : Li.Le(1n+m, _); h : Li.Le(m, 0n)))
      %Equal.sym(Nat, m, 0n, m0) : Ne.Fits(0n, _)
      {==}
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, b)), Q.times2(1n+p, b), Q.times2.out(p, b)) : Li.Le(1n+m, _); h) : Li.Le(1n+m, Nat.double(Q.times2(p, b)))}
      +hh = half.lt.double(m, Q.times2(p, b), h1)
      %Q.halves(m) : Ne.Fits(1n+p, _)
      Q.fits.bit(Q.odd(m), Q.half(m), p, fits.lt.pow(p, Q.half(m), b, hb, hh))

def fits.pow.le(+k: Nat, +m: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +h: Ne.Fits(k, m)) -> Li.Le(1n+m, Q.times2(k, b)):
  %Equal.trans(Nat, Nat.mul(1n+m, b), Nat.mul(b, 1n+m), 1n+m, mul.comm(1n+m, b), mul.one(1n+m, b, hb)) : Li.Le(_, Q.times2(k, b))
  Su.mul.le(k, m, b, h)

# Loop invariant for Root.go
# --------------------------

def StepR(n: Nat, +b: Nat, +r: U32) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      {r == Gr.U(Q.times2(p, b)) : U32}

def one.fits(+b: Nat, hb: Dg.Eq(1n, b)) -> Ne.Fits(1n, b):
  %hb : Ne.Fits(1n, _)
  {==}

def pow.fits(+k: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +lk: Li.Le(k, 31n)) -> Nu.Fits(Q.times2(k, b)):
  Nu.small(1n+k, Q.times2(k, b), Li.le([k], [Li.Two{Li.E.v{0n}, Li.E.k{31n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}, (lk, Unit{}), {==}),
    (%K.add.comm(k, 1n) : Ne.Fits(_, Q.times2(k, b)); D.fits.times2(k, 1n, b, one.fits(b, hb))))

def step.r.next(p: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +r: U32, +lp: Li.Le(p, 24n), +hr: {r == Gr.U(Q.times2(p, b)) : U32}) -> StepR(p, b, U32.shrn(r, 1n)):
  match p:
    case 0n:
      Unit{}
    case 1n++q:
      %Equal.sym(U32, r, Gr.U(Q.times2(1n+q, b)), hr) : {U32.shrn(_, 1n) == Gr.U(Q.times2(q, b)) : U32}
      %Equal.sym(U32, O.Right(Gr.U(Q.times2(1n+q, b)), 1n), Gr.U(Q.half(Q.times2(1n+q, b))), Nu.right(1n, Q.times2(1n+q, b), pow.fits(1n+q, b, hb, Li.le([q], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{31n}, (lp, Unit{}), {==})))) :
        {_ == Gr.U(Q.times2(q, b)) : U32}
      %Q.times2.out(q, b) : {Gr.U(Q.half(_)) == Gr.U(Q.times2(q, b)) : U32}
      Equal.cong(Nat, U32, z => Gr.U(z), Q.half(Nat.double(Q.times2(q, b))), Q.times2(q, b), Dg.half.double(Q.times2(q, b)))

def Root.Res(n: Nat, +r: U32, +x: Nat, +f: Nat, +N: Nat) -> Data:
  Sigma<&2, &2, Nat, f2 => Sigma<&2, &2, Nat, x2 =>
    K.P2(
      K.P2({Pair.fst(U32, U32, Root.go(n, r, Gr.U(x), Gr.U(f))) == Gr.U(x2) : U32},
           {Pair.snd(U32, U32, Root.go(n, r, Gr.U(x), Gr.U(f))) == Gr.U(f2) : U32}),
      K.P2(Isqrt(N, f2, x2),
           K.P2(Ne.Fits(25n, f2), Ne.Fits(26n, x2))))>>

def sub.u32(+a: Nat, +b: Nat, +h: Li.Le(b, a)) -> {U32.sub(Gr.U(a), Gr.U(b)) == Gr.U(Nat.sub(a, b)) : U32}:
  +e = K.le.sub(b, a, h)
  %e : {U32.sub(Gr.U(_), Gr.U(b)) == Gr.U(Nat.sub(a, b)) : U32}
  Gr.eq([b, Nat.sub(a, b)], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}, {==})

def ge.nat.yes(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == True{} : Bool}) -> Li.Le(b, a):
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+q:
      K.ff(Li.Le(1n+q, 0n), h)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      ge.nat.yes(p, q, h)

def ge.nat.no(a: Nat, b: Nat, h: {Nat.is_ge(a, b) == False{} : Bool}) -> Li.Le(1n+a, b):
  match a b:
    case 0n 0n:
      K.ft(Li.Le(1n, 0n), h)
    case 0n 1n+q:
      K.le.of_zero(q)
    case 1n+p 0n:
      K.ft(Li.Le(2n+p, 0n), h)
    case 1n+p 1n+q:
      ge.nat.no(p, q, h)

def root.go.eu(+p: Nat, +b: Nat, +r: U32, +f: Nat, +hr: {r == Gr.U(Q.times2(p, b)) : U32}) ->
  {U32.add(O.Left(Gr.U(f), 1n), r) == Gr.U(Nat.add(Nat.double(f), Q.times2(p, b))) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(f), 1n), Gr.U(Nat.double(f)), Nu.left(1n, f)) : {U32.add(_, r) == Gr.U(Nat.add(Nat.double(f), Q.times2(p, b))) : U32}
  %Equal.sym(U32, r, Gr.U(Q.times2(p, b)), hr) : {U32.add(Gr.U(Nat.double(f)), _) == Gr.U(Nat.add(Nat.double(f), Q.times2(p, b))) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(f), Q.times2(p, b))), U32.add(Gr.U(Nat.double(f)), Gr.U(Q.times2(p, b))), Gr.nat(Nat.double(f), Q.times2(p, b)))

def root.go.t.eq2(+p: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +N: Nat, +x: Nat, +f: Nat,
  +eq: Dg.Eq(Nat.add(Nat.mul(f, f), Q.times2(1n+p, x)), N),
  +esub: Dg.Eq(Nat.add(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))), Nat.double(x))) ->
  Dg.Eq(Nat.add(Nat.mul(Nat.add(f, Q.times2(p, b)), Nat.add(f, Q.times2(p, b))), Q.times2(p, Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))))), N):
  %Equal.sym(Nat, Nat.mul(Nat.add(f, Q.times2(p, b)), Nat.add(f, Q.times2(p, b))), Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)))), sq.step(f, Q.times2(p, b))) :
    Dg.Eq(Nat.add(_, Q.times2(p, Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))))), N)
  %mul.pow(p, b, Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), hb) :
    Dg.Eq(Nat.add(Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)))), _), N)
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)))), Nat.mul(Q.times2(p, b), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))))),
    Nat.add(Nat.mul(f, f), Nat.add(Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b))), Nat.mul(Q.times2(p, b), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))))),
    K.add.assoc(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b))), Nat.mul(Q.times2(p, b), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))))) : Dg.Eq(_, N)
  %mul.add.r(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))) : Dg.Eq(Nat.add(Nat.mul(f, f), _), N)
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))), Nat.double(x), esub) : Dg.Eq(Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), _)), N)
  %Equal.sym(Nat, Nat.mul(Q.times2(p, b), Nat.double(x)), Q.times2(p, Nat.double(x)), mul.pow(p, b, Nat.double(x), hb)) : Dg.Eq(Nat.add(Nat.mul(f, f), _), N)
  eq

def root.go.t.ex2(+p: Nat, +b: Nat, +r: U32, +x: Nat, +f: Nat, +rp: Nat, +u: Nat,
  +hc: {U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)) == True{} : Bool},
  +eu: {U32.add(O.Left(Gr.U(f), 1n), r) == Gr.U(u) : U32},
  +le_ux: Li.Le(u, Nat.double(x))) ->
  {U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), U32.add(O.Left(Gr.U(f), 1n), r), 0)) == Gr.U(Nat.sub(Nat.double(x), u)) : U32}:
  %Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), True{}, hc) :
    {U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(_), U32.add(O.Left(Gr.U(f), 1n), r), 0)) == Gr.U(Nat.sub(Nat.double(x), u)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(x), 1n), Gr.U(Nat.double(x)), Nu.left(1n, x)) : {U32.sub(_, U32.add(O.Left(Gr.U(f), 1n), r)) == Gr.U(Nat.sub(Nat.double(x), u)) : U32}
  %Equal.sym(U32, U32.add(O.Left(Gr.U(f), 1n), r), Gr.U(u), eu) : {U32.sub(Gr.U(Nat.double(x)), _) == Gr.U(Nat.sub(Nat.double(x), u)) : U32}
  sub.u32(Nat.double(x), u, le_ux)

def root.go.t.ef2(+r: U32, +x: Nat, +f: Nat, +rp: Nat,
  +hr: {r == Gr.U(rp) : U32},
  +hc: {U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)) == True{} : Bool}) ->
  {U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)) == Gr.U(Nat.add(f, rp)) : U32}:
  %Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), True{}, hc) :
    {U32.add(Gr.U(f), Me.Pick(Me.Bit(_), r, 0)) == Gr.U(Nat.add(f, rp)) : U32}
  %Equal.sym(U32, r, Gr.U(rp), hr) : {U32.add(Gr.U(f), _) == Gr.U(Nat.add(f, rp)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(f, rp)), U32.add(Gr.U(f), Gr.U(rp)), Gr.nat(f, rp))

def root.go.f.ex2(+r: U32, +x: Nat, +f: Nat,
  +hc: {U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)) == False{} : Bool}) ->
  {U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), U32.add(O.Left(Gr.U(f), 1n), r), 0)) == Gr.U(Nat.double(x)) : U32}:
  %Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), False{}, hc) :
    {U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(_), U32.add(O.Left(Gr.U(f), 1n), r), 0)) == Gr.U(Nat.double(x)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(x), 1n), Gr.U(Nat.double(x)), Nu.left(1n, x)) : {U32.sub(_, 0) == Gr.U(Nat.double(x)) : U32}
  H.u32.sub.zero(Gr.U(Nat.double(x)))

def root.go.f.ef2(+r: U32, +x: Nat, +f: Nat,
  +hc: {U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)) == False{} : Bool}) ->
  {U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)) == Gr.U(f) : U32}:
  %Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), False{}, hc) :
    {U32.add(Gr.U(f), Me.Pick(Me.Bit(_), r, 0)) == Gr.U(f) : U32}
  Gr.eq([f], [], Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{0}}, Gr.G.n{Li.E.v{0n}}, {==})

def root.go.step.t(+p: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +r: U32, +N: Nat, +x: Nat, +f: Nat, +rp: Nat, +u: Nat, +x2: Nat,
  +hr: {r == Gr.U(rp) : U32}, +ed: Dg.Eq(Nat.double(rp), Q.times2(1n+p, b)),
  +bx: Li.Le(1n+x, Nat.add(Nat.double(f), Q.times2(1n+p, b))),
  +bf: Li.Le(Nat.add(f, Q.times2(1n+p, b)), Q.times2(25n, b)),
  +esub: Dg.Eq(Nat.add(Nat.add(Nat.double(f), rp), x2), Nat.double(x)),
  +eq2: Dg.Eq(Nat.add(Nat.mul(Nat.add(f, rp), Nat.add(f, rp)), Q.times2(p, x2)), N),
  +ex2: {U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), U32.add(O.Left(Gr.U(f), 1n), r), 0)) == Gr.U(x2) : U32},
  +ef2: {U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)) == Gr.U(Nat.add(f, rp)) : U32},
  ih: @+x1: Nat -> @+f1: Nat ->
    Dg.Eq(Nat.add(Nat.mul(f1, f1), Q.times2(p, x1)), N) ->
    Li.Le(1n+x1, Nat.add(Nat.double(f1), rp)) ->
    Li.Le(Nat.add(f1, rp), Q.times2(25n, b)) ->
    Root.Res(p, U32.shrn(r, 1n), x1, f1, N)) ->
  Root.Res(1n+p, r, x, f, N):
  %Equal.sym(U32, U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), U32.add(O.Left(Gr.U(f), 1n), r), 0)), Gr.U(x2), ex2) :
    Sigma<&2, &2, Nat, f3 => Sigma<&2, &2, Nat, x3 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(x3) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(f3) : U32}), K.P2(Isqrt(N, f3, x3), K.P2(Ne.Fits(25n, f3), Ne.Fits(26n, x3))))>>
  %Equal.sym(U32, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)), Gr.U(Nat.add(f, rp)), ef2) :
    Sigma<&2, &2, Nat, f3 => Sigma<&2, &2, Nat, x3 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(x2), _)) == Gr.U(x3) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(x2), _)) == Gr.U(f3) : U32}), K.P2(Isqrt(N, f3, x3), K.P2(Ne.Fits(25n, f3), Ne.Fits(26n, x3))))>>
  ih(x2)(Nat.add(f, rp))(eq2)(
    Li.le([x2, f, rp, x, Q.times2(1n+p, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{3n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{4n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{3n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{4n}}}, Li.Two{Li.E.v{4n}, Li.E.d{Li.E.v{2n}}}, Li.Two{Li.E.v{4n}, Li.E.d{Li.E.v{2n}}}, Li.Two{Li.E.a{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{0n}}, Li.E.d{Li.E.v{3n}}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.v{2n}}, (bx, (bx, (Li.eq.le(Li.Ev(Li.E.v{4n}, [x2, f, rp, x, Q.times2(1n+p, b)]), Li.Ev(Li.E.d{Li.E.v{2n}}, [x2, f, rp, x, Q.times2(1n+p, b)]), Li.flip(Li.E.d{Li.E.v{2n}}, Li.E.v{4n}, [x2, f, rp, x, Q.times2(1n+p, b)], ed)), (Li.eq.le(Li.Ev(Li.E.v{4n}, [x2, f, rp, x, Q.times2(1n+p, b)]), Li.Ev(Li.E.d{Li.E.v{2n}}, [x2, f, rp, x, Q.times2(1n+p, b)]), Li.flip(Li.E.d{Li.E.v{2n}}, Li.E.v{4n}, [x2, f, rp, x, Q.times2(1n+p, b)], ed)), (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{0n}}, [x2, f, rp, x, Q.times2(1n+p, b)]), Li.Ev(Li.E.d{Li.E.v{3n}}, [x2, f, rp, x, Q.times2(1n+p, b)]), esub), Unit{}))))), {==}))(
    Li.le([f, rp, Q.times2(25n, b), Q.times2(1n+p, b)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.v{2n}}, Li.Two{Li.E.d{Li.E.v{1n}}, Li.E.v{3n}}], Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{1n}}, Li.E.v{2n}, (bf, (Li.eq.le(Li.Ev(Li.E.d{Li.E.v{1n}}, [f, rp, Q.times2(25n, b), Q.times2(1n+p, b)]), Li.Ev(Li.E.v{3n}, [f, rp, Q.times2(25n, b), Q.times2(1n+p, b)]), ed), Unit{})), {==}))

def root.go.step.f(+p: Nat, +b: Nat, +r: U32, +N: Nat, +x: Nat, +f: Nat, +rp: Nat,
  +ed: Dg.Eq(Nat.double(rp), Q.times2(1n+p, b)),
  +eq: Dg.Eq(Nat.add(Nat.mul(f, f), Q.times2(1n+p, x)), N),
  +bf: Li.Le(Nat.add(f, Q.times2(1n+p, b)), Q.times2(25n, b)),
  +ec: {Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), rp)) == False{} : Bool},
  +hc: {U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)) == False{} : Bool},
  ih: @+x1: Nat -> @+f1: Nat ->
    Dg.Eq(Nat.add(Nat.mul(f1, f1), Q.times2(p, x1)), N) ->
    Li.Le(1n+x1, Nat.add(Nat.double(f1), rp)) ->
    Li.Le(Nat.add(f1, rp), Q.times2(25n, b)) ->
    Root.Res(p, U32.shrn(r, 1n), x1, f1, N)) ->
  Root.Res(1n+p, r, x, f, N):
  %Equal.sym(U32, U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), U32.add(O.Left(Gr.U(f), 1n), r), 0)), Gr.U(Nat.double(x)), root.go.f.ex2(r, x, f, hc)) :
    Sigma<&2, &2, Nat, f3 => Sigma<&2, &2, Nat, x3 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(x3) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(f3) : U32}), K.P2(Isqrt(N, f3, x3), K.P2(Ne.Fits(25n, f3), Ne.Fits(26n, x3))))>>
  %Equal.sym(U32, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)), Gr.U(f), root.go.f.ef2(r, x, f, hc)) :
    Sigma<&2, &2, Nat, f3 => Sigma<&2, &2, Nat, x3 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(Nat.double(x)), _)) == Gr.U(x3) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(Nat.double(x)), _)) == Gr.U(f3) : U32}), K.P2(Isqrt(N, f3, x3), K.P2(Ne.Fits(25n, f3), Ne.Fits(26n, x3))))>>
  ih(Nat.double(x))(f)(eq)(ge.nat.no(Nat.double(x), Nat.add(Nat.double(f), rp), ec))(
    Li.le([f, rp, Q.times2(25n, b), Q.times2(1n+p, b)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.v{2n}}, Li.Two{Li.E.d{Li.E.v{1n}}, Li.E.v{3n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}, (bf, (Li.eq.le(Li.Ev(Li.E.d{Li.E.v{1n}}, [f, rp, Q.times2(25n, b), Q.times2(1n+p, b)]), Li.Ev(Li.E.v{3n}, [f, rp, Q.times2(25n, b), Q.times2(1n+p, b)]), ed), Unit{})), {==}))

def root.go.step(c: Bool, +p: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +r: U32, +N: Nat, +x: Nat, +f: Nat,
  +lp: Li.Le(p, 24n), +hr: {r == Gr.U(Q.times2(p, b)) : U32},
  +eq: Dg.Eq(Nat.add(Nat.mul(f, f), Q.times2(1n+p, x)), N),
  +bx: Li.Le(1n+x, Nat.add(Nat.double(f), Q.times2(1n+p, b))),
  +bf: Li.Le(Nat.add(f, Q.times2(1n+p, b)), Q.times2(25n, b)),
  +ec: {Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))) == c : Bool},
  +hc: {U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)) == c : Bool},
  ih: @+x1: Nat -> @+f1: Nat ->
    Dg.Eq(Nat.add(Nat.mul(f1, f1), Q.times2(p, x1)), N) ->
    Li.Le(1n+x1, Nat.add(Nat.double(f1), Q.times2(p, b))) ->
    Li.Le(Nat.add(f1, Q.times2(p, b)), Q.times2(25n, b)) ->
    Root.Res(p, U32.shrn(r, 1n), x1, f1, N)) ->
  Root.Res(1n+p, r, x, f, N):
  match c:
    case True{}:
      root.go.step.t(p, b, hb, r, N, x, f, Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))),
        hr, Q.times2.out(p, b), bx, bf,
        K.le.sub(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.double(x), ge.nat.yes(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), ec)),
        root.go.t.eq2(p, b, hb, N, x, f, eq, K.le.sub(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.double(x), ge.nat.yes(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), ec))),
        root.go.t.ex2(p, b, r, x, f, Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)), hc, root.go.eu(p, b, r, f, hr), ge.nat.yes(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), ec)),
        root.go.t.ef2(r, x, f, Q.times2(p, b), hr, hc), ih)
    case False{}:
      root.go.step.f(p, b, r, N, x, f, Q.times2(p, b), Q.times2.out(p, b), eq, bf, ec, hc, ih)

def root.go.inv.zero(+r: U32, +N: Nat, +x: Nat, +f: Nat, +eq: Dg.Eq(Nat.add(Nat.mul(f, f), x), N),
  +le_x: Li.Le(x, Nat.double(f)), +ff: Ne.Fits(25n, f)) -> Root.Res(0n, r, x, f, N):
  (f, (x, (({==}, {==}), ((eq, le_x), (ff, N.fits.le(26n, x, Nat.double(f), le_x, Q.fits.double(f, 25n, ff)))))))

def root.go.inv.hc(+p: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +r: U32, +x: Nat, +f: Nat, +rp: Nat,
  +hr: {r == Gr.U(rp) : U32}, +ed: Dg.Eq(Nat.double(rp), Q.times2(1n+p, b)), +hp: Li.Le(1n, rp), +e26: Dg.Eq(Nat.double(Q.times2(25n, b)), Q.times2(26n, b)),
  +bx: Li.Le(1n+x, Nat.add(Nat.double(f), Q.times2(1n+p, b))),
  +bf: Li.Le(Nat.add(f, Q.times2(1n+p, b)), Q.times2(25n, b)),
  +eu: {U32.add(O.Left(Gr.U(f), 1n), r) == Gr.U(Nat.add(Nat.double(f), rp)) : U32}) ->
  {U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)) == Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), rp)) : Bool}:
  %Equal.sym(U32, O.Left(Gr.U(x), 1n), Gr.U(Nat.double(x)), Nu.left(1n, x)) : {U32.is_ge(_, U32.add(O.Left(Gr.U(f), 1n), r)) == Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), rp)) : Bool}
  %Equal.sym(U32, U32.add(O.Left(Gr.U(f), 1n), r), Gr.U(Nat.add(Nat.double(f), rp)), eu) : {U32.is_ge(Gr.U(Nat.double(x)), _) == Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), rp)) : Bool}
  Nu.ge(Nat.double(x), Nat.add(Nat.double(f), rp),
    Nu.small(27n, Nat.double(x), {==}, Q.fits.double(x, 26n, fits.lt.pow(26n, x, b, hb,
      Li.le([x, Q.times2(26n, b), f, Q.times2(1n+p, b), Q.times2(25n, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{2n}}, Li.E.v{3n}}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.v{4n}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.v{4n}}, Li.Two{Li.E.d{Li.E.v{4n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (bx, (bf, (bf, (Li.eq.le(Li.Ev(Li.E.d{Li.E.v{4n}}, [x, Q.times2(26n, b), f, Q.times2(1n+p, b), Q.times2(25n, b)]), Li.Ev(Li.E.v{1n}, [x, Q.times2(26n, b), f, Q.times2(1n+p, b), Q.times2(25n, b)]), e26), Unit{})))), {==})))),
    Nu.small(26n, Nat.add(Nat.double(f), rp), {==}, fits.lt.pow(26n, Nat.add(Nat.double(f), rp), b, hb,
      Li.le([f, rp, Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.v{4n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{3n}}, Li.E.v{4n}}, Li.Two{Li.E.d{Li.E.v{1n}}, Li.E.v{3n}}, Li.Two{Li.E.k{1n}, Li.E.v{1n}}, Li.Two{Li.E.d{Li.E.v{4n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}}, Li.E.v{2n}, (bf, (bf, (Li.eq.le(Li.Ev(Li.E.d{Li.E.v{1n}}, [f, rp, Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), Li.Ev(Li.E.v{3n}, [f, rp, Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), ed), (hp, (Li.eq.le(Li.Ev(Li.E.d{Li.E.v{4n}}, [f, rp, Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), Li.Ev(Li.E.v{2n}, [f, rp, Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), e26), Unit{}))))), {==}))))

def root.go.inv(n: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +r: U32, +N: Nat, +x: Nat, +f: Nat,
  +ln: Li.Le(n, 25n), +hr: StepR(n, b, r),
  +eq: Dg.Eq(Nat.add(Nat.mul(f, f), Q.times2(n, x)), N),
  +bx: Li.Le(1n+x, Nat.add(Nat.double(f), Q.times2(n, b))),
  +bf: Li.Le(Nat.add(f, Q.times2(n, b)), Q.times2(25n, b))) ->
  Root.Res(n, r, x, f, N):
  match n:
    case 0n:
      root.go.inv.zero(r, N, x, f, eq,
        Li.le([x, f, b], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}}, Li.Two{Li.E.v{2n}, Li.E.k{1n}}], Li.E.v{0n}, Li.E.d{Li.E.v{1n}}, (bx, (Li.eq.le(Li.Ev(Li.E.v{2n}, [x, f, b]), Li.Ev(Li.E.k{1n}, [x, f, b]), Li.flip(Li.E.k{1n}, Li.E.v{2n}, [x, f, b], hb)), Unit{})), {==}),
        fits.lt.pow(25n, f, b, hb, Li.le([f, Q.times2(25n, b), b], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.Two{Li.E.k{1n}, Li.E.v{2n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (bf, (Li.eq.le(Li.Ev(Li.E.k{1n}, [f, Q.times2(25n, b), b]), Li.Ev(Li.E.v{2n}, [f, Q.times2(25n, b), b]), hb), Unit{})), {==})))
    case 1n++p:
      root.go.step(Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), p, b, hb, r, N, x, f, ln, hr, eq, bx, bf, {==},
        root.go.inv.hc(p, b, hb, r, x, f, Q.times2(p, b), hr, Q.times2.out(p, b), pow.pos(p, b, hb), Q.times2.out(25n, b), bx, bf, root.go.eu(p, b, r, f, hr)),
        +x1 => +f1 => eq1 => bx1 => bf1 =>
          root.go.inv(p, b, hb, U32.shrn(r, 1n), N, x1, f1, Li.le([p], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{25n}}], Li.E.v{0n}, Li.E.k{25n}, (ln, Unit{}), {==}), step.r.next(p, b, hb, r, ln, hr), eq1, bx1, bf1))

# Spec Float.isqrt correctness
# ----------------------------

def shl.put.nat(b: Bool, +n: Nat, +a: Nat) -> {Word.shl.put(n, b, N.from(n, a)) == N.from(n, Q.bit(b, a)) : Word(n)}:
  match b:
    case False{}:
      Equal.trans(Word(n), Word.shl.put(n, False{}, N.from(n, a)), Word.shl(n, N.from(n, a)), N.from(n, Nat.double(a)),
        Equal.sym(Word(n), Word.shl(n, N.from(n, a)), Word.shl.put(n, False{}, N.from(n, a)), Q.shl.put(n, N.from(n, a))),
        Q.shl.one(n, a))
    case True{}:
      %Equal.sym(Word(n), Word.shl.put(n, True{}, N.from(n, a)), Word.adc(n, N.from(n, a), N.from(n, a), False{}, True{}), Q.same.add(n, N.from(n, a), True{})) :
        {_ == Word.inc(n, N.from(n, Nat.double(a))) : Word(n)}
      %Equal.sym(Word(n), Word.adc(n, N.from(n, a), N.from(n, a), False{}, True{}), Word.inc(n, Word.adc(n, N.from(n, a), N.from(n, a), False{}, False{})), N.adc.inc(n, N.from(n, a), N.from(n, a))) :
        {_ == Word.inc(n, N.from(n, Nat.double(a))) : Word(n)}
      Equal.cong(Word(n), Word(n), w => Word.inc(n, w), Word.add(n, N.from(n, a), N.from(n, a)), N.from(n, Nat.double(a)),
        Equal.trans(Word(n), Word.add(n, N.from(n, a), N.from(n, a)), N.from(n, Nat.add(a, a)), N.from(n, Nat.double(a)),
          N.add(a, a, n), Equal.cong(Nat, Word(n), m => N.from(n, m), Nat.add(a, a), Nat.double(a), Equal.sym(Nat, Nat.double(a), Nat.add(a, a), Q.twice(a)))))

def bit.add(b: Bool, +a: Nat, +c: Nat) -> Dg.Eq(Q.bit(b, Nat.add(a, c)), Nat.add(Nat.double(a), Q.bit(b, c))):
  match b:
    case False{}:
      D.double.add(a, c)
    case True{}:
      %Equal.sym(Nat, Nat.double(Nat.add(a, c)), Nat.add(Nat.double(a), Nat.double(c)), D.double.add(a, c)) : Dg.Eq(1n+_, Nat.add(Nat.double(a), 1n+Nat.double(c)))
      Equal.sym(Nat, Nat.add(Nat.double(a), 1n+Nat.double(c)), 1n+Nat.add(Nat.double(a), Nat.double(c)), K.add.succ(Nat.double(a), Nat.double(c)))

def bit.le(b: Bool, +a: Nat, +c: Nat, +h: Li.Le(a, c)) -> Li.Le(Q.bit(b, a), 1n+Nat.double(c)):
  match b:
    case False{}:
      Li.le([a, c], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}, (h, (h, Unit{})), {==})
    case True{}:
      Li.le([a, c], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}, (h, (h, Unit{})), {==})

def Isqrt.Spec(k: Nat, +n: Nat, +x: Word(Nat.double(k))) -> Data:
  Sigma<&2, &2, Nat, r => Sigma<&2, &2, Nat, t =>
    K.P2({Fl.Float.isqrt(k, n, x) == (N.from(n, r), N.from(n, t)) : Word(n) & Word(n)},
      K.P2(Isqrt(N.to(Nat.double(k), x), r, t), Ne.Fits(k, r)))>>

def isqrt.step.ev(+n: Nat, +b0: Bool, +b1: Bool, +t: Nat) ->
  {Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))) == N.from(n, Q.bit(b0, Q.bit(b1, t))) : Word(n)}:
  %Equal.sym(Word(n), Word.shl.put(n, b1, N.from(n, t)), N.from(n, Q.bit(b1, t)), shl.put.nat(b1, n, t)) :
    {Word.shl.put(n, b0, _) == N.from(n, Q.bit(b0, Q.bit(b1, t))) : Word(n)}
  shl.put.nat(b0, n, Q.bit(b1, t))

def isqrt.step.ec(+n: Nat, +r: Nat) ->
  {Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))) == N.from(n, Q.bit(True{}, Nat.double(r))) : Word(n)}:
  %Equal.sym(Word(n), Word.shl(n, N.from(n, r)), N.from(n, Nat.double(r)), Q.shl.one(n, r)) :
    {Word.shl.put(n, True{}, _) == N.from(n, Q.bit(True{}, Nat.double(r))) : Word(n)}
  shl.put.nat(True{}, n, Nat.double(r))

def isqrt.step.ehi(+p: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +r: Nat, +t: Nat,
  +e0: Dg.Eq(Nat.add(Nat.mul(r, r), t), N.to(Nat.double(p), hi))) ->
  Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Q.bit(b0, Q.bit(b1, t))), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))):
  %e0 : Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Q.bit(b0, Q.bit(b1, t))), Q.bit(b0, Q.bit(b1, _)))
  %Equal.sym(Nat, Q.bit(b1, Nat.add(Nat.mul(r, r), t)), Nat.add(Nat.double(Nat.mul(r, r)), Q.bit(b1, t)), bit.add(b1, Nat.mul(r, r), t)) :
    Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Q.bit(b0, Q.bit(b1, t))), Q.bit(b0, _))
  Equal.sym(Nat, Q.bit(b0, Nat.add(Nat.double(Nat.mul(r, r)), Q.bit(b1, t))), Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Q.bit(b0, Q.bit(b1, t))), bit.add(b0, Nat.double(Nat.mul(r, r)), Q.bit(b1, t)))

def isqrt.step.t.eq2(+p: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +r: Nat, +v: Nat, +c: Nat, +t2: Nat,
  +ehi: Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), v), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))),
  +esub: Dg.Eq(Nat.add(c, t2), v), +hc: Dg.Eq(Q.bit(True{}, Nat.double(r)), c)) ->
  Dg.Eq(Nat.add(Nat.mul(Q.bit(True{}, r), Q.bit(True{}, r)), t2), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))):
  %Equal.sym(Nat, Nat.mul(Q.bit(True{}, r), Q.bit(True{}, r)), Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Q.bit(True{}, Nat.double(r))), sq.bit(True{}, r)) :
    Dg.Eq(Nat.add(_, t2), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))))
  %Equal.sym(Nat, Q.bit(True{}, Nat.double(r)), c, hc) :
    Dg.Eq(Nat.add(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), _), t2), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))))
  %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), c), t2), Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Nat.add(c, t2)), K.add.assoc(Nat.double(Nat.double(Nat.mul(r, r))), c, t2)) :
    Dg.Eq(_, Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))))
  %Equal.sym(Nat, Nat.add(c, t2), v, esub) : Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), _), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))))
  ehi

def isqrt.step.t.ep(+n: Nat, +b0: Bool, +b1: Bool, +r: Nat, +t: Nat, +v: Nat, +c: Nat,
  +ev: {Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))) == N.from(n, v) : Word(n)},
  +ec: {Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))) == N.from(n, c) : Word(n)},
  +wge: {Cmp.is_ge(Word.cmp(n, N.from(n, v), N.from(n, c))) == True{} : Bool},
  +le_cv: Li.Le(c, v)) ->
  {Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}:
  %Equal.sym(Word(n), Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))), N.from(n, v), ev) :
    {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), Word.sub(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r)))), _)} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}
  %Equal.sym(Word(n), Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))), N.from(n, c), ec) :
    {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, N.from(n, v), _)), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, N.from(n, v), _)), Word.sub(n, N.from(n, v), _), N.from(n, v))} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}
  %Equal.sym(Bool, Cmp.is_ge(Word.cmp(n, N.from(n, v), N.from(n, c))), True{}, wge) :
    {Tuple{Word.shl.put(n, _, N.from(n, r)), Bool.pick(Word(n), _, Word.sub(n, N.from(n, v), N.from(n, c)), N.from(n, v))} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}
  %Equal.sym(Word(n), Word.shl.put(n, True{}, N.from(n, r)), N.from(n, Q.bit(True{}, r)), shl.put.nat(True{}, n, r)) :
    {Tuple{_, Word.sub(n, N.from(n, v), N.from(n, c))} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}
  Equal.cong(Word(n), Word(n) & Word(n), w => (N.from(n, Q.bit(True{}, r)), w), Word.sub(n, N.from(n, v), N.from(n, c)), N.from(n, Nat.sub(v, c)), N.sub.le(v, c, n, le_cv))

def isqrt.step.f.ep(+n: Nat, +b0: Bool, +b1: Bool, +r: Nat, +t: Nat, +v: Nat, +c: Nat,
  +ev: {Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))) == N.from(n, v) : Word(n)},
  +ec: {Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))) == N.from(n, c) : Word(n)},
  +wge: {Cmp.is_ge(Word.cmp(n, N.from(n, v), N.from(n, c))) == False{} : Bool}) ->
  {Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, Q.bit(False{}, r)), N.from(n, v)) : Word(n) & Word(n)}:
  %Equal.sym(Word(n), Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))), N.from(n, v), ev) :
    {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), Word.sub(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r)))), _)} == (N.from(n, Q.bit(False{}, r)), N.from(n, v)) : Word(n) & Word(n)}
  %Equal.sym(Word(n), Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))), N.from(n, c), ec) :
    {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, N.from(n, v), _)), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, N.from(n, v), _)), Word.sub(n, N.from(n, v), _), N.from(n, v))} == (N.from(n, Q.bit(False{}, r)), N.from(n, v)) : Word(n) & Word(n)}
  %Equal.sym(Bool, Cmp.is_ge(Word.cmp(n, N.from(n, v), N.from(n, c))), False{}, wge) :
    {Tuple{Word.shl.put(n, _, N.from(n, r)), Bool.pick(Word(n), _, Word.sub(n, N.from(n, v), N.from(n, c)), N.from(n, v))} == (N.from(n, Q.bit(False{}, r)), N.from(n, v)) : Word(n) & Word(n)}
  Equal.cong(Word(n), Word(n) & Word(n), w => (w, N.from(n, v)), Word.shl.put(n, False{}, N.from(n, r)), N.from(n, Q.bit(False{}, r)), shl.put.nat(False{}, n, r))

def isqrt.step.t(+p: Nat, +n: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +r: Nat, +t: Nat, +v: Nat, +c: Nat,
  +fr: Ne.Fits(p, r), +ev: {Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))) == N.from(n, v) : Word(n)},
  +ec: {Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))) == N.from(n, c) : Word(n)},
  +ehi: Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), v), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))),
  +lv: Li.Le(v, 1n+Nat.double(1n+Nat.double(Nat.double(r)))),
  +hc: Dg.Eq(Q.bit(True{}, Nat.double(r)), c),
  +le_cv: Li.Le(c, v), +wge: {Cmp.is_ge(Word.cmp(n, N.from(n, v), N.from(n, c))) == True{} : Bool}) ->
  Sigma<&2, &2, Nat, r2 => Sigma<&2, &2, Nat, t2 =>
    K.P2({Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, r2), N.from(n, t2)) : Word(n) & Word(n)},
      K.P2(Isqrt(Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))), r2, t2), Ne.Fits(1n+p, r2)))>>:
  (Q.bit(True{}, r), (Nat.sub(v, c), (isqrt.step.t.ep(n, b0, b1, r, t, v, c, ev, ec, wge, le_cv),
    ((isqrt.step.t.eq2(p, b0, b1, hi, r, v, c, Nat.sub(v, c), ehi, K.le.sub(c, v, le_cv), hc),
      Li.le([Nat.sub(v, c), r, v], [Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.v{1n}}}}}}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.v{1n}}}}, Li.E.v{0n}}, Li.E.v{2n}}], Li.E.v{0n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}}}, (lv, (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.v{1n}}}}, Li.E.v{0n}}, [Nat.sub(v, c), r, v]), Li.Ev(Li.E.v{2n}, [Nat.sub(v, c), r, v]), (%Equal.sym(Nat, Q.bit(True{}, Nat.double(r)), c, hc) : Dg.Eq(Nat.add(_, Nat.sub(v, c)), v); K.le.sub(c, v, le_cv))), Unit{})), {==})),
     Q.fits.bit(True{}, r, p, fr)))))

def isqrt.step.f(+p: Nat, +n: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +r: Nat, +t: Nat, +v: Nat, +c: Nat,
  +fr: Ne.Fits(p, r), +ev: {Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))) == N.from(n, v) : Word(n)},
  +ec: {Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))) == N.from(n, c) : Word(n)},
  +ehi: Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), v), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))),
  +lt_vc: Li.Le(1n+v, Q.bit(True{}, Nat.double(r))),
  +wge: {Cmp.is_ge(Word.cmp(n, N.from(n, v), N.from(n, c))) == False{} : Bool}) ->
  Sigma<&2, &2, Nat, r2 => Sigma<&2, &2, Nat, t2 =>
    K.P2({Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, r2), N.from(n, t2)) : Word(n) & Word(n)},
      K.P2(Isqrt(Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))), r2, t2), Ne.Fits(1n+p, r2)))>>:
  (Q.bit(False{}, r), (v, (isqrt.step.f.ep(n, b0, b1, r, t, v, c, ev, ec, wge),
    (((%Equal.sym(Nat, Nat.mul(Q.bit(False{}, r), Q.bit(False{}, r)), Nat.double(Nat.double(Nat.mul(r, r))), sq.bit(False{}, r)) : Dg.Eq(Nat.add(_, v), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))); ehi),
      Li.le([v, r], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.d{Li.E.v{1n}}}}}], Li.E.v{0n}, Li.E.d{Li.E.d{Li.E.v{1n}}}, (lt_vc, Unit{}), {==})),
     Q.fits.bit(False{}, r, p, fr)))))

def isqrt.step.of(ge: Bool, +p: Nat, +n: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +r: Nat, +t: Nat,
  +e0: Dg.Eq(Nat.add(Nat.mul(r, r), t), N.to(Nat.double(p), hi)),
  +l0: Li.Le(t, Nat.double(r)),
  +fr: Ne.Fits(p, r),
  +ege: {Nat.is_ge(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r))) == ge : Bool},
  +wge: {Cmp.is_ge(Word.cmp(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), N.from(n, Q.bit(True{}, Nat.double(r))))) == ge : Bool}) ->
  Sigma<&2, &2, Nat, r2 => Sigma<&2, &2, Nat, t2 =>
    K.P2({Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, r2), N.from(n, t2)) : Word(n) & Word(n)},
      K.P2(Isqrt(Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))), r2, t2), Ne.Fits(1n+p, r2)))>>:
  match ge:
    case True{}:
      isqrt.step.t(p, n, b0, b1, hi, r, t, Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), fr,
        isqrt.step.ev(n, b0, b1, t), isqrt.step.ec(n, r), isqrt.step.ehi(p, b0, b1, hi, r, t, e0),
        bit.le(b0, Q.bit(b1, t), 1n+Nat.double(Nat.double(r)), bit.le(b1, t, Nat.double(r), l0)),
        {==}, ge.nat.yes(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), ege), wge)
    case False{}:
      isqrt.step.f(p, n, b0, b1, hi, r, t, Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), fr,
        isqrt.step.ev(n, b0, b1, t), isqrt.step.ec(n, r), isqrt.step.ehi(p, b0, b1, hi, r, t, e0),
        ge.nat.no(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), ege), wge)

def fits.more.le(+a: Nat, +b: Nat, +m: Nat, +l: Li.Le(a, b), h: Ne.Fits(a, m)) -> Ne.Fits(b, m):
  %K.le.sub(a, b, l) : Ne.Fits(_, m)
  N.fits.more(a, Nat.sub(b, a), m, h)

def isqrt.step.eto(+p: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p))) ->
  Dg.Eq(N.to(2n+Nat.double(p), WCon{b0, WCon{b1, hi}}), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))):
  %Equal.sym(Nat, N.to(2n+Nat.double(p), WCon{b0, WCon{b1, hi}}), Q.bit(b0, N.to(1n+Nat.double(p), WCon{b1, hi})), Q.to.bit(1n+Nat.double(p), b0, WCon{b1, hi})) :
    Dg.Eq(_, Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))))
  Equal.cong(Nat, Nat, z => Q.bit(b0, z), N.to(1n+Nat.double(p), WCon{b1, hi}), Q.bit(b1, N.to(Nat.double(p), hi)), Q.to.bit(Nat.double(p), b1, hi))

def isqrt.step.go2(+p: Nat, +n: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +l: Li.Le(3n+p, n),
  +r: Nat, +t: Nat, +eqw: {Fl.Float.isqrt(p, n, hi) == (N.from(n, r), N.from(n, t)) : Word(n) & Word(n)},
  +e0: Dg.Eq(Nat.add(Nat.mul(r, r), t), N.to(Nat.double(p), hi)), +l0: Li.Le(t, Nat.double(r)), +fr: Ne.Fits(p, r)) ->
  Isqrt.Spec(1n+p, n, WCon{b0, WCon{b1, hi}}):
  %Equal.sym(Word(n) & Word(n), Fl.Float.isqrt(p, n, hi), (N.from(n, r), N.from(n, t)), eqw) :
    Sigma<&2, &2, Nat, r2 => Sigma<&2, &2, Nat, t2 => K.P2({Fl.Float.isqrt.step(n, b0, b1, _) == (N.from(n, r2), N.from(n, t2)) : Word(n) & Word(n)}, K.P2(Isqrt(N.to(2n+Nat.double(p), WCon{b0, WCon{b1, hi}}), r2, t2), Ne.Fits(1n+p, r2)))>>
  %Equal.sym(Nat, N.to(2n+Nat.double(p), WCon{b0, WCon{b1, hi}}), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))), isqrt.step.eto(p, b0, b1, hi)) :
    Sigma<&2, &2, Nat, r2 => Sigma<&2, &2, Nat, t2 => K.P2({Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, r2), N.from(n, t2)) : Word(n) & Word(n)}, K.P2(Isqrt(_, r2, t2), Ne.Fits(1n+p, r2)))>>
  isqrt.step.of(Nat.is_ge(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r))), p, n, b0, b1, hi, r, t, e0, l0, fr, {==},
    Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), N.from(n, Q.bit(True{}, Nat.double(r)))),
      Nat.cmp(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r))),
      Q.cmp(n, Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)),
        fits.more.le(3n+p, n, Q.bit(b0, Q.bit(b1, t)), l, Q.fits.bit(b0, Q.bit(b1, t), 2n+p, Q.fits.bit(b1, t, 1n+p, N.fits.le(1n+p, t, Nat.double(r), l0, Q.fits.double(r, p, fr))))),
        fits.more.le(2n+p, n, Q.bit(True{}, Nat.double(r)), Li.le([p, n], [Li.Two{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}, (l, Unit{}), {==}), Q.fits.bit(True{}, Nat.double(r), 1n+p, Q.fits.double(r, p, fr))))))

def isqrt.step.go(+p: Nat, +n: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +l: Li.Le(3n+p, n), ih: Isqrt.Spec(p, n, hi)) ->
  Isqrt.Spec(1n+p, n, WCon{b0, WCon{b1, hi}}):
  (+r, ih1) = ih
  (+t, ih2) = ih1
  (+eqw, ih3) = ih2
  (isq, fr) = ih3
  (+e0, l0) = isq
  isqrt.step.go2(p, n, b0, b1, hi, l, r, t, eqw, e0, l0, fr)

def isqrt.spec(k: Nat, +n: Nat, x: Word(Nat.double(k)), +l: Li.Le(2n+k, n)) -> Isqrt.Spec(k, n, x):
  match k x:
    case 0n WNil{}:
      (0n, (0n, ({==}, (({==}, {==}), {==}))))
    case 1n++p WCon{+b0, WCon{+b1, +hi}}:
      isqrt.step.go(p, n, b0, b1, hi, l, isqrt.spec(p, n, hi, Li.le([p, n], [Li.Two{Li.E.a{Li.E.k{3n}, Li.E.v{0n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.v{1n}, (l, Unit{}), {==})))

# Isqrt bounds, scaling, and digit matching
# -----------------------------------------

def lt.of.sq.lt.aux(c: Bool, +a: Nat, +b: Nat, h: Li.Le(1n+Nat.mul(a, a), Nat.mul(b, b)), e: {Nat.is_lt(a, b) == c : Bool}) -> Li.Le(1n+a, b):
  match c:
    case True{}:
      K.lt.le(a, b, e)
    case False{}:
      +le = K.lt.not(a, b, e)
      +sq = mul.mono(b, a, b, a, le, le)
      K.ff(Li.Le(1n+a, b), Li.le([Nat.mul(a, a), Nat.mul(b, b)], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.k{0n}, (h, (sq, Unit{})), {==}))

def lt.of.sq.lt(+a: Nat, +b: Nat, h: Li.Le(1n+Nat.mul(a, a), Nat.mul(b, b))) -> Li.Le(1n+a, b):
  lt.of.sq.lt.aux(Nat.is_lt(a, b), a, b, h, {==})

def le.of.sq.le.aux(c: Bool, +a: Nat, +b: Nat, h: Li.Le(Nat.mul(a, a), Nat.mul(b, b)), e: {Nat.is_lt(b, a) == c : Bool}) -> Li.Le(a, b):
  match c:
    case False{}:
      K.lt.not(b, a, e)
    case True{}:
      +lt = K.lt.le(b, a, e)
      +sq = mul.mono(1n+b, a, 1n+b, a, lt, lt)
      +es = sq.succ(b)
      K.ff(Li.Le(a, b), Li.le([Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.d{Li.E.v{3n}}}}, Li.E.v{2n}}], Li.E.k{1n}, Li.E.k{0n}, (h, (sq, (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.d{Li.E.v{3n}}}}, [Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b]), Li.Ev(Li.E.v{2n}, [Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b]), Li.flip(Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.d{Li.E.v{3n}}}}, [Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b], es)), Unit{}))), {==}))

def le.of.sq.le(+a: Nat, +b: Nat, h: Li.Le(Nat.mul(a, a), Nat.mul(b, b))) -> Li.Le(a, b):
  le.of.sq.le.aux(Nat.is_lt(b, a), a, b, h, {==})

def isqrt.between(+N: Nat, +r: Nat, +t: Nat, +a: Nat, +b: Nat, h: Isqrt(N, r, t), lo: Li.Le(Nat.mul(a, a), N), hi: Li.Le(1n+N, Nat.mul(b, b))) ->
  K.P2(Li.Le(a, r), Li.Le(1n+r, b)):
  (+eq, le) = h
  +es = sq.succ(r)
  +h1 = lt.of.sq.lt(a, 1n+r,
    Li.le([Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r], [Li.Two{Li.E.v{0n}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}, Li.Two{Li.E.v{4n}, Li.E.d{Li.E.v{5n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{3n}, Li.E.d{Li.E.v{5n}}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (lo, (Li.eq.le(Li.Ev(Li.E.v{2n}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.Ev(Li.E.a{Li.E.v{3n}, Li.E.v{4n}}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.flip(Li.E.a{Li.E.v{3n}, Li.E.v{4n}}, Li.E.v{2n}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r], eq)), (le, (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{3n}, Li.E.d{Li.E.v{5n}}}}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.Ev(Li.E.v{1n}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.flip(Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{3n}, Li.E.d{Li.E.v{5n}}}}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r], es)), Unit{})))), {==}))
  +h2 = lt.of.sq.lt(r, b,
    Li.le([Nat.mul(r, r), Nat.mul(b, b), t, N], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{3n}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, [Nat.mul(r, r), Nat.mul(b, b), t, N]), Li.Ev(Li.E.v{3n}, [Nat.mul(r, r), Nat.mul(b, b), t, N]), eq), (hi, Unit{})), {==}))
  (h1, h2)

def halved.between.aux(c: Bool, +k: Nat, +a: Nat, +m: Nat, hi: Li.Le(1n+m, Q.times2(k, 1n+a)), e: {Nat.is_lt(a, Q.halved(k, m)) == c : Bool}) -> Li.Le(Q.halved(k, m), a):
  match c:
    case False{}:
      K.lt.not(a, Q.halved(k, m), e)
    case True{}:
      +lt = K.lt.le(a, Q.halved(k, m), e)
      +t1 = D.times2.le(k, 1n+a, Q.halved(k, m), lt)
      +t2 = Ro.back.le(k, m)
      K.ff(Li.Le(Q.halved(k, m), a), Li.le([m, Q.times2(k, 1n+a), Q.times2(k, Q.halved(k, m))], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.Two{Li.E.v{1n}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.v{0n}}], Li.E.k{1n}, Li.E.k{0n}, (hi, (t1, (t2, Unit{}))), {==}))

def halved.between(+k: Nat, +a: Nat, +m: Nat, lo: Li.Le(Q.times2(k, a), m), hi: Li.Le(1n+m, Q.times2(k, 1n+a))) -> Dg.Eq(Q.halved(k, m), a):
  +lb = {(%Dg.halved.times2(k, a) : Li.Le(_, Q.halved(k, m)); Dg.halved.mono(k, Q.times2(k, a), m, lo)) : Li.Le(a, Q.halved(k, m))}
  +ub = halved.between.aux(Nat.is_lt(a, Q.halved(k, m)), k, a, m, hi, {==})
  Li.le.eq(Q.halved(k, m), a, ub, lb)

def times2.succ(k: Nat, +a: Nat) -> Li.Le(1n+Q.times2(k, a), Q.times2(k, 1n+a)):
  match k:
    case 0n:
      K.le.refl(1n+a)
    case 1n++p:
      K.le.trans(1n+Q.times2(p, Nat.double(a)), Q.times2(p, 1n+Nat.double(a)), Q.times2(p, 2n+Nat.double(a)),
        times2.succ(p, Nat.double(a)),
        D.times2.le(p, 1n+Nat.double(a), 2n+Nat.double(a), K.le.succ(1n+Nat.double(a), 1n+Nat.double(a), K.le.refl(1n+Nat.double(a)))))

def one.sq(+b: Nat, hb: Dg.Eq(1n, b)) -> Dg.Eq(Nat.mul(b, b), b):
  %hb : Dg.Eq(Nat.mul(_, _), _)
  {==}

def one.dbl(+b: Nat, hb: Dg.Eq(1n, b)) -> Dg.Eq(1n+b, Nat.double(b)):
  %hb : Dg.Eq(1n+_, Nat.double(_))
  {==}

def pow2.le(p: Bool, +g0: Nat) -> Li.Le(g0, Q.times2(Fi.One(p), g0)):
  match p:
    case False{}:
      K.le.refl(g0)
    case True{}:
      Li.le([g0], [], Li.E.v{0n}, Li.E.d{Li.E.v{0n}}, Unit{}, {==})

def pow2.fits(p: Bool, +k: Nat, +g0: Nat, h: Ne.Fits(k, g0)) -> Ne.Fits(1n+k, Q.times2(Fi.One(p), g0)):
  match p:
    case False{}:
      %(Li.eq([k], [], Li.E.a{Li.E.v{0n}, Li.E.k{1n}}, Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Unit{}, {==}, {==})) : Ne.Fits(_, g0)
      N.fits.more(k, 1n, g0, h)
    case True{}:
      Q.fits.double(g0, k, h)

def isqrt.top.lo(+m: Nat, +p: Bool, +g0: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +tg0: Dg.Top(m, g0)) ->
  Li.Le(Nat.mul(Q.times2(1n+m, b), Q.times2(1n+m, b)), Q.times2(2n+m, Q.times2(Fi.One(p), g0))):
  %Equal.sym(Nat, Nat.mul(Q.times2(1n+m, b), Q.times2(1n+m, b)), Q.times2(Nat.double(1n+m), b),
    Equal.trans(Nat, Nat.mul(Q.times2(1n+m, b), Q.times2(1n+m, b)), Q.times2(Nat.double(1n+m), Nat.mul(b, b)), Q.times2(Nat.double(1n+m), b),
      sq.times2(1n+m, b), Equal.cong(Nat, Nat, z => Q.times2(Nat.double(1n+m), z), Nat.mul(b, b), b, one.sq(b, hb)))) :
    Li.Le(_, Q.times2(2n+m, Q.times2(Fi.One(p), g0)))
  %Equal.sym(Nat, Q.times2(Nat.double(1n+m), b), Q.times2(2n+m, Q.times2(m, b)),
    Equal.trans(Nat, Q.times2(Nat.double(1n+m), b), Q.times2(Nat.add(m, 2n+m), b), Q.times2(2n+m, Q.times2(m, b)),
      Equal.cong(Nat, Nat, j => Q.times2(j, b), Nat.double(1n+m), Nat.add(m, 2n+m), Li.eq([m], [], Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, Unit{}, {==}, {==})),
      Dg.times2.add(m, 2n+m, b))) :
    Li.Le(_, Q.times2(2n+m, Q.times2(Fi.One(p), g0)))
  D.times2.le(2n+m, Q.times2(m, b), Q.times2(Fi.One(p), g0),
    K.le.trans(Q.times2(m, b), g0, Q.times2(Fi.One(p), g0),
      (%Equal.trans(Nat, Q.halved(m, g0), 1n, b, tg0, hb) : Li.Le(Q.times2(m, _), g0); Ro.back.le(m, g0)),
      pow2.le(p, g0)))

def isqrt.top.hi(+m: Nat, +p: Bool, +g0: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +tg0: Dg.Top(m, g0)) ->
  Li.Le(1n+Q.times2(2n+m, Q.times2(Fi.One(p), g0)), Nat.mul(Q.times2(2n+m, b), Q.times2(2n+m, b))):
  %Equal.sym(Nat, Nat.mul(Q.times2(2n+m, b), Q.times2(2n+m, b)), Q.times2(Nat.double(2n+m), b),
    Equal.trans(Nat, Nat.mul(Q.times2(2n+m, b), Q.times2(2n+m, b)), Q.times2(Nat.double(2n+m), Nat.mul(b, b)), Q.times2(Nat.double(2n+m), b),
      sq.times2(2n+m, b), Equal.cong(Nat, Nat, z => Q.times2(Nat.double(2n+m), z), Nat.mul(b, b), b, one.sq(b, hb)))) :
    Li.Le(1n+Q.times2(2n+m, Q.times2(Fi.One(p), g0)), _)
  %Equal.sym(Nat, Q.times2(Nat.double(2n+m), b), Q.times2(2n+m, Q.times2(2n+m, b)),
    Equal.trans(Nat, Q.times2(Nat.double(2n+m), b), Q.times2(Nat.add(2n+m, 2n+m), b), Q.times2(2n+m, Q.times2(2n+m, b)),
      Equal.cong(Nat, Nat, j => Q.times2(j, b), Nat.double(2n+m), Nat.add(2n+m, 2n+m), Li.eq([m], [], Li.E.d{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, Li.E.a{Li.E.a{Li.E.k{2n}, Li.E.v{0n}}, Li.E.a{Li.E.k{2n}, Li.E.v{0n}}}, Unit{}, {==}, {==})),
      Dg.times2.add(2n+m, 2n+m, b))) :
    Li.Le(1n+Q.times2(2n+m, Q.times2(Fi.One(p), g0)), _)
  K.le.trans(1n+Q.times2(2n+m, Q.times2(Fi.One(p), g0)), Q.times2(2n+m, 1n+Q.times2(Fi.One(p), g0)), Q.times2(2n+m, Q.times2(2n+m, b)),
    times2.succ(2n+m, Q.times2(Fi.One(p), g0)),
    D.times2.le(2n+m, 1n+Q.times2(Fi.One(p), g0), Q.times2(2n+m, b),
      fits.pow.le(2n+m, Q.times2(Fi.One(p), g0), b, hb, pow2.fits(p, 1n+m, g0, Dg.fits.of(m, g0, tg0)))))

def isqrt.top.fin(+m: Nat, +f2: Nat, +b: Nat, +hb: Dg.Eq(1n, b), ib: K.P2(Li.Le(Q.times2(1n+m, b), f2), Li.Le(1n+f2, Q.times2(2n+m, b)))) ->
  Dg.Top(1n+m, f2):
  (l1, l2) = ib
  Equal.trans(Nat, Q.halved(1n+m, f2), b, 1n,
    halved.between(1n+m, b, f2, l1,
      (%Equal.sym(Nat, Q.times2(1n+m, 1n+b), Q.times2(2n+m, b), Equal.cong(Nat, Nat, z => Q.times2(1n+m, z), 1n+b, Nat.double(b), one.dbl(b, hb))) : Li.Le(1n+f2, _); l2)),
    Equal.sym(Nat, 1n, b, hb))

def isqrt.top.gen(+m: Nat, +p: Bool, +g0: Nat, +f2: Nat, +x2: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +tg0: Dg.Top(m, g0),
  +isq: Isqrt(Q.times2(2n+m, Q.times2(Fi.One(p), g0)), f2, x2)) -> Dg.Top(1n+m, f2):
  isqrt.top.fin(m, f2, b, hb,
    isqrt.between(Q.times2(2n+m, Q.times2(Fi.One(p), g0)), f2, x2, Q.times2(1n+m, b), Q.times2(2n+m, b), isq,
      isqrt.top.lo(m, p, g0, b, hb, tg0), isqrt.top.hi(m, p, g0, b, hb, tg0)))

def isqrt.top24(+p: Bool, +g0: Nat, +f2: Nat, +x2: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +tg0: Dg.Top(23n, g0),
  +isq: Isqrt(Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2)) -> Dg.Top(24n, f2):
  isqrt.top.gen(23n, p, g0, f2, x2, b, hb, tg0, isq)

def isqrt.scale.lo(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +ef: Dg.Eq(Nat.add(Nat.mul(f, f), x), N)) ->
  Li.Le(Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), N)):
  %Equal.sym(Nat, Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), Nat.mul(f, f)), sq.times2(s, f)) : Li.Le(_, Q.times2(Nat.double(s), N))
  D.times2.le(Nat.double(s), Nat.mul(f, f), N, Li.le([Nat.mul(f, f), N, x], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, [Nat.mul(f, f), N, x]), Li.Ev(Li.E.v{1n}, [Nat.mul(f, f), N, x]), ef), Unit{}), {==}))

def isqrt.scale.hi(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +ef: Dg.Eq(Nat.add(Nat.mul(f, f), x), N), +lf: Li.Le(x, Nat.double(f))) ->
  Li.Le(1n+Q.times2(Nat.double(s), N), Nat.mul(Q.times2(s, 1n+f), Q.times2(s, 1n+f))):
  %Equal.sym(Nat, Nat.mul(Q.times2(s, 1n+f), Q.times2(s, 1n+f)), Q.times2(Nat.double(s), Nat.mul(1n+f, 1n+f)), sq.times2(s, 1n+f)) : Li.Le(1n+Q.times2(Nat.double(s), N), _)
  K.le.trans(1n+Q.times2(Nat.double(s), N), Q.times2(Nat.double(s), 1n+N), Q.times2(Nat.double(s), Nat.mul(1n+f, 1n+f)),
    times2.succ(Nat.double(s), N),
    D.times2.le(Nat.double(s), 1n+N, Nat.mul(1n+f, 1n+f),
      Li.le([N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.Two{Li.E.v{3n}, Li.E.d{Li.E.v{4n}}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.d{Li.E.v{4n}}}}, Li.E.v{1n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.v{0n}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.Ev(Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.flip(Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Li.E.v{0n}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f], ef)), (lf, (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.d{Li.E.v{4n}}}}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.Ev(Li.E.v{1n}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.flip(Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{2n}, Li.E.d{Li.E.v{4n}}}}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f], sq.succ(f))), Unit{}))), {==})))

def isqrt.scale.bounds(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat, +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(s), N), r, t)) ->
  K.P2(Li.Le(Q.times2(s, f), r), Li.Le(1n+r, Q.times2(s, 1n+f))):
  (+ef, lf) = hf
  isqrt.between(Q.times2(Nat.double(s), N), r, t, Q.times2(s, f), Q.times2(s, 1n+f), hr,
    isqrt.scale.lo(s, N, f, x, ef), isqrt.scale.hi(s, N, f, x, ef, lf))

def isqrt.scale.halved(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat, +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(s), N), r, t)) ->
  Dg.Eq(Q.halved(s, r), f):
  +sb = isqrt.scale.bounds(s, N, f, x, r, t, hf, hr)
  halved.between(s, f, r,
    K.p2.fst(Li.Le(Q.times2(s, f), r), Li.Le(1n+r, Q.times2(s, 1n+f)), sb),
    K.p2.snd(Li.Le(Q.times2(s, f), r), Li.Le(1n+r, Q.times2(s, 1n+f)), sb))

def lost.step(k: Nat, +g: Nat) -> {Bool.or(Dg.Lost(k, g), Q.odd(Q.halved(k, g))) == Dg.Lost(1n+k, g) : Bool}:
  match k:
    case 0n:
      Equal.sym(Bool, Bool.or(Q.odd(g), False{}), Q.odd(g), K.or.f(Q.odd(g)))
    case 1n++p:
      %Equal.sym(Bool, Bool.or(Bool.or(Q.odd(g), Dg.Lost(p, Q.half(g))), Q.odd(Q.halved(p, Q.half(g)))),
        Bool.or(Q.odd(g), Bool.or(Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g))))),
        Dg.or.assoc(Q.odd(g), Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g))))) : {_ == Dg.Lost(2n+p, g) : Bool}
      Equal.cong(Bool, Bool, x => Bool.or(Q.odd(g), x), Bool.or(Dg.Lost(p, Q.half(g)), Q.odd(Q.halved(p, Q.half(g)))), Dg.Lost(1n+p, Q.half(g)), lost.step(p, Q.half(g)))

def lost.jam(+k: Nat, +b: Bool, +r: Nat) -> {Dg.Lost(1n+k, Dg.Jam(b, r)) == Bool.or(b, Dg.Lost(1n+k, r)) : Bool}:
  %Equal.sym(Bool, Q.odd(Dg.Jam(b, r)), Bool.or(b, Q.odd(r)), Dg.jam.odd(b, r)) : {Bool.or(_, Dg.Lost(k, Q.half(Dg.Jam(b, r)))) == Bool.or(b, Bool.or(Q.odd(r), Dg.Lost(k, Q.half(r)))) : Bool}
  %Equal.sym(Nat, Q.half(Dg.Jam(b, r)), Q.half(r), Dg.half.jam(b, r)) : {Bool.or(Bool.or(b, Q.odd(r)), Dg.Lost(k, _)) == Bool.or(b, Bool.or(Q.odd(r), Dg.Lost(k, Q.half(r)))) : Bool}
  Dg.or.assoc(b, Q.odd(r), Dg.Lost(k, Q.half(r)))

def lose.odd(k: Nat, +m: Nat) -> {Q.odd(Dg.Lose(k, m)) == Dg.Lost(1n+k, m) : Bool}:
  match k:
    case 0n:
      Equal.sym(Bool, Bool.or(Q.odd(m), False{}), Q.odd(m), K.or.f(Q.odd(m)))
    case 1n++p:
      %Equal.sym(Nat, Dg.Lose(1n+p, m), Dg.Jam(Dg.Lost(1n+p, m), Q.halved(1n+p, m)), Dg.lose.is(p, m)) : {Q.odd(_) == Dg.Lost(2n+p, m) : Bool}
      %Equal.sym(Bool, Q.odd(Dg.Jam(Dg.Lost(1n+p, m), Q.halved(1n+p, m))), Bool.or(Dg.Lost(1n+p, m), Q.odd(Q.halved(1n+p, m))), Dg.jam.odd(Dg.Lost(1n+p, m), Q.halved(1n+p, m))) : {_ == Dg.Lost(2n+p, m) : Bool}
      lost.step(1n+p, m)

def odd.lose.jam(+sp: Nat, +b: Bool, +r: Nat) -> {Q.odd(Dg.Lose(sp, Dg.Jam(b, r))) == Bool.or(b, Dg.Lost(1n+sp, r)) : Bool}:
  Equal.trans(Bool, Q.odd(Dg.Lose(sp, Dg.Jam(b, r))), Dg.Lost(1n+sp, Dg.Jam(b, r)), Bool.or(b, Dg.Lost(1n+sp, r)),
    lose.odd(sp, Dg.Jam(b, r)), lost.jam(sp, b, r))

def half.lose.jam(+sp: Nat, +b: Bool, +r: Nat) -> Dg.Eq(Q.half(Dg.Lose(sp, Dg.Jam(b, r))), Q.halved(1n+sp, r)):
  %Equal.sym(Nat, Q.halved(1n, Dg.Lose(sp, Dg.Jam(b, r))), Q.halved(1n+sp, Dg.Jam(b, r)), Dg.halved.lose(0n, sp, Dg.Jam(b, r))) : Dg.Eq(_, Q.halved(1n+sp, r))
  Equal.cong(Nat, Nat, z => Q.halved(sp, z), Q.half(Dg.Jam(b, r)), Q.half(r), Dg.half.jam(b, r))

def lost.times2(+s: Nat, +f: Nat) -> {Dg.Lost(s, Q.times2(s, f)) == False{} : Bool}:
  +e1 = Ro.lost(s, Q.times2(s, f))
  +e2 = {(%Dg.halved.times2(s, f) : {Nat.is_eq(Q.times2(s, _), Q.times2(s, f)) == Bool.not(Dg.Lost(s, Q.times2(s, f))) : Bool}; e1) :
    {Nat.is_eq(Q.times2(s, f), Q.times2(s, f)) == Bool.not(Dg.Lost(s, Q.times2(s, f))) : Bool}}
  K.not.t(Dg.Lost(s, Q.times2(s, f)), Equal.sym(Bool, True{}, Bool.not(Dg.Lost(s, Q.times2(s, f))), Equal.trans(Bool, True{}, Nat.is_eq(Q.times2(s, f), Q.times2(s, f)), Bool.not(Dg.Lost(s, Q.times2(s, f))), Equal.sym(Bool, Nat.is_eq(Q.times2(s, f), Q.times2(s, f)), True{}, K.eq.refl(Q.times2(s, f))), e2)))

def add.cancel.l(c: Nat, +a: Nat, +b: Nat, h: Dg.Eq(Nat.add(c, a), Nat.add(c, b))) -> Dg.Eq(a, b):
  match c:
    case 0n:
      h
    case 1n+p:
      add.cancel.l(p, a, b, K.succ.inj(Nat.add(p, a), Nat.add(p, b), h))

def times2.inj(+k: Nat, +a: Nat, +b: Nat, h: Dg.Eq(Q.times2(k, a), Q.times2(k, b))) -> Dg.Eq(a, b):
  %Dg.halved.times2(k, a) : Dg.Eq(_, b)
  %Dg.halved.times2(k, b) : Dg.Eq(Q.halved(k, Q.times2(k, a)), _)
  Equal.cong(Nat, Nat, z => Q.halved(k, z), Q.times2(k, a), Q.times2(k, b), h)

def odd.match.nz.tf(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat,
  +ef: Dg.Eq(Nat.add(Nat.mul(f, f), x), N), +er: Dg.Eq(Nat.add(Nat.mul(r, r), t), Q.times2(Nat.double(s), N)),
  +hq: Dg.Eq(Q.halved(s, r), f), +nz: {Nat.is_eq(x, 0n) == False{} : Bool},
  +ebt: {Nat.is_eq(t, 0n) == True{} : Bool}, +ebl: {Dg.Lost(s, r) == False{} : Bool}) ->
  {False{} == True{} : Bool}:
  K.ft({False{} == True{} : Bool},
    (%Equal.sym(Nat, 0n, x,
      add.cancel.l(Nat.mul(f, f), 0n, x,
        Equal.trans(Nat, Nat.add(Nat.mul(f, f), 0n), Nat.mul(f, f), Nat.add(Nat.mul(f, f), x),
          K.add.zero(Nat.mul(f, f)),
          times2.inj(Nat.double(s), Nat.mul(f, f), Nat.add(Nat.mul(f, f), x),
            Equal.trans(Nat, Q.times2(Nat.double(s), Nat.mul(f, f)), Q.times2(Nat.double(s), N), Q.times2(Nat.double(s), Nat.add(Nat.mul(f, f), x)),
              Equal.trans(Nat, Q.times2(Nat.double(s), Nat.mul(f, f)), Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), N),
                Equal.sym(Nat, Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), Nat.mul(f, f)), sq.times2(s, f)),
                Equal.trans(Nat, Nat.mul(Q.times2(s, f), Q.times2(s, f)), Nat.mul(r, r), Q.times2(Nat.double(s), N),
                  Equal.cong(Nat, Nat, z => Nat.mul(z, z), Q.times2(s, f), r,
                    Equal.trans(Nat, Q.times2(s, f), Q.times2(s, Q.halved(s, r)), r,
                      Equal.cong(Nat, Nat, z => Q.times2(s, z), f, Q.halved(s, r), Equal.sym(Nat, Q.halved(s, r), f, hq)),
                      K.eq.nat(Q.times2(s, Q.halved(s, r)), r, (%ebl : {Nat.is_eq(Q.times2(s, Q.halved(s, r)), r) == Bool.not(_) : Bool}; Ro.lost(s, r))))),
                  Equal.trans(Nat, Nat.mul(r, r), Nat.add(Nat.mul(r, r), 0n), Q.times2(Nat.double(s), N),
                    Equal.sym(Nat, Nat.add(Nat.mul(r, r), 0n), Nat.mul(r, r), K.add.zero(Nat.mul(r, r))),
                    (%K.eq.nat(t, 0n, ebt) : Dg.Eq(Nat.add(Nat.mul(r, r), _), Q.times2(Nat.double(s), N)); er)))),
              Equal.cong(Nat, Nat, z => Q.times2(Nat.double(s), z), N, Nat.add(Nat.mul(f, f), x), Equal.sym(Nat, Nat.add(Nat.mul(f, f), x), N, ef))))))) :
      {Nat.is_eq(_, 0n) == False{} : Bool}; nz : {True{} == False{} : Bool}))

def odd.match.nz(bt: Bool, bl: Bool, +s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat,
  +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(s), N), r, t), +hq: Dg.Eq(Q.halved(s, r), f),
  +nz: {Nat.is_eq(x, 0n) == False{} : Bool}, +ebt: {Nat.is_eq(t, 0n) == bt : Bool}, +ebl: {Dg.Lost(s, r) == bl : Bool}) ->
  {Bool.or(Bool.not(bt), bl) == True{} : Bool}:
  match bt bl:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      (+ef, _) = hf
      (+er, _) = hr
      odd.match.nz.tf(s, N, f, x, r, t, ef, er, hq, nz, ebt, ebl)

def odd.match.t.fin(+s: Nat, +f: Nat, +r: Nat, +t: Nat,
  +eNN: Dg.Eq(Nat.add(Nat.mul(r, r), t), Nat.mul(Q.times2(s, f), Q.times2(s, f))),
  +req: Dg.Eq(r, Q.times2(s, f))) ->
  {Bool.or(Bool.not(Nat.is_eq(t, 0n)), Dg.Lost(s, r)) == False{} : Bool}:
  %Equal.sym(Nat, t, 0n,
    add.cancel.l(Nat.mul(Q.times2(s, f), Q.times2(s, f)), t, 0n,
      Equal.trans(Nat, Nat.add(Nat.mul(Q.times2(s, f), Q.times2(s, f)), t), Nat.mul(Q.times2(s, f), Q.times2(s, f)), Nat.add(Nat.mul(Q.times2(s, f), Q.times2(s, f)), 0n),
        (%req : Dg.Eq(Nat.add(Nat.mul(_, _), t), Nat.mul(Q.times2(s, f), Q.times2(s, f))); eNN),
        Equal.sym(Nat, Nat.add(Nat.mul(Q.times2(s, f), Q.times2(s, f)), 0n), Nat.mul(Q.times2(s, f), Q.times2(s, f)), K.add.zero(Nat.mul(Q.times2(s, f), Q.times2(s, f))))))) :
    {Bool.or(Bool.not(Nat.is_eq(_, 0n)), Dg.Lost(s, r)) == False{} : Bool}
  %Equal.sym(Nat, r, Q.times2(s, f), req) : {Dg.Lost(s, _) == False{} : Bool}
  lost.times2(s, f)

def odd.match.t(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat,
  +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(s), N), r, t),
  +eNN: Dg.Eq(Nat.add(Nat.mul(r, r), t), Nat.mul(Q.times2(s, f), Q.times2(s, f)))) ->
  {Bool.or(Bool.not(Nat.is_eq(t, 0n)), Dg.Lost(s, r)) == False{} : Bool}:
  odd.match.t.fin(s, f, r, t, eNN,
    Li.le.eq(r, Q.times2(s, f),
      le.of.sq.le(r, Q.times2(s, f), Li.le([Nat.mul(r, r), Nat.mul(Q.times2(s, f), Q.times2(s, f)), t], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{1n}}], Li.E.v{0n}, Li.E.v{1n}, (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, [Nat.mul(r, r), Nat.mul(Q.times2(s, f), Q.times2(s, f)), t]), Li.Ev(Li.E.v{1n}, [Nat.mul(r, r), Nat.mul(Q.times2(s, f), Q.times2(s, f)), t]), eNN), Unit{}), {==})),
      K.p2.fst(Li.Le(Q.times2(s, f), r), Li.Le(1n+r, Q.times2(s, 1n+f)), isqrt.scale.bounds(s, N, f, x, r, t, hf, hr))))

def odd.match.of(zx: Bool, +s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat,
  +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(s), N), r, t), +hq: Dg.Eq(Q.halved(s, r), f),
  +ezx: {Nat.is_eq(x, 0n) == zx : Bool}) -> {Bool.or(Bool.not(Nat.is_eq(t, 0n)), Dg.Lost(s, r)) == Bool.not(zx) : Bool}:
  match zx:
    case True{}:
      (+ef, _) = hf
      (+er, _) = hr
      odd.match.t(s, N, f, x, r, t, hf, hr,
        Equal.trans(Nat, Nat.add(Nat.mul(r, r), t), Q.times2(Nat.double(s), N), Nat.mul(Q.times2(s, f), Q.times2(s, f)),
          er, Equal.trans(Nat, Q.times2(Nat.double(s), N), Q.times2(Nat.double(s), Nat.mul(f, f)), Nat.mul(Q.times2(s, f), Q.times2(s, f)),
            Equal.cong(Nat, Nat, z => Q.times2(Nat.double(s), z), N, Nat.mul(f, f),
              Equal.sym(Nat, Nat.mul(f, f), N,
                Equal.trans(Nat, Nat.mul(f, f), Nat.add(Nat.mul(f, f), 0n), N,
                  Equal.sym(Nat, Nat.add(Nat.mul(f, f), 0n), Nat.mul(f, f), K.add.zero(Nat.mul(f, f))),
                  (%K.eq.nat(x, 0n, ezx) : Dg.Eq(Nat.add(Nat.mul(f, f), _), N); ef)))),
            Equal.sym(Nat, Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), Nat.mul(f, f)), sq.times2(s, f)))))
    case False{}:
      odd.match.nz(Nat.is_eq(t, 0n), Dg.Lost(s, r), s, N, f, x, r, t, hf, hr, hq, ezx, {==}, {==})

def digits.eq.of(+L: Nat, +f: Nat, +b: Bool, eh: Dg.Eq(Q.half(L), f), eo: {Q.odd(L) == b : Bool}) ->
  Dg.Eq(L, Q.bit(b, f)):
  %Q.halves(L) : Dg.Eq(_, Q.bit(b, f))
  %Equal.sym(Bool, Q.odd(L), b, eo) : Dg.Eq(Q.bit(_, Q.half(L)), Q.bit(b, f))
  Equal.cong(Nat, Nat, z => Q.bit(b, z), Q.half(L), f, eh)

def digits.eq.go(+sp: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat, +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(1n+sp), N), r, t),
  +hq: Dg.Eq(Q.halved(1n+sp, r), f)) ->
  Dg.Eq(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r)), Q.bit(Bool.not(Nat.is_eq(x, 0n)), f)):
  digits.eq.of(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r)), f, Bool.not(Nat.is_eq(x, 0n)),
    Equal.trans(Nat, Q.half(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r))), Q.halved(1n+sp, r), f,
      half.lose.jam(sp, Bool.not(Nat.is_eq(t, 0n)), r), hq),
    Equal.trans(Bool, Q.odd(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r))),
      Bool.or(Bool.not(Nat.is_eq(t, 0n)), Dg.Lost(1n+sp, r)), Bool.not(Nat.is_eq(x, 0n)),
      odd.lose.jam(sp, Bool.not(Nat.is_eq(t, 0n)), r),
      odd.match.of(Nat.is_eq(x, 0n), 1n+sp, N, f, x, r, t, hf, hr, hq, {==})))

def digits.eq(+sp: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat, +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(1n+sp), N), r, t)) ->
  Dg.Eq(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r)), Q.bit(Bool.not(Nat.is_eq(x, 0n)), f)):
  digits.eq.go(sp, N, f, x, r, t, hf, hr, isqrt.scale.halved(1n+sp, N, f, x, r, t, hf, hr))

def digits.def(+k: Nat, +g: Nat) -> Dg.Eq(Mt.Digits(k, g), Dg.Lose(k, Q.times2(25n, g))):
  {==}

def meet.digits.c(+c: Nat, +sp: Nat, +g: Nat, +m: Nat,
  h1: Dg.Eq(Mt.Digits(Nat.add(c, sp), g), Dg.Lose(Nat.add(c, sp), Q.times2(c, g))),
  h2: Dg.Eq(Mt.Digits(c, m), Dg.Lose(c, Q.times2(c, m))),
  h: Dg.Eq(Dg.Lose(sp, g), m)) ->
  Dg.Eq(Mt.Digits(Nat.add(c, sp), g), Mt.Digits(c, m)):
  %Equal.sym(Nat, Mt.Digits(Nat.add(c, sp), g), Dg.Lose(Nat.add(c, sp), Q.times2(c, g)), h1) : Dg.Eq(_, Mt.Digits(c, m))
  %Equal.sym(Nat, Mt.Digits(c, m), Dg.Lose(c, Q.times2(c, m)), h2) : Dg.Eq(Dg.Lose(Nat.add(c, sp), Q.times2(c, g)), _)
  %Equal.sym(Nat, Dg.Lose(Nat.add(c, sp), Q.times2(c, g)), Dg.Lose(sp, g), Dg.lose.scale(sp, c, g)) : Dg.Eq(_, Dg.Lose(c, Q.times2(c, m)))
  %Equal.sym(Nat, Dg.Lose(c, Q.times2(c, m)), m, Dg.lose.times2(c, m)) : Dg.Eq(Dg.Lose(sp, g), _)
  h

def meet.digits(+sp: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat, +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(1n+sp), N), r, t)) ->
  Dg.Eq(Mt.Digits(Nat.add(25n, sp), Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r)), Mt.Digits(25n, Q.bit(Bool.not(Nat.is_eq(x, 0n)), f))):
  meet.digits.c(25n, sp, Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r), Q.bit(Bool.not(Nat.is_eq(x, 0n)), f),
    digits.def(Nat.add(25n, sp), Dg.Jam(Bool.not(Nat.is_eq(t, 0n)), r)),
    digits.def(25n, Q.bit(Bool.not(Nat.is_eq(x, 0n)), f)),
    digits.eq(sp, N, f, x, r, t, hf, hr))

# Spec reduction & exponent matching
# ----------------------------------

def and.one.bit(b: Bool, +t: Word(31n)) -> {U32.and(U32{WCon{b, t}}, 1) == Me.Bit(b) : U32}:
  match b:
    case True{}:
      Equal.cong(Word(31n), U32, w => U32{WCon{True{}, w}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t))
    case False{}:
      Equal.cong(Word(31n), U32, w => U32{WCon{False{}, w}}, Word.and(31n, t, Word.zero(31n)), Word.zero(31n), W.and.zero(31n, t))

def and.one(+a: Nat) -> {U32.and(Gr.U(a), 1) == Me.Bit(Q.odd(a)) : U32}:
  %Equal.sym(Word(32n), N.from(32n, a), WCon{Q.odd(a), N.from(31n, Q.half(a))}, Q.from.half(a, 31n)) : {U32.and(U32{_}, 1) == Me.Bit(Q.odd(a)) : U32}
  and.one.bit(Q.odd(a), N.from(31n, Q.half(a)))

def add65337.bit(b: Bool, +t: Word(31n)) -> {U32.and(U32.add(U32{WCon{b, t}}, 65337), 1) == Me.Bit(Bool.not(b)) : U32}:
  match b:
    case False{}:
      +u = Sd.Word.high(1n, 31n, Me.Word.of(65337))
      Equal.cong(Word(31n), U32, w => U32{WCon{True{}, w}}, Word.and(31n, Word.adc(31n, t, u, False{}, False{}), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, Word.adc(31n, t, u, False{}, False{})))
    case True{}:
      +u = Sd.Word.high(1n, 31n, Me.Word.of(65337))
      Equal.cong(Word(31n), U32, w => U32{WCon{False{}, w}}, Word.and(31n, Word.adc(31n, t, u, False{}, True{}), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, Word.adc(31n, t, u, False{}, True{})))

def ne.bit(b: Bool) -> {U32.is_ne(Me.Bit(b), 0) == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def odd.add65337(+e: Nat) -> {U32.is_ne(U32.and(U32.add(Gr.U(e), 65337), 1), 0) == Bool.not(Q.odd(e)) : Bool}:
  +h1 = {(%Equal.sym(Word(32n), N.from(32n, e), WCon{Q.odd(e), N.from(31n, Q.half(e))}, Q.from.half(e, 31n)) : {U32.and(U32.add(U32{_}, 65337), 1) == Me.Bit(Bool.not(Q.odd(e))) : U32};
          add65337.bit(Q.odd(e), N.from(31n, Q.half(e)))) : {U32.and(U32.add(Gr.U(e), 65337), 1) == Me.Bit(Bool.not(Q.odd(e))) : U32}}
  %Equal.sym(U32, U32.and(U32.add(Gr.U(e), 65337), 1), Me.Bit(Bool.not(Q.odd(e))), h1) : {U32.is_ne(_, 0) == Bool.not(Q.odd(e)) : Bool}
  ne.bit(Bool.not(Q.odd(e)))

def half.le.odd(a: Nat, b: Nat, h: Li.Le(Nat.double(a), 1n+Nat.double(b))) -> Li.Le(a, b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n++p 0n:
      K.ff(Li.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      half.le.odd(p, q, h)

def jam.double(b: Bool, +f: Nat) -> Dg.Eq(Dg.Jam(b, Nat.double(f)), Q.bit(b, f)):
  match b:
    case True{}:
      Equal.cong(Nat, Nat, z => Q.bit(True{}, z), Q.half(Nat.double(f)), f, Dg.half.double(f))
    case False{}:
      {==}

def bool.to_u32(b: Bool) -> {Bool.to_u32(b) == Gr.U(Fi.One(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bits.bit(b: Bool) -> {Wo.Bits(Me.Bit(b)) == Fi.One(b) : Nat}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.not(b: Bool) -> Dg.Eq(Nat.add(Fi.One(b), Fi.One(Bool.not(b))), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def one.le(b: Bool) -> Li.Le(Fi.One(b), 1n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def qsmall.even.of(b: Bool, +h: Nat) -> Dg.Eq(Nat.double(Q.half(Nat.add(Q.bit(b, h), Fi.One(b)))), Nat.add(Q.bit(b, h), Fi.One(b))):
  match b:
    case False{}:
      %Equal.sym(Nat, Nat.add(Nat.double(h), 0n), Nat.double(h), K.add.zero(Nat.double(h))) : Dg.Eq(Nat.double(Q.half(_)), _)
      Equal.cong(Nat, Nat, z => Nat.double(z), Q.half(Nat.double(h)), h, Dg.half.double(h))
    case True{}:
      %Equal.sym(Nat, Nat.add(1n+Nat.double(h), 1n), 2n+Nat.double(h), Li.eq([h], [], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{1n}}, Li.E.a{Li.E.k{2n}, Li.E.d{Li.E.v{0n}}}, Unit{}, {==}, {==})) : Dg.Eq(Nat.double(Q.half(_)), _)
      Equal.cong(Nat, Nat, z => 2n+Nat.double(z), Q.half(Nat.double(h)), h, Dg.half.double(h))

def qsmall.even(+e: Nat) -> Dg.Eq(Nat.double(Q.half(Nat.add(e, Fi.One(Q.odd(e))))), Nat.add(e, Fi.One(Q.odd(e)))):
  %Q.halves(e) : Dg.Eq(Nat.double(Q.half(Nat.add(_, Fi.One(Q.odd(e))))), Nat.add(_, Fi.One(Q.odd(e))))
  qsmall.even.of(Q.odd(e), Q.half(e))

def qsmall.eq(+e: Nat) -> Dg.Eq(Nat.add(Nat.double(Q.half(Nat.add(e, Fi.One(Q.odd(e))))), Fi.One(Bool.not(Q.odd(e)))), 1n+e):
  +e1 = qsmall.even(e)
  +e2 = one.not(Q.odd(e))
  Li.eq([Q.half(Nat.add(e, Fi.One(Q.odd(e)))), Fi.One(Bool.not(Q.odd(e))), e, Fi.One(Q.odd(e))], [Li.Two{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}, Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{1n}}, Li.E.k{1n}}], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, (e1, (e2, Unit{})), {==}, {==})

def fits30.of(+u: U32, +c: Nat, +fc: Nu.Fits(c), +e: {u == Gr.U(c) : U32}, +zr: {0 == O.Right(u, 30n) : U32}) -> Ne.Fits(30n, c):
  Dg.fits.halved(30n, 0n, c,
    (%Rd.zero.of(Q.halved(30n, c), N.fits.le(32n, Q.halved(30n, c), c, Ro.halved.le(30n, c), fc),
      (%Nu.right(30n, c, fc) : {0 == _ : U32};
       %e : {0 == O.Right(_, 30n) : U32};
       zr)) : Ne.Fits(0n, _); {==}))

def fits30(+u: U32, +c: Nat, +hc: {c == U32.to_nat(u) : Nat}, +zr: {0 == O.Right(u, 30n) : U32}) -> Ne.Fits(30n, c):
  %Equal.sym(Nat, c, U32.to_nat(u), hc) : Ne.Fits(30n, _)
  fits30.of(u, U32.to_nat(u), Nu.to.fits(u), Nu.of(u), zr)

def u32.eq(+u: U32, +c: Nat, hc: {c == U32.to_nat(u) : Nat}) -> {u == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(u), hc) : {u == Gr.U(_) : U32}
  Nu.of(u)

def qspec.eq.ein(+e: Nat, +c_half: Nat, +qs: Nat,
  +e1: Dg.Eq(Nat.double(qs), Nat.add(e, Fi.One(Q.odd(e)))),
  +ed: {130872 == Gr.U(Nat.double(c_half)) : U32}) ->
  {U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(Bool.not(Q.odd(e)))), 65536) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}:
  %Equal.sym(U32, Bool.to_u32(Bool.not(Q.odd(e))), Gr.U(Fi.One(Bool.not(Q.odd(e)))), bool.to_u32(Bool.not(Q.odd(e)))) :
    {U32.add(U32.sub(U32.sub(Vi.Low(e), 50), _), 65536) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}
  %Equal.sym(U32, U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Gr.U(Fi.One(Bool.not(Q.odd(e))))), 65536), U32.add(130872, U32.sub(U32.add(Gr.U(e), 1), Gr.U(Fi.One(Bool.not(Q.odd(e)))))),
    Gr.eq([e, Fi.One(Bool.not(Q.odd(e)))], [], Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.k{50}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.k{65536}}, Gr.G.a{Gr.G.k{130872}, Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{1}}, Gr.G.n{Li.E.v{1n}}}}, {==})) :
    {_ == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}
  %one.not(Q.odd(e)) : {U32.add(130872, U32.sub(U32.add(Gr.U(e), Gr.U(_)), Gr.U(Fi.One(Bool.not(Q.odd(e)))))) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}
  %Equal.sym(U32, U32.add(130872, U32.sub(U32.add(Gr.U(e), Gr.U(Nat.add(Fi.One(Q.odd(e)), Fi.One(Bool.not(Q.odd(e)))))), Gr.U(Fi.One(Bool.not(Q.odd(e)))))), U32.add(130872, Gr.U(Nat.add(e, Fi.One(Q.odd(e))))),
    Gr.eq([e, Fi.One(Q.odd(e)), Fi.One(Bool.not(Q.odd(e)))], [], Gr.G.a{Gr.G.k{130872}, Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.n{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}}, Gr.G.n{Li.E.v{2n}}}}, Gr.G.a{Gr.G.k{130872}, Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, {==})) :
    {_ == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}
  %e1 : {U32.add(130872, Gr.U(_)) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}
  %Equal.sym(U32, 130872, Gr.U(Nat.double(c_half)), ed) : {U32.add(_, Gr.U(Nat.double(qs))) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}
  %Equal.sym(Nat, Nat.double(Nat.add(c_half, qs)), Nat.add(Nat.double(c_half), Nat.double(qs)), D.double.add(c_half, qs)) : {U32.add(Gr.U(Nat.double(c_half)), Gr.U(Nat.double(qs))) == Gr.U(_) : U32}
  Equal.sym(U32, Gr.U(Nat.add(Nat.double(c_half), Nat.double(qs))), U32.add(Gr.U(Nat.double(c_half)), Gr.U(Nat.double(qs))), Gr.nat(Nat.double(c_half), Nat.double(qs)))

def qspec.eq.of(+e: Nat, +c_half: Nat, +qs: Nat, +hc: {c_half == U32.to_nat(65436) : Nat}, +most: Li.Le(e, 253n),
  +e1: Dg.Eq(Nat.double(qs), Nat.add(e, Fi.One(Q.odd(e))))) ->
  {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(Bool.not(Q.odd(e)))), 65536)) == Gr.U(Nat.add(c_half, qs)) : U32}:
  %Equal.sym(U32, U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(Bool.not(Q.odd(e)))), 65536), Gr.U(Nat.double(Nat.add(c_half, qs))),
    qspec.eq.ein(e, c_half, qs, e1, (%Nu.left(1n, c_half) : {130872 == _ : U32}; %u32.eq(65436, c_half, hc) : {130872 == O.Left(_, 1n) : U32}; {==}))) :
    {U32.shr(_) == Gr.U(Nat.add(c_half, qs)) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Nat.double(Nat.add(c_half, qs))), 1n), Gr.U(Q.half(Nat.double(Nat.add(c_half, qs)))),
    Nu.right(1n, Nat.double(Nat.add(c_half, qs)), Q.fits.double(Nat.add(c_half, qs), 31n,
      Su.fits.sum(c_half, qs, 30n, fits30(65436, c_half, hc, {==}),
        N.fits.le(30n, qs, 127n,
          half.le.odd(qs, 127n, Li.le([qs, e, Fi.One(Q.odd(e))], [Li.Two{Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.Two{Li.E.v{1n}, Li.E.k{253n}}, Li.Two{Li.E.v{2n}, Li.E.k{1n}}], Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.k{127n}}}, (Li.eq.le(Li.Ev(Li.E.d{Li.E.v{0n}}, [qs, e, Fi.One(Q.odd(e))]), Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, [qs, e, Fi.One(Q.odd(e))]), e1), (most, (one.le(Q.odd(e)), Unit{}))), {==})),
          {==}))))) :
    {_ == Gr.U(Nat.add(c_half, qs)) : U32}
  Equal.cong(Nat, U32, z => Gr.U(z), Q.half(Nat.double(Nat.add(c_half, qs))), Nat.add(c_half, qs), Dg.half.double(Nat.add(c_half, qs)))

def qspec.eq(+e: Nat, +c_half: Nat, +hc: {c_half == U32.to_nat(65436) : Nat}, +most: Li.Le(e, 253n)) ->
  {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(Bool.not(Q.odd(e)))), 65536)) == Gr.U(Nat.add(c_half, Q.half(Nat.add(e, Fi.One(Q.odd(e)))))) : U32}:
  qspec.eq.of(e, c_half, Q.half(Nat.add(e, Fi.One(Q.odd(e)))), hc, most, qsmall.even(e))

def xspec.pick(b: Bool, +g: Nat) ->
  {Bool.pick(Word(100n), b, Word.shl(100n, N.from(100n, Q.times2(50n, g))), N.from(100n, Q.times2(50n, g))) == N.from(100n, Q.times2(Nat.add(50n, Fi.One(b)), g)) : Word(100n)}:
  match b:
    case False{}:
      Equal.cong(Nat, Word(100n), k => N.from(100n, Q.times2(k, g)), 50n, Nat.add(50n, 0n), Equal.sym(Nat, Nat.add(50n, 0n), 50n, K.add.zero(50n)))
    case True{}:
      %Equal.sym(Word(100n), Word.shl(100n, N.from(100n, Q.times2(50n, g))), N.from(100n, Nat.double(Q.times2(50n, g))), Q.shl.one(100n, Q.times2(50n, g))) : {_ == N.from(100n, Q.times2(Nat.add(50n, 1n), g)) : Word(100n)}
      %Equal.sym(Nat, Nat.double(Q.times2(50n, g)), Q.times2(51n, g), Q.times2.out(50n, g)) : {N.from(100n, _) == N.from(100n, Q.times2(Nat.add(50n, 1n), g)) : Word(100n)}
      {==}

def xspec.word(+odd: Bool, +g: Nat, +fg: Ne.Fits(24n, g)) ->
  {Bool.pick(Word(100n), odd, Word.shl(100n, Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))) == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd)), g)) : Word(100n)}:
  +ecat = {(%K.add.zero(Q.times2(50n, g)) : {N.from(74n, _) == Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)) : Word(74n)}; Cl.join(50n, 24n, g, 0n, {==})) :
    {N.from(74n, Q.times2(50n, g)) == Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)) : Word(74n)}}
  +eres = Equal.trans(Word(100n), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g))), Sd.Word.resize(74n, 100n, N.from(74n, Q.times2(50n, g))), N.from(100n, Q.times2(50n, g)),
    Equal.cong(Word(74n), Word(100n), w => Sd.Word.resize(74n, 100n, w), Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)), N.from(74n, Q.times2(50n, g)), Equal.sym(Word(74n), N.from(74n, Q.times2(50n, g)), Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)), ecat)),
    Ne.pad(74n, 100n, Q.times2(50n, g), D.fits.times2(50n, 24n, g, fg), {==}))
  %Equal.sym(Word(100n), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g))), N.from(100n, Q.times2(50n, g)), eres) :
    {Bool.pick(Word(100n), odd, Word.shl(100n, _), _) == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd)), g)) : Word(100n)}
  xspec.pick(odd, g)

def pow24.eq(+b: Nat, hb: Dg.Eq(1n, b)) -> {16777216 == Gr.U(Q.times2(24n, b)) : U32}:
  Equal.trans(U32, 16777216, O.Left(Gr.U(b), 24n), Gr.U(Q.times2(24n, b)),
    (%hb : {16777216 == O.Left(Gr.U(_), 24n) : U32}; {==}),
    Nu.left(24n, b))

def add.ne.zero(a: Nat, +g: Nat, h: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {Nat.is_eq(Nat.add(a, g), 0n) == False{} : Bool}:
  match a:
    case 0n:
      h
    case 1n+_:
      {==}

def size.ne.zero(+e: Nat, +g: Nat, +all: Ne.Fits(31n, Cl.Size(e, g)), +some: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {U32.is_eq(Gr.U(Cl.Size(e, g)), 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{},
    Nu.eq(Cl.Size(e, g), 0n, Nu.small(31n, Cl.Size(e, g), {==}, all), {==}),
    add.ne.zero(Q.times2(23n, e), g, some))

def bit.of.eq(b: Bool, +m: Nat) -> Dg.Eq(Nat.add(Nat.double(m), Fi.One(b)), Q.bit(b, m)):
  match b:
    case False{}:
      K.add.zero(Nat.double(m))
    case True{}:
      Li.eq([m], [], Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.k{1n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{0n}}}, Unit{}, {==}, {==})

def eh.halves(+eh: Nat) -> Dg.Eq(Nat.add(Nat.double(Q.half(eh)), Fi.One(Q.odd(eh))), eh):
  Equal.trans(Nat, Nat.add(Nat.double(Q.half(eh)), Fi.One(Q.odd(eh))), Q.bit(Q.odd(eh), Q.half(eh)), eh,
    bit.of.eq(Q.odd(eh), Q.half(eh)), Q.halves(eh))

def some.of(g: Nat, +fg: Ne.Fits(24n, g), nz: {Nat.is_eq(g, 0n) == False{} : Bool}) -> Dg.Some(24n, g):
  match g:
    case 0n:
      K.ft(Dg.Some(24n, 0n), nz)
    case 1n++p:
      Dg.some(24n, p, fg)

def pos.ld(+k: Nat, +d: Nat, +edk: Dg.Eq(Nat.add(k, d), 23n)) -> Li.Le(d, 23n):
  Li.le([d, k], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{23n}}], Li.E.v{0n}, Li.E.k{23n},
    (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, [d, k]), Li.Ev(Li.E.k{23n}, [d, k]), edk), Unit{}), {==})

def pos.tg0(+k: Nat, +d: Nat, +g: Nat, +top: Dg.Top(k, g), +edk: Dg.Eq(Nat.add(k, d), 23n)) -> Dg.Top(23n, Q.times2(d, g)):
  %edk : Dg.Top(_, Q.times2(d, g))
  Dg.top.times2(k, d, g, top)

def pos.eeh(+d: Nat, +e: Nat, +ld: Li.Le(d, 23n)) -> Dg.Eq(Nat.add(Nat.add(Nat.sub(874n, d), e), d), Nat.add(874n, e)):
  Li.eq([Nat.sub(874n, d), e, d], [Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.k{874n}}],
    Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.k{874n}, Li.E.v{1n}},
    (K.le.sub(d, 874n, Li.le([d], [Li.Two{Li.E.v{0n}, Li.E.k{23n}}], Li.E.v{0n}, Li.E.k{874n}, (ld, Unit{}), {==})), Unit{}), {==}, {==})

def pos.leh.hi(+eh: Nat, +d: Nat, +e: Nat, +eeh: Dg.Eq(Nat.add(eh, d), Nat.add(874n, e)), +most: Li.Le(e, 253n)) -> Li.Le(eh, 1127n):
  Li.le([eh, d, e], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.k{874n}, Li.E.v{2n}}}, Li.Two{Li.E.v{2n}, Li.E.k{253n}}],
    Li.E.v{0n}, Li.E.k{1127n},
    (Li.eq.le(Li.Ev(Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, [eh, d, e]), Li.Ev(Li.E.a{Li.E.k{874n}, Li.E.v{2n}}, [eh, d, e]), eeh), (most, Unit{})), {==})

def pos.eh.all(+h_nat: Nat, +p_nat: Nat, +d: Nat, +e: Nat, +eh: Nat,
  +eh_split: Dg.Eq(Nat.add(Nat.double(h_nat), p_nat), eh),
  +eeh: Dg.Eq(Nat.add(eh, d), Nat.add(874n, e))) ->
  Dg.Eq(Nat.add(Nat.add(Nat.double(h_nat), p_nat), d), Nat.add(874n, e)):
  Li.eq([h_nat, p_nat, d, e, eh],
    [Li.Two{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{4n}}, Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{2n}}, Li.E.a{Li.E.k{874n}, Li.E.v{3n}}}],
    Li.E.a{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.k{874n}, Li.E.v{3n}},
    (eh_split, (eeh, Unit{})), {==}, {==})

def pos.h.ge(+qs: Nat, +h_nat: Nat, +p: Bool, +d: Nat, +e: Nat, +o_nat: Nat,
  +eh_all: Dg.Eq(Nat.add(Nat.add(Nat.double(h_nat), Fi.One(p)), d), Nat.add(874n, e)),
  +eqs: Dg.Eq(Nat.add(Nat.double(qs), o_nat), 1n+e), +ld: Li.Le(d, 23n)) ->
  Li.Le(Nat.add(425n, qs), h_nat):
  half.le.odd(Nat.add(425n, qs), h_nat,
    Li.le([qs, h_nat, Fi.One(p), d, e, o_nat],
      [Li.Two{Li.E.a{Li.E.k{874n}, Li.E.v{4n}}, Li.E.a{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{3n}}},
       Li.Two{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{5n}}, Li.E.a{Li.E.k{1n}, Li.E.v{4n}}},
       Li.Two{Li.E.v{3n}, Li.E.k{23n}}, Li.Two{Li.E.v{2n}, Li.E.k{1n}}],
      Li.E.d{Li.E.a{Li.E.k{425n}, Li.E.v{0n}}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.v{1n}}},
      (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{874n}, Li.E.v{4n}}, [qs, h_nat, Fi.One(p), d, e, o_nat]),
        Li.Ev(Li.E.a{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{3n}}, [qs, h_nat, Fi.One(p), d, e, o_nat]),
        Li.flip(Li.E.a{Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{3n}}, Li.E.a{Li.E.k{874n}, Li.E.v{4n}}, [qs, h_nat, Fi.One(p), d, e, o_nat], eh_all)),
       (Li.eq.le(Li.Ev(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{5n}}, [qs, h_nat, Fi.One(p), d, e, o_nat]),
        Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.v{4n}}, [qs, h_nat, Fi.One(p), d, e, o_nat]), eqs),
        (ld, (one.le(p), Unit{})))), {==}))

def pos.lsp(+sp: Nat, +qs: Nat, +h_nat: Nat, +p_nat: Nat, +d: Nat, +e: Nat, +odd_s: Bool,
  +esp: Dg.Eq(Nat.add(Nat.add(425n, qs), sp), h_nat),
  +eh_all: Dg.Eq(Nat.add(Nat.add(Nat.double(h_nat), p_nat), d), Nat.add(874n, e)),
  +eqs: Dg.Eq(Nat.add(Nat.double(qs), Fi.One(odd_s)), 1n+e)) -> Li.Le(sp, 12n):
  half.le.odd(sp, 12n,
    Li.le([sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)],
      [Li.Two{Li.E.a{Li.E.a{Li.E.k{425n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.v{2n}},
       Li.Two{Li.E.a{Li.E.a{Li.E.k{425n}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.v{2n}},
       Li.Two{Li.E.a{Li.E.a{Li.E.d{Li.E.v{2n}}, Li.E.v{3n}}, Li.E.v{4n}}, Li.E.a{Li.E.k{874n}, Li.E.v{5n}}},
       Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{5n}}, Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{6n}}},
       Li.Two{Li.E.v{6n}, Li.E.k{1n}}],
      Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.k{12n}}},
      (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.k{425n}, Li.E.v{1n}}, Li.E.v{0n}}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]), Li.Ev(Li.E.v{2n}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]), esp),
       (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.k{425n}, Li.E.v{1n}}, Li.E.v{0n}}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]), Li.Ev(Li.E.v{2n}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]), esp),
        (Li.eq.le(Li.Ev(Li.E.a{Li.E.a{Li.E.d{Li.E.v{2n}}, Li.E.v{3n}}, Li.E.v{4n}}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]), Li.Ev(Li.E.a{Li.E.k{874n}, Li.E.v{5n}}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]), eh_all),
         (Li.eq.le(Li.Ev(Li.E.a{Li.E.k{1n}, Li.E.v{5n}}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]), Li.Ev(Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{6n}}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)]),
           Li.flip(Li.E.a{Li.E.d{Li.E.v{1n}}, Li.E.v{6n}}, Li.E.a{Li.E.k{1n}, Li.E.v{5n}}, [sp, qs, h_nat, p_nat, d, e, Fi.One(odd_s)], eqs)),
          (one.le(odd_s), Unit{}))))), {==}))

def pos.lh.hi(+h_nat: Nat, +p_nat: Nat, +eh: Nat,
  +eh_split: Dg.Eq(Nat.add(Nat.double(h_nat), p_nat), eh), +leh_hi: Li.Le(eh, 1127n)) -> Li.Le(h_nat, 563n):
  half.le.odd(h_nat, 563n,
    Li.le([h_nat, p_nat, eh],
      [Li.Two{Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.v{2n}, Li.E.k{1127n}}],
      Li.E.d{Li.E.v{0n}}, Li.E.a{Li.E.k{1n}, Li.E.d{Li.E.k{563n}}},
      (Li.eq.le(Li.Ev(Li.E.a{Li.E.d{Li.E.v{0n}}, Li.E.v{1n}}, [h_nat, p_nat, eh]), Li.Ev(Li.E.v{2n}, [h_nat, p_nat, eh]), eh_split), (leh_hi, Unit{})), {==}))

def pos.en.scale(+sp: Nat, +p_nat: Nat, +d: Nat, +o_nat: Nat, +qs: Nat, +h_nat: Nat, +e: Nat, +g: Nat,
  +esp: Dg.Eq(Nat.add(Nat.add(425n, qs), sp), h_nat),
  +eh_all: Dg.Eq(Nat.add(Nat.add(Nat.double(h_nat), p_nat), d), Nat.add(874n, e)),
  +eqs: Dg.Eq(Nat.add(Nat.double(qs), o_nat), 1n+e)) ->
  Dg.Eq(Q.times2(Nat.double(1n+sp), Q.times2(25n, Q.times2(p_nat, Q.times2(d, g)))), Q.times2(Nat.add(50n, o_nat), g)):
  %Dg.times2.add(25n, Nat.double(1n+sp), Q.times2(p_nat, Q.times2(d, g))) : Dg.Eq(_, Q.times2(Nat.add(50n, o_nat), g))
  %Dg.times2.add(p_nat, Nat.add(25n, Nat.double(1n+sp)), Q.times2(d, g)) : Dg.Eq(_, Q.times2(Nat.add(50n, o_nat), g))
  %Dg.times2.add(d, Nat.add(p_nat, Nat.add(25n, Nat.double(1n+sp))), g) : Dg.Eq(_, Q.times2(Nat.add(50n, o_nat), g))
  Equal.cong(Nat, Nat, j => Q.times2(j, g), Nat.add(d, Nat.add(p_nat, Nat.add(25n, Nat.double(1n+sp)))), Nat.add(50n, o_nat),
    Li.eq([d, p_nat, sp, o_nat],
      [Li.Two{Li.E.a{Li.E.a{Li.E.a{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.k{25n}}, Li.E.v{1n}}, Li.E.v{0n}}, Li.E.a{Li.E.k{50n}, Li.E.v{3n}}}],
      Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{25n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}}}}, Li.E.a{Li.E.k{50n}, Li.E.v{3n}},
      (Li.eq([sp, p_nat, d, o_nat, qs, h_nat, e],
        [Li.Two{Li.E.a{Li.E.a{Li.E.k{425n}, Li.E.v{4n}}, Li.E.v{0n}}, Li.E.v{5n}},
         Li.Two{Li.E.a{Li.E.a{Li.E.k{425n}, Li.E.v{4n}}, Li.E.v{0n}}, Li.E.v{5n}},
         Li.Two{Li.E.a{Li.E.a{Li.E.d{Li.E.v{5n}}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.k{874n}, Li.E.v{6n}}},
         Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{6n}}, Li.E.a{Li.E.d{Li.E.v{4n}}, Li.E.v{3n}}}],
        Li.E.a{Li.E.a{Li.E.a{Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Li.E.k{25n}}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.a{Li.E.k{50n}, Li.E.v{3n}},
        (esp, (esp, (eh_all, (Li.flip(Li.E.a{Li.E.d{Li.E.v{4n}}, Li.E.v{3n}}, Li.E.a{Li.E.k{1n}, Li.E.v{6n}}, [sp, p_nat, d, o_nat, qs, h_nat, e], eqs), Unit{})))), {==}, {==}), Unit{}), {==}, {==}))

def pos.isq.s(+sp: Nat, +N_mach: Nat, +odd_s: Bool, +g: Nat, +r_spec: Nat, +t_spec: Nat, +w: Word(100n),
  +fg: Ne.Fits(24n, g),
  +eN_scale: Dg.Eq(Q.times2(Nat.double(1n+sp), N_mach), Q.times2(Nat.add(50n, Fi.One(odd_s)), g)),
  +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)},
  +isq_s0: Isqrt(N.to(100n, w), r_spec, t_spec)) ->
  Isqrt(Q.times2(Nat.double(1n+sp), N_mach), r_spec, t_spec):
  %Equal.sym(Nat, Q.times2(Nat.double(1n+sp), N_mach), Q.times2(Nat.add(50n, Fi.One(odd_s)), g), eN_scale) : Isqrt(_, r_spec, t_spec)
  %N.fits.eq(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g),
    fits.more.le(Nat.add(Nat.add(50n, Fi.One(odd_s)), 24n), 100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g),
      Li.le([Fi.One(odd_s)], [Li.Two{Li.E.v{0n}, Li.E.k{1n}}], Li.E.a{Li.E.a{Li.E.k{50n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.E.k{100n}, (one.le(odd_s), Unit{}), {==}),
      D.fits.times2(Nat.add(50n, Fi.One(odd_s)), 24n, g, fg))) : Isqrt(_, r_spec, t_spec)
  %hw : Isqrt(N.to(100n, _), r_spec, t_spec)
  isq_s0

def pos.sh.eq(+k: Nat, +d: Nat, +g: Nat, +top: Dg.Top(k, g), +lk: Li.Le(1n+k, 24n), +edk: Dg.Eq(Nat.add(k, d), 23n)) ->
  {U32.sub(24, Le.Len(Gr.U(g))) == Gr.U(d) : U32}:
  %Equal.sym(U32, Le.Len(Gr.U(g)), Gr.U(1n+k), Le.len(k, g, top, Li.le([k], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}, (lk, Unit{}), {==}))) :
    {U32.sub(24, _) == Gr.U(d) : U32}
  %(Gr.eq([k, d], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Gr.G.n{Li.E.v{1n}}, {==})) : {U32.sub(24, Gr.U(1n+k)) == _ : U32}
  %Equal.sym(Nat, Nat.add(k, d), 23n, edk) : {U32.sub(24, Gr.U(1n+k)) == U32.sub(Gr.U(1n+_), Gr.U(1n+k)) : U32}
  {==}

def pos.v1.eq(+d: Nat, +g: Nat, +ld: Li.Le(d, 23n), +sh_eq: {U32.sub(24, Le.Len(Gr.U(g))) == Gr.U(d) : U32}) ->
  {O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))) == Gr.U(Q.times2(d, g)) : U32}:
  %Equal.sym(U32, U32.sub(24, Le.Len(Gr.U(g))), Gr.U(d), sh_eq) : {O.Left(Gr.U(g), Wo.Bits(_)) == Gr.U(Q.times2(d, g)) : U32}
  %Equal.sym(Nat, Wo.Bits(Gr.U(d)), d, Ro.amount(d, K.le.lt(d, 32n, Li.le([d], [Li.Two{Li.E.v{0n}, Li.E.k{23n}}], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{32n}, (ld, Unit{}), {==})))) :
    {O.Left(Gr.U(g), _) == Gr.U(Q.times2(d, g)) : U32}
  Nu.left(d, g)

def pos.e2.eq(+e: Nat, +d: Nat, +g: Nat, +eh: Nat,
  +sh_eq: {U32.sub(24, Le.Len(Gr.U(g))) == Gr.U(d) : U32}, +eeh: Dg.Eq(Nat.add(eh, d), Nat.add(874n, e))) ->
  {U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873) == Gr.U(eh) : U32}:
  %Equal.sym(U32, U32.sub(24, Le.Len(Gr.U(g))), Gr.U(d), sh_eq) : {U32.add(U32.sub(Gr.U(1n+e), _), 873) == Gr.U(eh) : U32}
  %Equal.sym(U32, U32.add(U32.sub(Gr.U(1n+e), Gr.U(d)), 873), U32.sub(Gr.U(Nat.add(874n, e)), Gr.U(d)),
    Gr.eq([e, d], [], Gr.G.a{Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.k{873}}, Gr.G.s{Gr.G.n{Li.E.a{Li.E.k{874n}, Li.E.v{0n}}}, Gr.G.n{Li.E.v{1n}}}, {==})) :
    {_ == Gr.U(eh) : U32}
  %eeh : {U32.sub(Gr.U(_), Gr.U(d)) == Gr.U(eh) : U32}
  Gr.eq([eh, d], [], Gr.G.s{Gr.G.n{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.v{0n}}, {==})

def pos.v2.eq(+e: Nat, +g: Nat, +g0: Nat, +eh: Nat,
  +v1_eq: {O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))) == Gr.U(g0) : U32},
  +e2_eq: {U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873) == Gr.U(eh) : U32}) ->
  {O.Left(O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Wo.Bits(U32.and(U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), g0)) : U32}:
  %Equal.sym(U32, O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Gr.U(g0), v1_eq) :
    {O.Left(_, Wo.Bits(U32.and(U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), g0)) : U32}
  %Equal.sym(U32, U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), Gr.U(eh), e2_eq) :
    {O.Left(Gr.U(g0), Wo.Bits(U32.and(_, 1))) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), g0)) : U32}
  %Equal.sym(U32, U32.and(Gr.U(eh), 1), Me.Bit(Q.odd(eh)), and.one(eh)) : {O.Left(Gr.U(g0), Wo.Bits(_)) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), g0)) : U32}
  %Equal.sym(Nat, Wo.Bits(Me.Bit(Q.odd(eh))), Fi.One(Q.odd(eh)), bits.bit(Q.odd(eh))) : {O.Left(Gr.U(g0), _) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), g0)) : U32}
  Nu.left(Fi.One(Q.odd(eh)), g0)

def pos.emach(+n: Nat, +e: Nat, +g: Nat, +eh: Nat, +g1: Nat, +f2: Nat, +x2: Nat,
  +dv: {Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32},
  +de: {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32},
  +e2_eq: {U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873) == Gr.U(eh) : U32},
  +v2_eq: {O.Left(O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Wo.Bits(U32.and(U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))) == Gr.U(g1) : U32},
  +ex2_u: {Pair.fst(U32, U32, Root.go(n, 16777216, Gr.U(g1), 0)) == Gr.U(x2) : U32},
  +ef2_u: {Pair.snd(U32, U32, Root.go(n, 16777216, Gr.U(g1), 0)) == Gr.U(f2) : U32},
  +leh_hi: Li.Le(eh, 1127n), +fx2: Ne.Fits(26n, x2)) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}:
  %Equal.sym(U32, Vi.DigV(Vi.X(False{}, Cl.Size(e, g))), Gr.U(g), dv) :
    {Root.fin(Root.go(n, 16777216, O.Left(O.Left(_, Wo.Bits(U32.sub(24, Le.Len(_)))), Wo.Bits(U32.and(U32.add(U32.sub(Vi.DigE(Vi.X(False{}, Cl.Size(e, g))), U32.sub(24, Le.Len(_))), 873), 1))), 0), U32.add(U32.sub(Vi.DigE(Vi.X(False{}, Cl.Size(e, g))), U32.sub(24, Le.Len(_))), 873)) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, Vi.DigE(Vi.X(False{}, Cl.Size(e, g))), Gr.U(1n+e), de) :
    {Root.fin(Root.go(n, 16777216, O.Left(O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Wo.Bits(U32.and(U32.add(U32.sub(_, U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))), 0), U32.add(U32.sub(_, U32.sub(24, Le.Len(Gr.U(g)))), 873)) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, O.Left(O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Wo.Bits(U32.and(U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))), Gr.U(g1), v2_eq) :
    {Root.fin(Root.go(n, 16777216, _, 0), U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873)) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), Gr.U(eh), e2_eq) :
    {Root.fin(Root.go(n, 16777216, Gr.U(g1), 0), _) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %root.fin.pair(Root.go(n, 16777216, Gr.U(g1), 0), Gr.U(eh)) :
    {_ == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, Pair.fst(U32, U32, Root.go(n, 16777216, Gr.U(g1), 0)), Gr.U(x2), ex2_u) :
    {Ro.Round(0, U32.sub(O.Right(Gr.U(eh), 1n), 367), U32.or(O.Left(Pair.snd(U32, U32, Root.go(n, 16777216, Gr.U(g1), 0)), 1n), Me.Bit(U32.is_ne(_, 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, Pair.snd(U32, U32, Root.go(n, 16777216, Gr.U(g1), 0)), Gr.U(f2), ef2_u) :
    {Ro.Round(0, U32.sub(O.Right(Gr.U(eh), 1n), 367), U32.or(O.Left(_, 1n), Me.Bit(U32.is_ne(Gr.U(x2), 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, O.Right(Gr.U(eh), 1n), Gr.U(Q.half(eh)), Nu.right(1n, eh, N.fits.le(32n, eh, 1127n, leh_hi, {==}))) :
    {Ro.Round(0, U32.sub(_, 367), U32.or(O.Left(Gr.U(f2), 1n), Me.Bit(U32.is_ne(Gr.U(x2), 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, O.Left(Gr.U(f2), 1n), Gr.U(Nat.double(f2)), Nu.left(1n, f2)) :
    {Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), U32.or(_, Me.Bit(U32.is_ne(Gr.U(x2), 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(Bool, U32.is_eq(Gr.U(x2), 0), Nat.is_eq(x2, 0n), Nu.eq(x2, 0n, Nu.small(26n, x2, {==}, fx2), {==})) :
    {Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), U32.or(Gr.U(Nat.double(f2)), Me.Bit(Bool.not(_)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  %Equal.sym(U32, U32.or(Gr.U(Nat.double(f2)), Me.Bit(Bool.not(Nat.is_eq(x2, 0n)))), Gr.U(Dg.Jam(Bool.not(Nat.is_eq(x2, 0n)), Nat.double(f2))), Ro.or.bit(Bool.not(Nat.is_eq(x2, 0n)), Nat.double(f2))) :
    {Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), _) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}
  Equal.cong(Nat, U32, z => Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(z)),
    Dg.Jam(Bool.not(Nat.is_eq(x2, 0n)), Nat.double(f2)), Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2),
    jam.double(Bool.not(Nat.is_eq(x2, 0n)), f2))

def pos.es.odd(+e: Nat) -> {U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0) == Bool.not(Q.odd(e)) : Bool}:
  %Equal.sym(U32, U32.sub(Vi.Low(e), 50), U32.add(Gr.U(e), 65337), Gr.eq([e], [], Gr.G.s{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65387}}, Gr.G.k{50}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65337}}, {==})) :
    {U32.is_ne(U32.and(_, 1), 0) == Bool.not(Q.odd(e)) : Bool}
  odd.add65337(e)

def pos.espec(+e: Nat, +g: Nat, +c_half: Nat, +r_spec: Nat, +t_spec: Nat, +w: Word(100n), +odd_s: Bool, +q_spec: U32,
  +fg: Ne.Fits(24n, g),
  +es_odd: {U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0) == odd_s : Bool},
  +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)},
  +es_pair: {Fl.Float.isqrt(50n, 52n, w) == (N.from(52n, r_spec), N.from(52n, t_spec)) : Word(52n) & Word(52n)},
  +hq_spec: {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)) == q_spec : U32},
  +ft_spec: Ne.Fits(52n, t_spec)) ->
  {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), q_spec)) : U32}:
  %Equal.sym(Bool, U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0), odd_s, es_odd) :
    {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt.of(52n, Fl.Float.isqrt(50n, 52n, Bool.pick(Word(100n), _, Word.shl(100n, Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g))))), U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(_)), 65536)))}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), q_spec)) : U32}
  %Equal.sym(Word(100n), Bool.pick(Word(100n), odd_s, Word.shl(100n, Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), w,
    Equal.trans(Word(100n),
      Bool.pick(Word(100n), odd_s, Word.shl(100n, Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))),
      N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)), w,
      xspec.word(odd_s, g, fg),
      Equal.sym(Word(100n), w, N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)), hw))) :
    {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt.of(52n, Fl.Float.isqrt(50n, 52n, _), U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)))}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), q_spec)) : U32}
  %Equal.sym(Word(52n) & Word(52n), Fl.Float.isqrt(50n, 52n, w), (N.from(52n, r_spec), N.from(52n, t_spec)), es_pair) :
    {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt.of(52n, _, U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)))}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), q_spec)) : U32}
  %Equal.sym(U32, U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)), q_spec, hq_spec) :
    {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real{False{}, Fl.Float.jam(52n, N.from(52n, r_spec), Bool.not(Sd.Word.is_zero(52n, N.from(52n, t_spec)))), _}}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), q_spec)) : U32}
  %Equal.sym(Bool, Sd.Word.is_zero(52n, N.from(52n, t_spec)), Nat.is_eq(t_spec, 0n), Cl.zero.nat(52n, t_spec, ft_spec)) :
    {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real{False{}, Fl.Float.jam(52n, N.from(52n, r_spec), Bool.not(_)), q_spec}}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), q_spec)) : U32}
  Equal.cong(Word(52n), U32, w0 => Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real{False{}, w0, q_spec}}),
    Fl.Float.jam(52n, N.from(52n, r_spec), Bool.not(Nat.is_eq(t_spec, 0n))), N.from(52n, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)),
    Ne.jam.word(Bool.not(Nat.is_eq(t_spec, 0n)), 51n, r_spec))

def pos.top.g(+sp: Nat, +N_mach: Nat, +f2: Nat, +x2: Nat, +r_spec: Nat, +t_spec: Nat,
  +isq_m: Isqrt(N_mach, f2, x2), +isq_s: Isqrt(Q.times2(Nat.double(1n+sp), N_mach), r_spec, t_spec), +top_f2: Dg.Top(24n, f2)) ->
  Dg.Top(Nat.add(25n, sp), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)):
  %Li.eq([sp], [], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{24n}}, Li.E.a{Li.E.k{25n}, Li.E.v{0n}}, Unit{}, {==}, {==}) :
    Dg.Top(_, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))
  %Equal.sym(Nat, Q.halved(Nat.add(1n+sp, 24n), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.halved(24n, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))),
    Dg.halved.add(1n+sp, 24n, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))) : Dg.Eq(_, 1n)
  %Equal.sym(Nat, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), f2,
    Equal.trans(Nat, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.halved(1n+sp, r_spec), f2,
      Equal.cong(Nat, Nat, z => Q.halved(sp, z), Q.half(Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.half(r_spec), Dg.half.jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)),
      isqrt.scale.halved(1n+sp, N_mach, f2, x2, r_spec, t_spec, isq_m, isq_s))) : Dg.Eq(Q.halved(24n, _), 1n)
  top_f2

def pos.eq.spec.exp(+c_half: Nat, +c_exp: Nat, +qs: Nat, +sp: Nat, +h_nat: Nat,
  +hc_half: {c_half == U32.to_nat(65436) : Nat}, +hc_exp: {c_exp == U32.to_nat(65036) : Nat},
  +esp: Dg.Eq(Nat.add(Nat.add(425n, qs), sp), h_nat)) ->
  {U32.add(Gr.U(Nat.add(c_half, qs)), Gr.U(Nat.add(25n, sp))) == Gr.U(Nat.add(h_nat, c_exp)) : U32}:
  %Equal.sym(U32, Gr.U(Nat.add(c_half, qs)), U32.add(Gr.U(c_half), Gr.U(qs)), Gr.nat(c_half, qs)) :
    {U32.add(_, Gr.U(Nat.add(25n, sp))) == Gr.U(Nat.add(h_nat, c_exp)) : U32}
  %Equal.sym(U32, Gr.U(c_half), U32.add(Gr.U(c_exp), 400),
    (%u32.eq(65436, c_half, hc_half) : {_ == U32.add(Gr.U(c_exp), 400) : U32}; %u32.eq(65036, c_exp, hc_exp) : {65436 == U32.add(_, 400) : U32}; {==})) :
    {U32.add(U32.add(_, Gr.U(qs)), Gr.U(Nat.add(25n, sp))) == Gr.U(Nat.add(h_nat, c_exp)) : U32}
  %Equal.sym(U32, U32.add(U32.add(U32.add(Gr.U(c_exp), 400), Gr.U(qs)), Gr.U(Nat.add(25n, sp))), Gr.U(Nat.add(Nat.add(Nat.add(425n, qs), sp), c_exp)),
    Gr.eq([c_exp, qs, sp], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{400}}, Gr.G.n{Li.E.v{1n}}}, Gr.G.n{Li.E.a{Li.E.k{25n}, Li.E.v{2n}}}}, Gr.G.n{Li.E.a{Li.E.a{Li.E.a{Li.E.k{425n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.E.v{0n}}}, {==})) :
    {_ == Gr.U(Nat.add(h_nat, c_exp)) : U32}
  Equal.cong(Nat, U32, z => Gr.U(Nat.add(z, c_exp)), Nat.add(Nat.add(425n, qs), sp), h_nat, esp)

def pos.eq.mach.exp(+h_nat: Nat, +c_exp: Nat, +hc_exp: {c_exp == U32.to_nat(65036) : Nat}) ->
  {U32.add(U32.add(U32.sub(Gr.U(h_nat), 367), 65378), Gr.U(25n)) == Gr.U(Nat.add(h_nat, c_exp)) : U32}:
  %Equal.sym(U32, U32.add(U32.add(U32.sub(Gr.U(h_nat), 367), 65378), Gr.U(25n)), U32.add(Gr.U(h_nat), 65036),
    Gr.eq([h_nat], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.n{Li.E.v{0n}}, Gr.G.k{367}}, Gr.G.k{65378}}, Gr.G.n{Li.E.k{25n}}}, Gr.G.a{Gr.G.n{Li.E.v{0n}}, Gr.G.k{65036}}, {==})) :
    {_ == Gr.U(Nat.add(h_nat, c_exp)) : U32}
  %Equal.sym(U32, 65036, Gr.U(c_exp), u32.eq(65036, c_exp, hc_exp)) : {U32.add(Gr.U(h_nat), _) == Gr.U(Nat.add(h_nat, c_exp)) : U32}
  Equal.sym(U32, Gr.U(Nat.add(h_nat, c_exp)), U32.add(Gr.U(h_nat), Gr.U(c_exp)), Gr.nat(h_nat, c_exp))

def pure.pos.meet(+n: Nat, +e: Nat, +g: Nat, +c_half: Nat, +c_exp: Nat,
  +hc_half: {c_half == U32.to_nat(65436) : Nat}, +hc_exp: {c_exp == U32.to_nat(65036) : Nat},
  +fg: Ne.Fits(24n, g), +f2: Nat, +x2: Nat, +r_spec: Nat, +t_spec: Nat, +w: Word(100n),
  +h_nat: Nat, +N_mach: Nat, +odd_s: Bool, +qs: Nat, +sp: Nat,
  +isq_m: Isqrt(N_mach, f2, x2), +isq_s: Isqrt(Q.times2(Nat.double(1n+sp), N_mach), r_spec, t_spec),
  +fr_s: Ne.Fits(50n, r_spec),
  +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)},
  +es_pair: {Fl.Float.isqrt(50n, 52n, w) == (N.from(52n, r_spec), N.from(52n, t_spec)) : Word(52n) & Word(52n)},
  +es_odd: {U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0) == odd_s : Bool},
  +hq_spec: {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)) == Gr.U(Nat.add(c_half, qs)) : U32},
  +esp: Dg.Eq(Nat.add(Nat.add(425n, qs), sp), h_nat), +lsp: Li.Le(sp, 12n), +lh_hi: Li.Le(h_nat, 563n),
  +top_f2: Dg.Top(24n, f2), +top_g: Dg.Top(Nat.add(25n, sp), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)),
  +emach: {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(h_nat), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  Equal.trans(U32, Root.num(n, Vi.X(False{}, Cl.Size(e, g))),
    Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(h_nat), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))),
    Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}),
    emach,
    Equal.trans(U32, Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(h_nat), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))),
      Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))),
      Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}),
      Mt.meet(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)),
        Nat.add(25n, sp), Nat.add(h_nat, c_exp), Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2), U32.sub(Gr.U(h_nat), 367), 25n,
        top_g,
        fits.more.le(1n+Nat.add(25n, sp), 52n, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec),
          Li.le([sp], [Li.Two{Li.E.v{0n}, Li.E.k{12n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.k{25n}, Li.E.v{0n}}}, Li.E.k{52n}, (lsp, Unit{}), {==}),
          Dg.fits.of(Nat.add(25n, sp), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), top_g)),
        Li.le([sp], [Li.Two{Li.E.v{0n}, Li.E.k{12n}}], Li.E.a{Li.E.k{25n}, Li.E.v{0n}}, Li.E.k{51n}, (lsp, Unit{}), {==}),
        Su.fits.sum(h_nat, c_exp, 30n, N.fits.le(30n, h_nat, 563n, lh_hi, {==}), fits30(65036, c_exp, hc_exp, {==})),
        pos.eq.spec.exp(c_half, c_exp, qs, sp, h_nat, hc_half, hc_exp, esp),
        (%Equal.sym(Nat, Q.half(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2)), f2, Q.bit.half(Bool.not(Nat.is_eq(x2, 0n)), f2)) : Dg.Eq(Q.halved(24n, _), 1n); top_f2),
        {==}, pos.eq.mach.exp(h_nat, c_exp, hc_exp),
        meet.digits(sp, N_mach, f2, x2, r_spec, t_spec, isq_m, isq_s)),
      Equal.sym(U32, Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}),
        Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))),
        pos.espec(e, g, c_half, r_spec, t_spec, w, odd_s, Gr.U(Nat.add(c_half, qs)), fg, es_odd, hw, es_pair, hq_spec,
          N.fits.le(52n, t_spec, Nat.double(r_spec),
            K.p2.snd(Dg.Eq(Nat.add(Nat.mul(r_spec, r_spec), t_spec), Q.times2(Nat.double(1n+sp), N_mach)), Li.Le(t_spec, Nat.double(r_spec)), isq_s),
            N.fits.more(51n, 1n, Nat.double(r_spec), Q.fits.double(r_spec, 50n, fr_s)))))))

def pure.pos.go.sp(+n: Nat, +e: Nat, +g: Nat, +b: Nat, +c_half: Nat, +c_exp: Nat,
  +hb: Dg.Eq(1n, b), +hc_half: {c_half == U32.to_nat(65436) : Nat}, +hc_exp: {c_exp == U32.to_nat(65036) : Nat},
  +fg: Ne.Fits(24n, g), +f2: Nat, +x2: Nat, +r_spec: Nat, +t_spec: Nat, +w: Word(100n),
  +d: Nat, +g0: Nat, +eh: Nat, +p: Bool, +h_nat: Nat, +odd_s: Bool, +qs: Nat, +sp: Nat,
  +tg0: Dg.Top(23n, g0),
  +isq_m: Isqrt(Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2),
  +isq_s: Isqrt(Q.times2(Nat.double(1n+sp), Q.times2(25n, Q.times2(Fi.One(p), g0))), r_spec, t_spec),
  +fr_s: Ne.Fits(50n, r_spec),
  +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)},
  +es_pair: {Fl.Float.isqrt(50n, 52n, w) == (N.from(52n, r_spec), N.from(52n, t_spec)) : Word(52n) & Word(52n)},
  +es_odd: {U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0) == odd_s : Bool},
  +hq_spec: {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)) == Gr.U(Nat.add(c_half, qs)) : U32},
  +esp: Dg.Eq(Nat.add(Nat.add(425n, qs), sp), h_nat), +lsp: Li.Le(sp, 12n), +lh_hi: Li.Le(h_nat, 563n),
  +top_f2: Dg.Top(24n, f2),
  +emach: {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(h_nat), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  pure.pos.meet(n, e, g, c_half, c_exp, hc_half, hc_exp, fg, f2, x2, r_spec, t_spec, w, h_nat, Q.times2(25n, Q.times2(Fi.One(p), g0)),
    odd_s, qs, sp, isq_m, isq_s, fr_s, hw, es_pair, es_odd, hq_spec, esp, lsp, lh_hi, top_f2,
    pos.top.g(sp, Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2, r_spec, t_spec, isq_m, isq_s, top_f2), emach)

def pure.pos.go.h(+n: Nat, +e: Nat, +g: Nat, +b: Nat, +c_half: Nat, +c_exp: Nat,
  +hb: Dg.Eq(1n, b), +hc_half: {c_half == U32.to_nat(65436) : Nat}, +hc_exp: {c_exp == U32.to_nat(65036) : Nat},
  +fg: Ne.Fits(24n, g), +f2: Nat, +x2: Nat, +r_spec: Nat, +t_spec: Nat, +w: Word(100n),
  +d: Nat, +g0: Nat, +eh: Nat, +p: Bool, +h_nat: Nat, +odd_s: Bool, +qs: Nat,
  +hg0: Dg.Eq(Q.times2(d, g), g0),
  +tg0: Dg.Top(23n, g0), +ld: Li.Le(d, 23n), +leh_hi: Li.Le(eh, 1127n),
  +eh_split: Dg.Eq(Nat.add(Nat.double(h_nat), Fi.One(p)), eh),
  +eh_all: Dg.Eq(Nat.add(Nat.add(Nat.double(h_nat), Fi.One(p)), d), Nat.add(874n, e)),
  +eqs: Dg.Eq(Nat.add(Nat.double(qs), Fi.One(odd_s)), 1n+e),
  +isq_m: Isqrt(Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2),
  +isq_s0: Isqrt(N.to(100n, w), r_spec, t_spec), +fr_s: Ne.Fits(50n, r_spec),
  +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)},
  +es_pair: {Fl.Float.isqrt(50n, 52n, w) == (N.from(52n, r_spec), N.from(52n, t_spec)) : Word(52n) & Word(52n)},
  +es_odd: {U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0) == odd_s : Bool},
  +hq_spec: {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)) == Gr.U(Nat.add(c_half, qs)) : U32},
  +emach: {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(h_nat), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32},
  +h_ge: Li.Le(Nat.add(425n, qs), h_nat)) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  pure.pos.go.sp(n, e, g, b, c_half, c_exp, hb, hc_half, hc_exp, fg, f2, x2, r_spec, t_spec, w,
    d, g0, eh, p, h_nat, odd_s, qs, Nat.sub(h_nat, Nat.add(425n, qs)), tg0, isq_m,
    pos.isq.s(Nat.sub(h_nat, Nat.add(425n, qs)), Q.times2(25n, Q.times2(Fi.One(p), g0)), odd_s, g, r_spec, t_spec, w, fg,
      (%hg0 : Dg.Eq(Q.times2(Nat.double(1n+Nat.sub(h_nat, Nat.add(425n, qs))), Q.times2(25n, Q.times2(Fi.One(p), _))), Q.times2(Nat.add(50n, Fi.One(odd_s)), g));
       pos.en.scale(Nat.sub(h_nat, Nat.add(425n, qs)), Fi.One(p), d, Fi.One(odd_s), qs, h_nat, e, g,
         K.le.sub(Nat.add(425n, qs), h_nat, h_ge), eh_all, eqs)),
      hw, isq_s0),
    fr_s, hw, es_pair, es_odd, hq_spec,
    K.le.sub(Nat.add(425n, qs), h_nat, h_ge),
    pos.lsp(Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, odd_s, K.le.sub(Nat.add(425n, qs), h_nat, h_ge), eh_all, eqs),
    pos.lh.hi(h_nat, Fi.One(p), eh, eh_split, leh_hi),
    isqrt.top24(p, g0, f2, x2, b, hb, tg0, isq_m), emach)

def pure.pos.go.eh(+n: Nat, +e: Nat, +g: Nat, +k: Nat, +b: Nat, +c_half: Nat, +c_exp: Nat,
  +hb: Dg.Eq(1n, b), +hc_half: {c_half == U32.to_nat(65436) : Nat}, +hc_exp: {c_exp == U32.to_nat(65036) : Nat},
  +top: Dg.Top(k, g), +lk: Li.Le(1n+k, 24n), +fg: Ne.Fits(24n, g), +most: Li.Le(e, 253n),
  +dv: {Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32},
  +de: {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32},
  +f2: Nat, +x2: Nat, +r_spec: Nat, +t_spec: Nat, +w: Word(100n),
  +d: Nat, +eh: Nat, +odd_s: Bool, +qs: Nat,
  +edk: Dg.Eq(Nat.add(k, d), 23n), +ld: Li.Le(d, 23n), +eeh: Dg.Eq(Nat.add(eh, d), Nat.add(874n, e)),
  +eqs: Dg.Eq(Nat.add(Nat.double(qs), Fi.One(odd_s)), 1n+e),
  +ex2_u: {Pair.fst(U32, U32, Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), 0)) == Gr.U(x2) : U32},
  +ef2_u: {Pair.snd(U32, U32, Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), 0)) == Gr.U(f2) : U32},
  +isq_m: Isqrt(Q.times2(25n, Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), f2, x2),
  +fx2: Ne.Fits(26n, x2),
  +isq_s0: Isqrt(N.to(100n, w), r_spec, t_spec), +fr_s: Ne.Fits(50n, r_spec),
  +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)},
  +es_pair: {Fl.Float.isqrt(50n, 52n, w) == (N.from(52n, r_spec), N.from(52n, t_spec)) : Word(52n) & Word(52n)},
  +es_odd: {U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0) == odd_s : Bool},
  +hq_spec: {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)) == Gr.U(Nat.add(c_half, qs)) : U32},
  +sh_eq: {U32.sub(24, Le.Len(Gr.U(g))) == Gr.U(d) : U32}) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  pure.pos.go.h(n, e, g, b, c_half, c_exp, hb, hc_half, hc_exp, fg, f2, x2, r_spec, t_spec, w,
    d, Q.times2(d, g), eh, Q.odd(eh), Q.half(eh), odd_s, qs, {==},
    pos.tg0(k, d, g, top, edk), ld, pos.leh.hi(eh, d, e, eeh, most),
    eh.halves(eh), pos.eh.all(Q.half(eh), Fi.One(Q.odd(eh)), d, e, eh, eh.halves(eh), eeh), eqs,
    isq_m, isq_s0, fr_s, hw, es_pair, es_odd, hq_spec,
    pos.emach(n, e, g, eh, Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g)), f2, x2, dv, de,
      pos.e2.eq(e, d, g, eh, sh_eq, eeh),
      pos.v2.eq(e, g, Q.times2(d, g), eh, pos.v1.eq(d, g, ld, sh_eq), pos.e2.eq(e, d, g, eh, sh_eq, eeh)),
      ex2_u, ef2_u, pos.leh.hi(eh, d, e, eeh, most), fx2),
    pos.h.ge(qs, Q.half(eh), Q.odd(eh), d, e, Fi.One(odd_s), pos.eh.all(Q.half(eh), Fi.One(Q.odd(eh)), d, e, eh, eh.halves(eh), eeh), eqs, ld))

def pure.pos.go.d(+n: Nat, +e: Nat, +g: Nat, +k: Nat, +b: Nat, +c_half: Nat, +c_exp: Nat,
  +hb: Dg.Eq(1n, b), +hc_half: {c_half == U32.to_nat(65436) : Nat}, +hc_exp: {c_exp == U32.to_nat(65036) : Nat},
  +top: Dg.Top(k, g), +lk: Li.Le(1n+k, 24n), +fg: Ne.Fits(24n, g), +most: Li.Le(e, 253n),
  +dv: {Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32},
  +de: {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32},
  +f2: Nat, +x2: Nat, +r_spec: Nat, +t_spec: Nat, +w: Word(100n),
  +d: Nat, +odd_s: Bool, +qs: Nat, +edk: Dg.Eq(Nat.add(k, d), 23n),
  +eqs: Dg.Eq(Nat.add(Nat.double(qs), Fi.One(odd_s)), 1n+e),
  +ex2_u: {Pair.fst(U32, U32, Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, d), e))), Q.times2(d, g))), 0)) == Gr.U(x2) : U32},
  +ef2_u: {Pair.snd(U32, U32, Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, d), e))), Q.times2(d, g))), 0)) == Gr.U(f2) : U32},
  +isq_m: Isqrt(Q.times2(25n, Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, d), e))), Q.times2(d, g))), f2, x2),
  +fx2: Ne.Fits(26n, x2),
  +isq_s0: Isqrt(N.to(100n, w), r_spec, t_spec), +fr_s: Ne.Fits(50n, r_spec),
  +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)},
  +es_pair: {Fl.Float.isqrt(50n, 52n, w) == (N.from(52n, r_spec), N.from(52n, t_spec)) : Word(52n) & Word(52n)},
  +es_odd: {U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0) == odd_s : Bool},
  +hq_spec: {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)) == Gr.U(Nat.add(c_half, qs)) : U32}) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  pure.pos.go.eh(n, e, g, k, b, c_half, c_exp, hb, hc_half, hc_exp, top, lk, fg, most, dv, de,
    f2, x2, r_spec, t_spec, w, d, Nat.add(Nat.sub(874n, d), e), odd_s, qs,
    edk, pos.ld(k, d, edk), pos.eeh(d, e, pos.ld(k, d, edk)), eqs,
    ex2_u, ef2_u, isq_m, fx2, isq_s0, fr_s, hw, es_pair, es_odd, hq_spec, pos.sh.eq(k, d, g, top, lk, edk))

def pure.pos.go(+n: Nat, +hn: {25n == n : Nat}, +e: Nat, +g: Nat, +k: Nat, +b: Nat, +c_half: Nat, +c_exp: Nat,
  +hb: Dg.Eq(1n, b), +hc_half: {c_half == U32.to_nat(65436) : Nat}, +hc_exp: {c_exp == U32.to_nat(65036) : Nat},
  +top: Dg.Top(k, g), +lk: Li.Le(1n+k, 24n), +fg: Ne.Fits(24n, g), +most: Li.Le(e, 253n),
  +hdig: K.P2({Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32}, {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32}),
  +res_m: Root.Res(n, 16777216, Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e))), Q.times2(Nat.sub(23n, k), g)), 0n, Q.times2(25n, Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e))), Q.times2(Nat.sub(23n, k), g)))),
  +w: Word(100n), +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(Bool.not(Q.odd(e)))), g)) : Word(100n)},
  +res_s: Isqrt.Spec(50n, 52n, w)) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  (+dv, de) = hdig
  (+f2, rm1) = res_m
  (+x2, rm2) = rm1
  (+rm_pair, rm3) = rm2
  (+ex2_u, ef2_u) = rm_pair
  (+isq_m, rm_fits) = rm3
  (_, fx2) = rm_fits
  (+r_spec, rs1) = res_s
  (+t_spec, rs2) = rs1
  (+es_pair, rs3) = rs2
  (+isq_s0, fr_s) = rs3
  pure.pos.go.d(n, e, g, k, b, c_half, c_exp, hb, hc_half, hc_exp, top, lk, fg, most, dv, de,
    f2, x2, r_spec, t_spec, w, Nat.sub(23n, k), Bool.not(Q.odd(e)), Q.half(Nat.add(e, Fi.One(Q.odd(e)))),
    K.le.sub(k, 23n, lk), qsmall.eq(e), ex2_u, ef2_u, isq_m, fx2, isq_s0, fr_s, hw, es_pair,
    pos.es.odd(e), qspec.eq(e, c_half, hc_half, most))

def pure.pos.w(+n: Nat, +hn: {25n == n : Nat}, +e: Nat, +g: Nat, +k: Nat, +b: Nat, +hb: Dg.Eq(1n, b),
  +top: Dg.Top(k, g), +lk: Li.Le(1n+k, 24n), +fg: Ne.Fits(24n, g), +most: Li.Le(e, 253n),
  +hdig: K.P2({Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32}, {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32}),
  +res_m: Root.Res(n, 16777216, Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e))), Q.times2(Nat.sub(23n, k), g)), 0n, Q.times2(25n, Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e))), Q.times2(Nat.sub(23n, k), g)))),
  +w: Word(100n), +hw: {w == N.from(100n, Q.times2(Nat.add(50n, Fi.One(Bool.not(Q.odd(e)))), g)) : Word(100n)}) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  pure.pos.go(n, hn, e, g, k, b, U32.to_nat(65436), U32.to_nat(65036), hb, {==}, {==}, top, lk, fg, most, hdig, res_m, w, hw, isqrt.spec(50n, 52n, w, {==}))

def pure.pos.res(+n: Nat, +hn: {25n == n : Nat}, +b: Nat, +hb: Dg.Eq(1n, b), +g1: Nat, +fg1: Ne.Fits(25n, g1)) ->
  Root.Res(n, 16777216, g1, 0n, Q.times2(25n, g1)):
  root.go.inv(n, b, hb, 16777216, Q.times2(25n, g1), g1, 0n,
    (%hn : Li.Le(_, 25n); {==}),
    (%hn : StepR(_, b, 16777216); pow24.eq(b, hb)),
    (%hn : Dg.Eq(Q.times2(_, g1), Q.times2(25n, g1)); {==}),
    (%hn : Li.Le(1n+g1, Q.times2(_, b)); fits.pow.le(25n, g1, b, hb, fg1)),
    (%hn : Li.Le(Q.times2(_, b), Q.times2(25n, b)); K.le.refl(Q.times2(25n, b))))

def pure.pos.b2(+n: Nat, +hn: {25n == n : Nat}, +e: Nat, +g: Nat, +k: Nat, +top: Dg.Top(k, g), +lk: Li.Le(1n+k, 24n),
  +fg: Ne.Fits(24n, g), +most: Li.Le(e, 253n),
  +hdig: K.P2({Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32}, {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32}),
  +b: Nat, +hb: Dg.Eq(1n, b)) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  pure.pos.w(n, hn, e, g, k, b, hb, top, lk, fg, most, hdig,
    pure.pos.res(n, hn, b, hb, Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e))), Q.times2(Nat.sub(23n, k), g)),
      pow2.fits(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e)), 24n, Q.times2(Nat.sub(23n, k), g),
        Dg.fits.of(23n, Q.times2(Nat.sub(23n, k), g), pos.tg0(k, Nat.sub(23n, k), g, top, K.le.sub(k, 23n, lk))))),
    N.from(100n, Q.times2(Nat.add(50n, Fi.One(Bool.not(Q.odd(e)))), g)), {==})

def pure.pos.b(+n: Nat, +hn: {25n == n : Nat}, +e: Nat, +g: Nat, +k: Nat, +top: Dg.Top(k, g), +lk: Li.Le(1n+k, 24n),
  +fg: Ne.Fits(24n, g), +most: Li.Le(e, 253n),
  +hdig: K.P2({Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32}, {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32}),
  pb: Sigma<&2, &2, Nat, b => Dg.Eq(1n, b)>) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  (+b, hb) = pb
  pure.pos.b2(n, hn, e, g, k, top, lk, fg, most, hdig, b, hb)

def pure.pos.some(+n: Nat, +hn: {25n == n : Nat}, +e: Nat, +g: Nat, +fg: Ne.Fits(24n, g), +most: Li.Le(e, 253n),
  +hdig: K.P2({Vi.DigV(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(g) : U32}, {Vi.DigE(Vi.X(False{}, Cl.Size(e, g))) == Gr.U(1n+e) : U32}),
  sg: Dg.Some(24n, g)) ->
  {Root.num(n, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}:
  (+k, sk) = sg
  (+top, lk) = sk
  pure.pos.b(n, hn, e, g, k, top, lk, fg, most, hdig, (1n, {==}))

def pure.pos.of(+n: Nat, +hn: {25n == n : Nat}, +e: Nat, +g: Nat, +x: U32,
  +hx: {Vi.X(False{}, Cl.Size(e, g)) == x : U32},
  +hcls: {Cl.Class(Me.Word.of(x)) == Mt.Num(23n, False{}, g, Vi.Low(e)) : Fl.Float.Class<24n>},
  +nz: {U32.is_eq(Vi.Abs(x), 0) == False{} : Bool},
  +x_lt_inf: {U32.is_lt(x, 2139095040) == True{} : Bool},
  +hnum: {Root.num(n, x) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}) ->
  {Root(n, x) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}:
  %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, nz) :
    {Bool.pick(U32, _, x, Bool.pick(U32, U32.is_lt(2139095040, x), 2143289344, Bool.pick(U32, U32.is_eq(x, 2139095040), x, Root.num(n, x)))) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}
  %Equal.sym(Bool, U32.is_lt(2139095040, x), False{}, Q.lt.not(x, 2139095040, x_lt_inf)) :
    {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_eq(x, 2139095040), x, Root.num(n, x))) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}
  %Equal.sym(Bool, U32.is_eq(x, 2139095040), False{}, Q.lt.ne(x, 2139095040, x_lt_inf)) :
    {Bool.pick(U32, _, x, Root.num(n, x)) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}
  %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, False{}, g, Vi.Low(e)), hcls) :
    {Root.num(n, x) == Mt.Out(52n, Fl.Float.sqrt.class(23n, 24n, _)) : U32}
  hnum

def pure.pos(+n: Nat, +hn: {25n == n : Nat}, +e: Nat, +g: Nat, +h: Vi.Number<Vi.X(False{}, Cl.Size(e, g)), False{}, e, g>) ->
  {Root(n, Vi.X(False{}, Cl.Size(e, g))) == U32{F32.Float32.sqrt(Me.Word.of(Vi.X(False{}, Cl.Size(e, g))))} : U32}:
  match h:
    case Vi.Number{_, +hcls, +fg, +most, +all, +some, _, +hdig, _, +less}:
      pure.pos.of(n, hn, e, g, Vi.X(False{}, Cl.Size(e, g)), {==}, hcls,
        (%Equal.sym(U32, Vi.Abs(Vi.X(False{}, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(False{}, Cl.Size(e, g), all)) : {U32.is_eq(_, 0) == False{} : Bool}; size.ne.zero(e, g, all, some)),
        (%Equal.trans(U32, Vi.Abs(Vi.X(False{}, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.X(False{}, Cl.Size(e, g)), Vi.abs(False{}, Cl.Size(e, g), all), Vi.plain(Cl.Size(e, g), all)) : {U32.is_lt(_, 2139095040) == True{} : Bool}; Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(Vi.Abs(Vi.X(False{}, Cl.Size(e, g))), 2139095040), LT{}, less)),
        pure.pos.some(n, hn, e, g, fg, most, hdig, some.of(g, fg, some)))

# Non-positive View cases and main theorem
# ----------------------------------------

def fin.and.le(b: Bool, c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(False{}, b, c)) == True{} : Bool}:
  match b c:
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      h
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      h

def fin.same.le(b: Bool, c: Cmp, h: {Cmp.is_le(c) == True{} : Bool}) -> {Cmp.is_le(Word.cmp.fin(b, b, c)) == True{} : Bool}:
  match b c:
    case _ LT{}:
      {==}
    case False{} EQ{}:
      {==}
    case True{} EQ{}:
      {==}
    case _ GT{}:
      h

def word.and.le(n: Nat, a: Word(n), b: Word(n)) -> {Cmp.is_le(Word.cmp(n, Word.and(n, a, b), a)) == True{} : Bool}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n++p WCon{False{}, +t} WCon{_, +u}:
      fin.same.le(False{}, Word.cmp(p, Word.and(p, t, u), t), word.and.le(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{True{}, +u}:
      fin.same.le(True{}, Word.cmp(p, Word.and(p, t, u), t), word.and.le(p, t, u))
    case 1n++p WCon{True{}, +t} WCon{False{}, +u}:
      fin.and.le(True{}, Word.cmp(p, Word.and(p, t, u), t), word.and.le(p, t, u))

def abs.le(x: U32) -> {U32.is_le(Vi.Abs(x), x) == True{} : Bool}:
  match x:
    case U32{w}:
      word.and.le(32n, w, Me.Word.of(2147483647))

def neg.gt.inf(+m: Nat) -> {U32.is_lt(2139095040, Vi.X(True{}, m)) == True{} : Bool}:
  +lo = Sd.Word.low(31n, 1n, Me.Word.of(2139095040))
  %Equal.sym(Cmp, Word.cmp(32n, W.cat(31n, 1n, lo, WCon{False{}, WNil{}}), W.cat(31n, 1n, N.from(31n, m), WCon{True{}, WNil{}})),
    W.seq(Word.cmp(1n, WCon{False{}, WNil{}}, WCon{True{}, WNil{}}), Word.cmp(31n, lo, N.from(31n, m))),
    W.cmp.cat(31n, 1n, lo, N.from(31n, m), WCon{False{}, WNil{}}, WCon{True{}, WNil{}})) : {Cmp.is_lt(_) == True{} : Bool}
  {==}

def pure.zero(+n: Nat, s: Bool) -> {Root(n, Ro.Sign(s)) == U32{F32.Float32.sqrt(Me.Word.of(Ro.Sign(s)))} : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def pure.inf(+n: Nat, s: Bool) -> {Root(n, U32{Fi.Inf(s)}) == U32{F32.Float32.sqrt(Me.Word.of(U32{Fi.Inf(s)}))} : U32}:
  match s:
    case True{}:
      {==}
    case False{}:
      {==}

def nat.gt.lt(a: Nat, b: Nat, h: {Nat.cmp(a, b) == GT{} : Cmp}) -> {Nat.is_lt(b, a) == True{} : Bool}:
  match a b:
    case 0n 0n:
      K.ff({False{} == True{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), EQ{}, GT{}, h))
    case 0n 1n+_:
      K.ff({False{} == True{} : Bool}, Equal.cong(Cmp, Bool, c => Cmp.is_gt(c), LT{}, GT{}, h))
    case 1n+_ 0n:
      {==}
    case 1n+p 1n+q:
      nat.gt.lt(p, q, h)

def u32.gt.lt(a: U32, b: U32, h: {U32.cmp(a, b) == GT{} : Cmp}) -> {U32.is_lt(b, a) == True{} : Bool}:
  match a b:
    case U32{+wa} U32{+wb}:
      %Equal.sym(Cmp, Word.cmp(32n, wb, wa), Nat.cmp(N.to(32n, wb), N.to(32n, wa)), Q.cmp.to(32n, wb, wa)) : {Cmp.is_lt(_) == True{} : Bool}
      nat.gt.lt(N.to(32n, wa), N.to(32n, wb), (%Q.cmp.to(32n, wa, wb) : {_ == GT{} : Cmp}; h))

def pure.nan(+n: Nat, +x: U32, +c: Bool, +hcls: {Cl.Class(Me.Word.of(x)) == Fl.Float.Class.nan{c} : Fl.Float.Class<24n>}, +hmore: {U32.cmp(Vi.Abs(x), 2139095040) == GT{} : Cmp}) ->
  {Root(n, x) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}:
  +inf_lt_abs = u32.gt.lt(Vi.Abs(x), 2139095040, hmore)
  +inf_lt_x = Q.lt.le.trans(2139095040, Vi.Abs(x), x, inf_lt_abs, abs.le(x))
  +nz = Q.eq.sym(0, Vi.Abs(x), False{}, Q.lt.ne(0, Vi.Abs(x), Q.lt.trans(0, 2139095040, Vi.Abs(x), {==}, inf_lt_abs)))
  %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, nz) :
    {Bool.pick(U32, _, x, Bool.pick(U32, U32.is_lt(2139095040, x), 2143289344, Bool.pick(U32, U32.is_eq(x, 2139095040), x, Root.num(n, x)))) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}
  %Equal.sym(Bool, U32.is_lt(2139095040, x), True{}, inf_lt_x) :
    {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_eq(x, 2139095040), x, Root.num(n, x))) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}
  %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Fl.Float.Class.nan{c}, hcls) :
    {2143289344 == Mt.Out(52n, Fl.Float.sqrt.class(23n, 24n, _)) : U32}
  {==}

def pure.neg(+n: Nat, +e: Nat, +g: Nat, +h: Vi.Number<Vi.X(True{}, Cl.Size(e, g)), True{}, e, g>) ->
  {Root(n, Vi.X(True{}, Cl.Size(e, g))) == U32{F32.Float32.sqrt(Me.Word.of(Vi.X(True{}, Cl.Size(e, g))))} : U32}:
  match h:
    case Vi.Number{_, +hcls, _, _, +all, +some, _, _, _, _}:
      +x = Vi.X(True{}, Cl.Size(e, g))
      +nz = {(%Equal.sym(U32, Vi.Abs(x), Gr.U(Cl.Size(e, g)), Vi.abs(True{}, Cl.Size(e, g), all)) : {U32.is_eq(_, 0) == False{} : Bool}; size.ne.zero(e, g, all, some)) : {U32.is_eq(Vi.Abs(x), 0) == False{} : Bool}}
      %Equal.sym(Bool, U32.is_eq(Vi.Abs(x), 0), False{}, nz) :
        {Bool.pick(U32, _, x, Bool.pick(U32, U32.is_lt(2139095040, x), 2143289344, Bool.pick(U32, U32.is_eq(x, 2139095040), x, Root.num(n, x)))) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}
      %Equal.sym(Bool, U32.is_lt(2139095040, x), True{}, neg.gt.inf(Cl.Size(e, g))) :
        {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_eq(x, 2139095040), x, Root.num(n, x))) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}
      %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x)), Mt.Num(23n, True{}, g, Vi.Low(e)), hcls) :
        {2143289344 == Mt.Out(52n, Fl.Float.sqrt.class(23n, 24n, _)) : U32}
      {==}

def pure.num(+n: Nat, +hn: {25n == n : Nat}, s: Bool, +e: Nat, +g: Nat, +h: Vi.Number<Vi.X(s, Cl.Size(e, g)), s, e, g>) ->
  {Root(n, Vi.X(s, Cl.Size(e, g))) == U32{F32.Float32.sqrt(Me.Word.of(Vi.X(s, Cl.Size(e, g))))} : U32}:
  match s:
    case True{}:
      pure.neg(n, e, g, h)
    case False{}:
      pure.pos(n, hn, e, g, h)

def pure.view(+n: Nat, +hn: {25n == n : Nat}, +x: U32, v: Vi.View<x>) ->
  {Root(n, x) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}:
  match v:
    case Vi.View.zero{+s, +hx}:
      %Equal.sym(U32, x, Ro.Sign(s), hx) : {Root(n, _) == U32{F32.Float32.sqrt(Me.Word.of(_))} : U32}
      pure.zero(n, s)
    case Vi.View.inf{+s, +hx}:
      %Equal.sym(U32, x, U32{Fi.Inf(s)}, hx) : {Root(n, _) == U32{F32.Float32.sqrt(Me.Word.of(_))} : U32}
      pure.inf(n, s)
    case Vi.View.nan{+c, +hcls, +hmore}:
      pure.nan(n, x, c, hcls, hmore)
    case Vi.View.number{+s, +e, +g, +h}:
      match h:
        case Vi.Number{+hsz, +hcls, +fg, +most, +all, +some, +full, +hdig, +hdig_a, +less}:
          %Equal.sym(U32, x, Vi.X(s, Cl.Size(e, g)), hsz) : {Root(n, _) == U32{F32.Float32.sqrt(Me.Word.of(_))} : U32}
          pure.num(n, hn, s, e, g, Vi.Number{{==}, (%hsz : {Cl.Class(Me.Word.of(_)) == Mt.Num(23n, s, g, Vi.Low(e)) : Fl.Float.Class<24n>}; hcls), fg, most, all, some, full, (%hsz : K.P2({Vi.DigV(_) == Gr.U(g) : U32}, {Vi.DigE(_) == Gr.U(1n+e) : U32}); hdig), (%hsz : K.P2({Vi.DigV(Vi.Abs(_)) == Gr.U(g) : U32}, {Vi.DigE(Vi.Abs(_)) == Gr.U(1n+e) : U32}); hdig_a), (%hsz : {U32.cmp(Vi.Abs(_), Vi.Inf()) == LT{} : Cmp}; less)})

def pure(+n: Nat, +hn: {25n == n : Nat}, +x: U32) -> {Root(n, x) == U32{F32.Float32.sqrt(Me.Word.of(x))} : U32}:
  pure.view(n, hn, x, Vi.view(x))

def body.eq() -> {Ma.Float.root() == Fls.Body(F32.Flo.sqrt{}) : Sh.Code}:
  {==}

# LAW: sqrt gives Float32.sqrt
def sqrt() -> Lw.Law(F32.Flo.sqrt{}):
  Fls.turn(F32.Flo.sqrt{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => _ =>
    code.eq(e0 => St.Ends(o, m, Lw.Bits(F32.Flo.sqrt{}, x1, y1), e0),
      Ma.Float.root(), Fls.Body(F32.Flo.sqrt{}),
      St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, body.eq(),
      run(o, m, x1, x2, y1, y2, u, w, fs, fe, fm, Lw.Bits(F32.Flo.sqrt{}, x1, y1), +n => hn => pure(n, hn, x1))))
