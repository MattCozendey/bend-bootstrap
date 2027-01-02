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
import ../../../../../Shared/proofs/lin.bend as Li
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
import ./times.bend as Ti
import ./law.bend as Lw
import ./floats.bend as Fls
import ../../../../../Shared/proofs/split.bend as By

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

def run.digits(n: Nat, -P: R.End() -> Data, +o: St.Frame, +m: Mm.Buffers, +c: Sh.Code, +r: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  next: @+u1: U32 -> @+w1: U32 -> P(R.Run(c, 0, 0, St.V(o, Pair.fst(U32, U32, Root.go(n, r, xl, fm)), xh, yl, yh, rl, u1, w1, fs, fe, Pair.snd(U32, U32, Root.go(n, r, xl, fm))), m))) ->
  P(R.Run(Ma.Digits.root(n, r, c), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  match n:
    case 0n:
      next(u, w)
    case 1n+p:
      +x1 = O.Left(xl, 1n)
      +u1 = U32.add(O.Left(fm, 1n), r)
      +w1 = Me.Bit(U32.is_ge(x1, u1))
      run.digits(p, P, o, m, c, U32.shrn(r, 1n), U32.sub(x1, Me.Pick(w1, u1, 0)), xh, yl, yh, rl, u1, w1, fs, fe, U32.add(fm, Me.Pick(w1, r, 0)), next)

def Last() -> Sh.Code:
  Ma.Let(Ma.FM(), Ma.Join(Ma.Shl(Ma.V(Ma.FM()), 1), Ma.Ne(Ma.X(), Ma.K(0))), Ma.Let(Ma.FE(), Ma.Sub(Ma.Shr(Ma.XH(), 1), Ma.K(367)), Ma.Float.round()))

def From(n: Nat) -> Sh.Code:
  Ma.Let(Ma.FM(), Ma.K(0), Ma.Let(Ma.FS(), Ma.K(0), Ma.Digits.root(n, 16777216, Last())))

def All(n: Nat) -> Sh.Code:
  Ma.Let(Ma.XHi(), Ma.Add(Ma.XH(), Ma.K(873)), Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))), From(n)))

def If.num(n: Nat) -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(), Ma.Digits.all(Ma.XL(), Ma.XHi(), All(n)), Ma.End()}

def If.nan(n: Nat) -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.Inf(), Ma.X()), Ma.Float.nan(), If.num(n), Ma.End()}

def If.zero(n: Nat) -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.Abs(Ma.X()), Ma.K(0)), Ma.End(), If.nan(n), Ma.End()}

def run.last(g: U32 & U32, +o: St.Frame, +m: Mm.Buffers, +e2: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fe: U32, +r: U32, +e: {Root.fin(g, e2) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Last(), 0, 0, St.V(o, Pair.fst(U32, U32, g), e2, yl, yh, rl, u, w, 0, fe, Pair.snd(U32, U32, g)), m)):
  match g:
    case (+x, +f):
      Rr.round(o, m, x, e2, yl, yh, rl, u, w, 0, U32.sub(O.Right(e2, 1n), 367), U32.or(O.Left(f, 1n), Me.Bit(U32.is_ne(x, 0))), r, e)

def run.from(+n: Nat, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +e: {Root.fin(Root.go(n, 16777216, O.Left(xl, Wo.Bits(U32.and(xh, 1))), 0), xh) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Let(Ma.XL(), Ma.Shift(Sh.Bin.shl{}, Ma.X(), Ma.And(Ma.XH(), Ma.K(1))), From(n)), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +v = O.Left(xl, Wo.Bits(U32.and(xh, 1)))
  St.shift(z => St.Ends(o, m, r, z), Ma.XL(), Ma.X(), Ma.And(Ma.XH(), Ma.K(1)), From(n), St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m, xl, U32.and(xh, 1), {==}, {==},
  run.digits(n, z => St.Ends(o, m, r, z), o, m, Last(), 16777216, v, xh, yl, yh, rl, u, w, 0, fe, 0, +u1 => +w1 =>
  run.last(Root.go(n, 16777216, v, 0), o, m, xh, yl, yh, rl, u1, w1, fe, r, e)))

def run.num(+n: Nat, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +e: {Root.num(n, xl) == r : U32}) ->
  St.Ends(o, m, r, R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), All(n)), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  Ti.digits(z => St.Ends(o, m, r, z), o, m, All(n), xl, xh, yl, yh, rl, u, w, fs, fe, fm,
  run.from(n, o, m, Ti.AllV(xl), U32.add(Ti.AllE(xl), 873), yl, yh, rl, Ti.Shift24(xl), w, fs, fe, fm, r, e))

# a number of steps that is not written out, so nothing computes them
def run.of(+n: Nat, +o: St.Frame, +m: Mm.Buffers, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32, +e: {Root(n, xl) == r : U32}, +h: {rl == xl : U32}) ->
  St.Ends(o, m, r, R.Run(If.zero(n), 0, 0, St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm), m)):
  +vs = St.V(o, xl, xh, yl, yh, rl, u, w, fs, fe, fm)
  +num = Root.num(n, xl)
  +two = Bool.pick(U32, U32.is_eq(xl, 2139095040), xl, num)
  +one = Bool.pick(U32, U32.is_lt(2139095040, xl), 2143289344, two)
  St.if.bit(z => St.Ends(o, m, r, z), Ma.Eq(Ma.Abs(Ma.X()), Ma.K(0)), Ma.End(), If.nan(n), Ma.End(), vs, m, U32.is_eq(Vi.Abs(xl), 0), {==},
    +y => St.ends(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, r, Equal.trans(U32, rl, xl, r, h, St.pick.yes(U32.is_eq(Vi.Abs(xl), 0), xl, one, r, y, e))),
    +y =>
      +e1 = St.pick.no(U32.is_eq(Vi.Abs(xl), 0), xl, one, r, y, e)
      St.after.end(o, m, r, R.Run(If.nan(n), 0, 0, vs, m),
      St.if.bit(z => St.Ends(o, m, r, z), Ma.Lt(Ma.Inf(), Ma.X()), Ma.Float.nan(), If.num(n), Ma.End(), vs, m, U32.is_lt(2139095040, xl), {==},
        +y1 => St.ends(o, m, xl, xh, yl, yh, 2143289344, u, w, fs, fe, fm, r, St.pick.yes(U32.is_lt(2139095040, xl), 2143289344, two, r, y1, e1)),
        +y1 =>
          +e2 = St.pick.no(U32.is_lt(2139095040, xl), 2143289344, two, r, y1, e1)
          St.after.end(o, m, r, R.Run(If.num(n), 0, 0, vs, m),
          St.if.bit(z => St.Ends(o, m, r, z), Ma.Eq(Ma.X(), Ma.Inf()), Ma.End(), Ma.Digits.all(Ma.XL(), Ma.XHi(), All(n)), Ma.End(), vs, m, U32.is_eq(xl, 2139095040), {==},
            +y2 => St.ends(o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, r, Equal.trans(U32, rl, xl, r, h, St.pick.yes(U32.is_eq(xl, 2139095040), xl, num, r, y2, e2))),
            +y2 => St.after.end(o, m, r, R.Run(Ma.Digits.all(Ma.XL(), Ma.XHi(), All(n)), 0, 0, vs, m),
              run.num(n, o, m, xl, xh, yl, yh, rl, u, w, fs, fe, fm, r, St.pick.no(U32.is_eq(xl, 2139095040), xl, num, r, y2, e2))))))))

def same(+n: Nat, h: {25n == n : Nat}) -> {If.zero(n) == Ma.Float.root() : Sh.Code}:
  %h : {If.zero(_) == Ma.Float.root() : Sh.Code}
  {==}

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
  Li.eq([Nat.mul(f, f), Nat.mul(r, f), Nat.mul(r, r)], [], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.P{Li.V{0n}, Li.P{Li.T{Li.V{1n}}, Li.V{2n}}}, {==})

def mul.mono.l(a: Nat, +b: Nat, +c: Nat, +h: Li.Le(b, c)) -> Li.Le(Nat.mul(a, b), Nat.mul(a, c)):
  match a:
    case 0n:
      {==}
    case 1n++p:
      +ih = mul.mono.l(p, b, c, h)
      Li.le([b, Nat.mul(p, b), c, Nat.mul(p, c)], [Li.F{Li.V{0n}, Li.V{2n}}, Li.F{Li.V{1n}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.V{2n}, Li.V{3n}}, (h, (ih, {==})))

def mul.mono(+a: Nat, +b: Nat, +c: Nat, +d: Nat, ha: Li.Le(a, b), hc: Li.Le(c, d)) -> Li.Le(Nat.mul(a, c), Nat.mul(b, d)):
  K.le.trans(Nat.mul(a, c), Nat.mul(a, d), Nat.mul(b, d), mul.mono.l(a, c, d, hc),
    (%Equal.sym(Nat, Nat.mul(a, d), Nat.mul(d, a), mul.comm(a, d)) : Li.Le(_, Nat.mul(b, d)); %Equal.sym(Nat, Nat.mul(b, d), Nat.mul(d, b), mul.comm(b, d)) : Li.Le(Nat.mul(d, a), _); mul.mono.l(d, a, b, ha)))

def sq.succ(+r: Nat) -> Dg.Eq(Nat.mul(1n+r, 1n+r), 1n+Nat.add(Nat.mul(r, r), Nat.double(r))):
  %Equal.sym(Nat, Nat.mul(r, 1n+r), Nat.add(r, Nat.mul(r, r)), mul.succ(r, r)) : Dg.Eq(1n+Nat.add(r, _), 1n+Nat.add(Nat.mul(r, r), Nat.double(r)))
  Li.eq([r, Nat.mul(r, r)], [], Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.P{Li.V{0n}, Li.V{1n}}}}, Li.P{Li.C{1n}, Li.P{Li.V{1n}, Li.T{Li.V{0n}}}}, {==})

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
      Li.eq([Nat.mul(r, r), r], [], Li.P{Li.C{1n}, Li.P{Li.T{Li.T{Li.V{0n}}}, Li.T{Li.T{Li.V{1n}}}}}, Li.P{Li.T{Li.T{Li.V{0n}}}, Li.P{Li.C{1n}, Li.T{Li.T{Li.V{1n}}}}}, {==})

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
      Li.le([Q.times2(p, b)], [Li.F{Li.C{1n}, Li.V{0n}}], Li.C{1n}, Li.T{Li.V{0n}}, (ih, {==}))

def fits.lt.pow(k: Nat, +m: Nat, +b: Nat, +hb: Dg.Eq(1n, b), h: Li.Le(1n+m, Q.times2(k, b))) -> Ne.Fits(k, m):
  match k:
    case 0n:
      +m0 = K.le.zero(m, (%Equal.sym(Nat, 1n, b, hb) : Li.Le(1n+m, _); h : Li.Le(m, 0n)))
      %Equal.sym(Nat, m, 0n, m0) : Ne.Fits(0n, _)
      {==}
    case 1n++p:
      +h1 = {(%Equal.sym(Nat, Nat.double(Q.times2(p, b)), Q.times2(1n+p, b), Q.times2.out(p, b)) : Li.Le(1n+m, _); h) : Li.Le(1n+m, Nat.double(Q.times2(p, b)))}
      +hh = K.lt.le(Q.half(m), Q.times2(p, b), D.lt.unbit(Q.odd(m), Q.half(m), Q.times2(p, b), (%Equal.sym(Nat, Q.bit(Q.odd(m), Q.half(m)), m, Q.halves(m)) : {Nat.is_lt(_, Nat.double(Q.times2(p, b))) == True{} : Bool}; K.le.lt(m, Nat.double(Q.times2(p, b)), h1))))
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

def Root.Res(n: Nat, +r: U32, +x: Nat, +f: Nat, +N: Nat) -> Data:
  Sigma<&2, &2, Nat, f2 => Sigma<&2, &2, Nat, x2 =>
    K.P2(
      K.P2({Pair.fst(U32, U32, Root.go(n, r, Gr.U(x), Gr.U(f))) == Gr.U(x2) : U32},
           {Pair.snd(U32, U32, Root.go(n, r, Gr.U(x), Gr.U(f))) == Gr.U(f2) : U32}),
      K.P2(Isqrt(N, f2, x2),
           K.P2(Ne.Fits(25n, f2), Ne.Fits(26n, x2))))>>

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
      %Equal.sym(U32, U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), U32.add(O.Left(Gr.U(f), 1n), r), 0)), Gr.U(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))), (%Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), True{}, hc) : {U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(_), U32.add(O.Left(Gr.U(f), 1n), r), 0)) == Gr.U(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))) : U32}; %Equal.sym(U32, O.Left(Gr.U(x), 1n), Gr.U(Nat.double(x)), Nu.left(1n, x)) : {U32.sub(_, U32.add(O.Left(Gr.U(f), 1n), r)) == Gr.U(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))) : U32}; %Equal.sym(U32, U32.add(O.Left(Gr.U(f), 1n), r), Gr.U(Nat.add(Nat.double(f), Q.times2(p, b))), root.go.eu(p, b, r, f, hr)) : {U32.sub(Gr.U(Nat.double(x)), _) == Gr.U(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))) : U32}; +e = K.le.sub(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.double(x), ge.nat.yes(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), ec)); %e : {U32.sub(Gr.U(_), Gr.U(Nat.add(Nat.double(f), Q.times2(p, b)))) == Gr.U(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))) : U32}; Gr.eq([Nat.add(Nat.double(f), Q.times2(p, b)), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))], [], Gr.G.s{Gr.G.n{Li.P{Li.V{0n}, Li.V{1n}}}, Gr.G.n{Li.V{0n}}}, Gr.G.n{Li.V{1n}}, {==}))) : Sigma<&2, &2, Nat, f3 => Sigma<&2, &2, Nat, x3 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(x3) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(f3) : U32}), K.P2(Isqrt(N, f3, x3), K.P2(Ne.Fits(25n, f3), Ne.Fits(26n, x3))))>>
      %Equal.sym(U32, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)), Gr.U(Nat.add(f, Q.times2(p, b))), (%Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), True{}, hc) : {U32.add(Gr.U(f), Me.Pick(Me.Bit(_), r, 0)) == Gr.U(Nat.add(f, Q.times2(p, b))) : U32}; %Equal.sym(U32, r, Gr.U(Q.times2(p, b)), hr) : {U32.add(Gr.U(f), _) == Gr.U(Nat.add(f, Q.times2(p, b))) : U32}; Equal.sym(U32, Gr.U(Nat.add(f, Q.times2(p, b))), U32.add(Gr.U(f), Gr.U(Q.times2(p, b))), Gr.nat(f, Q.times2(p, b))))) : Sigma<&2, &2, Nat, f3 => Sigma<&2, &2, Nat, x3 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))), _)) == Gr.U(x3) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))), _)) == Gr.U(f3) : U32}), K.P2(Isqrt(N, f3, x3), K.P2(Ne.Fits(25n, f3), Ne.Fits(26n, x3))))>>
      ih(Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))))(Nat.add(f, Q.times2(p, b)))((%Equal.sym(Nat, Nat.mul(Nat.add(f, Q.times2(p, b)), Nat.add(f, Q.times2(p, b))), Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)))), sq.step(f, Q.times2(p, b))) : Dg.Eq(Nat.add(_, Q.times2(p, Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))))), N); %mul.pow(p, b, Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), hb) : Dg.Eq(Nat.add(Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)))), _), N); %Equal.sym(Nat, Nat.add(Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)))), Nat.mul(Q.times2(p, b), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))))), Nat.add(Nat.mul(f, f), Nat.add(Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b))), Nat.mul(Q.times2(p, b), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))))), K.add.assoc(Nat.mul(f, f), Nat.mul(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b))), Nat.mul(Q.times2(p, b), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))))) : Dg.Eq(_, N); %mul.add.r(Q.times2(p, b), Nat.add(Nat.double(f), Q.times2(p, b)), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))) : Dg.Eq(Nat.add(Nat.mul(f, f), _), N); %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)))), Nat.double(x), K.le.sub(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.double(x), ge.nat.yes(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), ec))) : Dg.Eq(Nat.add(Nat.mul(f, f), Nat.mul(Q.times2(p, b), _)), N); %Equal.sym(Nat, Nat.mul(Q.times2(p, b), Nat.double(x)), Q.times2(p, Nat.double(x)), mul.pow(p, b, Nat.double(x), hb)) : Dg.Eq(Nat.add(Nat.mul(f, f), _), N); eq))( Li.le([Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)], [Li.F{Li.P{Li.C{1n}, Li.V{3n}}, Li.P{Li.T{Li.V{1n}}, Li.V{4n}}}, Li.F{Li.P{Li.C{1n}, Li.V{3n}}, Li.P{Li.T{Li.V{1n}}, Li.V{4n}}}, Li.F{Li.V{4n}, Li.T{Li.V{2n}}}, Li.F{Li.V{4n}, Li.T{Li.V{2n}}}, Li.F{Li.P{Li.P{Li.T{Li.V{1n}}, Li.V{2n}}, Li.V{0n}}, Li.T{Li.V{3n}}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.T{Li.P{Li.V{1n}, Li.V{2n}}}, Li.V{2n}}, (bx, (bx, (Li.eq.le(Li.Ev(Li.V{4n}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)]), Li.Ev(Li.T{Li.V{2n}}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)]), Li.flip(Li.T{Li.V{2n}}, Li.V{4n}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)], Q.times2.out(p, b))), (Li.eq.le(Li.Ev(Li.V{4n}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)]), Li.Ev(Li.T{Li.V{2n}}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)]), Li.flip(Li.T{Li.V{2n}}, Li.V{4n}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)], Q.times2.out(p, b))), (Li.eq.le(Li.Ev(Li.P{Li.P{Li.T{Li.V{1n}}, Li.V{2n}}, Li.V{0n}}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)]), Li.Ev(Li.T{Li.V{3n}}, [Nat.sub(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), f, Q.times2(p, b), x, Q.times2(1n+p, b)]), K.le.sub(Nat.add(Nat.double(f), Q.times2(p, b)), Nat.double(x), ge.nat.yes(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), ec))), {==})))))))( Li.le([f, Q.times2(p, b), Q.times2(25n, b), Q.times2(1n+p, b)], [Li.F{Li.P{Li.V{0n}, Li.V{3n}}, Li.V{2n}}, Li.F{Li.T{Li.V{1n}}, Li.V{3n}}], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{1n}}, Li.V{2n}, (bf, (Li.eq.le(Li.Ev(Li.T{Li.V{1n}}, [f, Q.times2(p, b), Q.times2(25n, b), Q.times2(1n+p, b)]), Li.Ev(Li.V{3n}, [f, Q.times2(p, b), Q.times2(25n, b), Q.times2(1n+p, b)]), Q.times2.out(p, b)), {==}))))
    case False{}:
      %Equal.sym(U32, U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), U32.add(O.Left(Gr.U(f), 1n), r), 0)), Gr.U(Nat.double(x)), (%Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), False{}, hc) : {U32.sub(O.Left(Gr.U(x), 1n), Me.Pick(Me.Bit(_), U32.add(O.Left(Gr.U(f), 1n), r), 0)) == Gr.U(Nat.double(x)) : U32}; %Equal.sym(U32, O.Left(Gr.U(x), 1n), Gr.U(Nat.double(x)), Nu.left(1n, x)) : {U32.sub(_, 0) == Gr.U(Nat.double(x)) : U32}; H.u32.sub.zero(Gr.U(Nat.double(x))))) : Sigma<&2, &2, Nat, f32 => Sigma<&2, &2, Nat, x32 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(x32) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), _, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)))) == Gr.U(f32) : U32}), K.P2(Isqrt(N, f32, x32), K.P2(Ne.Fits(25n, f32), Ne.Fits(26n, x32))))>>
      %Equal.sym(U32, U32.add(Gr.U(f), Me.Pick(Me.Bit(U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r))), r, 0)), Gr.U(f), (%Equal.sym(Bool, U32.is_ge(O.Left(Gr.U(x), 1n), U32.add(O.Left(Gr.U(f), 1n), r)), False{}, hc) : {U32.add(Gr.U(f), Me.Pick(Me.Bit(_), r, 0)) == Gr.U(f) : U32}; Gr.eq([f], [], Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{0}}, Gr.G.n{Li.V{0n}}, {==}))) : Sigma<&2, &2, Nat, f32 => Sigma<&2, &2, Nat, x32 => K.P2(K.P2({Pair.fst(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(Nat.double(x)), _)) == Gr.U(x32) : U32}, {Pair.snd(U32, U32, Root.go(p, U32.shrn(r, 1n), Gr.U(Nat.double(x)), _)) == Gr.U(f32) : U32}), K.P2(Isqrt(N, f32, x32), K.P2(Ne.Fits(25n, f32), Ne.Fits(26n, x32))))>>
      ih(Nat.double(x))(f)(eq)(ge.nat.no(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), ec))( Li.le([f, Q.times2(p, b), Q.times2(25n, b), Q.times2(1n+p, b)], [Li.F{Li.P{Li.V{0n}, Li.V{3n}}, Li.V{2n}}, Li.F{Li.T{Li.V{1n}}, Li.V{3n}}], Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}, (bf, (Li.eq.le(Li.Ev(Li.T{Li.V{1n}}, [f, Q.times2(p, b), Q.times2(25n, b), Q.times2(1n+p, b)]), Li.Ev(Li.V{3n}, [f, Q.times2(p, b), Q.times2(25n, b), Q.times2(1n+p, b)]), Q.times2.out(p, b)), {==}))))

def root.go.inv.zero(+r: U32, +N: Nat, +x: Nat, +f: Nat, +eq: Dg.Eq(Nat.add(Nat.mul(f, f), x), N),
  +le_x: Li.Le(x, Nat.double(f)), +ff: Ne.Fits(25n, f)) -> Root.Res(0n, r, x, f, N):
  (f, (x, (({==}, {==}), ((eq, le_x), (ff, N.fits.le(26n, x, Nat.double(f), le_x, Q.fits.double(f, 25n, ff)))))))

def root.go.inv(n: Nat, +b: Nat, +hb: Dg.Eq(1n, b), +r: U32, +N: Nat, +x: Nat, +f: Nat,
  +ln: Li.Le(n, 25n), +hr: StepR(n, b, r),
  +eq: Dg.Eq(Nat.add(Nat.mul(f, f), Q.times2(n, x)), N),
  +bx: Li.Le(1n+x, Nat.add(Nat.double(f), Q.times2(n, b))),
  +bf: Li.Le(Nat.add(f, Q.times2(n, b)), Q.times2(25n, b))) ->
  Root.Res(n, r, x, f, N):
  match n:
    case 0n:
      root.go.inv.zero(r, N, x, f, eq,
        Li.le([x, f, b], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.T{Li.V{1n}}, Li.V{2n}}}, Li.F{Li.V{2n}, Li.C{1n}}], Li.V{0n}, Li.T{Li.V{1n}}, (bx, (Li.eq.le(Li.Ev(Li.V{2n}, [x, f, b]), Li.Ev(Li.C{1n}, [x, f, b]), Li.flip(Li.C{1n}, Li.V{2n}, [x, f, b], hb)), {==}))),
        fits.lt.pow(25n, f, b, hb, Li.le([f, Q.times2(25n, b), b], [Li.F{Li.P{Li.V{0n}, Li.V{2n}}, Li.V{1n}}, Li.F{Li.C{1n}, Li.V{2n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (bf, (Li.eq.le(Li.Ev(Li.C{1n}, [f, Q.times2(25n, b), b]), Li.Ev(Li.V{2n}, [f, Q.times2(25n, b), b]), hb), {==})))))
    case 1n++p:
      root.go.step(Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))), p, b, hb, r, N, x, f, ln, hr, eq, bx, bf, {==},
        (%Equal.sym(U32, O.Left(Gr.U(x), 1n), Gr.U(Nat.double(x)), Nu.left(1n, x)) : {U32.is_ge(_, U32.add(O.Left(Gr.U(f), 1n), r)) == Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))) : Bool}; %Equal.sym(U32, U32.add(O.Left(Gr.U(f), 1n), r), Gr.U(Nat.add(Nat.double(f), Q.times2(p, b))), root.go.eu(p, b, r, f, hr)) : {U32.is_ge(Gr.U(Nat.double(x)), _) == Nat.is_ge(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b))) : Bool}; Nu.ge(Nat.double(x), Nat.add(Nat.double(f), Q.times2(p, b)), Nu.small(27n, Nat.double(x), {==}, Q.fits.double(x, 26n, fits.lt.pow(26n, x, b, hb, Li.le([x, Q.times2(26n, b), f, Q.times2(1n+p, b), Q.times2(25n, b)], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.T{Li.V{2n}}, Li.V{3n}}}, Li.F{Li.P{Li.V{2n}, Li.V{3n}}, Li.V{4n}}, Li.F{Li.P{Li.V{2n}, Li.V{3n}}, Li.V{4n}}, Li.F{Li.T{Li.V{4n}}, Li.V{1n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (bx, (bf, (bf, (Li.eq.le(Li.Ev(Li.T{Li.V{4n}}, [x, Q.times2(26n, b), f, Q.times2(1n+p, b), Q.times2(25n, b)]), Li.Ev(Li.V{1n}, [x, Q.times2(26n, b), f, Q.times2(1n+p, b), Q.times2(25n, b)]), Q.times2.out(25n, b)), {==})))))))), Nu.small(26n, Nat.add(Nat.double(f), Q.times2(p, b)), {==}, fits.lt.pow(26n, Nat.add(Nat.double(f), Q.times2(p, b)), b, hb, Li.le([f, Q.times2(p, b), Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)], [Li.F{Li.P{Li.V{0n}, Li.V{3n}}, Li.V{4n}}, Li.F{Li.P{Li.V{0n}, Li.V{3n}}, Li.V{4n}}, Li.F{Li.T{Li.V{1n}}, Li.V{3n}}, Li.F{Li.C{1n}, Li.V{1n}}, Li.F{Li.T{Li.V{4n}}, Li.V{2n}}], Li.P{Li.C{1n}, Li.P{Li.T{Li.V{0n}}, Li.V{1n}}}, Li.V{2n}, (bf, (bf, (Li.eq.le(Li.Ev(Li.T{Li.V{1n}}, [f, Q.times2(p, b), Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), Li.Ev(Li.V{3n}, [f, Q.times2(p, b), Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), Q.times2.out(p, b)), (pow.pos(p, b, hb), (Li.eq.le(Li.Ev(Li.T{Li.V{4n}}, [f, Q.times2(p, b), Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), Li.Ev(Li.V{2n}, [f, Q.times2(p, b), Q.times2(26n, b), Q.times2(1n+p, b), Q.times2(25n, b)]), Q.times2.out(25n, b)), {==})))))))))),
        +x1 => +f1 => eq1 => bx1 => bf1 =>
          root.go.inv(p, b, hb, U32.shrn(r, 1n), N, x1, f1, Li.le([p], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{25n}}], Li.V{0n}, Li.C{25n}, (ln, {==})), By.nat(p, p2 => @+lp: Li.Le(p2, 24n) -> @+hr2: {r == Gr.U(Q.times2(p2, b)) : U32} -> StepR(p2, b, U32.shrn(r, 1n)), +lp => +hr2 => Unit{}, +q => +lp => +hr2 => (%Equal.sym(U32, r, Gr.U(Q.times2(1n+q, b)), hr2) : {U32.shrn(_, 1n) == Gr.U(Q.times2(q, b)) : U32}; %Equal.sym(U32, O.Right(Gr.U(Q.times2(1n+q, b)), 1n), Gr.U(Q.half(Q.times2(1n+q, b))), Nu.right(1n, Q.times2(1n+q, b), Nu.small(1n+(1n+q), Q.times2(1n+q, b), Li.le([(1n+q)], [Li.F{Li.V{0n}, Li.C{31n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{32n}, (Li.le([q], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{24n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{31n}, (lp, {==})), {==})), (%K.add.comm(1n+q, 1n) : Ne.Fits(_, Q.times2(1n+q, b)); D.fits.times2(1n+q, 1n, b, (%hb : Ne.Fits(1n, _); {==})))))) : {_ == Gr.U(Q.times2(q, b)) : U32}; %Q.times2.out(q, b) : {Gr.U(Q.half(_)) == Gr.U(Q.times2(q, b)) : U32}; Equal.cong(Nat, U32, z => Gr.U(z), Q.half(Nat.double(Q.times2(q, b))), Q.times2(q, b), Dg.half.double(Q.times2(q, b)))))(ln)(hr), eq1, bx1, bf1))

# Spec Float.isqrt correctness
# ----------------------------

def shl.put.nat(b: Bool, +n: Nat, +a: Nat) -> {Word.shl.put(n, b, N.from(n, a)) == N.from(n, Q.bit(b, a)) : Word(n)}:
  match b:
    case False{}:
      Equal.trans(Word(n), Word.shl.put(n, b, N.from(n, a)), Word.shl(n, N.from(n, a)), N.from(n, Nat.double(a)),
        Equal.sym(Word(n), Word.shl(n, N.from(n, a)), Word.shl.put(n, b, N.from(n, a)), Q.shl.put(n, N.from(n, a))),
        Q.shl.one(n, a))
    case True{}:
      %Equal.sym(Word(n), Word.shl.put(n, b, N.from(n, a)), Word.adc(n, N.from(n, a), N.from(n, a), False{}, b), Q.same.add(n, N.from(n, a), b)) :
        {_ == Word.inc(n, N.from(n, Nat.double(a))) : Word(n)}
      %Equal.sym(Word(n), Word.adc(n, N.from(n, a), N.from(n, a), False{}, b), Word.inc(n, Word.adc(n, N.from(n, a), N.from(n, a), False{}, False{})), N.adc.inc(n, N.from(n, a), N.from(n, a))) :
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
      Li.le([a, c], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{0n}, Li.V{1n}}], Li.T{Li.V{0n}}, Li.P{Li.C{1n}, Li.T{Li.V{1n}}}, (h, (h, {==})))
    case True{}:
      Li.le([a, c], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{0n}, Li.V{1n}}], Li.P{Li.C{1n}, Li.T{Li.V{0n}}}, Li.P{Li.C{1n}, Li.T{Li.V{1n}}}, (h, (h, {==})))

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
  (Q.bit(True{}, r), (Nat.sub(v, c), ((%Equal.sym(Word(n), Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))), N.from(n, v), ev) : {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), Word.sub(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r)))), _)} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}; %Equal.sym(Word(n), Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))), N.from(n, c), ec) : {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, N.from(n, v), _)), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, N.from(n, v), _)), Word.sub(n, N.from(n, v), _), N.from(n, v))} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}; %Equal.sym(Bool, Cmp.is_ge(Word.cmp(n, N.from(n, v), N.from(n, c))), True{}, wge) : {Tuple{Word.shl.put(n, _, N.from(n, r)), Bool.pick(Word(n), _, Word.sub(n, N.from(n, v), N.from(n, c)), N.from(n, v))} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}; %Equal.sym(Word(n), Word.shl.put(n, True{}, N.from(n, r)), N.from(n, Q.bit(True{}, r)), shl.put.nat(True{}, n, r)) : {Tuple{_, Word.sub(n, N.from(n, v), N.from(n, c))} == (N.from(n, Q.bit(True{}, r)), N.from(n, Nat.sub(v, c))) : Word(n) & Word(n)}; Equal.cong(Word(n), Word(n) & Word(n), w => (N.from(n, Q.bit(True{}, r)), w), Word.sub(n, N.from(n, v), N.from(n, c)), N.from(n, Nat.sub(v, c)), N.sub.le(v, c, n, le_cv))),
    (((%Equal.sym(Nat, Nat.mul(Q.bit(True{}, r), Q.bit(True{}, r)), Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Q.bit(True{}, Nat.double(r))), sq.bit(True{}, r)) : Dg.Eq(Nat.add(_, Nat.sub(v, c)), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))); %Equal.sym(Nat, Q.bit(True{}, Nat.double(r)), c, hc) : Dg.Eq(Nat.add(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), _), Nat.sub(v, c)), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))); %Equal.sym(Nat, Nat.add(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), c), Nat.sub(v, c)), Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), Nat.add(c, Nat.sub(v, c))), K.add.assoc(Nat.double(Nat.double(Nat.mul(r, r))), c, Nat.sub(v, c))) : Dg.Eq(_, Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))); %Equal.sym(Nat, Nat.add(c, Nat.sub(v, c)), v, K.le.sub(c, v, le_cv)) : Dg.Eq(Nat.add(Nat.double(Nat.double(Nat.mul(r, r))), _), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))); ehi),
      Li.le([Nat.sub(v, c), r, v], [Li.F{Li.V{2n}, Li.P{Li.C{1n}, Li.T{Li.P{Li.C{1n}, Li.T{Li.T{Li.V{1n}}}}}}}, Li.F{Li.P{Li.P{Li.C{1n}, Li.T{Li.T{Li.V{1n}}}}, Li.V{0n}}, Li.V{2n}}], Li.V{0n}, Li.T{Li.P{Li.C{1n}, Li.T{Li.V{1n}}}}, (lv, (Li.eq.le(Li.Ev(Li.P{Li.P{Li.C{1n}, Li.T{Li.T{Li.V{1n}}}}, Li.V{0n}}, [Nat.sub(v, c), r, v]), Li.Ev(Li.V{2n}, [Nat.sub(v, c), r, v]), (%Equal.sym(Nat, Q.bit(True{}, Nat.double(r)), c, hc) : Dg.Eq(Nat.add(_, Nat.sub(v, c)), v); K.le.sub(c, v, le_cv))), {==})))),
     Q.fits.bit(True{}, r, p, fr)))))

def fits.more.le(+a: Nat, +b: Nat, +m: Nat, +l: Li.Le(a, b), h: Ne.Fits(a, m)) -> Ne.Fits(b, m):
  %K.le.sub(a, b, l) : Ne.Fits(_, m)
  N.fits.more(a, Nat.sub(b, a), m, h)

def isqrt.step.go(+p: Nat, +n: Nat, +b0: Bool, +b1: Bool, +hi: Word(Nat.double(p)), +l: Li.Le(3n+p, n), ih: Isqrt.Spec(p, n, hi)) ->
  Isqrt.Spec(1n+p, n, WCon{b0, WCon{b1, hi}}):
  (+r, ih1) = ih
  (+t, ih2) = ih1
  (+eqw, ih3) = ih2
  (isq, +fr) = ih3
  (+e0, +l0) = isq
  %Equal.sym(Word(n) & Word(n), Fl.Float.isqrt(p, n, hi), (N.from(n, r), N.from(n, t)), eqw) : Sigma<&2, &2, Nat, r2 => Sigma<&2, &2, Nat, t2 => K.P2({Fl.Float.isqrt.step(n, b0, b1, _) == (N.from(n, r2), N.from(n, t2)) : Word(n) & Word(n)}, K.P2(Isqrt(N.to(2n+Nat.double(p), WCon{b0, WCon{b1, hi}}), r2, t2), Ne.Fits(1n+p, r2)))>>
  %Equal.sym(Nat, N.to(2n+Nat.double(p), WCon{b0, WCon{b1, hi}}), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))), (%Equal.sym(Nat, N.to(2n+Nat.double(p), WCon{b0, WCon{b1, hi}}), Q.bit(b0, N.to(1n+Nat.double(p), WCon{b1, hi})), Q.to.bit(1n+Nat.double(p), b0, WCon{b1, hi})) : Dg.Eq(_, Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))); Equal.cong(Nat, Nat, z => Q.bit(b0, z), N.to(1n+Nat.double(p), WCon{b1, hi}), Q.bit(b1, N.to(Nat.double(p), hi)), Q.to.bit(Nat.double(p), b1, hi)))) : Sigma<&2, &2, Nat, r2 => Sigma<&2, &2, Nat, t2 => K.P2({Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, r2), N.from(n, t2)) : Word(n) & Word(n)}, K.P2(Isqrt(_, r2, t2), Ne.Fits(1n+p, r2)))>>
  By.bool.of(Nat.is_ge(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r))), ge => @+wge: {Cmp.is_ge(Word.cmp(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), N.from(n, Q.bit(True{}, Nat.double(r))))) == ge : Bool} -> Sigma<&2, &2, Nat, r22 => Sigma<&2, &2, Nat, t22 => K.P2({Fl.Float.isqrt.step(n, b0, b1, (N.from(n, r), N.from(n, t))) == (N.from(n, r22), N.from(n, t22)) : Word(n) & Word(n)}, K.P2(Isqrt(Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi))), r22, t22), Ne.Fits(1n+p, r22)))>>, +ege => +wge => isqrt.step.t(p, n, b0, b1, hi, r, t, Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), fr, isqrt.step.ev(n, b0, b1, t), isqrt.step.ec(n, r), isqrt.step.ehi(p, b0, b1, hi, r, t, e0), bit.le(b0, Q.bit(b1, t), 1n+Nat.double(Nat.double(r)), bit.le(b1, t, Nat.double(r), l0)), {==}, ge.nat.yes(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), ege), wge), +ege => +wge => (Q.bit(False{}, r), (Q.bit(b0, Q.bit(b1, t)), ((%Equal.sym(Word(n), Word.shl.put(n, b0, Word.shl.put(n, b1, N.from(n, t))), N.from(n, Q.bit(b0, Q.bit(b1, t))), isqrt.step.ev(n, b0, b1, t)) : {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))))), Word.sub(n, _, Word.shl.put(n, True{}, Word.shl(n, N.from(n, r)))), _)} == (N.from(n, Q.bit(False{}, r)), N.from(n, Q.bit(b0, Q.bit(b1, t)))) : Word(n) & Word(n)}; %Equal.sym(Word(n), Word.shl.put(n, True{}, Word.shl(n, N.from(n, r))), N.from(n, Q.bit(True{}, Nat.double(r))), isqrt.step.ec(n, r)) : {Tuple{Word.shl.put(n, Cmp.is_ge(Word.cmp(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), _)), N.from(n, r)), Bool.pick(Word(n), Cmp.is_ge(Word.cmp(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), _)), Word.sub(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), _), N.from(n, Q.bit(b0, Q.bit(b1, t))))} == (N.from(n, Q.bit(False{}, r)), N.from(n, Q.bit(b0, Q.bit(b1, t)))) : Word(n) & Word(n)}; %Equal.sym(Bool, Cmp.is_ge(Word.cmp(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), N.from(n, Q.bit(True{}, Nat.double(r))))), False{}, wge) : {Tuple{Word.shl.put(n, _, N.from(n, r)), Bool.pick(Word(n), _, Word.sub(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), N.from(n, Q.bit(True{}, Nat.double(r)))), N.from(n, Q.bit(b0, Q.bit(b1, t))))} == (N.from(n, Q.bit(False{}, r)), N.from(n, Q.bit(b0, Q.bit(b1, t)))) : Word(n) & Word(n)}; Equal.cong(Word(n), Word(n) & Word(n), w => (w, N.from(n, Q.bit(b0, Q.bit(b1, t)))), Word.shl.put(n, False{}, N.from(n, r)), N.from(n, Q.bit(False{}, r)), shl.put.nat(False{}, n, r))), (((%Equal.sym(Nat, Nat.mul(Q.bit(False{}, r), Q.bit(False{}, r)), Nat.double(Nat.double(Nat.mul(r, r))), sq.bit(False{}, r)) : Dg.Eq(Nat.add(_, Q.bit(b0, Q.bit(b1, t))), Q.bit(b0, Q.bit(b1, N.to(Nat.double(p), hi)))); isqrt.step.ehi(p, b0, b1, hi, r, t, e0)), Li.le([Q.bit(b0, Q.bit(b1, t)), r], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.P{Li.C{1n}, Li.T{Li.T{Li.V{1n}}}}}], Li.V{0n}, Li.T{Li.T{Li.V{1n}}}, (ge.nat.no(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), ege), {==}))), Q.fits.bit(False{}, r, p, fr))))))(Equal.cong(Cmp, Bool, c => Cmp.is_ge(c), Word.cmp(n, N.from(n, Q.bit(b0, Q.bit(b1, t))), N.from(n, Q.bit(True{}, Nat.double(r)))), Nat.cmp(Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r))), Q.cmp(n, Q.bit(b0, Q.bit(b1, t)), Q.bit(True{}, Nat.double(r)), fits.more.le(3n+p, n, Q.bit(b0, Q.bit(b1, t)), l, Q.fits.bit(b0, Q.bit(b1, t), 2n+p, Q.fits.bit(b1, t, 1n+p, N.fits.le(1n+p, t, Nat.double(r), l0, Q.fits.double(r, p, fr))))), fits.more.le(2n+p, n, Q.bit(True{}, Nat.double(r)), Li.le([p, n], [Li.F{Li.P{Li.C{3n}, Li.V{0n}}, Li.V{1n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.V{1n}, (l, {==})), Q.fits.bit(True{}, Nat.double(r), 1n+p, Q.fits.double(r, p, fr))))))

def isqrt.spec(k: Nat, +n: Nat, x: Word(Nat.double(k)), +l: Li.Le(2n+k, n)) -> Isqrt.Spec(k, n, x):
  match k x:
    case 0n WNil{}:
      (0n, (0n, ({==}, (({==}, {==}), {==}))))
    case 1n++p WCon{+b0, WCon{+b1, +hi}}:
      isqrt.step.go(p, n, b0, b1, hi, l, isqrt.spec(p, n, hi, Li.le([p, n], [Li.F{Li.P{Li.C{3n}, Li.V{0n}}, Li.V{1n}}], Li.P{Li.C{2n}, Li.V{0n}}, Li.V{1n}, (l, {==}))))

def lt.of.sq.lt(+a: Nat, +b: Nat, h: Li.Le(1n+Nat.mul(a, a), Nat.mul(b, b))) -> Li.Le(1n+a, b):
  By.bool.of(Nat.is_lt(a, b), c => Li.Le(1n+a, b), e => K.lt.le(a, b, e), e => (+le = K.lt.not(a, b, e); +sq = mul.mono(b, a, b, a, le, le); K.ff(Li.Le(1n+a, b), Li.le([Nat.mul(a, a), Nat.mul(b, b)], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.F{Li.V{1n}, Li.V{0n}}], Li.C{1n}, Li.C{0n}, (h, (sq, {==}))))))

def le.of.sq.le(+a: Nat, +b: Nat, h: Li.Le(Nat.mul(a, a), Nat.mul(b, b))) -> Li.Le(a, b):
  By.bool.of(Nat.is_lt(b, a), c => Li.Le(a, b), e => (+lt = K.lt.le(b, a, e); +sq = mul.mono(1n+b, a, 1n+b, a, lt, lt); +es = sq.succ(b); K.ff(Li.Le(a, b), Li.le([Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b], [Li.F{Li.V{0n}, Li.V{1n}}, Li.F{Li.V{2n}, Li.V{0n}}, Li.F{Li.P{Li.C{1n}, Li.P{Li.V{1n}, Li.T{Li.V{3n}}}}, Li.V{2n}}], Li.C{1n}, Li.C{0n}, (h, (sq, (Li.eq.le(Li.Ev(Li.P{Li.C{1n}, Li.P{Li.V{1n}, Li.T{Li.V{3n}}}}, [Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b]), Li.Ev(Li.V{2n}, [Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b]), Li.flip(Li.V{2n}, Li.P{Li.C{1n}, Li.P{Li.V{1n}, Li.T{Li.V{3n}}}}, [Nat.mul(a, a), Nat.mul(b, b), Nat.mul(1n+b, 1n+b), b], es)), {==})))))), e => K.lt.not(b, a, e))

def isqrt.between(+N: Nat, +r: Nat, +t: Nat, +a: Nat, +b: Nat, h: Isqrt(N, r, t), lo: Li.Le(Nat.mul(a, a), N), hi: Li.Le(1n+N, Nat.mul(b, b))) ->
  K.P2(Li.Le(a, r), Li.Le(1n+r, b)):
  (+eq, le) = h
  +es = sq.succ(r)
  +h1 = lt.of.sq.lt(a, 1n+r,
    Li.le([Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r], [Li.F{Li.V{0n}, Li.V{2n}}, Li.F{Li.V{2n}, Li.P{Li.V{3n}, Li.V{4n}}}, Li.F{Li.V{4n}, Li.T{Li.V{5n}}}, Li.F{Li.P{Li.C{1n}, Li.P{Li.V{3n}, Li.T{Li.V{5n}}}}, Li.V{1n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (lo, (Li.eq.le(Li.Ev(Li.V{2n}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.Ev(Li.P{Li.V{3n}, Li.V{4n}}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.flip(Li.P{Li.V{3n}, Li.V{4n}}, Li.V{2n}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r], eq)), (le, (Li.eq.le(Li.Ev(Li.P{Li.C{1n}, Li.P{Li.V{3n}, Li.T{Li.V{5n}}}}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.Ev(Li.V{1n}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r]), Li.flip(Li.V{1n}, Li.P{Li.C{1n}, Li.P{Li.V{3n}, Li.T{Li.V{5n}}}}, [Nat.mul(a, a), Nat.mul(1n+r, 1n+r), N, Nat.mul(r, r), t, r], es)), {==}))))))
  +h2 = lt.of.sq.lt(r, b,
    Li.le([Nat.mul(r, r), Nat.mul(b, b), t, N], [Li.F{Li.P{Li.V{0n}, Li.V{2n}}, Li.V{3n}}, Li.F{Li.P{Li.C{1n}, Li.V{3n}}, Li.V{1n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (Li.eq.le(Li.Ev(Li.P{Li.V{0n}, Li.V{2n}}, [Nat.mul(r, r), Nat.mul(b, b), t, N]), Li.Ev(Li.V{3n}, [Nat.mul(r, r), Nat.mul(b, b), t, N]), eq), (hi, {==}))))
  (h1, h2)

def halved.between(+k: Nat, +a: Nat, +m: Nat, lo: Li.Le(Q.times2(k, a), m), hi: Li.Le(1n+m, Q.times2(k, 1n+a))) -> Dg.Eq(Q.halved(k, m), a):
  +lb = {(%Dg.halved.times2(k, a) : Li.Le(_, Q.halved(k, m)); Dg.halved.mono(k, Q.times2(k, a), m, lo)) : Li.Le(a, Q.halved(k, m))}
  +ub = By.bool.of(Nat.is_lt(a, Q.halved(k, m)), c => Li.Le(Q.halved(k, m), a), e => (+lt = K.lt.le(a, Q.halved(k, m), e); +t1 = D.times2.le(k, 1n+a, Q.halved(k, m), lt); +t2 = Ro.back.le(k, m); K.ff(Li.Le(Q.halved(k, m), a), Li.le([m, Q.times2(k, 1n+a), Q.times2(k, Q.halved(k, m))], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}}, Li.F{Li.V{1n}, Li.V{2n}}, Li.F{Li.V{2n}, Li.V{0n}}], Li.C{1n}, Li.C{0n}, (hi, (t1, (t2, {==})))))), e => K.lt.not(a, Q.halved(k, m), e))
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

def pow2.fits(p: Bool, +k: Nat, +g0: Nat, h: Ne.Fits(k, g0)) -> Ne.Fits(1n+k, Q.times2(Fi.One(p), g0)):
  match p:
    case False{}:
      %(Li.eq([k], [], Li.P{Li.V{0n}, Li.C{1n}}, Li.P{Li.C{1n}, Li.V{0n}}, {==})) : Ne.Fits(_, g0)
      N.fits.more(k, 1n, g0, h)
    case True{}:
      Q.fits.double(g0, k, h)

def isqrt.scale.bounds(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat, +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(s), N), r, t)) ->
  K.P2(Li.Le(Q.times2(s, f), r), Li.Le(1n+r, Q.times2(s, 1n+f))):
  (+ef, lf) = hf
  isqrt.between(Q.times2(Nat.double(s), N), r, t, Q.times2(s, f), Q.times2(s, 1n+f), hr,
    (%Equal.sym(Nat, Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), Nat.mul(f, f)), sq.times2(s, f)) : Li.Le(_, Q.times2(Nat.double(s), N)); D.times2.le(Nat.double(s), Nat.mul(f, f), N, Li.le([Nat.mul(f, f), N, x], [Li.F{Li.P{Li.V{0n}, Li.V{2n}}, Li.V{1n}}], Li.V{0n}, Li.V{1n}, (Li.eq.le(Li.Ev(Li.P{Li.V{0n}, Li.V{2n}}, [Nat.mul(f, f), N, x]), Li.Ev(Li.V{1n}, [Nat.mul(f, f), N, x]), ef), {==})))), (%Equal.sym(Nat, Nat.mul(Q.times2(s, 1n+f), Q.times2(s, 1n+f)), Q.times2(Nat.double(s), Nat.mul(1n+f, 1n+f)), sq.times2(s, 1n+f)) : Li.Le(1n+Q.times2(Nat.double(s), N), _); K.le.trans(1n+Q.times2(Nat.double(s), N), Q.times2(Nat.double(s), 1n+N), Q.times2(Nat.double(s), Nat.mul(1n+f, 1n+f)), times2.succ(Nat.double(s), N), D.times2.le(Nat.double(s), 1n+N, Nat.mul(1n+f, 1n+f), Li.le([N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f], [Li.F{Li.V{0n}, Li.P{Li.V{2n}, Li.V{3n}}}, Li.F{Li.V{3n}, Li.T{Li.V{4n}}}, Li.F{Li.P{Li.C{1n}, Li.P{Li.V{2n}, Li.T{Li.V{4n}}}}, Li.V{1n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.V{1n}, (Li.eq.le(Li.Ev(Li.V{0n}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.Ev(Li.P{Li.V{2n}, Li.V{3n}}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.flip(Li.P{Li.V{2n}, Li.V{3n}}, Li.V{0n}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f], ef)), (lf, (Li.eq.le(Li.Ev(Li.P{Li.C{1n}, Li.P{Li.V{2n}, Li.T{Li.V{4n}}}}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.Ev(Li.V{1n}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f]), Li.flip(Li.V{1n}, Li.P{Li.C{1n}, Li.P{Li.V{2n}, Li.T{Li.V{4n}}}}, [N, Nat.mul(1n+f, 1n+f), Nat.mul(f, f), x, f], sq.succ(f))), {==}))))))))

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
    lose.odd(sp, Dg.Jam(b, r)), (%Equal.sym(Bool, Q.odd(Dg.Jam(b, r)), Bool.or(b, Q.odd(r)), Dg.jam.odd(b, r)) : {Bool.or(_, Dg.Lost(sp, Q.half(Dg.Jam(b, r)))) == Bool.or(b, Bool.or(Q.odd(r), Dg.Lost(sp, Q.half(r)))) : Bool}; %Equal.sym(Nat, Q.half(Dg.Jam(b, r)), Q.half(r), Dg.half.jam(b, r)) : {Bool.or(Bool.or(b, Q.odd(r)), Dg.Lost(sp, _)) == Bool.or(b, Bool.or(Q.odd(r), Dg.Lost(sp, Q.half(r)))) : Bool}; Dg.or.assoc(b, Q.odd(r), Dg.Lost(sp, Q.half(r)))))

def add.cancel.l(c: Nat, +a: Nat, +b: Nat, h: Dg.Eq(Nat.add(c, a), Nat.add(c, b))) -> Dg.Eq(a, b):
  match c:
    case 0n:
      h
    case 1n+p:
      add.cancel.l(p, a, b, K.succ.inj(Nat.add(p, a), Nat.add(p, b), h))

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
  +e1 = Ro.lost(s, Q.times2(s, f))
  +e2 = {(%Dg.halved.times2(s, f) : {Nat.is_eq(Q.times2(s, _), Q.times2(s, f)) == Bool.not(Dg.Lost(s, Q.times2(s, f))) : Bool}; e1) : {Nat.is_eq(Q.times2(s, f), Q.times2(s, f)) == Bool.not(Dg.Lost(s, Q.times2(s, f))) : Bool}}
  K.not.t(Dg.Lost(s, Q.times2(s, f)), Equal.sym(Bool, True{}, Bool.not(Dg.Lost(s, Q.times2(s, f))), Equal.trans(Bool, True{}, Nat.is_eq(Q.times2(s, f), Q.times2(s, f)), Bool.not(Dg.Lost(s, Q.times2(s, f))), Equal.sym(Bool, Nat.is_eq(Q.times2(s, f), Q.times2(s, f)), True{}, K.eq.refl(Q.times2(s, f))), e2)))

def odd.match.t(+s: Nat, +N: Nat, +f: Nat, +x: Nat, +r: Nat, +t: Nat,
  +hf: Isqrt(N, f, x), +hr: Isqrt(Q.times2(Nat.double(s), N), r, t),
  +eNN: Dg.Eq(Nat.add(Nat.mul(r, r), t), Nat.mul(Q.times2(s, f), Q.times2(s, f)))) ->
  {Bool.or(Bool.not(Nat.is_eq(t, 0n)), Dg.Lost(s, r)) == False{} : Bool}:
  odd.match.t.fin(s, f, r, t, eNN,
    Li.le.eq(r, Q.times2(s, f),
      le.of.sq.le(r, Q.times2(s, f), Li.le([Nat.mul(r, r), Nat.mul(Q.times2(s, f), Q.times2(s, f)), t], [Li.F{Li.P{Li.V{0n}, Li.V{2n}}, Li.V{1n}}], Li.V{0n}, Li.V{1n}, (Li.eq.le(Li.Ev(Li.P{Li.V{0n}, Li.V{2n}}, [Nat.mul(r, r), Nat.mul(Q.times2(s, f), Q.times2(s, f)), t]), Li.Ev(Li.V{1n}, [Nat.mul(r, r), Nat.mul(Q.times2(s, f), Q.times2(s, f)), t]), eNN), {==}))),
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
      {\{False: _ => +hf2 => +hr2 => +ebt2 => +ebl2 => {==}; \{True: \{True: +hf2 => +hr2 => +ebt2 => +ebl2 => {==}; \{False: \{Tuple: +ef2 => _ => \{Tuple: +er2 => _ => +ebt2 => +ebl2 => K.ft({False{} == True{} : Bool}, (%Equal.sym(Nat, 0n, x, add.cancel.l(Nat.mul(f, f), 0n, x, Equal.trans(Nat, Nat.add(Nat.mul(f, f), 0n), Nat.mul(f, f), Nat.add(Nat.mul(f, f), x), K.add.zero(Nat.mul(f, f)), (%Dg.halved.times2(Nat.double(s), Nat.mul(f, f)) : Dg.Eq(_, Nat.add(Nat.mul(f, f), x)); %Dg.halved.times2(Nat.double(s), Nat.add(Nat.mul(f, f), x)) : Dg.Eq(Q.halved(Nat.double(s), Q.times2(Nat.double(s), Nat.mul(f, f))), _); Equal.cong(Nat, Nat, z2 => Q.halved(Nat.double(s), z2), Q.times2(Nat.double(s), Nat.mul(f, f)), Q.times2(Nat.double(s), Nat.add(Nat.mul(f, f), x)), Equal.trans(Nat, Q.times2(Nat.double(s), Nat.mul(f, f)), Q.times2(Nat.double(s), N), Q.times2(Nat.double(s), Nat.add(Nat.mul(f, f), x)), Equal.trans(Nat, Q.times2(Nat.double(s), Nat.mul(f, f)), Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), N), Equal.sym(Nat, Nat.mul(Q.times2(s, f), Q.times2(s, f)), Q.times2(Nat.double(s), Nat.mul(f, f)), sq.times2(s, f)), Equal.trans(Nat, Nat.mul(Q.times2(s, f), Q.times2(s, f)), Nat.mul(r, r), Q.times2(Nat.double(s), N), Equal.cong(Nat, Nat, z3 => Nat.mul(z3, z3), Q.times2(s, f), r, Equal.trans(Nat, Q.times2(s, f), Q.times2(s, Q.halved(s, r)), r, Equal.cong(Nat, Nat, z3 => Q.times2(s, z3), f, Q.halved(s, r), Equal.sym(Nat, Q.halved(s, r), f, hq)), K.eq.nat(Q.times2(s, Q.halved(s, r)), r, (%ebl2 : {Nat.is_eq(Q.times2(s, Q.halved(s, r)), r) == Bool.not(_) : Bool}; Ro.lost(s, r))))), Equal.trans(Nat, Nat.mul(r, r), Nat.add(Nat.mul(r, r), 0n), Q.times2(Nat.double(s), N), Equal.sym(Nat, Nat.add(Nat.mul(r, r), 0n), Nat.mul(r, r), K.add.zero(Nat.mul(r, r))), (%K.eq.nat(t, 0n, ebt2) : Dg.Eq(Nat.add(Nat.mul(r, r), _), Q.times2(Nat.double(s), N)); er2)))), Equal.cong(Nat, Nat, z3 => Q.times2(Nat.double(s), z3), N, Nat.add(Nat.mul(f, f), x), Equal.sym(Nat, Nat.add(Nat.mul(f, f), x), N, ef2)))))))) : {Nat.is_eq(_, 0n) == False{} : Bool}; ezx : {True{} == False{} : Bool})); \{}}; \{}}; \{}}}; \{}}} : @bt2: Bool -> @bl2: Bool -> @+hf2: Isqrt(N, f, x) -> @+hr2: Isqrt(Q.times2(Nat.double(s), N), r, t) -> @+ebt2: {Nat.is_eq(t, 0n) == bt2 : Bool} -> @+ebl2: {Dg.Lost(s, r) == bl2 : Bool} -> {Bool.or(Bool.not(bt2), bl2) == True{} : Bool}}(Nat.is_eq(t, 0n), Dg.Lost(s, r), hf, hr, {==}, {==})

def digits.eq.of(+L: Nat, +f: Nat, +b: Bool, eh: Dg.Eq(Q.half(L), f), eo: {Q.odd(L) == b : Bool}) ->
  Dg.Eq(L, Q.bit(b, f)):
  %Q.halves(L) : Dg.Eq(_, Q.bit(b, f))
  %Equal.sym(Bool, Q.odd(L), b, eo) : Dg.Eq(Q.bit(_, Q.half(L)), Q.bit(b, f))
  Equal.cong(Nat, Nat, z => Q.bit(b, z), Q.half(L), f, eh)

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

def add65337.bit(b: Bool, +t: Word(31n)) -> {U32.and(U32.add(U32{WCon{b, t}}, 65337), 1) == Me.Bit(Bool.not(b)) : U32}:
  match b:
    case False{}:
      +u = Sd.Word.high(1n, 31n, Me.Word.of(65337))
      Equal.cong(Word(31n), U32, w => U32{WCon{True{}, w}}, Word.and(31n, Word.adc(31n, t, u, b, b), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, Word.adc(31n, t, u, b, b)))
    case True{}:
      +u = Sd.Word.high(1n, 31n, Me.Word.of(65337))
      Equal.cong(Word(31n), U32, w => U32{WCon{False{}, w}}, Word.and(31n, Word.adc(31n, t, u, False{}, b), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, Word.adc(31n, t, u, False{}, b)))

def half.le.odd(a: Nat, b: Nat, h: Li.Le(Nat.double(a), 1n+Nat.double(b))) -> Li.Le(a, b):
  match a b:
    case 0n +b0:
      K.le.of_zero(b0)
    case 1n++p 0n:
      K.ff(Li.Le(1n+p, 0n), h)
    case 1n+p 1n+q:
      half.le.odd(p, q, h)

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

def qsmall.even(+e: Nat) -> Dg.Eq(Nat.double(Q.half(Nat.add(e, Fi.One(Q.odd(e))))), Nat.add(e, Fi.One(Q.odd(e)))):
  %Q.halves(e) : Dg.Eq(Nat.double(Q.half(Nat.add(_, Fi.One(Q.odd(e))))), Nat.add(_, Fi.One(Q.odd(e))))
  By.bool(Q.odd(e), b => Dg.Eq(Nat.double(Q.half(Nat.add(Q.bit(b, Q.half(e)), Fi.One(b)))), Nat.add(Q.bit(b, Q.half(e)), Fi.One(b))), (%Equal.sym(Nat, Nat.add(1n+Nat.double(Q.half(e)), 1n), 2n+Nat.double(Q.half(e)), Li.eq([Q.half(e)], [], Li.P{Li.P{Li.C{1n}, Li.T{Li.V{0n}}}, Li.C{1n}}, Li.P{Li.C{2n}, Li.T{Li.V{0n}}}, {==})) : Dg.Eq(Nat.double(Q.half(_)), _); Equal.cong(Nat, Nat, z => 2n+Nat.double(z), Q.half(Nat.double(Q.half(e))), Q.half(e), Dg.half.double(Q.half(e)))), (%Equal.sym(Nat, Nat.add(Nat.double(Q.half(e)), 0n), Nat.double(Q.half(e)), K.add.zero(Nat.double(Q.half(e)))) : Dg.Eq(Nat.double(Q.half(_)), _); Equal.cong(Nat, Nat, z => Nat.double(z), Q.half(Nat.double(Q.half(e))), Q.half(e), Dg.half.double(Q.half(e)))))

def fits30(+u: U32, +c: Nat, +hc: {c == U32.to_nat(u) : Nat}, +zr: {0 == O.Right(u, 30n) : U32}) -> Ne.Fits(30n, c):
  %Equal.sym(Nat, c, U32.to_nat(u), hc) : Ne.Fits(30n, _)
  Dg.fits.halved(30n, 0n, U32.to_nat(u), (%Rd.zero.of(Q.halved(30n, U32.to_nat(u)), N.fits.le(32n, Q.halved(30n, U32.to_nat(u)), U32.to_nat(u), Ro.halved.le(30n, U32.to_nat(u)), Nu.to.fits(u)), (%Nu.right(30n, U32.to_nat(u), Nu.to.fits(u)) : {0 == _ : U32}; %Nu.of(u) : {0 == O.Right(_, 30n) : U32}; zr)) : Ne.Fits(0n, _); {==}))

def u32.eq(+u: U32, +c: Nat, hc: {c == U32.to_nat(u) : Nat}) -> {u == Gr.U(c) : U32}:
  %Equal.sym(Nat, c, U32.to_nat(u), hc) : {u == Gr.U(_) : U32}
  Nu.of(u)

def qspec.eq.of(+e: Nat, +c_half: Nat, +qs: Nat, +hc: {c_half == U32.to_nat(65436) : Nat}, +most: Li.Le(e, 253n),
  +e1: Dg.Eq(Nat.double(qs), Nat.add(e, Fi.One(Q.odd(e))))) ->
  {U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(Bool.not(Q.odd(e)))), 65536)) == Gr.U(Nat.add(c_half, qs)) : U32}:
  %Equal.sym(U32, U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(Bool.not(Q.odd(e)))), 65536), Gr.U(Nat.double(Nat.add(c_half, qs))),
    (%Equal.sym(U32, Bool.to_u32(Bool.not(Q.odd(e))), Gr.U(Fi.One(Bool.not(Q.odd(e)))), By.bool(Bool.not(Q.odd(e)), b => {Bool.to_u32(b) == Gr.U(Fi.One(b)) : U32}, {==}, {==})) : {U32.add(U32.sub(U32.sub(Vi.Low(e), 50), _), 65536) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}; %Equal.sym(U32, U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Gr.U(Fi.One(Bool.not(Q.odd(e))))), 65536), U32.add(130872, U32.sub(U32.add(Gr.U(e), 1), Gr.U(Fi.One(Bool.not(Q.odd(e)))))), Gr.eq([e, Fi.One(Bool.not(Q.odd(e)))], [], Gr.G.a{Gr.G.s{Gr.G.s{Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{65387}}, Gr.G.k{50}}, Gr.G.n{Li.V{1n}}}, Gr.G.k{65536}}, Gr.G.a{Gr.G.k{130872}, Gr.G.s{Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{1}}, Gr.G.n{Li.V{1n}}}}, {==})) : {_ == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}; %one.not(Q.odd(e)) : {U32.add(130872, U32.sub(U32.add(Gr.U(e), Gr.U(_)), Gr.U(Fi.One(Bool.not(Q.odd(e)))))) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}; %Equal.sym(U32, U32.add(130872, U32.sub(U32.add(Gr.U(e), Gr.U(Nat.add(Fi.One(Q.odd(e)), Fi.One(Bool.not(Q.odd(e)))))), Gr.U(Fi.One(Bool.not(Q.odd(e)))))), U32.add(130872, Gr.U(Nat.add(e, Fi.One(Q.odd(e))))), Gr.eq([e, Fi.One(Q.odd(e)), Fi.One(Bool.not(Q.odd(e)))], [], Gr.G.a{Gr.G.k{130872}, Gr.G.s{Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.n{Li.P{Li.V{1n}, Li.V{2n}}}}, Gr.G.n{Li.V{2n}}}}, Gr.G.a{Gr.G.k{130872}, Gr.G.n{Li.P{Li.V{0n}, Li.V{1n}}}}, {==})) : {_ == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}; %e1 : {U32.add(130872, Gr.U(_)) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}; %Equal.sym(U32, 130872, Gr.U(Nat.double(c_half)), (%Nu.left(1n, c_half) : {130872 == _ : U32}; %u32.eq(65436, c_half, hc) : {130872 == O.Left(_, 1n) : U32}; {==})) : {U32.add(_, Gr.U(Nat.double(qs))) == Gr.U(Nat.double(Nat.add(c_half, qs))) : U32}; %Equal.sym(Nat, Nat.double(Nat.add(c_half, qs)), Nat.add(Nat.double(c_half), Nat.double(qs)), D.double.add(c_half, qs)) : {U32.add(Gr.U(Nat.double(c_half)), Gr.U(Nat.double(qs))) == Gr.U(_) : U32}; Equal.sym(U32, Gr.U(Nat.add(Nat.double(c_half), Nat.double(qs))), U32.add(Gr.U(Nat.double(c_half)), Gr.U(Nat.double(qs))), Gr.nat(Nat.double(c_half), Nat.double(qs))))) :
    {U32.shr(_) == Gr.U(Nat.add(c_half, qs)) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Nat.double(Nat.add(c_half, qs))), 1n), Gr.U(Q.half(Nat.double(Nat.add(c_half, qs)))),
    Nu.right(1n, Nat.double(Nat.add(c_half, qs)), Q.fits.double(Nat.add(c_half, qs), 31n,
      Su.fits.sum(c_half, qs, 30n, fits30(65436, c_half, hc, {==}),
        N.fits.le(30n, qs, 127n,
          half.le.odd(qs, 127n, Li.le([qs, e, Fi.One(Q.odd(e))], [Li.F{Li.T{Li.V{0n}}, Li.P{Li.V{1n}, Li.V{2n}}}, Li.F{Li.V{1n}, Li.C{253n}}, Li.F{Li.V{2n}, Li.C{1n}}], Li.T{Li.V{0n}}, Li.P{Li.C{1n}, Li.T{Li.C{127n}}}, (Li.eq.le(Li.Ev(Li.T{Li.V{0n}}, [qs, e, Fi.One(Q.odd(e))]), Li.Ev(Li.P{Li.V{1n}, Li.V{2n}}, [qs, e, Fi.One(Q.odd(e))]), e1), (most, (one.le(Q.odd(e)), {==}))))),
          {==}))))) :
    {_ == Gr.U(Nat.add(c_half, qs)) : U32}
  Equal.cong(Nat, U32, z => Gr.U(z), Q.half(Nat.double(Nat.add(c_half, qs))), Nat.add(c_half, qs), Dg.half.double(Nat.add(c_half, qs)))

def size.ne.zero(+e: Nat, +g: Nat, +all: Ne.Fits(31n, Cl.Size(e, g)), +some: {Nat.is_eq(g, 0n) == False{} : Bool}) -> {U32.is_eq(Gr.U(Cl.Size(e, g)), 0) == False{} : Bool}:
  Equal.trans(Bool, U32.is_eq(Gr.U(Cl.Size(e, g)), 0), Nat.is_eq(Cl.Size(e, g), 0n), False{},
    Nu.eq(Cl.Size(e, g), 0n, Nu.small(31n, Cl.Size(e, g), {==}, all), {==}),
    By.nat(Q.times2(23n, e), a => {Nat.is_eq(Nat.add(a, g), 0n) == False{} : Bool}, some, _ => {==}))

def eh.halves(+eh: Nat) -> Dg.Eq(Nat.add(Nat.double(Q.half(eh)), Fi.One(Q.odd(eh))), eh):
  Equal.trans(Nat, Nat.add(Nat.double(Q.half(eh)), Fi.One(Q.odd(eh))), Q.bit(Q.odd(eh), Q.half(eh)), eh,
    By.bool(Q.odd(eh), b => Dg.Eq(Nat.add(Nat.double(Q.half(eh)), Fi.One(b)), Q.bit(b, Q.half(eh))), Li.eq([Q.half(eh)], [], Li.P{Li.T{Li.V{0n}}, Li.C{1n}}, Li.P{Li.C{1n}, Li.T{Li.V{0n}}}, {==}), K.add.zero(Nat.double(Q.half(eh)))), Q.halves(eh))

def pos.ld(+k: Nat, +d: Nat, +edk: Dg.Eq(Nat.add(k, d), 23n)) -> Li.Le(d, 23n):
  Li.le([d, k], [Li.F{Li.P{Li.V{1n}, Li.V{0n}}, Li.C{23n}}], Li.V{0n}, Li.C{23n}, (Li.eq.le(Li.Ev(Li.P{Li.V{1n}, Li.V{0n}}, [d, k]), Li.Ev(Li.C{23n}, [d, k]), edk), {==}))

def pos.tg0(+k: Nat, +d: Nat, +g: Nat, +top: Dg.Top(k, g), +edk: Dg.Eq(Nat.add(k, d), 23n)) -> Dg.Top(23n, Q.times2(d, g)):
  %edk : Dg.Top(_, Q.times2(d, g))
  Dg.top.times2(k, d, g, top)

def pos.leh.hi(+eh: Nat, +d: Nat, +e: Nat, +eeh: Dg.Eq(Nat.add(eh, d), Nat.add(874n, e)), +most: Li.Le(e, 253n)) -> Li.Le(eh, 1127n):
  Li.le([eh, d, e], [Li.F{Li.P{Li.V{0n}, Li.V{1n}}, Li.P{Li.C{874n}, Li.V{2n}}}, Li.F{Li.V{2n}, Li.C{253n}}], Li.V{0n}, Li.C{1127n}, (Li.eq.le(Li.Ev(Li.P{Li.V{0n}, Li.V{1n}}, [eh, d, e]), Li.Ev(Li.P{Li.C{874n}, Li.V{2n}}, [eh, d, e]), eeh), (most, {==})))

def pos.eh.all(+h_nat: Nat, +p_nat: Nat, +d: Nat, +e: Nat, +eh: Nat,
  +eh_split: Dg.Eq(Nat.add(Nat.double(h_nat), p_nat), eh),
  +eeh: Dg.Eq(Nat.add(eh, d), Nat.add(874n, e))) ->
  Dg.Eq(Nat.add(Nat.add(Nat.double(h_nat), p_nat), d), Nat.add(874n, e)):
  Li.eq([h_nat, p_nat, d, e, eh], [Li.F{Li.P{Li.T{Li.V{0n}}, Li.V{1n}}, Li.V{4n}}, Li.F{Li.P{Li.V{4n}, Li.V{2n}}, Li.P{Li.C{874n}, Li.V{3n}}}], Li.P{Li.P{Li.T{Li.V{0n}}, Li.V{1n}}, Li.V{2n}}, Li.P{Li.C{874n}, Li.V{3n}}, (eh_split, (eeh, {==})))

def pos.e2.eq(+e: Nat, +d: Nat, +g: Nat, +eh: Nat,
  +sh_eq: {U32.sub(24, Le.Len(Gr.U(g))) == Gr.U(d) : U32}, +eeh: Dg.Eq(Nat.add(eh, d), Nat.add(874n, e))) ->
  {U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873) == Gr.U(eh) : U32}:
  %Equal.sym(U32, U32.sub(24, Le.Len(Gr.U(g))), Gr.U(d), sh_eq) : {U32.add(U32.sub(Gr.U(1n+e), _), 873) == Gr.U(eh) : U32}
  %Equal.sym(U32, U32.add(U32.sub(Gr.U(1n+e), Gr.U(d)), 873), U32.sub(Gr.U(Nat.add(874n, e)), Gr.U(d)),
    Gr.eq([e, d], [], Gr.G.a{Gr.G.s{Gr.G.n{Li.P{Li.C{1n}, Li.V{0n}}}, Gr.G.n{Li.V{1n}}}, Gr.G.k{873}}, Gr.G.s{Gr.G.n{Li.P{Li.C{874n}, Li.V{0n}}}, Gr.G.n{Li.V{1n}}}, {==})) :
    {_ == Gr.U(eh) : U32}
  %eeh : {U32.sub(Gr.U(_), Gr.U(d)) == Gr.U(eh) : U32}
  Gr.eq([eh, d], [], Gr.G.s{Gr.G.n{Li.P{Li.V{0n}, Li.V{1n}}}, Gr.G.n{Li.V{1n}}}, Gr.G.n{Li.V{0n}}, {==})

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
  Equal.trans(U32, Root.num(n, Vi.X(False{}, Cl.Size(e, g))), Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(h_nat), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))), Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}), emach, Equal.trans(U32, Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(h_nat), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))), Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))), Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}), Mt.meet(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)), Nat.add(25n, sp), Nat.add(h_nat, c_exp), Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2), U32.sub(Gr.U(h_nat), 367), 25n, (%Li.eq([sp], [], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{24n}}, Li.P{Li.C{25n}, Li.V{0n}}, {==}) : Dg.Top(_, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)); %Equal.sym(Nat, Q.halved(Nat.add(1n+sp, 24n), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.halved(24n, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))), Dg.halved.add(1n+sp, 24n, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), f2, Equal.trans(Nat, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.halved(1n+sp, r_spec), f2, Equal.cong(Nat, Nat, z => Q.halved(sp, z), Q.half(Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.half(r_spec), Dg.half.jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), isqrt.scale.halved(1n+sp, Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2, r_spec, t_spec, isq_m, isq_s))) : Dg.Eq(Q.halved(24n, _), 1n); top_f2), fits.more.le(1n+Nat.add(25n, sp), 52n, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Li.le([sp], [Li.F{Li.V{0n}, Li.C{12n}}], Li.P{Li.C{1n}, Li.P{Li.C{25n}, Li.V{0n}}}, Li.C{52n}, (lsp, {==})), Dg.fits.of(Nat.add(25n, sp), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), (%Li.eq([sp], [], Li.P{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{24n}}, Li.P{Li.C{25n}, Li.V{0n}}, {==}) : Dg.Top(_, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)); %Equal.sym(Nat, Q.halved(Nat.add(1n+sp, 24n), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.halved(24n, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))), Dg.halved.add(1n+sp, 24n, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))) : Dg.Eq(_, 1n); %Equal.sym(Nat, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), f2, Equal.trans(Nat, Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.halved(1n+sp, r_spec), f2, Equal.cong(Nat, Nat, z => Q.halved(sp, z), Q.half(Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.half(r_spec), Dg.half.jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), isqrt.scale.halved(1n+sp, Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2, r_spec, t_spec, isq_m, isq_s))) : Dg.Eq(Q.halved(24n, _), 1n); top_f2))), Li.le([sp], [Li.F{Li.V{0n}, Li.C{12n}}], Li.P{Li.C{25n}, Li.V{0n}}, Li.C{51n}, (lsp, {==})), Su.fits.sum(h_nat, c_exp, 30n, N.fits.le(30n, h_nat, 563n, lh_hi, {==}), fits30(65036, c_exp, hc_exp, {==})), (%Equal.sym(U32, Gr.U(Nat.add(c_half, qs)), U32.add(Gr.U(c_half), Gr.U(qs)), Gr.nat(c_half, qs)) : {U32.add(_, Gr.U(Nat.add(25n, sp))) == Gr.U(Nat.add(h_nat, c_exp)) : U32}; %Equal.sym(U32, Gr.U(c_half), U32.add(Gr.U(c_exp), 400), (%u32.eq(65436, c_half, hc_half) : {_ == U32.add(Gr.U(c_exp), 400) : U32}; %u32.eq(65036, c_exp, hc_exp) : {65436 == U32.add(_, 400) : U32}; {==})) : {U32.add(U32.add(_, Gr.U(qs)), Gr.U(Nat.add(25n, sp))) == Gr.U(Nat.add(h_nat, c_exp)) : U32}; %Equal.sym(U32, U32.add(U32.add(U32.add(Gr.U(c_exp), 400), Gr.U(qs)), Gr.U(Nat.add(25n, sp))), Gr.U(Nat.add(Nat.add(Nat.add(425n, qs), sp), c_exp)), Gr.eq([c_exp, qs, sp], [], Gr.G.a{Gr.G.a{Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{400}}, Gr.G.n{Li.V{1n}}}, Gr.G.n{Li.P{Li.C{25n}, Li.V{2n}}}}, Gr.G.n{Li.P{Li.P{Li.P{Li.C{425n}, Li.V{1n}}, Li.V{2n}}, Li.V{0n}}}, {==})) : {_ == Gr.U(Nat.add(h_nat, c_exp)) : U32}; Equal.cong(Nat, U32, z2 => Gr.U(Nat.add(z2, c_exp)), Nat.add(Nat.add(425n, qs), sp), h_nat, esp)), (%Equal.sym(Nat, Q.half(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2)), f2, Q.bit.half(Bool.not(Nat.is_eq(x2, 0n)), f2)) : Dg.Eq(Q.halved(24n, _), 1n); top_f2), {==}, (%Equal.sym(U32, U32.add(U32.add(U32.sub(Gr.U(h_nat), 367), 65378), Gr.U(25n)), U32.add(Gr.U(h_nat), 65036), Gr.eq([h_nat], [], Gr.G.a{Gr.G.a{Gr.G.s{Gr.G.n{Li.V{0n}}, Gr.G.k{367}}, Gr.G.k{65378}}, Gr.G.n{Li.C{25n}}}, Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{65036}}, {==})) : {_ == Gr.U(Nat.add(h_nat, c_exp)) : U32}; %Equal.sym(U32, 65036, Gr.U(c_exp), u32.eq(65036, c_exp, hc_exp)) : {U32.add(Gr.U(h_nat), _) == Gr.U(Nat.add(h_nat, c_exp)) : U32}; Equal.sym(U32, Gr.U(Nat.add(h_nat, c_exp)), U32.add(Gr.U(h_nat), Gr.U(c_exp)), Gr.nat(h_nat, c_exp))), meet.digits.c(25n, sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2), digits.def(Nat.add(25n, sp), Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), digits.def(25n, Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2)), digits.eq.of(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), f2, Bool.not(Nat.is_eq(x2, 0n)), Equal.trans(Nat, Q.half(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))), Q.halved(1n+sp, r_spec), f2, (%Equal.sym(Nat, Q.halved(1n, Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))), Q.halved(1n+sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Dg.halved.lose(0n, sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))) : Dg.Eq(_, Q.halved(1n+sp, r_spec)); Equal.cong(Nat, Nat, z3 => Q.halved(sp, z3), Q.half(Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Q.half(r_spec), Dg.half.jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))), isqrt.scale.halved(1n+sp, Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2, r_spec, t_spec, isq_m, isq_s)), Equal.trans(Bool, Q.odd(Dg.Lose(sp, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec))), Bool.or(Bool.not(Nat.is_eq(t_spec, 0n)), Dg.Lost(1n+sp, r_spec)), Bool.not(Nat.is_eq(x2, 0n)), odd.lose.jam(sp, Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), odd.match.of(Nat.is_eq(x2, 0n), 1n+sp, Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2, r_spec, t_spec, isq_m, isq_s, isqrt.scale.halved(1n+sp, Q.times2(25n, Q.times2(Fi.One(p), g0)), f2, x2, r_spec, t_spec, isq_m, isq_s), {==}))))), Equal.sym(U32, Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}), Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))), (%Equal.sym(Bool, U32.is_ne(U32.and(U32.sub(Vi.Low(e), 50), 1), 0), odd_s, es_odd) : {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt.of(52n, Fl.Float.isqrt(50n, 52n, Bool.pick(Word(100n), _, Word.shl(100n, Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g))))), U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(_)), 65536)))}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))) : U32}; %Equal.sym(Word(100n), Bool.pick(Word(100n), odd_s, Word.shl(100n, Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), w, Equal.trans(Word(100n), Bool.pick(Word(100n), odd_s, Word.shl(100n, Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)))), N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)), w, (+ecat = {(%K.add.zero(Q.times2(50n, g)) : {N.from(74n, _) == Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)) : Word(74n)}; Cl.join(50n, 24n, g, 0n, {==})) : {N.from(74n, Q.times2(50n, g)) == Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)) : Word(74n)}}; +eres = Equal.trans(Word(100n), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g))), Sd.Word.resize(74n, 100n, N.from(74n, Q.times2(50n, g))), N.from(100n, Q.times2(50n, g)), Equal.cong(Word(74n), Word(100n), w2 => Sd.Word.resize(74n, 100n, w2), Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)), N.from(74n, Q.times2(50n, g)), Equal.sym(Word(74n), N.from(74n, Q.times2(50n, g)), Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g)), ecat)), Ne.pad(74n, 100n, Q.times2(50n, g), D.fits.times2(50n, 24n, g, fg), {==})); %Equal.sym(Word(100n), Sd.Word.resize(74n, 100n, Sd.Word.cat(50n, 24n, Word.zero(50n), N.from(24n, g))), N.from(100n, Q.times2(50n, g)), eres) : {Bool.pick(Word(100n), odd_s, Word.shl(100n, _), _) == N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)) : Word(100n)}; By.bool(odd_s, b2 => {Bool.pick(Word(100n), b2, Word.shl(100n, N.from(100n, Q.times2(50n, g))), N.from(100n, Q.times2(50n, g))) == N.from(100n, Q.times2(Nat.add(50n, Fi.One(b2)), g)) : Word(100n)}, (%Equal.sym(Word(100n), Word.shl(100n, N.from(100n, Q.times2(50n, g))), N.from(100n, Nat.double(Q.times2(50n, g))), Q.shl.one(100n, Q.times2(50n, g))) : {_ == N.from(100n, Q.times2(Nat.add(50n, 1n), g)) : Word(100n)}; %Equal.sym(Nat, Nat.double(Q.times2(50n, g)), Q.times2(51n, g), Q.times2.out(50n, g)) : {N.from(100n, _) == N.from(100n, Q.times2(Nat.add(50n, 1n), g)) : Word(100n)}; {==}), Equal.cong(Nat, Word(100n), k => N.from(100n, Q.times2(k, g)), 50n, Nat.add(50n, 0n), Equal.sym(Nat, Nat.add(50n, 0n), 50n, K.add.zero(50n))))), Equal.sym(Word(100n), w, N.from(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)), hw))) : {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt.of(52n, Fl.Float.isqrt(50n, 52n, _), U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)))}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))) : U32}; %Equal.sym(Word(52n) & Word(52n), Fl.Float.isqrt(50n, 52n, w), (N.from(52n, r_spec), N.from(52n, t_spec)), es_pair) : {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt.of(52n, _, U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)))}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))) : U32}; %Equal.sym(U32, U32.shr(U32.add(U32.sub(U32.sub(Vi.Low(e), 50), Bool.to_u32(odd_s)), 65536)), Gr.U(Nat.add(c_half, qs)), hq_spec) : {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real{False{}, Fl.Float.jam(52n, N.from(52n, r_spec), Bool.not(Sd.Word.is_zero(52n, N.from(52n, t_spec)))), _}}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))) : U32}; %Equal.sym(Bool, Sd.Word.is_zero(52n, N.from(52n, t_spec)), Nat.is_eq(t_spec, 0n), Cl.zero.nat(52n, t_spec, N.fits.le(52n, t_spec, Nat.double(r_spec), K.p2.snd(Dg.Eq(Nat.add(Nat.mul(r_spec, r_spec), t_spec), Q.times2(Nat.double(1n+sp), Q.times2(25n, Q.times2(Fi.One(p), g0)))), Li.Le(t_spec, Nat.double(r_spec)), isq_s), N.fits.more(51n, 1n, Nat.double(r_spec), Q.fits.double(r_spec, 50n, fr_s))))) : {Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real{False{}, Fl.Float.jam(52n, N.from(52n, r_spec), Bool.not(_)), Gr.U(Nat.add(c_half, qs))}}) == Mt.Out(52n, Mt.Num(51n, False{}, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec), Gr.U(Nat.add(c_half, qs)))) : U32}; Equal.cong(Word(52n), U32, w0 => Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real{False{}, w0, Gr.U(Nat.add(c_half, qs))}}), Fl.Float.jam(52n, N.from(52n, r_spec), Bool.not(Nat.is_eq(t_spec, 0n))), N.from(52n, Dg.Jam(Bool.not(Nat.is_eq(t_spec, 0n)), r_spec)), Ne.jam.word(Bool.not(Nat.is_eq(t_spec, 0n)), 51n, r_spec))))))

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
    (%Equal.sym(Nat, Q.times2(Nat.double(1n+Nat.sub(h_nat, Nat.add(425n, qs))), Q.times2(25n, Q.times2(Fi.One(p), g0))), Q.times2(Nat.add(50n, Fi.One(odd_s)), g), (%hg0 : Dg.Eq(Q.times2(Nat.double(1n+Nat.sub(h_nat, Nat.add(425n, qs))), Q.times2(25n, Q.times2(Fi.One(p), _))), Q.times2(Nat.add(50n, Fi.One(odd_s)), g)); (%Dg.times2.add(25n, Nat.double(1n+Nat.sub(h_nat, Nat.add(425n, qs))), Q.times2(Fi.One(p), Q.times2(d, g))) : Dg.Eq(_, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)); %Dg.times2.add(Fi.One(p), Nat.add(25n, Nat.double(1n+Nat.sub(h_nat, Nat.add(425n, qs)))), Q.times2(d, g)) : Dg.Eq(_, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)); %Dg.times2.add(d, Nat.add(Fi.One(p), Nat.add(25n, Nat.double(1n+Nat.sub(h_nat, Nat.add(425n, qs))))), g) : Dg.Eq(_, Q.times2(Nat.add(50n, Fi.One(odd_s)), g)); Equal.cong(Nat, Nat, j3 => Q.times2(j3, g), Nat.add(d, Nat.add(Fi.One(p), Nat.add(25n, Nat.double(1n+Nat.sub(h_nat, Nat.add(425n, qs)))))), Nat.add(50n, Fi.One(odd_s)), Li.eq([d, Fi.One(p), Nat.sub(h_nat, Nat.add(425n, qs)), Fi.One(odd_s)], [Li.F{Li.P{Li.P{Li.P{Li.T{Li.P{Li.C{1n}, Li.V{2n}}}, Li.C{25n}}, Li.V{1n}}, Li.V{0n}}, Li.P{Li.C{50n}, Li.V{3n}}}], Li.P{Li.V{0n}, Li.P{Li.V{1n}, Li.P{Li.C{25n}, Li.T{Li.P{Li.C{1n}, Li.V{2n}}}}}}, Li.P{Li.C{50n}, Li.V{3n}}, (Li.eq([Nat.sub(h_nat, Nat.add(425n, qs)), Fi.One(p), d, Fi.One(odd_s), qs, h_nat, e], [Li.F{Li.P{Li.P{Li.C{425n}, Li.V{4n}}, Li.V{0n}}, Li.V{5n}}, Li.F{Li.P{Li.P{Li.C{425n}, Li.V{4n}}, Li.V{0n}}, Li.V{5n}}, Li.F{Li.P{Li.P{Li.T{Li.V{5n}}, Li.V{1n}}, Li.V{2n}}, Li.P{Li.C{874n}, Li.V{6n}}}, Li.F{Li.P{Li.C{1n}, Li.V{6n}}, Li.P{Li.T{Li.V{4n}}, Li.V{3n}}}], Li.P{Li.P{Li.P{Li.T{Li.P{Li.C{1n}, Li.V{0n}}}, Li.C{25n}}, Li.V{1n}}, Li.V{2n}}, Li.P{Li.C{50n}, Li.V{3n}}, (K.le.sub(Nat.add(425n, qs), h_nat, h_ge), (K.le.sub(Nat.add(425n, qs), h_nat, h_ge), (eh_all, (Li.flip(Li.P{Li.T{Li.V{4n}}, Li.V{3n}}, Li.P{Li.C{1n}, Li.V{6n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), Fi.One(p), d, Fi.One(odd_s), qs, h_nat, e], eqs), {==}))))), {==})))))) : Isqrt(_, r_spec, t_spec); %N.fits.eq(100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g), fits.more.le(Nat.add(Nat.add(50n, Fi.One(odd_s)), 24n), 100n, Q.times2(Nat.add(50n, Fi.One(odd_s)), g), Li.le([Fi.One(odd_s)], [Li.F{Li.V{0n}, Li.C{1n}}], Li.P{Li.P{Li.C{50n}, Li.V{0n}}, Li.C{24n}}, Li.C{100n}, (one.le(odd_s), {==})), D.fits.times2(Nat.add(50n, Fi.One(odd_s)), 24n, g, fg))) : Isqrt(_, r_spec, t_spec); %hw : Isqrt(N.to(100n, _), r_spec, t_spec); isq_s0),
    fr_s, hw, es_pair, es_odd, hq_spec,
    K.le.sub(Nat.add(425n, qs), h_nat, h_ge),
    half.le.odd(Nat.sub(h_nat, Nat.add(425n, qs)), 12n, Li.le([Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)], [Li.F{Li.P{Li.P{Li.C{425n}, Li.V{1n}}, Li.V{0n}}, Li.V{2n}}, Li.F{Li.P{Li.P{Li.C{425n}, Li.V{1n}}, Li.V{0n}}, Li.V{2n}}, Li.F{Li.P{Li.P{Li.T{Li.V{2n}}, Li.V{3n}}, Li.V{4n}}, Li.P{Li.C{874n}, Li.V{5n}}}, Li.F{Li.P{Li.C{1n}, Li.V{5n}}, Li.P{Li.T{Li.V{1n}}, Li.V{6n}}}, Li.F{Li.V{6n}, Li.C{1n}}], Li.T{Li.V{0n}}, Li.P{Li.C{1n}, Li.T{Li.C{12n}}}, (Li.eq.le(Li.Ev(Li.P{Li.P{Li.C{425n}, Li.V{1n}}, Li.V{0n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), Li.Ev(Li.V{2n}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), K.le.sub(Nat.add(425n, qs), h_nat, h_ge)), (Li.eq.le(Li.Ev(Li.P{Li.P{Li.C{425n}, Li.V{1n}}, Li.V{0n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), Li.Ev(Li.V{2n}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), K.le.sub(Nat.add(425n, qs), h_nat, h_ge)), (Li.eq.le(Li.Ev(Li.P{Li.P{Li.T{Li.V{2n}}, Li.V{3n}}, Li.V{4n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), Li.Ev(Li.P{Li.C{874n}, Li.V{5n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), eh_all), (Li.eq.le(Li.Ev(Li.P{Li.C{1n}, Li.V{5n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), Li.Ev(Li.P{Li.T{Li.V{1n}}, Li.V{6n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)]), Li.flip(Li.P{Li.T{Li.V{1n}}, Li.V{6n}}, Li.P{Li.C{1n}, Li.V{5n}}, [Nat.sub(h_nat, Nat.add(425n, qs)), qs, h_nat, Fi.One(p), d, e, Fi.One(odd_s)], eqs)), (one.le(odd_s), {==}))))))),
    half.le.odd(h_nat, 563n, Li.le([h_nat, Fi.One(p), eh], [Li.F{Li.P{Li.T{Li.V{0n}}, Li.V{1n}}, Li.V{2n}}, Li.F{Li.V{2n}, Li.C{1127n}}], Li.T{Li.V{0n}}, Li.P{Li.C{1n}, Li.T{Li.C{563n}}}, (Li.eq.le(Li.Ev(Li.P{Li.T{Li.V{0n}}, Li.V{1n}}, [h_nat, Fi.One(p), eh]), Li.Ev(Li.V{2n}, [h_nat, Fi.One(p), eh]), eh_split), (leh_hi, {==})))),
    {\{Tuple: l1 => l2 => Equal.trans(Nat, Q.halved(1n+23n, f2), b, 1n, halved.between(1n+23n, b, f2, l1, (%Equal.sym(Nat, Q.times2(1n+23n, 1n+b), Q.times2(2n+23n, b), Equal.cong(Nat, Nat, z3 => Q.times2(1n+23n, z3), 1n+b, Nat.double(b), (%hb : Dg.Eq(1n+_, Nat.double(_)); {==}))) : Li.Le(1n+f2, _); l2)), Equal.sym(Nat, 1n, b, hb)); \{}} : @ib2: K.P2(Li.Le(Q.times2(1n+23n, b), f2), Li.Le(1n+f2, Q.times2(2n+23n, b))) -> Dg.Top(1n+23n, f2)}(isqrt.between(Q.times2(2n+23n, Q.times2(Fi.One(p), g0)), f2, x2, Q.times2(1n+23n, b), Q.times2(2n+23n, b), isq_m, (%Equal.sym(Nat, Nat.mul(Q.times2(1n+23n, b), Q.times2(1n+23n, b)), Q.times2(Nat.double(1n+23n), b), Equal.trans(Nat, Nat.mul(Q.times2(1n+23n, b), Q.times2(1n+23n, b)), Q.times2(Nat.double(1n+23n), Nat.mul(b, b)), Q.times2(Nat.double(1n+23n), b), sq.times2(1n+23n, b), Equal.cong(Nat, Nat, z => Q.times2(Nat.double(1n+23n), z), Nat.mul(b, b), b, one.sq(b, hb)))) : Li.Le(_, Q.times2(2n+23n, Q.times2(Fi.One(p), g0))); %Equal.sym(Nat, Q.times2(Nat.double(1n+23n), b), Q.times2(2n+23n, Q.times2(23n, b)), Equal.trans(Nat, Q.times2(Nat.double(1n+23n), b), Q.times2(Nat.add(23n, 2n+23n), b), Q.times2(2n+23n, Q.times2(23n, b)), Equal.cong(Nat, Nat, j => Q.times2(j, b), Nat.double(1n+23n), Nat.add(23n, 2n+23n), Li.eq([23n], [], Li.T{Li.P{Li.C{1n}, Li.V{0n}}}, Li.P{Li.V{0n}, Li.P{Li.C{2n}, Li.V{0n}}}, {==})), Dg.times2.add(23n, 2n+23n, b))) : Li.Le(_, Q.times2(2n+23n, Q.times2(Fi.One(p), g0))); D.times2.le(2n+23n, Q.times2(23n, b), Q.times2(Fi.One(p), g0), K.le.trans(Q.times2(23n, b), g0, Q.times2(Fi.One(p), g0), (%Equal.trans(Nat, Q.halved(23n, g0), 1n, b, tg0, hb) : Li.Le(Q.times2(23n, _), g0); Ro.back.le(23n, g0)), By.bool(p, p2 => Li.Le(g0, Q.times2(Fi.One(p2), g0)), Li.le([g0], [], Li.V{0n}, Li.T{Li.V{0n}}, {==}), K.le.refl(g0))))), (%Equal.sym(Nat, Nat.mul(Q.times2(2n+23n, b), Q.times2(2n+23n, b)), Q.times2(Nat.double(2n+23n), b), Equal.trans(Nat, Nat.mul(Q.times2(2n+23n, b), Q.times2(2n+23n, b)), Q.times2(Nat.double(2n+23n), Nat.mul(b, b)), Q.times2(Nat.double(2n+23n), b), sq.times2(2n+23n, b), Equal.cong(Nat, Nat, z2 => Q.times2(Nat.double(2n+23n), z2), Nat.mul(b, b), b, one.sq(b, hb)))) : Li.Le(1n+Q.times2(2n+23n, Q.times2(Fi.One(p), g0)), _); %Equal.sym(Nat, Q.times2(Nat.double(2n+23n), b), Q.times2(2n+23n, Q.times2(2n+23n, b)), Equal.trans(Nat, Q.times2(Nat.double(2n+23n), b), Q.times2(Nat.add(2n+23n, 2n+23n), b), Q.times2(2n+23n, Q.times2(2n+23n, b)), Equal.cong(Nat, Nat, j2 => Q.times2(j2, b), Nat.double(2n+23n), Nat.add(2n+23n, 2n+23n), Li.eq([23n], [], Li.T{Li.P{Li.C{2n}, Li.V{0n}}}, Li.P{Li.P{Li.C{2n}, Li.V{0n}}, Li.P{Li.C{2n}, Li.V{0n}}}, {==})), Dg.times2.add(2n+23n, 2n+23n, b))) : Li.Le(1n+Q.times2(2n+23n, Q.times2(Fi.One(p), g0)), _); K.le.trans(1n+Q.times2(2n+23n, Q.times2(Fi.One(p), g0)), Q.times2(2n+23n, 1n+Q.times2(Fi.One(p), g0)), Q.times2(2n+23n, Q.times2(2n+23n, b)), times2.succ(2n+23n, Q.times2(Fi.One(p), g0)), D.times2.le(2n+23n, 1n+Q.times2(Fi.One(p), g0), Q.times2(2n+23n, b), fits.pow.le(2n+23n, Q.times2(Fi.One(p), g0), b, hb, pow2.fits(p, 1n+23n, g0, Dg.fits.of(23n, g0, tg0)))))))), emach)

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
    (%Equal.sym(U32, Vi.DigV(Vi.X(False{}, Cl.Size(e, g))), Gr.U(g), dv) : {Root.fin(Root.go(n, 16777216, O.Left(O.Left(_, Wo.Bits(U32.sub(24, Le.Len(_)))), Wo.Bits(U32.and(U32.add(U32.sub(Vi.DigE(Vi.X(False{}, Cl.Size(e, g))), U32.sub(24, Le.Len(_))), 873), 1))), 0), U32.add(U32.sub(Vi.DigE(Vi.X(False{}, Cl.Size(e, g))), U32.sub(24, Le.Len(_))), 873)) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, Vi.DigE(Vi.X(False{}, Cl.Size(e, g))), Gr.U(1n+e), de) : {Root.fin(Root.go(n, 16777216, O.Left(O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Wo.Bits(U32.and(U32.add(U32.sub(_, U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))), 0), U32.add(U32.sub(_, U32.sub(24, Le.Len(Gr.U(g)))), 873)) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, O.Left(O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Wo.Bits(U32.and(U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))), Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), (%Equal.sym(U32, O.Left(Gr.U(g), Wo.Bits(U32.sub(24, Le.Len(Gr.U(g))))), Gr.U(Q.times2(d, g)), (%Equal.sym(U32, U32.sub(24, Le.Len(Gr.U(g))), Gr.U(d), sh_eq) : {O.Left(Gr.U(g), Wo.Bits(_)) == Gr.U(Q.times2(d, g)) : U32}; %Equal.sym(Nat, Wo.Bits(Gr.U(d)), d, Ro.amount(d, K.le.lt(d, 32n, Li.le([d], [Li.F{Li.V{0n}, Li.C{23n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{32n}, (ld, {==}))))) : {O.Left(Gr.U(g), _) == Gr.U(Q.times2(d, g)) : U32}; Nu.left(d, g))) : {O.Left(_, Wo.Bits(U32.and(U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), 1))) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))) : U32}; %Equal.sym(U32, U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), Gr.U(eh), pos.e2.eq(e, d, g, eh, sh_eq, eeh)) : {O.Left(Gr.U(Q.times2(d, g)), Wo.Bits(U32.and(_, 1))) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))) : U32}; %Equal.sym(U32, U32.and(Gr.U(eh), 1), Me.Bit(Q.odd(eh)), (%Equal.sym(Word(32n), N.from(32n, eh), WCon{Q.odd(eh), N.from(31n, Q.half(eh))}, Q.from.half(eh, 31n)) : {U32.and(U32{_}, 1) == Me.Bit(Q.odd(eh)) : U32}; By.bool(Q.odd(eh), b2 => {U32.and(U32{WCon{b2, N.from(31n, Q.half(eh))}}, 1) == Me.Bit(b2) : U32}, Equal.cong(Word(31n), U32, w2 => U32{WCon{True{}, w2}}, Word.and(31n, N.from(31n, Q.half(eh)), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, N.from(31n, Q.half(eh)))), Equal.cong(Word(31n), U32, w2 => U32{WCon{False{}, w2}}, Word.and(31n, N.from(31n, Q.half(eh)), Word.zero(31n)), Word.zero(31n), W.and.zero(31n, N.from(31n, Q.half(eh))))))) : {O.Left(Gr.U(Q.times2(d, g)), Wo.Bits(_)) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))) : U32}; %Equal.sym(Nat, Wo.Bits(Me.Bit(Q.odd(eh))), Fi.One(Q.odd(eh)), By.bool(Q.odd(eh), b3 => {Wo.Bits(Me.Bit(b3)) == Fi.One(b3) : Nat}, {==}, {==})) : {O.Left(Gr.U(Q.times2(d, g)), _) == Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))) : U32}; Nu.left(Fi.One(Q.odd(eh)), Q.times2(d, g)))) : {Root.fin(Root.go(n, 16777216, _, 0), U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873)) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, U32.add(U32.sub(Gr.U(1n+e), U32.sub(24, Le.Len(Gr.U(g)))), 873), Gr.U(eh), pos.e2.eq(e, d, g, eh, sh_eq, eeh)) : {Root.fin(Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), 0), _) == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %{\{Tuple: _ => _ => {==}; \{}} : @xf2: U32 & U32 -> {Ro.Round(0, U32.sub(O.Right(Gr.U(eh), 1n), 367), U32.or(O.Left(Pair.snd(U32, U32, xf2), 1n), Me.Bit(U32.is_ne(Pair.fst(U32, U32, xf2), 0)))) == Root.fin(xf2, Gr.U(eh)) : U32}}(Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), 0)) : {_ == Ro.Round(Ro.Sign(False{}), U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, Pair.fst(U32, U32, Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), 0)), Gr.U(x2), ex2_u) : {Ro.Round(0, U32.sub(O.Right(Gr.U(eh), 1n), 367), U32.or(O.Left(Pair.snd(U32, U32, Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), 0)), 1n), Me.Bit(U32.is_ne(_, 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, Pair.snd(U32, U32, Root.go(n, 16777216, Gr.U(Q.times2(Fi.One(Q.odd(eh)), Q.times2(d, g))), 0)), Gr.U(f2), ef2_u) : {Ro.Round(0, U32.sub(O.Right(Gr.U(eh), 1n), 367), U32.or(O.Left(_, 1n), Me.Bit(U32.is_ne(Gr.U(x2), 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, O.Right(Gr.U(eh), 1n), Gr.U(Q.half(eh)), Nu.right(1n, eh, N.fits.le(32n, eh, 1127n, pos.leh.hi(eh, d, e, eeh, most), {==}))) : {Ro.Round(0, U32.sub(_, 367), U32.or(O.Left(Gr.U(f2), 1n), Me.Bit(U32.is_ne(Gr.U(x2), 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, O.Left(Gr.U(f2), 1n), Gr.U(Nat.double(f2)), Nu.left(1n, f2)) : {Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), U32.or(_, Me.Bit(U32.is_ne(Gr.U(x2), 0)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(Bool, U32.is_eq(Gr.U(x2), 0), Nat.is_eq(x2, 0n), Nu.eq(x2, 0n, Nu.small(26n, x2, {==}, fx2), {==})) : {Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), U32.or(Gr.U(Nat.double(f2)), Me.Bit(Bool.not(_)))) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; %Equal.sym(U32, U32.or(Gr.U(Nat.double(f2)), Me.Bit(Bool.not(Nat.is_eq(x2, 0n)))), Gr.U(Dg.Jam(Bool.not(Nat.is_eq(x2, 0n)), Nat.double(f2))), Ro.or.bit(Bool.not(Nat.is_eq(x2, 0n)), Nat.double(f2))) : {Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), _) == Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2))) : U32}; Equal.cong(Nat, U32, z => Ro.Round(0, U32.sub(Gr.U(Q.half(eh)), 367), Gr.U(z)), Dg.Jam(Bool.not(Nat.is_eq(x2, 0n)), Nat.double(f2)), Q.bit(Bool.not(Nat.is_eq(x2, 0n)), f2), By.bool(Bool.not(Nat.is_eq(x2, 0n)), b4 => Dg.Eq(Dg.Jam(b4, Nat.double(f2)), Q.bit(b4, f2)), Equal.cong(Nat, Nat, z2 => Q.bit(True{}, z2), Q.half(Nat.double(f2)), f2, Dg.half.double(f2)), {==}))),
    half.le.odd(Nat.add(425n, qs), Q.half(eh), Li.le([qs, Q.half(eh), Fi.One(Q.odd(eh)), d, e, Fi.One(odd_s)], [Li.F{Li.P{Li.C{874n}, Li.V{4n}}, Li.P{Li.P{Li.T{Li.V{1n}}, Li.V{2n}}, Li.V{3n}}}, Li.F{Li.P{Li.T{Li.V{0n}}, Li.V{5n}}, Li.P{Li.C{1n}, Li.V{4n}}}, Li.F{Li.V{3n}, Li.C{23n}}, Li.F{Li.V{2n}, Li.C{1n}}], Li.T{Li.P{Li.C{425n}, Li.V{0n}}}, Li.P{Li.C{1n}, Li.T{Li.V{1n}}}, (Li.eq.le(Li.Ev(Li.P{Li.C{874n}, Li.V{4n}}, [qs, Q.half(eh), Fi.One(Q.odd(eh)), d, e, Fi.One(odd_s)]), Li.Ev(Li.P{Li.P{Li.T{Li.V{1n}}, Li.V{2n}}, Li.V{3n}}, [qs, Q.half(eh), Fi.One(Q.odd(eh)), d, e, Fi.One(odd_s)]), Li.flip(Li.P{Li.P{Li.T{Li.V{1n}}, Li.V{2n}}, Li.V{3n}}, Li.P{Li.C{874n}, Li.V{4n}}, [qs, Q.half(eh), Fi.One(Q.odd(eh)), d, e, Fi.One(odd_s)], pos.eh.all(Q.half(eh), Fi.One(Q.odd(eh)), d, e, eh, eh.halves(eh), eeh))), (Li.eq.le(Li.Ev(Li.P{Li.T{Li.V{0n}}, Li.V{5n}}, [qs, Q.half(eh), Fi.One(Q.odd(eh)), d, e, Fi.One(odd_s)]), Li.Ev(Li.P{Li.C{1n}, Li.V{4n}}, [qs, Q.half(eh), Fi.One(Q.odd(eh)), d, e, Fi.One(odd_s)]), eqs), (ld, (one.le(Q.odd(eh)), {==})))))))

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
  pure.pos.go.eh(n, e, g, k, b, c_half, c_exp, hb, hc_half, hc_exp, top, lk, fg, most, dv, de, f2, x2, r_spec, t_spec, w, Nat.sub(23n, k), Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e), Bool.not(Q.odd(e)), Q.half(Nat.add(e, Fi.One(Q.odd(e)))), K.le.sub(k, 23n, lk), pos.ld(k, Nat.sub(23n, k), K.le.sub(k, 23n, lk)), Li.eq([Nat.sub(874n, Nat.sub(23n, k)), e, Nat.sub(23n, k)], [Li.F{Li.P{Li.V{2n}, Li.V{0n}}, Li.C{874n}}], Li.P{Li.P{Li.V{0n}, Li.V{1n}}, Li.V{2n}}, Li.P{Li.C{874n}, Li.V{1n}}, (K.le.sub(Nat.sub(23n, k), 874n, Li.le([Nat.sub(23n, k)], [Li.F{Li.V{0n}, Li.C{23n}}], Li.V{0n}, Li.C{874n}, (pos.ld(k, Nat.sub(23n, k), K.le.sub(k, 23n, lk)), {==}))), {==})), (+e1 = qsmall.even(e); +e2 = one.not(Q.odd(e)); Li.eq([Q.half(Nat.add(e, Fi.One(Q.odd(e)))), Fi.One(Bool.not(Q.odd(e))), e, Fi.One(Q.odd(e))], [Li.F{Li.T{Li.V{0n}}, Li.P{Li.V{2n}, Li.V{3n}}}, Li.F{Li.P{Li.V{3n}, Li.V{1n}}, Li.C{1n}}], Li.P{Li.T{Li.V{0n}}, Li.V{1n}}, Li.P{Li.C{1n}, Li.V{2n}}, (e1, (e2, {==})))), ex2_u, ef2_u, isq_m, fx2, isq_s0, fr_s, hw, es_pair, (%Equal.sym(U32, U32.sub(Vi.Low(e), 50), U32.add(Gr.U(e), 65337), Gr.eq([e], [], Gr.G.s{Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{65387}}, Gr.G.k{50}}, Gr.G.a{Gr.G.n{Li.V{0n}}, Gr.G.k{65337}}, {==})) : {U32.is_ne(U32.and(_, 1), 0) == Bool.not(Q.odd(e)) : Bool}; (+h1 = {(%Equal.sym(Word(32n), N.from(32n, e), WCon{Q.odd(e), N.from(31n, Q.half(e))}, Q.from.half(e, 31n)) : {U32.and(U32.add(U32{_}, 65337), 1) == Me.Bit(Bool.not(Q.odd(e))) : U32}; add65337.bit(Q.odd(e), N.from(31n, Q.half(e)))) : {U32.and(U32.add(Gr.U(e), 65337), 1) == Me.Bit(Bool.not(Q.odd(e))) : U32}}; %Equal.sym(U32, U32.and(U32.add(Gr.U(e), 65337), 1), Me.Bit(Bool.not(Q.odd(e))), h1) : {U32.is_ne(_, 0) == Bool.not(Q.odd(e)) : Bool}; By.bool(Bool.not(Q.odd(e)), b2 => {U32.is_ne(Me.Bit(b2), 0) == b2 : Bool}, {==}, {==}))), qspec.eq.of(e, c_half, Q.half(Nat.add(e, Fi.One(Q.odd(e)))), hc_half, most, qsmall.even(e)), (%Equal.sym(U32, Le.Len(Gr.U(g)), Gr.U(1n+k), Le.len(k, g, top, Li.le([k], [Li.F{Li.P{Li.C{1n}, Li.V{0n}}, Li.C{24n}}], Li.P{Li.C{1n}, Li.V{0n}}, Li.C{32n}, (lk, {==})))) : {U32.sub(24, _) == Gr.U(Nat.sub(23n, k)) : U32}; %(Gr.eq([k, Nat.sub(23n, k)], [], Gr.G.s{Gr.G.n{Li.P{Li.C{1n}, Li.P{Li.V{0n}, Li.V{1n}}}}, Gr.G.n{Li.P{Li.C{1n}, Li.V{0n}}}}, Gr.G.n{Li.V{1n}}, {==})) : {U32.sub(24, Gr.U(1n+k)) == _ : U32}; %Equal.sym(Nat, Nat.add(k, Nat.sub(23n, k)), 23n, K.le.sub(k, 23n, lk)) : {U32.sub(24, Gr.U(1n+k)) == U32.sub(Gr.U(1n+_), Gr.U(1n+k)) : U32}; {==}))

def pure.pos.res(+n: Nat, +hn: {25n == n : Nat}, +b: Nat, +hb: Dg.Eq(1n, b), +g1: Nat, +fg1: Ne.Fits(25n, g1)) ->
  Root.Res(n, 16777216, g1, 0n, Q.times2(25n, g1)):
  root.go.inv(n, b, hb, 16777216, Q.times2(25n, g1), g1, 0n,
    (%hn : Li.Le(_, 25n); {==}),
    (%hn : StepR(_, b, 16777216); Equal.trans(U32, 16777216, O.Left(Gr.U(b), 24n), Gr.U(Q.times2(24n, b)), (%hb : {16777216 == O.Left(Gr.U(_), 24n) : U32}; {==}), Nu.left(24n, b))),
    (%hn : Dg.Eq(Q.times2(_, g1), Q.times2(25n, g1)); {==}),
    (%hn : Li.Le(1n+g1, Q.times2(_, b)); fits.pow.le(25n, g1, b, hb, fg1)),
    (%hn : Li.Le(Q.times2(_, b), Q.times2(25n, b)); K.le.refl(Q.times2(25n, b))))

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
      {\{False: \{LT: h2 => {==}; \{EQ: h2 => {==}; \{GT: h2 => h2; \{}}}}; \{True: \{LT: h2 => {==}; \{EQ: h2 => {==}; \{GT: h2 => h2; \{}}}}; \{}}} : @b2: Bool -> @c2: Cmp -> @h2: {Cmp.is_le(c2) == True{} : Bool} -> {Cmp.is_le(Word.cmp.fin(False{}, b2, c2)) == True{} : Bool}}(True{}, Word.cmp(p, Word.and(p, t, u), t), word.and.le(p, t, u))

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

# LAW: sqrt gives Float32.sqrt
def sqrt() -> Lw.Law(F32.Flo.sqrt{}):
  Fls.turn(F32.Flo.sqrt{}, +o => +m => +x1 => +x2 => +y1 => +y2 => +u => +w => +fs => +fe => +fm => _ =>
    {\{Tuple: +n2 => +hn2 => (%same(n2, hn2) : St.Ends(o, m, Lw.Bits(F32.Flo.sqrt{}, x1, y1), R.Run(_, 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)); run.of(n2, o, m, x1, x2, y1, y2, x1, u, w, fs, fe, fm, Lw.Bits(F32.Flo.sqrt{}, x1, y1), {\{Vi.View.zero: +s => +hx => (%Equal.sym(U32, x1, Ro.Sign(s), hx) : {Root(n2, _) == U32{F32.Float32.sqrt(Me.Word.of(_))} : U32}; By.bool(s, s2 => {Root(n2, Ro.Sign(s2)) == U32{F32.Float32.sqrt(Me.Word.of(Ro.Sign(s2)))} : U32}, {==}, {==})); \{Vi.View.inf: +s => +hx => (%Equal.sym(U32, x1, U32{Fi.Inf(s)}, hx) : {Root(n2, _) == U32{F32.Float32.sqrt(Me.Word.of(_))} : U32}; By.bool(s, s3 => {Root(n2, U32{Fi.Inf(s3)}) == U32{F32.Float32.sqrt(Me.Word.of(U32{Fi.Inf(s3)}))} : U32}, {==}, {==})); \{Vi.View.nan: +c => +hcls => +hmore => (+inf_lt_abs = {\{U32: +wa => \{U32: +wb => h22 => (%Equal.sym(Cmp, Word.cmp(32n, wb, wa), Nat.cmp(N.to(32n, wb), N.to(32n, wa)), Q.cmp.to(32n, wb, wa)) : {Cmp.is_lt(_) == True{} : Bool}; nat.gt.lt(N.to(32n, wa), N.to(32n, wb), (%Q.cmp.to(32n, wa, wb) : {_ == GT{} : Cmp}; h22))); \{}}; \{}} : @a2: U32 -> @b22: U32 -> @h22: {U32.cmp(a2, b22) == GT{} : Cmp} -> {U32.is_lt(b22, a2) == True{} : Bool}}(Vi.Abs(x1), 2139095040, hmore); +inf_lt_x = Q.lt.le.trans(2139095040, Vi.Abs(x1), x1, inf_lt_abs, {\{U32: w2 => word.and.le(32n, w2, Me.Word.of(2147483647)); \{}} : @x22: U32 -> {U32.is_le(Vi.Abs(x22), x22) == True{} : Bool}}(x1)); +nz2 = Q.eq.sym(0, Vi.Abs(x1), False{}, Q.lt.ne(0, Vi.Abs(x1), Q.lt.trans(0, 2139095040, Vi.Abs(x1), {==}, inf_lt_abs))); %Equal.sym(Bool, U32.is_eq(Vi.Abs(x1), 0), False{}, nz2) : {Bool.pick(U32, _, x1, Bool.pick(U32, U32.is_lt(2139095040, x1), 2143289344, Bool.pick(U32, U32.is_eq(x1, 2139095040), x1, Root.num(n2, x1)))) == U32{F32.Float32.sqrt(Me.Word.of(x1))} : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, x1), True{}, inf_lt_x) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_eq(x1, 2139095040), x1, Root.num(n2, x1))) == U32{F32.Float32.sqrt(Me.Word.of(x1))} : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x1)), Fl.Float.Class.nan{c}, hcls) : {2143289344 == Mt.Out(52n, Fl.Float.sqrt.class(23n, 24n, _)) : U32}; {==}); \{Vi.View.number: +s => +e => +g => \{Vi.Number: +hsz => +hcls => +fg => +most => +all => +some => +full => +hdig => +hdig_a => +less => (%Equal.sym(U32, x1, Vi.X(s, Cl.Size(e, g)), hsz) : {Root(n2, _) == U32{F32.Float32.sqrt(Me.Word.of(_))} : U32}; By.bool(s, s4 => @+h2: Vi.Number<Vi.X(s4, Cl.Size(e, g)), s4, e, g> -> {Root(n2, Vi.X(s4, Cl.Size(e, g))) == U32{F32.Float32.sqrt(Me.Word.of(Vi.X(s4, Cl.Size(e, g))))} : U32}, +h2 => {\{Vi.Number: _ => +hcls3 => _ => _ => +all3 => +some3 => _ => _ => _ => _ => (+x3 = Vi.X(True{}, Cl.Size(e, g)); +nz3 = {(%Equal.sym(U32, Vi.Abs(x3), Gr.U(Cl.Size(e, g)), Vi.abs(True{}, Cl.Size(e, g), all3)) : {U32.is_eq(_, 0) == False{} : Bool}; size.ne.zero(e, g, all3, some3)) : {U32.is_eq(Vi.Abs(x3), 0) == False{} : Bool}}; %Equal.sym(Bool, U32.is_eq(Vi.Abs(x3), 0), False{}, nz3) : {Bool.pick(U32, _, x3, Bool.pick(U32, U32.is_lt(2139095040, x3), 2143289344, Bool.pick(U32, U32.is_eq(x3, 2139095040), x3, Root.num(n2, x3)))) == U32{F32.Float32.sqrt(Me.Word.of(x3))} : U32}; %Equal.sym(Bool, U32.is_lt(2139095040, x3), True{}, (+lo = Sd.Word.low(31n, 1n, Me.Word.of(2139095040)); %Equal.sym(Cmp, Word.cmp(32n, W.cat(31n, 1n, lo, WCon{False{}, WNil{}}), W.cat(31n, 1n, N.from(31n, Cl.Size(e, g)), WCon{True{}, WNil{}})), W.seq(Word.cmp(1n, WCon{False{}, WNil{}}, WCon{True{}, WNil{}}), Word.cmp(31n, lo, N.from(31n, Cl.Size(e, g)))), W.cmp.cat(31n, 1n, lo, N.from(31n, Cl.Size(e, g)), WCon{False{}, WNil{}}, WCon{True{}, WNil{}})) : {Cmp.is_lt(_) == True{} : Bool}; {==})) : {Bool.pick(U32, _, 2143289344, Bool.pick(U32, U32.is_eq(x3, 2139095040), x3, Root.num(n2, x3))) == U32{F32.Float32.sqrt(Me.Word.of(x3))} : U32}; %Equal.sym(Fl.Float.Class<24n>, Cl.Class(Me.Word.of(x3)), Mt.Num(23n, True{}, g, Vi.Low(e)), hcls3) : {2143289344 == Mt.Out(52n, Fl.Float.sqrt.class(23n, 24n, _)) : U32}; {==}); \{}} : @+h4: Vi.Number<Vi.X(True{}, Cl.Size(e, g)), True{}, e, g> -> {Root(n2, Vi.X(True{}, Cl.Size(e, g))) == U32{F32.Float32.sqrt(Me.Word.of(Vi.X(True{}, Cl.Size(e, g))))} : U32}}(h2), +h2 => {\{Vi.Number: _ => +hcls2 => +fg3 => +most2 => +all2 => +some2 => _ => +hdig2 => _ => +less2 => pure.pos.of(n2, hn2, e, g, Vi.X(False{}, Cl.Size(e, g)), {==}, hcls2, (%Equal.sym(U32, Vi.Abs(Vi.X(False{}, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.abs(False{}, Cl.Size(e, g), all2)) : {U32.is_eq(_, 0) == False{} : Bool}; size.ne.zero(e, g, all2, some2)), (%Equal.trans(U32, Vi.Abs(Vi.X(False{}, Cl.Size(e, g))), Gr.U(Cl.Size(e, g)), Vi.X(False{}, Cl.Size(e, g)), Vi.abs(False{}, Cl.Size(e, g), all2), Vi.plain(Cl.Size(e, g), all2)) : {U32.is_lt(_, 2139095040) == True{} : Bool}; Equal.cong(Cmp, Bool, c2 => Cmp.is_lt(c2), U32.cmp(Vi.Abs(Vi.X(False{}, Cl.Size(e, g))), 2139095040), LT{}, less2)), {\{Tuple: +k => \{Tuple: +top => +lk => {\{Tuple: +b => +hb => pure.pos.go(n2, hn2, e, g, k, b, U32.to_nat(65436), U32.to_nat(65036), hb, {==}, {==}, top, lk, fg3, most2, hdig2, pure.pos.res(n2, hn2, b, hb, Q.times2(Fi.One(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e))), Q.times2(Nat.sub(23n, k), g)), pow2.fits(Q.odd(Nat.add(Nat.sub(874n, Nat.sub(23n, k)), e)), 24n, Q.times2(Nat.sub(23n, k), g), Dg.fits.of(23n, Q.times2(Nat.sub(23n, k), g), pos.tg0(k, Nat.sub(23n, k), g, top, K.le.sub(k, 23n, lk))))), N.from(100n, Q.times2(Nat.add(50n, Fi.One(Bool.not(Q.odd(e)))), g)), {==}, isqrt.spec(50n, 52n, N.from(100n, Q.times2(Nat.add(50n, Fi.One(Bool.not(Q.odd(e)))), g)), {==})); \{}} : @pb2: Sigma<&2, &2, Nat, b2 => Dg.Eq(1n, b2)> -> {Root.num(n2, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}}((1n, {==})); \{}}; \{}} : @sg2: Dg.Some(24n, g) -> {Root.num(n2, Vi.X(False{}, Cl.Size(e, g))) == Mt.Out(52n, Fl.Float.Class.num{Fl.Float.Real.sqrt(23n, 24n, N.from(24n, g), Vi.Low(e))}) : U32}}(By.nat(g, g2 => @+fg2: Ne.Fits(24n, g2) -> @nz: {Nat.is_eq(g2, 0n) == False{} : Bool} -> Dg.Some(24n, g2), +fg2 => nz => K.ft(Dg.Some(24n, 0n), nz), +p => +fg2 => nz => Dg.some(24n, p, fg2))(fg3)(some2))); \{}} : @+h3: Vi.Number<Vi.X(False{}, Cl.Size(e, g)), False{}, e, g> -> {Root(n2, Vi.X(False{}, Cl.Size(e, g))) == U32{F32.Float32.sqrt(Me.Word.of(Vi.X(False{}, Cl.Size(e, g))))} : U32}}(h2))(Vi.Number{{==}, (%hsz : {Cl.Class(Me.Word.of(_)) == Mt.Num(23n, s, g, Vi.Low(e)) : Fl.Float.Class<24n>}; hcls), fg, most, all, some, full, (%hsz : K.P2({Vi.DigV(_) == Gr.U(g) : U32}, {Vi.DigE(_) == Gr.U(1n+e) : U32}); hdig), (%hsz : K.P2({Vi.DigV(Vi.Abs(_)) == Gr.U(g) : U32}, {Vi.DigE(Vi.Abs(_)) == Gr.U(1n+e) : U32}); hdig_a), (%hsz : {U32.cmp(Vi.Abs(_), Vi.Inf()) == LT{} : Cmp}; less)})); \{}}; \{}}}}} : @v2: Vi.View<x1> -> {Root(n2, x1) == U32{F32.Float32.sqrt(Me.Word.of(x1))} : U32}}(Vi.view(x1)), {==})); \{}} : @p2: Sigma<&2, &2, Nat, n3 => {25n == n3 : Nat}> -> St.Ends(o, m, Lw.Bits(F32.Flo.sqrt{}, x1, y1), R.Run(Ma.Float.root(), 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m))}((25n, {==})))
