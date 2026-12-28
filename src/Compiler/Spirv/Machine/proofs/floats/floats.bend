import Base
import ../../../../../Shared/f32.bend as F32
import ../../../../../Spirv/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../tail.bend as T
import ../step.bend as S
import ./law.bend as Lw
import ./state.bend as St

# From the run of a float operation to its turn
# =============================================

def Body(f: F32.Flo) -> Sh.Code:
  match f:
    case F32.Flo.add{}:
      Ma.Let(Ma.YL(), Ma.Xor(Ma.Y(), Ma.Shl(Ma.Eq(Ma.V(Ma.Code()), Ma.K(72)), 31)), Ma.Float.add())
    case F32.Flo.sub{}:
      Ma.Let(Ma.YL(), Ma.Xor(Ma.Y(), Ma.Shl(Ma.Eq(Ma.V(Ma.Code()), Ma.K(72)), 31)), Ma.Float.add())
    case F32.Flo.mul{}:
      Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)))
    case F32.Flo.div{}:
      Ma.Float.times(Ma.Eq(Ma.V(Ma.Code()), Ma.K(74)))
    case F32.Flo.sqrt{}:
      Ma.Float.root()
    case F32.Flo.floor{}:
      Ma.Float.whole(Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31))))
    case F32.Flo.ceil{}:
      Ma.Float.whole(Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31))))
    case F32.Flo.trunc{}:
      Ma.Float.whole(Ma.Eq(Ma.V(Ma.Code()), Ma.Sub(Ma.K(77), Ma.Shr(Ma.X(), 31))))
    case F32.Flo.convert{}:
      Ma.Float.nat()

def Kept(+o: St.Frame, m2: Mm.Buffers) -> T.Kept:
  T.Kept{T.Go.run(St.Frame.left(o), St.Frame.run(o)), T.Go.left(St.Frame.left(o)), St.Frame.next(o), St.Frame.fp(o), St.Frame.alt(o), St.Frame.sp(o), St.Frame.two(o), St.Frame.acc(o), m2}

def give.at(+o: St.Frame, +m: Mm.Buffers, +m2: Mm.Buffers, +r: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  hw: {T.Puts(m, 0, S.Place(St.Frame.to(o), St.Frame.pd(o)), r, St.Frame.rh(o)) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Then(R.Then(R.Run(Ma.Give(), 0, 0, St.V(o, xl, xh, yl, yh, r, u, w, fs, fe, fm), m), Ma.Given(), 0, 0), T.Last(), 0, 0), Kept(o, m2)):
  T.puts(e0 => T.Is(R.Then(R.Then(e0, Ma.End(), 0, 0), T.Last(), 0, 0), Kept(o, m2)),
    0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()),
    Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()},
    0, 0, [St.Frame.run(o), St.Frame.left(o), St.Frame.pc(o), St.Frame.next(o), St.Frame.fp(o), St.Frame.alt(o), St.Frame.sp(o), St.Frame.two(o), St.Frame.acc(o), St.Frame.code(o), St.Frame.pe(o), St.Frame.pa(o), St.Frame.pb(o), St.Frame.pd(o), xl, xh, yl, yh, r, St.Frame.rh(o), 1, St.Frame.to(o), St.Frame.ok(o), S.Place(St.Frame.to(o), St.Frame.pd(o)), w, fs, fe, fm],
    m, S.Place(St.Frame.to(o), St.Frame.pd(o)), r, St.Frame.rh(o), m2, {==}, {==}, c => {==}, c => {==}, hw,
    T.last(0, 0, m2, St.Frame.run(o), St.Frame.left(o), St.Frame.pc(o), St.Frame.next(o), St.Frame.fp(o), St.Frame.alt(o), St.Frame.sp(o), St.Frame.two(o), St.Frame.acc(o), St.Frame.code(o), St.Frame.pe(o), St.Frame.pa(o), St.Frame.pb(o), St.Frame.pd(o), xl, xh, yl, yh, r, St.Frame.rh(o), 1, St.Frame.to(o), St.Frame.ok(o), S.Place(St.Frame.to(o), St.Frame.pd(o)), w, fs, fe, fm))

def after(f: F32.Flo, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(f, x1, y1),
    R.Run(Body(f), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)),
  hw: {T.Puts(m, 0, S.Place(fp, d), Lw.Bits(f, x1, y1), x2) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Then(S.Op.run(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0),
    T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}):
  match f:
    case F32.Flo.add{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(e0, Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 71, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.add{}, x1, y1),
        R.Run(Body(F32.Flo.add{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 71, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 71, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.add{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.sub{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(e0, Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 72, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.sub{}, x1, y1),
        R.Run(Body(F32.Flo.sub{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 72, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 72, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.sub{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.mul{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 73, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.mul{}, x1, y1),
        R.Run(Body(F32.Flo.mul{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 73, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 73, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.mul{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.div{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 74, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.div{}, x1, y1),
        R.Run(Body(F32.Flo.div{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 74, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 74, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.div{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.sqrt{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 75, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.sqrt{}, x1, y1),
        R.Run(Body(F32.Flo.sqrt{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 75, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 75, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.sqrt{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.floor{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 76, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.floor{}, x1, y1),
        R.Run(Body(F32.Flo.floor{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 76, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 76, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.floor{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.ceil{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 77, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.ceil{}, x1, y1),
        R.Run(Body(F32.Flo.ceil{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 77, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 77, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.ceil{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.trunc{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 78, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.trunc{}, x1, y1),
        R.Run(Body(F32.Flo.trunc{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 78, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 78, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.trunc{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))
    case F32.Flo.convert{}:
      St.after(e0 => T.Is(R.Then(R.Then(R.Then(R.Then(R.Then(R.Then(e0, Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.End(), 0, 0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
          T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}),
        St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 79, e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(F32.Flo.convert{}, x1, y1),
        R.Run(Body(F32.Flo.convert{}), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 79, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
        +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
          give.at(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 79, e, pa, pb, d, x2, fp, ok}, m, m2, Lw.Bits(F32.Flo.convert{}, x1, y1), xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw))

# from the run of Body(f) to the law of f
def turn(+f: F32.Flo,
  go: @+o: St.Frame -> @+m: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 ->
    {St.Frame.code(o) == Ma.Op.number(Ma.Op.flo{f}) : U32} ->
    St.Ends(o, m, Lw.Bits(f, x1, y1), R.Run(Body(f), 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m))) -> Lw.Law(f):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +x1 => +x2 => +y1 => +y2 => +m => +m2 => i => hw =>
    +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many0 => +to0 => +ok => +u => +w => +fs => +fe => +fm =>
      S.turn(Ma.Op.number(Ma.Op.flo{f}), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m,
        T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2},
        run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many0, to0, ok, u, w, fs, fe, fm, i,
        +pa2 => +pb2 => +u3 => +w3 =>
          after(f, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa2, pb2, ok, u3, w3, fs, fe, fm,
            go(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa2, pb2, d, x2, fp, ok})(m)(x1)(x2)(y1)(y2)(u3)(w3)(fs)(fe)(fm)({==}), hw))
