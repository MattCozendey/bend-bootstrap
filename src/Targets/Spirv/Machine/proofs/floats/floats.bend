import Base
import ../../../../../Shared/f32.bend as F32
import ../../../../../Shared/proofs/kit.bend as K
import ../../../Model/shared/memory.bend as Mm
import ../../../Shader/impl.bend as Sh
import ../../../Shader/proofs/meaning.bend as Me
import ../../impl.bend as Ma
import ../run.bend as R
import ../tail.bend as T
import ../step.bend as S
import ../together.bend as Tg
import ../may.bend as My
import ../given.bend as G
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

def Floats.of(c0: Sh.Code, c1: Sh.Code, c2: Sh.Code, c3: Sh.Code, c4: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.Until(1), c0,
    Sh.Code.if{Ma.Until(3), c1,
      Sh.Code.if{Ma.Until(4), c2,
        Sh.Code.if{Ma.Until(7), c3, c4, Ma.End()}, Ma.End()}, Ma.End()}, Ma.Give()}

def Tested.of(c: Sh.Code, d: Sh.Code) -> Sh.Code:
  Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6)),
    Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()},
    Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), c, Ma.Given()}, d}

def Pick.code(f: F32.Flo, +c0: Sh.Code, +c1: Sh.Code, +c2: Sh.Code, +c3: Sh.Code, +c4: Sh.Code) -> Sh.Code:
  match f:
    case F32.Flo.add{}:
      c0
    case F32.Flo.sub{}:
      c0
    case F32.Flo.mul{}:
      c1
    case F32.Flo.div{}:
      c1
    case F32.Flo.sqrt{}:
      c2
    case F32.Flo.floor{}:
      c3
    case F32.Flo.ceil{}:
      c3
    case F32.Flo.trunc{}:
      c3
    case F32.Flo.convert{}:
      c4

def body.eq(f: F32.Flo) ->
  {Body(f) == Pick.code(f, Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})) : Sh.Code}:
  match f:
    case F32.Flo.add{}:
      {==}
    case F32.Flo.sub{}:
      {==}
    case F32.Flo.mul{}:
      {==}
    case F32.Flo.div{}:
      {==}
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def tested.eq(d: Sh.Code) ->
  {Ma.Tested(d) == Tested.of(Floats.of(Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})), d) : Sh.Code}:
  {==}

def ends.code(+c1: Sh.Code, +c2: Sh.Code, +o: St.Frame, +m: Mm.Buffers, +r: U32, +vs: List<&2, U32>,
  e: {c1 == c2 : Sh.Code}, h: St.Ends(o, m, r, R.Run(c1, 0, 0, vs, m))) ->
  St.Ends(o, m, r, R.Run(c2, 0, 0, vs, m)):
  %e : St.Ends(o, m, r, R.Run(_, 0, 0, vs, m))
  h

def op.done(f: F32.Flo, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers,
  +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) ->
  {S.Op.run(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) ==
    Some{Me.St{St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m}} : R.End()}:
  match f:
    case F32.Flo.add{}:
      {==}
    case F32.Flo.sub{}:
      {==}
    case F32.Flo.mul{}:
      {==}
    case F32.Flo.div{}:
      {==}
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def Wrap(n: Nat, e: R.End()) -> R.End():
  match n:
    case 0n: e
    case 1n+p: R.Then(Wrap(p, e), Ma.End(), 0, 0)

def wrap.at(n: Nat, +vs: List<&2, U32>, +m: Mm.Buffers) -> {Wrap(n, Some{Me.St{vs, m}}) == Some{Me.St{vs, m}} : R.End()}:
  match n:
    case 0n: {==}
    case 1n+p:
      %Equal.sym(R.End(), Wrap(p, Some{Me.St{vs, m}}), Some{Me.St{vs, m}}, wrap.at(p, vs, m)) : {R.Then(_, Ma.End(), 0, 0) == Some{Me.St{vs, m}} : R.End()}
      {==}

def floats.go(+n: Nat, +code: U32, +c: Sh.Code, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}, m, r,
    R.Run(c, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)),
  hw: {T.Puts(m, 0, S.Place(fp, d), r, x2) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Then(R.Then(R.Then(Wrap(n, R.Run(c, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0),
    T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}):
  +o : St.Frame = St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}
  St.after(e0 => T.Is(R.Then(R.Then(R.Then(Wrap(n, e0), Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0), Kept(o, m2)),
    o, m, r, R.Run(c, 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
    +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
      (%Equal.sym(R.End(), Wrap(n, St.At(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2)), St.At(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2),
        wrap.at(n, St.V(o, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2), m)) :
        T.Is(R.Then(R.Then(R.Then(_, Ma.Give(), 0, 0), Ma.Given(), 0, 0), T.Last(), 0, 0), Kept(o, m2));
       give.at(o, m, m2, r, xl2, xh2, yl2, yh2, u2, w2, fs2, fe2, fm2, hw)))

def floats.run(f: F32.Flo, +c0: Sh.Code, +c1: Sh.Code, +c2: Sh.Code, +c3: Sh.Code, +c4: Sh.Code,
  +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, r,
    R.Run(Pick.code(f, c0, c1, c2, c3, c4), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)),
  hw: {T.Puts(m, 0, S.Place(fp, d), r, x2) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Run(Tested.of(Floats.of(c0, c1, c2, c3, c4), T.Last()), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m),
    T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}):
  match f:
    case F32.Flo.add{}: floats.go(0n, 71, c0, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.sub{}: floats.go(0n, 72, c0, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.mul{}: floats.go(1n, 73, c1, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.div{}: floats.go(1n, 74, c1, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.sqrt{}: floats.go(2n, 75, c2, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.floor{}: floats.go(3n, 76, c3, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.ceil{}: floats.go(3n, 77, c3, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.trunc{}: floats.go(3n, 78, c3, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)
    case F32.Flo.convert{}: floats.go(3n, 79, c4, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, hw)

def after.tested(+f: F32.Flo, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(f, x1, y1),
    R.Run(Body(f), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)),
  hw: {T.Puts(m, 0, S.Place(fp, d), Lw.Bits(f, x1, y1), x2) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Run(Ma.Tested(T.Last()), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m),
    T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}):
  %Equal.sym(Sh.Code, Ma.Tested(T.Last()), Tested.of(Floats.of(Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})), T.Last()), tested.eq(T.Last())) :
    T.Is(R.Run(_, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), Kept(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m2))
  floats.run(f, Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{}),
    two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, Lw.Bits(f, x1, y1),
    ends.code(Body(f), Pick.code(f, Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})),
      St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(f, x1, y1), St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), body.eq(f), h),
    hw)

# The words that this touches
# ---------------------------

def go.may(+n: Nat, +code: U32, +c: Sh.Code, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}, m, r, R.Run(c, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)), +pl: My.Yes(My.Puts(two, S.Place(fp, d)))) ->
  My.Yes(My.Touches.may(two, Tg.After(R.Then(Wrap(n, R.Run(c, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)), Ma.Give(), 0, 0), ws => cs => Tg.Code.touches(Ma.Given(), 0, 0, 0, ws, cs)))):
  +o : St.Frame = St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, code, e, pa, pb, d, x2, fp, ok}
  St.after(e0 => My.Yes(My.Touches.may(two, Tg.After(R.Then(Wrap(n, e0), Ma.Give(), 0, 0), ws => cs => Tg.Code.touches(Ma.Given(), 0, 0, 0, ws, cs)))), o, m, r, R.Run(c, 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m), h,
    +xl2 => +xh2 => +yl2 => +yh2 => +u2 => +w2 => +fs2 => +fe2 => +fm2 =>
      (%Equal.sym(R.End(), Wrap(n, St.At(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2)), St.At(o, m, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2),
        wrap.at(n, St.V(o, xl2, xh2, yl2, yh2, r, u2, w2, fs2, fe2, fm2), m)) : My.Yes(My.Touches.may(two, Tg.After(R.Then(_, Ma.Give(), 0, 0), ws => cs => Tg.Code.touches(Ma.Given(), 0, 0, 0, ws, cs))));
       G.given.one(code, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, e, pa, pb, d, xl2, xh2, yl2, yh2, r, x2, fp, ok, u2, w2, fs2, fe2, fm2, pl)))

def run.may(f: F32.Flo, +c0: Sh.Code, +c1: Sh.Code, +c2: Sh.Code, +c3: Sh.Code, +c4: Sh.Code, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +r: U32,
  h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, r, R.Run(Pick.code(f, c0, c1, c2, c3, c4), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)), +pl: My.Yes(My.Puts(two, S.Place(fp, d))), +q: My.Fine(two, Floats.of(c0, c1, c2, c3, c4), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)) ->
  My.Fine(two, Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given()}, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m):
  match f:
    case F32.Flo.add{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 71, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(0n, 71, c0, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.sub{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 72, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(0n, 72, c0, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.mul{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 73, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(1n, 73, c1, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.div{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 74, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(1n, 74, c1, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.sqrt{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 75, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(2n, 75, c2, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.floor{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 76, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(3n, 76, c3, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.ceil{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 77, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(3n, 77, c3, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.trunc{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 78, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(3n, 78, c3, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))
    case F32.Flo.convert{}:
      My.if.then(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Floats.of(c0, c1, c2, c3, c4), Ma.Given(), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 79, e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, 0, {==}, {==}, q, go.may(3n, 79, c4, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, r, h, pl))

def floats.eq() -> {Ma.Floats() == Floats.of(Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})) : Sh.Code}:
  {==}

def tested.may(+f: F32.Flo, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(f, x1, y1), R.Run(Body(f), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)), +pl: My.Yes(My.Puts(two, S.Place(fp, d)))) -> My.Fine(two, Ma.Tested(T.Last()), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m):
  G.tested.may(two, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m,
    (%Equal.sym(Sh.Code, Ma.Floats(), Floats.of(Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})), floats.eq()) : My.Fine(two, Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), _, Ma.Given()}, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m);
     run.may(f, Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{}), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, Lw.Bits(f, x1, y1),
       ends.code(Body(f), Pick.code(f, Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})), St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(f, x1, y1), St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), body.eq(f), h), pl,
       My.quiet(Floats.of(Body(F32.Flo.add{}), Body(F32.Flo.mul{}), Body(F32.Flo.sqrt{}), Body(F32.Flo.floor{}), Body(F32.Flo.convert{})), two, 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, {==}, {==}))))

def op.quiet(f: F32.Flo) -> My.Yes(My.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(Ma.Op.number(Ma.Op.flo{f}), 127), 0)):
  match f:
    case F32.Flo.add{}:
      {==}
    case F32.Flo.sub{}:
      {==}
    case F32.Flo.mul{}:
      {==}
    case F32.Flo.div{}:
      {==}
    case F32.Flo.sqrt{}:
      {==}
    case F32.Flo.floor{}:
      {==}
    case F32.Flo.ceil{}:
      {==}
    case F32.Flo.trunc{}:
      {==}
    case F32.Flo.convert{}:
      {==}

def after.runs(+f: F32.Flo, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(f, x1, y1),
    R.Run(Body(f), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)),
  hw: {T.Puts(m, 0, S.Place(fp, d), Lw.Bits(f, x1, y1), x2) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Then(S.Op.run(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0),
    T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2}):
  R.then(e0 => T.Is(e0, Kept(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m2)),
    S.Op.run(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm),
    Ma.Tested(T.Last()), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m,
    op.done(f, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm),
    after.tested(f, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, h, hw))

def after(+f: F32.Flo, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers,
  +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32,
  +h: St.Ends(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, m, Lw.Bits(f, x1, y1),
    R.Run(Body(f), 0, 0, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m)),
  hw: {T.Puts(m, 0, S.Place(fp, d), Lw.Bits(f, x1, y1), x2) == Some{m2} : Maybe<&2, Mm.Buffers>}, +pl: My.Yes(My.Puts(two, S.Place(fp, d)))) ->
  K.P2(T.Is(R.Then(S.Op.run(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0),
    T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc,m2}), S.Rest.may(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm)):
  (after.runs(f, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa, pb, ok, u, w, fs, fe, fm, h, hw),
    S.rest.may(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, St.V(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa, pb, d, x2, fp, ok}, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m, op.done(f, pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm),
      S.Op.quiet(Ma.Op.number(Ma.Op.flo{f}), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, op.quiet(f)), tested.may(f, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, h, pl)))

# from the run of Body(f) to the law of f
def turn(+f: F32.Flo,
  go: @+o: St.Frame -> @+m: Mm.Buffers -> @+x1: U32 -> @+x2: U32 -> @+y1: U32 -> @+y2: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 ->
    {St.Frame.code(o) == Ma.Op.number(Ma.Op.flo{f}) : U32} ->
    St.Ends(o, m, Lw.Bits(f, x1, y1), R.Run(Body(f), 0, 0, St.V(o, x1, x2, y1, y2, x1, u, w, fs, fe, fm), m))) -> Lw.Law(f):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +x1 => +x2 => +y1 => +y2 => +m => +m2 => i => hw => +pl =>
    +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many0 => +to0 => +ok => +u => +w => +fs => +fe => +fm =>
      S.turn(Ma.Op.number(Ma.Op.flo{f}), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m,
        T.Kept{T.Go.run(left, run), T.Go.left(left), U32.add(pc, 4), fp, alt, sp, two, acc, m2},
        run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many0, to0, ok, u, w, fs, fe, fm, i,
        +pa2 => +pb2 => +u3 => +w3 =>
          after(f, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, m2, run, left, pa2, pb2, ok, u3, w3, fs, fe, fm,
            go(St.Frame{run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Ma.Op.number(Ma.Op.flo{f}), e, pa2, pb2, d, x2, fp, ok})(m)(x1)(x2)(y1)(y2)(u3)(w3)(fs)(fe)(fm)({==}), hw, pl))
