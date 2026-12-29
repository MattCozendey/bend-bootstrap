import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./operand.bend as O
import ./tail.bend as T
import ./step.bend as S

# After the operation
# ===================

def plain(-P: R.End() -> Data, +n: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: S.Plain(n), go: P(R.Then(R.Run(Ma.Given(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), T.Last(), 0, 0))) ->
  P(R.Run(Ma.Tested(T.Last()), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)):
  (h1, h2) = h
  %Equal.sym(Bool, U32.is_lt(U32.and(n, 127), 6), False{}, h1) : P(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(_), 0), R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), R.Run(Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)), T.Last(), 0, 0))
  %Equal.sym(Bool, U32.is_lt(U32.and(n, 127), 71), True{}, h2) : P(R.Then(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(_), 0), Some{Me.St{[run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m}}, R.Run(Ma.Floats(), 0, 0, [run, left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m)), Ma.Given(), 0, 0), T.Last(), 0, 0))
  go

def Left(stop: Bool, +run: U32, +left: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, m: Mm.Buffers) -> T.Kept:
  T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next, fp, alt, sp, two, acc, m}

# it gives no word
def none(+n: U32, +stop: Bool, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: S.Plain(n)) -> T.Is(R.Run(Ma.Tested(T.Last()), 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 0, to, ok, u, w, fs, fe, fm], m), Left(stop, run, left, next, fp, alt, sp, two, acc, m)):
  plain(e => T.Is(e, Left(stop, run, left, next, fp, alt, sp, two, acc, m)), n, m, Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 0, to, ok, u, w, fs, fe, fm, h, T.last(0, 0, m, Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 0, to, ok, u, w, fs, fe, fm))

# one word
def one(+n: U32, +stop: Bool, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +m2: Mm.Buffers, h: S.Plain(n), hw: {T.Puts(m, 0, S.Place(to, pd), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Run(Ma.Tested(T.Last()), 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 1, to, ok, u, w, fs, fe, fm], m), Left(stop, run, left, next, fp, alt, sp, two, acc, m2)):
  plain(e => T.Is(e, Left(stop, run, left, next, fp, alt, sp, two, acc, m2)), n, m, Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 1, to, ok, u, w, fs, fe, fm, h,
    T.puts(e => T.Is(R.Then(R.Then(e, Ma.End(), 0, 0), T.Last(), 0, 0), Left(stop, run, left, next, fp, alt, sp, two, acc, m2)), 0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()}, 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 1, to, ok, S.Place(to, pd), w, fs, fe, fm], m, S.Place(to, pd), rl, rh, m2, {==}, {==}, c => {==}, c => {==}, hw, T.last(0, 0, m2, Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 1, to, ok, S.Place(to, pd), w, fs, fe, fm)))

# two words: the second one is y
def both(+n: U32, +stop: Bool, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, h: S.Plain(n), hw: {T.Puts(m, 0, S.Place(to, pd), rl, rh) == Some{m2} : Maybe<&2, Mm.Buffers>},
  hw2: {T.Puts(m2, 0, U32.add(S.Place(to, pd), 2), yl, yh) == Some{m3} : Maybe<&2, Mm.Buffers>}, a: {U32.add(U32.add(S.Place(to, pd), 2), 1) == U32.add(S.Place(to, pd), 3) : U32}) ->
  T.Is(R.Run(Ma.Tested(T.Last()), 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 2, to, ok, u, w, fs, fe, fm], m), Left(stop, run, left, next, fp, alt, sp, two, acc, m3)):
  plain(e => T.Is(e, Left(stop, run, left, next, fp, alt, sp, two, acc, m3)), n, m, Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 2, to, ok, u, w, fs, fe, fm, h,
    T.puts(e => T.Is(R.Then(R.Then(e, Ma.End(), 0, 0), T.Last(), 0, 0), Left(stop, run, left, next, fp, alt, sp, two, acc, m3)), 0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End())), Ma.End(), Ma.End()}, 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 2, to, ok, S.Place(to, pd), w, fs, fe, fm], m, S.Place(to, pd), rl, rh, m2, {==}, {==}, c => {==}, c => {==}, hw,
      T.puts(e => T.Is(R.Then(R.Then(R.Then(e, Ma.End(), 0, 0), Ma.End(), 0, 0), T.Last(), 0, 0), Left(stop, run, left, next, fp, alt, sp, two, acc, m3)), 0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End(), 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 2, to, ok, S.Place(to, pd), w, fs, fe, fm], m2, U32.add(S.Place(to, pd), 2), yl, yh, m3, {==}, {==},
        c => R.some(U32.add(S.Place(to, pd), 3), U32.add(U32.add(S.Place(to, pd), 2), 1), Equal.sym(U32, U32.add(U32.add(S.Place(to, pd), 2), 1), U32.add(S.Place(to, pd), 3), a)), c => {==}, hw2, T.last(0, 0, m3, Bool.pick(U32, stop, 0, run), left, pc, next, fp, alt, sp, two, acc, n, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, 2, to, ok, S.Place(to, pd), w, fs, fe, fm))))
