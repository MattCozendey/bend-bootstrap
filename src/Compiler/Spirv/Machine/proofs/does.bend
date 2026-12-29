import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./operand.bend as O
import ./tail.bend as T
import ./step.bend as S
import ./given.bend as G

# The turn of an operation
# ========================
#
# What an operation does (Does), and then the words that it gives, are a turn of the machine.

def none.after(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, q: Sigma<&2, &2, U32, u2 => Sigma<&2, &2, U32, w2 => {S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[Bool.pick(U32, stop, 0, run), left, pc, next2, fp2, alt2, sp2, two, acc2, n, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, 0, to, ok, u2, w2, fs, fe, fm], m2}} : R.End()}>>, h: S.Plain(n)) ->
  T.Is(R.Then(S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m2}):
  (+u2, q1) = q
  (+w2, q2) = q1
  R.then(e => T.Is(e, T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m2}), S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next2, fp2, alt2, sp2, two, acc2, n, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, 0, to, ok, u2, w2, fs, fe, fm], m2, q2,
    G.none(n, stop, m2, run, left, pc, next2, fp2, alt2, sp2, two, acc2, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, to, ok, u2, w2, fs, fe, fm, h))

# it gives no word
def none(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, i: S.Ins(m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 0, m2), +h: S.Plain(n)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m2):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many0 => +to0 => +ok => +u => +w => +fs => +fe => +fm => S.turn(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m2}, run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many0, to0, ok, u, w, fs, fe, fm, i, +pa2 => +pb2 => +u3 => +w3 =>
    none.after(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, run, left, pa2, pb2, ok, u3, w3, fs, fe, fm, q(run)(left)(pa2)(pb2)(ok)(u3)(w3)(fs)(fe)(fm), h))

def one.after(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, q: Sigma<&2, &2, U32, u2 => Sigma<&2, &2, U32, w2 => {S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[Bool.pick(U32, stop, 0, run), left, pc, next2, fp2, alt2, sp2, two, acc2, n, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, 1, to, ok, u2, w2, fs, fe, fm], m2}} : R.End()}>>, h: S.Plain(n), hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}) ->
  T.Is(R.Then(S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m3}):
  (+u2, q1) = q
  (+w2, q2) = q1
  R.then(e => T.Is(e, T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m3}), S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next2, fp2, alt2, sp2, two, acc2, n, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, 1, to, ok, u2, w2, fs, fe, fm], m2, q2,
    G.one(n, stop, m2, run, left, pc, next2, fp2, alt2, sp2, two, acc2, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, to, ok, u2, w2, fs, fe, fm, m3, h, hw))

# it gives one word
def one(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, i: S.Ins(m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 1, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m3):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many0 => +to0 => +ok => +u => +w => +fs => +fe => +fm => S.turn(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m3}, run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many0, to0, ok, u, w, fs, fe, fm, i, +pa2 => +pb2 => +u3 => +w3 =>
    one.after(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, run, left, pa2, pb2, ok, u3, w3, fs, fe, fm, q(run)(left)(pa2)(pb2)(ok)(u3)(w3)(fs)(fe)(fm), h,  hw))

def both.after(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, q: Sigma<&2, &2, U32, u2 => Sigma<&2, &2, U32, w2 => {S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[Bool.pick(U32, stop, 0, run), left, pc, next2, fp2, alt2, sp2, two, acc2, n, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, 2, to, ok, u2, w2, fs, fe, fm], m2}} : R.End()}>>, h: S.Plain(n), hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, hw2: {T.Puts(m3, 0, U32.add(S.Place(to, d2), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, a: {U32.add(U32.add(S.Place(to, d2), 2), 1) == U32.add(S.Place(to, d2), 3) : U32}) ->
  T.Is(R.Then(S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0), T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m4}):
  (+u2, q1) = q
  (+w2, q2) = q1
  R.then(e => T.Is(e, T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m4}), S.Op.run(n, pc, fp, alt, sp, two, acc, e1, d1, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0, [Bool.pick(U32, stop, 0, run), left, pc, next2, fp2, alt2, sp2, two, acc2, n, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, 2, to, ok, u2, w2, fs, fe, fm], m2, q2,
    G.both(n, stop, m2, run, left, pc, next2, fp2, alt2, sp2, two, acc2, e1, pa, pb, d2, x1, x2, y1, y2, rl, rh, to, ok, u2, w2, fs, fe, fm, m3, m4, h, hw, hw2, a))

# it gives two words, the second one is y
def both(+n: U32, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e1: U32, +d1: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +stop: Bool, +next2: U32, +fp2: U32, +alt2: U32, +sp2: U32, +acc2: U32, +d2: U32, +rl: U32, +rh: U32, +to: U32, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, i: S.Ins(m, pc, fp, n, e1, d1, x1, x2, y1, y2), q: S.Does(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, 2, m2), +h: S.Plain(n), +hw: {T.Puts(m2, 0, S.Place(to, d2), rl, rh) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw2: {T.Puts(m3, 0, U32.add(S.Place(to, d2), 2), y1, y2) == Some{m4} : Maybe<&2, Mm.Buffers>}, +a: {U32.add(U32.add(S.Place(to, d2), 2), 1) == U32.add(S.Place(to, d2), 3) : U32}) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, stop, next2, fp2, alt2, sp2, acc2, m4):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl0 => +rh0 => +many0 => +to0 => +ok => +u => +w => +fs => +fe => +fm => S.turn(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, T.Kept{T.Go.run(left, Bool.pick(U32, stop, 0, run)), T.Go.left(left), next2, fp2, alt2, sp2, two, acc2, m4}, run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl0, rh0, many0, to0, ok, u, w, fs, fe, fm, i, +pa2 => +pb2 => +u3 => +w3 =>
    both.after(n, two, pc, fp, alt, sp, acc, e1, d1, x1, x2, y1, y2, m, stop, next2, fp2, alt2, sp2, acc2, d2, rl, rh, to, m2, m3, m4, run, left, pa2, pb2, ok, u3, w3, fs, fe, fm, q(run)(left)(pa2)(pb2)(ok)(u3)(w3)(fs)(fe)(fm), h,  hw, hw2, a))
