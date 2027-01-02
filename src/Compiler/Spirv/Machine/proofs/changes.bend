import Base
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./operand.bend as O
import ./tail.bend as T
import ./step.bend as S
import ./words.bend as W
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U3
import ../../../../Shared/proofs/numop.bend as Q
import ./terms.bend as Te

# Operations that change more than a local
# =======================================

# a: where the next cell goes
def Let.Add() -> Sh.Code:
  Ma.Let(Ma.Alt(), Ma.Add(Ma.V(Ma.Fp()), Ma.Shr(Ma.V(Ma.Two()), 1)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Ma.V(Ma.PE()), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.YL()), Ma.K(1)), Te.Let.var()))))

def Add.K() -> Sh.Exp:
  Ma.Add(Ma.K(64), Ma.Mul(Ma.V(Ma.Sp()), Ma.V(Ma.Two())))

def Let.Sub() -> Sh.Code:
  Ma.Let(Ma.Alt(), Ma.Sub(Ma.Add(Ma.Shl(Add.K(), 1), Ma.Shr(Ma.V(Ma.Two()), 1)), Ma.V(Ma.Fp())), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Next()), Ma.K(3))}, Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Next()), Ma.K(4)), Te.Let.var()))))

def add.of3(sp: U32) -> U32:
  U32.add(O.Left(U32.sub(sp, 1), 1n), 64)

def Let.Alt() -> Sh.Code:
  Ma.Let(Ma.Alt(), Ma.Add(Ma.V(Ma.Fp()), Ma.Shr(Ma.V(Ma.Two()), 1)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Ma.V(Ma.PE()), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.YL()), Ma.K(1)), Ma.Let(Ma.Many.var(), Ma.K(0), Ma.End())))))

def sub.Right(sp: U32, +two: U32, fp2: U32) -> U32:
  U32.sub(U32.add(O.Left(U32.add(64, U32.mul(U32.sub(sp, 1), two)), 1n), O.Right(two, 1n)), fp2)

def add.of2(sp: U32, two: U32) -> U32:
  U32.add(64, U32.mul(U32.add(sp, 1), two))

def add.Right(sp: U32, +two: U32) -> U32:
  U32.add(add.of2(sp, two), O.Right(two, 1n))

def new(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +a: U32, +m2: Mm.Buffers, +g: F.At(m, 0, 16, a), +hw: {Me.Write(m, 0, 16, U32.add(a, y1)) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  S.Does(49, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, 4), fp, alt, sp, 4294967295, d, a, U32.add(y2, U32.and(acc, x1)), fp, 1, m2):
  +t4 = Ma.Let(Ma.Acc(), Ma.K(4294967295), Te.Let.var())
  +t3 = Ma.Add(Ma.V(Ma.YHi()), Ma.And(Ma.V(Ma.Acc()), Ma.V(Ma.XL())))
  +t2 = Ma.Put(0, Ma.K(16), Ma.Add(Ma.V(Ma.U()), Ma.V(Ma.YL())), t4)
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, 4294967295, 49, e, pa, pb, d, x1, x2, y1, y2, a, U32.add(y2, U32.and(acc, x1)), 1, fp, ok, a, w, fs, fe, fm], m2}; (a, (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), Sh.Exp.at{0, Ma.K(16)}, Ma.Let(Ma.RL(), Ma.V(Ma.U()), Ma.Let(Ma.RH(), t3, t2)), 49, 49, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, a, R.at(0, Ma.K(16), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, 16, a, {==}, g),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), Ma.V(Ma.U()), Ma.Let(Ma.RH(), t3, t2), 49, 49, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, a, w, fs, fe, fm], m, a, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RH(), t3, t2, 49, 49, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e, pa, pb, d, x1, x2, y1, y2, a, x2, 0, fp, ok, a, w, fs, fe, fm], m, U32.add(y2, U32.and(acc, x1)), {==},
    R.put(e0 => {e0 == Some{t1} : R.End()}, 0, Ma.K(16), Ma.Add(Ma.V(Ma.U()), Ma.V(Ma.YL())), t4, 49, 49, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e, pa, pb, d, x1, x2, y1, y2, a, U32.add(y2, U32.and(acc, x1)), 0, fp, ok, a, w, fs, fe, fm], m, 16, U32.add(a, y1), m2, {==}, {==}, hw,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Acc(), Ma.K(4294967295), Te.Let.var(), 49, 49, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 49, e, pa, pb, d, x1, x2, y1, y2, a, U32.add(y2, U32.and(acc, x1)), 0, fp, ok, a, w, fs, fe, fm], m2, 4294967295, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 49, 49, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, 4294967295, 49, e, pa, pb, d, x1, x2, y1, y2, a, U32.add(y2, U32.and(acc, x1)), 0, fp, ok, a, w, fs, fe, fm], m2, 1, {==}, {==})))))))))

def call_arg(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(53, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, x1, x2, add.of2(sp, two), 1, m):
  run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w,
    {==}))

def set(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +hw: {T.Puts(m, 0, O.Left(d, 1n), x1, x2) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  S.Does(58, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, 4), fp, alt, sp, acc, d, x1, x2, fp, 0, m2):
  +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 58, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, O.Left(d, 1n), w, fs, fe, fm], m2}; (O.Left(d, 1n), (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), Ma.Shl(Ma.V(Ma.PD()), 1), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.XL()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.XHi()), Ma.End())), 58, 58, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 58, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, O.Left(d, 1n), {==},
    T.puts(e0 => {e0 == Some{t1} : R.End()}, 0, Ma.V(Ma.U()), Ma.V(Ma.XL()), Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.XHi()), Ma.End(), 58, 58, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 58, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, O.Left(d, 1n), w, fs, fe, fm], m, O.Left(d, 1n), x1, x2, m2, {==}, {==}, c => {==}, c => {==}, hw, {==})))))

def go(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(61, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc, d), fp, alt, sp, acc, d, x1, x2, fp, 0, m):
  run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w,
    {==}))

def jump(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) ->
  S.Does(62, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(d, 1), alt, fp, sp, acc, e, x1, x2, alt, 0, m):
  run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w,
    {==}))

def call(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +hw: {T.Puts(m, 0, U32.add(O.Left(sp, 1n), 64), pc, fp) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  S.Does(67, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(y1, 1), add.of2(sp, two), add.Right(sp, two), U32.add(sp, 1), acc, e, x1, x2, add.of2(sp, two), 0, m2):
  +t7 = Ma.Let(Ma.Many.var(), Ma.K(0), Ma.End())
  +t6 = add.Right(sp, two)
  +t5 = Ma.Let(Ma.Sp(), Ma.Add(Ma.V(Ma.Sp()), Ma.K(1)), Ma.Let(Ma.Fp(), Add.K(), Let.Alt()))
  +t4 = O.Left(sp, 1n)
  +t3 = add.of2(sp, two)
  +t2 = Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.YL()), Ma.K(1)), t7)
  +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1 = {Me.St{[Te.pick.of2(run), left, pc, U32.add(y1, 1), add.of2(sp, two), add.Right(sp, two), U32.add(sp, 1), two, acc, 67, e, pa, pb, e, x1, x2, y1, y2, x1, x2, 0, add.of2(sp, two), ok, U32.add(O.Left(sp, 1n), 64), w, fs, fe, fm], m2} : Me.St}; (U32.add(t4, 64), (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), Ma.Add(Ma.Shl(Ma.V(Ma.Sp()), 1), Ma.K(64)), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.Pc()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.Fp()), t5)), 67, 67, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 67, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.add(t4, 64), {==},
    T.puts(e0 => {e0 == Some{t1} : R.End()}, 0, Ma.V(Ma.U()), Ma.V(Ma.Pc()), Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.Fp()), t5, 67, 67, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 67, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m, U32.add(t4, 64), pc, fp, m2, {==}, {==}, c => {==}, c => {==}, hw,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Sp(), Ma.Add(Ma.V(Ma.Sp()), Ma.K(1)), Ma.Let(Ma.Fp(), Add.K(), Let.Alt()), 67, 67, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 67, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, U32.add(sp, 1), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Fp(), Add.K(), Let.Alt(), 67, 67, [run, left, pc, U32.add(pc, 4), fp, alt, U32.add(sp, 1), two, acc, 67, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, t3, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Alt(), Ma.Add(Ma.V(Ma.Fp()), Ma.Shr(Ma.V(Ma.Two()), 1)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Ma.V(Ma.PE()), t2)), 67, 67, [run, left, pc, U32.add(pc, 4), t3, alt, U32.add(sp, 1), two, acc, 67, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, t6, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Ma.V(Ma.PE()), t2), 67, 67, [run, left, pc, U32.add(pc, 4), t3, t6, U32.add(sp, 1), two, acc, 67, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, t3, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.PD(), Ma.V(Ma.PE()), t2, 67, 67, [run, left, pc, U32.add(pc, 4), t3, t6, U32.add(sp, 1), two, acc, 67, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, t3, ok, U32.add(t4, 64), w, fs, fe, fm], m2, e, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Next(), Ma.Add(Ma.V(Ma.YL()), Ma.K(1)), t7, 67, 67, [run, left, pc, U32.add(pc, 4), t3, t6, U32.add(sp, 1), two, acc, 67, e, pa, pb, e, x1, x2, y1, y2, x1, x2, 0, t3, ok, U32.add(t4, 64), w, fs, fe, fm], m2, U32.add(y1, 1), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(0), Ma.End(), 67, 67, [run, left, pc, U32.add(y1, 1), t3, t6, U32.add(sp, 1), two, acc, 67, e, pa, pb, e, x1, x2, y1, y2, x1, x2, 0, t3, ok, U32.add(t4, 64), w, fs, fe, fm], m2, 0, {==}, {==}))))))))))))

def call_one(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +hw: {T.Puts(m, 0, U32.add(O.Left(sp, 1n), 64), pc, fp) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  S.Does(68, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(y1, 1), add.of2(sp, two), add.Right(sp, two), U32.add(sp, 1), acc, e, x1, x2, add.of2(sp, two), 1, m2):
  +t6 = add.Right(sp, two)
  +t5 = Ma.Let(Ma.Sp(), Ma.Add(Ma.V(Ma.Sp()), Ma.K(1)), Ma.Let(Ma.Fp(), Add.K(), Let.Add()))
  +t4 = O.Left(sp, 1n)
  +t3 = Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.YL()), Ma.K(1)), Te.Let.var())
  +t2 = add.of2(sp, two)
  +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1 = {Me.St{[Te.pick.of2(run), left, pc, U32.add(y1, 1), add.of2(sp, two), add.Right(sp, two), U32.add(sp, 1), two, acc, 68, e, pa, pb, e, x1, x2, y1, y2, x1, x2, 1, add.of2(sp, two), ok, U32.add(O.Left(sp, 1n), 64), w, fs, fe, fm], m2} : Me.St}; (U32.add(t4, 64), (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), Ma.Add(Ma.Shl(Ma.V(Ma.Sp()), 1), Ma.K(64)), Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.Pc()), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.Fp()), t5)), 68, 68, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 68, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.add(t4, 64), {==},
    T.puts(e0 => {e0 == Some{t1} : R.End()}, 0, Ma.V(Ma.U()), Ma.V(Ma.Pc()), Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.Fp()), t5, 68, 68, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 68, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m, U32.add(t4, 64), pc, fp, m2, {==}, {==}, c => {==}, c => {==}, hw,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Sp(), Ma.Add(Ma.V(Ma.Sp()), Ma.K(1)), Ma.Let(Ma.Fp(), Add.K(), Let.Add()), 68, 68, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 68, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, U32.add(sp, 1), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Fp(), Add.K(), Let.Add(), 68, 68, [run, left, pc, U32.add(pc, 4), fp, alt, U32.add(sp, 1), two, acc, 68, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, t2, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Alt(), Ma.Add(Ma.V(Ma.Fp()), Ma.Shr(Ma.V(Ma.Two()), 1)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Ma.V(Ma.PE()), t3)), 68, 68, [run, left, pc, U32.add(pc, 4), t2, alt, U32.add(sp, 1), two, acc, 68, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, t6, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.PD(), Ma.V(Ma.PE()), t3), 68, 68, [run, left, pc, U32.add(pc, 4), t2, t6, U32.add(sp, 1), two, acc, 68, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.add(t4, 64), w, fs, fe, fm], m2, t2, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.PD(), Ma.V(Ma.PE()), t3, 68, 68, [run, left, pc, U32.add(pc, 4), t2, t6, U32.add(sp, 1), two, acc, 68, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, t2, ok, U32.add(t4, 64), w, fs, fe, fm], m2, e, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Next(), Ma.Add(Ma.V(Ma.YL()), Ma.K(1)), Te.Let.var(), 68, 68, [run, left, pc, U32.add(pc, 4), t2, t6, U32.add(sp, 1), two, acc, 68, e, pa, pb, e, x1, x2, y1, y2, x1, x2, 0, t2, ok, U32.add(t4, 64), w, fs, fe, fm], m2, U32.add(y1, 1), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 68, 68, [run, left, pc, U32.add(y1, 1), t2, t6, U32.add(sp, 1), two, acc, 68, e, pa, pb, e, x1, x2, y1, y2, x1, x2, 0, t2, ok, U32.add(t4, 64), w, fs, fe, fm], m2, 1, {==}, {==}))))))))))))

# pc2 and fp2: the call that has not returned, and its frame
def returns(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +pc2: U32, +fp2: U32, +d2: U32, +g: F.At(m, 0, add.of3(sp), pc2), +q: F.At(m, 0, U32.add(add.of3(sp), 1), fp2), +j: F.At(m, 3, U32.add(pc2, 3), d2)) ->
  S.Does(69, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, False{}, U32.add(pc2, 4), fp2, sub.Right(sp, two, fp2), U32.sub(sp, 1), acc, d2, x1, x2, fp2, 1, m):
  +t9 = Ma.Add(Ma.Shl(Ma.V(Ma.Sp()), 1), Ma.K(64))
  +t6 = Ma.Add(Ma.V(Ma.U()), Ma.K(1))
  +t5 = Ma.V(Ma.Next())
  +t7 = Ma.Let(Ma.Next(), Ma.Add(t5, Ma.K(4)), Te.Let.var())
  +t4 = sub.Right(sp, two, fp2)
  +t3 = Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(t5, Ma.K(3))}, t7)
  +t2 = Ma.Let(Ma.Fp(), Sh.Exp.at{0, t6}, Let.Sub())
  +t8 = Ma.Let(Ma.Next(), Sh.Exp.at{0, Ma.V(Ma.U())}, t2)
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc2, 4), fp2, t4, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d2, x1, x2, y1, y2, x1, x2, 1, fp2, ok, add.of3(sp), w, fs, fe, fm], m}; (add.of3(sp), (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Sp(), Ma.Sub(Ma.V(Ma.Sp()), Ma.K(1)), Ma.Let(Ma.U(), t9, t8), 69, 69, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.sub(sp, 1), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), t9, t8, 69, 69, [run, left, pc, U32.add(pc, 4), fp, alt, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, add.of3(sp), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Next(), Sh.Exp.at{0, Ma.V(Ma.U())}, t2, 69, 69, [run, left, pc, U32.add(pc, 4), fp, alt, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, add.of3(sp), w, fs, fe, fm], m, pc2, R.at(0, Ma.V(Ma.U()), [run, left, pc, U32.add(pc, 4), fp, alt, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, add.of3(sp), w, fs, fe, fm], m, add.of3(sp), pc2, {==}, g),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Fp(), Sh.Exp.at{0, t6}, Let.Sub(), 69, 69, [run, left, pc, pc2, fp, alt, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, add.of3(sp), w, fs, fe, fm], m, fp2, R.at(0, t6, [run, left, pc, pc2, fp, alt, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, add.of3(sp), w, fs, fe, fm], m, U32.add(add.of3(sp), 1), fp2, {==}, q),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Alt(), Ma.Sub(Ma.Add(Ma.Shl(Add.K(), 1), Ma.Shr(Ma.V(Ma.Two()), 1)), Ma.V(Ma.Fp())), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), t3), 69, 69, [run, left, pc, pc2, fp2, alt, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, add.of3(sp), w, fs, fe, fm], m, t4, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.To(), Ma.V(Ma.Fp()), t3, 69, 69, [run, left, pc, pc2, fp2, t4, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, add.of3(sp), w, fs, fe, fm], m, fp2, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.PD(), Sh.Exp.at{3, Ma.Add(t5, Ma.K(3))}, t7, 69, 69, [run, left, pc, pc2, fp2, t4, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp2, ok, add.of3(sp), w, fs, fe, fm], m, d2, R.at(3, Ma.Add(t5, Ma.K(3)), [run, left, pc, pc2, fp2, t4, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp2, ok, add.of3(sp), w, fs, fe, fm], m, U32.add(pc2, 3), d2, {==}, j),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Next(), Ma.Add(t5, Ma.K(4)), Te.Let.var(), 69, 69, [run, left, pc, pc2, fp2, t4, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d2, x1, x2, y1, y2, x1, x2, 0, fp2, ok, add.of3(sp), w, fs, fe, fm], m, U32.add(pc2, 4), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 69, 69, [run, left, pc, U32.add(pc2, 4), fp2, t4, U32.sub(sp, 1), two, acc, 69, e, pa, pb, d2, x1, x2, y1, y2, x1, x2, 0, fp2, ok, add.of3(sp), w, fs, fe, fm], m, 1, {==}, {==}))))))))))))

def host(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +m2: Mm.Buffers, +m3: Mm.Buffers, +m4: Mm.Buffers, +hw: {Me.Write(m, 0, 3, x1) == Some{m2} : Maybe<&2, Mm.Buffers>}, +hw2: {Me.Write(m2, 0, 4, y1) == Some{m3} : Maybe<&2, Mm.Buffers>}, +hw3: {Me.Write(m3, 0, 0, d) == Some{m4} : Maybe<&2, Mm.Buffers>}) ->
  S.Does(70, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, True{}, U32.add(pc, 4), fp, alt, sp, acc, d, x1, x2, fp, 0, m4):
  +t2 = Ma.Put(0, Ma.K(0), Ma.V(Ma.PD()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()))
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Bool.pick(U32, True{}, 0, run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 70, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m4}; (u, (w,
    R.put(e0 => {e0 == Some{t1} : R.End()}, 0, Ma.K(3), Ma.V(Ma.XL()), Ma.Put(0, Ma.K(4), Ma.V(Ma.YL()), t2), 70, 70, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 70, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, 3, x1, m2, {==}, {==}, hw,
    R.put(e0 => {e0 == Some{t1} : R.End()}, 0, Ma.K(4), Ma.V(Ma.YL()), t2, 70, 70, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 70, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m2, 4, y1, m3, {==}, {==}, hw2,
    R.put(e0 => {e0 == Some{t1} : R.End()}, 0, Ma.K(0), Ma.V(Ma.PD()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 70, 70, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 70, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m3, 0, d, m4, {==}, {==}, hw3,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Run(), Ma.K(0), Ma.End(), 70, 70, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 70, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m4, 0, {==}, {==})))))))

def goto.wrong(+two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +f: U32, +m2: Mm.Buffers, +g: F.At(m, 3, x1, f), +ne: K.No(U32.is_eq(f, d)), +hw: {Me.Write(m, 0, 0, 6) == Some{m2} : Maybe<&2, Mm.Buffers>}) ->
  S.Does(65, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, True{}, U32.add(pc, 4), fp, alt, sp, acc, d, x1, x2, fp, 0, m2):
  +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Bool.pick(U32, True{}, 0, run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 65, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m2}; (u, (w,
    R.if.no(e0 => {e0 == Some{t1} : R.End()}, Ma.Eq(Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD())), Ma.Let(Ma.RL(), Ma.Y(), Ma.Let(Ma.RH(), Ma.YH(), Ma.Jump(Ma.X(), Ma.K(0)))), Ma.Stop(Ma.K(6)), Ma.End(), 65, 65, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 65, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_eq(f, d)), R.bin(Sh.Bin.eq{}, Sh.Exp.at{3, Ma.X()}, Ma.V(Ma.PD()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 65, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, f, d, Me.Bit(U32.is_eq(f, d)), R.at(3, Ma.X(), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 65, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, f, {==}, g), {==}, {==}), W.bit.no(U32.is_eq(f, d), ne),
      R.put(e1 => {R.Then(e1, Ma.End(), 65, 65) == Some{t1} : R.End()}, 0, Ma.K(0), Ma.K(6), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), 65, 65, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 65, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, 0, 6, m2, {==}, {==}, hw, {==})))))
