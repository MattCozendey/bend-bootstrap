import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../shared/word.bend as Wo
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./operand.bend as O
import ./tail.bend as T
import ./step.bend as S
import ./words.bend as W
import ./values.bend as V
import ./terms.bend as Te

# More operations that give a word
# ================================


def Join.Eq() -> Sh.Exp:
  Ma.Join(Ma.Eq(Ma.V(Ma.XL()), Ma.K(0)), Ma.Eq(Ma.Div(Ma.V(Ma.U()), Ma.Pick(Ma.V(Ma.XL()), Ma.V(Ma.XL()), Ma.K(1))), Ma.V(Ma.YL())))

def or.Bit(+x1: U32, +y1: U32) -> U32:
  U32.or(Me.Bit(U32.is_eq(x1, 0)), Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1)))

def Pick.Bit(+x1: U32, +y1: U32) -> U32:
  Me.Pick(or.Bit(x1, y1), U32.mul(x1, y1), 4294967295)

def left(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(44, x1, x2, y1, y2, m, x1, U32.and(U32.sub(x2, O.Left(U32.and(U32.and(O.Right(x2, 7n), 16777215), U32.sub(0, U32.and(O.Right(x2, 7n), 16777215))), 6n)), 4294967231)):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (U32.and(O.Right(x2, 7n), 16777215), (w,
    {==}))

def div(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(10, x1, x2, y1, y2, m, U32.div(x1, y1), x2):
  +t3 = Ma.Pick(Ma.V(Ma.YL()), Ma.V(Ma.YL()), Ma.K(1))
  +t2 = Ma.Div(Ma.V(Ma.XL()), t3)
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, U32.div(x1, y1), x2, 1, fp, ok, u, w, fs, fe, fm], m}; (u, (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), Ma.Pick(Ma.V(Ma.YL()), t2, Ma.K(0)), Te.Let.var(), 10, 10, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.div(x1, y1), (%K.some.eq(U32, Me.Pick(y1, U32.div(x1, W.One(y1)), 0), U32.div(x1, y1), W.div.if(U32.is_ne(y1, 0), x1, y1, {==})) : {Me.Exp.eval(Ma.Pick(Ma.V(Ma.YL()), t2, Ma.K(0)), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; R.pick(Ma.V(Ma.YL()), t2, Ma.K(0), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, y1, U32.div(x1, W.One(y1)), 0, {==}, R.bin(Sh.Bin.div{}, Ma.V(Ma.XL()), t3, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, W.One(y1), U32.div(x1, W.One(y1)), {==}, {==}, W.over(x1, y1)), {==})),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 10, 10, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 10, e, pa, pb, d, x1, x2, y1, y2, U32.div(x1, y1), x2, 0, fp, ok, u, w, fs, fe, fm], m, 1, {==}, {==})))))

def mod(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(11, x1, x2, y1, y2, m, U32.mod(x1, y1), x2):
  +t3 = Ma.Pick(Ma.V(Ma.YL()), Ma.V(Ma.YL()), Ma.K(1))
  +t2 = Ma.Mod(Ma.V(Ma.XL()), t3)
  +t4 = Ma.Pick(Ma.V(Ma.YL()), t2, Ma.V(Ma.XL()))
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, U32.mod(x1, y1), x2, 1, fp, ok, u, w, fs, fe, fm], m}; (u, (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), t4, Te.Let.var(), 11, 11, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.mod(x1, y1), (%K.some.eq(U32, Me.Pick(y1, U32.mod(x1, W.One(y1)), x1), U32.mod(x1, y1), W.mod.if(U32.is_ne(y1, 0), x1, y1, {==})) : {Me.Exp.eval(t4, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; R.pick(Ma.V(Ma.YL()), t2, Ma.V(Ma.XL()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, y1, U32.mod(x1, W.One(y1)), x1, {==}, R.bin(Sh.Bin.mod{}, Ma.V(Ma.XL()), t3, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, W.One(y1), U32.mod(x1, W.One(y1)), {==}, {==}, W.rest(x1, W.One(y1), W.some.zero(y1))), {==})),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 11, 11, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 11, e, pa, pb, d, x1, x2, y1, y2, U32.mod(x1, y1), x2, 0, fp, ok, u, w, fs, fe, fm], m, 1, {==}, {==})))))

def shl(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(15, x1, x2, y1, y2, m, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Left(x1, W.Bits(y1)), 0), x2):
  +t4 = O.Left(x1, W.Bits(y1))
  +t3 = Ma.Shift(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.V(Ma.YL()))
  +t2 = Me.Pick(Me.Bit(U32.is_lt(y1, 32)), t4, 0)
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, t2, x2, 1, fp, ok, u, w, fs, fe, fm], m}; (u, (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), Ma.Pick(Ma.Lt(Ma.V(Ma.YL()), Ma.K(32)), t3, Ma.K(0)), Te.Let.var(), 15, 15, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t2, R.pick(Ma.Lt(Ma.V(Ma.YL()), Ma.K(32)), t3, Ma.K(0), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_lt(y1, 32)), t4, 0, {==}, R.bin(Sh.Bin.shl{}, Ma.V(Ma.XL()), Ma.And(Ma.V(Ma.YL()), Ma.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, U32.and(y1, 31), t4, {==}, {==}, W.shl(x1, y1)), {==}),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 15, 15, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 15, e, pa, pb, d, x1, x2, y1, y2, t2, x2, 0, fp, ok, u, w, fs, fe, fm], m, 1, {==}, {==})))))

def shr(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(16, x1, x2, y1, y2, m, Me.Pick(Me.Bit(U32.is_lt(y1, 32)), O.Right(x1, W.Bits(y1)), 0), x2):
  +t4 = O.Right(x1, W.Bits(y1))
  +t3 = Ma.Shift(Sh.Bin.shr{}, Ma.V(Ma.XL()), Ma.V(Ma.YL()))
  +t2 = Me.Pick(Me.Bit(U32.is_lt(y1, 32)), t4, 0)
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, t2, x2, 1, fp, ok, u, w, fs, fe, fm], m}; (u, (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), Ma.Pick(Ma.Lt(Ma.V(Ma.YL()), Ma.K(32)), t3, Ma.K(0)), Te.Let.var(), 16, 16, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t2, R.pick(Ma.Lt(Ma.V(Ma.YL()), Ma.K(32)), t3, Ma.K(0), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_lt(y1, 32)), t4, 0, {==}, R.bin(Sh.Bin.shr{}, Ma.V(Ma.XL()), Ma.And(Ma.V(Ma.YL()), Ma.K(31)), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, x1, U32.and(y1, 31), t4, {==}, {==}, W.shr(x1, y1)), {==}),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 16, 16, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 16, e, pa, pb, d, x1, x2, y1, y2, t2, x2, 0, fp, ok, u, w, fs, fe, fm], m, 1, {==}, {==})))))

def nat_add(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(20, x1, x2, y1, y2, m, Me.Pick(Me.Bit(U32.is_ge(U32.add(x1, y1), x1)), U32.add(x1, y1), 4294967295), Me.Pick(Me.Bit(U32.is_ge(U32.add(x1, y1), x1)), x2, 4294967295)):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (U32.add(x1, y1), (w,
    {==}))

def nat_mul(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(21, x1, x2, y1, y2, m, Pick.Bit(x1, y1), Me.Pick(or.Bit(x1, y1), x2, 4294967295)):
  +t9 = or.Bit(x1, y1)
  +t8 = Ma.K(4294967295)
  +t6 = Me.Pick(t9, x2, 4294967295)
  +t5 = Pick.Bit(x1, y1)
  +t4 = Ma.Pick(Join.Eq(), Ma.V(Ma.XHi()), t8)
  +t3 = Me.Bit(U32.is_eq(U32.div(U32.mul(x1, y1), W.One(x1)), y1))
  +t2 = Ma.Pick(Ma.V(Ma.XL()), Ma.V(Ma.XL()), Ma.K(1))
  +t7 = Ma.Div(Ma.V(Ma.U()), t2)
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, t5, t6, 1, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m}; (U32.mul(x1, y1), (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), Ma.Mul(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Let(Ma.RL(), Ma.Pick(Join.Eq(), Ma.V(Ma.U()), t8), Ma.Let(Ma.RH(), t4, Te.Let.var())), 21, 21, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, U32.mul(x1, y1), {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), Ma.Pick(Join.Eq(), Ma.V(Ma.U()), t8), Ma.Let(Ma.RH(), t4, Te.Let.var()), 21, 21, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, t5, R.pick(Join.Eq(), Ma.V(Ma.U()), t8, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, t9, U32.mul(x1, y1), 4294967295, R.bin(Sh.Bin.or{}, Ma.Eq(Ma.V(Ma.XL()), Ma.K(0)), Ma.Eq(t7, Ma.V(Ma.YL())), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, Me.Bit(U32.is_eq(x1, 0)), t3, t9, {==}, R.bin(Sh.Bin.eq{}, t7, Ma.V(Ma.YL()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.div(U32.mul(x1, y1), W.One(x1)), y1, t3, R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), t2, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.mul(x1, y1), W.One(x1), U32.div(U32.mul(x1, y1), W.One(x1)), {==}, {==}, W.over(U32.mul(x1, y1), x1)), {==}, {==}), {==}), {==}, {==}),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RH(), t4, Te.Let.var(), 21, 21, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, t5, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, t6, R.pick(Join.Eq(), Ma.V(Ma.XHi()), t8, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, t5, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, t9, x2, 4294967295, R.bin(Sh.Bin.or{}, Ma.Eq(Ma.V(Ma.XL()), Ma.K(0)), Ma.Eq(t7, Ma.V(Ma.YL())), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, t5, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, Me.Bit(U32.is_eq(x1, 0)), t3, t9, {==}, R.bin(Sh.Bin.eq{}, t7, Ma.V(Ma.YL()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, t5, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.div(U32.mul(x1, y1), W.One(x1)), y1, t3, R.bin(Sh.Bin.div{}, Ma.V(Ma.U()), t2, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, t5, x2, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, U32.mul(x1, y1), W.One(x1), U32.div(U32.mul(x1, y1), W.One(x1)), {==}, {==}, W.over(U32.mul(x1, y1), x1)), {==}, {==}), {==}), {==}, {==}),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 21, 21, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 21, e, pa, pb, d, x1, x2, y1, y2, t5, t6, 0, fp, ok, U32.mul(x1, y1), w, fs, fe, fm], m, 1, {==}, {==})))))))

def at(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(30, x1, x2, y1, y2, m, U32.and(U32.add(x1, y1), 4294967288), U32.add(x2, Me.Bit(U32.is_lt(U32.add(x1, y1), x1)))):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (U32.add(x1, y1), (w,
    {==}))

def keep(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(32, x1, x2, y1, y2, m, x1, U32.and(x2, U32.or(y2, 4294967231))):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w,
    {==}))

def own(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(33, x1, x2, y1, y2, m, x1, U32.or(x2, U32.and(y2, 64))):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w,
    {==}))

def label(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(37, x1, x2, y1, y2, m, O.Right(x2, 7n), Wo.High(Wo.Kind.lab(), 16)):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w,
    {==}))

def build(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(38, x1, x2, y1, y2, m, 0, U32.add(O.Left(x1, 7n), Me.Pick(y1, U32.or(y1, 32), 16))):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (u, (w,
    {==}))

def size(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(40, x1, x2, y1, y2, m, Me.Pick(U32.and(y2, 15), U32.and(y2, 15), O.Right(x2, 13n)), 0):
  two => pc => fp => alt => sp => acc => e => d => run => left => pa => pb => ok => u => w => fs => fe => fm => (U32.and(y2, 15), (w,
    {==}))

def load(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +l: U32, +h: U32, +g: F.At(m, 1, O.add.Left(x1, y1), l), +q: F.At(m, 1, U32.add(O.add.Left(x1, y1), 1), h)) -> V.Value(41, x1, x2, y1, y2, m, l, h):
  +t3 = Ma.Add(Ma.V(Ma.U()), Ma.K(1))
  +t4 = Ma.Let(Ma.RH(), Sh.Exp.at{1, t3}, Te.Let.var())
  +t2 = O.add.Left(x1, y1)
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, h, 1, fp, ok, t2, w, fs, fe, fm], m}; (t2, (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), Ma.Add(Ma.Shr(Ma.V(Ma.XL()), 2), Ma.Shl(Ma.V(Ma.YL()), 1)), Ma.Let(Ma.RL(), Sh.Exp.at{1, Ma.V(Ma.U())}, t4), 41, 41, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t2, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), Sh.Exp.at{1, Ma.V(Ma.U())}, t4, 41, 41, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, t2, w, fs, fe, fm], m, l, R.at(1, Ma.V(Ma.U()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, t2, w, fs, fe, fm], m, t2, l, {==}, g),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RH(), Sh.Exp.at{1, t3}, Te.Let.var(), 41, 41, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, t2, w, fs, fe, fm], m, h, R.at(1, t3, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, t2, w, fs, fe, fm], m, U32.add(t2, 1), h, {==}, q),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 41, 41, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 41, e, pa, pb, d, x1, x2, y1, y2, l, h, 0, fp, ok, t2, w, fs, fe, fm], m, 1, {==}, {==})))))))

def flat_get(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +l: U32, +h: U32, +g: F.At(m, 2, O.Right(x1, 2n), l), +q: F.At(m, 2, U32.add(O.Right(x1, 2n), 1), h)) -> V.Value(43, x1, x2, y1, y2, m, l, h):
  +t3 = Ma.Add(Ma.V(Ma.U()), Ma.K(1))
  +t4 = Ma.Let(Ma.RH(), Sh.Exp.at{2, t3}, Te.Let.var())
  +t2 = O.Right(x1, 2n)
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => u => +w => +fs => +fe => +fm => (-t1: Me.St = Me.St{[Te.pick.of2(run), left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, h, 1, fp, ok, t2, w, fs, fe, fm], m}; (t2, (w,
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.U(), Ma.Shr(Ma.V(Ma.XL()), 2), Ma.Let(Ma.RL(), Sh.Exp.at{2, Ma.V(Ma.U())}, t4), 43, 43, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t2, {==},
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RL(), Sh.Exp.at{2, Ma.V(Ma.U())}, t4, 43, 43, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, t2, w, fs, fe, fm], m, l, R.at(2, Ma.V(Ma.U()), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, t2, w, fs, fe, fm], m, t2, l, {==}, g),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.RH(), Sh.Exp.at{2, t3}, Te.Let.var(), 43, 43, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, t2, w, fs, fe, fm], m, h, R.at(2, t3, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, x2, 0, fp, ok, t2, w, fs, fe, fm], m, U32.add(t2, 1), h, {==}, q),
    R.set(e0 => {e0 == Some{t1} : R.End()}, Ma.Many.var(), Ma.K(1), Ma.End(), 43, 43, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 43, e, pa, pb, d, x1, x2, y1, y2, l, h, 0, fp, ok, t2, w, fs, fe, fm], m, 1, {==}, {==})))))))

def bool(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers) -> V.Value(36, x1, x2, y1, y2, m, 0, Me.Pick(U32.and(x1, 1), Wo.Word.true(), Wo.Word.false())):
  +two => +pc => +fp => +alt => +sp => +acc => +e => +d => +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => (u, (w,
    {==}))
