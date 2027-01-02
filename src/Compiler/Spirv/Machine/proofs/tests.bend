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
import ../../../../Shared/proofs/split.bend as By
import ./terms.bend as Te

# Tests
# =====

# the number of a test, and of the one that holds when it does not
def And.Sub() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.Sub(Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), Ma.K(0)), Ma.Ne(Ma.Sub(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.K(4294967295)))

def And.Eq() -> Sh.Exp:
  Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL())))

def Test(n: U32, neg: Bool) -> U32:
  match neg:
    case True{}:
      U32.or(128, n)
    case False{}:
      n

# the test n says b
def Says(+n: U32, +neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +b: Bool) -> Type:
  @+run: U32 -> @+left: U32 -> @+pa: U32 -> @+pb: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> {S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m}} : R.End()}

def eq(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(0, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, (U32.is_eq(x1, y1) && U32.is_eq(x2, y2))):
  match neg:
    case False{}:
      +t2 = Ma.And(Ma.Eq(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())))
      +t1 = Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2)))
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 0, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, t1, u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), t2, Ma.End(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 0, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t1, (%K.some.eq(U32, U32.and(Me.Bit(U32.is_eq(x1, y1)), Me.Bit(U32.is_eq(x2, y2))), t1, W.bit.and(U32.is_eq(x1, y1), U32.is_eq(x2, y2))) : {Me.Exp.eval(t2, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 0, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; {==}), {==})
    case True{}:
      +t4 = Ma.And(Ma.Eq(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())))
      +t3 = Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2)))
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 128, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, t3, u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), t4, Ma.End(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 128, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t3, (%K.some.eq(U32, U32.and(Me.Bit(U32.is_eq(x1, y1)), Me.Bit(U32.is_eq(x2, y2))), t3, W.bit.and(U32.is_eq(x1, y1), U32.is_eq(x2, y2))) : {Me.Exp.eval(t4, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 128, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; {==}), {==})

def lt(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(1, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, (U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))):
  match neg:
    case False{}:
      +t4 = Me.Bit(U32.is_lt(x2, y2))
      +t3 = Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi()))
      +t2 = Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))
      +t1 = Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, t1, u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.Join(t3, And.Eq()), Ma.End(), 1, 1, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t1, (%K.some.eq(U32, U32.or(t4, t2), t1, W.bit.or(U32.is_lt(x2, y2), (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))) : {Me.Exp.eval(Ma.Join(t3, And.Eq()), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; R.bin(Sh.Bin.or{}, t3, And.Eq(), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t4, t2, U32.or(t4, t2), {==}, (%K.some.eq(U32, U32.and(Me.Bit(U32.is_eq(x2, y2)), Me.Bit(U32.is_lt(x1, y1))), t2, W.bit.and(U32.is_eq(x2, y2), U32.is_lt(x1, y1))) : {Me.Exp.eval(And.Eq(), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; {==}), {==})), {==})
    case True{}:
      +t8 = Me.Bit(U32.is_lt(x2, y2))
      +t7 = Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi()))
      +t6 = Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))
      +t5 = Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, t5, u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.Join(t7, And.Eq()), Ma.End(), 1, 1, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t5, (%K.some.eq(U32, U32.or(t8, t6), t5, W.bit.or(U32.is_lt(x2, y2), (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))) : {Me.Exp.eval(Ma.Join(t7, And.Eq()), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; R.bin(Sh.Bin.or{}, t7, And.Eq(), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t8, t6, U32.or(t8, t6), {==}, (%K.some.eq(U32, U32.and(Me.Bit(U32.is_eq(x2, y2)), Me.Bit(U32.is_lt(x1, y1))), t6, W.bit.and(U32.is_eq(x2, y2), U32.is_lt(x1, y1))) : {Me.Exp.eval(And.Eq(), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; {==}), {==})), {==})

def kind(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(2, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2)):
  match neg:
    case False{}:
      run => left => pa => pb => ok => u => w => fs => fe => fm => {==}
    case True{}:
      run => left => pa => pb => ok => u => w => fs => fe => fm => {==}

def high(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(3, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, U32.is_eq(U32.and(x2, y1), y2)):
  match neg:
    case False{}:
      run => left => pa => pb => ok => u => w => fs => fe => fm => {==}
    case True{}:
      run => left => pa => pb => ok => u => w => fs => fe => fm => {==}

def low(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(4, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, U32.is_eq(U32.and(x1, y1), y2)):
  match neg:
    case False{}:
      run => left => pa => pb => ok => u => w => fs => fe => fm => {==}
    case True{}:
      run => left => pa => pb => ok => u => w => fs => fe => fm => {==}

def near(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(5, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, (Me.is_eq.of2(x2, y2, x1, y1) && U32.is_ne(U32.sub(x1, y1), 4294967295))):
  match neg:
    case False{}:
      +t2 = Me.is_eq.of2(x2, y2, x1, y1)
      +t1 = Me.Bit((t2 && U32.is_ne(U32.sub(x1, y1), 4294967295)))
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 5, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, t1, u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), And.Sub(), Ma.End(), 5, 5, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 5, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t1, (%K.some.eq(U32, U32.and(Me.Bit(t2), Me.Bit(U32.is_ne(U32.sub(x1, y1), 4294967295))), t1, W.bit.and(t2, U32.is_ne(U32.sub(x1, y1), 4294967295))) : {Me.Exp.eval(And.Sub(), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 5, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; {==}), {==})
    case True{}:
      +t4 = Me.is_eq.of2(x2, y2, x1, y1)
      +t3 = Me.Bit((t4 && U32.is_ne(U32.sub(x1, y1), 4294967295)))
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 133, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, t3, u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), And.Sub(), Ma.End(), 5, 5, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 133, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, t3, (%K.some.eq(U32, U32.and(Me.Bit(t4), Me.Bit(U32.is_ne(U32.sub(x1, y1), 4294967295))), t3, W.bit.and(t4, U32.is_ne(U32.sub(x1, y1), 4294967295))) : {Me.Exp.eval(And.Sub(), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 133, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m) == _ : Maybe<&2, U32>}; {==}), {==})

# n is the number of a test
def Is(-n: U32) -> Data:
  K.P2(K.Yes(U32.is_lt(U32.and(n, 127), 6)), K.P2(K.Yes(U32.is_lt(U32.and(U32.or(128, n), 127), 6)), K.P2({O.Right(n, 7n) == 0 : U32}, {O.Right(U32.or(128, n), 7n) == 1 : U32})))

def Next(+neg: Bool, +b: Bool, +pc: U32, +d: U32) -> U32:
  Bool.pick(U32, By.bool(neg, neg2 => Bool, Bool.not(b), b), U32.add(pc, 4), U32.add(pc, d))

# the turn of the test n: it goes on with the next instruction when it holds, or else d words further
def turn(+n: U32, +neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, i: S.Ins(m, pc, fp, Test(n, neg), e, d, x1, x2, y1, y2), h: Says(n, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, b), +t: Is(n)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Next(neg, b, pc, d), fp, alt, sp, acc, m):
  -t6 = U32.is_lt(U32.and(Test(n, neg), 127), 6)
  -t2 = Bool.pick(U32, U32.is_eq(Me.Bit(b), O.Right(Test(n, neg), 7n)), U32.add(pc, d), U32.add(pc, 4))
  +run => +left => next => code => pe => pa => pb => pd => xl => xh => yl => yh => rl => rh => many => to => +ok => u => w => +fs => +fe => +fm => (+t4 = T.Go.left(left); (+t3 = T.Go.run(left, Te.pick.of2(run)); +t5: T.Kept = T.Kept{t3, t4, Next(neg, b, pc, d), fp, alt, sp, two, acc, m}; S.turn(Test(n, neg), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, t5, run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, i, +pa2 => +pb2 => +u3 => +w3 =>
    (+t1 = S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa2, pb2, ok, u3, w3, fs, fe, fm); {\{Tuple: i02 => i1 => (%i1 : T.Is(R.Then(t1, Ma.Tested(T.Last()), 0, 0), T.Kept{t3, t4, _, fp, alt, sp, two, acc, m}); R.then(e0 => T.Is(e0, T.Kept{t3, t4, t2, fp, alt, sp, two, acc, m}), t1, Ma.Tested(T.Last()), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa2, pb2, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u3, w3, fs, fe, fm], m, h(run)(left)(pa2)(pb2)(ok)(u3)(w3)(fs)(fe)(fm), (%Equal.sym(Bool, t6, True{}, i02) : T.Is(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(_), 0), R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa2, pb2, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u3, w3, fs, fe, fm], m), R.Run(Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa2, pb2, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u3, w3, fs, fe, fm], m)), T.Last(), 0, 0), T.Kept{t3, t4, t2, fp, alt, sp, two, acc, m}); By.bool(U32.is_eq(Me.Bit(b), O.Right(Test(n, neg), 7n)), c => T.Is(R.Then(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(c), 0), Some{Me.St{[run, left, pc, U32.add(pc, d), fp, alt, sp, two, acc, Test(n, neg), e, pa2, pb2, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u3, w3, fs, fe, fm], m}}, Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa2, pb2, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u3, w3, fs, fe, fm], m}}), Ma.End(), 0, 0), T.Last(), 0, 0), T.Kept{t3, t4, Bool.pick(U32, c, U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, m}), T.last(0, 0, m, run, left, pc, U32.add(pc, d), fp, alt, sp, two, acc, Test(n, neg), e, pa2, pb2, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u3, w3, fs, fe, fm), T.last(0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa2, pb2, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u3, w3, fs, fe, fm))))); \{}} : @i3: K.P2(K.Yes(t6), {t2 == Next(neg, b, pc, d) : U32}) -> T.Is(R.Then(t1, Ma.Tested(T.Last()), 0, 0), t5)}({\{True: \{True: \{Tuple: i0 => \{Tuple: i2 => \{Tuple: i4 => i5 => (i2, (%Equal.sym(U32, O.Right(U32.or(128, n), 7n), 1, i5) : {Bool.pick(U32, U32.is_eq(Me.Bit(True{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(True{}, True{}, pc, d) : U32}; {==})); \{}}; \{}}; \{}}; \{False: \{Tuple: i0 => \{Tuple: i2 => \{Tuple: i4 => i5 => (i2, (%Equal.sym(U32, O.Right(U32.or(128, n), 7n), 1, i5) : {Bool.pick(U32, U32.is_eq(Me.Bit(False{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(True{}, False{}, pc, d) : U32}; {==})); \{}}; \{}}; \{}}; \{}}}; \{False: \{True: \{Tuple: i0 => \{Tuple: i2 => \{Tuple: i4 => i5 => (i0, (%Equal.sym(U32, O.Right(n, 7n), 0, i4) : {Bool.pick(U32, U32.is_eq(Me.Bit(True{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(False{}, True{}, pc, d) : U32}; {==})); \{}}; \{}}; \{}}; \{False: \{Tuple: i0 => \{Tuple: i2 => \{Tuple: i4 => i5 => (i0, (%Equal.sym(U32, O.Right(n, 7n), 0, i4) : {Bool.pick(U32, U32.is_eq(Me.Bit(False{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(False{}, False{}, pc, d) : U32}; {==})); \{}}; \{}}; \{}}; \{}}}; \{}}} : @neg2: Bool -> @b2: Bool -> @i6: Is(n) -> K.P2(K.Yes(U32.is_lt(U32.and(Test(n, neg2), 127), 6)), {Bool.pick(U32, U32.is_eq(Me.Bit(b2), O.Right(Test(n, neg2), 7n)), U32.add(pc, d), U32.add(pc, 4)) == Next(neg2, b2, pc, d) : U32})}(neg, b, t))))))
