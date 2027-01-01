import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../shared/word.bend as Wo
import ../impl.bend as Ma
import ./run.bend as R
import ./fetch.bend as F
import ./operand.bend as O
import ./tail.bend as T
import ./step.bend as S
import ./may.bend as My
import ./given.bend as G
import ./words.bend as W

# Tests
# =====

# the number of a test, and of the one that holds when it does not
def Test(n: U32, neg: Bool) -> U32:
  match neg:
    case True{}:
      U32.or(128, n)
    case False{}:
      n

def Holds(neg: Bool, b: Bool) -> Bool:
  match neg:
    case True{}:
      Bool.not(b)
    case False{}:
      b

# the test n says b
def Says(+n: U32, +neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +b: Bool) -> Type:
  @+run: U32 -> @+left: U32 -> @+pa: U32 -> @+pb: U32 -> @+ok: U32 -> @+u: U32 -> @+w: U32 -> @+fs: U32 -> @+fe: U32 -> @+fm: U32 -> {S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m}} : R.End()}

def eq(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(0, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, (U32.is_eq(x1, y1) && U32.is_eq(x2, y2))):
  match neg:
    case False{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 0, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2))), u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.And(Ma.Eq(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi()))), Ma.End(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 0, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2))), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.Eq(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi()))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 0, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.and(Me.Bit(U32.is_eq(x1, y1)), Me.Bit(U32.is_eq(x2, y2)))}, Some{Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2)))}, {==}, R.some(U32.and(Me.Bit(U32.is_eq(x1, y1)), Me.Bit(U32.is_eq(x2, y2))), Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2))), W.bit.and(U32.is_eq(x1, y1), U32.is_eq(x2, y2)))), {==})
    case True{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 128, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2))), u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.And(Ma.Eq(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi()))), Ma.End(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 128, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2))), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.Eq(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi()))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 128, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.and(Me.Bit(U32.is_eq(x1, y1)), Me.Bit(U32.is_eq(x2, y2)))}, Some{Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2)))}, {==}, R.some(U32.and(Me.Bit(U32.is_eq(x1, y1)), Me.Bit(U32.is_eq(x2, y2))), Me.Bit((U32.is_eq(x1, y1) && U32.is_eq(x2, y2))), W.bit.and(U32.is_eq(x1, y1), U32.is_eq(x2, y2)))), {==})

def lt(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(1, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, (U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))):
  match neg:
    case False{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.Join(Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL())))), Ma.End(), 1, 1, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.Join(Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL())))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.or(Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))}, Some{Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))}, R.bin(Sh.Bin.or{}, Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1))), U32.or(Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), {==}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 1, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.and(Me.Bit(U32.is_eq(x2, y2)), Me.Bit(U32.is_lt(x1, y1)))}, Some{Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))}, {==}, R.some(U32.and(Me.Bit(U32.is_eq(x2, y2)), Me.Bit(U32.is_lt(x1, y1))), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1))), W.bit.and(U32.is_eq(x2, y2), U32.is_lt(x1, y1)))), {==}), R.some(U32.or(Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), W.bit.or(U32.is_lt(x2, y2), (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))), {==})
    case True{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.Join(Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL())))), Ma.End(), 1, 1, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.Join(Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL())))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.or(Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))}, Some{Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))}, R.bin(Sh.Bin.or{}, Ma.Lt(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1))), U32.or(Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), {==}, Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.Eq(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 129, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.and(Me.Bit(U32.is_eq(x2, y2)), Me.Bit(U32.is_lt(x1, y1)))}, Some{Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))}, {==}, R.some(U32.and(Me.Bit(U32.is_eq(x2, y2)), Me.Bit(U32.is_lt(x1, y1))), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1))), W.bit.and(U32.is_eq(x2, y2), U32.is_lt(x1, y1)))), {==}), R.some(U32.or(Me.Bit(U32.is_lt(x2, y2)), Me.Bit((U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), Me.Bit((U32.is_lt(x2, y2) || (U32.is_eq(x2, y2) && U32.is_lt(x1, y1)))), W.bit.or(U32.is_lt(x2, y2), (U32.is_eq(x2, y2) && U32.is_lt(x1, y1))))), {==})

def kind(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(2, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, U32.is_lt(U32.sub(O.Right(x2, 7n), y1), y2)):
  match neg:
    case False{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => {==}
    case True{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => {==}

def high(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(3, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, U32.is_eq(U32.and(x2, y1), y2)):
  match neg:
    case False{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => {==}
    case True{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => {==}

def low(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(4, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, U32.is_eq(U32.and(x1, y1), y2)):
  match neg:
    case False{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => {==}
    case True{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => {==}

def near(+x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, neg: Bool, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32) -> Says(5, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, (U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295))):
  match neg:
    case False{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 5, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295))), u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.And(Ma.Eq(Ma.Sub(Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), Ma.K(0)), Ma.Ne(Ma.Sub(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.K(4294967295))), Ma.End(), 5, 5, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 5, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295))), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.Eq(Ma.Sub(Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), Ma.K(0)), Ma.Ne(Ma.Sub(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.K(4294967295))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 5, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.and(Me.Bit(U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0)), Me.Bit(U32.is_ne(U32.sub(x1, y1), 4294967295)))}, Some{Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295)))}, {==}, R.some(U32.and(Me.Bit(U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0)), Me.Bit(U32.is_ne(U32.sub(x1, y1), 4294967295))), Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295))), W.bit.and(U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0), U32.is_ne(U32.sub(x1, y1), 4294967295)))), {==})
    case True{}:
      +run => +left => +pa => +pb => +ok => +u => +w => +fs => +fe => +fm => R.set(e0 => {e0 == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 133, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295))), u, w, fs, fe, fm], m}} : R.End()}, Ma.Ok(), Ma.And(Ma.Eq(Ma.Sub(Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), Ma.K(0)), Ma.Ne(Ma.Sub(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.K(4294967295))), Ma.End(), 5, 5, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 133, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m, Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295))), Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Ma.And(Ma.Eq(Ma.Sub(Ma.Sub(Ma.V(Ma.XHi()), Ma.V(Ma.YHi())), Ma.Lt(Ma.V(Ma.XL()), Ma.V(Ma.YL()))), Ma.K(0)), Ma.Ne(Ma.Sub(Ma.V(Ma.XL()), Ma.V(Ma.YL())), Ma.K(4294967295))), 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, 133, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), Some{U32.and(Me.Bit(U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0)), Me.Bit(U32.is_ne(U32.sub(x1, y1), 4294967295)))}, Some{Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295)))}, {==}, R.some(U32.and(Me.Bit(U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0)), Me.Bit(U32.is_ne(U32.sub(x1, y1), 4294967295))), Me.Bit((U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0) && U32.is_ne(U32.sub(x1, y1), 4294967295))), W.bit.and(U32.is_eq(U32.sub(U32.sub(x2, y2), Me.Bit(U32.is_lt(x1, y1))), 0), U32.is_ne(U32.sub(x1, y1), 4294967295)))), {==})

# The turn of a test
# ------------------

def said.if(c: Bool, +n: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) ->
  T.Is(R.Then(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(c), 0), Some{Me.St{[run, left, pc, U32.add(pc, d), fp, alt, sp, two, acc, n, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m}}, Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m}}), Ma.End(), 0, 0), T.Last(), 0, 0), T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), Bool.pick(U32, c, U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, m}):
  match c:
    case True{}:
      T.last(0, 0, m, run, left, pc, U32.add(pc, d), fp, alt, sp, two, acc, n, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm)
    case False{}:
      T.last(0, 0, m, run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm)

def said(+n: U32, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: {U32.is_lt(U32.and(n, 127), 6) == True{} : Bool}) ->
  T.Is(R.Run(Ma.Tested(T.Last()), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), Bool.pick(U32, U32.is_eq(ok, O.Right(n, 7n)), U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, m}):
  %Equal.sym(Bool, U32.is_lt(U32.and(n, 127), 6), True{}, h) : T.Is(R.Then(Bool.pick(R.End(), U32.is_ne(Me.Bit(_), 0), R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m), R.Run(Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, n, e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, ok, u, w, fs, fe, fm], m)), T.Last(), 0, 0),
    T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), Bool.pick(U32, U32.is_eq(ok, O.Right(n, 7n)), U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, m})
  said.if(U32.is_eq(ok, O.Right(n, 7n)), n, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, run, left, pa, pb, ok, u, w, fs, fe, fm)

# n is the number of a test
def Is(-n: U32) -> Data:
  K.P2({U32.is_lt(U32.and(n, 127), 6) == True{} : Bool}, K.P2({U32.is_lt(U32.and(U32.or(128, n), 127), 6) == True{} : Bool}, K.P2({O.Right(n, 7n) == 0 : U32}, K.P2({O.Right(U32.or(128, n), 7n) == 1 : U32},
    K.P2(My.Yes(My.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(n, 127), 0)), My.Yes(My.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(U32.or(128, n), 127), 0)))))))

def quiet.test(neg: Bool, +n: U32, i: Is(n)) -> My.Yes(My.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(Test(n, neg), 127), 0)):
  match neg i:
    case True{} Tuple{_, (_, (_, (_, (_, h))))}:
      h
    case False{} Tuple{_, (_, (_, (_, (h, _))))}:
      h

def Next(+neg: Bool, +b: Bool, +pc: U32, +d: U32) -> U32:
  Bool.pick(U32, Holds(neg, b), U32.add(pc, 4), U32.add(pc, d))

def goes(neg: Bool, b: Bool, +n: U32, +pc: U32, +d: U32, i: Is(n)) ->
  K.P2({U32.is_lt(U32.and(Test(n, neg), 127), 6) == True{} : Bool}, {Bool.pick(U32, U32.is_eq(Me.Bit(b), O.Right(Test(n, neg), 7n)), U32.add(pc, d), U32.add(pc, 4)) == Next(neg, b, pc, d) : U32}):
  match neg b:
    case True{} True{}:
      (i0, i1) = i
      (i2, i3) = i1
      (i4, i6) = i3
      (i5, _) = i6
      (i2, (%Equal.sym(U32, O.Right(U32.or(128, n), 7n), 1, i5) : {Bool.pick(U32, U32.is_eq(Me.Bit(True{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(True{}, True{}, pc, d) : U32}; {==}))
    case True{} False{}:
      (i0, i1) = i
      (i2, i3) = i1
      (i4, i6) = i3
      (i5, _) = i6
      (i2, (%Equal.sym(U32, O.Right(U32.or(128, n), 7n), 1, i5) : {Bool.pick(U32, U32.is_eq(Me.Bit(False{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(True{}, False{}, pc, d) : U32}; {==}))
    case False{} True{}:
      (i0, i1) = i
      (i2, i3) = i1
      (i4, i6) = i3
      (i5, _) = i6
      (i0, (%Equal.sym(U32, O.Right(n, 7n), 0, i4) : {Bool.pick(U32, U32.is_eq(Me.Bit(True{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(False{}, True{}, pc, d) : U32}; {==}))
    case False{} False{}:
      (i0, i1) = i
      (i2, i3) = i1
      (i4, i6) = i3
      (i5, _) = i6
      (i0, (%Equal.sym(U32, O.Right(n, 7n), 0, i4) : {Bool.pick(U32, U32.is_eq(Me.Bit(False{}), _), U32.add(pc, d), U32.add(pc, 4)) == Next(False{}, False{}, pc, d) : U32}; {==}))

def after.runs(+n: U32, +neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, h: {S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m}} : R.End()},
  i: K.P2({U32.is_lt(U32.and(Test(n, neg), 127), 6) == True{} : Bool}, {Bool.pick(U32, U32.is_eq(Me.Bit(b), O.Right(Test(n, neg), 7n)), U32.add(pc, d), U32.add(pc, 4)) == Next(neg, b, pc, d) : U32})) ->
  T.Is(R.Then(S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0), T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), Next(neg, b, pc, d), fp, alt, sp, two, acc, m}):
  (i0, i1) = i
  %i1 : T.Is(R.Then(S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0), T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), _, fp, alt, sp, two, acc, m})
  R.then(e0 => T.Is(e0, T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), Bool.pick(U32, U32.is_eq(Me.Bit(b), O.Right(Test(n, neg), 7n)), U32.add(pc, d), U32.add(pc, 4)), fp, alt, sp, two, acc, m}), S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m, h,
    said(Test(n, neg), x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, run, left, pa, pb, Me.Bit(b), u, w, fs, fe, fm, i0))

def after(+n: U32, +neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, +run: U32, +left: U32, +pa: U32, +pb: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32, +h: {S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm) == Some{Me.St{[run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m}} : R.End()},
  +i: K.P2({U32.is_lt(U32.and(Test(n, neg), 127), 6) == True{} : Bool}, {Bool.pick(U32, U32.is_eq(Me.Bit(b), O.Right(Test(n, neg), 7n)), U32.add(pc, d), U32.add(pc, 4)) == Next(neg, b, pc, d) : U32}), +o: My.Yes(My.Chain(Ma.Ops.cases(Ma.Ops.all()), U32.and(Test(n, neg), 127), 0))) ->
  K.P2(T.Is(R.Then(S.Op.run(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm), Ma.Tested(T.Last()), 0, 0), T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), Next(neg, b, pc, d), fp, alt, sp, two, acc, m}), S.Rest.may(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm)):
  (+i0, i1) = i
  (after.runs(n, neg, b, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, run, left, pa, pb, ok, u, w, fs, fe, fm, h, i),
    S.rest.may(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m, h, S.Op.quiet(Test(n, neg), pc, fp, alt, sp, two, acc, e, d, x1, x2, y1, y2, m, run, left, pa, pb, ok, u, w, fs, fe, fm, o),
      My.if.is(two, Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(6)), Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, Sh.Code.if{Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}, T.Last(), 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m, 1, (%Equal.sym(Bool, U32.is_lt(U32.and(Test(n, neg), 127), 6), True{}, i0) : {Some{Me.Bit(_)} == Some{1} : Maybe<&2, U32>}; {==}), {==},
        My.quiet(Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, two, 0, 0, [run, left, pc, U32.add(pc, 4), fp, alt, sp, two, acc, Test(n, neg), e, pa, pb, d, x1, x2, y1, y2, x1, x2, 0, fp, Me.Bit(b), u, w, fs, fe, fm], m, {==}, {==}), +ws => +ds => +_ => G.last.may(two, ws, ds))))

# the turn of the test n: it goes on with the next instruction when it holds, or else d words further
def turn(+n: U32, +neg: Bool, +b: Bool, +x1: U32, +x2: U32, +y1: U32, +y2: U32, +m: Mm.Buffers, +two: U32, +pc: U32, +fp: U32, +alt: U32, +sp: U32, +acc: U32, +e: U32, +d: U32, i: S.Ins(two, m, pc, fp, Test(n, neg), e, d, x1, x2, y1, y2), h: Says(n, neg, two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, b), +t: Is(n)) ->
  S.Turns(two, pc, fp, alt, sp, acc, m, False{}, Next(neg, b, pc, d), fp, alt, sp, acc, m):
  +run => +left => +next => +code => +pe => +pa => +pb => +pd => +xl => +xh => +yl => +yh => +rl => +rh => +many => +to => +ok => +u => +w => +fs => +fe => +fm => S.turn(Test(n, neg), two, pc, fp, alt, sp, acc, e, d, x1, x2, y1, y2, m, T.Kept{T.Go.run(left, Bool.pick(U32, False{}, 0, run)), T.Go.left(left), Next(neg, b, pc, d), fp, alt, sp, two, acc, m}, run, left, next, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm, i, +pa2 => +pb2 => +u3 => +w3 =>
    after(n, neg, b, x1, x2, y1, y2, m, two, pc, fp, alt, sp, acc, e, d, run, left, pa2, pb2, ok, u3, w3, fs, fe, fm, h(run)(left)(pa2)(pb2)(ok)(u3)(w3)(fs)(fe)(fm), goes(neg, b, n, pc, d, t), quiet.test(neg, n, t)))
