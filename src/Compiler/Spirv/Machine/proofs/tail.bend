import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./run.bend as R
import ./operand.bend as O

# The end of a turn
# =================

# what a turn leaves to the next one: the other variables are for one turn only
type Kept is Data:
  Kept{run: U32, left: U32, pc: U32, fp: U32, alt: U32, sp: U32, two: U32, acc: U32, m: Mm.Buffers}

# none when there are not exactly 28 variables
def Seen(e: R.End()) -> Maybe<&2, Kept>:
  match e:
    case Some{Me.St{[run, left, pc, _, fp, alt, sp, two, acc, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], m}}:
      Some{Kept{run, left, pc, fp, alt, sp, two, acc, m}}
    case _:
      None{}

# whether there is a next turn, and how many after it
def Go.run(left: U32, run: U32) -> U32:
  Bool.pick(U32, U32.is_ne(left, 0), run, 0)

def Go.left(+left: U32) -> U32:
  Bool.pick(U32, U32.is_ne(left, 0), U32.sub(left, 1), left)

def Last() -> Sh.Code:
  Ma.Let(Ma.Pc(), Ma.V(Ma.Next()), Sh.Code.if{Ma.V(Ma.Left()), Ma.Let(Ma.Left(), Ma.Sub(Ma.V(Ma.Left()), Ma.K(1)), Ma.End()), Ma.Let(Ma.Run(), Ma.K(0), Ma.End()), Ma.End()})

def Is(-e: R.End(), -k: Kept) -> Data:
  {Seen(e) == Some{k} : Maybe<&2, Kept>}

def last.if(b: Bool, +k: U32, +i: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) ->
  Is(R.Then(Bool.pick(R.End(), b, Some{Me.St{[run, U32.sub(left, 1), next, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m}}, Some{Me.St{[0, left, next, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m}}), Ma.End(), k, i),
    Kept{Bool.pick(U32, b, run, 0), Bool.pick(U32, b, U32.sub(left, 1), left), next, fp, alt, sp, two, acc, m}):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def last(+k: U32, +i: U32, +m: Mm.Buffers, +run: U32, +left: U32, +pc: U32, +next: U32, +fp: U32, +alt: U32, +sp: U32, +two: U32, +acc: U32, +code: U32, +pe: U32, +pa: U32, +pb: U32, +pd: U32, +xl: U32, +xh: U32, +yl: U32, +yh: U32, +rl: U32, +rh: U32, +many: U32, +to: U32, +ok: U32, +u: U32, +w: U32, +fs: U32, +fe: U32, +fm: U32) -> Is(R.Run(Last(), k, i, [run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm], m), Kept{Go.run(left, run), Go.left(left), next, fp, alt, sp, two, acc, m}):
  last.if(U32.is_ne(left, 0), k, i, m, run, left, pc, next, fp, alt, sp, two, acc, code, pe, pa, pb, pd, xl, xh, yl, yh, rl, rh, many, to, ok, u, w, fs, fe, fm)

# Two words
# ---------

# m with l and h in the words i and i + 1 of the buffer b
def Puts(+m: Mm.Buffers, +b: U32, +i: U32, l: U32, +h: U32) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Mm.Buffers, Mm.Buffers, Me.Write(m, b, i, l), +c => Me.Write(c, b, U32.add(i, 1), h))

def puts.if(-P: R.End() -> Data, w: Maybe<&2, Mm.Buffers>, +b: U32, +at2: Sh.Exp, +e2: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +j: U32, +h: U32, +m2: Mm.Buffers, g3: @+c: Mm.Buffers -> R.Is(at2, vs, c, j), g4: @+c: Mm.Buffers -> R.Is(e2, vs, c, h),
  p: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, w, +c => Me.Write(c, b, j, h)) == Some{m2} : Maybe<&2, Mm.Buffers>}, go: P(R.Run(d, k, i, vs, m2))) -> P(Maybe.bind(&2, Mm.Buffers, Me.St, w, cs => R.Run(Sh.Code.put{b, at2, e2, d}, k, i, vs, cs))):
  match w:
    case None{}:
      K.none.some(Mm.Buffers, P(None{}), m2, p)
    case Some{+c}:
      R.put(P, b, at2, e2, d, k, i, vs, c, j, h, m2, g3(c), g4(c), p, go)

# two words that go to the places i and i + 1 of the buffer b, and then d
def puts(-P: R.End() -> Data, +b: U32, +at1: Sh.Exp, +e1: Sh.Exp, +at2: Sh.Exp, +e2: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +j: U32, +l: U32, +h: U32, +m2: Mm.Buffers,
  g1: R.Is(at1, vs, m, j), g2: R.Is(e1, vs, m, l), g3: @+c: Mm.Buffers -> R.Is(at2, vs, c, U32.add(j, 1)), g4: @+c: Mm.Buffers -> R.Is(e2, vs, c, h), w: {Puts(m, b, j, l, h) == Some{m2} : Maybe<&2, Mm.Buffers>},
  go: P(R.Run(d, k, i, vs, m2))) -> P(R.Run(Sh.Code.put{b, at1, e1, Sh.Code.put{b, at2, e2, d}}, k, i, vs, m)):
  R.back(U32, q => P(Maybe.bind(&2, U32, Me.St, q, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e1, 0, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => R.Run(Sh.Code.put{b, at2, e2, d}, k, i, vs, cs))))), Me.Exp.eval(at1, 0, vs, m), j, g1,
    R.back(U32, q => P(Maybe.bind(&2, U32, Me.St, q, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), cs => R.Run(Sh.Code.put{b, at2, e2, d}, k, i, vs, cs)))), Me.Exp.eval(e1, 0, vs, m), l, g2,
      puts.if(P, Me.Write(m, b, j, l), b, at2, e2, d, k, i, vs, U32.add(j, 1), h, m2, g3, g4, w, go)))
