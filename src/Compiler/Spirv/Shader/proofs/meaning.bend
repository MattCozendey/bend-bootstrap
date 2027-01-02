import Base
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Shared/num/int.bend as I
import ../impl.bend as Sh
import ../../../../Shared/f32.bend as Zf32
import ../../Machine/proofs/terms.bend as Te

# What a shader means
# ===================
#
# On its variables, a list of words, and on the buffers with no marks of races. None: the specs leave
# it undefined.

type St is Data:
  St{vs: List<&2, U32>, bs: Mm.Buffers}

# Variables
# ---------

# the x with the number i, when the first one has the number j
def At(-A: Data, xs: List<&2, A>, +i: U32, +j: U32) -> Maybe<&2, A>:
  match xs:
    case Nil{}:
      None{}
    case Con{x, rest}:
      Bool.pick(Maybe<&2, A>, U32.is_eq(j, i), Some{x}, At(A, rest, i, U32.inc(j)))

def With(-A: Data, xs: List<&2, A>, +i: U32, +j: U32, +x: A) -> List<&2, A>:
  match xs:
    case Nil{}:
      xs
    case Con{+y, +rest}:
      Bool.pick(List<&2, A>, U32.is_eq(j, i), Con{x, rest}, Con{y, With(A, rest, i, U32.inc(j), x)})

# Buffers
# -------

# whether the buffer has the word i, at a byte whose number has 32 bits
def Has(b: Mm.Buffer, +i: U32) -> Bool:
  U32.is_lt(i, 1073741824) && U32.is_lt(i, Mm.Buffer.size(b))

def Read.of(+b: Mm.Buffer, +i: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, Has(b, i), Some{U32{Mm.Buffer.word(b, i)}}, None{})

def Read(bs: Mm.Buffers, b: U32, +i: U32) -> Maybe<&2, U32>:
  Maybe.bind(&2, Mm.Buffer, U32, Mm.Buffers.at(bs, b), c => Read.of(c, i))

def Write.of(+bs: Mm.Buffers, b: U32, +i: U32, +x: U32, +c: Mm.Buffer) -> Maybe<&2, Mm.Buffers>:
  Bool.pick(Maybe<&2, Mm.Buffers>, Has(c, i), Some{Mm.Buffers.with(bs, b, Te.with_word.bits(c, i, x))}, None{})

def Write(+bs: Mm.Buffers, +b: U32, +i: U32, +x: U32) -> Maybe<&2, Mm.Buffers>:
  Maybe.bind(&2, Mm.Buffer, Mm.Buffers, Mm.Buffers.at(bs, b), c => Write.of(bs, b, i, x, c))

# Expressions
# -----------

def Bit(b: Bool) -> U32:
  Bool.pick(U32, b, 1, 0)

def is_eq.of2(x2: U32, y2: U32, x1: U32, y1: U32) -> Bool:
  U32.is_eq(U32.sub(U32.sub(x2, y2), Bit(U32.is_lt(x1, y1))), 0)


def Bit.of2(ax: U32) -> U32:
  Bit(U32.is_eq(ax, 2139095040))


def Of(w: Maybe<&2, Word(32n)>) -> Maybe<&2, U32>:
  Maybe.map(&2, Word(32n), U32, x => U32{x}, w)

def Bin.eval(o: Sh.Bin, x: U32, y: U32) -> Maybe<&2, U32>:
  match o:
    case Sh.Bin.add{}:
      Some{U32.add(x, y)}
    case Sh.Bin.sub{}:
      Some{U32.sub(x, y)}
    case Sh.Bin.mul{}:
      Some{U32.mul(x, y)}
    case Sh.Bin.div{}:
      Of(I.Int.div_u(32n, Zf32.Float32.bits(x), Zf32.Float32.bits(y)))
    case Sh.Bin.mod{}:
      Of(I.Int.rem_u(32n, Zf32.Float32.bits(x), Zf32.Float32.bits(y)))
    case Sh.Bin.and{}:
      Some{U32.and(x, y)}
    case Sh.Bin.or{}:
      Some{U32.or(x, y)}
    case Sh.Bin.xor{}:
      Some{U32.xor(x, y)}
    case Sh.Bin.shl{}:
      Of(Vl.Int.shift(32n, Sx.Opc.ShiftLeftLogical{}, Zf32.Float32.bits(x), U32.to_nat(y)))
    case Sh.Bin.shr{}:
      Of(Vl.Int.shift(32n, Sx.Opc.ShiftRightLogical{}, Zf32.Float32.bits(x), U32.to_nat(y)))
    case Sh.Bin.eq{}:
      Some{Bit(U32.is_eq(x, y))}
    case Sh.Bin.ne{}:
      Some{Bit(U32.is_ne(x, y))}
    case Sh.Bin.lt{}:
      Some{Bit(U32.is_lt(x, y))}
    case Sh.Bin.ge{}:
      Some{Bit(U32.is_ge(x, y))}

def Ones(x: U32) -> U32:
  U32{I.Int.popcnt(32n, Zf32.Float32.bits(x))}

def Pick(c: U32, x: U32, y: U32) -> U32:
  Bool.pick(U32, U32.is_ne(c, 0), x, y)

# n: the number of the lane
def Exp.eval(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, U32>:
  match e:
    case Sh.Exp.k{x}:
      Some{x}
    case Sh.Exp.var{i}:
      At(U32, vs, i, 0)
    case Sh.Exp.at{+b, i}:
      Maybe.bind(&2, U32, U32, Exp.eval(i, n, vs, bs), j => Read(bs, b, j))
    case Sh.Exp.op{+o, x, +y}:
      Maybe.bind(&2, U32, U32, Exp.eval(x, n, vs, bs), a => Maybe.bind(&2, U32, U32, Exp.eval(y, n, vs, bs), b => Bin.eval(o, a, b)))
    case Sh.Exp.ones{x}:
      Maybe.bind(&2, U32, U32, Exp.eval(x, n, vs, bs), a => Some{Ones(a)})
    case Sh.Exp.pick{c, +x, +y}:
      Maybe.bind(&2, U32, U32, Exp.eval(c, n, vs, bs), a => Maybe.bind(&2, U32, U32, Exp.eval(x, n, vs, bs),
        b => Maybe.bind(&2, U32, U32, Exp.eval(y, n, vs, bs), d => Some{Pick(a, b, d)})))
    case Sh.Exp.lane{}:
      Some{n}

# Code
# ----

def St.then(m: Maybe<&2, St>, f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, St>) -> Maybe<&2, St>:
  match m:
    case None{}:
      m
    case Some{St{vs, bs}}:
      f(vs)(bs)

# in a chain of cases, the first one has the number i, and the one with the number k runs
def Code.run(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +bs: Mm.Buffers) -> Maybe<&2, St>:
  match c:
    case Sh.Code.end{}:
      Some{St{vs, bs}}
    case Sh.Code.set{+v, e, +d}:
      Maybe.bind(&2, U32, St, Exp.eval(e, n, vs, bs), x => Code.run(d, n, k, i, With(U32, vs, v, 0, x), bs))
    case Sh.Code.put{+b, at, +e, +d}:
      Maybe.bind(&2, U32, St, Exp.eval(at, n, vs, bs), j => Maybe.bind(&2, U32, St, Exp.eval(e, n, vs, bs),
        x => Maybe.bind(&2, Mm.Buffers, St, Write(bs, b, j, x), cs => Code.run(d, n, k, i, vs, cs))))
    case Sh.Code.if{t, +a, +b, +d}:
      Maybe.bind(&2, U32, St, Exp.eval(t, n, vs, bs), x => St.then(
        Bool.pick(Maybe<&2, St>, U32.is_ne(x, 0), Code.run(a, n, k, i, vs, bs), Code.run(b, n, k, i, vs, bs)), ws => cs => Code.run(d, n, k, i, ws, cs)))
    case Sh.Code.switch{e, +cs, +d}:
      Maybe.bind(&2, U32, St, Exp.eval(e, n, vs, bs), x => St.then(Code.run(cs, n, x, 0, vs, bs), ws => ds => Code.run(d, n, k, i, ws, ds)))
    case Sh.Code.case{a, rest}:
      Bool.pick(Maybe<&2, St>, U32.is_eq(i, k), Code.run(a, n, k, i, vs, bs), Code.run(rest, n, k, U32.inc(i), vs, bs))
