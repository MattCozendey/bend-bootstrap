# The buffers that a code does not write
# ======================================
#
# LEMMA keeps: a code that puts no word into the buffer b leaves it as it is. LEMMA sizes: no code changes the size of a buffer.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../group.bend as Gr
import ./run.bend as R
import ./writes.bend as W
import ./slice.bend as Sc

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

# whether c puts no word into the buffer b
def Code.spares(c: Sh.Code, +b: U32) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Code.spares(d, b)
    case Sh.Code.put{a, _, _, d}:
      Bool.not(U32.is_eq(b, a)) && Code.spares(d, b)
    case Sh.Code.if{_, x, y, d}:
      Code.spares(x, b) && (Code.spares(y, b) && Code.spares(d, b))
    case Sh.Code.switch{_, x, d}:
      Code.spares(x, b) && Code.spares(d, b)
    case Sh.Code.case{x, d}:
      Code.spares(x, b) && Code.spares(d, b)

def At(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  {Mm.Buffers.at(u, b) == Mm.Buffers.at(v, b) : Maybe<&2, Mm.Buffer>}

def at.more(+v: Mm.Buffers, +y: Mm.Buffers, +u: Mm.Buffers, +b: U32, p: At(v, y, b), q: At(y, u, b)) -> At(v, u, b):
  Equal.trans(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, b), Mm.Buffers.at(y, b), Mm.Buffers.at(v, b), q, p)

def bufs(+vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, h: {Me.St{vs, v} == Me.St{ws, u} : Me.St}) -> {v == u : Mm.Buffers}:
  Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{vs, v}, Me.St{ws, u}, h)

def end(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, e: {v == u : Mm.Buffers}) -> At(v, u, b):
  %e : At(v, _, b)
  {==}

def pick(t: Bool, -A: R.End(), -B: R.End(), -s: Me.St, -G: Data, h: {Bool.pick(R.End(), t, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> G, g: {B == Some{s} : R.End()} -> G) -> G:
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

# LEMMA
def keeps(c: Sh.Code, +b: U32, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +ok: {Code.spares(c, b) == True{} : Bool}, run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> At(v, u, b):
  match c:
    case Sh.Code.end{}:
      end(v, u, b, bufs(vs, v, ws, u, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run)))
    case Sh.Code.set{+w, +e, +d}:
      X.given(U32, Me.St, At(v, u, b), Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r => keeps(d, b, k, i, Me.With(U32, vs, w, 0, x), v, ws, u, ok, r))
    case Sh.Code.put{+a, +at, +e, +d}:
      +o1 = Bool.not(U32.is_eq(b, a))
      +o2 = Code.spares(d, b)
      X.given(U32, Me.St, At(v, u, b), Me.Exp.eval(at, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), Me.St{ws, u}, run, +j => p => r =>
        X.given(U32, Me.St, At(v, u, b), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), Me.St{ws, u}, r, +x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, At(v, u, b), Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), Me.St{ws, u}, r2, +y => p3 => r3 =>
            at.more(v, y, u, b, Sc.buffer.keep(v, a, j, x, y, b, K.not.t(U32.is_eq(b, a), K.and.l(o1, o2, ok)), p3), keeps(d, b, k, i, vs, y, ws, u, K.and.r(o1, o2, ok), r3)))))
    case Sh.Code.if{+t, +x, +y, +d}:
      +o1 = Code.spares(x, b)
      +o2 = Code.spares(y, b)
      +o3 = Code.spares(d, b)
      +o4 = K.and.r(o1, o2 && o3, ok)
      X.given(U32, Me.St, At(v, u, b), Me.Exp.eval(t, 0, vs, v), a => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(At(v, u, b), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          at.more(v, z, u, b, pick(U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v), Me.St{us, z}, At(v, z, b), p2, g => keeps(x, b, k, i, vs, v, us, z, K.and.l(o1, o2 && o3, ok), g), g => keeps(y, b, k, i, vs, v, us, z, K.and.l(o2, o3, o4), g)),
            keeps(d, b, k, i, us, z, ws, u, K.and.r(o2, o3, o4), r2))))
    case Sh.Code.switch{+e, +x, +d}:
      +o1 = Code.spares(x, b)
      +o2 = Code.spares(d, b)
      X.given(U32, Me.St, At(v, u, b), Me.Exp.eval(e, 0, vs, v), a => Me.St.then(Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(At(v, u, b), Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          at.more(v, z, u, b, keeps(x, b, a, 0, vs, v, us, z, K.and.l(o1, o2, ok), p2), keeps(d, b, k, i, us, z, ws, u, K.and.r(o1, o2, ok), r2))))
    case Sh.Code.case{+x, +d}:
      +o1 = Code.spares(x, b)
      +o2 = Code.spares(d, b)
      pick(U32.is_eq(i, k), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(d, 0, k, U32.inc(i), vs, v), Me.St{ws, u}, At(v, u, b), run, g => keeps(x, b, k, i, vs, v, ws, u, K.and.l(o1, o2, ok), g), g => keeps(d, b, k, U32.inc(i), vs, v, ws, u, K.and.r(o1, o2, ok), g))

def Size(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32) -> Data:
  {W.Size(u, b) == W.Size(v, b) : Mu()}

def size.more(+v: Mm.Buffers, +y: Mm.Buffers, +u: Mm.Buffers, +b: U32, p: Size(v, y, b), q: Size(y, u, b)) -> Size(v, u, b):
  Equal.trans(Mu(), W.Size(u, b), W.Size(y, b), W.Size(v, b), q, p)

def size.end(+v: Mm.Buffers, +u: Mm.Buffers, +b: U32, e: {v == u : Mm.Buffers}) -> Size(v, u, b):
  %e : Size(v, _, b)
  {==}

# LEMMA
def sizes(c: Sh.Code, +b: U32, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Size(v, u, b):
  match c:
    case Sh.Code.end{}:
      size.end(v, u, b, bufs(vs, v, ws, u, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run)))
    case Sh.Code.set{+w, +e, +d}:
      X.given(U32, Me.St, Size(v, u, b), Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r => sizes(d, b, k, i, Me.With(U32, vs, w, 0, x), v, ws, u, r))
    case Sh.Code.put{+a, +at, +e, +d}:
      X.given(U32, Me.St, Size(v, u, b), Me.Exp.eval(at, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), Me.St{ws, u}, run, +j => p => r =>
        X.given(U32, Me.St, Size(v, u, b), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), Me.St{ws, u}, r, +x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Size(v, u, b), Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), Me.St{ws, u}, r2, +y => p3 => r3 =>
            size.more(v, y, u, b, W.size(v, a, j, x, y, b, p3), sizes(d, b, k, i, vs, y, ws, u, r3)))))
    case Sh.Code.if{+t, +x, +y, +d}:
      X.given(U32, Me.St, Size(v, u, b), Me.Exp.eval(t, 0, vs, v), a => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(Size(v, u, b), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          size.more(v, z, u, b, pick(U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v), Me.St{us, z}, Size(v, z, b), p2, g => sizes(x, b, k, i, vs, v, us, z, g), g => sizes(y, b, k, i, vs, v, us, z, g)),
            sizes(d, b, k, i, us, z, ws, u, r2))))
    case Sh.Code.switch{+e, +x, +d}:
      X.given(U32, Me.St, Size(v, u, b), Me.Exp.eval(e, 0, vs, v), a => Me.St.then(Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(Size(v, u, b), Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          size.more(v, z, u, b, sizes(x, b, a, 0, vs, v, us, z, p2), sizes(d, b, k, i, us, z, ws, u, r2))))
    case Sh.Code.case{+x, +d}:
      pick(U32.is_eq(i, k), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(d, 0, k, U32.inc(i), vs, v), Me.St{ws, u}, Size(v, u, b), run, g => sizes(x, b, k, i, vs, v, ws, u, g), g => sizes(d, b, k, U32.inc(i), vs, v, ws, u, g))

# The marked turns of the lanes write only control and the memory
def bulk.spares() -> {Code.spares(Gr.Scan.bulk(), 2) && (Code.spares(Gr.Scan.bulk(), 3) && (Code.spares(Gr.Slide.bulk(), 2) && Code.spares(Gr.Slide.bulk(), 3))) == True{} : Bool}:
  {==}
