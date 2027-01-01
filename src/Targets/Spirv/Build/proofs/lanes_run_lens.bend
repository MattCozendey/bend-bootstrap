# No code changes the number of the variables
# ===========================================
#
# LEMMA lens: as `sizes` of ../../Machine/proofs/puts.bend, for the variables.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/lens.bend as Le

def Vs() -> Data:
  List<&2, U32>

def Len(+vs: Vs(), +ws: Vs()) -> Data:
  {List.length(&2, U32, ws) == List.length(&2, U32, vs) : Nat}

def more(+vs: Vs(), +us: Vs(), +ws: Vs(), p: Len(vs, us), q: Len(us, ws)) -> Len(vs, ws):
  Equal.trans(Nat, List.length(&2, U32, ws), List.length(&2, U32, us), List.length(&2, U32, vs), q, p)

def end(+vs: Vs(), +ws: Vs(), e: {vs == ws : Vs()}) -> Len(vs, ws):
  %e : Len(vs, _)
  {==}

def pick(t: Bool, -A: R.End(), -B: R.End(), -s: Me.St, -G: Data, h: {Bool.pick(R.End(), t, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> G, g: {B == Some{s} : R.End()} -> G) -> G:
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

# LEMMA
def lens(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, run: {R.Run(c, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> Len(vs, ws):
  match c:
    case Sh.Code.end{}:
      end(vs, ws, Equal.cong(Me.St, Vs(), s => C.St.vs(s), Me.St{vs, v}, Me.St{ws, u}, K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, run)))
    case Sh.Code.set{+w, +e, +d}:
      X.given(U32, Me.St, Len(vs, ws), Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, +x => p => r => more(vs, Me.With(U32, vs, w, 0, x), ws, Le.with(vs, w, 0, x), lens(d, k, i, Me.With(U32, vs, w, 0, x), v, ws, u, r)))
    case Sh.Code.put{+a, +at, +e, +d}:
      X.given(U32, Me.St, Len(vs, ws), Me.Exp.eval(at, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), Me.St{ws, u}, run, +j => p => r =>
        X.given(U32, Me.St, Len(vs, ws), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), Me.St{ws, u}, r, +x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Len(vs, ws), Me.Write(v, a, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), Me.St{ws, u}, r2, +y => p3 => r3 =>
            lens(d, k, i, vs, y, ws, u, r3))))
    case Sh.Code.if{+t, +x, +y, +d}:
      X.given(U32, Me.St, Len(vs, ws), Me.Exp.eval(t, 0, vs, v), a => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(Len(vs, ws), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          more(vs, us, ws, pick(U32.is_ne(a, 0), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(y, 0, k, i, vs, v), Me.St{us, z}, Len(vs, us), p2, g => lens(x, k, i, vs, v, us, z, g), g => lens(y, k, i, vs, v, us, z, g)),
            lens(d, k, i, us, z, ws, u, r2))))
    case Sh.Code.switch{+e, +x, +d}:
      X.given(U32, Me.St, Len(vs, ws), Me.Exp.eval(e, 0, vs, v), a => Me.St.then(Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +a => p => r =>
        C.ran(Len(vs, ws), Me.Code.run(x, 0, a, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +z => p2 => r2 =>
          more(vs, us, ws, lens(x, a, 0, vs, v, us, z, p2), lens(d, k, i, us, z, ws, u, r2))))
    case Sh.Code.case{+x, +d}:
      pick(U32.is_eq(i, k), Me.Code.run(x, 0, k, i, vs, v), Me.Code.run(d, 0, k, U32.inc(i), vs, v), Me.St{ws, u}, Len(vs, ws), run, g => lens(x, k, i, vs, v, ws, u, g), g => lens(d, k, U32.inc(i), vs, v, ws, u, g))
