# Code that only sets variables
# =============================
#
# LEMMA run: such code leaves the buffers, and sets only the variables that stand in it. It goes from a run that has an end to what the run did. LEMMA parts: a run of two codes, one after the other, has an end of the first one.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../../../Shared/proofs/numop.bend as Q
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T
import ./lanes_beside.bend as Bs

# it only sets variables, all of them among js
def Lets(c: Sh.Code, +js: List<&2, U32>) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+i, _, d}:
      (Le.Ok(i) && Bt.Numbers.has(js, i)) && Lets(d, js)
    case Sh.Code.if{_, a, b, d}:
      (Lets(a, js) && Lets(b, js)) && Lets(d, js)
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Res(+js: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Gc.And({u == v : Mm.Buffers}, J.Sets(vs, ws, js))

def Fin(+m: R.End(), +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  {m == Some{Me.St{ws, u}} : R.End()}

def End.is(m: R.End()) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def none(-A: Data, +ws: List<&2, U32>, +u: Mm.Buffers, h: Fin(None{}, ws, u)) -> A:
  K.ft(A, Equal.sym(Bool, False{}, True{}, Equal.cong(R.End(), Bool, m => End.is(m), None{}, Some{Me.St{ws, u}}, h)))

def twice(+js: List<&2, U32>, ks: List<&2, U32>, +a: Le.Yes(Le.Among(ks, js)), +b: Le.Yes(Le.Among(js, js))) -> Le.Yes(Le.Among(List.append(&2, U32, ks, js), js)):
  match ks:
    case Nil{}:
      b
    case Con{+k, +rest}:
      K.and.i(Bt.Numbers.has(js, k), Le.Among(List.append(&2, U32, rest, js), js), K.and.l(Bt.Numbers.has(js, k), Le.Among(rest, js), a), twice(js, rest, K.and.r(Bt.Numbers.has(js, k), Le.Among(rest, js), a), b))

def join(+js: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +xs: List<&2, U32>, +y: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +re: Le.Yes(Le.Among(js, js)), h: Res(js, vs, v, xs, y), g: Res(js, xs, y, ws, u)) -> Res(js, vs, v, ws, u):
  match h g:
    case Tuple{+a, +b} Tuple{+c, +d}:
      (Equal.trans(Mm.Buffers, u, y, v, c, a), Bs.sets.wide(vs, ws, List.append(&2, U32, js, js), js, twice(js, js, re, re), T.sets.then(vs, xs, ws, js, js, b, d)))

def one(+js: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +i: U32, +x: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +oi: Le.Yes(Le.Ok(i)), +hi: Le.Yes(Bt.Numbers.has(js, i)), +re: Le.Yes(Le.Among(js, js)), h: Res(js, Me.With(U32, vs, i, 0, x), v, ws, u)) -> Res(js, vs, v, ws, u):
  match h:
    case Tuple{+a, +b}:
      +z = {(%Equal.sym(Bool, U32.is_eq(i, i), True{}, Q.eq.same(i)) : {Bool.or(_, False{}) == True{} : Bool}; {==}) : Le.Yes(Bt.Numbers.has([i], i))}
      +g = {([Le.Known{i, x}], ({==}, (K.and.i(Le.Ok(i), True{}, oi, {==}), K.and.i(Bt.Numbers.has([i], i), True{}, z, {==})))) : J.Sets(vs, Me.With(U32, vs, i, 0, x), [i])}
      (a, Bs.sets.wide(vs, ws, Con{i, js}, js, K.and.i(Bt.Numbers.has(js, i), Le.Among(js, js), hi, re), T.sets.then(vs, Me.With(U32, vs, i, 0, x), ws, [i], js, g, b)))

def set.of(m: Maybe<&2, U32>, +js: List<&2, U32>, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +i: U32, +ws: List<&2, U32>, +u: Mm.Buffers, +oi: Le.Yes(Le.Ok(i)), +hi: Le.Yes(Bt.Numbers.has(js, i)), +re: Le.Yes(Le.Among(js, js)),
  h: Fin(Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(d, 0, k, n, Me.With(U32, vs, i, 0, x), v)), ws, u), r: @+x: U32 -> Fin(R.Run(d, k, n, Me.With(U32, vs, i, 0, x), v), ws, u) -> Res(js, Me.With(U32, vs, i, 0, x), v, ws, u)) -> Res(js, vs, v, ws, u):
  match m:
    case None{}:
      none(Res(js, vs, v, ws, u), ws, u, h)
    case Some{+x}:
      one(js, vs, v, i, x, ws, u, oi, hi, re, r(x)(h))

def then.of(m: R.End(), +js: List<&2, U32>, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +re: Le.Yes(Le.Among(js, js)), h: Fin(R.Then(m, d, k, n), ws, u), a: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(m, xs, y) -> Res(js, vs, v, xs, y),
  r: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(R.Run(d, k, n, xs, y), ws, u) -> Res(js, xs, y, ws, u)) -> Res(js, vs, v, ws, u):
  match m:
    case None{}:
      none(Res(js, vs, v, ws, u), ws, u, h)
    case Some{Me.St{+xs, +y}}:
      join(js, vs, v, xs, y, ws, u, re, a(xs)(y)({==}), r(xs)(y)(h))

def pick.of(b: Bool, +a: Sh.Code, +c: Sh.Code, +js: List<&2, U32>, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +re: Le.Yes(Le.Among(js, js)), h: Fin(R.Then(Bool.pick(Maybe<&2, Me.St>, b, R.Run(a, k, n, vs, v), R.Run(c, k, n, vs, v)), d, k, n), ws, u),
  ra: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(R.Run(a, k, n, vs, v), xs, y) -> Res(js, vs, v, xs, y), rc: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(R.Run(c, k, n, vs, v), xs, y) -> Res(js, vs, v, xs, y),
  r: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(R.Run(d, k, n, xs, y), ws, u) -> Res(js, xs, y, ws, u)) -> Res(js, vs, v, ws, u):
  match b:
    case True{}:
      then.of(R.Run(a, k, n, vs, v), js, d, k, n, vs, v, ws, u, re, h, ra, r)
    case False{}:
      then.of(R.Run(c, k, n, vs, v), js, d, k, n, vs, v, ws, u, re, h, rc, r)

def if.of(m: Maybe<&2, U32>, +a: Sh.Code, +c: Sh.Code, +js: List<&2, U32>, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +re: Le.Yes(Le.Among(js, js)), h: Fin(Maybe.bind(&2, U32, Me.St, m, x => R.Then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), R.Run(a, k, n, vs, v), R.Run(c, k, n, vs, v)), d, k, n)), ws, u),
  ra: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(R.Run(a, k, n, vs, v), xs, y) -> Res(js, vs, v, xs, y), rc: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(R.Run(c, k, n, vs, v), xs, y) -> Res(js, vs, v, xs, y),
  r: @+xs: List<&2, U32> -> @+y: Mm.Buffers -> Fin(R.Run(d, k, n, xs, y), ws, u) -> Res(js, xs, y, ws, u)) -> Res(js, vs, v, ws, u):
  match m:
    case None{}:
      none(Res(js, vs, v, ws, u), ws, u, h)
    case Some{+x}:
      pick.of(U32.is_ne(x, 0), a, c, js, d, k, n, vs, v, ws, u, re, h, ra, rc, r)

def end.of(+js: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +h: Fin(Some{Me.St{vs, v}}, ws, u)) -> Res(js, vs, v, ws, u):
  +e = {K.some.inj(Me.St, Me.St{vs, v}, Me.St{ws, u}, h) : {Me.St{vs, v} == Me.St{ws, u} : Me.St}}
  (Equal.sym(Mm.Buffers, v, u, Equal.cong(Me.St, Mm.Buffers, x => C.St.bs(x), Me.St{vs, v}, Me.St{ws, u}, e)), ([], (Equal.sym(List<&2, U32>, vs, ws, Equal.cong(Me.St, List<&2, U32>, x => C.St.vs(x), Me.St{vs, v}, Me.St{ws, u}, e)), ({==}, {==}))))

# LEMMA
def run(c: Sh.Code, +js: List<&2, U32>, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +ok: Le.Yes(Lets(c, js)), +re: Le.Yes(Le.Among(js, js)), h: Fin(R.Run(c, k, n, vs, v), ws, u)) -> Res(js, vs, v, ws, u):
  match c:
    case Sh.Code.end{}:
      end.of(js, vs, v, ws, u, h)
    case Sh.Code.set{+i, +e, +d}:
      +a = {K.and.l(Le.Ok(i) && Bt.Numbers.has(js, i), Lets(d, js), ok) : Le.Yes(Le.Ok(i) && Bt.Numbers.has(js, i))}
      set.of(Me.Exp.eval(e, 0, vs, v), js, d, k, n, vs, v, i, ws, u, K.and.l(Le.Ok(i), Bt.Numbers.has(js, i), a), K.and.r(Le.Ok(i), Bt.Numbers.has(js, i), a), re, h, +x => g => run(d, js, k, n, Me.With(U32, vs, i, 0, x), v, ws, u, K.and.r(Le.Ok(i) && Bt.Numbers.has(js, i), Lets(d, js), ok), re, g))
    case Sh.Code.if{+t, +a, +b, +d}:
      +p = {K.and.l(Lets(a, js) && Lets(b, js), Lets(d, js), ok) : Le.Yes(Lets(a, js) && Lets(b, js))}
      if.of(Me.Exp.eval(t, 0, vs, v), a, b, js, d, k, n, vs, v, ws, u, re, h, +xs => +y => g => run(a, js, k, n, vs, v, xs, y, K.and.l(Lets(a, js), Lets(b, js), p), re, g), +xs => +y => g => run(b, js, k, n, vs, v, xs, y, K.and.r(Lets(a, js), Lets(b, js), p), re, g),
        +xs => +y => g => run(d, js, k, n, xs, y, ws, u, K.and.r(Lets(a, js) && Lets(b, js), Lets(d, js), ok), re, g))
    case Sh.Code.put{+b, +i, +e, +d}:
      K.ff(Res(js, vs, v, ws, u), ok)
    case Sh.Code.switch{+e, +a, +d}:
      K.ff(Res(js, vs, v, ws, u), ok)
    case Sh.Code.case{+a, +b}:
      K.ff(Res(js, vs, v, ws, u), ok)

# Two codes
# ---------

def Parts(+c: Sh.Code, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers) -> Data:
  Hp.Ex(List<&2, U32>, xs => Hp.Ex(Mm.Buffers, y => Gc.And(Fin(R.Run(c, k, n, vs, v), xs, y), Fin(R.Run(d, k, n, xs, y), ws, u))))

def parts.of(m: R.End(), +c: Sh.Code, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, e: {R.Run(c, k, n, vs, v) == m : R.End()}, h: Fin(R.Then(m, d, k, n), ws, u)) -> Parts(c, d, k, n, vs, v, ws, u):
  match m:
    case None{}:
      none(Parts(c, d, k, n, vs, v, ws, u), ws, u, h)
    case Some{Me.St{+xs, +y}}:
      (xs, (y, (e, h)))

# LEMMA
def parts(+c: Sh.Code, +d: Sh.Code, +k: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +ws: List<&2, U32>, +u: Mm.Buffers, +ok: Sc.Yes(Gt.Code.is_line(c)), h: Fin(R.Run(Ks.Seq(c, d), k, n, vs, v), ws, u)) -> Parts(c, d, k, n, vs, v, ws, u):
  parts.of(R.Run(c, k, n, vs, v), c, d, k, n, vs, v, ws, u, {==}, (%Gt.seq(c, d, k, n, vs, v, ok) : Fin(_, ws, u); h))
