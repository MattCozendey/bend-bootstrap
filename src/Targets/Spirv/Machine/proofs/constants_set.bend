# A code that gives a variable only numbers of a list
# ===================================================
#
# Each assignment of the variable k in c is one of the numbers ds. Then after a run k is one of ds, when it was before. A switch may be in it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./bulk_slide.bend as Bs
import ./known.bend as Kn
import ./run.bend as R
import ./touched.bend as To

def Us() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Const(e: Sh.Exp, +ds: Us()) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      Kn.Among(ds, x)
    case _:
      False{}

def Sets(c: Sh.Code, +k: U32, +ds: Us()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{i, e, d}:
      Bool.and(Bool.or(Bool.not(U32.is_eq(i, k)), Const(e, ds)), Sets(d, k, ds))
    case Sh.Code.put{_, _, _, d}:
      Sets(d, k, ds)
    case Sh.Code.if{_, a, b, d}:
      Bool.and(Sets(a, k, ds), Bool.and(Sets(b, k, ds), Sets(d, k, ds)))
    case Sh.Code.switch{_, cs, d}:
      Bool.and(Sets(cs, k, ds), Sets(d, k, ds))
    case Sh.Code.case{a, rest}:
      Bool.and(Sets(a, k, ds), Sets(rest, k, ds))

# the variable k is one of ds
def One(+vs: Us(), +k: U32, +ds: Us()) -> Data:
  Sigma<&2, &2, U32, x => K.P2({Me.At(U32, vs, k, 0) == Some{x} : Maybe<&2, U32>}, Yes(Kn.Among(ds, x)))>

def const.at(e: Sh.Exp, +ds: Us(), +n: U32, +vs: Us(), +bs: Mm.Buffers, +x: U32, h: Yes(Const(e, ds)), g: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}) -> Yes(Kn.Among(ds, x)):
  match e:
    case Sh.Exp.k{+y}:
      %K.some.inj(U32, y, x, g) : Yes(Kn.Among(ds, _))
      h
    case Sh.Exp.var{_}:
      K.ff(Yes(Kn.Among(ds, x)), h)
    case Sh.Exp.at{_, _}:
      K.ff(Yes(Kn.Among(ds, x)), h)
    case Sh.Exp.op{_, _, _}:
      K.ff(Yes(Kn.Among(ds, x)), h)
    case Sh.Exp.ones{_}:
      K.ff(Yes(Kn.Among(ds, x)), h)
    case Sh.Exp.pick{_, _, _}:
      K.ff(Yes(Kn.Among(ds, x)), h)
    case Sh.Exp.lane{}:
      K.ff(Yes(Kn.Among(ds, x)), h)

def set.if(q: Bool, +i: U32, +k: U32, +e: Sh.Exp, +ds: Us(), +n: U32, +vs: Us(), +bs: Mm.Buffers, +x: U32, +eq: {U32.is_eq(i, k) == q : Bool}, h: Yes(Bool.or(Bool.not(q), Const(e, ds))), g: {Me.Exp.eval(e, n, vs, bs) == Some{x} : Maybe<&2, U32>}, o: One(vs, k, ds)) -> One(Bs.W(vs, i, x), k, ds):
  match q o:
    case True{} Tuple{+y, Tuple{+a, _}}:
      +w = Q.eq.of(i, k, eq)
      (x, ((%w : {Me.At(U32, Bs.W(vs, i, x), _, 0) == Some{x} : Maybe<&2, U32>}; Bs.with.same(vs, i, 0, x, y, (%Equal.sym(U32, i, k, w) : {Me.At(U32, vs, _, 0) == Some{y} : Maybe<&2, U32>}; a))), const.at(e, ds, n, vs, bs, x, h, g)))
    case False{} Tuple{+y, Tuple{a, b}}:
      (y, (Bs.v.other(vs, i, k, x, y, eq, a), b))

def End(+s: Me.St, +k: U32, +ds: Us()) -> Data:
  One(C.St.vs(s), k, ds)

# LAW
def sets(c: Sh.Code, +k: U32, +ds: Us(), +n: U32, +j: U32, +i: U32, +vs: Us(), +bs: Mm.Buffers, +s: Me.St, +h: Yes(Sets(c, k, ds)), +run: {Me.Code.run(c, n, j, i, vs, bs) == Some{s} : R.End()}, +o: One(vs, k, ds)) -> End(s, k, ds):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, bs}, s, run) : End(_, k, ds)
      o
    case Sh.Code.set{+v, +e, +d}:
      +a = Bool.or(Bool.not(U32.is_eq(v, k)), Const(e, ds))
      X.given(U32, Me.St, End(s, k, ds), Me.Exp.eval(e, n, vs, bs), x => Me.Code.run(d, n, j, i, Me.With(U32, vs, v, 0, x), bs), s, run,
        +x => +p => +q => sets(d, k, ds, n, j, i, Me.With(U32, vs, v, 0, x), bs, s, K.and.r(a, Sets(d, k, ds), h), q, set.if(U32.is_eq(v, k), v, k, e, ds, n, vs, bs, x, {==}, K.and.l(a, Sets(d, k, ds), h), p, o)))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, End(s, k, ds), Me.Exp.eval(at, n, vs, bs), +l => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, l, x), cs => Me.Code.run(d, n, j, i, vs, cs))), s, run,
        +l => +p => +q => X.given(U32, Me.St, End(s, k, ds), Me.Exp.eval(e, n, vs, bs), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(bs, b, l, x), cs => Me.Code.run(d, n, j, i, vs, cs)), s, q,
          +x => +p2 => +q2 => X.given(Mm.Buffers, Me.St, End(s, k, ds), Me.Write(bs, b, l, x), cs => Me.Code.run(d, n, j, i, vs, cs), s, q2,
            +cs => +p3 => +q3 => sets(d, k, ds, n, j, i, vs, cs, s, h, q3, o))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +h2 = K.and.r(Sets(a, k, ds), Bool.and(Sets(b, k, ds), Sets(d, k, ds)), h)
      X.given(U32, Me.St, End(s, k, ds), Me.Exp.eval(t, n, vs, bs), x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, j, i, vs, bs), Me.Code.run(b, n, j, i, vs, bs)), us => cs => Me.Code.run(d, n, j, i, us, cs)), s, run,
        +x => +p => +q => C.ran(End(s, k, ds), Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, n, j, i, vs, bs), Me.Code.run(b, n, j, i, vs, bs)), us => cs => Me.Code.run(d, n, j, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => sets(d, k, ds, n, j, i, us, cs, s, K.and.r(Sets(b, k, ds), Sets(d, k, ds), h2), q2,
            To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, j, i, vs, bs), Me.Code.run(b, n, j, i, vs, bs), One(us, k, ds), Me.St{us, cs}, p2, +g => sets(a, k, ds, n, j, i, vs, bs, Me.St{us, cs}, K.and.l(Sets(a, k, ds), Bool.and(Sets(b, k, ds), Sets(d, k, ds)), h), g, o),
              +g => sets(b, k, ds, n, j, i, vs, bs, Me.St{us, cs}, K.and.l(Sets(b, k, ds), Sets(d, k, ds), h2), g, o)))))
    case Sh.Code.switch{+e, +cs1, +d}:
      X.given(U32, Me.St, End(s, k, ds), Me.Exp.eval(e, n, vs, bs), x => Me.St.then(Me.Code.run(cs1, n, x, 0, vs, bs), us => cs => Me.Code.run(d, n, j, i, us, cs)), s, run,
        +x => +p => +q => C.ran(End(s, k, ds), Me.Code.run(cs1, n, x, 0, vs, bs), us => cs => Me.Code.run(d, n, j, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => sets(d, k, ds, n, j, i, us, cs, s, K.and.r(Sets(cs1, k, ds), Sets(d, k, ds), h), q2, sets(cs1, k, ds, n, x, 0, vs, bs, Me.St{us, cs}, K.and.l(Sets(cs1, k, ds), Sets(d, k, ds), h), p2, o))))
    case Sh.Code.case{+a, +rest}:
      To.pick.runs(U32.is_eq(i, j), Me.Code.run(a, n, j, i, vs, bs), Me.Code.run(rest, n, j, U32.inc(i), vs, bs), End(s, k, ds), s, run, +g => sets(a, k, ds, n, j, i, vs, bs, s, K.and.l(Sets(a, k, ds), Sets(rest, k, ds), h), g, o),
        +g => sets(rest, k, ds, n, j, U32.inc(i), vs, bs, s, K.and.r(Sets(a, k, ds), Sets(rest, k, ds), h), g, o))
