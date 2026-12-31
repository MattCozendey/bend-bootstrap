# How many passes of its loop a lane needs: what a code does to a few variables
# =============================================================================
#
# By the text of a code alone, as To.kept of ./touched.bend: a variable that a code sets only to some numbers (Stays), and the state in which a code comes to its last part (Walks, Rest).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as Us
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./touched.bend as To
import ./lets.bend as L

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vals() -> Data:
  List<&2, U32>

def Ran(+c: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: Vals(), +m: Mm.Buffers, +s: Me.St) -> Data:
  {Me.Code.run(c, n, k, i, ws, m) == Some{s} : Maybe<&2, Me.St>}

# Numbers
# -------

def Mem(+x: U32, ys: Vals()) -> Bool:
  match ys:
    case Nil{}:
      False{}
    case Con{y, rest}:
      U32.is_eq(x, y) || Mem(x, rest)

def Among(+ys: Vals(), m: Maybe<&2, U32>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{x}:
      Mem(x, ys)

# e is one of the numbers ys
def Lit(+ys: Vals(), e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      Mem(x, ys)
    case _:
      False{}

# the code sets the variable v only to one of ys
def Stays(c: Sh.Code, +v: U32, +ys: Vals()) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{u, e, d}:
      (Bool.not(U32.is_eq(u, v)) || Lit(ys, e)) && Stays(d, v, ys)
    case Sh.Code.put{_, _, _, d}:
      Stays(d, v, ys)
    case Sh.Code.if{_, a, b, d}:
      Stays(a, v, ys) && (Stays(b, v, ys) && Stays(d, v, ys))
    case Sh.Code.switch{_, cs, d}:
      Stays(cs, v, ys) && Stays(d, v, ys)
    case Sh.Code.case{a, cs}:
      Stays(a, v, ys) && Stays(cs, v, ys)

def among.some(+ys: Vals(), m: Maybe<&2, U32>, h: Yes(Among(ys, m))) -> Yes(Maybe.is_some(&2, U32, m)):
  match m:
    case None{}:
      Tp.clash(Yes(False{}), Equal.sym(Bool, False{}, True{}, h))
    case Some{_}:
      {==}

def lit(+ys: Vals(), e: Sh.Exp, +n: U32, +ws: Vals(), +m: Mm.Buffers, +x: U32, h: Yes(Lit(ys, e)), p: {Me.Exp.eval(e, n, ws, m) == Some{x} : Maybe<&2, U32>}) -> Yes(Mem(x, ys)):
  match e:
    case Sh.Exp.k{+y}:
      %Tp.some.inj(U32, y, x, p) : Yes(Mem(_, ys))
      h
    case Sh.Exp.var{_}:
      Tp.clash(Yes(Mem(x, ys)), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.at{_, _}:
      Tp.clash(Yes(Mem(x, ys)), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.op{_, _, _}:
      Tp.clash(Yes(Mem(x, ys)), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.ones{_}:
      Tp.clash(Yes(Mem(x, ys)), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.pick{_, _, _}:
      Tp.clash(Yes(Mem(x, ys)), Equal.sym(Bool, False{}, True{}, h))
    case Sh.Exp.lane{}:
      Tp.clash(Yes(Mem(x, ys)), Equal.sym(Bool, False{}, True{}, h))

def stays.set(b: Bool, +u: U32, +e: Sh.Exp, +v: U32, +ys: Vals(), +n: U32, +ws: Vals(), +m: Mm.Buffers, +x: U32, +eb: {U32.is_eq(u, v) == b : Bool}, o: Yes(Bool.not(b) || Lit(ys, e)), p: {Me.Exp.eval(e, n, ws, m) == Some{x} : Maybe<&2, U32>},
  +g: Yes(Among(ys, Me.At(U32, ws, v, 0)))) -> Yes(Among(ys, Me.At(U32, Me.With(U32, ws, u, 0, x), v, 0))):
  match b:
    case True{}:
      %Equal.sym(U32, u, v, Us.u32.eq(u, v, eb)) : Yes(Among(ys, Me.At(U32, Me.With(U32, ws, _, 0, x), v, 0)))
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, ws, v, 0, x), v, 0), Some{x}, L.with.same(ws, v, 0, x, among.some(ys, Me.At(U32, ws, v, 0), g))) : Yes(Among(ys, _))
      lit(ys, e, n, ws, m, x, o, p)
    case False{}:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, ws, u, 0, x), v, 0), Me.At(U32, ws, v, 0), L.with.other(ws, u, v, 0, x, eb)) : Yes(Among(ys, _))
      g

# LAW: then it is one of them at the end, too
def stays(c: Sh.Code, +n: U32, +k: U32, +i: U32, +v: U32, +ys: Vals(), +ws: Vals(), +m: Mm.Buffers, +s: Me.St, h: Ran(c, n, k, i, ws, m, s), +o: Yes(Stays(c, v, ys)), +g: Yes(Among(ys, Me.At(U32, ws, v, 0)))) ->
  Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))):
  match c:
    case Sh.Code.end{}:
      %Tp.some.inj(Me.St, Me.St{ws, m}, s, h) : Yes(Among(ys, Me.At(U32, C.St.vs(_), v, 0)))
      g
    case Sh.Code.set{+u, +e, +d}:
      +q0 = {Bool.not(U32.is_eq(u, v)) || Lit(ys, e) : Bool}
      X.given(U32, Me.St, Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Me.Exp.eval(e, n, ws, m), x => Me.Code.run(d, n, k, i, Me.With(U32, ws, u, 0, x), m), s, h,
        x => p => q => stays(d, n, k, i, v, ys, Me.With(U32, ws, u, 0, x), m, s, q, K.and.r(q0, Stays(d, v, ys), o), stays.set(U32.is_eq(u, v), u, e, v, ys, n, ws, m, x, {==}, K.and.l(q0, Stays(d, v, ys), o), p, g)))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Me.Exp.eval(y, n, ws, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), z => Me.Code.run(d, n, k, i, ws, z))), s, h,
        j => p => q => X.given(U32, Me.St, Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), z => Me.Code.run(d, n, k, i, ws, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Me.Write(m, b, j, x), z => Me.Code.run(d, n, k, i, ws, z), s, q2, z => p3 => q3 => stays(d, n, k, i, v, ys, ws, z, s, q3, o, g))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +o2 = K.and.r(Stays(a, v, ys), Stays(b, v, ys) && Stays(d, v, ys), o)
      X.given(U32, Me.St, Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => q => C.ran(Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => stays(d, n, k, i, v, ys, us, cs, s, q2, K.and.r(Stays(b, v, ys), Stays(d, v, ys), o2),
            To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), Yes(Among(ys, Me.At(U32, us, v, 0))), Me.St{us, cs}, p2,
              p3 => stays(a, n, k, i, v, ys, ws, m, Me.St{us, cs}, p3, K.and.l(Stays(a, v, ys), Stays(b, v, ys) && Stays(d, v, ys), o), g),
              p3 => stays(b, n, k, i, v, ys, ws, m, Me.St{us, cs}, p3, K.and.l(Stays(b, v, ys), Stays(d, v, ys), o2), g)))))
    case Sh.Code.switch{+e, +c2, +d}:
      X.given(U32, Me.St, Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => q => C.ran(Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => stays(d, n, k, i, v, ys, us, cs, s, q2, K.and.r(Stays(c2, v, ys), Stays(d, v, ys), o),
            stays(c2, n, x, 0, v, ys, ws, m, Me.St{us, cs}, p2, K.and.l(Stays(c2, v, ys), Stays(d, v, ys), o), g))))
    case Sh.Code.case{+a, +c2}:
      To.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(c2, n, k, U32.inc(i), ws, m), Yes(Among(ys, Me.At(U32, C.St.vs(s), v, 0))), s, h,
        p => stays(a, n, k, i, v, ys, ws, m, s, p, K.and.l(Stays(a, v, ys), Stays(c2, v, ys), o), g),
        p => stays(c2, n, k, U32.inc(i), v, ys, ws, m, s, p, K.and.r(Stays(a, v, ys), Stays(c2, v, ys), o), g))

# The last part
# -------------

# what is left of a code after j of its steps
def Rest(j: Nat, c: Sh.Code) -> Sh.Code:
  match j c:
    case 0n c0:
      c0
    case 1n+p Sh.Code.set{_, _, d}:
      Rest(p, d)
    case 1n+p Sh.Code.put{_, _, _, d}:
      Rest(p, d)
    case 1n+p Sh.Code.if{_, _, _, d}:
      Rest(p, d)
    case 1n+p Sh.Code.switch{_, _, d}:
      Rest(p, d)
    case 1n+_ Sh.Code.case{_, _}:
      Sh.Code.end{}
    case 1n+_ Sh.Code.end{}:
      Sh.Code.end{}

# these steps are there, and never set one of the variables fs
def Walks(j: Nat, c: Sh.Code, +fs: Vals()) -> Bool:
  match j c:
    case 0n _:
      True{}
    case 1n+p Sh.Code.set{u, _, d}:
      To.Other(u, fs) && Walks(p, d, fs)
    case 1n+p Sh.Code.put{_, _, _, d}:
      Walks(p, d, fs)
    case 1n+p Sh.Code.if{_, a, b, d}:
      To.Code.leaves(a, fs) && (To.Code.leaves(b, fs) && Walks(p, d, fs))
    case 1n+p Sh.Code.switch{_, cs, d}:
      To.Code.leaves(cs, fs) && Walks(p, d, fs)
    case 1n+_ Sh.Code.case{_, _}:
      False{}
    case 1n+_ Sh.Code.end{}:
      False{}

# the code c came to its last part z with the variables fs as they were, and z ended in s
def Comes(+z: Sh.Code, +n: U32, +k: U32, +i: U32, +fs: Vals(), +vs: Vals(), +s: Me.St) -> Data:
  Sigma<&2, &2, Vals(), us => Sigma<&2, &2, Mm.Buffers, cs => K.P2(To.Kept(fs, vs, us), Ran(z, n, k, i, us, cs, s))>>

# LAW
def comes(j: Nat, c: Sh.Code, +n: U32, +k: U32, +i: U32, +fs: Vals(), +vs: Vals(), +ws: Vals(), +m: Mm.Buffers, +s: Me.St, h: Ran(c, n, k, i, ws, m, s), +o: Yes(Walks(j, c, fs)), +g: To.Kept(fs, vs, ws)) ->
  Comes(Rest(j, c), n, k, i, fs, vs, s):
  match j c:
    case 0n _:
      (ws, (m, (g, h)))
    case 1n+(+p) Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, Comes(Rest(p, d), n, k, i, fs, vs, s), Me.Exp.eval(e, n, ws, m), x => Me.Code.run(d, n, k, i, Me.With(U32, ws, u, 0, x), m), s, h,
        x => _ => q => comes(p, d, n, k, i, fs, vs, Me.With(U32, ws, u, 0, x), m, s, q, K.and.r(To.Other(u, fs), Walks(p, d, fs), o), To.kept.set(fs, vs, ws, u, x, K.and.l(To.Other(u, fs), Walks(p, d, fs), o), g)))
    case 1n+(+p) Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Comes(Rest(p, d), n, k, i, fs, vs, s), Me.Exp.eval(y, n, ws, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z))), s, h,
        v => _ => q => X.given(U32, Me.St, Comes(Rest(p, d), n, k, i, fs, vs, s), Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z)), s, q,
          x => _ => q2 => X.given(Mm.Buffers, Me.St, Comes(Rest(p, d), n, k, i, fs, vs, s), Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z), s, q2, z => _ => q3 => comes(p, d, n, k, i, fs, vs, ws, z, s, q3, o, g))))
    case 1n+(+p) Sh.Code.if{+e, +a, +b, +d}:
      +o2 = K.and.r(To.Code.leaves(a, fs), To.Code.leaves(b, fs) && Walks(p, d, fs), o)
      X.given(U32, Me.St, Comes(Rest(p, d), n, k, i, fs, vs, s), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => _ => q => C.ran(Comes(Rest(p, d), n, k, i, fs, vs, s), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => comes(p, d, n, k, i, fs, vs, us, cs, s, q2, K.and.r(To.Code.leaves(b, fs), Walks(p, d, fs), o2),
            To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), To.Kept(fs, vs, us), Me.St{us, cs}, p2,
              p3 => To.kept(a, n, k, i, fs, vs, ws, m, Me.St{us, cs}, p3, K.and.l(To.Code.leaves(a, fs), To.Code.leaves(b, fs) && Walks(p, d, fs), o), g),
              p3 => To.kept(b, n, k, i, fs, vs, ws, m, Me.St{us, cs}, p3, K.and.l(To.Code.leaves(b, fs), Walks(p, d, fs), o2), g)))))
    case 1n+(+p) Sh.Code.switch{+e, +c2, +d}:
      X.given(U32, Me.St, Comes(Rest(p, d), n, k, i, fs, vs, s), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => _ => q => C.ran(Comes(Rest(p, d), n, k, i, fs, vs, s), Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => comes(p, d, n, k, i, fs, vs, us, cs, s, q2, K.and.r(To.Code.leaves(c2, fs), Walks(p, d, fs), o),
            To.kept(c2, n, x, 0, fs, vs, ws, m, Me.St{us, cs}, p2, K.and.l(To.Code.leaves(c2, fs), Walks(p, d, fs), o), g))))
    case 1n+_ Sh.Code.case{_, _}:
      Tp.clash(Comes(Sh.Code.end{}, n, k, i, fs, vs, s), Equal.sym(Bool, False{}, True{}, o))
    case 1n+_ Sh.Code.end{}:
      Tp.clash(Comes(Sh.Code.end{}, n, k, i, fs, vs, s), Equal.sym(Bool, False{}, True{}, o))
