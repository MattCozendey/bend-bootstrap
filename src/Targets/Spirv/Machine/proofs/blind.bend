# A run does not see the words that it does not touch
# ===================================================
#
# m and u are the same buffers but for some words of control, and no step of a code touches one of these. Then the code does the same on both, and these words stay. The code after a piece that writes a few words of the links, as
# Pieces.want of ../group.bend does, goes on as if the piece had not been there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./writes.bend as W
import ../group.bend as G
import ./touched.bend as Td
import ./areas_then.bend as At
import ./marks.bend as Mx
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_same.bend as Sa
import ./together_law.bend as Tl
import ./together_order.bend as To

def Reads(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32) -> Data:
  {Me.Read(m, b, j) == Me.Read(u, b, j) : Maybe<&2, U32>}

# no touch of ts is the word j of the buffer b
def Miss(ts: T.Touches(), +b: U32, +j: U32) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{_, +c, +i}, rest}:
      K.P2({W.Apart(c, i, b, j) == True{} : Bool}, Miss(rest, b, j))

def miss.l(xs: T.Touches(), -ys: T.Touches(), +b: U32, +j: U32, h: Miss(T.Both(xs, ys), b, j)) -> Miss(xs, b, j):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +c, +i}, rest} Tuple{a, r}:
      (a, miss.l(rest, ys, b, j, r))

def miss.r(xs: T.Touches(), -ys: T.Touches(), +b: U32, +j: U32, h: Miss(T.Both(xs, ys), b, j)) -> Miss(ys, b, j):
  match xs h:
    case Nil{} z:
      z
    case Con{T.Touch{_, +c, +i}, rest} Tuple{_, r}:
      miss.r(rest, ys, b, j, r)

def miss.both(xs: T.Touches(), -ys: T.Touches(), +b: U32, +j: U32, h: Miss(xs, b, j), g: Miss(ys, b, j)) -> Miss(T.Both(xs, ys), b, j):
  match xs h:
    case Nil{} _:
      g
    case Con{T.Touch{_, +c, +i}, rest} Tuple{a, r}:
      (a, miss.both(rest, ys, b, j, r, g))

def miss.next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), -x: U32, +b: U32, +j: U32, h: Miss(T.Next(m, f), b, j), e: {m == Some{x} : Maybe<&2, U32>}) -> Miss(f(x), b, j):
  %e : Miss(T.Next(_, f), b, j)
  h

def miss.after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -vs: List<&2, U32>, -bs: Mm.Buffers, +b: U32, +j: U32, h: Miss(T.After(m, f), b, j), e: {m == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}) -> Miss(f(vs)(bs), b, j):
  %e : Miss(T.After(_, f), b, j)
  h

def miss.write(m: Maybe<&2, Mm.Buffers>, -vs: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -z: Mm.Buffers, +b: U32, +j: U32, h: Miss(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), f), b, j), e: {m == Some{z} : Maybe<&2, Mm.Buffers>}) -> Miss(f(vs)(z), b, j):
  %e : Miss(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), f), b, j)
  h

# A word that no step touches stays
# ---------------------------------

def ended(+vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +b: U32, +j: U32, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}) -> Reads(C.St.bs(s), m, b, j):
  %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Reads(C.St.bs(_), m, b, j)
  {==}

def branch(q: Bool, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -TA: T.Touches(), -TB: T.Touches(), -s: Me.St, +b: U32, +j: U32, -G: Data, h: {Bool.pick(Maybe<&2, Me.St>, q, A, B) == Some{s} : Maybe<&2, Me.St>}, g: Miss(Bool.pick(T.Touches(), q, TA, TB), b, j),
  x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @+g: Miss(TA, b, j) -> G, y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @+g: Miss(TB, b, j) -> G) -> G:
  match q:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

def two(+a: Mm.Buffers, +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, p: Reads(a, m, b, j), q: Reads(m, z, b, j)) -> Reads(a, z, b, j):
  Equal.trans(Maybe<&2, U32>, Me.Read(a, b, j), Me.Read(m, b, j), Me.Read(z, b, j), p, q)

# behind a write of another word
def put.on(+d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +b: U32, +j: U32, +u: U32, +v: U32, +x: U32, +z: Mm.Buffers, +e: Sh.Exp, +p2: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, +p3: {Me.Write(m, u, v, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  t: Miss(Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, b, j), f: @+tt: Miss(T.Code.touches(d, n, k, i, vs, z), b, j) -> Reads(C.St.bs(s), z, b, j)) -> Reads(C.St.bs(s), m, b, j):
  match t:
    case Tuple{a, r}:
      two(C.St.bs(s), z, m, b, j, f(miss.write(Me.Write(m, u, v, x), vs, ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), z, b, j,
        miss.next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), x, b, j, r, p2), p3)), W.other(m, u, v, x, z, b, j, p3, a))

# LEMMA
def stays(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +b: U32, +j: U32, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>}, +t: Miss(T.Code.touches(c, n, k, i, vs, m), b, j)) -> Reads(C.St.bs(s), m, b, j):
  match c:
    case Sh.Code.end{}:
      ended(vs, m, s, b, j, h)
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Reads(C.St.bs(s), m, b, j), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        x => p => q => stays(d, n, k, i, Me.With(U32, vs, v, 0, x), m, s, b, j, q,
          miss.next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x, b, j, miss.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), b, j, t), p)))
    case Sh.Code.put{+u, +y, +e, +d}:
      X.given(U32, Me.St, Reads(C.St.bs(s), m, b, j), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, u, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        v => p => q => X.given(U32, Me.St, Reads(C.St.bs(s), m, b, j), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, u, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Reads(C.St.bs(s), m, b, j), Me.Write(m, u, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            z => p3 => q3 => put.on(d, n, k, i, vs, m, s, b, j, u, v, x, z, e, p2, p3,
              miss.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, v, b, j,
                miss.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), b, j,
                  miss.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), b, j, t)), p),
              tt => stays(d, n, k, i, vs, z, s, b, j, q3, tt)))))
    case Sh.Code.if{+e, +a1, +a2, +d}:
      X.given(U32, Me.St, Reads(C.St.bs(s), m, b, j), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        x => p => q => C.ran(Reads(C.St.bs(s), m, b, j), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          ws => cs => p2 => q2 => two(C.St.bs(s), cs, m, b, j,
            stays(d, n, k, i, ws, cs, s, b, j, q2, miss.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws, cs, b, j,
              miss.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), b, j,
                miss.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x, b, j,
                  miss.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), b, j, t), p)), p2)),
            branch(U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m), Me.St{ws, cs}, b, j, Reads(cs, m, b, j), p2,
              miss.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), b, j,
                miss.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x, b, j,
                  miss.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), b, j, t), p)),
              p3 => tg => stays(a1, n, k, i, vs, m, Me.St{ws, cs}, b, j, p3, tg), p3 => tg => stays(a2, n, k, i, vs, m, Me.St{ws, cs}, b, j, p3, tg)))))
    case Sh.Code.switch{+e, +cc, +d}:
      X.given(U32, Me.St, Reads(C.St.bs(s), m, b, j), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Me.Code.run(cc, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), s, h,
        x => p => q => C.ran(Reads(C.St.bs(s), m, b, j), Me.Code.run(cc, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds), s, q,
          ws => cs => p2 => q2 => two(C.St.bs(s), cs, m, b, j,
            stays(d, n, k, i, ws, cs, s, b, j, q2, miss.after(Me.Code.run(cc, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws, cs, b, j,
              miss.r(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), b, j,
                miss.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x, b, j,
                  miss.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), b, j, t), p)), p2)),
            stays(cc, n, x, 0, vs, m, Me.St{ws, cs}, b, j, p2, miss.l(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), b, j,
              miss.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x, b, j,
                miss.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), b, j, t), p))))))
    case Sh.Code.case{+a1, +cc}:
      branch(U32.is_eq(i, k), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(cc, n, k, U32.inc(i), vs, m), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(cc, n, k, U32.inc(i), vs, m), s, b, j, Reads(C.St.bs(s), m, b, j), h, t,
        p => tg => stays(a1, n, k, i, vs, m, s, b, j, p, tg), p => tg => stays(cc, n, k, U32.inc(i), vs, m, s, b, j, p, tg))

# Buffers that differ in some words of control
# --------------------------------------------

# the word i of control gets the value x
type Mark is Data:
  Mark{i: U32, x: U32}

def Marks() -> Data:
  List<&2, Mark>

# u is m with these words written
def Marked(ws: Marks(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ws:
    case Nil{}:
      {u == m : Mm.Buffers}
    case Con{Mark{+i, +x}, rest}:
      Sigma<&2, &2, Mm.Buffers, d => K.P2({Me.Write(m, 0, i, x) == Some{d} : Maybe<&2, Mm.Buffers>}, Marked(rest, d, u))>

# no touch of ts is one of them
def Misses(+ts: T.Touches(), ws: Marks()) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Mark{+i, _}, rest}:
      K.P2(Miss(ts, 0, i), Misses(ts, rest))

# the word j of the buffer b is none of them
def Other(ws: Marks(), +b: U32, +j: U32) -> Data:
  match ws:
    case Nil{}:
      Unit
    case Con{Mark{+i, _}, rest}:
      K.P2({W.Apart(0, i, b, j) == True{} : Bool}, Other(rest, b, j))

def flip.eq(+a: U32, +b: U32) -> {U32.is_eq(a, b) == U32.is_eq(b, a) : Bool}:
  To.eq.sym(a, b)

def apart.flip(+c: U32, +i: U32, +b: U32, +j: U32, h: {W.Apart(c, i, b, j) == True{} : Bool}) -> {W.Apart(b, j, c, i) == True{} : Bool}:
  %flip.eq(b, c) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(i, j))) == True{} : Bool}
  %flip.eq(j, i) : {Bool.or(Bool.not(U32.is_eq(b, c)), Bool.not(_)) == True{} : Bool}
  h

def agree.write(ts: T.Touches(), +m: Mm.Buffers, +i: U32, +x: U32, +d: Mm.Buffers, +w: {Me.Write(m, 0, i, x) == Some{d} : Maybe<&2, Mm.Buffers>}, h: Miss(ts, 0, i)) -> Sa.Agree(ts, m, d):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +c, +j}, rest} Tuple{a, r}:
      (Equal.sym(Maybe<&2, U32>, Me.Read(d, c, j), Me.Read(m, c, j), W.other(m, 0, i, x, d, c, j, w, apart.flip(c, j, 0, i, a))), agree.write(rest, m, i, x, d, w, r))

def agree.two(ts: T.Touches(), +m: Mm.Buffers, +d: Mm.Buffers, +u: Mm.Buffers, p: Sa.Agree(ts, m, d), q: Sa.Agree(ts, d, u)) -> Sa.Agree(ts, m, u):
  match ts p q:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{_, +c, +j}, rest} Tuple{a, r} Tuple{b, o}:
      (Equal.trans(Maybe<&2, U32>, Me.Read(m, c, j), Me.Read(d, c, j), Me.Read(u, c, j), a, b), agree.two(rest, m, d, u, r, o))

def agree.refl(ts: T.Touches(), +m: Mm.Buffers) -> Sa.Agree(ts, m, m):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{_, +c, +j}, rest}:
      ({==}, agree.refl(rest, m))

def agree(ws: Marks(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, h: Marked(ws, m, u), t: Misses(ts, ws)) -> Sa.Agree(ts, m, u):
  match ws h t:
    case Nil{} e _:
      %Equal.sym(Mm.Buffers, u, m, e) : Sa.Agree(ts, m, _)
      agree.refl(ts, m)
    case Con{Mark{+i, +x}, rest} Tuple{+d, Tuple{+w, r}} Tuple{a, o}:
      agree.two(ts, m, d, u, agree.write(ts, m, i, x, d, w, a), agree(rest, ts, d, u, r, o))

def misses.con(ws: Marks(), +ts: T.Touches(), +c: U32, +j: U32, h: Misses(ts, ws), o: Other(ws, c, j)) -> Misses(Con{T.Touch{False{}, c, j}, ts}, ws):
  match ws h o:
    case Nil{} _ _:
      Unit{}
    case Con{Mark{+i, +x}, rest} Tuple{a, r} Tuple{b, q}:
      ((apart.flip(0, i, c, j, b), a), misses.con(rest, ts, c, j, r, q))

# The run on the other buffers
# ----------------------------

def Runs(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St) -> Data:
  {Me.Code.run(c, n, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>}

def Touch(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, n, 0, 0, vs, m)

def goes.of(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +s: Me.St, +ts: T.Touches(), r: Sa.Res(ts, Me.Code.run(c, n, 0, 0, vs, u), s)) -> Sigma<&2, &2, Mm.Buffers, u2 => Runs(c, n, vs, u, Me.St{C.St.vs(s), u2})>:
  match r:
    case (+u2, (e, _)):
      (u2, e)

# LEMMA: it ends with the same variables
def goes(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +ws: Marks(), +h: Runs(c, n, vs, m, s), +t: Misses(Touch(c, n, vs, m), ws), +w: Marked(ws, m, u)) -> Sigma<&2, &2, Mm.Buffers, u2 => Runs(c, n, vs, u, Me.St{C.St.vs(s), u2})>:
  goes.of(c, n, vs, u, s, Touch(c, n, vs, m), Sa.code(c, n, 0, 0, vs, Touch(c, n, vs, m), m, u, s, h, Tl.subs.all(Touch(c, n, vs, m)), agree(ws, Touch(c, n, vs, m), m, u, w, t)))

def goes.at(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +u: Mm.Buffers, +s: Me.St, +u2: Mm.Buffers, +b: U32, +j: U32, +ts: T.Touches(), +e: Runs(c, n, vs, u, Me.St{C.St.vs(s), u2}), r: Sa.Res(Con{T.Touch{False{}, b, j}, ts}, Me.Code.run(c, n, 0, 0, vs, u), s)) -> Reads(C.St.bs(s), u2, b, j):
  match r:
    case (+u3, (+f, (a, _))):
      %Equal.cong(Me.St, Mm.Buffers, z => C.St.bs(z), Me.St{C.St.vs(s), u3}, Me.St{C.St.vs(s), u2}, K.some.inj(Me.St, Me.St{C.St.vs(s), u3}, Me.St{C.St.vs(s), u2}, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{C.St.vs(s), u3}}, Me.Code.run(c, n, 0, 0, vs, u), Some{Me.St{C.St.vs(s), u2}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(c, n, 0, 0, vs, u), Some{Me.St{C.St.vs(s), u3}}, f), e))) :
        Reads(C.St.bs(s), _, b, j)
      a

# LEMMA: and with the same words, but for those
def words(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +ws: Marks(), +u2: Mm.Buffers, +b: U32, +j: U32, +h: Runs(c, n, vs, m, s), +t: Misses(Touch(c, n, vs, m), ws), +w: Marked(ws, m, u), +e: Runs(c, n, vs, u, Me.St{C.St.vs(s), u2}), +o: Other(ws, b, j)) -> Reads(C.St.bs(s), u2, b, j):
  +ts = Touch(c, n, vs, m)
  +tt = {Con{T.Touch{False{}, b, j}, ts} : T.Touches()}
  goes.at(c, n, vs, u, s, u2, b, j, ts, e, Sa.code(c, n, 0, 0, vs, tt, m, u, s, h, Tl.subs.more(ts, T.Touch{False{}, b, j}, ts, Tl.subs.all(ts)), agree(ws, tt, m, u, w, misses.con(ws, ts, b, j, t, o))))

# The parts of a code
# -------------------

def miss.exp.next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +b: U32, +j: U32, k: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> Miss(f(x), b, j)) -> Miss(T.Next(m, f), b, j):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)({==})

def miss.then.after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +b: U32, +j: U32, k: @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+e: {m == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>} -> Miss(f(vs)(bs), b, j)) -> Miss(T.After(m, f), b, j):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+vs, +bs}}:
      k(vs)(bs)({==})

# two pieces, one after the other
def Of(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(G.Group.slice(c), n, 0, 0, vs, m)

# a code with no switch in its row
def Flat(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, r}:
      Flat(r)
    case Sh.Code.put{_, _, _, r}:
      Flat(r)
    case Sh.Code.if{_, _, _, r}:
      Flat(r)
    case _:
      False{}

def Behind(+c: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: U32, +j: U32) -> Type:
  @+ws: List<&2, U32> -> @+cs: Mm.Buffers -> @+e: {At.Code(c, n, vs, m) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>} -> Miss(Of(d, n, ws, cs), b, j)

def run.put(+r: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +u: U32, +sy: Sh.Exp, +se: Sh.Exp, +v: U32, +x: U32, +z: Mm.Buffers, +s: Me.St, +p: {Me.Exp.eval(sy, n, vs, m) == Some{v} : Maybe<&2, U32>}, +p2: {Me.Exp.eval(se, n, vs, m) == Some{x} : Maybe<&2, U32>}, +p3: {Me.Write(m, u, v, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  q: {At.Code(r, n, vs, z) == Some{s} : Maybe<&2, Me.St>}) -> {Me.Code.run(Sh.Code.put{u, sy, se, G.Group.slice(r)}, n, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(sy, n, vs, m), Some{v}, p) : {Maybe.bind(&2, U32, Me.St, _, +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(se, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, u, v, x), cs => At.Code(r, n, vs, cs)))) == Some{s} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(se, n, vs, m), Some{x}, p2) : {Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, u, v, x), cs => At.Code(r, n, vs, cs))) == Some{s} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(m, u, v, x), Some{z}, p3) : {Maybe.bind(&2, Mm.Buffers, Me.St, _, cs => At.Code(r, n, vs, cs)) == Some{s} : Maybe<&2, Me.St>}
  q

def run.if(+r: Sh.Code, +a1: Sh.Code, +a2: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +se: Sh.Exp, +x: U32, +us: List<&2, U32>, +ds: Mm.Buffers, +s: Me.St, +p: {Me.Exp.eval(se, n, vs, m) == Some{x} : Maybe<&2, U32>}, +p2: {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>},
  q: {At.Code(r, n, us, ds) == Some{s} : Maybe<&2, Me.St>}) -> {Me.Code.run(Sh.Code.if{se, G.Group.slice(a1), G.Group.slice(a2), G.Group.slice(r)}, n, 0, 0, vs, m) == Some{s} : Maybe<&2, Me.St>}:
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(se, n, vs, m), Some{x}, p) : {Maybe.bind(&2, U32, Me.St, _, +x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => At.Code(r, n, ws, cs))) == Some{s} : Maybe<&2, Me.St>}
  %Equal.sym(Maybe<&2, Me.St>, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), Some{Me.St{us, ds}}, p2) : {Me.St.then(_, ws => cs => At.Code(r, n, ws, cs)) == Some{s} : Maybe<&2, Me.St>}
  q

def seq.wrote(q: Maybe<&2, Mm.Buffers>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +vs: List<&2, U32>, +b: U32, +j: U32, k: @+z: Mm.Buffers -> @+e: {q == Some{z} : Maybe<&2, Mm.Buffers>} -> Miss(f(vs)(z), b, j)) -> Miss(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, q), f), b, j):
  match q:
    case None{}:
      Unit{}
    case Some{+z}:
      k(z)({==})

def seq.put(+r: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: U32, +j: U32, +u: U32, +v: U32, +se: Sh.Exp, t: Miss(Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)))}, b, j),
  k: @+x: U32 -> @+z: Mm.Buffers -> @+p2: {Me.Exp.eval(se, n, vs, m) == Some{x} : Maybe<&2, U32>} -> @+p3: {Me.Write(m, u, v, x) == Some{z} : Maybe<&2, Mm.Buffers>} -> @+tt: Miss(Of(r, n, vs, z), b, j) -> Miss(Of(At.Then(r, d), n, vs, z), b, j)) ->
  Miss(Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(At.Then(r, d), n, ws, cs)))}, b, j):
  match t:
    case Tuple{a, +o}:
      (a, miss.exp.next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(At.Then(r, d), n, ws, cs)), b, j, x => p2 => seq.wrote(Me.Write(m, u, v, x), ws => cs => Of(At.Then(r, d), n, ws, cs), vs, b, j,
        z => p3 => k(x)(z)(p2)(p3)(miss.write(Me.Write(m, u, v, x), vs, ws => cs => Of(r, n, ws, cs), z, b, j, miss.next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)), x, b, j, o, p2), p3)))))

def seq(c: Sh.Code, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: U32, +j: U32, +w: {Flat(c) == True{} : Bool}, +t: Miss(Of(c, n, vs, m), b, j), k: Behind(c, d, n, vs, m, b, j)) -> Miss(Of(At.Then(c, d), n, vs, m), b, j):
  match c:
    case Sh.Code.end{}:
      k(vs)(m)({==})
    case Sh.Code.set{+v, +e, +r}:
      +se = Mx.X(e)
      miss.both(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(se, n, vs, m), x => Of(At.Then(r, d), n, Me.With(U32, vs, v, 0, x), m)), b, j, miss.l(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(se, n, vs, m), x => Of(r, n, Me.With(U32, vs, v, 0, x), m)), b, j, t),
        miss.exp.next(Me.Exp.eval(se, n, vs, m), x => Of(At.Then(r, d), n, Me.With(U32, vs, v, 0, x), m), b, j, x => p => seq(r, d, n, Me.With(U32, vs, v, 0, x), m, b, j, w,
          miss.next(Me.Exp.eval(se, n, vs, m), x => Of(r, n, Me.With(U32, vs, v, 0, x), m), x, b, j, miss.r(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(se, n, vs, m), x => Of(r, n, Me.With(U32, vs, v, 0, x), m)), b, j, t), p),
          ws => cs => q => k(ws)(cs)((%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(se, n, vs, m), Some{x}, p) : {Maybe.bind(&2, U32, Me.St, _, x => At.Code(r, n, Me.With(U32, vs, v, 0, x), m)) == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}; q)))))
    case Sh.Code.put{+u, +y, +e, +r}:
      +se = Mx.X(e)
      +sy = G.Group.index(u, Mx.X(y))
      miss.both(T.Exp.touches(sy, n, vs, m), T.Both(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(At.Then(r, d), n, ws, cs)))})), b, j, miss.l(T.Exp.touches(sy, n, vs, m), T.Both(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)))})), b, j, t),
        miss.both(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(At.Then(r, d), n, ws, cs)))}), b, j, miss.l(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)))}), b, j, miss.r(T.Exp.touches(sy, n, vs, m), T.Both(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)))})), b, j, t)),
          miss.exp.next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(At.Then(r, d), n, ws, cs)))}, b, j, v => p => seq.put(r, d, n, vs, m, b, j, u, v, se, miss.next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)))}, v, b, j, miss.r(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)))}), b, j, miss.r(T.Exp.touches(sy, n, vs, m), T.Both(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(sy, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(se, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(r, n, ws, cs)))})), b, j, t)), p),
            x => z => p2 => p3 => tt => seq(r, d, n, vs, z, b, j, w, tt, ws => cs => q => k(ws)(cs)(run.put(r, n, vs, m, u, sy, se, v, x, z, Me.St{ws, cs}, p, p2, p3, q)))))))
    case Sh.Code.if{+e, +a1, +a2, +r}:
      +se = Mx.X(e)
      miss.both(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(se, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(At.Then(r, d), n, ws, cs)))), b, j, miss.l(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(se, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs)))), b, j, t),
        miss.exp.next(Me.Exp.eval(se, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(At.Then(r, d), n, ws, cs))), b, j, x => p => miss.both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(At.Then(r, d), n, ws, cs)), b, j, miss.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs)), b, j, miss.next(Me.Exp.eval(se, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs))), x, b, j, miss.r(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(se, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs)))), b, j, t), p)),
          miss.then.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(At.Then(r, d), n, ws, cs), b, j, us => ds => p2 => seq(r, d, n, us, ds, b, j, w, miss.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs), us, ds, b, j, miss.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs)), b, j, miss.next(Me.Exp.eval(se, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs))), x, b, j, miss.r(T.Exp.touches(se, n, vs, m), T.Next(Me.Exp.eval(se, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a1, n, vs, m), Of(a2, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a1, n, vs, m), At.Code(a2, n, vs, m)), ws => cs => Of(r, n, ws, cs)))), b, j, t), p)), p2),
            ws => cs => q => k(ws)(cs)(run.if(r, a1, a2, n, vs, m, se, x, us, ds, Me.St{ws, cs}, p, p2, q)))))))
    case Sh.Code.switch{_, _, _}:
      K.ff(Miss(Of(At.Then(c, d), n, vs, m), b, j), w)
    case Sh.Code.case{_, _}:
      K.ff(Miss(Of(At.Then(c, d), n, vs, m), b, j), w)

# a question, and what comes for its answer
def pick(q: Bool, -a: T.Touches(), -e: T.Touches(), +b: U32, +j: U32, f: @+p: {q == True{} : Bool} -> Miss(a, b, j), g: @+p: {q == False{} : Bool} -> Miss(e, b, j)) -> Miss(Bool.pick(T.Touches(), q, a, e), b, j):
  match q:
    case True{}:
      f({==})
    case False{}:
      g({==})

def none.after(m: Maybe<&2, Me.St>, +n: U32, +b: U32, +j: U32) -> Miss(T.After(m, ws => cs => Of(Sh.Code.end{}, n, ws, cs)), b, j):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{_, _}}:
      Unit{}

def part(+t: Sh.Exp, +a: Sh.Code, +e: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: U32, +j: U32, h: Miss(T.Exp.touches(Mx.X(t), n, vs, m), b, j), f: @+x: U32 -> @+p: {Me.Exp.eval(Mx.X(t), n, vs, m) == Some{x} : Maybe<&2, U32>} -> Miss(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, n, vs, m), Of(e, n, vs, m)), b, j)) ->
  Miss(Of(Sh.Code.if{t, a, e, Sh.Code.end{}}, n, vs, m), b, j):
  miss.both(T.Exp.touches(Mx.X(t), n, vs, m), T.Next(Me.Exp.eval(Mx.X(t), n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, n, vs, m), Of(e, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a, n, vs, m), At.Code(e, n, vs, m)), ws => cs => Of(Sh.Code.end{}, n, ws, cs)))), b, j, h,
    miss.exp.next(Me.Exp.eval(Mx.X(t), n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, n, vs, m), Of(e, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a, n, vs, m), At.Code(e, n, vs, m)), ws => cs => Of(Sh.Code.end{}, n, ws, cs))), b, j, x => p => miss.both(Bool.pick(T.Touches(), U32.is_ne(x, 0), Of(a, n, vs, m), Of(e, n, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a, n, vs, m), At.Code(e, n, vs, m)), ws => cs => Of(Sh.Code.end{}, n, ws, cs)), b, j,
      f(x)(p), none.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), At.Code(a, n, vs, m), At.Code(e, n, vs, m)), n, b, j))))

# a write, and what comes behind it with the same variables
def put(+u: U32, +a: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: U32, +j: U32, ha: Miss(T.Exp.touches(G.Group.index(u, Mx.X(a)), n, vs, m), b, j), he: Miss(T.Exp.touches(Mx.X(e), n, vs, m), b, j),
  f: @+v: U32 -> @+p: {Me.Exp.eval(G.Group.index(u, Mx.X(a)), n, vs, m) == Some{v} : Maybe<&2, U32>} -> {W.Apart(u, v, b, j) == True{} : Bool}, g: @+z: Mm.Buffers -> Miss(Of(d, n, vs, z), b, j)) -> Miss(Of(Sh.Code.put{u, a, e, d}, n, vs, m), b, j):
  miss.both(T.Exp.touches(G.Group.index(u, Mx.X(a)), n, vs, m), T.Both(T.Exp.touches(Mx.X(e), n, vs, m), T.Next(Me.Exp.eval(G.Group.index(u, Mx.X(a)), n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(Mx.X(e), n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(d, n, ws, cs)))})), b, j, ha,
    miss.both(T.Exp.touches(Mx.X(e), n, vs, m), T.Next(Me.Exp.eval(G.Group.index(u, Mx.X(a)), n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(Mx.X(e), n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(d, n, ws, cs)))}), b, j, he,
      miss.exp.next(Me.Exp.eval(G.Group.index(u, Mx.X(a)), n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(Mx.X(e), n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(d, n, ws, cs)))}, b, j,
        v => p => (f(v)(p), miss.exp.next(Me.Exp.eval(Mx.X(e), n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), ws => cs => Of(d, n, ws, cs)), b, j,
          x => q => seq.wrote(Me.Write(m, u, v, x), ws => cs => Of(d, n, ws, cs), vs, b, j, z => r => g(z)))))))

# a variable gets a value
def set(+i: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: U32, +j: U32, he: Miss(T.Exp.touches(Mx.X(e), n, vs, m), b, j), g: @+x: U32 -> @+p: {Me.Exp.eval(Mx.X(e), n, vs, m) == Some{x} : Maybe<&2, U32>} -> Miss(Of(d, n, Me.With(U32, vs, i, 0, x), m), b, j)) ->
  Miss(Of(Sh.Code.set{i, e, d}, n, vs, m), b, j):
  miss.both(T.Exp.touches(Mx.X(e), n, vs, m), T.Next(Me.Exp.eval(Mx.X(e), n, vs, m), x => Of(d, n, Me.With(U32, vs, i, 0, x), m)), b, j, he, miss.exp.next(Me.Exp.eval(Mx.X(e), n, vs, m), x => Of(d, n, Me.With(U32, vs, i, 0, x), m), b, j, g))
