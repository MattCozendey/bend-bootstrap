import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/bools.bend as Bo
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./together.bend as T
import ./together_marks.bend as Ma
import ./together_same.bend as Sm
import ./touched.bend as To

# Each touch of a run is a word that is there
# ===========================================
#
# When a code means something, each word that it touches is before the end of its buffer. So on the view of a lane, whose control ends where the slice
# ends, no premise is needed to say that the lane stays in its slice.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Before(n: Maybe<&2, U32>, +i: U32) -> Bool:
  match n:
    case None{}:
      False{}
    case Some{k}:
      U32.is_lt(i, k)

# z: the sizes of the buffers (Sizes of ./together_marks.bend)
def There(t: T.Touch, z: Tr.Tree<U32>) -> Bool:
  match t:
    case T.Touch{_, b, i}:
      Before(Tr.Tree.get(U32, z, b), i)

def All.there(ts: T.Touches(), +z: Tr.Tree<U32>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Yes(There(t, z)), All.there(rest, z))

# Its parts
# ---------

def both(xs: T.Touches(), +ys: T.Touches(), +z: Tr.Tree<U32>, h: All.there(xs, z), g: All.there(ys, z)) -> All.there(T.Both(xs, ys), z):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, rest} Tuple{a, b}:
      (a, both(rest, ys, z, b, g))

def next(+m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +x: U32, +z: Tr.Tree<U32>, e: {m == Some{x} : Maybe<&2, U32>}, h: All.there(f(x), z)) -> All.there(T.Next(m, f), z):
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, e) : All.there(T.Next(_, f), z)
  h

def after(+m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ws: List<&2, U32>, +cs: Mm.Buffers, +z: Tr.Tree<U32>, e: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, h: All.there(f(ws)(cs), z)) -> All.there(T.After(m, f), z):
  %Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, cs}}, e) : All.there(T.After(_, f), z)
  h

def wrote(+m: Maybe<&2, Mm.Buffers>, +vs: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +cs: Mm.Buffers, +z: Tr.Tree<U32>, e: {m == Some{cs} : Maybe<&2, Mm.Buffers>}, h: All.there(f(vs)(cs), z)) ->
  All.there(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, m), f), z):
  %Equal.sym(Maybe<&2, Mm.Buffers>, m, Some{cs}, e) : All.there(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, _), f), z)
  h

def pick(t: Bool, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -xs: T.Touches(), -ys: T.Touches(), +z: Tr.Tree<U32>, -s: Me.St, h: {Bool.pick(Maybe<&2, Me.St>, t, A, B) == Some{s} : Maybe<&2, Me.St>},
  f: @p: {A == Some{s} : Maybe<&2, Me.St>} -> All.there(xs, z), g: @p: {B == Some{s} : Maybe<&2, Me.St>} -> All.there(ys, z)) -> All.there(Bool.pick(T.Touches(), t, xs, ys), z):
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

# a word that can be read is before the end
def read.of(q: Maybe<&2, Mm.Buffer>, +i: U32, h: Yes(Maybe.is_some(&2, U32, Ma.Reads(q, i)))) -> Yes(Before(Ma.Size(q), i)):
  match q:
    case None{}:
      h
    case Some{+d}:
      K.and.r(U32.is_lt(i, 1073741824), U32.is_lt(i, Mm.Buffer.size(d)), Sm.some.has(Me.Has(d, i), U32{Mm.Buffer.word(d, i)}, h))

def read(+m: Mm.Buffers, +b: U32, +i: U32, +z: Tr.Tree<U32>, +o: {Ma.Sizes(m) == z : Tr.Tree<U32>}, h: Yes(Maybe.is_some(&2, U32, Me.Read(m, b, i)))) -> Yes(Before(Tr.Tree.get(U32, z, b), i)):
  %o : Yes(Before(Tr.Tree.get(U32, _, b), i))
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(U32, Ma.Sizes(m), b), Ma.Size(Mm.Buffers.at(m, b)), Ma.size.at(m, b)) : Yes(Before(_, i))
  read.of(Mm.Buffers.at(m, b), i, h)

def got(-m: Maybe<&2, U32>, -x: U32, e: {m == Some{x} : Maybe<&2, U32>}) -> Yes(Maybe.is_some(&2, U32, m)):
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, e) : Yes(Maybe.is_some(&2, U32, _))
  {==}

def word.size(d: Mm.Buffer, +i: U32, +x: Word(32n)) -> {Mm.Buffer.size(Mm.Buffer.with_word(d, i, x)) == Mm.Buffer.size(d) : U32}:
  match d:
    case Mm.Buffer{_, _, _}:
      {==}

# a write changes no size
def write.size(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, h: Sm.Wrote(m, b, i, x, m2)) -> {Ma.Sizes(m2) == Ma.Sizes(m) : Tr.Tree<U32>}:
  match h:
    case (+d, (e, g)):
      %g : {Ma.Sizes(_) == Ma.Sizes(m) : Tr.Tree<U32>}
      Ma.size.with(m, b, Mm.Buffer.with_word(d, i, Me.Word.of(x)), d, e, word.size(d, i, Me.Word.of(x)))

def written(+m: Mm.Buffers, +b: U32, +i: U32, +x: U32, +m2: Mm.Buffers, +z: Tr.Tree<U32>, h: {Me.Write(m, b, i, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, o: {Ma.Sizes(m) == z : Tr.Tree<U32>}) -> {Ma.Sizes(m2) == z : Tr.Tree<U32>}:
  Equal.trans(Tr.Tree<U32>, Ma.Sizes(m2), Ma.Sizes(m), z, write.size(m, b, i, x, m2, K.p2.fst(Sm.Wrote(m, b, i, x, m2), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, i))), Sm.wrote(Mm.Buffers.at(m, b), m, b, i, x, m2, {==}, h))), o)

# Runs
# ----

def exp(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +z: Tr.Tree<U32>, +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, +o: {Ma.Sizes(m) == z : Tr.Tree<U32>}) -> All.there(T.Exp.touches(e, n, vs, m), z):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, All.there(T.Exp.touches(Sh.Exp.at{b, i}, n, vs, m), z), Me.Exp.eval(i, n, vs, m), j => Me.Read(m, b, j), x, h, j => p => q =>
        both(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), z, exp(i, n, vs, m, z, j, p, o), next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], j, z, p, (read(m, b, j, z, o, got(Me.Read(m, b, j), x, q)), Unit{}))))
    case Sh.Exp.op{+f, +y, +w}:
      X.given(U32, U32, All.there(T.Exp.touches(Sh.Exp.op{f, y, w}, n, vs, m), z), Me.Exp.eval(y, n, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, m), b => Me.Bin.eval(f, a, b)), x, h, a => p => q =>
        X.given(U32, U32, All.there(T.Exp.touches(Sh.Exp.op{f, y, w}, n, vs, m), z), Me.Exp.eval(w, n, vs, m), b => Me.Bin.eval(f, a, b), x, q, b => p2 => q2 => both(T.Exp.touches(y, n, vs, m), T.Exp.touches(w, n, vs, m), z, exp(y, n, vs, m, z, a, p, o), exp(w, n, vs, m, z, b, p2, o))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, All.there(T.Exp.touches(Sh.Exp.ones{y}, n, vs, m), z), Me.Exp.eval(y, n, vs, m), a => Some{Me.Ones(a)}, x, h, a => p => q => exp(y, n, vs, m, z, a, p, o))
    case Sh.Exp.pick{+c, +y, +w}:
      X.given(U32, U32, All.there(T.Exp.touches(Sh.Exp.pick{c, y, w}, n, vs, m), z), Me.Exp.eval(c, n, vs, m), +t => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, m), b => Some{Me.Pick(t, a, b)})), x, h, t => p => q =>
        X.given(U32, U32, All.there(T.Exp.touches(Sh.Exp.pick{c, y, w}, n, vs, m), z), Me.Exp.eval(y, n, vs, m), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(w, n, vs, m), b => Some{Me.Pick(t, a, b)}), x, q, a => p2 => q2 =>
          X.given(U32, U32, All.there(T.Exp.touches(Sh.Exp.pick{c, y, w}, n, vs, m), z), Me.Exp.eval(w, n, vs, m), b => Some{Me.Pick(t, a, b)}, x, q2, b => p3 => q3 =>
            both(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(w, n, vs, m)), z, exp(c, n, vs, m, z, t, p, o), both(T.Exp.touches(y, n, vs, m), T.Exp.touches(w, n, vs, m), z, exp(y, n, vs, m, z, a, p2, o), exp(w, n, vs, m, z, b, p3, o))))))

# a run changes no size
def sizes(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +z: Tr.Tree<U32>, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>}, +o: {Ma.Sizes(m) == z : Tr.Tree<U32>}) ->
  {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}:
  match c:
    case Sh.Code.end{}:
      %Tp.some.inj(Me.St, Me.St{vs, m}, s, h) : {Ma.Sizes(C.St.bs(_)) == z : Tr.Tree<U32>}
      o
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h, x => p => q => sizes(d, n, k, i, Me.With(U32, vs, v, 0, x), m, z, s, q, o))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h, v => p => q =>
        X.given(U32, Me.St, {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, q, x => p2 => q2 =>
          X.given(Mm.Buffers, Me.St, {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, q2, cs => p3 => q3 => sizes(d, n, k, i, vs, cs, z, s, q3, written(m, b, v, x, cs, z, p3, o)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => q =>
        C.ran({Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q, us => cs => p2 => q2 => sizes(d, n, k, i, us, cs, z, s, q2,
          To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), {Ma.Sizes(cs) == z : Tr.Tree<U32>}, Me.St{us, cs}, p2, g => sizes(a, n, k, i, vs, m, z, Me.St{us, cs}, g, o), g => sizes(b, n, k, i, vs, m, z, Me.St{us, cs}, g, o)))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => q =>
        C.ran({Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q, us => cs => p2 => q2 => sizes(d, n, k, i, us, cs, z, s, q2, sizes(a, n, x, 0, vs, m, z, Me.St{us, cs}, p2, o))))
    case Sh.Code.case{+a, +d}:
      To.pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(d, n, k, U32.inc(i), vs, m), {Ma.Sizes(C.St.bs(s)) == z : Tr.Tree<U32>}, s, h, g => sizes(a, n, k, i, vs, m, z, s, g, o), g => sizes(d, n, k, U32.inc(i), vs, m, z, s, g, o))

# LAW: each word that a run touches is there
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +z: Tr.Tree<U32>, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>}, +o: {Ma.Sizes(m) == z : Tr.Tree<U32>}) ->
  All.there(T.Code.touches(c, n, k, i, vs, m), z):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, All.there(T.Code.touches(Sh.Code.set{v, e, d}, n, k, i, vs, m), z), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h, x => p => q =>
        both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), z, exp(e, n, vs, m, z, x, p, o), next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x, z, p, code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, z, s, q, o))))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, All.there(T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), z), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h, v => p => q =>
        X.given(U32, Me.St, All.there(T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), z), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, q, x => p2 => q2 =>
          X.given(Mm.Buffers, Me.St, All.there(T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), z), Me.Write(m, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, q2, cs => p3 => q3 =>
            both(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))})), z, exp(y, n, vs, m, z, v, p, o), both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}), z, exp(e, n, vs, m, z, x, p2, o),
              next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}, v, z, p, (read(m, b, v, z, o, K.p2.snd(Sm.Wrote(m, b, v, x, cs), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, v))), Sm.wrote(Mm.Buffers.at(m, b), m, b, v, x, cs, {==}, p3))),
                next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)), x, z, p2, wrote(Me.Write(m, b, v, x), vs, us => cs => T.Code.touches(d, n, k, i, us, cs), cs, z, p3, code(d, n, k, i, vs, cs, z, s, q3, written(m, b, v, x, cs, z, p3, o)))))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, All.there(T.Code.touches(Sh.Code.if{t, a, b, d}, n, k, i, vs, m), z), Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => q =>
        C.ran(All.there(T.Code.touches(Sh.Code.if{t, a, b, d}, n, k, i, vs, m), z), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q, us => cs => p2 => q2 =>
          both(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)))), z, exp(t, n, vs, m, z, x, p, o), next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, z, p,
            both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)), z, pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), z, Me.St{us, cs}, p2, g => code(a, n, k, i, vs, m, z, Me.St{us, cs}, g, o), g => code(b, n, k, i, vs, m, z, Me.St{us, cs}, g, o)),
              after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs), us, cs, z, p2, code(d, n, k, i, us, cs, z, s, q2, To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), {Ma.Sizes(cs) == z : Tr.Tree<U32>}, Me.St{us, cs}, p2, g => sizes(a, n, k, i, vs, m, z, Me.St{us, cs}, g, o), g => sizes(b, n, k, i, vs, m, z, Me.St{us, cs}, g, o)))))))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, All.there(T.Code.touches(Sh.Code.switch{e, a, d}, n, k, i, vs, m), z), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h, x => p => q =>
        C.ran(All.there(T.Code.touches(Sh.Code.switch{e, a, d}, n, k, i, vs, m), z), Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q, us => cs => p2 => q2 =>
          both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs)))), z, exp(e, n, vs, m, z, x, p, o), next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, z, p,
            both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs)), z, code(a, n, x, 0, vs, m, z, Me.St{us, cs}, p2, o), after(Me.Code.run(a, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs), us, cs, z, p2, code(d, n, k, i, us, cs, z, s, q2, sizes(a, n, x, 0, vs, m, z, Me.St{us, cs}, p2, o))))))))
    case Sh.Code.case{+a, +d}:
      pick(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(d, n, k, U32.inc(i), vs, m), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(d, n, k, U32.inc(i), vs, m), z, s, h, g => code(a, n, k, i, vs, m, z, s, g, o), g => code(d, n, k, U32.inc(i), vs, m, z, s, g, o))
