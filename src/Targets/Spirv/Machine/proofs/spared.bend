# A word that no touch of a run writes is as before
# =================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./touched.bend as To
import ./writes.bend as W

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

# the touch does not write the word j of the buffer b
def Touch.spares(t: T.Touch, b: U32, j: U32) -> Bool:
  match t:
    case T.Touch{w, c, i}:
      Bool.or(Bool.not(w), W.Apart(c, i, b, j))

def Spares(ts: T.Touches(), +b: U32, +j: U32) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Bool.and(Touch.spares(t, b, j), Spares(rest, b, j))

# the word is as before, and so is the size of its buffer
def Same(+m: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +j: U32) -> Data:
  K.P2({Me.Read(m2, b, j) == Me.Read(m, b, j) : Mu()}, {W.Size(m2, b) == W.Size(m, b) : Mu()})

def same.then(+m: Mm.Buffers, +m1: Mm.Buffers, +m2: Mm.Buffers, +b: U32, +j: U32, h: Same(m, m1, b, j), g: Same(m1, m2, b, j)) -> Same(m, m2, b, j):
  (a, a2) = h
  (c, c2) = g
  (Equal.trans(Mu(), Me.Read(m2, b, j), Me.Read(m1, b, j), Me.Read(m, b, j), c, a), Equal.trans(Mu(), W.Size(m2, b), W.Size(m1, b), W.Size(m, b), c2, a2))

def both.l(a: T.Touches(), +b: T.Touches(), +b0: U32, +j: U32, +h: Yes(Spares(T.Both(a, b), b0, j))) -> Yes(Spares(a, b0, j)):
  match a:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      K.and.i(Touch.spares(t, b0, j), Spares(rest, b0, j), K.and.l(Touch.spares(t, b0, j), Spares(T.Both(rest, b), b0, j), h), both.l(rest, b, b0, j, K.and.r(Touch.spares(t, b0, j), Spares(T.Both(rest, b), b0, j), h)))

def both.r(a: T.Touches(), +b: T.Touches(), +b0: U32, +j: U32, +h: Yes(Spares(T.Both(a, b), b0, j))) -> Yes(Spares(b, b0, j)):
  match a:
    case Nil{}:
      h
    case Con{+t, +rest}:
      both.r(rest, b, b0, j, K.and.r(Touch.spares(t, b0, j), Spares(T.Both(rest, b), b0, j), h))

# what comes after a number that is known
def next(+q: Mu(), +x: U32, -f: U32 -> T.Touches(), +b0: U32, +j: U32, +e: {q == Some{x} : Mu()}, h: Yes(Spares(T.Next(q, f), b0, j))) -> Yes(Spares(f(x), b0, j)):
  (%e : Yes(Spares(T.Next(_, f), b0, j)); h)

def after(+q: Maybe<&2, Me.St>, +us: List<&2, U32>, +cs: Mm.Buffers, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +b0: U32, +j: U32, +e: {q == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}, h: Yes(Spares(T.After(q, f), b0, j))) -> Yes(Spares(f(us)(cs), b0, j)):
  (%e : Yes(Spares(T.After(_, f), b0, j)); h)

def wrote(+q: Maybe<&2, Mm.Buffers>, +vs: List<&2, U32>, +cs: Mm.Buffers, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +b0: U32, +j: U32, +e: {q == Some{cs} : Maybe<&2, Mm.Buffers>}, h: Yes(Spares(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, q), f), b0, j))) -> Yes(Spares(f(vs)(cs), b0, j)):
  (%e : Yes(Spares(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, _), f), b0, j)); h)

# one of two codes ran
def picked(z: Bool, +a: Maybe<&2, Me.St>, +b: Maybe<&2, Me.St>, +ta: T.Touches(), +tb: T.Touches(), +b0: U32, +j: U32, +s: Me.St, -P: Type, h: {Bool.pick(Maybe<&2, Me.St>, z, a, b) == Some{s} : Maybe<&2, Me.St>}, o: Yes(Spares(Bool.pick(T.Touches(), z, ta, tb), b0, j)),
  ia: @+h: {a == Some{s} : Maybe<&2, Me.St>} -> @+o: Yes(Spares(ta, b0, j)) -> P, ib: @+h: {b == Some{s} : Maybe<&2, Me.St>} -> @+o: Yes(Spares(tb, b0, j)) -> P) -> P:
  match z:
    case True{}:
      ia(h)(o)
    case False{}:
      ib(h)(o)

def put(+b: U32, +y: U32, +x: U32, +m: Mm.Buffers, +cs: Mm.Buffers, +s: Me.St, +b0: U32, +j: U32, +w: {Me.Write(m, b, y, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, +a: Yes(W.Apart(b, y, b0, j)), h: Same(cs, C.St.bs(s), b0, j)) -> Same(m, C.St.bs(s), b0, j):
  same.then(m, cs, C.St.bs(s), b0, j, (W.other(m, b, y, x, cs, b0, j, w, a), W.size(m, b, y, x, cs, b0, w)), h)

# LAW: when no touch of the run of c writes the word j of the buffer b0, it is as before
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +b0: U32, +j: U32, +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>}, +o: Yes(Spares(T.Code.touches(c, n, k, i, vs, m), b0, j))) -> Same(m, C.St.bs(s), b0, j):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Same(m, C.St.bs(_), b0, j)
      ({==}, {==})
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Same(m, C.St.bs(s), b0, j), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        +x => +p => +q => code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, s, b0, j, q, next(Me.Exp.eval(e, n, vs, m), x, x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), b0, j, p, both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), b0, j, o))))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, Same(m, C.St.bs(s), b0, j), Me.Exp.eval(at, n, vs, m), +y => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, y, x), cs => Me.Code.run(d, n, k, i, vs, cs))), s, h,
        +y => +p => +q => X.given(U32, Me.St, Same(m, C.St.bs(s), b0, j), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, y, x), cs => Me.Code.run(d, n, k, i, vs, cs)), s, q,
          +x => +p2 => +q2 => X.given(Mm.Buffers, Me.St, Same(m, C.St.bs(s), b0, j), Me.Write(m, b, y, x), cs => Me.Code.run(d, n, k, i, vs, cs), s, q2,
            +cs => +p3 => +q3 => put(b, y, x, m, cs, s, b0, j, p3, K.and.l(W.Apart(b, y, b0, j), Spares(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), b0, j), next(Me.Exp.eval(at, n, vs, m), y, +y => Con{T.Touch{True{}, b, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, b0, j, p, both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +y => Con{T.Touch{True{}, b, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), b0, j, both.r(T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +y => Con{T.Touch{True{}, b, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), b0, j, o)))),
              code(d, n, k, i, vs, cs, s, b0, j, q3, wrote(Me.Write(m, b, y, x), vs, cs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), b0, j, p3, next(Me.Exp.eval(e, n, vs, m), x, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), b0, j, p2, K.and.r(W.Apart(b, y, b0, j), Spares(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), b0, j), next(Me.Exp.eval(at, n, vs, m), y, +y => Con{T.Touch{True{}, b, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, b0, j, p, both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +y => Con{T.Touch{True{}, b, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), b0, j, both.r(T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +y => Con{T.Touch{True{}, b, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), b0, j, o)))))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, Same(m, C.St.bs(s), b0, j), Me.Exp.eval(t, n, vs, m), +x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => +p => +q => C.ran(Same(m, C.St.bs(s), b0, j), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => same.then(m, cs, C.St.bs(s), b0, j,
            picked(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), b0, j, Me.St{us, cs}, Same(m, cs, b0, j), p2, both.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), b0, j, next(Me.Exp.eval(t, n, vs, m), x, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), b0, j, p, both.r(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), b0, j, o))),
              +h1 => +o1 => code(a, n, k, i, vs, m, Me.St{us, cs}, b0, j, h1, o1), +h1 => +o1 => code(b, n, k, i, vs, m, Me.St{us, cs}, b0, j, h1, o1)),
            code(d, n, k, i, us, cs, s, b0, j, q2, after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), us, cs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), b0, j, p2, both.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), b0, j, next(Me.Exp.eval(t, n, vs, m), x, +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), b0, j, p, both.r(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), b0, j, o))))))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, Same(m, C.St.bs(s), b0, j), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        +x => +p => +q => C.ran(Same(m, C.St.bs(s), b0, j), Me.Code.run(a, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          +us => +cs => +p2 => +q2 => same.then(m, cs, C.St.bs(s), b0, j, code(a, n, x, 0, vs, m, Me.St{us, cs}, b0, j, p2, both.l(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), b0, j, next(Me.Exp.eval(e, n, vs, m), x, +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), b0, j, p, both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), b0, j, o)))),
            code(d, n, k, i, us, cs, s, b0, j, q2, after(Me.Code.run(a, n, x, 0, vs, m), us, cs, ws => ds => T.Code.touches(d, n, k, i, ws, ds), b0, j, p2, both.r(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), b0, j, next(Me.Exp.eval(e, n, vs, m), x, +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), b0, j, p, both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(a, n, x, 0, vs, m), T.After(Me.Code.run(a, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), b0, j, o))))))))
    case Sh.Code.case{+a, +a2}:
      picked(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(a2, n, k, U32.inc(i), vs, m), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(a2, n, k, U32.inc(i), vs, m), b0, j, s, Same(m, C.St.bs(s), b0, j), h, o, +h1 => +o1 => code(a, n, k, i, vs, m, s, b0, j, h1, o1), +h1 => +o1 => code(a2, n, k, U32.inc(i), vs, m, s, b0, j, h1, o1))

def ended(+m: Mm.Buffers, +vs: List<&2, U32>, +s: Me.St, +b0: U32, +j: U32, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}) -> Same(m, C.St.bs(s), b0, j):
  %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Same(m, C.St.bs(_), b0, j)
  ({==}, {==})

def last(z: Bool, +m: Mm.Buffers, +vs: List<&2, U32>, +s: Me.St, +b0: U32, +j: U32, h: {Bool.pick(Maybe<&2, Me.St>, z, None{}, Some{Me.St{vs, m}}) == Some{s} : Maybe<&2, Me.St>}) -> Same(m, C.St.bs(s), b0, j):
  match z:
    case True{}:
      K.none.some(Me.St, Same(m, C.St.bs(s), b0, j), s, h)
    case False{}:
      ended(m, vs, s, b0, j, h)

# LAW: the same for a loop
def loop(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +b0: U32, +j: U32, +h: {Lo.Loop.run(k, t, b, n, vs, m) == Some{s} : Maybe<&2, Me.St>}, +o: Yes(Spares(T.Loop.touches(k, t, b, n, vs, m), b0, j))) -> Same(m, C.St.bs(s), b0, j):
  match k:
    case 0n:
      X.given(U32, Me.St, Same(m, C.St.bs(s), b0, j), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, h, +x => +p => +q => last(U32.is_ne(x, 0), m, vs, s, b0, j, q))
    case 1n+(+p):
      X.given(U32, Me.St, Same(m, C.St.bs(s), b0, j), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), us => cs => Lo.Loop.run(p, t, b, n, us, cs)), Some{Me.St{vs, m}}), s, h,
        +x => +e => +q => picked(U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), us => cs => Lo.Loop.run(p, t, b, n, us, cs)), Some{Me.St{vs, m}}, T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{}, b0, j, s, Same(m, C.St.bs(s), b0, j), q, next(Me.Exp.eval(t, n, vs, m), x, x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{}), b0, j, e, both.r(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{})), b0, j, o)),
          +h1 => +o1 => C.ran(Same(m, C.St.bs(s), b0, j), Me.Code.run(b, n, 0, 0, vs, m), us => cs => Lo.Loop.run(p, t, b, n, us, cs), s, h1,
            +us => +cs => +p2 => +q2 => same.then(m, cs, C.St.bs(s), b0, j, code(b, n, 0, 0, vs, m, Me.St{us, cs}, b0, j, p2, both.l(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)), b0, j, o1)),
              loop(p, t, b, n, us, cs, s, b0, j, q2, after(Me.Code.run(b, n, 0, 0, vs, m), us, cs, ws => ds => T.Loop.touches(p, t, b, n, ws, ds), b0, j, p2, both.r(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)), b0, j, o1))))),
          +h1 => +o1 => ended(m, vs, s, b0, j, h1)))
