# A code touches the same words with more variables
# =================================================
#
# A code of the machine ends on the variables vs, and sets only these (wide of ../../Machine/proofs/group_turn.bend: then it does the same with the own variables of a lane behind them). LEMMA code: it also touches the same words then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T

def Vs() -> Data:
  List<&2, U32>

def Ts() -> Data:
  T.Touches()

# The parts of a list
# -------------------

def both(+a: Ts(), +a2: Ts(), +b: Ts(), +b2: Ts(), +x: {a == a2 : Ts()}, +y: {b == b2 : Ts()}) -> {T.Both(a, b) == T.Both(a2, b2) : Ts()}:
  %x : {T.Both(a, b) == T.Both(_, b2) : Ts()}
  %y : {T.Both(a, b) == T.Both(a, _) : Ts()}
  {==}

def next(+m: Maybe<&2, U32>, +m2: Maybe<&2, U32>, +x: U32, -f: U32 -> Ts(), -g: U32 -> Ts(), +p: {m == Some{x} : Maybe<&2, U32>}, +q: {m2 == Some{x} : Maybe<&2, U32>}, h: {f(x) == g(x) : Ts()}) -> {T.Next(m, f) == T.Next(m2, g) : Ts()}:
  %Equal.sym(Maybe<&2, U32>, m, Some{x}, p) : {T.Next(_, f) == T.Next(m2, g) : Ts()}
  %Equal.sym(Maybe<&2, U32>, m2, Some{x}, q) : {f(x) == T.Next(_, g) : Ts()}
  h

def after(+m: R.End(), +m2: R.End(), +s: Me.St, +s2: Me.St, -f: Vs() -> Mm.Buffers -> Ts(), -g: Vs() -> Mm.Buffers -> Ts(), +p: {m == Some{s} : R.End()}, +q: {m2 == Some{s2} : R.End()}, h: {T.After(Some{s}, f) == T.After(Some{s2}, g) : Ts()}) -> {T.After(m, f) == T.After(m2, g) : Ts()}:
  %Equal.sym(R.End(), m, Some{s}, p) : {T.After(_, f) == T.After(m2, g) : Ts()}
  %Equal.sym(R.End(), m2, Some{s2}, q) : {T.After(Some{s}, f) == T.After(_, g) : Ts()}
  h

def pick(b: Bool, -A: R.End(), -B: R.End(), -s: Me.St, +x: Ts(), +y: Ts(), +x2: Ts(), +y2: Ts(), h: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> {x == x2 : Ts()}, g: {B == Some{s} : R.End()} -> {y == y2 : Ts()}) -> {Bool.pick(Ts(), b, x, y) == Bool.pick(Ts(), b, x2, y2) : Ts()}:
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

# the run of the other variables, and that it has the same ones
def ran(+zs: Vs(), +more: Vs(), +ws: Vs(), +u: Mm.Buffers, +e: R.End(), h: Gt.Wide(zs, more, ws, u, e)) -> {e == Some{Me.St{Gt.Lane.vars(ws, more), u}} : R.End()}:
  K.p2.fst({e == Some{Me.St{Gt.Lane.vars(ws, more), u}} : R.End()}, {Gt.Shape(ws) == zs : Vs()}, h)

def has(+zs: Vs(), +more: Vs(), +ws: Vs(), +u: Mm.Buffers, +e: R.End(), h: Gt.Wide(zs, more, ws, u, e)) -> {Gt.Shape(ws) == zs : Vs()}:
  K.p2.snd({e == Some{Me.St{Gt.Lane.vars(ws, more), u}} : R.End()}, {Gt.Shape(ws) == zs : Vs()}, h)

def put.end(+m: Maybe<&2, Mm.Buffers>, +vs: Vs(), +y: Mm.Buffers, p: {m == Some{y} : Maybe<&2, Mm.Buffers>}) -> {Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m) == Some{Me.St{vs, y}} : R.End()}:
  Equal.cong(Maybe<&2, Mm.Buffers>, R.End(), q => Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, q), m, Some{y}, p)

# An expression
# -------------

def exp(e: Sh.Exp, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +x: U32, h: R.Is(e, vs, v, x)) -> {T.Exp.touches(e, 0, vs, v) == T.Exp.touches(e, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}:
  match e:
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, {T.Exp.touches(Sh.Exp.at{b, i}, 0, vs, v) == T.Exp.touches(Sh.Exp.at{b, i}, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(i, 0, vs, v), j => Me.Read(v, b, j), x, h, +j => +p => r =>
        both(T.Exp.touches(i, 0, vs, v), T.Exp.touches(i, 0, Gt.Lane.vars(vs, more), v), T.Next(Me.Exp.eval(i, 0, vs, v), j => [T.Touch{False{}, b, j}]), T.Next(Me.Exp.eval(i, 0, Gt.Lane.vars(vs, more), v), j => [T.Touch{False{}, b, j}]), exp(i, vs, more, v, j, p), next(Me.Exp.eval(i, 0, vs, v), Me.Exp.eval(i, 0, Gt.Lane.vars(vs, more), v), j, j => [T.Touch{False{}, b, j}], j => [T.Touch{False{}, b, j}], p, Gt.wide.exp(i, vs, more, v, j, p), {==})))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, {T.Exp.touches(Sh.Exp.op{o, y, z}, 0, vs, v) == T.Exp.touches(Sh.Exp.op{o, y, z}, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(y, 0, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, v), b => Me.Bin.eval(o, a, b)), x, h, +a => +p => r =>
        X.given(U32, U32, {T.Exp.touches(Sh.Exp.op{o, y, z}, 0, vs, v) == T.Exp.touches(Sh.Exp.op{o, y, z}, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(z, 0, vs, v), b => Me.Bin.eval(o, a, b), x, r, +b => +p2 => r2 =>
          both(T.Exp.touches(y, 0, vs, v), T.Exp.touches(y, 0, Gt.Lane.vars(vs, more), v), T.Exp.touches(z, 0, vs, v), T.Exp.touches(z, 0, Gt.Lane.vars(vs, more), v), exp(y, vs, more, v, a, p), exp(z, vs, more, v, b, p2))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, {T.Exp.touches(Sh.Exp.ones{y}, 0, vs, v) == T.Exp.touches(Sh.Exp.ones{y}, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(y, 0, vs, v), a => Some{Me.Ones(a)}, x, h, +a => +p => r =>
        exp(y, vs, more, v, a, p))
    case Sh.Exp.pick{+c, +y, +z}:
      X.given(U32, U32, {T.Exp.touches(Sh.Exp.pick{c, y, z}, 0, vs, v) == T.Exp.touches(Sh.Exp.pick{c, y, z}, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(c, 0, vs, v), +t => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, 0, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, v), b => Some{Me.Pick(t, a, b)})), x, h, +t => +p => r =>
        X.given(U32, U32, {T.Exp.touches(Sh.Exp.pick{c, y, z}, 0, vs, v) == T.Exp.touches(Sh.Exp.pick{c, y, z}, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(y, 0, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, 0, vs, v), b => Some{Me.Pick(t, a, b)}), x, r, +a => +p2 => r2 =>
          X.given(U32, U32, {T.Exp.touches(Sh.Exp.pick{c, y, z}, 0, vs, v) == T.Exp.touches(Sh.Exp.pick{c, y, z}, 0, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(z, 0, vs, v), b => Some{Me.Pick(t, a, b)}, x, r2, +b => +p3 => r3 =>
            both(T.Exp.touches(c, 0, vs, v), T.Exp.touches(c, 0, Gt.Lane.vars(vs, more), v), T.Both(T.Exp.touches(y, 0, vs, v), T.Exp.touches(z, 0, vs, v)), T.Both(T.Exp.touches(y, 0, Gt.Lane.vars(vs, more), v), T.Exp.touches(z, 0, Gt.Lane.vars(vs, more), v)), exp(c, vs, more, v, t, p), both(T.Exp.touches(y, 0, vs, v), T.Exp.touches(y, 0, Gt.Lane.vars(vs, more), v), T.Exp.touches(z, 0, vs, v), T.Exp.touches(z, 0, Gt.Lane.vars(vs, more), v), exp(y, vs, more, v, a, p2), exp(z, vs, more, v, b, p3))))))
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      {==}

# A code
# ------

def set(+d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +more: Vs(), +w: U32, +x: U32, +v: Mm.Buffers, +zs: Vs(), +h: Sc.Yes(Gt.Has(zs, w, 0)), +full: {Gt.Shape(vs) == zs : Vs()}, r: {T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v) == T.Code.touches(d, 0, k, i, Gt.Lane.vars(Me.With(U32, vs, w, 0, x), more), v) : T.Touches()}) -> {T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v) == T.Code.touches(d, 0, k, i, Me.With(U32, Gt.Lane.vars(vs, more), w, 0, x), v) : T.Touches()}:
  %Equal.sym(Vs(), Me.With(U32, Gt.Lane.vars(vs, more), w, 0, x), Gt.Lane.vars(Me.With(U32, vs, w, 0, x), more), Gt.with.app(vs, more, w, 0, x, (%Equal.sym(Vs(), Gt.Shape(vs), zs, full) : Sc.Yes(Gt.Has(_, w, 0)); h))) : {T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v) == T.Code.touches(d, 0, k, i, _, v) : Ts()}
  r

def ifs(+a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +zs: Vs(), +us: Vs(), +y: Mm.Buffers, +x: U32, +oa: Sc.Yes(Gt.Code.sets_in(a, zs)), +ob: Sc.Yes(Gt.Code.sets_in(b, zs)), +full: {Gt.Shape(vs) == zs : Vs()}, p2: {Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)) == Some{Me.St{us, y}} : R.End()}) -> Gt.Wide(zs, more, us, y, Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, Gt.Lane.vars(vs, more), v), Me.Code.run(b, 0, k, i, Gt.Lane.vars(vs, more), v))):
  Gt.wide.pick(U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v), Me.St{us, y}, a, b, i, k, i, Gt.Lane.vars(vs, more), v, zs, more, us, y, p2, g => Gt.wide(a, k, i, vs, more, v, zs, us, y, oa, full, g), g => Gt.wide(b, k, i, vs, more, v, zs, us, y, ob, full, g))

# LEMMA
def code(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +more: Vs(), +v: Mm.Buffers, +zs: Vs(), +ws: Vs(), +u: Mm.Buffers, +ok: Sc.Yes(Gt.Code.sets_in(c, zs)), +full: {Gt.Shape(vs) == zs : Vs()}, run: {Me.Code.run(c, 0, k, i, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> {T.Code.touches(c, 0, k, i, vs, v) == T.Code.touches(c, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      X.given(U32, Me.St, {T.Code.touches(Sh.Code.set{w, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.set{w, e, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(e, 0, vs, v), x => Me.Code.run(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, +x => +p => r =>
        both(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, Gt.Lane.vars(vs, more), v), T.Next(Me.Exp.eval(e, 0, vs, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v)), T.Next(Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x => T.Code.touches(d, 0, k, i, Me.With(U32, Gt.Lane.vars(vs, more), w, 0, x), v)), exp(e, vs, more, v, x, p), next(Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x, x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), x => T.Code.touches(d, 0, k, i, Me.With(U32, Gt.Lane.vars(vs, more), w, 0, x), v), p, Gt.wide.exp(e, vs, more, v, x, p), set(d, k, i, vs, more, w, x, v, zs, K.and.l(Gt.Has(zs, w, 0), Gt.Code.sets_in(d, zs), ok), full, code(d, k, i, Me.With(U32, vs, w, 0, x), more, v, zs, ws, u, K.and.r(Gt.Has(zs, w, 0), Gt.Code.sets_in(d, zs), ok), Equal.trans(Vs(), Gt.Shape(Me.With(U32, vs, w, 0, x)), Gt.Shape(vs), zs, Gt.shape.with(vs, w, 0, x), full), r)))))
    case Sh.Code.put{+b, +at, +e, +d}:
      X.given(U32, Me.St, {T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(at, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs))), Me.St{ws, u}, run, +j => +p => r =>
        X.given(U32, Me.St, {T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs)), Me.St{ws, u}, r, +x => +p2 => r2 =>
          X.given(Mm.Buffers, Me.St, {T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.put{b, at, e, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Write(v, b, j, x), cs => Me.Code.run(d, 0, k, i, vs, cs), Me.St{ws, u}, r2, +y => +p3 => +r3 =>
            both(T.Exp.touches(at, 0, vs, v), T.Exp.touches(at, 0, Gt.Lane.vars(vs, more), v), T.Both(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(at, 0, vs, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), T.Both(T.Exp.touches(e, 0, Gt.Lane.vars(vs, more), v), T.Next(Me.Exp.eval(at, 0, Gt.Lane.vars(vs, more), v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{Gt.Lane.vars(vs, more), cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), exp(at, vs, more, v, j, p), both(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, Gt.Lane.vars(vs, more), v), T.Next(Me.Exp.eval(at, 0, vs, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), T.Next(Me.Exp.eval(at, 0, Gt.Lane.vars(vs, more), v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{Gt.Lane.vars(vs, more), cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), exp(e, vs, more, v, x, p2), next(Me.Exp.eval(at, 0, vs, v), Me.Exp.eval(at, 0, Gt.Lane.vars(vs, more), v), j, +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{Gt.Lane.vars(vs, more), cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, p, Gt.wide.exp(at, vs, more, v, j, p), Equal.cong(Ts(), Ts(), q => Con{T.Touch{True{}, b, j}, q}, T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), T.Next(Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{Gt.Lane.vars(vs, more), cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), next(Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{Gt.Lane.vars(vs, more), cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), p2, Gt.wide.exp(e, vs, more, v, x, p2), after(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{Gt.Lane.vars(vs, more), cs}, Me.Write(v, b, j, x)), Me.St{vs, y}, Me.St{Gt.Lane.vars(vs, more), y}, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), put.end(Me.Write(v, b, j, x), vs, y, p3), put.end(Me.Write(v, b, j, x), Gt.Lane.vars(vs, more), y, p3), code(d, k, i, vs, more, y, zs, ws, u, ok, full, r3))))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      X.given(U32, Me.St, {T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(t, 0, vs, v), x => Me.St.then(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +x => +p => r =>
        C.ran({T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +y => +p2 => r2 =>
          both(T.Exp.touches(t, 0, vs, v), T.Exp.touches(t, 0, Gt.Lane.vars(vs, more), v), T.Next(Me.Exp.eval(t, 0, vs, v), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), T.Next(Me.Exp.eval(t, 0, Gt.Lane.vars(vs, more), v), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, Gt.Lane.vars(vs, more), v), T.Code.touches(b, 0, k, i, Gt.Lane.vars(vs, more), v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, Gt.Lane.vars(vs, more), v), Me.Code.run(b, 0, k, i, Gt.Lane.vars(vs, more), v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), exp(t, vs, more, v, x, p), next(Me.Exp.eval(t, 0, vs, v), Me.Exp.eval(t, 0, Gt.Lane.vars(vs, more), v), x, +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, Gt.Lane.vars(vs, more), v), T.Code.touches(b, 0, k, i, Gt.Lane.vars(vs, more), v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, Gt.Lane.vars(vs, more), v), Me.Code.run(b, 0, k, i, Gt.Lane.vars(vs, more), v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), p, Gt.wide.exp(t, vs, more, v, x, p), both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, Gt.Lane.vars(vs, more), v), T.Code.touches(b, 0, k, i, Gt.Lane.vars(vs, more), v)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), T.After(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, Gt.Lane.vars(vs, more), v), Me.Code.run(b, 0, k, i, Gt.Lane.vars(vs, more), v)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), pick(U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v), Me.St{us, y}, T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v), T.Code.touches(a, 0, k, i, Gt.Lane.vars(vs, more), v), T.Code.touches(b, 0, k, i, Gt.Lane.vars(vs, more), v), p2, g => code(a, k, i, vs, more, v, zs, us, y, K.and.l(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(b, zs) && Gt.Code.sets_in(d, zs), ok), full, g), g => code(b, k, i, vs, more, v, zs, us, y, K.and.l(Gt.Code.sets_in(b, zs), Gt.Code.sets_in(d, zs), K.and.r(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(b, zs) && Gt.Code.sets_in(d, zs), ok)), full, g)), after(Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, Gt.Lane.vars(vs, more), v), Me.Code.run(b, 0, k, i, Gt.Lane.vars(vs, more), v)), Me.St{us, y}, Me.St{Gt.Lane.vars(us, more), y}, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), p2, ran(zs, more, us, y, Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, Gt.Lane.vars(vs, more), v), Me.Code.run(b, 0, k, i, Gt.Lane.vars(vs, more), v)), ifs(a, b, k, i, vs, more, v, zs, us, y, x, K.and.l(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(b, zs) && Gt.Code.sets_in(d, zs), ok), K.and.l(Gt.Code.sets_in(b, zs), Gt.Code.sets_in(d, zs), K.and.r(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(b, zs) && Gt.Code.sets_in(d, zs), ok)), full, p2)), code(d, k, i, us, more, y, zs, ws, u, K.and.r(Gt.Code.sets_in(b, zs), Gt.Code.sets_in(d, zs), K.and.r(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(b, zs) && Gt.Code.sets_in(d, zs), ok)), has(zs, more, us, y, Bool.pick(R.End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, Gt.Lane.vars(vs, more), v), Me.Code.run(b, 0, k, i, Gt.Lane.vars(vs, more), v)), ifs(a, b, k, i, vs, more, v, zs, us, y, x, K.and.l(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(b, zs) && Gt.Code.sets_in(d, zs), ok), K.and.l(Gt.Code.sets_in(b, zs), Gt.Code.sets_in(d, zs), K.and.r(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(b, zs) && Gt.Code.sets_in(d, zs), ok)), full, p2)), r2)))))))
    case Sh.Code.switch{+e, +a, +d}:
      X.given(U32, Me.St, {T.Code.touches(Sh.Code.switch{e, a, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.switch{e, a, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Exp.eval(e, 0, vs, v), x => Me.St.then(Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs)), Me.St{ws, u}, run, +x => +p => r =>
        C.ran({T.Code.touches(Sh.Code.switch{e, a, d}, 0, k, i, vs, v) == T.Code.touches(Sh.Code.switch{e, a, d}, 0, k, i, Gt.Lane.vars(vs, more), v) : T.Touches()}, Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(d, 0, k, i, us, cs), Me.St{ws, u}, r, +us => +y => +p2 => r2 =>
          both(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, Gt.Lane.vars(vs, more), v), T.Next(Me.Exp.eval(e, 0, vs, v), +x => T.Both(T.Code.touches(a, 0, x, 0, vs, v), T.After(Me.Code.run(a, 0, x, 0, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), T.Next(Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), +x => T.Both(T.Code.touches(a, 0, x, 0, Gt.Lane.vars(vs, more), v), T.After(Me.Code.run(a, 0, x, 0, Gt.Lane.vars(vs, more), v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), exp(e, vs, more, v, x, p), next(Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, Gt.Lane.vars(vs, more), v), x, +x => T.Both(T.Code.touches(a, 0, x, 0, vs, v), T.After(Me.Code.run(a, 0, x, 0, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), +x => T.Both(T.Code.touches(a, 0, x, 0, Gt.Lane.vars(vs, more), v), T.After(Me.Code.run(a, 0, x, 0, Gt.Lane.vars(vs, more), v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), p, Gt.wide.exp(e, vs, more, v, x, p), both(T.Code.touches(a, 0, x, 0, vs, v), T.Code.touches(a, 0, x, 0, Gt.Lane.vars(vs, more), v), T.After(Me.Code.run(a, 0, x, 0, vs, v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), T.After(Me.Code.run(a, 0, x, 0, Gt.Lane.vars(vs, more), v), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), code(a, x, 0, vs, more, v, zs, us, y, K.and.l(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(d, zs), ok), full, p2), after(Me.Code.run(a, 0, x, 0, vs, v), Me.Code.run(a, 0, x, 0, Gt.Lane.vars(vs, more), v), Me.St{us, y}, Me.St{Gt.Lane.vars(us, more), y}, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), p2, ran(zs, more, us, y, Me.Code.run(a, 0, x, 0, Gt.Lane.vars(vs, more), v), Gt.wide(a, x, 0, vs, more, v, zs, us, y, K.and.l(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(d, zs), ok), full, p2)), code(d, k, i, us, more, y, zs, ws, u, K.and.r(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(d, zs), ok), has(zs, more, us, y, Me.Code.run(a, 0, x, 0, Gt.Lane.vars(vs, more), v), Gt.wide(a, x, 0, vs, more, v, zs, us, y, K.and.l(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(d, zs), ok), full, p2)), r2)))))))
    case Sh.Code.case{+a, +d}:
      pick(U32.is_eq(i, k), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(d, 0, k, U32.inc(i), vs, v), Me.St{ws, u}, T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(d, 0, k, U32.inc(i), vs, v), T.Code.touches(a, 0, k, i, Gt.Lane.vars(vs, more), v), T.Code.touches(d, 0, k, U32.inc(i), Gt.Lane.vars(vs, more), v), run,
        g => code(a, k, i, vs, more, v, zs, ws, u, K.and.l(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(d, zs), ok), full, g), g => code(d, k, U32.inc(i), vs, more, v, zs, ws, u, K.and.r(Gt.Code.sets_in(a, zs), Gt.Code.sets_in(d, zs), ok), full, g))
