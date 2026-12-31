# What a code means on buffers that are related to others
# ======================================================
#
# As the law `code` of together_same.bend, for any relation Rel of two memories. ts: the words that the code may touch. A read of one of them gives the same on both sides, and after a write of one of them on both sides the
# relation still holds: then the code ends with the same variables, and with related memories.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./together_writes.bend as Wr
import ./together_marks.bend as Ma
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_code.bend as Ct
import ./together_same.bend as Sm

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}


def exp(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, ~reads: @+q: P -> @+ts: T.Touches() -> @+b: U32 -> @+i: U32 -> @+m: Mm.Buffers -> @+u: Mm.Buffers -> @+a: Rel(q)(ts)(m)(u) -> St.In(T.Touch{False{}, b, i}, ts) -> {Me.Read(m, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}, +pp: P, e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, +tc: Xt.Subs(T.Exp.touches(e, n, vs, m), ts), +a: Rel(pp)(ts)(m)(u)) ->
  {Me.Exp.eval(e, n, vs, u) == Some{x} : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{+k}:
      h
    case Sh.Exp.var{+i}:
      h
    case Sh.Exp.lane{}:
      h
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(i, n, vs, m), v => Me.Read(m, b, v), x, h,
        v => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(i, n, vs, u), Some{v}, exp(~P, ~Rel, ~reads, pp, i, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, tc), a)) :
          {Maybe.bind(&2, U32, U32, _, j => Me.Read(u, b, j)) == Some{x} : Maybe<&2, U32>};
          Equal.trans(Maybe<&2, U32>, Me.Read(u, b, v), Me.Read(m, b, v), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(m, b, v), Me.Read(u, b, v), reads(pp)(ts)(b)(v)(m)(u)(a)(K.p2.fst(St.In(T.Touch{False{}, b, v}, ts), Unit, Xt.subs.next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], v, ts,
              Xt.subs.r(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, tc), p)))), q)))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g)), x, h,
        v => p => q => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g), x, q,
          g => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(~P, ~Rel, ~reads, pp, y, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tc), a)) :
            {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), d => Me.Bin.eval(o, c, d))) == Some{x} : Maybe<&2, U32>};
            (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(z, n, vs, u), Some{g}, exp(~P, ~Rel, ~reads, pp, z, n, vs, ts, m, u, g, p2, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tc), a)) :
              {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, v, d)) == Some{x} : Maybe<&2, U32>}; q2))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.ones{y}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), v => Some{Me.Ones(v)}, x, h,
        v => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(~P, ~Rel, ~reads, pp, y, n, vs, ts, m, u, v, p, tc, a)) : {Maybe.bind(&2, U32, U32, _, c => Some{Me.Ones(c)}) == Some{x} : Maybe<&2, U32>}; q))
    case Sh.Exp.pick{+c, +y, +z}:
      +tr = Xt.subs.r(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m)), ts, tc)
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(c, n, vs, m),
        +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)})), x, h,
        v => p => q => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}), x, q,
          g => p2 => q2 => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}, x, q2,
            s => p3 => q3 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, n, vs, u), Some{v}, exp(~P, ~Rel, ~reads, pp, c, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m)), ts, tc), a)) :
              {Maybe.bind(&2, U32, U32, _, +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, u), +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), k => Some{Me.Pick(i, j, k)}))) == Some{x} : Maybe<&2, U32>};
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{g}, exp(~P, ~Rel, ~reads, pp, y, n, vs, ts, m, u, g, p2, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tr), a)) :
                {Maybe.bind(&2, U32, U32, _, +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), k => Some{Me.Pick(v, j, k)})) == Some{x} : Maybe<&2, U32>};
                (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(z, n, vs, u), Some{s}, exp(~P, ~Rel, ~reads, pp, z, n, vs, ts, m, u, s, p3, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tr), a)) :
                  {Maybe.bind(&2, U32, U32, _, k => Some{Me.Pick(v, g, k)}) == Some{x} : Maybe<&2, U32>}; q3))))))

def Res(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, +pp: P, +ts: T.Touches(), r: Maybe<&2, Me.St>, +s: Me.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, +u2 => K.P2({r == Some{Me.St{C.St.vs(s), u2}} : Maybe<&2, Me.St>}, Rel(pp)(ts)(C.St.bs(s))(u2))>

def then(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, +pp: P, +ts: T.Touches(), -r: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, +p: Me.St, +s: Me.St, h: Res(~P, ~Rel, pp, ts, r, p),
  k: @+u2: Mm.Buffers -> @+a: Rel(pp)(ts)(C.St.bs(p))(u2) -> Res(~P, ~Rel, pp, ts, f(C.St.vs(p))(u2), s)) -> Res(~P, ~Rel, pp, ts, Me.St.then(r, f), s):
  match h:
    case (+u2, (+e, +a)):
      %Equal.sym(Maybe<&2, Me.St>, r, Some{Me.St{C.St.vs(p), u2}}, e) : Res(~P, ~Rel, pp, ts, Me.St.then(_, f), s)
      k(u2)(a)

def branch(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, +pp: P, b: Bool, +ts: T.Touches(), -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -A2: Maybe<&2, Me.St>, -B2: Maybe<&2, Me.St>, -TA: T.Touches(), -TB: T.Touches(), +s: Me.St,
  h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, g: Xt.Subs(Bool.pick(T.Touches(), b, TA, TB), ts),
  x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TA, ts) -> Res(~P, ~Rel, pp, ts, A2, s), y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TB, ts) -> Res(~P, ~Rel, pp, ts, B2, s)) ->
  Res(~P, ~Rel, pp, ts, Bool.pick(Maybe<&2, Me.St>, b, A2, B2), s):
  match b:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

def put.go(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, +pp: P, +ts: T.Touches(), +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, -f: Mm.Buffers -> Maybe<&2, Me.St>, +s: Me.St, h: Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, b, j, x) == Some{z2} : Maybe<&2, Mm.Buffers>}, Rel(pp)(ts)(z)(z2))>,
  k: @+u2: Mm.Buffers -> @+a: Rel(pp)(ts)(z)(u2) -> Res(~P, ~Rel, pp, ts, f(u2), s)) -> Res(~P, ~Rel, pp, ts, Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), f), s):
  (+u2, h1) = h
  (+e, +w) = h1
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(u, b, j, x), Some{u2}, e) : Res(~P, ~Rel, pp, ts, Maybe.bind(&2, Mm.Buffers, Me.St, _, f), s)
  k(u2)(w)

def put(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, ~writes: @+q: P -> @+ts: T.Touches() -> @+b: U32 -> @+i: U32 -> @+x: U32 -> @+m: Mm.Buffers -> @+u: Mm.Buffers -> @+z: Mm.Buffers -> @+a: Rel(q)(ts)(m)(u) -> St.In(T.Touch{True{}, b, i}, ts) -> {Me.Write(m, b, i, x) == Some{z} : Maybe<&2, Mm.Buffers>} -> Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, b, i, x) == Some{z2} : Maybe<&2, Mm.Buffers>}, Rel(q)(ts)(z)(z2))>, +pp: P, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, -f: Mm.Buffers -> Maybe<&2, Me.St>, +s: Me.St, +p: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  +a: Rel(pp)(ts)(m)(u), +g: St.In(T.Touch{True{}, b, j}, ts), k: @+u2: Mm.Buffers -> @+a: Rel(pp)(ts)(z)(u2) -> Res(~P, ~Rel, pp, ts, f(u2), s)) -> Res(~P, ~Rel, pp, ts, Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), f), s):
  put.go(~P, ~Rel, pp, ts, u, b, j, x, z, f, s, writes(pp)(ts)(b)(j)(x)(m)(u)(z)(a)(g)(p), k)

def ended(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, +pp: P, +ts: T.Touches(), +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}, +a: Rel(pp)(ts)(m)(u)) -> Res(~P, ~Rel, pp, ts, Some{Me.St{vs, u}}, s):
  %Tp.some.inj(Me.St, Me.St{vs, m}, s, h) : Res(~P, ~Rel, pp, ts, Some{Me.St{vs, u}}, _)
  (u, ({==}, a))

def code(~P: Data, ~Rel: P -> T.Touches() -> Mm.Buffers -> Mm.Buffers -> Data, ~reads: @+q: P -> @+ts: T.Touches() -> @+b: U32 -> @+i: U32 -> @+m: Mm.Buffers -> @+u: Mm.Buffers -> @+a: Rel(q)(ts)(m)(u) -> St.In(T.Touch{False{}, b, i}, ts) -> {Me.Read(m, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}, ~writes: @+q: P -> @+ts: T.Touches() -> @+b: U32 -> @+i: U32 -> @+x: U32 -> @+m: Mm.Buffers -> @+u: Mm.Buffers -> @+z: Mm.Buffers -> @+a: Rel(q)(ts)(m)(u) -> St.In(T.Touch{True{}, b, i}, ts) -> {Me.Write(m, b, i, x) == Some{z} : Maybe<&2, Mm.Buffers>} -> Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, b, i, x) == Some{z2} : Maybe<&2, Mm.Buffers>}, Rel(q)(ts)(z)(z2))>, +pp: P, c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts), +a: Rel(pp)(ts)(m)(u)) -> Res(~P, ~Rel, pp, ts, Me.Code.run(c, n, k, i, vs, u), s):
  match c:
    case Sh.Code.end{}:
      ended(~P, ~Rel, pp, ts, vs, m, u, s, h, a)
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.set{v, e, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        x => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(~P, ~Rel, ~reads, pp, e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), a)) :
          Res(~P, ~Rel, pp, ts, Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, y), u)), s);
          code(~P, ~Rel, ~reads, ~writes, pp, d, n, k, i, Me.With(U32, vs, v, 0, x), ts, m, u, s, q, Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), p), a)))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        v => p => q => X.given(U32, Me.St, Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            z => p3 => q3 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(~P, ~Rel, ~reads, pp, y, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc), a)) :
              Res(~P, ~Rel, pp, ts, Maybe.bind(&2, U32, Me.St, _, +w => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, u), o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, w, o), cs => Me.Code.run(d, n, k, i, vs, cs)))), s);
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(~P, ~Rel, ~reads, pp, e, n, vs, ts, m, u, x, p2, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), a)) :
                Res(~P, ~Rel, pp, ts, Maybe.bind(&2, U32, Me.St, _, o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, v, o), cs => Me.Code.run(d, n, k, i, vs, cs))), s);
                put(~P, ~Rel, ~writes, pp, ts, m, u, b, v, x, z, cs => Me.Code.run(d, n, k, i, vs, cs), s, p3, a,
                  K.p2.fst(St.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), p)),
                  u2 => a2 => code(~P, ~Rel, ~reads, ~writes, pp, d, n, k, i, vs, ts, z, u2, s, q3, Ct.subs.write(Me.Write(m, b, v, x), vs, ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), z, ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), x, ts, K.p2.snd(St.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), p)), p2), p3), a2)))))))
    case Sh.Code.if{+e, +a1, +b, +d}:
      X.given(U32, Me.St, Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        x => p => q => C.ran(Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u), s), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          ws => cs => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(~P, ~Rel, ~reads, pp, e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), a)) :
            Res(~P, ~Rel, pp, ts, Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs))), s);
            then(~P, ~Rel, pp, ts, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), Me.St{ws, cs}, s,
              branch(~P, ~Rel, pp, U32.is_ne(x, 0), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), Me.St{ws, cs}, p2,
                Xt.subs.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)),
                p3 => tg => code(~P, ~Rel, ~reads, ~writes, pp, a1, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a), p3 => tg => code(~P, ~Rel, ~reads, ~writes, pp, b, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a)),
              u2 => a2 => code(~P, ~Rel, ~reads, ~writes, pp, d, n, k, i, ws, ts, cs, u2, s, q2, Ct.subs.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), ws, cs, ts, Xt.subs.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), p2), a2)))))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.switch{e, cs, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), s, h,
        x => p => q => C.ran(Res(~P, ~Rel, pp, ts, Me.Code.run(Sh.Code.switch{e, cs, d}, n, k, i, vs, u), s), Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds), s, q,
          ws => ds => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(~P, ~Rel, ~reads, pp, e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), a)) :
            Res(~P, ~Rel, pp, ts, Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Me.Code.run(cs, n, y, 0, vs, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds))), s);
            then(~P, ~Rel, pp, ts, Me.Code.run(cs, n, x, 0, vs, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds), Me.St{ws, ds}, s,
              code(~P, ~Rel, ~reads, ~writes, pp, cs, n, x, 0, vs, ts, m, u, Me.St{ws, ds}, p2, Xt.subs.l(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), a),
              u2 => a2 => code(~P, ~Rel, ~reads, ~writes, pp, d, n, k, i, ws, ts, ds, u2, s, q2, Ct.subs.after(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), ws, ds, ts, Xt.subs.r(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), p2), a2)))))
    case Sh.Code.case{+a1, +cs}:
      branch(~P, ~Rel, pp, U32.is_eq(i, k), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(cs, n, k, U32.inc(i), vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(cs, n, k, U32.inc(i), vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(cs, n, k, U32.inc(i), vs, m), s, h, tc,
        p => tg => code(~P, ~Rel, ~reads, ~writes, pp, a1, n, k, i, vs, ts, m, u, s, p, tg, a), p => tg => code(~P, ~Rel, ~reads, ~writes, pp, cs, n, k, U32.inc(i), vs, ts, m, u, s, p, tg, a))


# A use: the words of ts are the same (the law of together_same.bend)
# -------------------------------------------------------------------

def Same(p: Unit, ts: T.Touches(), m: Mm.Buffers, u: Mm.Buffers) -> Data:
  Sm.Agree(ts, m, u)

def same.reads(+q: Unit, +ts: T.Touches(), +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, +a: Same(q, ts, m, u), g: St.In(T.Touch{False{}, b, i}, ts)) -> {Me.Read(m, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}:
  Sm.agree.at(ts, False{}, b, i, m, u, a, g)

def same.put(+ts: T.Touches(), +b: U32, +i: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a: Sm.Agree(ts, m, u), +w: Sm.Wrote(m, b, i, x, z), h: Sm.Writes(u, b, i, x)) -> Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, b, i, x) == Some{z2} : Maybe<&2, Mm.Buffers>}, Sm.Agree(ts, z, z2))>:
  (+z2, h1) = h
  (e, +w2) = h1
  (z2, (e, Sm.agree.write(ts, m, u, b, i, x, z, z2, a, w, w2)))

def same.writes(+q: Unit, +ts: T.Touches(), +b: U32, +i: U32, +x: U32, +m: Mm.Buffers, +u: Mm.Buffers, +z: Mm.Buffers, +a: Same(q, ts, m, u), g: St.In(T.Touch{True{}, b, i}, ts), +p: {Me.Write(m, b, i, x) == Some{z} : Maybe<&2, Mm.Buffers>}) ->
  Sigma<&2, &2, Mm.Buffers, z2 => K.P2({Me.Write(u, b, i, x) == Some{z2} : Maybe<&2, Mm.Buffers>}, Same(q, ts, z, z2))>:
  +w = Sm.wrote(Mm.Buffers.at(m, b), m, b, i, x, z, {==}, p)
  same.put(ts, b, i, x, m, u, z, a, K.p2.fst(Sm.Wrote(m, b, i, x, z), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, i))), w),
    Sm.writes(Mm.Buffers.at(u, b), u, b, i, x, {==}, Sm.some.yes(Me.Read(m, b, i), Me.Read(u, b, i), Sm.agree.at(ts, True{}, b, i, m, u, a, g), K.p2.snd(Sm.Wrote(m, b, i, x, z), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, i))), w))))

def same(+c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts), +a: Sm.Agree(ts, m, u)) -> Res(~Unit, ~Same, Unit{}, ts, Me.Code.run(c, n, k, i, vs, u), s):
  code(~Unit, ~Same, ~same.reads, ~same.writes, Unit{}, c, n, k, i, vs, ts, m, u, s, h, tc, a)
