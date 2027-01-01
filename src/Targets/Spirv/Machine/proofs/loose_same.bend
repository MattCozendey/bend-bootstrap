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
import ./together_shader.bend as Ss

import ./together_same.bend as Sm

# What code means on buffers that differ where it only writes
# ===========================================================
#
# As ./together_same.bend: the buffers u have the same words as m wherever the code reads one. Where it only writes, they need not be the same, but the word is there. Places outside m do not count. LAW code: the same end, and the words that it reads are the same there.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Alt(A: Data, B: Data) -> Data:
  Either<&2, &2, A, B>

def Two(w: Bool, +r: Maybe<&2, U32>, +q: Maybe<&2, U32>) -> Data:
  match w:
    case False{}:
      Alt({r == None{} : Maybe<&2, U32>}, {r == q : Maybe<&2, U32>})
    case True{}:
      Yes(Bool.not(Maybe.is_some(&2, U32, r)) || Maybe.is_some(&2, U32, q))

def One(+w: Bool, +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Two(w, Me.Read(m, b, i), Me.Read(u, b, i))

def some.in(a: Bool, b: Bool, h: Yes(Bool.not(a) || b), g: Yes(a)) -> Yes(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(Yes(b), g)

def word.is(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +i: U32, +x: U32, h: One(False{}, b, i, m, u), +q: {Me.Read(m, b, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(u, b, i) == Some{x} : Maybe<&2, U32>}:
  match h:
    case Inl{e}:
      K.none.some(U32, {Me.Read(u, b, i) == Some{x} : Maybe<&2, U32>}, x, Equal.trans(Maybe<&2, U32>, None{}, Me.Read(m, b, i), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(m, b, i), None{}, e), q))
    case Inr{e}:
      Equal.trans(Maybe<&2, U32>, Me.Read(u, b, i), Me.Read(m, b, i), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(m, b, i), Me.Read(u, b, i), e), q)

def Agree(ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{+w, +b, +i}, rest}:
      K.P2(One(w, b, i, m, u), Agree(rest, m, u))

def Way(t: T.Touch) -> Bool:
  match t:
    case T.Touch{w, _, _}:
      w

def agree.at(ts: T.Touches(), +w: Bool, +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, h: Agree(ts, m, u), g: St.In(T.Touch{w, b, i}, ts)) -> One(w, b, i, m, u):
  match ts h g:
    case Nil{} _ z:
      Empty.absurd(One(w, b, i, m, u), z)
    case Con{T.Touch{+v, +c, +j}, rest} Tuple{a, _} Inl{+e}:
      %Equal.sym(Bool, w, v, Equal.cong(T.Touch, Bool, t => Way(t), T.Touch{w, b, i}, T.Touch{v, c, j}, e)) : One(_, b, i, m, u)
      %Equal.sym(U32, b, c, Equal.cong(T.Touch, U32, t => Sm.Buf(t), T.Touch{w, b, i}, T.Touch{v, c, j}, e)) : One(v, _, i, m, u)
      %Equal.sym(U32, i, j, Equal.cong(T.Touch, U32, t => Sm.Place(t), T.Touch{w, b, i}, T.Touch{v, c, j}, e)) : One(v, c, _, m, u)
      a
    case Con{T.Touch{+v, +c, +j}, rest} Tuple{_, r} Inr{z}:
      agree.at(rest, w, b, i, m, u, r, z)

def New(a: Bool, +r: Maybe<&2, U32>, +x: U32) -> Maybe<&2, U32>:
  Bool.pick(Maybe<&2, U32>, a, Maybe.map(&2, U32, U32, _ => x, r), r)

def new.some(a: Bool, r: Maybe<&2, U32>, q: Maybe<&2, U32>, +x: U32, h: Yes(Bool.not(Maybe.is_some(&2, U32, r)) || Maybe.is_some(&2, U32, q))) -> Yes(Bool.not(Maybe.is_some(&2, U32, New(a, r, x))) || Maybe.is_some(&2, U32, New(a, q, x))):
  match a r q h:
    case True{} None{} _ _:
      {==}
    case True{} Some{_} Some{_} _:
      {==}
    case True{} Some{_} None{} h0:
      h0
    case False{} _ _ h0:
      h0

def new.none(a: Bool, +x: U32) -> {New(a, None{}, x) == None{} : Maybe<&2, U32>}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def new.same(a: Bool, +r: Maybe<&2, U32>, +q: Maybe<&2, U32>, +x: U32, h: Alt({r == None{} : Maybe<&2, U32>}, {r == q : Maybe<&2, U32>})) -> Alt({New(a, r, x) == None{} : Maybe<&2, U32>}, {New(a, r, x) == New(a, q, x) : Maybe<&2, U32>}):
  match h:
    case Inl{e}:
      Inl{(%Equal.sym(Maybe<&2, U32>, r, None{}, e) : {New(a, _, x) == None{} : Maybe<&2, U32>}; new.none(a, x))}
    case Inr{e}:
      Inr{Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => New(a, z, x), r, q, e)}

def one.new(w: Bool, +a: Bool, +r: Maybe<&2, U32>, +q: Maybe<&2, U32>, +x: U32, h: Two(w, r, q)) -> Two(w, New(a, r, x), New(a, q, x)):
  match w:
    case False{}:
      new.same(a, r, q, x, h)
    case True{}:
      new.some(a, r, q, x, h)

def one.write(w: Bool, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +m2: Mm.Buffers, +u2: Mm.Buffers, +c: U32, +i: U32, h: One(w, c, i, m, u), +p: Sm.Wrote(m, b, j, x, m2), +q: Sm.Wrote(u, b, j, x, u2)) -> One(w, c, i, m2, u2):
  %Equal.sym(Maybe<&2, U32>, Me.Read(m2, c, i), Ma.New(Wr.Ev.write{b, j, Me.Word.of(x)}, c, i, Me.Read(m, c, i)), Sm.wrote.new(m, b, j, x, m2, p, c, i)) : Two(w, _, Me.Read(u2, c, i))
  %Equal.sym(Maybe<&2, U32>, Me.Read(u2, c, i), Ma.New(Wr.Ev.write{b, j, Me.Word.of(x)}, c, i, Me.Read(u, c, i)), Sm.wrote.new(u, b, j, x, u2, q, c, i)) : Two(w, Ma.New(Wr.Ev.write{b, j, Me.Word.of(x)}, c, i, Me.Read(m, c, i)), _)
  one.new(w, Ma.Same(c, i, b, j), Me.Read(m, c, i), Me.Read(u, c, i), U32{Me.Word.of(x)}, h)

def agree.write(ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +m2: Mm.Buffers, +u2: Mm.Buffers, h: Agree(ts, m, u), +p: Sm.Wrote(m, b, j, x, m2), +q: Sm.Wrote(u, b, j, x, u2)) -> Agree(ts, m2, u2):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +c, +i}, rest} Tuple{a, r}:
      (one.write(w, m, u, b, j, x, m2, u2, c, i, a, p, q), agree.write(rest, m, u, b, j, x, m2, u2, r, p, q))

def exp(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, +tc: Xt.Subs(T.Exp.touches(e, n, vs, m), ts), +a: Agree(ts, m, u)) ->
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
        v => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(i, n, vs, u), Some{v}, exp(i, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, tc), a)) :
          {Maybe.bind(&2, U32, U32, _, j => Me.Read(u, b, j)) == Some{x} : Maybe<&2, U32>};
          word.is(m, u, b, v, x, agree.at(ts, False{}, b, v, m, u, a,
            K.p2.fst(St.In(T.Touch{False{}, b, v}, ts), Unit, Xt.subs.next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], v, ts,
              Xt.subs.r(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, tc), p))), q)))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g)), x, h,
        v => p => q => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g), x, q,
          g => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(y, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tc), a)) :
            {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), d => Me.Bin.eval(o, c, d))) == Some{x} : Maybe<&2, U32>};
            (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(z, n, vs, u), Some{g}, exp(z, n, vs, ts, m, u, g, p2, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tc), a)) :
              {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, v, d)) == Some{x} : Maybe<&2, U32>}; q2))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.ones{y}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), v => Some{Me.Ones(v)}, x, h,
        v => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(y, n, vs, ts, m, u, v, p, tc, a)) : {Maybe.bind(&2, U32, U32, _, c => Some{Me.Ones(c)}) == Some{x} : Maybe<&2, U32>}; q))
    case Sh.Exp.pick{+c, +y, +z}:
      +tr = Xt.subs.r(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m)), ts, tc)
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(c, n, vs, m),
        +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)})), x, h,
        v => p => q => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}), x, q,
          g => p2 => q2 => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}, x, q2,
            s => p3 => q3 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, n, vs, u), Some{v}, exp(c, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m)), ts, tc), a)) :
              {Maybe.bind(&2, U32, U32, _, +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, u), +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), k => Some{Me.Pick(i, j, k)}))) == Some{x} : Maybe<&2, U32>};
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{g}, exp(y, n, vs, ts, m, u, g, p2, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tr), a)) :
                {Maybe.bind(&2, U32, U32, _, +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), k => Some{Me.Pick(v, j, k)})) == Some{x} : Maybe<&2, U32>};
                (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(z, n, vs, u), Some{s}, exp(z, n, vs, ts, m, u, s, p3, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tr), a)) :
                  {Maybe.bind(&2, U32, U32, _, k => Some{Me.Pick(v, g, k)}) == Some{x} : Maybe<&2, U32>}; q3))))))

def Res(+ts: T.Touches(), r: Maybe<&2, Me.St>, +s: Me.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, +u2 => K.P2({r == Some{Me.St{C.St.vs(s), u2}} : Maybe<&2, Me.St>}, Agree(ts, C.St.bs(s), u2))>

def then(+ts: T.Touches(), -r: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, +p: Me.St, +s: Me.St, h: Res(ts, r, p),
  k: @+u2: Mm.Buffers -> @+a: Agree(ts, C.St.bs(p), u2) -> Res(ts, f(C.St.vs(p))(u2), s)) -> Res(ts, Me.St.then(r, f), s):
  match h:
    case (+u2, (+e, +a)):
      %Equal.sym(Maybe<&2, Me.St>, r, Some{Me.St{C.St.vs(p), u2}}, e) : Res(ts, Me.St.then(_, f), s)
      k(u2)(a)

def branch(b: Bool, +ts: T.Touches(), -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -A2: Maybe<&2, Me.St>, -B2: Maybe<&2, Me.St>, -TA: T.Touches(), -TB: T.Touches(), +s: Me.St,
  h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, g: Xt.Subs(Bool.pick(T.Touches(), b, TA, TB), ts),
  x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TA, ts) -> Res(ts, A2, s), y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TB, ts) -> Res(ts, B2, s)) ->
  Res(ts, Bool.pick(Maybe<&2, Me.St>, b, A2, B2), s):
  match b:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

def put.go(+ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, -f: Mm.Buffers -> Maybe<&2, Me.St>, +s: Me.St, +w: Sm.Wrote(m, b, j, x, z), +a: Agree(ts, m, u),
  v: Sm.Writes(u, b, j, x), k: @+u2: Mm.Buffers -> @+a: Agree(ts, z, u2) -> Res(ts, f(u2), s)) -> Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), f), s):
  match v:
    case (+u2, (e, +w2)):
      %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(u, b, j, x), Some{u2}, e) : Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, _, f), s)
      k(u2)(agree.write(ts, m, u, b, j, x, z, u2, a, w, w2))

def put(+ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, -f: Mm.Buffers -> Maybe<&2, Me.St>, +s: Me.St, +p: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  +a: Agree(ts, m, u), +g: St.In(T.Touch{True{}, b, j}, ts), k: @+u2: Mm.Buffers -> @+a: Agree(ts, z, u2) -> Res(ts, f(u2), s)) -> Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), f), s):
  +w = Sm.wrote(Mm.Buffers.at(m, b), m, b, j, x, z, {==}, p)
  put.go(ts, m, u, b, j, x, z, f, s, K.p2.fst(Sm.Wrote(m, b, j, x, z), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j))), w), a,
    Sm.writes(Mm.Buffers.at(u, b), u, b, j, x, {==}, some.in(Maybe.is_some(&2, U32, Me.Read(m, b, j)), Maybe.is_some(&2, U32, Me.Read(u, b, j)), agree.at(ts, True{}, b, j, m, u, a, g), K.p2.snd(Sm.Wrote(m, b, j, x, z), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j))), w))), k)

def ended(+ts: T.Touches(), +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}, +a: Agree(ts, m, u)) -> Res(ts, Some{Me.St{vs, u}}, s):
  %Tp.some.inj(Me.St, Me.St{vs, m}, s, h) : Res(ts, Some{Me.St{vs, u}}, _)
  (u, ({==}, a))

def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts), +a: Agree(ts, m, u)) -> Res(ts, Me.Code.run(c, n, k, i, vs, u), s):
  match c:
    case Sh.Code.end{}:
      ended(ts, vs, m, u, s, h, a)
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.set{v, e, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        x => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), a)) :
          Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, y), u)), s);
          code(d, n, k, i, Me.With(U32, vs, v, 0, x), ts, m, u, s, q, Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), p), a)))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        v => p => q => X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Res(ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            z => p3 => q3 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(y, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc), a)) :
              Res(ts, Maybe.bind(&2, U32, Me.St, _, +w => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, u), o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, w, o), cs => Me.Code.run(d, n, k, i, vs, cs)))), s);
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p2, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), a)) :
                Res(ts, Maybe.bind(&2, U32, Me.St, _, o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, v, o), cs => Me.Code.run(d, n, k, i, vs, cs))), s);
                put(ts, m, u, b, v, x, z, cs => Me.Code.run(d, n, k, i, vs, cs), s, p3, a,
                  K.p2.fst(St.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), p)),
                  u2 => a2 => code(d, n, k, i, vs, ts, z, u2, s, q3, Ct.subs.write(Me.Write(m, b, v, x), vs, ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), z, ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), x, ts, K.p2.snd(St.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), p)), p2), p3), a2)))))))
    case Sh.Code.if{+e, +a1, +b, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        x => p => q => C.ran(Res(ts, Me.Code.run(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u), s), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          ws => cs => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), a)) :
            Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs))), s);
            then(ts, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), Me.St{ws, cs}, s,
              branch(U32.is_ne(x, 0), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), Me.St{ws, cs}, p2,
                Xt.subs.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)),
                p3 => tg => code(a1, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a), p3 => tg => code(b, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a)),
              u2 => a2 => code(d, n, k, i, ws, ts, cs, u2, s, q2, Ct.subs.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), ws, cs, ts, Xt.subs.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), p2), a2)))))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.switch{e, cs, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), s, h,
        x => p => q => C.ran(Res(ts, Me.Code.run(Sh.Code.switch{e, cs, d}, n, k, i, vs, u), s), Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds), s, q,
          ws => ds => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), a)) :
            Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Me.Code.run(cs, n, y, 0, vs, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds))), s);
            then(ts, Me.Code.run(cs, n, x, 0, vs, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds), Me.St{ws, ds}, s,
              code(cs, n, x, 0, vs, ts, m, u, Me.St{ws, ds}, p2, Xt.subs.l(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), a),
              u2 => a2 => code(d, n, k, i, ws, ts, ds, u2, s, q2, Ct.subs.after(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), ws, ds, ts, Xt.subs.r(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), p2), a2)))))
    case Sh.Code.case{+a1, +cs}:
      branch(U32.is_eq(i, k), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(cs, n, k, U32.inc(i), vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(cs, n, k, U32.inc(i), vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(cs, n, k, U32.inc(i), vs, m), s, h, tc,
        p => tg => code(a1, n, k, i, vs, ts, m, u, s, p, tg, a), p => tg => code(cs, n, k, U32.inc(i), vs, ts, m, u, s, p, tg, a))
