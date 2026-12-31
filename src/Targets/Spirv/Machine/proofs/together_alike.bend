import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_code.bend as Ct
import ./together_shader.bend as Ss
import ./together_same.bend as Sa

# A run touches the same words
# ============================
#
# ./together_same.bend: a code gives the same on the buffers u as on m, when both have the same word at each place that it touches on m. Here: then it also touches the same places. So what is known of the lanes when
# they run one after the other holds for each one that is alone (./together_seq.bend).

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Mst() -> Data:
  Maybe<&2, Me.St>

def next.same(-f: U32 -> T.Touches(), -g: U32 -> T.Touches(), +p: Mu(), +q: Mu(), +x: U32, ep: {p == Some{x} : Mu()}, eq: {q == Some{x} : Mu()}, h: {f(x) == g(x) : T.Touches()}) -> {T.Next(p, f) == T.Next(q, g) : T.Touches()}:
  %Equal.sym(Mu(), p, Some{x}, ep) : {T.Next(_, f) == T.Next(q, g) : T.Touches()}
  %Equal.sym(Mu(), q, Some{x}, eq) : {f(x) == T.Next(_, g) : T.Touches()}
  h

def after.same(-f: Vs() -> Mm.Buffers -> T.Touches(), -g: Vs() -> Mm.Buffers -> T.Touches(), +p: Mst(), +q: Mst(), +ws: Vs(), +d: Mm.Buffers, +e: Mm.Buffers, ep: {p == Some{Me.St{ws, d}} : Mst()}, eq: {q == Some{Me.St{ws, e}} : Mst()}, h: {f(ws)(d) == g(ws)(e) : T.Touches()}) ->
    {T.After(p, f) == T.After(q, g) : T.Touches()}:
  %Equal.sym(Mst(), p, Some{Me.St{ws, d}}, ep) : {T.After(_, f) == T.After(q, g) : T.Touches()}
  %Equal.sym(Mst(), q, Some{Me.St{ws, e}}, eq) : {f(ws)(d) == T.After(_, g) : T.Touches()}
  h

def both.same(+a: T.Touches(), +b: T.Touches(), +c: T.Touches(), +d: T.Touches(), h: {a == c : T.Touches()}, g: {b == d : T.Touches()}) -> {T.Both(a, b) == T.Both(c, d) : T.Touches()}:
  %Equal.sym(T.Touches(), a, c, h) : {T.Both(_, b) == T.Both(c, d) : T.Touches()}
  %Equal.sym(T.Touches(), b, d, g) : {T.Both(c, _) == T.Both(c, d) : T.Touches()}
  {==}

# Expressions
# -----------

def E(+e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.Exp.touches(e, n, vs, m)

def Read(+i: Sh.Exp, +b: U32, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}])

def exp(e: Sh.Exp, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +tc: Xt.Subs(E(e, n, vs, m), ts), +a: Sa.Agree(ts, m, u)) -> {E(e, n, vs, u) == E(e, n, vs, m) : T.Touches()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      {==}
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, {E(Sh.Exp.at{b, i}, n, vs, u) == E(Sh.Exp.at{b, i}, n, vs, m) : T.Touches()}, Me.Exp.eval(i, n, vs, m), v => Me.Read(m, b, v), x, h,
        +v => +p => q => both.same(E(i, n, vs, u), Read(i, b, n, vs, u), E(i, n, vs, m), Read(i, b, n, vs, m), exp(i, n, vs, ts, m, u, v, p, Xt.subs.l(E(i, n, vs, m), Read(i, b, n, vs, m), ts, tc), a),
          next.same(j => [T.Touch{False{}, b, j}], j => [T.Touch{False{}, b, j}], Me.Exp.eval(i, n, vs, u), Me.Exp.eval(i, n, vs, m), v, Sa.exp(i, n, vs, ts, m, u, v, p, Xt.subs.l(E(i, n, vs, m), Read(i, b, n, vs, m), ts, tc), a), p, {==})))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, {E(Sh.Exp.op{o, y, z}, n, vs, u) == E(Sh.Exp.op{o, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g)), x, h,
        +v => +p => q => X.given(U32, U32, {E(Sh.Exp.op{o, y, z}, n, vs, u) == E(Sh.Exp.op{o, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g), x, q,
          +g => +p2 => _ => both.same(E(y, n, vs, u), E(z, n, vs, u), E(y, n, vs, m), E(z, n, vs, m), exp(y, n, vs, ts, m, u, v, p, Xt.subs.l(E(y, n, vs, m), E(z, n, vs, m), ts, tc), a), exp(z, n, vs, ts, m, u, g, p2, Xt.subs.r(E(y, n, vs, m), E(z, n, vs, m), ts, tc), a))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, {E(y, n, vs, u) == E(y, n, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), v => Some{Me.Ones(v)}, x, h, +v => +p => _ => exp(y, n, vs, ts, m, u, v, p, tc, a))
    case Sh.Exp.pick{+c, +y, +z}:
      +tr = Xt.subs.r(E(c, n, vs, m), T.Both(E(y, n, vs, m), E(z, n, vs, m)), ts, tc)
      X.given(U32, U32, {E(Sh.Exp.pick{c, y, z}, n, vs, u) == E(Sh.Exp.pick{c, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(c, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)})), x, h,
        +v => +p => q => X.given(U32, U32, {E(Sh.Exp.pick{c, y, z}, n, vs, u) == E(Sh.Exp.pick{c, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}), x, q,
          +g => +p2 => q2 => X.given(U32, U32, {E(Sh.Exp.pick{c, y, z}, n, vs, u) == E(Sh.Exp.pick{c, y, z}, n, vs, m) : T.Touches()}, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}, x, q2,
            +s => +p3 => _ => both.same(E(c, n, vs, u), T.Both(E(y, n, vs, u), E(z, n, vs, u)), E(c, n, vs, m), T.Both(E(y, n, vs, m), E(z, n, vs, m)), exp(c, n, vs, ts, m, u, v, p, Xt.subs.l(E(c, n, vs, m), T.Both(E(y, n, vs, m), E(z, n, vs, m)), ts, tc), a),
              both.same(E(y, n, vs, u), E(z, n, vs, u), E(y, n, vs, m), E(z, n, vs, m), exp(y, n, vs, ts, m, u, g, p2, Xt.subs.l(E(y, n, vs, m), E(z, n, vs, m), ts, tr), a), exp(z, n, vs, ts, m, u, s, p3, Xt.subs.r(E(y, n, vs, m), E(z, n, vs, m), ts, tr), a))))))

# Code
# ----

def Cs(+c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.Code.touches(c, n, k, i, vs, m)

# what comes after a set, a write, a branch and a switch
def Sets(+v: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, x: U32) -> T.Touches():
  T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)

def Wrote(+b: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +j: U32, x: U32) -> T.Touches():
  T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))

def Puts(+b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +j: U32) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => Wrote(b, d, n, k, i, vs, m, j, x))}

def Two(+a: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> Mst():
  Bool.pick(Mst(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m))

def Two.touches(+a: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m))

def Ifs(+a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  T.Both(Two.touches(a, b, n, k, i, vs, m, x), T.After(Two(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))

def Switch(+c: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  T.Both(T.Code.touches(c, n, x, 0, vs, m), T.After(Me.Code.run(c, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))

# the same write on both
def Goes(+ts: T.Touches(), +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Write(u, b, j, x) == Some{u2} : Maybe<&2, Mm.Buffers>}, Sa.Agree(ts, z, u2))>

def Mark(m: Mm.Buffers) -> Mst():
  Some{Me.St{Nil{}, m}}

def mark.of(q: Maybe<&2, Mm.Buffers>, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +ts: T.Touches(), +z: Mm.Buffers, +e: {Me.Write(u, b, j, x) == q : Maybe<&2, Mm.Buffers>}, h: Sa.Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, q, cs => Mark(cs)), Me.St{Nil{}, z})) -> Goes(ts, u, b, j, x, z):
  match q e h:
    case None{} _ Tuple{+u2, Tuple{no, _}}:
      Tp.none.some(Goes(ts, u, b, j, x, z), Me.St, Me.St{Nil{}, u2}, no)
    case Some{+w} +e1 Tuple{+u2, Tuple{y, +ag}}:
      (w, (e1, (%Equal.sym(Mm.Buffers, w, u2, Equal.cong(Me.St, Mm.Buffers, s => C.St.bs(s), Me.St{Nil{}, w}, Me.St{Nil{}, u2}, K.some.inj(Me.St, Me.St{Nil{}, w}, Me.St{Nil{}, u2}, y))) : Sa.Agree(ts, z, _); ag)))

def write(+ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, +p: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +a: Sa.Agree(ts, m, u), +g: St.In(T.Touch{True{}, b, j}, ts)) -> Goes(ts, u, b, j, x, z):
  mark.of(Me.Write(u, b, j, x), u, b, j, x, ts, z, {==}, Sa.put(ts, m, u, b, j, x, z, cs => Mark(cs), Me.St{Nil{}, z}, p, a, g, +u2 => +a2 => (u2, ({==}, a2))))

def put.same(+b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +z: Mm.Buffers, +u2: Mm.Buffers, +em: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +eu: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +pm: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +pu: {Me.Write(u, b, j, x) == Some{u2} : Maybe<&2, Mm.Buffers>},
  h: {Cs(d, n, k, i, vs, u2) == Cs(d, n, k, i, vs, z) : T.Touches()}) -> {Puts(b, e, d, n, k, i, vs, u, j) == Puts(b, e, d, n, k, i, vs, m, j) : T.Touches()}:
  Equal.cong(T.Touches(), T.Touches(), ys => Con{T.Touch{True{}, b, j}, ys}, T.Next(Me.Exp.eval(e, n, vs, u), y => Wrote(b, d, n, k, i, vs, u, j, y)), T.Next(Me.Exp.eval(e, n, vs, m), y => Wrote(b, d, n, k, i, vs, m, j, y)),
    next.same(y => Wrote(b, d, n, k, i, vs, u, j, y), y => Wrote(b, d, n, k, i, vs, m, j, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, eu, em,
      after.same(ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), vs, u2, z,
        Equal.cong(Maybe<&2, Mm.Buffers>, Mst(), q => Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, q), Me.Write(u, b, j, x), Some{u2}, pu), Equal.cong(Maybe<&2, Mm.Buffers>, Mst(), q => Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, q), Me.Write(m, b, j, x), Some{z}, pm), h)))

def branch(q: Bool, +s: Me.St, -A: Mst(), -B: Mst(), +ts: T.Touches(), +ta: T.Touches(), +tb: T.Touches(), +ua: T.Touches(), +ub: T.Touches(), h: {Bool.pick(Mst(), q, A, B) == Some{s} : Mst()}, g: Xt.Subs(Bool.pick(T.Touches(), q, ta, tb), ts),
  x: {A == Some{s} : Mst()} -> Xt.Subs(ta, ts) -> {ua == ta : T.Touches()}, y: {B == Some{s} : Mst()} -> Xt.Subs(tb, ts) -> {ub == tb : T.Touches()}) -> {Bool.pick(T.Touches(), q, ua, ub) == Bool.pick(T.Touches(), q, ta, tb) : T.Touches()}:
  match q:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

# the code d after a run that ends the same on both
def rest(+r: Mst(), +w: Mst(), +d: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), er: {r == Some{Me.St{ws, cs}} : Mst()}, h: Sa.Res(ts, w, Me.St{ws, cs}), next: @+u2: Mm.Buffers -> Sa.Agree(ts, cs, u2) -> {Cs(d, n, k, i, ws, u2) == Cs(d, n, k, i, ws, cs) : T.Touches()}) ->
    {T.After(w, vs => bs => T.Code.touches(d, n, k, i, vs, bs)) == T.After(r, vs => bs => T.Code.touches(d, n, k, i, vs, bs)) : T.Touches()}:
  match h:
    case (+u2, (e, a)):
      after.same(vs => bs => T.Code.touches(d, n, k, i, vs, bs), vs => bs => T.Code.touches(d, n, k, i, vs, bs), w, r, ws, u2, cs, e, er, next(u2)(a))

def two.res(+a1: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, +s: Me.St, +ts: T.Touches(), +a: Sa.Agree(ts, m, u), h: {Two(a1, b, n, k, i, vs, m, x) == Some{s} : Mst()}, g: Xt.Subs(Two.touches(a1, b, n, k, i, vs, m, x), ts)) -> Sa.Res(ts, Two(a1, b, n, k, i, vs, u, x), s):
  Sa.branch(U32.is_ne(x, 0), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), s, h, g,
    p3 => tg => Sa.code(a1, n, k, i, vs, ts, m, u, s, p3, tg, a), p3 => tg => Sa.code(b, n, k, i, vs, ts, m, u, s, p3, tg, a))

def put.on(+b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +z: Mm.Buffers, +ts: T.Touches(), +em: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +eu: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +pm: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  g: Goes(ts, u, b, j, x, z), next: @+u2: Mm.Buffers -> Sa.Agree(ts, z, u2) -> {Cs(d, n, k, i, vs, u2) == Cs(d, n, k, i, vs, z) : T.Touches()}) -> {Puts(b, e, d, n, k, i, vs, u, j) == Puts(b, e, d, n, k, i, vs, m, j) : T.Touches()}:
  match g:
    case (+u2, (+pu, a2)):
      put.same(b, e, d, n, k, i, vs, m, u, j, x, z, u2, em, eu, pm, pu, next(u2)(a2))

def put.goes(+b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +j: U32, +x: U32, +z: Mm.Buffers, +s: Me.St, +ts: T.Touches(), +em: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +eu: {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, +pm: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +a: Sa.Agree(ts, m, u),
  tp: Xt.Subs(Puts(b, e, d, n, k, i, vs, m, j), ts), next: @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, z, u2) -> @+g: Xt.Subs(Cs(d, n, k, i, vs, z), ts) -> {Cs(d, n, k, i, vs, u2) == Cs(d, n, k, i, vs, z) : T.Touches()}) -> {Puts(b, e, d, n, k, i, vs, u, j) == Puts(b, e, d, n, k, i, vs, m, j) : T.Touches()}:
  (+t, tr) = tp
  +g = {Ct.subs.write(Me.Write(m, b, j, x), vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), z, ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), y => Wrote(b, d, n, k, i, vs, m, j, y), x, ts, tr, em), pm) : Xt.Subs(Cs(d, n, k, i, vs, z), ts)}
  put.on(b, e, d, n, k, i, vs, m, u, j, x, z, ts, em, eu, pm, write(ts, m, u, b, j, x, z, pm, a, t), +u2 => a2 => next(u2)(a2)(g))

def if.goes(+a1: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), +p2: {Two(a1, b, n, k, i, vs, m, x) == Some{Me.St{ws, cs}} : Mst()}, +a: Sa.Agree(ts, m, u), +g: Xt.Subs(Ifs(a1, b, d, n, k, i, vs, m, x), ts),
  ca: {Me.Code.run(a1, n, k, i, vs, m) == Some{Me.St{ws, cs}} : Mst()} -> Xt.Subs(Cs(a1, n, k, i, vs, m), ts) -> {Cs(a1, n, k, i, vs, u) == Cs(a1, n, k, i, vs, m) : T.Touches()}, cb: {Me.Code.run(b, n, k, i, vs, m) == Some{Me.St{ws, cs}} : Mst()} -> Xt.Subs(Cs(b, n, k, i, vs, m), ts) -> {Cs(b, n, k, i, vs, u) == Cs(b, n, k, i, vs, m) : T.Touches()},
  next: @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, cs, u2) -> @+g: Xt.Subs(Cs(d, n, k, i, ws, cs), ts) -> {Cs(d, n, k, i, ws, u2) == Cs(d, n, k, i, ws, cs) : T.Touches()}) -> {Ifs(a1, b, d, n, k, i, vs, u, x) == Ifs(a1, b, d, n, k, i, vs, m, x) : T.Touches()}:
  +tw = Two.touches(a1, b, n, k, i, vs, m, x)
  +ta = {T.After(Two(a1, b, n, k, i, vs, m, x), us => bs => T.Code.touches(d, n, k, i, us, bs)) : T.Touches()}
  +g1 = {Xt.subs.l(tw, ta, ts, g) : Xt.Subs(tw, ts)}
  +g2 = {Ct.subs.after(Two(a1, b, n, k, i, vs, m, x), us => bs => T.Code.touches(d, n, k, i, us, bs), ws, cs, ts, Xt.subs.r(tw, ta, ts, g), p2) : Xt.Subs(Cs(d, n, k, i, ws, cs), ts)}
  both.same(Two.touches(a1, b, n, k, i, vs, u, x), T.After(Two(a1, b, n, k, i, vs, u, x), us => bs => T.Code.touches(d, n, k, i, us, bs)), tw, ta,
    branch(U32.is_ne(x, 0), Me.St{ws, cs}, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), ts, Cs(a1, n, k, i, vs, m), Cs(b, n, k, i, vs, m), Cs(a1, n, k, i, vs, u), Cs(b, n, k, i, vs, u), p2, g1, ca, cb),
    rest(Two(a1, b, n, k, i, vs, m, x), Two(a1, b, n, k, i, vs, u, x), d, n, k, i, ws, cs, ts, p2, two.res(a1, b, n, k, i, vs, m, u, x, Me.St{ws, cs}, ts, a, p2, g1), +u2 => a2 => next(u2)(a2)(g2)))

def switch.goes(+c1: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), +p2: {Me.Code.run(c1, n, x, 0, vs, m) == Some{Me.St{ws, cs}} : Mst()}, +a: Sa.Agree(ts, m, u), +g: Xt.Subs(Switch(c1, d, n, k, i, vs, m, x), ts),
  cc: Xt.Subs(Cs(c1, n, x, 0, vs, m), ts) -> {Cs(c1, n, x, 0, vs, u) == Cs(c1, n, x, 0, vs, m) : T.Touches()}, next: @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, cs, u2) -> @+g: Xt.Subs(Cs(d, n, k, i, ws, cs), ts) -> {Cs(d, n, k, i, ws, u2) == Cs(d, n, k, i, ws, cs) : T.Touches()}) ->
    {Switch(c1, d, n, k, i, vs, u, x) == Switch(c1, d, n, k, i, vs, m, x) : T.Touches()}:
  +tw = Cs(c1, n, x, 0, vs, m)
  +ta = {T.After(Me.Code.run(c1, n, x, 0, vs, m), us => bs => T.Code.touches(d, n, k, i, us, bs)) : T.Touches()}
  +g1 = {Xt.subs.l(tw, ta, ts, g) : Xt.Subs(tw, ts)}
  +g2 = {Ct.subs.after(Me.Code.run(c1, n, x, 0, vs, m), us => bs => T.Code.touches(d, n, k, i, us, bs), ws, cs, ts, Xt.subs.r(tw, ta, ts, g), p2) : Xt.Subs(Cs(d, n, k, i, ws, cs), ts)}
  both.same(Cs(c1, n, x, 0, vs, u), T.After(Me.Code.run(c1, n, x, 0, vs, u), us => bs => T.Code.touches(d, n, k, i, us, bs)), tw, ta, cc(g1),
    rest(Me.Code.run(c1, n, x, 0, vs, m), Me.Code.run(c1, n, x, 0, vs, u), d, n, k, i, ws, cs, ts, p2, Sa.code(c1, n, x, 0, vs, ts, m, u, Me.St{ws, cs}, p2, g1, a), +u2 => a2 => next(u2)(a2)(g2)))

# LAW: a code touches the same words on u
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Mst()}, +tc: Xt.Subs(Cs(c, n, k, i, vs, m), ts), +a: Sa.Agree(ts, m, u)) -> {Cs(c, n, k, i, vs, u) == Cs(c, n, k, i, vs, m) : T.Touches()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      +te = E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), y => Sets(v, d, n, k, i, vs, m, y)) : T.Touches()}
      +t1 = {Xt.subs.l(te, tn, ts, tc) : Xt.Subs(te, ts)}
      +t2 = {Xt.subs.r(te, tn, ts, tc) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Cs(Sh.Code.set{v, e, d}, n, k, i, vs, u) == Cs(Sh.Code.set{v, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        +x => +p => +q => both.same(E(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), y => Sets(v, d, n, k, i, vs, u, y)), te, tn, exp(e, n, vs, ts, m, u, x, p, t1, a),
          next.same(y => Sets(v, d, n, k, i, vs, u, y), y => Sets(v, d, n, k, i, vs, m, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Sa.exp(e, n, vs, ts, m, u, x, p, t1, a), p,
            code(d, n, k, i, Me.With(U32, vs, v, 0, x), ts, m, u, s, q, Xt.subs.next(Me.Exp.eval(e, n, vs, m), y => Sets(v, d, n, k, i, vs, m, y), x, ts, t2, p), a))))
    case Sh.Code.put{+b, +y, +e, +d}:
      +ty = E(y, n, vs, m)
      +te = E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(y, n, vs, m), +j => Puts(b, e, d, n, k, i, vs, m, j)) : T.Touches()}
      +t1 = {Xt.subs.l(ty, T.Both(te, tn), ts, tc) : Xt.Subs(ty, ts)}
      +t0 = {Xt.subs.r(ty, T.Both(te, tn), ts, tc) : Xt.Subs(T.Both(te, tn), ts)}
      +t2 = {Xt.subs.l(te, tn, ts, t0) : Xt.Subs(te, ts)}
      +t3 = {Xt.subs.r(te, tn, ts, t0) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, u) == Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        +v => +p => q => X.given(U32, Me.St, {Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, u) == Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          +x => +p2 => q2 => X.given(Mm.Buffers, Me.St, {Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, u) == Cs(Sh.Code.put{b, y, e, d}, n, k, i, vs, m) : T.Touches()}, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            +z => +p3 => +q3 => both.same(E(y, n, vs, u), T.Both(E(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Puts(b, e, d, n, k, i, vs, u, j))), ty, T.Both(te, tn), exp(y, n, vs, ts, m, u, v, p, t1, a),
              both.same(E(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Puts(b, e, d, n, k, i, vs, u, j)), te, tn, exp(e, n, vs, ts, m, u, x, p2, t2, a),
                next.same(+j => Puts(b, e, d, n, k, i, vs, u, j), +j => Puts(b, e, d, n, k, i, vs, m, j), Me.Exp.eval(y, n, vs, u), Me.Exp.eval(y, n, vs, m), v, Sa.exp(y, n, vs, ts, m, u, v, p, t1, a), p,
                  put.goes(b, e, d, n, k, i, vs, m, u, v, x, z, s, ts, p2, Sa.exp(e, n, vs, ts, m, u, x, p2, t2, a), p3, a, Xt.subs.next(Me.Exp.eval(y, n, vs, m), +j => Puts(b, e, d, n, k, i, vs, m, j), v, ts, t3, p), +u2 => +a2 => +g => code(d, n, k, i, vs, ts, z, u2, s, q3, g, a2))))))))
    case Sh.Code.if{+e, +a1, +b, +d}:
      +te = E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), +x => Ifs(a1, b, d, n, k, i, vs, m, x)) : T.Touches()}
      +t1 = {Xt.subs.l(te, tn, ts, tc) : Xt.Subs(te, ts)}
      +t2 = {Xt.subs.r(te, tn, ts, tc) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u) == Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Two(a1, b, n, k, i, vs, m, x), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        +x => +p => q => C.ran({Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u) == Cs(Sh.Code.if{e, a1, b, d}, n, k, i, vs, m) : T.Touches()}, Two(a1, b, n, k, i, vs, m, x), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          +ws => +cs => +p2 => +q2 =>
            both.same(E(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +y => Ifs(a1, b, d, n, k, i, vs, u, y)), te, tn, exp(e, n, vs, ts, m, u, x, p, t1, a),
              next.same(+y => Ifs(a1, b, d, n, k, i, vs, u, y), +y => Ifs(a1, b, d, n, k, i, vs, m, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Sa.exp(e, n, vs, ts, m, u, x, p, t1, a), p,
                if.goes(a1, b, d, n, k, i, vs, m, u, x, ws, cs, ts, p2, a, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +y => Ifs(a1, b, d, n, k, i, vs, m, y), x, ts, t2, p), p3 => tg => code(a1, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a), p3 => tg => code(b, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a),
                  +u2 => +a2 => +g => code(d, n, k, i, ws, ts, cs, u2, s, q2, g, a2))))))
    case Sh.Code.switch{+e, +c1, +d}:
      +te = E(e, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(e, n, vs, m), +x => Switch(c1, d, n, k, i, vs, m, x)) : T.Touches()}
      +t1 = {Xt.subs.l(te, tn, ts, tc) : Xt.Subs(te, ts)}
      +t2 = {Xt.subs.r(te, tn, ts, tc) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, u) == Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, m) : T.Touches()}, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        +x => +p => q => C.ran({Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, u) == Cs(Sh.Code.switch{e, c1, d}, n, k, i, vs, m) : T.Touches()}, Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          +ws => +cs => +p2 => +q2 =>
            both.same(E(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +y => Switch(c1, d, n, k, i, vs, u, y)), te, tn, exp(e, n, vs, ts, m, u, x, p, t1, a),
              next.same(+y => Switch(c1, d, n, k, i, vs, u, y), +y => Switch(c1, d, n, k, i, vs, m, y), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), x, Sa.exp(e, n, vs, ts, m, u, x, p, t1, a), p,
                switch.goes(c1, d, n, k, i, vs, m, u, x, ws, cs, ts, p2, a, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +y => Switch(c1, d, n, k, i, vs, m, y), x, ts, t2, p), tg => code(c1, n, x, 0, vs, ts, m, u, Me.St{ws, cs}, p2, tg, a), +u2 => +a2 => +g => code(d, n, k, i, ws, ts, cs, u2, s, q2, g, a2))))))
    case Sh.Code.case{+a1, +c1}:
      branch(U32.is_eq(i, k), s, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(c1, n, k, U32.inc(i), vs, m), ts, Cs(a1, n, k, i, vs, m), Cs(c1, n, k, U32.inc(i), vs, m), Cs(a1, n, k, i, vs, u), Cs(c1, n, k, U32.inc(i), vs, u), h, tc,
        p => tg => code(a1, n, k, i, vs, ts, m, u, s, p, tg, a), p => tg => code(c1, n, k, U32.inc(i), vs, ts, m, u, s, p, tg, a))

# The loop, and the whole shader
# ------------------------------

# what comes after a run that ends the same on both
def after.res(+r: Mst(), +w: Mst(), -f: Vs() -> Mm.Buffers -> T.Touches(), +ws: Vs(), +cs: Mm.Buffers, +ts: T.Touches(), er: {r == Some{Me.St{ws, cs}} : Mst()}, h: Sa.Res(ts, w, Me.St{ws, cs}), next: @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, cs, u2) -> {f(ws)(u2) == f(ws)(cs) : T.Touches()}) ->
    {T.After(w, f) == T.After(r, f) : T.Touches()}:
  match h:
    case (+u2, (e, +a)):
      after.same(f, f, w, r, ws, u2, cs, e, er, next(u2)(a))

def Turn(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)))

def Turns(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers, x: U32) -> T.Touches():
  Bool.pick(T.Touches(), U32.is_ne(x, 0), Turn(p, t, b, n, vs, m), Nil{})

def turn(+p: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +a: Sa.Agree(ts, m, u), +tg: Xt.Subs(Turn(p, t, b, n, vs, m), ts), e: {Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)) == Some{s} : Mst()},
  next: @+ws: Vs() -> @+ds: Mm.Buffers -> @+u2: Mm.Buffers -> @+a2: Sa.Agree(ts, ds, u2) -> {Lo.Loop.run(p, t, b, n, ws, ds) == Some{s} : Mst()} -> Xt.Subs(T.Loop.touches(p, t, b, n, ws, ds), ts) -> {T.Loop.touches(p, t, b, n, ws, u2) == T.Loop.touches(p, t, b, n, ws, ds) : T.Touches()}) ->
    {Turn(p, t, b, n, vs, u) == Turn(p, t, b, n, vs, m) : T.Touches()}:
  +tb = Cs(b, n, 0, 0, vs, m)
  +tl = {T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)) : T.Touches()}
  +g1 = {Xt.subs.l(tb, tl, ts, tg) : Xt.Subs(tb, ts)}
  +g2 = {Xt.subs.r(tb, tl, ts, tg) : Xt.Subs(tl, ts)}
  C.ran({Turn(p, t, b, n, vs, u) == Turn(p, t, b, n, vs, m) : T.Touches()}, Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), s, e,
    +ws => +ds => +e2 => e3 => both.same(Cs(b, n, 0, 0, vs, u), T.After(Me.Code.run(b, n, 0, 0, vs, u), ws1 => ds1 => T.Loop.touches(p, t, b, n, ws1, ds1)), tb, tl, code(b, n, 0, 0, vs, ts, m, u, Me.St{ws, ds}, e2, g1, a),
      after.res(Me.Code.run(b, n, 0, 0, vs, m), Me.Code.run(b, n, 0, 0, vs, u), ws1 => ds1 => T.Loop.touches(p, t, b, n, ws1, ds1), ws, ds, ts, e2, Sa.code(b, n, 0, 0, vs, ts, m, u, Me.St{ws, ds}, e2, g1, a),
        +u2 => +a2 => next(ws)(ds)(u2)(a2)(e3)(Ct.subs.after(Me.Code.run(b, n, 0, 0, vs, m), ws1 => ds1 => T.Loop.touches(p, t, b, n, ws1, ds1), ws, ds, ts, g2, e2)))))

def loop(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +h: {Lo.Loop.run(k, t, b, n, vs, m) == Some{s} : Mst()}, +tc: Xt.Subs(T.Loop.touches(k, t, b, n, vs, m), ts), +a: Sa.Agree(ts, m, u)) -> {T.Loop.touches(k, t, b, n, vs, u) == T.Loop.touches(k, t, b, n, vs, m) : T.Touches()}:
  match k:
    case 0n:
      X.given(U32, Me.St, {E(t, n, vs, u) == E(t, n, vs, m) : T.Touches()}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, h, +x => +p => _ => exp(t, n, vs, ts, m, u, x, p, tc, a))
    case 1n++p:
      +te = E(t, n, vs, m)
      +tn = {T.Next(Me.Exp.eval(t, n, vs, m), x => Turns(p, t, b, n, vs, m, x)) : T.Touches()}
      +t1 = {Xt.subs.l(te, tn, ts, tc) : Xt.Subs(te, ts)}
      +t2 = {Xt.subs.r(te, tn, ts, tc) : Xt.Subs(tn, ts)}
      X.given(U32, Me.St, {T.Loop.touches(1n+p, t, b, n, vs, u) == T.Loop.touches(1n+p, t, b, n, vs, m) : T.Touches()}, Me.Exp.eval(t, n, vs, m), x => Bool.pick(Mst(), U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}), s, h,
        +x => +q0 => q => both.same(E(t, n, vs, u), T.Next(Me.Exp.eval(t, n, vs, u), y => Turns(p, t, b, n, vs, u, y)), te, tn, exp(t, n, vs, ts, m, u, x, q0, t1, a),
          next.same(y => Turns(p, t, b, n, vs, u, y), y => Turns(p, t, b, n, vs, m, y), Me.Exp.eval(t, n, vs, u), Me.Exp.eval(t, n, vs, m), x, Sa.exp(t, n, vs, ts, m, u, x, q0, t1, a), q0,
            branch(U32.is_ne(x, 0), s, Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}, ts, Turn(p, t, b, n, vs, m), Nil{}, Turn(p, t, b, n, vs, u), Nil{}, q, Xt.subs.next(Me.Exp.eval(t, n, vs, m), y => Turns(p, t, b, n, vs, m, y), x, ts, t2, q0),
              e => tg => turn(p, t, b, n, vs, ts, m, u, s, a, tg, e, +ws => +ds => +u2 => +a2 => e3 => g => loop(p, t, b, n, ws, ts, ds, u2, s, e3, g, a2)), _ => _ => {==}))))

def Begins(+a1: Sh.Code, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> Mst():
  Me.Code.run(a1, n, 0, 0, vs, m)

def Went(+a1: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +k: Nat, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> Mst():
  Me.St.then(Me.Code.run(a1, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs))

def Loops(+a1: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +k: Nat, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.After(Me.Code.run(a1, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs))

def Ends(+a1: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: Vs(), +m: Mm.Buffers) -> T.Touches():
  T.After(Went(a1, t, b, k, n, vs, m), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))

# us, cs: after the first code; ws, ds: after the loop
def shader.at(+a1: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, +us: Vs(), +cs: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers, +g: Sa.Agree(ts, m, u),
  +g1: Xt.Subs(Cs(a1, n, 0, 0, vs, m), ts), +g2: Xt.Subs(Loops(a1, t, b, k, n, vs, m), ts), +g3: Xt.Subs(Ends(a1, t, b, c, k, n, vs, m), ts), +p2: {Begins(a1, n, vs, m) == Some{Me.St{us, cs}} : Mst()}, +q2: {Lo.Loop.run(k, t, b, n, us, cs) == Some{Me.St{ws, ds}} : Mst()}, +p: {Went(a1, t, b, k, n, vs, m) == Some{Me.St{ws, ds}} : Mst()},
  +q: {Me.Code.run(c, n, 0, 0, ws, ds) == Some{s} : Mst()}) -> {Ss.Touched(a1, t, b, c, k, n, vs, u) == Ss.Touched(a1, t, b, c, k, n, vs, m) : T.Touches()}:
  +gl = {Ct.subs.after(Begins(a1, n, vs, m), vs1 => bs => T.Loop.touches(k, t, b, n, vs1, bs), us, cs, ts, g2, p2) : Xt.Subs(T.Loop.touches(k, t, b, n, us, cs), ts)}
  +ge = {Ct.subs.after(Went(a1, t, b, k, n, vs, m), vs1 => bs => T.Code.touches(c, n, 0, 0, vs1, bs), ws, ds, ts, g3, p) : Xt.Subs(Cs(c, n, 0, 0, ws, ds), ts)}
  +rx = {Sa.code(a1, n, 0, 0, vs, ts, m, u, Me.St{us, cs}, p2, g1, g) : Sa.Res(ts, Begins(a1, n, vs, u), Me.St{us, cs})}
  both.same(Cs(a1, n, 0, 0, vs, u), T.Both(Loops(a1, t, b, k, n, vs, u), Ends(a1, t, b, c, k, n, vs, u)), Cs(a1, n, 0, 0, vs, m), T.Both(Loops(a1, t, b, k, n, vs, m), Ends(a1, t, b, c, k, n, vs, m)), code(a1, n, 0, 0, vs, ts, m, u, Me.St{us, cs}, p2, g1, g),
    both.same(Loops(a1, t, b, k, n, vs, u), Ends(a1, t, b, c, k, n, vs, u), Loops(a1, t, b, k, n, vs, m), Ends(a1, t, b, c, k, n, vs, m),
      after.res(Begins(a1, n, vs, m), Begins(a1, n, vs, u), vs1 => bs => T.Loop.touches(k, t, b, n, vs1, bs), us, cs, ts, p2, rx, +u2 => +a2 => loop(k, t, b, n, us, ts, cs, u2, Me.St{ws, ds}, q2, gl, a2)),
      after.res(Went(a1, t, b, k, n, vs, m), Went(a1, t, b, k, n, vs, u), vs1 => bs => T.Code.touches(c, n, 0, 0, vs1, bs), ws, ds, ts, p,
        Sa.then(ts, Begins(a1, n, vs, u), vs1 => bs => Lo.Loop.run(k, t, b, n, vs1, bs), Me.St{us, cs}, Me.St{ws, ds}, rx, +u2 => +a2 => Sa.loop(k, t, b, n, us, ts, cs, u2, Me.St{ws, ds}, q2, gl, a2)), +u2 => +a2 => code(c, n, 0, 0, ws, ts, ds, u2, s, q, ge, a2))))

# LAW: a shader touches the same words on u
def shader(+a1: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: Vs(), +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.St.then(Went(a1, t, b, k, n, vs, m), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)) == Some{s} : Mst()},
  +tc: Xt.Subs(Ss.Touched(a1, t, b, c, k, n, vs, m), ts), +g: Sa.Agree(ts, m, u)) -> {Ss.Touched(a1, t, b, c, k, n, vs, u) == Ss.Touched(a1, t, b, c, k, n, vs, m) : T.Touches()}:
  +ta = Cs(a1, n, 0, 0, vs, m)
  +tl = Loops(a1, t, b, k, n, vs, m)
  +te = Ends(a1, t, b, c, k, n, vs, m)
  +g0 = {Xt.subs.r(ta, T.Both(tl, te), ts, tc) : Xt.Subs(T.Both(tl, te), ts)}
  C.ran({Ss.Touched(a1, t, b, c, k, n, vs, u) == Ss.Touched(a1, t, b, c, k, n, vs, m) : T.Touches()}, Went(a1, t, b, k, n, vs, m), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs), s, h,
    +ws => +ds => +p => +q => C.ran({Ss.Touched(a1, t, b, c, k, n, vs, u) == Ss.Touched(a1, t, b, c, k, n, vs, m) : T.Touches()}, Begins(a1, n, vs, m), ws1 => bs => Lo.Loop.run(k, t, b, n, ws1, bs), Me.St{ws, ds}, p,
      +us => +cs => +p2 => +q2 => shader.at(a1, t, b, c, k, n, vs, ts, m, u, s, us, cs, ws, ds, g, Xt.subs.l(ta, T.Both(tl, te), ts, tc), Xt.subs.l(tl, te, ts, g0), Xt.subs.r(tl, te, ts, g0), p2, q2, p, q)))
