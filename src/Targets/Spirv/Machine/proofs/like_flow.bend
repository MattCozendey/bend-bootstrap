# What a code means on buffers that are related to others, with a state that the text of the code gives
# =====================================================================================================
#
# As ./like_code.bend. The relation may also speak of the variables, and of a state q that goes along with the text of the code (Flow): which words were written for sure. Both runs touch the same words (Out).
# T1: the words that the first run touches. reads: a word that this run reads is the same in the second one. writes: it may write there too, and then they are related again, with the state that the text gives

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_code.bend as Ct

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def Bu() -> Data:
  Mm.Buffers

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Ts() -> Data:
  T.Touches()

# Each buffer of the text is one of the first four
# ------------------------------------------------

def Four(+b: U32) -> Bool:
  U32.is_eq(b, 0) || (U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)))

def Exp.low(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{+b, i}:
      Four(b) && Exp.low(i)
    case Sh.Exp.op{_, x, y}:
      Exp.low(x) && Exp.low(y)
    case Sh.Exp.ones{x}:
      Exp.low(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.low(c) && (Exp.low(x) && Exp.low(y))
    case _:
      True{}

def Code.low(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Exp.low(e) && Code.low(d)
    case Sh.Code.put{+b, i, e, d}:
      Four(b) && (Exp.low(i) && (Exp.low(e) && Code.low(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.low(t) && (Code.low(a) && (Code.low(b) && Code.low(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.low(e) && (Code.low(cs) && Code.low(d))
    case Sh.Code.case{a, rest}:
      Code.low(a) && Code.low(rest)

# The state along the text. clear: after a variable is set. puts: after a word is written, or none when the text may not write it then
def Flow(~Q: Data, ~clear: Q -> U32 -> Sh.Exp -> Q, ~puts: Q -> U32 -> Sh.Exp -> Sh.Exp -> Sh.Code -> Maybe<&2, Q>, ~meet: Q -> Q -> Q, c: Sh.Code, +q: Q) -> Maybe<&2, Q>:
  match c:
    case Sh.Code.end{}:
      Some{q}
    case Sh.Code.set{v, e, d}:
      Flow(~Q, ~clear, ~puts, ~meet, d, clear(q)(v)(e))
    case Sh.Code.put{b, i, e, +d}:
      Maybe.bind(&2, Q, Q, puts(q)(b)(i)(e)(d), q2 => Flow(~Q, ~clear, ~puts, ~meet, d, q2))
    case Sh.Code.if{_, a, +b, +d}:
      Maybe.bind(&2, Q, Q, Flow(~Q, ~clear, ~puts, ~meet, a, q), +x => Maybe.bind(&2, Q, Q, Flow(~Q, ~clear, ~puts, ~meet, b, q), y => Flow(~Q, ~clear, ~puts, ~meet, d, meet(x)(y))))
    case Sh.Code.switch{_, cs, +d}:
      Maybe.bind(&2, Q, Q, Flow(~Q, ~clear, ~puts, ~meet, cs, q), x => Flow(~Q, ~clear, ~puts, ~meet, d, x))
    case Sh.Code.case{a, +cs}:
      Maybe.bind(&2, Q, Q, Flow(~Q, ~clear, ~puts, ~meet, a, q), +x => Maybe.bind(&2, Q, Q, Flow(~Q, ~clear, ~puts, ~meet, cs, q), y => Some{meet(x)(y)}))

# Expressions
# -----------

def Both(-r: Mu(), -tu: Ts(), -tm: Ts(), +x: U32) -> Data:
  K.P2({r == Some{x} : Mu()}, {tu == tm : Ts()})

def at.end(+A: Mu(), +B: Mu(), +S: Ts(), +R: Ts(), +b: U32, +v: U32, +u: Bu(), +x: U32, eb: {B == Some{v} : Mu()}, h: Both(A, S, R, v), r: {Me.Read(u, b, v) == Some{x} : Mu()}) ->
  Both(Maybe.bind(&2, U32, U32, A, j => Me.Read(u, b, j)), T.Both(S, T.Next(A, j => [T.Touch{False{}, b, j}])), T.Both(R, T.Next(B, j => [T.Touch{False{}, b, j}])), x):
  (ea, es) = h
  %Equal.sym(Mu(), A, Some{v}, ea) : Both(Maybe.bind(&2, U32, U32, _, j => Me.Read(u, b, j)), T.Both(S, T.Next(_, j => [T.Touch{False{}, b, j}])), T.Both(R, T.Next(B, j => [T.Touch{False{}, b, j}])), x)
  %Equal.sym(Mu(), B, Some{v}, eb) : Both(Me.Read(u, b, v), T.Both(S, [T.Touch{False{}, b, v}]), T.Both(R, T.Next(_, j => [T.Touch{False{}, b, j}])), x)
  (r, Equal.cong(Ts(), Ts(), z => T.Both(z, [T.Touch{False{}, b, v}]), S, R, es))

def two.touch(-S: Ts(), -R: Ts(), -S2: Ts(), -R2: Ts(), e: {S == R : Ts()}, f: {S2 == R2 : Ts()}) -> {T.Both(S, S2) == T.Both(R, R2) : Ts()}:
  %e : {T.Both(S, S2) == T.Both(_, R2) : Ts()}
  %f : {T.Both(S, S2) == T.Both(S, _) : Ts()}
  {==}

def op.end(+A: Mu(), +C: Mu(), +S: Ts(), +R: Ts(), +S2: Ts(), +R2: Ts(), +o: Sh.Bin, +v: U32, +g: U32, +x: U32, h: Both(A, S, R, v), k: Both(C, S2, R2, g), r: {Me.Bin.eval(o, v, g) == Some{x} : Mu()}) ->
  Both(Maybe.bind(&2, U32, U32, A, +a => Maybe.bind(&2, U32, U32, C, b => Me.Bin.eval(o, a, b))), T.Both(S, S2), T.Both(R, R2), x):
  (ea, es) = h
  (ec, et) = k
  %Equal.sym(Mu(), A, Some{v}, ea) : Both(Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, C, b => Me.Bin.eval(o, a, b))), T.Both(S, S2), T.Both(R, R2), x)
  %Equal.sym(Mu(), C, Some{g}, ec) : Both(Maybe.bind(&2, U32, U32, _, b => Me.Bin.eval(o, v, b)), T.Both(S, S2), T.Both(R, R2), x)
  (r, two.touch(S, R, S2, R2, es, et))

def ones.end(+A: Mu(), +S: Ts(), +R: Ts(), +v: U32, +x: U32, h: Both(A, S, R, v), r: {Some{Me.Ones(v)} == Some{x} : Mu()}) -> Both(Maybe.bind(&2, U32, U32, A, a => Some{Me.Ones(a)}), S, R, x):
  (ea, es) = h
  %Equal.sym(Mu(), A, Some{v}, ea) : Both(Maybe.bind(&2, U32, U32, _, a => Some{Me.Ones(a)}), S, R, x)
  (r, es)

def pick.end(+A: Mu(), +C: Mu(), +D: Mu(), +S: Ts(), +R: Ts(), +S2: Ts(), +R2: Ts(), +S3: Ts(), +R3: Ts(), +v: U32, +g: U32, +w: U32, +x: U32, h: Both(A, S, R, v), k: Both(C, S2, R2, g), l: Both(D, S3, R3, w), r: {Some{Me.Pick(v, g, w)} == Some{x} : Mu()}) ->
  Both(Maybe.bind(&2, U32, U32, A, +a => Maybe.bind(&2, U32, U32, C, +b => Maybe.bind(&2, U32, U32, D, d => Some{Me.Pick(a, b, d)}))), T.Both(S, T.Both(S2, S3)), T.Both(R, T.Both(R2, R3)), x):
  (ea, es) = h
  (ec, et) = k
  (ed, ef) = l
  %Equal.sym(Mu(), A, Some{v}, ea) : Both(Maybe.bind(&2, U32, U32, _, +a => Maybe.bind(&2, U32, U32, C, +b => Maybe.bind(&2, U32, U32, D, d => Some{Me.Pick(a, b, d)}))), T.Both(S, T.Both(S2, S3)), T.Both(R, T.Both(R2, R3)), x)
  %Equal.sym(Mu(), C, Some{g}, ec) : Both(Maybe.bind(&2, U32, U32, _, +b => Maybe.bind(&2, U32, U32, D, d => Some{Me.Pick(v, b, d)})), T.Both(S, T.Both(S2, S3)), T.Both(R, T.Both(R2, R3)), x)
  %Equal.sym(Mu(), D, Some{w}, ed) : Both(Maybe.bind(&2, U32, U32, _, d => Some{Me.Pick(v, g, d)}), T.Both(S, T.Both(S2, S3)), T.Both(R, T.Both(R2, R3)), x)
  (r, two.touch(S, R, T.Both(S2, S3), T.Both(R2, R3), es, two.touch(S2, R2, S3, R3, et, ef)))

def fst.in(+t: T.Touch, +ts: Ts(), h: Xt.Subs([t], ts)) -> St.In(t, ts):
  (a, _) = h
  a

# the word i of the buffer b is y
def Got(+m: Bu(), +b: U32, +i: U32, +y: U32) -> Data:
  {Me.Read(m, b, i) == Some{y} : Mu()}

def at.with(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, ~T1: P -> Ts(), ~reads: @+pp: P -> @+q: Q -> @+vs: Vs() -> @+b: U32 -> @+i: U32 -> @+y: U32 -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q)(vs)(m)(u) -> Yes(Four(b)) -> St.In(T.Touch{False{}, b, i}, T1(pp)) -> Got(m, b, i, y) -> Got(u, b, i, y), +pp: P, +q: Q, +b: U32, +A: Mu(), +B: Mu(), +S: Ts(), +R: Ts(), +v: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +x: U32, +eb: {B == Some{v} : Mu()}, lo: Yes(Four(b)),
  t1: Xt.Subs(T.Both(R, T.Next(B, j => [T.Touch{False{}, b, j}])), T1(pp)), a: Rel(pp)(q)(vs)(m)(u), r: {Me.Read(m, b, v) == Some{x} : Mu()}, h: Both(A, S, R, v)) ->
  Both(Maybe.bind(&2, U32, U32, A, j => Me.Read(u, b, j)), T.Both(S, T.Next(A, j => [T.Touch{False{}, b, j}])), T.Both(R, T.Next(B, j => [T.Touch{False{}, b, j}])), x):
  at.end(A, B, S, R, b, v, u, x, eb, h, reads(pp)(q)(vs)(b)(v)(x)(m)(u)(a)(lo)(fst.in(T.Touch{False{}, b, v}, T1(pp), Xt.subs.next(B, j => [T.Touch{False{}, b, j}], v, T1(pp), Xt.subs.r(R, T.Next(B, j => [T.Touch{False{}, b, j}]), T1(pp), t1), eb)))(r))

def exp(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, ~T1: P -> Ts(), ~reads: @+pp: P -> @+q: Q -> @+vs: Vs() -> @+b: U32 -> @+i: U32 -> @+y: U32 -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q)(vs)(m)(u) -> Yes(Four(b)) -> St.In(T.Touch{False{}, b, i}, T1(pp)) -> Got(m, b, i, y) -> Got(u, b, i, y), +pp: P, +q: Q, e: Sh.Exp, +n: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +lo: Yes(Exp.low(e)),
  +t1: Xt.Subs(T.Exp.touches(e, n, vs, m), T1(pp)), +a: Rel(pp)(q)(vs)(m)(u)) -> Both(Me.Exp.eval(e, n, vs, u), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), x):
  match e:
    case Sh.Exp.k{+k}:
      (h, {==})
    case Sh.Exp.var{+i}:
      (h, {==})
    case Sh.Exp.lane{}:
      (h, {==})
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, Both(Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, u), T.Exp.touches(Sh.Exp.at{b, i}, n, vs, u), T.Exp.touches(Sh.Exp.at{b, i}, n, vs, m), x), Me.Exp.eval(i, n, vs, m), v => Me.Read(m, b, v), x, h, +v => +p => r =>
        at.with(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, b, Me.Exp.eval(i, n, vs, u), Me.Exp.eval(i, n, vs, m), T.Exp.touches(i, n, vs, u), T.Exp.touches(i, n, vs, m), v, vs, m, u, x, p, K.and.l(Four(b), Exp.low(i), lo), t1, a, r,
          exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, i, n, vs, m, u, v, p, K.and.r(Four(b), Exp.low(i), lo), Xt.subs.l(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), T1(pp), t1), a)))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, Both(Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u), T.Exp.touches(Sh.Exp.op{o, y, z}, n, vs, u), T.Exp.touches(Sh.Exp.op{o, y, z}, n, vs, m), x), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g)), x, h, +v => p => r =>
        X.given(U32, U32, Both(Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u), T.Exp.touches(Sh.Exp.op{o, y, z}, n, vs, u), T.Exp.touches(Sh.Exp.op{o, y, z}, n, vs, m), x), Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g), x, r, +g => p2 => r2 =>
          op.end(Me.Exp.eval(y, n, vs, u), Me.Exp.eval(z, n, vs, u), T.Exp.touches(y, n, vs, u), T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, u), T.Exp.touches(z, n, vs, m), o, v, g, x,
            exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, y, n, vs, m, u, v, p, K.and.l(Exp.low(y), Exp.low(z), lo), Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), T1(pp), t1), a),
            exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, z, n, vs, m, u, g, p2, K.and.r(Exp.low(y), Exp.low(z), lo), Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), T1(pp), t1), a), r2)))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, Both(Me.Exp.eval(Sh.Exp.ones{y}, n, vs, u), T.Exp.touches(Sh.Exp.ones{y}, n, vs, u), T.Exp.touches(Sh.Exp.ones{y}, n, vs, m), x), Me.Exp.eval(y, n, vs, m), v => Some{Me.Ones(v)}, x, h, +v => p => r =>
        ones.end(Me.Exp.eval(y, n, vs, u), T.Exp.touches(y, n, vs, u), T.Exp.touches(y, n, vs, m), v, x, exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, y, n, vs, m, u, v, p, lo, t1, a), r))
    case Sh.Exp.pick{+c, +y, +z}:
      +A = T.Exp.touches(c, n, vs, m)
      +B = T.Exp.touches(y, n, vs, m)
      +D = T.Exp.touches(z, n, vs, m)
      +A2 = T.Exp.touches(c, n, vs, u)
      +B2 = T.Exp.touches(y, n, vs, u)
      +D2 = T.Exp.touches(z, n, vs, u)
      +r1 : Xt.Subs(T.Both(B, D), T1(pp)) = Xt.subs.r(A, T.Both(B, D), T1(pp), t1)
      +l2 : Yes(Exp.low(y) && Exp.low(z)) = K.and.r(Exp.low(c), Exp.low(y) && Exp.low(z), lo)
      X.given(U32, U32, Both(Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u), T.Both(A2, T.Both(B2, D2)), T.Both(A, T.Both(B, D)), x), Me.Exp.eval(c, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)})), x, h, +v => p => r =>
        X.given(U32, U32, Both(Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u), T.Both(A2, T.Both(B2, D2)), T.Both(A, T.Both(B, D)), x), Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}), x, r, +g => p2 => r3 =>
          X.given(U32, U32, Both(Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u), T.Both(A2, T.Both(B2, D2)), T.Both(A, T.Both(B, D)), x), Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}, x, r3, +w => p3 => r4 =>
            pick.end(Me.Exp.eval(c, n, vs, u), Me.Exp.eval(y, n, vs, u), Me.Exp.eval(z, n, vs, u), A2, A, B2, B, D2, D, v, g, w, x,
              exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, c, n, vs, m, u, v, p, K.and.l(Exp.low(c), Exp.low(y) && Exp.low(z), lo), Xt.subs.l(A, T.Both(B, D), T1(pp), t1), a),
              exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, y, n, vs, m, u, g, p2, K.and.l(Exp.low(y), Exp.low(z), l2), Xt.subs.l(B, D, T1(pp), r1), a),
              exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, z, n, vs, m, u, w, p3, K.and.r(Exp.low(y), Exp.low(z), l2), Xt.subs.r(B, D, T1(pp), r1), a), r4))))

# Code
# ----

# a write of the code put{b, y, e, d} with the variables vs: x at the place v, and then the buffers z
type Put.at is Data:
  Put.at{b: U32, y: Sh.Exp, e: Sh.Exp, d: Sh.Code, n: U32, k: U32, i: U32, vs: List<&2, U32>, v: U32, x: U32, m: Mm.Buffers, z: Mm.Buffers}

def Put.b(w: Put.at) -> U32:
  match w:
    case Put.at{b, _, _, _, _, _, _, _, _, _, _, _}:
      b

def Put.y(w: Put.at) -> Sh.Exp:
  match w:
    case Put.at{_, y, _, _, _, _, _, _, _, _, _, _}:
      y

def Put.e(w: Put.at) -> Sh.Exp:
  match w:
    case Put.at{_, _, e, _, _, _, _, _, _, _, _, _}:
      e

def Put.d(w: Put.at) -> Sh.Code:
  match w:
    case Put.at{_, _, _, d, _, _, _, _, _, _, _, _}:
      d

def Put.vs(w: Put.at) -> Vs():
  match w:
    case Put.at{_, _, _, _, _, _, _, vs, _, _, _, _}:
      vs

def Put.v(w: Put.at) -> U32:
  match w:
    case Put.at{_, _, _, _, _, _, _, _, v, _, _, _}:
      v

def Put.x(w: Put.at) -> U32:
  match w:
    case Put.at{_, _, _, _, _, _, _, _, _, x, _, _}:
      x

def Put.m(w: Put.at) -> Bu():
  match w:
    case Put.at{_, _, _, _, _, _, _, _, _, _, m, _}:
      m

def Put.z(w: Put.at) -> Bu():
  match w:
    case Put.at{_, _, _, _, _, _, _, _, _, _, _, z}:
      z

# what the run knows at the write. ts has what the code behind it touches
def Put.ok(w: Put.at, +ts: Ts()) -> Data:
  match w:
    case Put.at{+b, +y, +e, +d, +n, +k, +i, +vs, +v, +x, +m, +z}:
      K.P2(Yes(Four(b)), K.P2({Me.Exp.eval(y, n, vs, m) == Some{v} : Mu()}, K.P2({Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, K.P2(St.In(T.Touch{True{}, b, v}, ts), K.P2(Xt.Subs(T.Code.touches(d, n, k, i, vs, z), ts), {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Bu()>})))))

def Out(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q: Q, r: Ms(), -tu: Ts(), -tm: Ts(), +s: Me.St) -> Data:
  Sigma<&2, &2, Bu(), u2 => K.P2({r == Some{Me.St{C.St.vs(s), u2}} : Ms()}, K.P2(Rel(pp)(q)(C.St.vs(s))(C.St.bs(s))(u2), {tu == tm : Ts()}))>

def ended(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q: Q, +vs: Vs(), +m: Bu(), +u: Bu(), +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Ms()}, +a: Rel(pp)(q)(vs)(m)(u)) -> Out(~P, ~Q, ~Rel, pp, q, Some{Me.St{vs, u}}, Nil{}, Nil{}, s):
  %Tp.some.inj(Me.St, Me.St{vs, m}, s, h) : Out(~P, ~Q, ~Rel, pp, q, Some{Me.St{vs, u}}, Nil{}, Nil{}, _)
  (u, ({==}, (a, {==})))

def grown(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q: Q, +q2: Q, +r: Ms(), +tu: Ts(), +tm: Ts(), +s: Me.St, h: Out(~P, ~Q, ~Rel, pp, q, r, tu, tm, s), f: @+u: Bu() -> Rel(pp)(q)(C.St.vs(s))(C.St.bs(s))(u) -> Rel(pp)(q2)(C.St.vs(s))(C.St.bs(s))(u)) -> Out(~P, ~Q, ~Rel, pp, q2, r, tu, tm, s):
  match h:
    case (+u2, (+e, (+a, +t))):
      (u2, (e, (f(u2)(a), t)))

def front(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, -pp: P, -q: Q, -r: Ms(), -S: Ts(), -R: Ts(), -tu: Ts(), -tm: Ts(), -s: Me.St, es: {S == R : Ts()}, h: Out(~P, ~Q, ~Rel, pp, q, r, tu, tm, s)) -> Out(~P, ~Q, ~Rel, pp, q, r, T.Both(S, tu), T.Both(R, tm), s):
  match h:
    case (+u2, (+e, (+a, +t))):
      (u2, (e, (a, two.touch(S, R, tu, tm, es, t))))

# behind an expression with the value x
def by.exp(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, -pp: P, -q: Q, -A: Mu(), -B: Mu(), -S: Ts(), -R: Ts(), -x: U32, -f: U32 -> Ms(), -gu: U32 -> Ts(), -gm: U32 -> Ts(), -s: Me.St, h: Both(A, S, R, x), eb: {B == Some{x} : Mu()}, k: Out(~P, ~Q, ~Rel, pp, q, f(x), gu(x), gm(x), s)) ->
  Out(~P, ~Q, ~Rel, pp, q, Maybe.bind(&2, U32, Me.St, A, f), T.Both(S, T.Next(A, gu)), T.Both(R, T.Next(B, gm)), s):
  (ea, es) = h
  %Equal.sym(Mu(), A, Some{x}, ea) : Out(~P, ~Q, ~Rel, pp, q, Maybe.bind(&2, U32, Me.St, _, f), T.Both(S, T.Next(_, gu)), T.Both(R, T.Next(B, gm)), s)
  %Equal.sym(Mu(), B, Some{x}, eb) : Out(~P, ~Q, ~Rel, pp, q, f(x), T.Both(S, gu(x)), T.Both(R, T.Next(_, gm)), s)
  front(~P, ~Q, ~Rel, pp, q, f(x), S, R, gu(x), gm(x), s, es, k)

def put.last(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q2: Q, +qe: Q, +W: Maybe<&2, Bu()>, +V: Maybe<&2, Bu()>, +b: U32, +v: U32, +S: Ts(), +R: Ts(), +S2: Ts(), +R2: Ts(), +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +z: Bu(), +s: Me.St, es: {S == R : Ts()}, et: {S2 == R2 : Ts()}, ez: {V == Some{z} : Maybe<&2, Bu()>},
  w: Sigma<&2, &2, Bu(), u2 => K.P2({W == Some{u2} : Maybe<&2, Bu()>}, Rel(pp)(q2)(vs)(z)(u2))>, go: @+u2: Bu() -> Rel(pp)(q2)(vs)(z)(u2) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, vs, u2), T.Code.touches(d, n, k, i, vs, u2), T.Code.touches(d, n, k, i, vs, z), s)) ->
  Out(~P, ~Q, ~Rel, pp, qe, Maybe.bind(&2, Bu(), Me.St, W, cs => Me.Code.run(d, n, k, i, vs, cs)), T.Both(S, T.Both(S2, Con{T.Touch{True{}, b, v}, T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, W), ws => cs => T.Code.touches(d, n, k, i, ws, cs))})), T.Both(R, T.Both(R2, Con{T.Touch{True{}, b, v}, T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, V), ws => cs => T.Code.touches(d, n, k, i, ws, cs))})), s):
  match w:
    case (+u2, (+ew, +a)):
      %Equal.sym(Maybe<&2, Bu()>, W, Some{u2}, ew) : Out(~P, ~Q, ~Rel, pp, qe, Maybe.bind(&2, Bu(), Me.St, _, cs => Me.Code.run(d, n, k, i, vs, cs)), T.Both(S, T.Both(S2, Con{T.Touch{True{}, b, v}, T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, _), ws => cs => T.Code.touches(d, n, k, i, ws, cs))})), T.Both(R, T.Both(R2, Con{T.Touch{True{}, b, v}, T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, V), ws => cs => T.Code.touches(d, n, k, i, ws, cs))})), s)
      %Equal.sym(Maybe<&2, Bu()>, V, Some{z}, ez) : Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, vs, u2), T.Both(S, T.Both(S2, Con{T.Touch{True{}, b, v}, T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Some{u2}), ws => cs => T.Code.touches(d, n, k, i, ws, cs))})), T.Both(R, T.Both(R2, Con{T.Touch{True{}, b, v}, T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, _), ws => cs => T.Code.touches(d, n, k, i, ws, cs))})), s)
      front(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, vs, u2), S, R, T.Both(S2, Con{T.Touch{True{}, b, v}, T.Code.touches(d, n, k, i, vs, u2)}), T.Both(R2, Con{T.Touch{True{}, b, v}, T.Code.touches(d, n, k, i, vs, z)}), s, es,
        front(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, vs, u2), S2, R2, Con{T.Touch{True{}, b, v}, T.Code.touches(d, n, k, i, vs, u2)}, Con{T.Touch{True{}, b, v}, T.Code.touches(d, n, k, i, vs, z)}, s, et,
          front(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, vs, u2), [T.Touch{True{}, b, v}], [T.Touch{True{}, b, v}], T.Code.touches(d, n, k, i, vs, u2), T.Code.touches(d, n, k, i, vs, z), s, {==}, go(u2)(a))))

def put.end(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q2: Q, +qe: Q, +A: Mu(), +B: Mu(), +A2: Mu(), +B2: Mu(), +S: Ts(), +R: Ts(), +S2: Ts(), +R2: Ts(), +b: U32, +v: U32, +x: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +z: Bu(), +s: Me.St,
  h: Both(A, S, R, v), eb: {B == Some{v} : Mu()}, h2: Both(A2, S2, R2, x), eb2: {B2 == Some{x} : Mu()}, ez: {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Bu()>},
  w: Sigma<&2, &2, Bu(), u2 => K.P2({Me.Write(u, b, v, x) == Some{u2} : Maybe<&2, Bu()>}, Rel(pp)(q2)(vs)(z)(u2))>, go: @+u2: Bu() -> Rel(pp)(q2)(vs)(z)(u2) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, vs, u2), T.Code.touches(d, n, k, i, vs, u2), T.Code.touches(d, n, k, i, vs, z), s)) ->
  Out(~P, ~Q, ~Rel, pp, qe, Maybe.bind(&2, U32, Me.St, A, +j => Maybe.bind(&2, U32, Me.St, A2, x => Maybe.bind(&2, Bu(), Me.St, Me.Write(u, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)))), T.Both(S, T.Both(S2, T.Next(A, +j => Con{T.Touch{True{}, b, j}, T.Next(A2, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}))), T.Both(R, T.Both(R2, T.Next(B, +j => Con{T.Touch{True{}, b, j}, T.Next(B2, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}))), s):
  (ea, +es) = h
  (ec, +et) = h2
  %Equal.sym(Mu(), A, Some{v}, ea) : Out(~P, ~Q, ~Rel, pp, qe, Maybe.bind(&2, U32, Me.St, _, +j => Maybe.bind(&2, U32, Me.St, A2, x => Maybe.bind(&2, Bu(), Me.St, Me.Write(u, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)))), T.Both(S, T.Both(S2, T.Next(_, +j => Con{T.Touch{True{}, b, j}, T.Next(A2, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}))), T.Both(R, T.Both(R2, T.Next(B, +j => Con{T.Touch{True{}, b, j}, T.Next(B2, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}))), s)
  %Equal.sym(Mu(), B, Some{v}, eb) : Out(~P, ~Q, ~Rel, pp, qe, Maybe.bind(&2, U32, Me.St, A2, x => Maybe.bind(&2, Bu(), Me.St, Me.Write(u, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), T.Both(S, T.Both(S2, Con{T.Touch{True{}, b, v}, T.Next(A2, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), T.Both(R, T.Both(R2, T.Next(_, +j => Con{T.Touch{True{}, b, j}, T.Next(B2, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}))), s)
  %Equal.sym(Mu(), A2, Some{x}, ec) : Out(~P, ~Q, ~Rel, pp, qe, Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Bu(), Me.St, Me.Write(u, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs))), T.Both(S, T.Both(S2, Con{T.Touch{True{}, b, v}, T.Next(_, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), T.Both(R, T.Both(R2, Con{T.Touch{True{}, b, v}, T.Next(B2, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), s)
  %Equal.sym(Mu(), B2, Some{x}, eb2) : Out(~P, ~Q, ~Rel, pp, qe, Maybe.bind(&2, Bu(), Me.St, Me.Write(u, b, v, x), cs => Me.Code.run(d, n, k, i, vs, cs)), T.Both(S, T.Both(S2, Con{T.Touch{True{}, b, v}, T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))})), T.Both(R, T.Both(R2, Con{T.Touch{True{}, b, v}, T.Next(_, x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), s)
  put.last(~P, ~Q, ~Rel, pp, q2, qe, Me.Write(u, b, v, x), Me.Write(m, b, v, x), b, v, S, R, S2, R2, d, n, k, i, vs, z, s, es, et, ez, w, go)

def by.then(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q: Q, +qe: Q, -r: Ms(), -r1: Ms(), -tu: Ts(), -tm: Ts(), -f: Vs() -> Bu() -> Ms(), -g: Vs() -> Bu() -> Ts(), -ws: Vs(), -cs: Bu(), -s: Me.St, h: Out(~P, ~Q, ~Rel, pp, q, r, tu, tm, Me.St{ws, cs}), e1: {r1 == Some{Me.St{ws, cs}} : Ms()},
  go: @+u2: Bu() -> Rel(pp)(q)(ws)(cs)(u2) -> Out(~P, ~Q, ~Rel, pp, qe, f(ws)(u2), g(ws)(u2), g(ws)(cs), s)) -> Out(~P, ~Q, ~Rel, pp, qe, Me.St.then(r, f), T.Both(tu, T.After(r, g)), T.Both(tm, T.After(r1, g)), s):
  match h:
    case (+u2, (+e, (+a, +t))):
      %Equal.sym(Ms(), r, Some{Me.St{ws, u2}}, e) : Out(~P, ~Q, ~Rel, pp, qe, Me.St.then(_, f), T.Both(tu, T.After(_, g)), T.Both(tm, T.After(r1, g)), s)
      %Equal.sym(Ms(), r1, Some{Me.St{ws, cs}}, e1) : Out(~P, ~Q, ~Rel, pp, qe, f(ws)(u2), T.Both(tu, g(ws)(u2)), T.Both(tm, T.After(_, g)), s)
      front(~P, ~Q, ~Rel, pp, qe, f(ws)(u2), tu, tm, g(ws)(u2), g(ws)(cs), s, t, go(u2)(a))

def branch(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, ~T1: P -> Ts(), +pp: P, +q: Q, b: Bool, -A: Ms(), -B: Ms(), -A2: Ms(), -B2: Ms(), -TA: Ts(), -TB: Ts(), -UA: Ts(), -UB: Ts(), +s: Me.St, h: {Bool.pick(Ms(), b, A, B) == Some{s} : Ms()}, g: Xt.Subs(Bool.pick(Ts(), b, TA, TB), T1(pp)),
  x: @+p: {A == Some{s} : Ms()} -> @+g: Xt.Subs(TA, T1(pp)) -> Out(~P, ~Q, ~Rel, pp, q, A2, UA, TA, s), y: @+p: {B == Some{s} : Ms()} -> @+g: Xt.Subs(TB, T1(pp)) -> Out(~P, ~Q, ~Rel, pp, q, B2, UB, TB, s)) ->
  Out(~P, ~Q, ~Rel, pp, q, Bool.pick(Ms(), b, A2, B2), Bool.pick(Ts(), b, UA, UB), Bool.pick(Ts(), b, TA, TB), s):
  match b:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

def put.go(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, ~T1: P -> Ts(), ~reads: @+pp: P -> @+q: Q -> @+vs: Vs() -> @+b: U32 -> @+i: U32 -> @+y: U32 -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q)(vs)(m)(u) -> Yes(Four(b)) -> St.In(T.Touch{False{}, b, i}, T1(pp)) -> Got(m, b, i, y) -> Got(u, b, i, y), ~clear: Q -> U32 -> Sh.Exp -> Q, ~puts: Q -> U32 -> Sh.Exp -> Sh.Exp -> Sh.Code -> Maybe<&2, Q>, ~meet: Q -> Q -> Q, ~sets: @+pp: P -> @+q: Q -> @+vs: Vs() -> @+m: Bu() -> @+u: Bu() -> @+i: U32 -> @+x: U32 -> @+e: Sh.Exp -> @+n: U32 -> {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>} -> Rel(pp)(q)(vs)(m)(u) -> Rel(pp)(clear(q)(i)(e))(Me.With(U32, vs, i, 0, x))(m)(u), ~one: @+pp: P -> @+q: Q -> @+q2: Q -> @+vs: Vs() -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q)(vs)(m)(u) -> Rel(pp)(meet(q)(q2))(vs)(m)(u), ~two: @+pp: P -> @+q: Q -> @+q2: Q -> @+vs: Vs() -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q2)(vs)(m)(u) -> Rel(pp)(meet(q)(q2))(vs)(m)(u), ~writes: @+pp: P -> @+q: Q -> @+q2: Q -> @+w: Put.at() -> @+u: Bu() -> Rel(pp)(q)(Put.vs(w))(Put.m(w))(u) -> {puts(q)(Put.b(w))(Put.y(w))(Put.e(w))(Put.d(w)) == Some{q2} : Maybe<&2, Q>} -> Put.ok(w, T1(pp)) -> Sigma<&2, &2, Bu(), u2 => K.P2({Me.Write(u, Put.b(w), Put.v(w), Put.x(w)) == Some{u2} : Maybe<&2, Bu()>}, Rel(pp)(q2)(Put.vs(w))(Put.z(w))(u2))>, +pp: P, +q: Q, +q2: Q, +qe: Q, +b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +v: U32, +x: U32, +m: Bu(), +u: Bu(), +z: Bu(), +s: Me.St, +a: Rel(pp)(q)(vs)(m)(u), f1: {puts(q)(b)(y)(e)(d) == Some{q2} : Maybe<&2, Q>},
  lo: Yes(Four(b)), +p: {Me.Exp.eval(y, n, vs, m) == Some{v} : Mu()}, +p2: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +p3: {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Bu()>},
  hy: Both(Me.Exp.eval(y, n, vs, u), T.Exp.touches(y, n, vs, u), T.Exp.touches(y, n, vs, m), v), he: Both(Me.Exp.eval(e, n, vs, u), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), x),
  +t: Xt.Subs(Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, T1(pp)),
  go: @+tz: Xt.Subs(T.Code.touches(d, n, k, i, vs, z), T1(pp)) -> @+u2: Bu() -> Rel(pp)(q2)(vs)(z)(u2) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, vs, u2), T.Code.touches(d, n, k, i, vs, u2), T.Code.touches(d, n, k, i, vs, z), s)) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), s):
  +tz : Xt.Subs(T.Code.touches(d, n, k, i, vs, z), T1(pp)) = Ct.subs.write(Me.Write(m, b, v, x), vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), z, T1(pp), Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), x, T1(pp), K.p2.snd(St.In(T.Touch{True{}, b, v}, T1(pp)), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), T1(pp)), t), p2), p3)
  put.end(~P, ~Q, ~Rel, pp, q2, qe, Me.Exp.eval(y, n, vs, u), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), T.Exp.touches(y, n, vs, u), T.Exp.touches(y, n, vs, m), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), b, v, x, d, n, k, i, vs, m, u, z, s, hy, p, he, p2, p3,
    writes(pp)(q)(q2)(Put.at{b, y, e, d, n, k, i, vs, v, x, m, z})(u)(a)(f1)((lo, (p, (p2, (K.p2.fst(St.In(T.Touch{True{}, b, v}, T1(pp)), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), T1(pp)), t), (tz, p3)))))), go(tz))

def cond.go(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q: Q, +q2: Q, +qe: Q, +e: Sh.Exp, +c1: Sh.Code, +c2: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +x: U32, +ws: Vs(), +cs: Bu(), +s: Me.St, +ts: Ts(), +p: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +p2: {Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)) == Some{Me.St{ws, cs}} : Ms()},
  he: Both(Me.Exp.eval(e, n, vs, u), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), x), +t: Xt.Subs(T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), ts),
  in1: @+tg: Xt.Subs(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), ts) -> Out(~P, ~Q, ~Rel, pp, q2, Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u)), Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), Me.St{ws, cs}), go: @+tg: Xt.Subs(T.Code.touches(d, n, k, i, ws, cs), ts) -> @+u2: Bu() -> Rel(pp)(q2)(ws)(cs)(u2) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, ws, u2), T.Code.touches(d, n, k, i, ws, u2), T.Code.touches(d, n, k, i, ws, cs), s)) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, m), s):
  by.exp(~P, ~Q, ~Rel, pp, qe, Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), x, +x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), s, he, p,
    by.then(~P, ~Q, ~Rel, pp, q2, qe, Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u)), Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws, cs, s, in1(Xt.subs.l(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), ts, t)), p2,
      go(Ct.subs.after(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws, cs, ts, Xt.subs.r(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), ts, t), p2))))

def pick.go(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, +pp: P, +q: Q, +q2: Q, +qe: Q, +e: Sh.Exp, +c1: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +x: U32, +ws: Vs(), +cs: Bu(), +s: Me.St, +ts: Ts(), +p: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, +p2: {Me.Code.run(c1, n, x, 0, vs, m) == Some{Me.St{ws, cs}} : Ms()},
  he: Both(Me.Exp.eval(e, n, vs, u), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), x), +t: Xt.Subs(T.Both(T.Code.touches(c1, n, x, 0, vs, m), T.After(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), ts),
  in1: @+tg: Xt.Subs(T.Code.touches(c1, n, x, 0, vs, m), ts) -> Out(~P, ~Q, ~Rel, pp, q2, Me.Code.run(c1, n, x, 0, vs, u), T.Code.touches(c1, n, x, 0, vs, u), T.Code.touches(c1, n, x, 0, vs, m), Me.St{ws, cs}), go: @+tg: Xt.Subs(T.Code.touches(d, n, k, i, ws, cs), ts) -> @+u2: Bu() -> Rel(pp)(q2)(ws)(cs)(u2) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(d, n, k, i, ws, u2), T.Code.touches(d, n, k, i, ws, u2), T.Code.touches(d, n, k, i, ws, cs), s)) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, m), s):
  by.exp(~P, ~Q, ~Rel, pp, qe, Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), x, +x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, u), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), +x => T.Both(T.Code.touches(c1, n, x, 0, vs, u), T.After(Me.Code.run(c1, n, x, 0, vs, u), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), +x => T.Both(T.Code.touches(c1, n, x, 0, vs, m), T.After(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), s, he, p,
    by.then(~P, ~Q, ~Rel, pp, q2, qe, Me.Code.run(c1, n, x, 0, vs, u), Me.Code.run(c1, n, x, 0, vs, m), T.Code.touches(c1, n, x, 0, vs, u), T.Code.touches(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws, cs, s, in1(Xt.subs.l(T.Code.touches(c1, n, x, 0, vs, m), T.After(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), ts, t)), p2,
      go(Ct.subs.after(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws, cs, ts, Xt.subs.r(T.Code.touches(c1, n, x, 0, vs, m), T.After(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), ts, t), p2))))

# LEMMA
def code(~P: Data, ~Q: Data, ~Rel: P -> Q -> Vs() -> Bu() -> Bu() -> Data, ~T1: P -> Ts(), ~reads: @+pp: P -> @+q: Q -> @+vs: Vs() -> @+b: U32 -> @+i: U32 -> @+y: U32 -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q)(vs)(m)(u) -> Yes(Four(b)) -> St.In(T.Touch{False{}, b, i}, T1(pp)) -> Got(m, b, i, y) -> Got(u, b, i, y), ~clear: Q -> U32 -> Sh.Exp -> Q, ~puts: Q -> U32 -> Sh.Exp -> Sh.Exp -> Sh.Code -> Maybe<&2, Q>, ~meet: Q -> Q -> Q, ~sets: @+pp: P -> @+q: Q -> @+vs: Vs() -> @+m: Bu() -> @+u: Bu() -> @+i: U32 -> @+x: U32 -> @+e: Sh.Exp -> @+n: U32 -> {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>} -> Rel(pp)(q)(vs)(m)(u) -> Rel(pp)(clear(q)(i)(e))(Me.With(U32, vs, i, 0, x))(m)(u), ~one: @+pp: P -> @+q: Q -> @+q2: Q -> @+vs: Vs() -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q)(vs)(m)(u) -> Rel(pp)(meet(q)(q2))(vs)(m)(u), ~two: @+pp: P -> @+q: Q -> @+q2: Q -> @+vs: Vs() -> @+m: Bu() -> @+u: Bu() -> Rel(pp)(q2)(vs)(m)(u) -> Rel(pp)(meet(q)(q2))(vs)(m)(u), ~writes: @+pp: P -> @+q: Q -> @+q2: Q -> @+w: Put.at() -> @+u: Bu() -> Rel(pp)(q)(Put.vs(w))(Put.m(w))(u) -> {puts(q)(Put.b(w))(Put.y(w))(Put.e(w))(Put.d(w)) == Some{q2} : Maybe<&2, Q>} -> Put.ok(w, T1(pp)) -> Sigma<&2, &2, Bu(), u2 => K.P2({Me.Write(u, Put.b(w), Put.v(w), Put.x(w)) == Some{u2} : Maybe<&2, Bu()>}, Rel(pp)(q2)(Put.vs(w))(Put.z(w))(u2))>, +pp: P, c: Sh.Code, +q: Q, +qe: Q, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Bu(), +u: Bu(), +s: Me.St, +h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Ms()}, +fl: {Flow(~Q, ~clear, ~puts, ~meet, c, q) == Some{qe} : Maybe<&2, Q>}, +lo: Yes(Code.low(c)), +tc: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), T1(pp)),
  +a: Rel(pp)(q)(vs)(m)(u)) -> Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(c, n, k, i, vs, u), T.Code.touches(c, n, k, i, vs, u), T.Code.touches(c, n, k, i, vs, m), s):
  match c:
    case Sh.Code.end{}:
      (%Tp.some.inj(Q, q, qe, fl) : Out(~P, ~Q, ~Rel, pp, _, Some{Me.St{vs, u}}, Nil{}, Nil{}, s); ended(~P, ~Q, ~Rel, pp, q, vs, m, u, s, h, a))
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.set{v, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.set{v, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.set{v, e, d}, n, k, i, vs, m), s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h, +x => +p => +r =>
        by.exp(~P, ~Q, ~Rel, pp, qe, Me.Exp.eval(e, n, vs, u), Me.Exp.eval(e, n, vs, m), T.Exp.touches(e, n, vs, u), T.Exp.touches(e, n, vs, m), x, x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), u), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), u), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s,
          exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, e, n, vs, m, u, x, p, K.and.l(Exp.low(e), Code.low(d), lo), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), T1(pp), tc), a), p,
          code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, d, clear(q)(v)(e), qe, n, k, i, Me.With(U32, vs, v, 0, x), m, u, s, r, fl, K.and.r(Exp.low(e), Code.low(d), lo), Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x, T1(pp), Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), T1(pp), tc), p), sets(pp)(q)(vs)(m)(u)(v)(x)(e)(n)(p)(a))))
    case Sh.Code.put{+b, +y, +e, +d}:
      +l1 : Yes(Exp.low(y) && (Exp.low(e) && Code.low(d))) = K.and.r(Four(b), Exp.low(y) && (Exp.low(e) && Code.low(d)), lo)
      +l2 : Yes(Exp.low(e) && Code.low(d)) = K.and.r(Exp.low(y), Exp.low(e) && Code.low(d), l1)
      +m1 : Xt.Subs(T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), T1(pp)) = Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), T1(pp), tc)
      X.given(Q, Q, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), s), puts(q)(b)(y)(e)(d), q2 => Flow(~Q, ~clear, ~puts, ~meet, d, q2), qe, fl, +q2 => +f1 => +f2 =>
        X.given(U32, Me.St, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), s), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Bu(), Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h, +v => +p => +r =>
          X.given(U32, Me.St, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Bu(), Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, r, +x => +p2 => +r2 =>
            X.given(Bu(), Me.St, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), s), Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, r2, +z => +p3 => +r3 =>
              put.go(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, q, q2, qe, b, y, e, d, n, k, i, vs, v, x, m, u, z, s, a, f1, K.and.l(Four(b), Exp.low(y) && (Exp.low(e) && Code.low(d)), lo), p, p2, p3,
                exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, y, n, vs, m, u, v, p, K.and.l(Exp.low(y), Exp.low(e) && Code.low(d), l1), Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), T1(pp), tc), a),
                exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, e, n, vs, m, u, x, p2, K.and.l(Exp.low(e), Code.low(d), l2), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), T1(pp), m1), a),
                Xt.subs.next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, v, T1(pp), Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Bu(), Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), T1(pp), m1), p),
                +tz => +u2 => a2 => code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, d, q2, qe, n, k, i, vs, z, u2, s, r3, f2, K.and.r(Exp.low(e), Code.low(d), l2), tz, a2))))))
    case Sh.Code.if{+e, +c1, +c2, +d}:
      +l1 : Yes(Code.low(c1) && (Code.low(c2) && Code.low(d))) = K.and.r(Exp.low(e), Code.low(c1) && (Code.low(c2) && Code.low(d)), lo)
      +l2 : Yes(Code.low(c2) && Code.low(d)) = K.and.r(Code.low(c1), Code.low(c2) && Code.low(d), l1)
      X.given(Q, Q, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, m), s), Flow(~Q, ~clear, ~puts, ~meet, c1, q), +qa => Maybe.bind(&2, Q, Q, Flow(~Q, ~clear, ~puts, ~meet, c2, q), qb => Flow(~Q, ~clear, ~puts, ~meet, d, meet(qa)(qb))), qe, fl, +qa => +f1 => +f2 =>
        X.given(Q, Q, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, m), s), Flow(~Q, ~clear, ~puts, ~meet, c2, q), qb => Flow(~Q, ~clear, ~puts, ~meet, d, meet(qa)(qb)), qe, f2, +qb => +f3 => +f4 =>
          X.given(U32, Me.St, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, m), s), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h, +x => +p => +r =>
            C.ran(Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.if{e, c1, c2, d}, n, k, i, vs, m), s), Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, r, +ws => +cs => +p2 => +r2 =>
              cond.go(~P, ~Q, ~Rel, pp, q, meet(qa)(qb), qe, e, c1, c2, d, n, k, i, vs, m, u, x, ws, cs, s, T1(pp), p, p2, exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, e, n, vs, m, u, x, p, K.and.l(Exp.low(e), Code.low(c1) && (Code.low(c2) && Code.low(d)), lo), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), T1(pp), tc), a),
                Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x, T1(pp), Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), T1(pp), tc), p),
                tg => branch(~P, ~Q, ~Rel, ~T1, pp, meet(qa)(qb), U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u), Me.St{ws, cs}, p2, tg,
                  +p3 => +t3 => grown(~P, ~Q, ~Rel, pp, qa, meet(qa)(qb), Me.Code.run(c1, n, k, i, vs, u), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c1, n, k, i, vs, m), Me.St{ws, cs}, code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, c1, q, qa, n, k, i, vs, m, u, Me.St{ws, cs}, p3, f1, K.and.l(Code.low(c1), Code.low(c2) && Code.low(d), l1), t3, a), +u3 => one(pp)(qa)(qb)(ws)(cs)(u3)),
                  +p3 => +t3 => grown(~P, ~Q, ~Rel, pp, qb, meet(qa)(qb), Me.Code.run(c2, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, m), Me.St{ws, cs}, code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, c2, q, qb, n, k, i, vs, m, u, Me.St{ws, cs}, p3, f3, K.and.l(Code.low(c2), Code.low(d), l2), t3, a), +u3 => two(pp)(qa)(qb)(ws)(cs)(u3))),
                +t4 => +u2 => +a2 => code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, d, meet(qa)(qb), qe, n, k, i, ws, cs, u2, s, r2, f4, K.and.r(Code.low(c2), Code.low(d), l2), t4, a2))))))
    case Sh.Code.switch{+e, +c1, +d}:
      +l1 : Yes(Code.low(c1) && Code.low(d)) = K.and.r(Exp.low(e), Code.low(c1) && Code.low(d), lo)
      X.given(Q, Q, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, m), s), Flow(~Q, ~clear, ~puts, ~meet, c1, q), qa => Flow(~Q, ~clear, ~puts, ~meet, d, qa), qe, fl, +qa => +f1 => +f2 =>
        X.given(U32, Me.St, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, m), s), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h, +x => +p => +r =>
          C.ran(Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, u), T.Code.touches(Sh.Code.switch{e, c1, d}, n, k, i, vs, m), s), Me.Code.run(c1, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, r, +ws => +cs => +p2 => +r2 =>
            pick.go(~P, ~Q, ~Rel, pp, q, qa, qe, e, c1, d, n, k, i, vs, m, u, x, ws, cs, s, T1(pp), p, p2, exp(~P, ~Q, ~Rel, ~T1, ~reads, pp, q, e, n, vs, m, u, x, p, K.and.l(Exp.low(e), Code.low(c1) && Code.low(d), lo), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(c1, n, x, 0, vs, m), T.After(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), T1(pp), tc), a),
              Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(c1, n, x, 0, vs, m), T.After(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x, T1(pp), Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(c1, n, x, 0, vs, m), T.After(Me.Code.run(c1, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), T1(pp), tc), p),
              +tg => code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, c1, q, qa, n, x, 0, vs, m, u, Me.St{ws, cs}, p2, f1, K.and.l(Code.low(c1), Code.low(d), l1), tg, a),
              +t4 => +u2 => +a2 => code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, d, qa, qe, n, k, i, ws, cs, u2, s, r2, f2, K.and.r(Code.low(c1), Code.low(d), l1), t4, a2)))))
    case Sh.Code.case{+c1, +c2}:
      X.given(Q, Q, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.case{c1, c2}, n, k, i, vs, u), T.Code.touches(Sh.Code.case{c1, c2}, n, k, i, vs, u), T.Code.touches(Sh.Code.case{c1, c2}, n, k, i, vs, m), s), Flow(~Q, ~clear, ~puts, ~meet, c1, q), +qa => Maybe.bind(&2, Q, Q, Flow(~Q, ~clear, ~puts, ~meet, c2, q), qb => Some{meet(qa)(qb)}), qe, fl, +qa => +f1 => +f2 =>
        X.given(Q, Q, Out(~P, ~Q, ~Rel, pp, qe, Me.Code.run(Sh.Code.case{c1, c2}, n, k, i, vs, u), T.Code.touches(Sh.Code.case{c1, c2}, n, k, i, vs, u), T.Code.touches(Sh.Code.case{c1, c2}, n, k, i, vs, m), s), Flow(~Q, ~clear, ~puts, ~meet, c2, q), qb => Some{meet(qa)(qb)}, qe, f2, +qb => +f3 => f4 =>
          (%Tp.some.inj(Q, meet(qa)(qb), qe, f4) : Out(~P, ~Q, ~Rel, pp, _, Me.Code.run(Sh.Code.case{c1, c2}, n, k, i, vs, u), T.Code.touches(Sh.Code.case{c1, c2}, n, k, i, vs, u), T.Code.touches(Sh.Code.case{c1, c2}, n, k, i, vs, m), s);
          branch(~P, ~Q, ~Rel, ~T1, pp, meet(qa)(qb), U32.is_eq(i, k), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, U32.inc(i), vs, m), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, U32.inc(i), vs, u), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, U32.inc(i), vs, m), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, U32.inc(i), vs, u), s, h, tc,
            +p3 => +t3 => grown(~P, ~Q, ~Rel, pp, qa, meet(qa)(qb), Me.Code.run(c1, n, k, i, vs, u), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c1, n, k, i, vs, m), s, code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, c1, q, qa, n, k, i, vs, m, u, s, p3, f1, K.and.l(Code.low(c1), Code.low(c2), lo), t3, a), +u3 => one(pp)(qa)(qb)(C.St.vs(s))(C.St.bs(s))(u3)),
            +p3 => +t3 => grown(~P, ~Q, ~Rel, pp, qb, meet(qa)(qb), Me.Code.run(c2, n, k, U32.inc(i), vs, u), T.Code.touches(c2, n, k, U32.inc(i), vs, u), T.Code.touches(c2, n, k, U32.inc(i), vs, m), s, code(~P, ~Q, ~Rel, ~T1, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~two, ~writes, pp, c2, q, qb, n, k, U32.inc(i), vs, m, u, s, p3, f3, K.and.r(Code.low(c1), Code.low(c2), lo), t3, a), +u3 => two(pp)(qa)(qb)(C.St.vs(s))(C.St.bs(s))(u3))))))
