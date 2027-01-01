# What one code after another one touches
# ======================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./group_turn.bend as Gt
import ./ks.bend as Ks
import ./together.bend as T

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Ts() -> Data:
  T.Touches()

def Of(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> Ts():
  T.Code.touches(c, 0, k, i, vs, v)

def Does(+c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> Data:
  {Of(Ks.Seq(c, d), k, i, vs, v) == T.Both(Of(c, k, i, vs, v), T.After(Me.Code.run(c, 0, k, i, vs, v), ws => u => Of(d, k, i, ws, u))) : Ts()}

def three(xs: Ts(), +ys: Ts(), +zs: Ts()) -> {T.Both(T.Both(xs, ys), zs) == T.Both(xs, T.Both(ys, zs)) : Ts()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Ts(), Ts(), z => Con{x, z}, T.Both(T.Both(rest, ys), zs), T.Both(rest, T.Both(ys, zs)), three(rest, ys, zs))

# a part before both sides
def front(+A: Ts(), +X: Ts(), +B: Ts(), +Z: Ts(), +e: {X == T.Both(B, Z) : Ts()}) -> {T.Both(A, X) == T.Both(T.Both(A, B), Z) : Ts()}:
  Equal.trans(Ts(), T.Both(A, X), T.Both(A, T.Both(B, Z)), T.Both(T.Both(A, B), Z), Equal.cong(Ts(), Ts(), z => T.Both(A, z), X, T.Both(B, Z), e), Equal.sym(Ts(), T.Both(T.Both(A, B), Z), T.Both(A, T.Both(B, Z)), three(A, B, Z)))

def write(m: Maybe<&2, Mm.Buffers>, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), r: @+cs: Mm.Buffers -> Does(c, d, k, i, vs, cs)) ->
  {T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), ws => cs => Of(Ks.Seq(c, d), k, i, ws, cs)) ==
    T.Both(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), ws => cs => Of(c, k, i, ws, cs)), T.After(Maybe.bind(&2, Mm.Buffers, Me.St, m, cs => Me.Code.run(c, 0, k, i, vs, cs)), ws => u => Of(d, k, i, ws, u))) : Ts()}:
  match m:
    case None{}:
      {==}
    case Some{+cs}:
      r(cs)

def put(m: Maybe<&2, U32>, m2: Maybe<&2, U32>, +b: U32, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, r: @+cs: Mm.Buffers -> Does(c, d, k, i, vs, cs)) ->
  {T.Next(m, +j => Con{T.Touch{True{}, b, j}, T.Next(m2, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Of(Ks.Seq(c, d), k, i, ws, cs)))}) ==
    T.Both(T.Next(m, +j => Con{T.Touch{True{}, b, j}, T.Next(m2, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Of(c, k, i, ws, cs)))}),
      T.After(Maybe.bind(&2, U32, Me.St, m, +j => Maybe.bind(&2, U32, Me.St, m2, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(c, 0, k, i, vs, cs)))), ws => u => Of(d, k, i, ws, u))) : Ts()}:
  match m m2:
    case None{} _:
      {==}
    case Some{+j} None{}:
      {==}
    case Some{+j} Some{+x}:
      Equal.cong(Ts(), Ts(), z => Con{T.Touch{True{}, b, j}, z}, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Of(Ks.Seq(c, d), k, i, ws, cs)),
        T.Both(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Of(c, k, i, ws, cs)), T.After(Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(c, 0, k, i, vs, cs)), ws => u => Of(d, k, i, ws, u))),
        write(Me.Write(v, b, j, x), c, d, k, i, vs, r))

def set(m: Maybe<&2, U32>, +w: U32, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, r: @+x: U32 -> Does(c, d, k, i, Me.With(U32, vs, w, 0, x), v)) ->
  {T.Next(m, x => Of(Ks.Seq(c, d), k, i, Me.With(U32, vs, w, 0, x), v)) ==
    T.Both(T.Next(m, x => Of(c, k, i, Me.With(U32, vs, w, 0, x), v)), T.After(Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(c, 0, k, i, Me.With(U32, vs, w, 0, x), v)), ws => u => Of(d, k, i, ws, u))) : Ts()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      r(x)

# behind a part that ended with m, after it touched A
def then(m: End(), +A: Ts(), +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, r: @+us: Vs() -> @+u: Mm.Buffers -> Does(c, d, k, i, us, u)) ->
  {T.Both(A, T.After(m, ws => cs => Of(Ks.Seq(c, d), k, i, ws, cs))) ==
    T.Both(T.Both(A, T.After(m, ws => cs => Of(c, k, i, ws, cs))), T.After(Me.St.then(m, us => cs => Me.Code.run(c, 0, k, i, us, cs)), ws => u => Of(d, k, i, ws, u))) : Ts()}:
  match m:
    case None{}:
      front(A, Nil{}, Nil{}, Nil{}, {==})
    case Some{Me.St{+us, +u}}:
      front(A, Of(Ks.Seq(c, d), k, i, us, u), Of(c, k, i, us, u), T.After(Me.Code.run(c, 0, k, i, us, u), ws => w => Of(d, k, i, ws, w)), r(us)(u))

def fork(m: Maybe<&2, U32>, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, r: @+us: Vs() -> @+u: Mm.Buffers -> Does(c, d, k, i, us, u)) ->
  {T.Next(m, +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), Of(a, k, i, vs, v), Of(b, k, i, vs, v)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => cs => Of(Ks.Seq(c, d), k, i, ws, cs)))) ==
    T.Both(T.Next(m, +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), Of(a, k, i, vs, v), Of(b, k, i, vs, v)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => cs => Of(c, k, i, ws, cs)))),
      T.After(Maybe.bind(&2, U32, Me.St, m, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(c, 0, k, i, us, cs))), ws => u => Of(d, k, i, ws, u))) : Ts()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), Bool.pick(Ts(), U32.is_ne(x, 0), Of(a, k, i, vs, v), Of(b, k, i, vs, v)), c, d, k, i, r)

def choice(m: Maybe<&2, U32>, +a: Sh.Code, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, r: @+us: Vs() -> @+u: Mm.Buffers -> Does(c, d, k, i, us, u)) ->
  {T.Next(m, +x => T.Both(Of(a, x, 0, vs, v), T.After(Me.Code.run(a, 0, x, 0, vs, v), ws => cs => Of(Ks.Seq(c, d), k, i, ws, cs)))) ==
    T.Both(T.Next(m, +x => T.Both(Of(a, x, 0, vs, v), T.After(Me.Code.run(a, 0, x, 0, vs, v), ws => cs => Of(c, k, i, ws, cs)))),
      T.After(Maybe.bind(&2, U32, Me.St, m, x => Me.St.then(Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(c, 0, k, i, us, cs))), ws => u => Of(d, k, i, ws, u))) : Ts()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      then(Me.Code.run(a, 0, x, 0, vs, v), Of(a, x, 0, vs, v), c, d, k, i, r)

# LAW
def seq(c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ok: Yes(Gt.Code.is_line(c))) -> Does(c, d, k, i, vs, v):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +c2}:
      +m = Me.Exp.eval(e, 0, vs, v)
      front(T.Exp.touches(e, 0, vs, v), T.Next(m, x => Of(Ks.Seq(c2, d), k, i, Me.With(U32, vs, w, 0, x), v)), T.Next(m, x => Of(c2, k, i, Me.With(U32, vs, w, 0, x), v)), T.After(Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(c2, 0, k, i, Me.With(U32, vs, w, 0, x), v)), ws => u => Of(d, k, i, ws, u)),
        set(m, w, c2, d, k, i, vs, v, x => seq(c2, d, k, i, Me.With(U32, vs, w, 0, x), v, ok)))
    case Sh.Code.put{+b, +at, +e, +c2}:
      +m = Me.Exp.eval(at, 0, vs, v)
      +n = Me.Exp.eval(e, 0, vs, v)
      +A = T.Next(m, +j => Con{T.Touch{True{}, b, j}, T.Next(n, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Of(Ks.Seq(c2, d), k, i, ws, cs)))})
      +B = T.Next(m, +j => Con{T.Touch{True{}, b, j}, T.Next(n, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Of(c2, k, i, ws, cs)))})
      +Z = T.After(Maybe.bind(&2, U32, Me.St, m, +j => Maybe.bind(&2, U32, Me.St, n, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(c2, 0, k, i, vs, cs)))), ws => u => Of(d, k, i, ws, u))
      front(T.Exp.touches(at, 0, vs, v), T.Both(T.Exp.touches(e, 0, vs, v), A), T.Both(T.Exp.touches(e, 0, vs, v), B), Z, front(T.Exp.touches(e, 0, vs, v), A, B, Z, put(m, n, b, c2, d, k, i, vs, v, cs => seq(c2, d, k, i, vs, cs, ok))))
    case Sh.Code.if{+t, +a, +b, +c2}:
      +m = Me.Exp.eval(t, 0, vs, v)
      front(T.Exp.touches(t, 0, vs, v), T.Next(m, +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), Of(a, k, i, vs, v), Of(b, k, i, vs, v)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => cs => Of(Ks.Seq(c2, d), k, i, ws, cs)))),
        T.Next(m, +x => T.Both(Bool.pick(Ts(), U32.is_ne(x, 0), Of(a, k, i, vs, v), Of(b, k, i, vs, v)), T.After(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), ws => cs => Of(c2, k, i, ws, cs)))),
        T.After(Maybe.bind(&2, U32, Me.St, m, x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, v), Me.Code.run(b, 0, k, i, vs, v)), us => cs => Me.Code.run(c2, 0, k, i, us, cs))), ws => u => Of(d, k, i, ws, u)),
        fork(m, a, b, c2, d, k, i, vs, v, us => u => seq(c2, d, k, i, us, u, ok)))
    case Sh.Code.switch{+e, +a, +c2}:
      +m = Me.Exp.eval(e, 0, vs, v)
      front(T.Exp.touches(e, 0, vs, v), T.Next(m, +x => T.Both(Of(a, x, 0, vs, v), T.After(Me.Code.run(a, 0, x, 0, vs, v), ws => cs => Of(Ks.Seq(c2, d), k, i, ws, cs)))),
        T.Next(m, +x => T.Both(Of(a, x, 0, vs, v), T.After(Me.Code.run(a, 0, x, 0, vs, v), ws => cs => Of(c2, k, i, ws, cs)))),
        T.After(Maybe.bind(&2, U32, Me.St, m, x => Me.St.then(Me.Code.run(a, 0, x, 0, vs, v), us => cs => Me.Code.run(c2, 0, k, i, us, cs))), ws => u => Of(d, k, i, ws, u)),
        choice(m, a, c2, d, k, i, vs, v, us => u => seq(c2, d, k, i, us, u, ok)))
    case Sh.Code.case{+a, +c2}:
      K.ff(Does(Sh.Code.case{a, c2}, d, k, i, vs, v), ok)

# when the first one ends
def ran(+c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +ok: Yes(Gt.Code.is_line(c)), +e: {Me.Code.run(c, 0, k, i, vs, v) == Some{Me.St{ws, u}} : End()}) -> {Of(Ks.Seq(c, d), k, i, vs, v) == T.Both(Of(c, k, i, vs, v), Of(d, k, i, ws, u)) : Ts()}:
  Equal.trans(Ts(), Of(Ks.Seq(c, d), k, i, vs, v), T.Both(Of(c, k, i, vs, v), T.After(Me.Code.run(c, 0, k, i, vs, v), a => b => Of(d, k, i, a, b))), T.Both(Of(c, k, i, vs, v), Of(d, k, i, ws, u)), seq(c, d, k, i, vs, v, ok),
    (%Equal.sym(End(), Me.Code.run(c, 0, k, i, vs, v), Some{Me.St{ws, u}}, e) : {T.Both(Of(c, k, i, vs, v), T.After(_, a => b => Of(d, k, i, a, b))) == T.Both(Of(c, k, i, vs, v), Of(d, k, i, ws, u)) : Ts()}; {==}))
