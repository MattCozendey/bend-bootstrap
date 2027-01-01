# A code without a switch does not ask for the number of the case
# ===============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/touches_seq.bend as Sq

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

def Is(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Is(d)
    case Sh.Code.put{_, _, _, d}:
      Is(d)
    case Sh.Code.if{_, a, b, d}:
      Bool.and(Is(a), Bool.and(Is(b), Is(d)))
    case Sh.Code.switch{_, _, _}:
      False{}
    case Sh.Code.case{_, _}:
      False{}

def Run(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> End():
  Me.Code.run(c, 0, k, i, vs, v)

def Same(+c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> Data:
  K.P2({Run(c, k, i, vs, v) == Run(c, 0, 0, vs, v) : End()}, {Sq.Of(c, k, i, vs, v) == Sq.Of(c, 0, 0, vs, v) : T.Touches()})

def Set.run(+m: Mu(), +w: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> End():
  Maybe.bind(&2, U32, Me.St, m, x => Run(d, k, i, Me.With(U32, vs, w, 0, x), v))

def Set.of(+m: Mu(), +w: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Next(m, x => Sq.Of(d, k, i, Me.With(U32, vs, w, 0, x), v))

def both(+A: T.Touches(), +x: End(), +y: End(), +a: T.Touches(), +b: T.Touches(), h: K.P2({x == y : End()}, {a == b : T.Touches()})) -> K.P2({x == y : End()}, {T.Both(A, a) == T.Both(A, b) : T.Touches()}):
  match h:
    case Tuple{+p, +q}:
      (p, Equal.cong(T.Touches(), T.Touches(), z => T.Both(A, z), a, b, q))

def set(m: Mu(), +w: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, r: @+us: Vs() -> @+u: Mm.Buffers -> Same(d, k, i, us, u)) -> K.P2({Set.run(m, w, d, k, i, vs, v) == Set.run(m, w, d, 0, 0, vs, v) : End()}, {Set.of(m, w, d, k, i, vs, v) == Set.of(m, w, d, 0, 0, vs, v) : T.Touches()}):
  match m:
    case None{}:
      ({==}, {==})
    case Some{+x}:
      r(Me.With(U32, vs, w, 0, x))(v)

def Cs() -> Data:
  Maybe<&2, Mm.Buffers>

def write(m: Cs(), +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), r: @+us: Vs() -> @+u: Mm.Buffers -> Same(d, k, i, us, u)) ->
  K.P2({Maybe.bind(&2, Mm.Buffers, Me.St, m, cs => Run(d, k, i, vs, cs)) == Maybe.bind(&2, Mm.Buffers, Me.St, m, cs => Run(d, 0, 0, vs, cs)) : End()},
    {T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), ws => cs => Sq.Of(d, k, i, ws, cs)) == T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), ws => cs => Sq.Of(d, 0, 0, ws, cs)) : T.Touches()}):
  match m:
    case None{}:
      ({==}, {==})
    case Some{+u}:
      r(vs)(u)

def Put.run(+m: Mu(), +n: Mu(), +b: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> End():
  Maybe.bind(&2, U32, Me.St, m, +j => Maybe.bind(&2, U32, Me.St, n, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Run(d, k, i, vs, cs))))

def Put.of(+m: Mu(), +n: Mu(), +b: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Next(m, +j => Con{T.Touch{True{}, b, j}, T.Next(n, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => Sq.Of(d, k, i, ws, cs)))})

def front(+t: T.Touch, +x: End(), +y: End(), +a: T.Touches(), +b: T.Touches(), h: K.P2({x == y : End()}, {a == b : T.Touches()})) -> K.P2({x == y : End()}, {Con{t, a} == Con{t, b} : T.Touches()}):
  match h:
    case Tuple{+p, +q}:
      (p, Equal.cong(T.Touches(), T.Touches(), z => Con{t, z}, a, b, q))

def put(m: Mu(), n: Mu(), +b: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, r: @+us: Vs() -> @+u: Mm.Buffers -> Same(d, k, i, us, u)) -> K.P2({Put.run(m, n, b, d, k, i, vs, v) == Put.run(m, n, b, d, 0, 0, vs, v) : End()}, {Put.of(m, n, b, d, k, i, vs, v) == Put.of(m, n, b, d, 0, 0, vs, v) : T.Touches()}):
  match m n:
    case None{} _:
      ({==}, {==})
    case Some{+j} None{}:
      ({==}, {==})
    case Some{+j} Some{+x}:
      +q = Me.Write(v, b, j, x)
      front(T.Touch{True{}, b, j}, Maybe.bind(&2, Mm.Buffers, Me.St, q, cs => Run(d, k, i, vs, cs)), Maybe.bind(&2, Mm.Buffers, Me.St, q, cs => Run(d, 0, 0, vs, cs)),
        T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, q), ws => cs => Sq.Of(d, k, i, ws, cs)), T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, q), ws => cs => Sq.Of(d, 0, 0, ws, cs)), write(q, d, k, i, vs, r))

def then(m: End(), +d: Sh.Code, +k: U32, +i: U32, r: @+us: Vs() -> @+u: Mm.Buffers -> Same(d, k, i, us, u)) ->
  K.P2({Me.St.then(m, ws => cs => Run(d, k, i, ws, cs)) == Me.St.then(m, ws => cs => Run(d, 0, 0, ws, cs)) : End()}, {T.After(m, ws => cs => Sq.Of(d, k, i, ws, cs)) == T.After(m, ws => cs => Sq.Of(d, 0, 0, ws, cs)) : T.Touches()}):
  match m:
    case None{}:
      ({==}, {==})
    case Some{Me.St{+ws, +u}}:
      r(ws)(u)

def Arm.run(+y: Bool, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> End():
  Bool.pick(End(), y, Run(a, k, i, vs, v), Run(b, k, i, vs, v))

def Arm.of(+y: Bool, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  Bool.pick(T.Touches(), y, Sq.Of(a, k, i, vs, v), Sq.Of(b, k, i, vs, v))

def arm(y: Bool, +a: Sh.Code, +b: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, f: Same(a, k, i, vs, v), g: Same(b, k, i, vs, v)) -> K.P2({Arm.run(y, a, b, k, i, vs, v) == Arm.run(y, a, b, 0, 0, vs, v) : End()}, {Arm.of(y, a, b, k, i, vs, v) == Arm.of(y, a, b, 0, 0, vs, v) : T.Touches()}):
  match y:
    case True{}:
      f
    case False{}:
      g

def If.run(+y: Bool, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> End():
  Me.St.then(Arm.run(y, a, b, k, i, vs, v), ws => cs => Run(d, k, i, ws, cs))

def If.of(+y: Bool, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers) -> T.Touches():
  T.Both(Arm.of(y, a, b, k, i, vs, v), T.After(Arm.run(y, a, b, k, i, vs, v), ws => cs => Sq.Of(d, k, i, ws, cs)))

def arms(+y: Bool, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, h: K.P2({Arm.run(y, a, b, k, i, vs, v) == Arm.run(y, a, b, 0, 0, vs, v) : End()}, {Arm.of(y, a, b, k, i, vs, v) == Arm.of(y, a, b, 0, 0, vs, v) : T.Touches()}), r: @+us: Vs() -> @+u: Mm.Buffers -> Same(d, k, i, us, u)) ->
  K.P2({If.run(y, a, b, d, k, i, vs, v) == If.run(y, a, b, d, 0, 0, vs, v) : End()}, {If.of(y, a, b, d, k, i, vs, v) == If.of(y, a, b, d, 0, 0, vs, v) : T.Touches()}):
  match h:
    case Tuple{+p, +q}:
      %Equal.sym(End(), Arm.run(y, a, b, k, i, vs, v), Arm.run(y, a, b, 0, 0, vs, v), p) : K.P2({Me.St.then(_, ws => cs => Run(d, k, i, ws, cs)) == If.run(y, a, b, d, 0, 0, vs, v) : End()}, {T.Both(Arm.of(y, a, b, k, i, vs, v), T.After(_, ws => cs => Sq.Of(d, k, i, ws, cs))) == If.of(y, a, b, d, 0, 0, vs, v) : T.Touches()})
      %Equal.sym(T.Touches(), Arm.of(y, a, b, k, i, vs, v), Arm.of(y, a, b, 0, 0, vs, v), q) : K.P2({Me.St.then(Arm.run(y, a, b, 0, 0, vs, v), ws => cs => Run(d, k, i, ws, cs)) == If.run(y, a, b, d, 0, 0, vs, v) : End()}, {T.Both(_, T.After(Arm.run(y, a, b, 0, 0, vs, v), ws => cs => Sq.Of(d, k, i, ws, cs))) == If.of(y, a, b, d, 0, 0, vs, v) : T.Touches()})
      +m = Arm.run(y, a, b, 0, 0, vs, v)
      both(Arm.of(y, a, b, 0, 0, vs, v), Me.St.then(m, ws => cs => Run(d, k, i, ws, cs)), Me.St.then(m, ws => cs => Run(d, 0, 0, ws, cs)), T.After(m, ws => cs => Sq.Of(d, k, i, ws, cs)), T.After(m, ws => cs => Sq.Of(d, 0, 0, ws, cs)), then(m, d, k, i, r))

def fork(m: Mu(), +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, f: Same(a, k, i, vs, v), g: Same(b, k, i, vs, v), r: @+us: Vs() -> @+u: Mm.Buffers -> Same(d, k, i, us, u)) ->
  K.P2({Maybe.bind(&2, U32, Me.St, m, x => If.run(U32.is_ne(x, 0), a, b, d, k, i, vs, v)) == Maybe.bind(&2, U32, Me.St, m, x => If.run(U32.is_ne(x, 0), a, b, d, 0, 0, vs, v)) : End()},
    {T.Next(m, +x => If.of(U32.is_ne(x, 0), a, b, d, k, i, vs, v)) == T.Next(m, +x => If.of(U32.is_ne(x, 0), a, b, d, 0, 0, vs, v)) : T.Touches()}):
  match m:
    case None{}:
      ({==}, {==})
    case Some{+x}:
      arms(U32.is_ne(x, 0), a, b, d, k, i, vs, v, arm(U32.is_ne(x, 0), a, b, k, i, vs, v, f, g), r)

# LEMMA
def flat(c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +v: Mm.Buffers, +ok: Yes(Is(c))) -> Same(c, k, i, vs, v):
  match c:
    case Sh.Code.end{}:
      ({==}, {==})
    case Sh.Code.set{+w, +e, +d}:
      +m = Me.Exp.eval(e, 0, vs, v)
      both(T.Exp.touches(e, 0, vs, v), Set.run(m, w, d, k, i, vs, v), Set.run(m, w, d, 0, 0, vs, v), Set.of(m, w, d, k, i, vs, v), Set.of(m, w, d, 0, 0, vs, v), set(m, w, d, k, i, vs, v, +us => +u => flat(d, k, i, us, u, ok)))
    case Sh.Code.put{+b, +at, +e, +d}:
      +m = Me.Exp.eval(at, 0, vs, v)
      +n = Me.Exp.eval(e, 0, vs, v)
      +y = Put.of(m, n, b, d, k, i, vs, v)
      +z = Put.of(m, n, b, d, 0, 0, vs, v)
      both(T.Exp.touches(at, 0, vs, v), Put.run(m, n, b, d, k, i, vs, v), Put.run(m, n, b, d, 0, 0, vs, v), T.Both(T.Exp.touches(e, 0, vs, v), y), T.Both(T.Exp.touches(e, 0, vs, v), z),
        both(T.Exp.touches(e, 0, vs, v), Put.run(m, n, b, d, k, i, vs, v), Put.run(m, n, b, d, 0, 0, vs, v), y, z, put(m, n, b, d, k, i, vs, v, +us => +u => flat(d, k, i, us, u, ok))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +m = Me.Exp.eval(t, 0, vs, v)
      +o2 = K.and.r(Is(a), Bool.and(Is(b), Is(d)), ok)
      both(T.Exp.touches(t, 0, vs, v), Maybe.bind(&2, U32, Me.St, m, x => If.run(U32.is_ne(x, 0), a, b, d, k, i, vs, v)), Maybe.bind(&2, U32, Me.St, m, x => If.run(U32.is_ne(x, 0), a, b, d, 0, 0, vs, v)),
        T.Next(m, +x => If.of(U32.is_ne(x, 0), a, b, d, k, i, vs, v)), T.Next(m, +x => If.of(U32.is_ne(x, 0), a, b, d, 0, 0, vs, v)),
        fork(m, a, b, d, k, i, vs, v, flat(a, k, i, vs, v, K.and.l(Is(a), Bool.and(Is(b), Is(d)), ok)), flat(b, k, i, vs, v, K.and.l(Is(b), Is(d), o2)), +us => +u => flat(d, k, i, us, u, K.and.r(Is(b), Is(d), o2))))
    case Sh.Code.switch{_, _, _}:
      K.ff(Same(c, k, i, vs, v), ok)
    case Sh.Code.case{_, _}:
      K.ff(Same(c, k, i, vs, v), ok)
