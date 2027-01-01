# The words of control where a turn puts its value
# ================================================
#
# When a turn of the machine ends, and touches only what it may (./may_loose.bend), then it may write the two words, or four, in which it puts what its operation gives: it wrote them.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./bulk_slide.bend as Bs
import ./known_roads.bend as Kr
import ./ks.bend as Ks
import ./may_loose.bend as Ls
import ./width.bend as Wd
import ./together.bend as T
import ./touches_seq.bend as Sq
import ./turn_ops.bend as To

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

def Mu() -> Data:
  Maybe<&2, U32>

def Var(+vs: Vs(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Mu()}

def May(+two: U32, +ts: T.Touches()) -> Data:
  Yes(Ls.Touches.may(two, ts))

def Ends(+c: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +s: Me.St) -> Data:
  {Me.Code.run(c, 0, 0, 0, vs, v) == Some{s} : End()}

# a list of two parts
def may.l(xs: T.Touches(), +ys: T.Touches(), +two: U32, h: May(two, T.Both(xs, ys))) -> May(two, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +h0 = h
      K.and.i(Ls.Touch.may(two, t), Ls.Touches.may(two, rest), K.and.l(Ls.Touch.may(two, t), Ls.Touches.may(two, T.Both(rest, ys)), h0), may.l(rest, ys, two, K.and.r(Ls.Touch.may(two, t), Ls.Touches.may(two, T.Both(rest, ys)), h0)))

def may.r(xs: T.Touches(), +ys: T.Touches(), +two: U32, h: May(two, T.Both(xs, ys))) -> May(two, ys):
  match xs:
    case Nil{}:
      h
    case Con{+t, +rest}:
      may.r(rest, ys, two, K.and.r(Ls.Touch.may(two, t), Ls.Touches.may(two, T.Both(rest, ys)), h))

def may.after(+m: End(), -f: Vs() -> Mm.Buffers -> T.Touches(), +two: U32, +us: Vs(), +u: Mm.Buffers, +e: {m == Some{Me.St{us, u}} : End()}, h: May(two, T.After(m, f))) -> May(two, f(us)(u)):
  (%e : May(two, T.After(_, f)); h)

# One step of a code
# ------------------

def Next(+d: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St) -> Data:
  K.P2(Ends(d, vs, v, s), May(two, Sq.Of(d, 0, 0, vs, v)))

def set(+w: U32, +e: Sh.Exp, +d: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +x: U32, +p: {Me.Exp.eval(e, 0, vs, v) == Some{x} : Mu()}, h: Next(Sh.Code.set{w, e, d}, two, vs, v, s)) -> Next(d, two, Me.With(U32, vs, w, 0, x), v, s):
  match h:
    case Tuple{+r, +m}:
      ((%p : {Maybe.bind(&2, U32, Me.St, _, x => Me.Code.run(d, 0, 0, 0, Me.With(U32, vs, w, 0, x), v)) == Some{s} : End()}; r),
        (%p : May(two, T.Next(_, x => Sq.Of(d, 0, 0, Me.With(U32, vs, w, 0, x), v))); may.r(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => Sq.Of(d, 0, 0, Me.With(U32, vs, w, 0, x), v)), two, m)))

def Tail(+e: Sh.Exp, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +j: U32) -> T.Touches():
  T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, 0, j, x)), ws => cs => Sq.Of(d, 0, 0, ws, cs)))

def Wrote(+d: Sh.Code, +two: U32, +vs: Vs(), +s: Me.St, +j: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, y => K.P2(Yes(Ls.Writes(two, j)), Next(d, two, vs, y, s))>

def put.tail(+e: Sh.Exp, +d: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +j: U32, +x: U32, +y: Mm.Buffers, +p2: {Me.Exp.eval(e, 0, vs, v) == Some{x} : Mu()}, +p3: {Me.Write(v, 0, j, x) == Some{y} : Maybe<&2, Mm.Buffers>}, m: May(two, Tail(e, d, vs, v, j))) -> May(two, Sq.Of(d, 0, 0, vs, y)):
  %p3 : May(two, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), ws => cs => Sq.Of(d, 0, 0, ws, cs)))
  %p2 : May(two, T.Next(_, x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, 0, j, x)), ws => cs => Sq.Of(d, 0, 0, ws, cs))))
  m

def put.run(+at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +j: U32, +p: {Me.Exp.eval(at, 0, vs, v) == Some{j} : Mu()}, r: Ends(Sh.Code.put{0, at, e, d}, vs, v, s)) -> {Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, 0, j, x), y => Me.Code.run(d, 0, 0, 0, vs, y))) == Some{s} : End()}:
  %p : {Maybe.bind(&2, U32, Me.St, _, +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, 0, j, x), y => Me.Code.run(d, 0, 0, 0, vs, y)))) == Some{s} : End()}
  r

def put.may(+at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +j: U32, +p: {Me.Exp.eval(at, 0, vs, v) == Some{j} : Mu()}, m: May(two, Sq.Of(Sh.Code.put{0, at, e, d}, 0, 0, vs, v))) -> Yes(Ls.Writes(two, j) && Ls.Touches.may(two, Tail(e, d, vs, v, j))):
  %p : May(two, T.Next(_, +j => Con{T.Touch{True{}, 0, j}, Tail(e, d, vs, v, j)}))
  may.r(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(at, 0, vs, v), +j => Con{T.Touch{True{}, 0, j}, Tail(e, d, vs, v, j)}), two, may.r(T.Exp.touches(at, 0, vs, v), T.Both(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(at, 0, vs, v), +j => Con{T.Touch{True{}, 0, j}, Tail(e, d, vs, v, j)})), two, m))

def put(+at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +j: U32, +p: {Me.Exp.eval(at, 0, vs, v) == Some{j} : Mu()}, h: Next(Sh.Code.put{0, at, e, d}, two, vs, v, s)) -> Wrote(d, two, vs, s, j):
  match h:
    case Tuple{+r, +m}:
      +m3 = put.may(at, e, d, two, vs, v, j, p, m)
      X.given(U32, Me.St, Wrote(d, two, vs, s, j), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, 0, j, x), y => Me.Code.run(d, 0, 0, 0, vs, y)), s, put.run(at, e, d, vs, v, s, j, p, r),
        +x => +p2 => +r3 => X.given(Mm.Buffers, Me.St, Wrote(d, two, vs, s, j), Me.Write(v, 0, j, x), y => Me.Code.run(d, 0, 0, 0, vs, y), s, r3,
          +y => +p3 => +r4 => (y, (K.and.l(Ls.Writes(two, j), Ls.Touches.may(two, Tail(e, d, vs, v, j)), m3), (r4, put.tail(e, d, two, vs, v, j, x, y, p2, p3, K.and.r(Ls.Writes(two, j), Ls.Touches.may(two, Tail(e, d, vs, v, j)), m3)))))))

# the arm of a test that holds, and nothing behind it
def yes(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +x: U32, +p: {Me.Exp.eval(t, 0, vs, v) == Some{x} : Mu()}, +q: Yes(U32.is_ne(x, 0)), h: Next(Sh.Code.if{t, a, b, Sh.Code.end{}}, two, vs, v, s)) -> Next(a, two, vs, v, s):
  match h:
    case Tuple{+r, +m}:
      ((%Wd.end(Me.Code.run(a, 0, 0, 0, vs, v)) : {_ == Some{s} : End()}; (%q : {Me.St.then(Bool.pick(End(), _, Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(Sh.Code.end{}, 0, 0, 0, ws, cs)) == Some{s} : End()};
        (%p : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(End(), U32.is_ne(y, 0), Me.Code.run(a, 0, 0, 0, vs, v), Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(Sh.Code.end{}, 0, 0, 0, ws, cs))) == Some{s} : End()}; r))),
        may.l(Sq.Of(a, 0, 0, vs, v), T.After(Me.Code.run(a, 0, 0, 0, vs, v), ws => cs => Sq.Of(Sh.Code.end{}, 0, 0, ws, cs)), two, may.r(T.Exp.touches(t, 0, vs, v), T.Both(Sq.Of(a, 0, 0, vs, v), T.After(Me.Code.run(a, 0, 0, 0, vs, v), ws => cs => Sq.Of(Sh.Code.end{}, 0, 0, ws, cs))), two,
          (%To.fork.yes(t, a, b, Sh.Code.end{}, vs, v, x, p, q) : May(two, _); m))))

# the second arm of a test that does not hold
def no(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +x: U32, +p: {Me.Exp.eval(t, 0, vs, v) == Some{x} : Mu()}, +q: {U32.is_ne(x, 0) == False{} : Bool}, h: Next(Sh.Code.if{t, a, b, d}, two, vs, v, s)) -> Sigma<&2, &2, Me.St, z => Next(b, two, vs, v, z)>:
  match h:
    case Tuple{+r, +m}:
      +R = T.After(Me.Code.run(b, 0, 0, 0, vs, v), ws => cs => Sq.Of(d, 0, 0, ws, cs))
      C.ran(Sigma<&2, &2, Me.St, z => Next(b, two, vs, v, z)>, Me.Code.run(b, 0, 0, 0, vs, v), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs), s, (%To.run.no(t, a, b, d, vs, v, x, p, q) : {_ == Some{s} : End()}; r),
        +us => +u => +e => _r => (Me.St{us, u}, (e, may.l(Sq.Of(b, 0, 0, vs, v), R, two, may.r(T.Exp.touches(t, 0, vs, v), T.Both(Sq.Of(b, 0, 0, vs, v), R), two, (%To.fork.no(t, a, b, d, vs, v, x, p, q) : May(two, _); m))))))

# nothing in the first arm
def skip(+t: Sh.Exp, +b: Sh.Code, +d: Sh.Code, +two: U32, +vs: Vs(), +v: Mm.Buffers, +s: Me.St, +x: U32, +p: {Me.Exp.eval(t, 0, vs, v) == Some{x} : Mu()}, +q: Yes(U32.is_ne(x, 0)), h: Next(Sh.Code.if{t, Sh.Code.end{}, b, d}, two, vs, v, s)) -> Next(d, two, vs, v, s):
  match h:
    case Tuple{+r, +m}:
      ((%q : {Me.St.then(Bool.pick(End(), _, Some{Me.St{vs, v}}, Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs)) == Some{s} : End()};
        (%p : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(End(), U32.is_ne(y, 0), Some{Me.St{vs, v}}, Me.Code.run(b, 0, 0, 0, vs, v)), ws => cs => Me.Code.run(d, 0, 0, 0, ws, cs))) == Some{s} : End()}; r)),
        may.r(T.Exp.touches(t, 0, vs, v), Sq.Of(d, 0, 0, vs, v), two, (%To.fork.yes(t, Sh.Code.end{}, b, d, vs, v, x, p, q) : May(two, _); m)))

# Where the value goes
# --------------------

# the word of the local d of the frame to
def Spot(+to: U32, +d: U32) -> U32:
  U32.add(U32.add(to, d), U32.add(to, d))

def Two(+two: U32, +j: U32) -> Data:
  K.P2(Yes(Ls.Writes(two, j)), Yes(Ls.Writes(two, U32.add(j, 1))))

def Four(+two: U32, +j: U32, +more: Bool) -> Data:
  Bool.pick(Data, more, K.P2(Yes(Ls.Writes(two, U32.add(j, 2))), Yes(Ls.Writes(two, U32.add(j, 3)))), Unit)

def spot(+to: U32, +d: U32, +ws: Vs(), +w: Mm.Buffers, +a: Var(ws, Ma.To(), to), +b: Var(ws, Ma.PD(), d)) -> {Me.Exp.eval(Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), 0, ws, w) == Some{Spot(to, d)} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, ws, Ma.To(), 0), Some{to}, a) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +x => Maybe.bind(&2, U32, U32, Me.At(U32, ws, Ma.PD(), 0), y => Me.Bin.eval(Sh.Bin.add{}, x, y))), +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1)) == Some{Spot(to, d)} : Mu()}
  %Equal.sym(Mu(), Me.At(U32, ws, Ma.PD(), 0), Some{d}, b) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, y => Me.Bin.eval(Sh.Bin.add{}, to, y)), +x => Me.Bin.eval(Sh.Bin.shl{}, x, 1)) == Some{Spot(to, d)} : Mu()}
  Kr.shl.one(U32.add(to, d))

def past(+ws: Vs(), +w: Mm.Buffers, +j: U32, +n: U32, +e: Var(ws, Ma.U(), j)) -> {Me.Exp.eval(Ma.Add(Ma.V(Ma.U()), Ma.K(n)), 0, ws, w) == Some{U32.add(j, n)} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, ws, Ma.U(), 0), Some{j}, e) : {Maybe.bind(&2, U32, U32, _, +x => Me.Bin.eval(Sh.Bin.add{}, x, n)) == Some{U32.add(j, n)} : Mu()}
  {==}

def More() -> Sh.Code:
  Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End()))

def more.both(+two: U32, +ws: Vs(), +s: Me.St, +j: U32, +a: Yes(Ls.Writes(two, U32.add(j, 2))), h: Sigma<&2, &2, Mm.Buffers, y => K.P2(Yes(Ls.Writes(two, U32.add(j, 3))), Next(Ma.End(), two, ws, y, s))>) -> Four(two, j, True{}):
  match h:
    case Tuple{_, Tuple{+b, _}}:
      (a, b)

def more.of(+two: U32, +ws: Vs(), +s: Me.St, +j: U32, +e: Var(ws, Ma.U(), j), h: Sigma<&2, &2, Mm.Buffers, y => K.P2(Yes(Ls.Writes(two, U32.add(j, 2))), Next(Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End()), two, ws, y, s))>) -> Four(two, j, True{}):
  match h:
    case Tuple{+y, Tuple{+a, +g}}:
      more.both(two, ws, s, j, a, put(Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End(), two, ws, y, s, U32.add(j, 3), past(ws, y, j, 3, e), g))

def more(z: Bool, +two: U32, +ws: Vs(), +w: Mm.Buffers, +s: Me.St, +j: U32, +many: U32, +q: {U32.is_eq(many, 2) == z : Bool}, +e: Var(ws, Ma.U(), j), +m: Var(ws, Ma.Many.var(), many), h: Next(Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), More(), Ma.End(), Ma.End()}, two, ws, w, s)) -> Four(two, j, z):
  match z:
    case False{}:
      Unit{}
    case True{}:
      more.of(two, ws, s, j, e, put(Ma.Add(Ma.V(Ma.U()), Ma.K(2)), Ma.Y(), Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(3)), Ma.YH(), Ma.End()), two, ws, w, s, U32.add(j, 2), past(ws, w, j, 2, e),
        yes(Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), More(), Ma.End(), two, ws, w, s, 1, (%Equal.sym(Mu(), Me.At(U32, ws, Ma.Many.var(), 0), Some{many}, m) : {Maybe.bind(&2, U32, U32, _, +x => Me.Bin.eval(Sh.Bin.eq{}, x, 2)) == Some{1} : Mu()};
          (%Equal.sym(Bool, U32.is_eq(many, 2), True{}, q) : {Some{Me.Bit(_)} == Some{1} : Mu()}; {==})), {==}, h)))

def Rest1() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Many.var()), Ma.K(2)), More(), Ma.End(), Ma.End()}

def Rest2() -> Sh.Code:
  Ma.Put(0, Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Rest1())

def Gives(+two: U32, +j: U32, +many: U32) -> Data:
  K.P2(Two(two, j), Four(two, j, U32.is_eq(many, 2)))

def two.of(+two: U32, +ws: Vs(), +s: Me.St, +j: U32, +many: U32, +e: Var(ws, Ma.U(), j), +m: Var(ws, Ma.Many.var(), many), +a: Yes(Ls.Writes(two, j)), h: Sigma<&2, &2, Mm.Buffers, y => K.P2(Yes(Ls.Writes(two, U32.add(j, 1))), Next(Rest1(), two, ws, y, s))>) -> Gives(two, j, many):
  match h:
    case Tuple{+y, Tuple{+b, +g}}:
      ((a, b), more(U32.is_eq(many, 2), two, ws, y, s, j, many, {==}, e, m, g))

def one.of(+two: U32, +ws: Vs(), +s: Me.St, +j: U32, +many: U32, +e: Var(ws, Ma.U(), j), +m: Var(ws, Ma.Many.var(), many), h: Sigma<&2, &2, Mm.Buffers, y => K.P2(Yes(Ls.Writes(two, j)), Next(Rest2(), two, ws, y, s))>) -> Gives(two, j, many):
  match h:
    case Tuple{+y, Tuple{+a, +g}}:
      two.of(two, ws, s, j, many, e, m, a, put(Ma.Add(Ma.V(Ma.U()), Ma.K(1)), Ma.V(Ma.RH()), Rest1(), two, ws, y, s, U32.add(j, 1), past(ws, y, j, 1, e), g))

def Store() -> Sh.Code:
  Ma.Put(0, Ma.V(Ma.U()), Ma.V(Ma.RL()), Rest2())

def Put() -> Sh.Code:
  Ma.Let(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Store())

def given(+two: U32, +ws: Vs(), +w: Mm.Buffers, +s: Me.St, +to: U32, +d: U32, +many: U32, +u: U32, +a: Var(ws, Ma.To(), to), +b: Var(ws, Ma.PD(), d), +m: Var(ws, Ma.Many.var(), many), +hu: Var(ws, Ma.U(), u), +q: Yes(U32.is_ne(many, 0)), h: Next(Ma.Given(), two, ws, w, s)) -> Gives(two, Spot(to, d), many):
  +j = Spot(to, d)
  +xs = Me.With(U32, ws, Ma.U(), 0, j)
  +e = Bs.with.same(ws, Ma.U(), 0, j, u, hu)
  +m2 = {Equal.trans(Mu(), Me.At(U32, xs, Ma.Many.var(), 0), Me.At(U32, ws, Ma.Many.var(), 0), Some{many}, Bs.with.other(ws, Ma.U(), Ma.Many.var(), 0, j, {==}), m) : Var(xs, Ma.Many.var(), many)}
  one.of(two, xs, s, j, many, e, m2, put(Ma.V(Ma.U()), Ma.V(Ma.RL()), Rest2(), two, xs, w, s, j, e, set(Ma.U(), Ma.Shl(Ma.Add(Ma.V(Ma.To()), Ma.V(Ma.PD())), 1), Store(), two, ws, w, s, j, spot(to, d, ws, w, a, b), yes(Ma.V(Ma.Many.var()), Put(), Ma.End(), two, ws, w, s, many, m, q, h))))

# an operation from 6 on that is none on floats
def Is.op(+c: U32) -> Bool:
  Bool.not(U32.is_lt(U32.and(c, 127), 6)) && U32.is_lt(U32.and(c, 127), 71)

def below(+ws: Vs(), +w: Mm.Buffers, +c: U32, +n: U32, +h: Var(ws, Ma.Code(), c)) -> {Me.Exp.eval(Ma.Lt(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), Ma.K(n)), 0, ws, w) == Some{Me.Bit(U32.is_lt(U32.and(c, 127), n))} : Mu()}:
  %Equal.sym(Mu(), Me.At(U32, ws, Ma.Code(), 0), Some{c}, h) : {Maybe.bind(&2, U32, U32, Maybe.bind(&2, U32, U32, _, +x => Me.Bin.eval(Sh.Bin.and{}, x, 127)), +x => Me.Bin.eval(Sh.Bin.lt{}, x, n)) == Some{Me.Bit(U32.is_lt(U32.and(c, 127), n))} : Mu()}
  {==}

def bit.no(b: Bool, h: Yes(Bool.not(b))) -> {U32.is_ne(Me.Bit(b), 0) == False{} : Bool}:
  match b:
    case True{}:
      K.ff({U32.is_ne(Me.Bit(True{}), 0) == False{} : Bool}, h)
    case False{}:
      {==}

def bit.yes(b: Bool, h: Yes(b)) -> Yes(U32.is_ne(Me.Bit(b), 0)):
  match b:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(U32.is_ne(Me.Bit(False{}), 0)), h)

def in.middle(+two: U32, +ws: Vs(), +w: Mm.Buffers, +c: U32, +hc: Var(ws, Ma.Code(), c), +q: Yes(U32.is_lt(U32.and(c, 127), 71)), h: Sigma<&2, &2, Me.St, z => Next(Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, two, ws, w, z)>) -> Sigma<&2, &2, Me.St, z => Next(Ma.Given(), two, ws, w, z)>:
  match h:
    case Tuple{+z, +g}:
      (z, skip(Ks.Tested.e2(), Ma.Floats(), Ma.Given(), two, ws, w, z, Me.Bit(U32.is_lt(U32.and(c, 127), 71)), below(ws, w, c, 71, hc), bit.yes(U32.is_lt(U32.and(c, 127), 71), q), g))

def last(+two: U32, +ws: Vs(), +w: Mm.Buffers, +to: U32, +d: U32, +many: U32, +u: U32, +a: Var(ws, Ma.To(), to), +b: Var(ws, Ma.PD(), d), +m: Var(ws, Ma.Many.var(), many), +hu: Var(ws, Ma.U(), u), +q: Yes(U32.is_ne(many, 0)), h: Sigma<&2, &2, Me.St, z => Next(Ma.Given(), two, ws, w, z)>) -> Gives(two, Spot(to, d), many):
  match h:
    case Tuple{+z, +g}:
      given(two, ws, w, z, to, d, many, u, a, b, m, hu, q, g)

# LEMMA
def tested(+two: U32, +ws: Vs(), +w: Mm.Buffers, +s: Me.St, +to: U32, +d: U32, +many: U32, +u: U32, +c: U32, +a: Var(ws, Ma.To(), to), +b: Var(ws, Ma.PD(), d), +m: Var(ws, Ma.Many.var(), many), +hu: Var(ws, Ma.U(), u), +hc: Var(ws, Ma.Code(), c), +q: Yes(U32.is_ne(many, 0)), +o: Yes(Is.op(c)), h: Next(To.Tested(), two, ws, w, s)) -> Gives(two, Spot(to, d), many):
  last(two, ws, w, to, d, many, u, a, b, m, hu, q, in.middle(two, ws, w, c, hc, K.and.r(Bool.not(U32.is_lt(U32.and(c, 127), 6)), U32.is_lt(U32.and(c, 127), 71), o),
    no(Ks.Tested.e1(), Ks.Tested.b1(), Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}, Ks.Turn.tail(), two, ws, w, s, Me.Bit(U32.is_lt(U32.and(c, 127), 6)), below(ws, w, c, 6, hc), bit.no(U32.is_lt(U32.and(c, 127), 6), K.and.l(Bool.not(U32.is_lt(U32.and(c, 127), 6)), U32.is_lt(U32.and(c, 127), 71), o)), h)))
