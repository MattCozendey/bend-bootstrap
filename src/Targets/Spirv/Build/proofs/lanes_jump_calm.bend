# What a jump touches
# ===================
#
# A turn by a jump that is sure (./lanes_sprung.bend) loads its operands, maybe from the memory, and stores in control alone. So none of its touches is in the arrays, and none writes a word of the memory.
# Here: a code whose text says this has no other touch. Of the cases of the turn only that of its own instruction counts.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/lane_same.bend as La
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Vs() -> Data:
  List<&2, U32>

# a store (w) in the buffer b, or a load from it
def Place.calm(w: Bool, +b: U32) -> Bool:
  match w:
    case True{}:
      U32.is_eq(b, 0)
    case False{}:
      U32.is_lt(b, 2) || U32.is_eq(b, 3)

def Touch.calm(t: T.Touch) -> Bool:
  match t:
    case T.Touch{w, b, _}:
      Place.calm(w, b)

def All.calm(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.calm(t) && All.calm(rest)

def Exp.calm(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{b, i}:
      Place.calm(False{}, b) && Exp.calm(i)
    case Sh.Exp.op{_, x, y}:
      Exp.calm(x) && Exp.calm(y)
    case Sh.Exp.ones{x}:
      Exp.calm(x)
    case Sh.Exp.pick{c, x, y}:
      Exp.calm(c) && (Exp.calm(x) && Exp.calm(y))
    case _:
      True{}

def Code.calm(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Exp.calm(e) && Code.calm(d)
    case Sh.Code.put{b, at, e, d}:
      Place.calm(True{}, b) && (Exp.calm(at) && (Exp.calm(e) && Code.calm(d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.calm(t) && (Code.calm(a) && (Code.calm(b) && Code.calm(d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.calm(e) && (Code.calm(cs) && Code.calm(d))
    case Sh.Code.case{a, rest}:
      Code.calm(a) && Code.calm(rest)

# of the cases from the number i on only k
def Case.calm(cs: Sh.Code, +k: U32, +i: U32) -> Bool:
  match cs:
    case Sh.Code.case{a, rest}:
      Bool.pick(Bool, U32.is_eq(i, k), Code.calm(a), Case.calm(rest, k, U32.inc(i)))
    case c:
      Code.calm(c)

# Lists
# -----

def and.in(a: Bool, +b: Bool, h: Yes(a), k: Yes(b)) -> Yes(a && b):
  match a h:
    case True{} _:
      k
    case False{} h:
      K.ff(Yes(False{} && b), h)

def both(xs: T.Touches(), +ys: T.Touches(), h: Yes(All.calm(xs)), +k: Yes(All.calm(ys))) -> Yes(All.calm(T.Both(xs, ys))):
  match xs h:
    case Nil{} _:
      k
    case Con{+t, +rest} +h:
      and.in(Touch.calm(t), All.calm(T.Both(rest, ys)), K.and.l(Touch.calm(t), All.calm(rest), h), both(rest, ys, K.and.r(Touch.calm(t), All.calm(rest), h), k))

def next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), h: @+x: U32 -> Yes(All.calm(f(x)))) -> Yes(All.calm(T.Next(m, f))):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def after(m: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> T.Touches(), h: @+vs: Vs() -> @+bs: Mm.Buffers -> Yes(All.calm(f(vs)(bs)))) -> Yes(All.calm(T.After(m, f))):
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      h(vs)(bs)

# Codes
# -----

def exp(e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +h: Yes(Exp.calm(e))) -> Yes(All.calm(T.Exp.touches(e, n, vs, m))):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      {==}
    case Sh.Exp.at{+b, +i}:
      both(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), exp(i, n, vs, m, K.and.r(Place.calm(False{}, b), Exp.calm(i), h)),
        next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], +j => and.in(Place.calm(False{}, b), True{}, K.and.l(Place.calm(False{}, b), Exp.calm(i), h), {==})))
    case Sh.Exp.op{_, +x, +y}:
      both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), exp(x, n, vs, m, K.and.l(Exp.calm(x), Exp.calm(y), h)), exp(y, n, vs, m, K.and.r(Exp.calm(x), Exp.calm(y), h)))
    case Sh.Exp.ones{+x}:
      exp(x, n, vs, m, h)
    case Sh.Exp.pick{+c, +x, +y}:
      +k = K.and.r(Exp.calm(c), Exp.calm(x) && Exp.calm(y), h)
      both(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), exp(c, n, vs, m, K.and.l(Exp.calm(c), Exp.calm(x) && Exp.calm(y), h)),
        both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), exp(x, n, vs, m, K.and.l(Exp.calm(x), Exp.calm(y), k)), exp(y, n, vs, m, K.and.r(Exp.calm(x), Exp.calm(y), k))))

def pick(b: Bool, +xs: T.Touches(), +ys: T.Touches(), h: Yes(All.calm(xs)), k: Yes(All.calm(ys))) -> Yes(All.calm(Bool.pick(T.Touches(), b, xs, ys))):
  match b:
    case True{}:
      h
    case False{}:
      k

def Put.on(+b: U32, +e: Sh.Exp, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +j: U32) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}

def If.on(+a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))

def Switch.on(+cs: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> T.Touches():
  T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))

def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +h: Yes(Code.calm(c))) -> Yes(All.calm(T.Code.touches(c, n, k, i, vs, m))):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), exp(e, n, vs, m, K.and.l(Exp.calm(e), Code.calm(d), h)),
        next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), +x => code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, K.and.r(Exp.calm(e), Code.calm(d), h))))
    case Sh.Code.put{+b, +at, +e, +d}:
      +h1 = K.and.r(Place.calm(True{}, b), Exp.calm(at) && (Exp.calm(e) && Code.calm(d)), h)
      +h2 = K.and.r(Exp.calm(at), Exp.calm(e) && Code.calm(d), h1)
      both(T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), x => Put.on(b, e, d, n, k, i, vs, m, x))), exp(at, n, vs, m, K.and.l(Exp.calm(at), Exp.calm(e) && Code.calm(d), h1)),
        both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), x => Put.on(b, e, d, n, k, i, vs, m, x)), exp(e, n, vs, m, K.and.l(Exp.calm(e), Code.calm(d), h2)),
          next(Me.Exp.eval(at, n, vs, m), x => Put.on(b, e, d, n, k, i, vs, m, x), +j => and.in(Place.calm(True{}, b), All.calm(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), K.and.l(Place.calm(True{}, b), Exp.calm(at) && (Exp.calm(e) && Code.calm(d)), h),
            next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), +x =>
              after(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), +ws => +cs => code(d, n, k, i, ws, cs, K.and.r(Exp.calm(e), Code.calm(d), h2))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +h1 = K.and.r(Exp.calm(t), Code.calm(a) && (Code.calm(b) && Code.calm(d)), h)
      +h2 = K.and.r(Code.calm(a), Code.calm(b) && Code.calm(d), h1)
      both(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => If.on(a, b, d, n, k, i, vs, m, x)), exp(t, n, vs, m, K.and.l(Exp.calm(t), Code.calm(a) && (Code.calm(b) && Code.calm(d)), h)),
        next(Me.Exp.eval(t, n, vs, m), x => If.on(a, b, d, n, k, i, vs, m, x), +x => both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)),
          pick(U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), code(a, n, k, i, vs, m, K.and.l(Code.calm(a), Code.calm(b) && Code.calm(d), h1)), code(b, n, k, i, vs, m, K.and.l(Code.calm(b), Code.calm(d), h2))),
          after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), +ws => +cs => code(d, n, k, i, ws, cs, K.and.r(Code.calm(b), Code.calm(d), h2))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +h1 = K.and.r(Exp.calm(e), Code.calm(cs) && Code.calm(d), h)
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => Switch.on(cs, d, n, k, i, vs, m, x)), exp(e, n, vs, m, K.and.l(Exp.calm(e), Code.calm(cs) && Code.calm(d), h)),
        next(Me.Exp.eval(e, n, vs, m), x => Switch.on(cs, d, n, k, i, vs, m, x), +x => both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), code(cs, n, x, 0, vs, m, K.and.l(Code.calm(cs), Code.calm(d), h1)),
          after(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds), +ws => +ds => code(d, n, k, i, ws, ds, K.and.r(Code.calm(cs), Code.calm(d), h1))))))
    case Sh.Code.case{+a, +rest}:
      pick(U32.is_eq(i, k), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(rest, n, k, U32.inc(i), vs, m), code(a, n, k, i, vs, m, K.and.l(Code.calm(a), Code.calm(rest), h)), code(rest, n, k, U32.inc(i), vs, m, K.and.r(Code.calm(a), Code.calm(rest), h)))

# Of the cases the one that runs
def case.at(b: Bool, +a: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +xs: T.Touches(), +r: Bool, h: Yes(Bool.pick(Bool, b, Code.calm(a), r)), next: @+g: Yes(r) -> Yes(All.calm(xs))) -> Yes(All.calm(Bool.pick(T.Touches(), b, T.Code.touches(a, n, k, i, vs, m), xs))):
  match b:
    case True{}:
      code(a, n, k, i, vs, m, h)
    case False{}:
      next(h)

def cases(cs: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +h: Yes(Case.calm(cs, k, i))) -> Yes(All.calm(T.Code.touches(cs, n, k, i, vs, m))):
  match cs:
    case Sh.Code.case{+a, +rest}:
      case.at(U32.is_eq(i, k), a, n, k, i, vs, m, T.Code.touches(rest, n, k, U32.inc(i), vs, m), Case.calm(rest, k, U32.inc(i)), h, +g => cases(rest, n, k, U32.inc(i), vs, m, g))
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      code(Sh.Code.set{v, e, d}, n, k, i, vs, m, h)
    case Sh.Code.put{+b, +at, +e, +d}:
      code(Sh.Code.put{b, at, e, d}, n, k, i, vs, m, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      code(Sh.Code.if{t, a, b, d}, n, k, i, vs, m, h)
    case Sh.Code.switch{+e, +c, +d}:
      code(Sh.Code.switch{e, c, d}, n, k, i, vs, m, h)

# One code after another
# ----------------------

def Run(+c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +ws: Vs(), +ds: Mm.Buffers) -> Data:
  {Me.Code.run(c, n, k, i, vs, m) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}

# a code of sets and tests
def Flat(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Flat(d)
    case Sh.Code.if{_, _, _, d}:
      Flat(d)
    case _:
      False{}

def next.at(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), h: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> Yes(All.calm(f(x)))) -> Yes(All.calm(T.Next(m, f))):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)({==})

def after.at(m: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> T.Touches(), h: @+vs: Vs() -> @+bs: Mm.Buffers -> @+e: {m == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>} -> Yes(All.calm(f(vs)(bs)))) -> Yes(All.calm(T.After(m, f))):
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      h(vs)(bs)({==})

def Arm(+a: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> Maybe<&2, Me.St>:
  Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m))

def seq(c: Sh.Code, +q: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +fl: Yes(Flat(c)), +h: Yes(Code.calm(c)), z: @+ws: Vs() -> @+ds: Mm.Buffers -> @+r: Run(c, n, k, i, vs, m, ws, ds) -> Yes(All.calm(T.Code.touches(q, n, k, i, ws, ds)))) -> Yes(All.calm(T.Code.touches(Ks.Seq(c, q), n, k, i, vs, m))):
  match c:
    case Sh.Code.end{}:
      z(vs)(m)({==})
    case Sh.Code.set{+v, +e, +d}:
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m)), exp(e, n, vs, m, K.and.l(Exp.calm(e), Code.calm(d), h)),
        next.at(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m), +x => +ex => seq(d, q, n, k, i, Me.With(U32, vs, v, 0, x), m, fl, K.and.r(Exp.calm(e), Code.calm(d), h), +ws => +ds => +r => z(ws)(ds)(
          (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, m), Some{x}, ex) : {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, y), m)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}; r)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +h1 = K.and.r(Exp.calm(t), Code.calm(a) && (Code.calm(b) && Code.calm(d)), h)
      +h2 = K.and.r(Code.calm(a), Code.calm(b) && Code.calm(d), h1)
      both(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x)), exp(t, n, vs, m, K.and.l(Exp.calm(t), Code.calm(a) && (Code.calm(b) && Code.calm(d)), h)),
        next.at(Me.Exp.eval(t, n, vs, m), x => If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x), +x => +ex => both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, ws, cs)),
          pick(U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), code(a, n, k, i, vs, m, K.and.l(Code.calm(a), Code.calm(b) && Code.calm(d), h1)), code(b, n, k, i, vs, m, K.and.l(Code.calm(b), Code.calm(d), h2))),
          after.at(Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, ws, cs), +ws => +cs => +ea => seq(d, q, n, k, i, ws, cs, fl, K.and.r(Code.calm(b), Code.calm(d), h2), +us => +ds => +r => z(us)(ds)(
            (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, ex) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Arm(a, b, n, k, i, vs, m, y), zs => es => Me.Code.run(d, n, k, i, zs, es))) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>};
              (%Equal.sym(Maybe<&2, Me.St>, Arm(a, b, n, k, i, vs, m, x), Some{Me.St{ws, cs}}, ea) : {Me.St.then(_, zs => es => Me.Code.run(d, n, k, i, zs, es)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}; r))))))))
    case Sh.Code.put{+b, +at, +e, +d}:
      K.ff(Yes(All.calm(T.Code.touches(Ks.Seq(Sh.Code.put{b, at, e, d}, q), n, k, i, vs, m))), fl)
    case Sh.Code.switch{+e, +cs, +d}:
      K.ff(Yes(All.calm(T.Code.touches(Ks.Seq(Sh.Code.switch{e, cs, d}, q), n, k, i, vs, m))), fl)
    case Sh.Code.case{+a, +rest}:
      K.ff(Yes(All.calm(T.Code.touches(Ks.Seq(Sh.Code.case{a, rest}, q), n, k, i, vs, m))), fl)

# The turn
# --------

def Ops() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

def jump.case(+c: U32, h: Sp.Springs(c)) -> Yes(Case.calm(Ops(), U32.and(c, 127), 0)):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, c, 66, U32p.u32.eq(c, 66, e)) : Yes(Case.calm(Ops(), U32.and(_, 127), 0))
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, U32.and(c, 127), 63, U32p.u32.eq(U32.and(c, 127), 63, e)) : Yes(Case.calm(Ops(), _, 0))
      {==}
    case Inr{Inr{+e}}:
      %Equal.sym(U32, U32.and(c, 127), 64, U32p.u32.eq(U32.and(c, 127), 64, e)) : Yes(Case.calm(Ops(), _, 0))
      {==}

def sw(+ws: Vs(), +m: Mm.Buffers, +c: U32, +hc: La.V(ws, Ma.Code(), c), +s: Sp.Springs(c)) -> Yes(All.calm(T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, m))):
  +d = {Ma.Tested(Ks.Turn.tail()) : Sh.Code}
  %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(Sp.Low(), 0, ws, m), Some{U32.and(c, 127)}, Ov.code.is(ws, m, c, hc)) : Yes(All.calm(T.Next(_, x => Switch.on(Ops(), d, 0, 0, 0, ws, m, x))))
  both(T.Code.touches(Ops(), 0, U32.and(c, 127), 0, ws, m), T.After(Me.Code.run(Ops(), 0, U32.and(c, 127), 0, ws, m), us => ds => T.Code.touches(d, 0, 0, 0, us, ds)), cases(Ops(), 0, U32.and(c, 127), 0, ws, m, jump.case(c, s)),
    after(Me.Code.run(Ops(), 0, U32.and(c, 127), 0, ws, m), us => ds => T.Code.touches(d, 0, 0, 0, us, ds), +us => +ds => code(d, 0, 0, 0, us, ds, {==})))

def sw.at(+v: Mm.Buffers, +pc: U32, +ws: Vs(), +m: Mm.Buffers, +k: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, +s: Sp.Springs(U32.and(k, 255)), h: Sp.Headed(v, pc, ws)) -> Yes(All.calm(T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, m))):
  match h:
    case Tuple{+k2, Tuple{+r2, +c}}:
      sw(ws, m, U32.and(k2, 255), c, Sp.same.word(v, pc, k, k2, r, r2, s))

# LEMMA. The word k at pc is that of such a jump
def turn(+vs: Vs(), +v: Mm.Buffers, +pc: U32, +k: U32, +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +r: {Me.Read(v, 3, pc) == Some{k} : Maybe<&2, U32>}, +s: Sp.Springs(U32.and(k, 255))) -> Yes(All.calm(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))):
  seq(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, 0, vs, v, {==}, {==}, +ws => +ds => +q => sw.at(v, pc, ws, ds, k, r, s, Sp.headed(vs, v, pc, ws, ds, full, hp, q)))
