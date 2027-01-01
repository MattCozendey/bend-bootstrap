# What a turn touches, of the buffers
# ===================================
#
# As ./lanes_jump_calm.bend, but for each operation. The machine has four buffers. A turn of a helper touches the arrays only by the two operations that are for them. LEMMA turn: when the operation is none of these two, no touch is in the arrays. LEMMA first: each touch is in one of the four.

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

# a store (w) in the buffer b, or a load from it. A helper (hp) has nothing to do with the arrays, and no lane stores in the program
def Place.calm(hp: Bool, w: Bool, +b: U32) -> Bool:
  match hp w:
    case True{} True{}:
      U32.is_eq(b, 0) || U32.is_eq(b, 1)
    case True{} False{}:
      U32.is_eq(b, 0) || (U32.is_eq(b, 1) || U32.is_eq(b, 3))
    case False{} True{}:
      U32.is_eq(b, 0) || (U32.is_eq(b, 1) || U32.is_eq(b, 2))
    case False{} False{}:
      U32.is_eq(b, 0) || (U32.is_eq(b, 1) || (U32.is_eq(b, 2) || U32.is_eq(b, 3)))

def Touch.calm(+hp: Bool, t: T.Touch) -> Bool:
  match t:
    case T.Touch{w, b, _}:
      Place.calm(hp, w, b)

def All.calm(+hp: Bool, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.calm(hp, t) && All.calm(hp, rest)

def Exp.calm(+hp: Bool, e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.at{b, i}:
      Place.calm(hp, False{}, b) && Exp.calm(hp, i)
    case Sh.Exp.op{_, x, y}:
      Exp.calm(hp, x) && Exp.calm(hp, y)
    case Sh.Exp.ones{x}:
      Exp.calm(hp, x)
    case Sh.Exp.pick{c, x, y}:
      Exp.calm(hp, c) && (Exp.calm(hp, x) && Exp.calm(hp, y))
    case _:
      True{}

def Code.calm(+hp: Bool, c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, e, d}:
      Exp.calm(hp, e) && Code.calm(hp, d)
    case Sh.Code.put{b, at, e, d}:
      Place.calm(hp, True{}, b) && (Exp.calm(hp, at) && (Exp.calm(hp, e) && Code.calm(hp, d)))
    case Sh.Code.if{t, a, b, d}:
      Exp.calm(hp, t) && (Code.calm(hp, a) && (Code.calm(hp, b) && Code.calm(hp, d)))
    case Sh.Code.switch{e, cs, d}:
      Exp.calm(hp, e) && (Code.calm(hp, cs) && Code.calm(hp, d))
    case Sh.Code.case{a, rest}:
      Code.calm(hp, a) && Code.calm(hp, rest)

# Lists
# -----

def and.in(a: Bool, +b: Bool, h: Yes(a), k: Yes(b)) -> Yes(a && b):
  match a h:
    case True{} _:
      k
    case False{} h:
      K.ff(Yes(False{} && b), h)

def both(+hp: Bool, xs: T.Touches(), +ys: T.Touches(), h: Yes(All.calm(hp, xs)), +k: Yes(All.calm(hp, ys))) -> Yes(All.calm(hp, T.Both(xs, ys))):
  match xs h:
    case Nil{} _:
      k
    case Con{+t, +rest} +h:
      and.in(Touch.calm(hp, t), All.calm(hp, T.Both(rest, ys)), K.and.l(Touch.calm(hp, t), All.calm(hp, rest), h), both(hp, rest, ys, K.and.r(Touch.calm(hp, t), All.calm(hp, rest), h), k))

def next(+hp: Bool, m: Maybe<&2, U32>, -f: U32 -> T.Touches(), h: @+x: U32 -> Yes(All.calm(hp, f(x)))) -> Yes(All.calm(hp, T.Next(m, f))):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def after(+hp: Bool, m: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> T.Touches(), h: @+vs: Vs() -> @+bs: Mm.Buffers -> Yes(All.calm(hp, f(vs)(bs)))) -> Yes(All.calm(hp, T.After(m, f))):
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      h(vs)(bs)

# Codes
# -----

def exp(+hp: Bool, e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +h: Yes(Exp.calm(hp, e))) -> Yes(All.calm(hp, T.Exp.touches(e, n, vs, m))):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      {==}
    case Sh.Exp.at{+b, +i}:
      both(hp, T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), exp(hp, i, n, vs, m, K.and.r(Place.calm(hp, False{}, b), Exp.calm(hp, i), h)),
        next(hp, Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], +j => and.in(Place.calm(hp, False{}, b), True{}, K.and.l(Place.calm(hp, False{}, b), Exp.calm(hp, i), h), {==})))
    case Sh.Exp.op{_, +x, +y}:
      both(hp, T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), exp(hp, x, n, vs, m, K.and.l(Exp.calm(hp, x), Exp.calm(hp, y), h)), exp(hp, y, n, vs, m, K.and.r(Exp.calm(hp, x), Exp.calm(hp, y), h)))
    case Sh.Exp.ones{+x}:
      exp(hp, x, n, vs, m, h)
    case Sh.Exp.pick{+c, +x, +y}:
      +k = K.and.r(Exp.calm(hp, c), Exp.calm(hp, x) && Exp.calm(hp, y), h)
      both(hp, T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), exp(hp, c, n, vs, m, K.and.l(Exp.calm(hp, c), Exp.calm(hp, x) && Exp.calm(hp, y), h)),
        both(hp, T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), exp(hp, x, n, vs, m, K.and.l(Exp.calm(hp, x), Exp.calm(hp, y), k)), exp(hp, y, n, vs, m, K.and.r(Exp.calm(hp, x), Exp.calm(hp, y), k))))

def pick(+hp: Bool, b: Bool, +xs: T.Touches(), +ys: T.Touches(), h: Yes(All.calm(hp, xs)), k: Yes(All.calm(hp, ys))) -> Yes(All.calm(hp, Bool.pick(T.Touches(), b, xs, ys))):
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

def code(+hp: Bool, c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +h: Yes(Code.calm(hp, c))) -> Yes(All.calm(hp, T.Code.touches(c, n, k, i, vs, m))):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      both(hp, T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), exp(hp, e, n, vs, m, K.and.l(Exp.calm(hp, e), Code.calm(hp, d), h)),
        next(hp, Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), +x => code(hp, d, n, k, i, Me.With(U32, vs, v, 0, x), m, K.and.r(Exp.calm(hp, e), Code.calm(hp, d), h))))
    case Sh.Code.put{+b, +at, +e, +d}:
      +h1 = K.and.r(Place.calm(hp, True{}, b), Exp.calm(hp, at) && (Exp.calm(hp, e) && Code.calm(hp, d)), h)
      +h2 = K.and.r(Exp.calm(hp, at), Exp.calm(hp, e) && Code.calm(hp, d), h1)
      both(hp, T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), x => Put.on(b, e, d, n, k, i, vs, m, x))), exp(hp, at, n, vs, m, K.and.l(Exp.calm(hp, at), Exp.calm(hp, e) && Code.calm(hp, d), h1)),
        both(hp, T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), x => Put.on(b, e, d, n, k, i, vs, m, x)), exp(hp, e, n, vs, m, K.and.l(Exp.calm(hp, e), Code.calm(hp, d), h2)),
          next(hp, Me.Exp.eval(at, n, vs, m), x => Put.on(b, e, d, n, k, i, vs, m, x), +j => and.in(Place.calm(hp, True{}, b), All.calm(hp, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), K.and.l(Place.calm(hp, True{}, b), Exp.calm(hp, at) && (Exp.calm(hp, e) && Code.calm(hp, d)), h),
            next(hp, Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), +x =>
              after(hp, Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), +ws => +cs => code(hp, d, n, k, i, ws, cs, K.and.r(Exp.calm(hp, e), Code.calm(hp, d), h2))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +h1 = K.and.r(Exp.calm(hp, t), Code.calm(hp, a) && (Code.calm(hp, b) && Code.calm(hp, d)), h)
      +h2 = K.and.r(Code.calm(hp, a), Code.calm(hp, b) && Code.calm(hp, d), h1)
      both(hp, T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => If.on(a, b, d, n, k, i, vs, m, x)), exp(hp, t, n, vs, m, K.and.l(Exp.calm(hp, t), Code.calm(hp, a) && (Code.calm(hp, b) && Code.calm(hp, d)), h)),
        next(hp, Me.Exp.eval(t, n, vs, m), x => If.on(a, b, d, n, k, i, vs, m, x), +x => both(hp, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)),
          pick(hp, U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), code(hp, a, n, k, i, vs, m, K.and.l(Code.calm(hp, a), Code.calm(hp, b) && Code.calm(hp, d), h1)), code(hp, b, n, k, i, vs, m, K.and.l(Code.calm(hp, b), Code.calm(hp, d), h2))),
          after(hp, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), +ws => +cs => code(hp, d, n, k, i, ws, cs, K.and.r(Code.calm(hp, b), Code.calm(hp, d), h2))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +h1 = K.and.r(Exp.calm(hp, e), Code.calm(hp, cs) && Code.calm(hp, d), h)
      both(hp, T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => Switch.on(cs, d, n, k, i, vs, m, x)), exp(hp, e, n, vs, m, K.and.l(Exp.calm(hp, e), Code.calm(hp, cs) && Code.calm(hp, d), h)),
        next(hp, Me.Exp.eval(e, n, vs, m), x => Switch.on(cs, d, n, k, i, vs, m, x), +x => both(hp, T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), code(hp, cs, n, x, 0, vs, m, K.and.l(Code.calm(hp, cs), Code.calm(hp, d), h1)),
          after(hp, Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds), +ws => +ds => code(hp, d, n, k, i, ws, ds, K.and.r(Code.calm(hp, cs), Code.calm(hp, d), h1))))))
    case Sh.Code.case{+a, +rest}:
      pick(hp, U32.is_eq(i, k), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(rest, n, k, U32.inc(i), vs, m), code(hp, a, n, k, i, vs, m, K.and.l(Code.calm(hp, a), Code.calm(hp, rest), h)), code(hp, rest, n, k, U32.inc(i), vs, m, K.and.r(Code.calm(hp, a), Code.calm(hp, rest), h)))

# The cases, but for some
# -----------------------

def Off(+i: U32) -> Bool:
  U32.is_eq(i, Ma.Op.number(Ma.Op.flat_get{})) || U32.is_eq(i, Ma.Op.number(Ma.Op.flat_set{}))

# the cases from the number i on. For a helper but for the two that are for the arrays
def Case.calm(cs: Sh.Code, +hp: Bool, +i: U32) -> Bool:
  match cs:
    case Sh.Code.case{a, rest}:
      Bool.pick(Bool, hp && Off(i), True{}, Code.calm(hp, a)) && Case.calm(rest, hp, U32.inc(i))
    case c:
      Code.calm(hp, c)

# the case k may run
def On(+hp: Bool, +k: U32) -> Data:
  {(hp && Off(k)) == False{} : Bool}

def case.on(b: Bool, +hp: Bool, +a: Sh.Code, h: Yes(Bool.pick(Bool, b, True{}, Code.calm(hp, a))), e: {b == False{} : Bool}) -> Yes(Code.calm(hp, a)):
  match b:
    case True{}:
      K.ft(Yes(Code.calm(hp, a)), e)
    case False{}:
      h

def case.at(b: Bool, +hp: Bool, +a: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +xs: T.Touches(), e: {U32.is_eq(i, k) == b : Bool}, o: On(hp, k), h: Yes(Bool.pick(Bool, hp && Off(i), True{}, Code.calm(hp, a))), r: Yes(All.calm(hp, xs))) -> Yes(All.calm(hp, Bool.pick(T.Touches(), b, T.Code.touches(a, n, k, i, vs, m), xs))):
  match b:
    case True{}:
      code(hp, a, n, k, i, vs, m, case.on(hp && Off(i), hp, a, h, (%Equal.sym(U32, i, k, U32p.u32.eq(i, k, e)) : On(hp, _); o)))
    case False{}:
      r

def cases(cs: Sh.Code, +hp: Bool, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +o: On(hp, k), +h: Yes(Case.calm(cs, hp, i))) -> Yes(All.calm(hp, T.Code.touches(cs, n, k, i, vs, m))):
  match cs:
    case Sh.Code.case{+a, +rest}:
      case.at(U32.is_eq(i, k), hp, a, n, k, i, vs, m, T.Code.touches(rest, n, k, U32.inc(i), vs, m), {==}, o, K.and.l(Bool.pick(Bool, hp && Off(i), True{}, Code.calm(hp, a)), Case.calm(rest, hp, U32.inc(i)), h), cases(rest, hp, n, k, U32.inc(i), vs, m, o, K.and.r(Bool.pick(Bool, hp && Off(i), True{}, Code.calm(hp, a)), Case.calm(rest, hp, U32.inc(i)), h)))
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+v, +e, +d}:
      code(hp, Sh.Code.set{v, e, d}, n, k, i, vs, m, h)
    case Sh.Code.put{+b, +at, +e, +d}:
      code(hp, Sh.Code.put{b, at, e, d}, n, k, i, vs, m, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      code(hp, Sh.Code.if{t, a, b, d}, n, k, i, vs, m, h)
    case Sh.Code.switch{+e, +c, +d}:
      code(hp, Sh.Code.switch{e, c, d}, n, k, i, vs, m, h)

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

def next.at(+hp: Bool, m: Maybe<&2, U32>, -f: U32 -> T.Touches(), h: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> Yes(All.calm(hp, f(x)))) -> Yes(All.calm(hp, T.Next(m, f))):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)({==})

def after.at(+hp: Bool, m: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> T.Touches(), h: @+vs: Vs() -> @+bs: Mm.Buffers -> @+e: {m == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>} -> Yes(All.calm(hp, f(vs)(bs)))) -> Yes(All.calm(hp, T.After(m, f))):
  match m:
    case None{}:
      {==}
    case Some{Me.St{+vs, +bs}}:
      h(vs)(bs)({==})

def Arm(+a: Sh.Code, +b: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32) -> Maybe<&2, Me.St>:
  Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m))

def seq(+hp: Bool, c: Sh.Code, +q: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +fl: Yes(Flat(c)), +h: Yes(Code.calm(hp, c)), z: @+ws: Vs() -> @+ds: Mm.Buffers -> @+r: Run(c, n, k, i, vs, m, ws, ds) -> Yes(All.calm(hp, T.Code.touches(q, n, k, i, ws, ds)))) -> Yes(All.calm(hp, T.Code.touches(Ks.Seq(c, q), n, k, i, vs, m))):
  match c:
    case Sh.Code.end{}:
      z(vs)(m)({==})
    case Sh.Code.set{+v, +e, +d}:
      both(hp, T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m)), exp(hp, e, n, vs, m, K.and.l(Exp.calm(hp, e), Code.calm(hp, d), h)),
        next.at(hp, Me.Exp.eval(e, n, vs, m), x => T.Code.touches(Ks.Seq(d, q), n, k, i, Me.With(U32, vs, v, 0, x), m), +x => +ex => seq(hp, d, q, n, k, i, Me.With(U32, vs, v, 0, x), m, fl, K.and.r(Exp.calm(hp, e), Code.calm(hp, d), h), +ws => +ds => +r => z(ws)(ds)(
          (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, m), Some{x}, ex) : {Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, y), m)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}; r)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +h1 = K.and.r(Exp.calm(hp, t), Code.calm(hp, a) && (Code.calm(hp, b) && Code.calm(hp, d)), h)
      +h2 = K.and.r(Code.calm(hp, a), Code.calm(hp, b) && Code.calm(hp, d), h1)
      both(hp, T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x)), exp(hp, t, n, vs, m, K.and.l(Exp.calm(hp, t), Code.calm(hp, a) && (Code.calm(hp, b) && Code.calm(hp, d)), h)),
        next.at(hp, Me.Exp.eval(t, n, vs, m), x => If.on(a, b, Ks.Seq(d, q), n, k, i, vs, m, x), +x => +ex => both(hp, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, ws, cs)),
          pick(hp, U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), code(hp, a, n, k, i, vs, m, K.and.l(Code.calm(hp, a), Code.calm(hp, b) && Code.calm(hp, d), h1)), code(hp, b, n, k, i, vs, m, K.and.l(Code.calm(hp, b), Code.calm(hp, d), h2))),
          after.at(hp, Arm(a, b, n, k, i, vs, m, x), ws => cs => T.Code.touches(Ks.Seq(d, q), n, k, i, ws, cs), +ws => +cs => +ea => seq(hp, d, q, n, k, i, ws, cs, fl, K.and.r(Code.calm(hp, b), Code.calm(hp, d), h2), +us => +ds => +r => z(us)(ds)(
            (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, m), Some{x}, ex) : {Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Arm(a, b, n, k, i, vs, m, y), zs => es => Me.Code.run(d, n, k, i, zs, es))) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>};
              (%Equal.sym(Maybe<&2, Me.St>, Arm(a, b, n, k, i, vs, m, x), Some{Me.St{ws, cs}}, ea) : {Me.St.then(_, zs => es => Me.Code.run(d, n, k, i, zs, es)) == Some{Me.St{us, ds}} : Maybe<&2, Me.St>}; r))))))))
    case Sh.Code.put{+b, +at, +e, +d}:
      K.ff(Yes(All.calm(hp, T.Code.touches(Ks.Seq(Sh.Code.put{b, at, e, d}, q), n, k, i, vs, m))), fl)
    case Sh.Code.switch{+e, +cs, +d}:
      K.ff(Yes(All.calm(hp, T.Code.touches(Ks.Seq(Sh.Code.switch{e, cs, d}, q), n, k, i, vs, m))), fl)
    case Sh.Code.case{+a, +rest}:
      K.ff(Yes(All.calm(hp, T.Code.touches(Ks.Seq(Sh.Code.case{a, rest}, q), n, k, i, vs, m))), fl)

# The turn
# --------

def Ops() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

# the operation at the machine is not for the arrays, when the lane is a helper
def Op.on(+hp: Bool, +ws: Vs(), +m: Mm.Buffers) -> Type:
  @+x: U32 -> @+e: {Me.Exp.eval(Sp.Low(), 0, ws, m) == Some{x} : Maybe<&2, U32>} -> On(hp, x)

def head.ok(hp: Bool) -> Yes(Code.calm(hp, Ks.Turn.head())):
  match hp:
    case True{}:
      {==}
    case False{}:
      {==}

def tail.ok(hp: Bool) -> Yes(Code.calm(hp, Ma.Tested(Ks.Turn.tail()))):
  match hp:
    case True{}:
      {==}
    case False{}:
      {==}

def low.ok(hp: Bool) -> Yes(Exp.calm(hp, Sp.Low())):
  match hp:
    case True{}:
      {==}
    case False{}:
      {==}

def ops.ok(hp: Bool) -> Yes(Case.calm(Ops(), hp, 0)):
  match hp:
    case True{}:
      {==}
    case False{}:
      {==}

def sw(+hp: Bool, +ws: Vs(), +m: Mm.Buffers, o: Op.on(hp, ws, m)) -> Yes(All.calm(hp, T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, m))):
  +d = {Ma.Tested(Ks.Turn.tail()) : Sh.Code}
  both(hp, T.Exp.touches(Sp.Low(), 0, ws, m), T.Next(Me.Exp.eval(Sp.Low(), 0, ws, m), x => Switch.on(Ops(), d, 0, 0, 0, ws, m, x)), exp(hp, Sp.Low(), 0, ws, m, low.ok(hp)),
    next.at(hp, Me.Exp.eval(Sp.Low(), 0, ws, m), x => Switch.on(Ops(), d, 0, 0, 0, ws, m, x), +x => +e =>
      both(hp, T.Code.touches(Ops(), 0, x, 0, ws, m), T.After(Me.Code.run(Ops(), 0, x, 0, ws, m), us => ds => T.Code.touches(d, 0, 0, 0, us, ds)), cases(Ops(), hp, 0, x, 0, ws, m, o(x)(e), ops.ok(hp)),
        after(hp, Me.Code.run(Ops(), 0, x, 0, ws, m), us => ds => T.Code.touches(d, 0, 0, 0, us, ds), +us => +ds => code(hp, d, 0, 0, 0, us, ds, tail.ok(hp))))))

# LEMMA
def turn(+hp: Bool, +vs: Vs(), +v: Mm.Buffers, o: @+ws: Vs() -> @+ds: Mm.Buffers -> @+r: Run(Ks.Turn.head(), 0, 0, 0, vs, v, ws, ds) -> Op.on(hp, ws, ds)) -> Yes(All.calm(hp, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))):
  seq(hp, Ks.Turn.head(), Ks.Turn.sw(), 0, 0, 0, vs, v, {==}, head.ok(hp), +ws => +ds => +r => sw(hp, ws, ds, o(ws)(ds)(r)))

# LEMMA. For the first lane
def first(+vs: Vs(), +v: Mm.Buffers) -> Yes(All.calm(False{}, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))):
  turn(False{}, vs, v, +ws => +ds => +r => +x => +e => {==})
