import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Compiler/Native/proofs/checked.bend as Ck
import ./run.bend as R
import ./together.bend as T
import ./touched.bend as To

# The words of the memory that a turn touches
# ===========================================
#
# GENERATED from may.bend by handover/tools/ruled/memory.py. There a turn touches only the words of control that it may touch; here only the words of the buffer 1 that a rule of ../../../../Compiler/Native/proofs/checked.bend allows. A turn may touch each
# word of the other buffers.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the word of Native of which i is a half
def Word.of(+i: U32) -> Nat:
  U32.to_nat(U32.shrn(i, 1n))

def Touch.may(+zo: Ck.Rule, t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      Bool.not(U32.is_eq(b, 1)) || Ck.Ok(zo, Word.of(i))
    case T.Touch{True{}, b, +i}:
      Bool.not(U32.is_eq(b, 1)) || Ck.Put.ok(zo, Word.of(i))

def Touches.may(+zo: Ck.Rule, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.may(zo, t) && Touches.may(zo, rest)

# in a run of c, and of e, from the variables vs on
def Fine(+zo: Ck.Rule, +c: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> Data:
  Yes(Touches.may(zo, T.Code.touches(c, 0, k, i, vs, m)))

def Fine.exp(+zo: Ck.Rule, +e: Sh.Exp, +vs: List<&2, U32>, +m: Mm.Buffers) -> Data:
  Yes(Touches.may(zo, T.Exp.touches(e, 0, vs, m)))

# What such a turn may touch, one that looks for the pages may touch too, and so may one that reads how many the arrays have, or the answer
# it reads neither the word 34 nor the word 38
# Parts
# -----

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def both(xs: T.Touches(), +ys: T.Touches(), +zo: Ck.Rule, h: Yes(Touches.may(zo, xs)), g: Yes(Touches.may(zo, ys))) -> Yes(Touches.may(zo, T.Both(xs, ys))):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, +rest} +h0:
      K.and.i(Touch.may(zo, t), Touches.may(zo, T.Both(rest, ys)), K.and.l(Touch.may(zo, t), Touches.may(zo, rest), h0), both(rest, ys, zo, K.and.r(Touch.may(zo, t), Touches.may(zo, rest), h0), g))

def one(+t: T.Touch, +ts: T.Touches(), +zo: Ck.Rule, h: Yes(Touch.may(zo, t)), g: Yes(Touches.may(zo, ts))) -> Yes(Touches.may(zo, Con{t, ts})):
  K.and.i(Touch.may(zo, t), Touches.may(zo, ts), h, g)

def next(x: Maybe<&2, U32>, -f: U32 -> T.Touches(), +zo: Ck.Rule, g: @+y: U32 -> @+e: {x == Some{y} : Maybe<&2, U32>} -> Yes(Touches.may(zo, f(y)))) -> Yes(Touches.may(zo, T.Next(x, f))):
  match x:
    case None{}:
      {==}
    case Some{+y}:
      g(y)({==})

def after(s: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zo: Ck.Rule,
  g: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {s == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> Yes(Touches.may(zo, f(ws)(ds)))) -> Yes(Touches.may(zo, T.After(s, f))):
  match s:
    case None{}:
      {==}
    case Some{Me.St{+ws, +ds}}:
      g(ws)(ds)({==})

def next.is(-x: Maybe<&2, U32>, -f: U32 -> T.Touches(), +zo: Ck.Rule, +y: U32, e: {x == Some{y} : Maybe<&2, U32>}, h: Yes(Touches.may(zo, f(y)))) -> Yes(Touches.may(zo, T.Next(x, f))):
  %Equal.sym(Maybe<&2, U32>, x, Some{y}, e) : Yes(Touches.may(zo, T.Next(_, f)))
  h

def after.is(-s: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zo: Ck.Rule, +ws: List<&2, U32>, +ds: Mm.Buffers, e: {s == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Yes(Touches.may(zo, f(ws)(ds)))) -> Yes(Touches.may(zo, T.After(s, f))):
  %Equal.sym(Maybe<&2, Me.St>, s, Some{Me.St{ws, ds}}, e) : Yes(Touches.may(zo, T.After(_, f)))
  h

# Code
# ----

# the value of e counts
def set.is(+zo: Ck.Rule, +v: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(e, vs, m, x), a: Fine.exp(zo, e, vs, m), go: Fine(zo, d, k, i, Me.With(U32, vs, v, 0, x), m)) -> Fine(zo, Sh.Code.set{v, e, d}, k, i, vs, m):
  both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m)), zo, a,
    next.is(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m), zo, x, h, go))

# it does not
def set.any(+zo: Ck.Rule, +v: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, a: Fine.exp(zo, e, vs, m), go: @+x: U32 -> Fine(zo, d, k, i, Me.With(U32, vs, v, 0, x), m)) -> Fine(zo, Sh.Code.set{v, e, d}, k, i, vs, m):
  both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m)), zo, a,
    next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m), zo, +y => +_ => go(y)))

def wrote(w: Maybe<&2, Mm.Buffers>, +vs: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +zo: Ck.Rule, g: @+c: Mm.Buffers -> Yes(Touches.may(zo, f(vs)(c)))) ->
  Yes(Touches.may(zo, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, w), f))):
  match w:
    case None{}:
      {==}
    case Some{+c}:
      g(c)

def put(+zo: Ck.Rule, +b: U32, +at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +j: U32, h: R.Is(at, vs, m, j), a: Fine.exp(zo, at, vs, m), g: Fine.exp(zo, e, vs, m), t: Yes(Touch.may(zo, T.Touch{True{}, b, j})),
  go: @+c: Mm.Buffers -> Fine(zo, d, k, i, vs, c)) -> Fine(zo, Sh.Code.put{b, at, e, d}, k, i, vs, m):
  both(T.Exp.touches(at, 0, vs, m), T.Both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j},
      T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), zo, a,
    both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j},
        T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), zo, g,
      next.is(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j},
          T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, zo, j, h,
        one(T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zo, t,
          next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zo,
            +x => +_ => wrote(Me.Write(m, b, j, x), vs, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), zo, go))))))

# x is not 0: a runs, or else b
def if.is(+zo: Ck.Rule, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x), e: Fine.exp(zo, t, vs, m),
  g: Yes(Touches.may(zo, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)))),
  go: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> Fine(zo, d, k, i, ws, ds)) ->
  Fine(zo, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), zo, e,
    next.is(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zo, x, h,
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zo, g,
        after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), zo, go))))

# the same, when that one ends with ws and ds
def if.run(+zo: Ck.Rule, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x), e: Fine.exp(zo, t, vs, m),
  g: Yes(Touches.may(zo, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)))), +ws: List<&2, U32>, +ds: Mm.Buffers,
  r: {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, go: Fine(zo, d, k, i, ws, ds)) ->
  Fine(zo, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), zo, e,
    next.is(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zo, x, h,
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zo, g,
        after.is(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), zo, ws, ds, r, go))))

# the same, and then comes d
def if.then(+zo: Ck.Rule, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x), e: Fine.exp(zo, t, vs, m),
  g: Yes(Touches.may(zo, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)))),
  go: Yes(Touches.may(zo, T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))))) ->
  Fine(zo, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), zo, e,
    next.is(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zo, x, h,
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zo, g,
        go)))

# which one runs does not count
def pick(b: Bool, +xs: T.Touches(), +ys: T.Touches(), +zo: Ck.Rule, h: Yes(Touches.may(zo, xs)), g: Yes(Touches.may(zo, ys))) -> Yes(Touches.may(zo, Bool.pick(T.Touches(), b, xs, ys))):
  match b:
    case True{}:
      h
    case False{}:
      g

def if.any(+zo: Ck.Rule, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, e: Fine.exp(zo, t, vs, m), +g: Fine(zo, a, k, i, vs, m), +h: Fine(zo, b, k, i, vs, m),
  go: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> Fine(zo, d, k, i, ws, ds)) -> Fine(zo, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), zo, e,
    next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), zo, +x => +_ =>
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), zo,
        pick(U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m), zo, g, h),
        after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), zo, +ws => +ds => +_ => go(ws)(ds)))))

# the case x of cs ends with ws and ds, and then comes d
def switch(+zo: Ck.Rule, +e: Sh.Exp, +cs: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(e, vs, m, x), a: Fine.exp(zo, e, vs, m), g: Fine(zo, cs, x, 0, vs, m), +ws: List<&2, U32>, +ds: Mm.Buffers,
  r: {Me.Code.run(cs, 0, x, 0, vs, m) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, go: Fine(zo, d, k, i, ws, ds)) -> Fine(zo, Sh.Code.switch{e, cs, d}, k, i, vs, m):
  both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, m), T.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)))), zo, a,
    next.is(Me.Exp.eval(e, 0, vs, m), +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, m), T.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), zo, x, h,
      both(T.Code.touches(cs, 0, x, 0, vs, m), T.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)), zo, g,
        after.is(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), zo, ws, ds, r, go))))

# two facts at once
def map(-A: Data, -B: Data, -C: Data, -D: Data, h: K.P2(A, B), f: A -> C, g: B -> D) -> K.P2(C, D):
  (a, b) = h
  (f(a), g(b))

# Code with no place in the memory
# --------------------------------

def Sites.quiet(ss: To.Sites()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{w, b, i}, rest}:
      (Bool.not(U32.is_eq(b, 1)) || False{}) && Sites.quiet(rest)

def Quiet(c: Sh.Code) -> Bool:
  Sites.quiet(To.Code.sites(c, Nil{}))

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def far(a: Bool, w: Bool, +b: U32, +j: U32, +zo: Ck.Rule, +e: {Bool.not(U32.is_eq(b, 1)) == a : Bool}, h: Yes(a || False{})) -> Yes(Touch.may(zo, T.Touch{w, b, j})):
  match a w:
    case True{} True{}:
      or.l(Bool.not(U32.is_eq(b, 1)), Ck.Put.ok(zo, Word.of(j)), e)
    case True{} False{}:
      or.l(Bool.not(U32.is_eq(b, 1)), Ck.Ok(zo, Word.of(j)), e)
    case False{} +w0:
      K.ff(Yes(Touch.may(zo, T.Touch{w0, b, j})), h)

def place.quiet(i: Sh.Exp, +w: Bool, +b: U32, +j: U32, +zo: Ck.Rule, +ws: List<&2, U32>, +ds: Mm.Buffers, e: {Me.Exp.eval(i, 0, ws, ds) == Some{j} : Maybe<&2, U32>}, h: Yes(Bool.not(U32.is_eq(b, 1)) || False{})) -> Yes(Touch.may(zo, T.Touch{w, b, j})):
  far(Bool.not(U32.is_eq(b, 1)), w, b, j, zo, {==}, h)

def quiet.one(ss: To.Sites(), +t: T.Touch, +ws: List<&2, U32>, +ds: Mm.Buffers, +zo: Ck.Rule, h: To.One.of(ss, t, 0, ws, ds), q: Yes(Sites.quiet(ss))) -> Yes(Touch.may(zo, t)):
  match ss t h:
    case Nil{} +t0 h0:
      Empty.absurd(Yes(Touch.may(zo, t0)), h0)
    case Con{To.Site{+v, +c, +e}, +rest} T.Touch{+w, +b, +j} Inl{((_, eb), ej)}:
      place.quiet(e, w, b, j, zo, ws, ds, ej, (%Equal.sym(U32, b, c, eb) : Yes(Bool.not(U32.is_eq(_, 1)) || False{});
        K.and.l(Bool.not(U32.is_eq(c, 1)) || False{}, Sites.quiet(rest), q)))
    case Con{To.Site{+v, +c, +e}, +rest} +t0 Inr{h0}:
      quiet.one(rest, t0, ws, ds, zo, h0, K.and.r(Bool.not(U32.is_eq(c, 1)) || False{}, Sites.quiet(rest), q))

def quiet.all(ts: T.Touches(), +ss: To.Sites(), +fs: List<&2, U32>, +vs: List<&2, U32>, +zo: Ck.Rule, h: To.All.reached(ts, ss, fs, 0, vs), +q: Yes(Sites.quiet(ss))) -> Yes(Touches.may(zo, ts)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{(+ws, (+ds, (_, h0))), more}:
      one(t, rest, zo, quiet.one(ss, t, ws, ds, zo, h0, q), quiet.all(rest, ss, fs, vs, zo, more, q))

def quiet(+c: Sh.Code, +zo: Ck.Rule, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +q: Yes(Quiet(c)), +l: Yes(To.Code.leaves(c, Nil{}))) -> Fine(zo, c, k, i, vs, m):
  quiet.all(T.Code.touches(c, 0, k, i, vs, m), To.Code.sites(c, Nil{}), Nil{}, vs, zo, To.code(c, Nil{}, 0, k, i, Nil{}, vs, vs, m, l, Unit{}), q)

# the case k is quiet; i: the number of the first one
def Chain(c: Sh.Code, +k: U32, +i: U32) -> Bool:
  match c:
    case Sh.Code.case{+a, rest}:
      Bool.pick(Bool, U32.is_eq(i, k), Quiet(a) && To.Code.leaves(a, Nil{}), Chain(rest, k, U32.inc(i)))
    case Sh.Code.end{}:
      True{}
    case _:
      False{}

def chain.if(b: Bool, +a: Sh.Code, +rest: Sh.Code, +zo: Ck.Rule, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: Yes(Bool.pick(Bool, b, Quiet(a) && To.Code.leaves(a, Nil{}), Chain(rest, k, U32.inc(i)))),
  go: Yes(Chain(rest, k, U32.inc(i))) -> Fine(zo, rest, k, U32.inc(i), vs, m)) -> Yes(Touches.may(zo, Bool.pick(T.Touches(), b, T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(rest, 0, k, U32.inc(i), vs, m)))):
  match b h:
    case True{} +h0:
      quiet(a, zo, k, i, vs, m, K.and.l(Quiet(a), To.Code.leaves(a, Nil{}), h0), K.and.r(Quiet(a), To.Code.leaves(a, Nil{}), h0))
    case False{} h0:
      go(h0)

def chain(c: Sh.Code, +zo: Ck.Rule, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: Yes(Chain(c, k, i))) -> Fine(zo, c, k, i, vs, m):
  match c h:
    case Sh.Code.case{+a, +rest} h0:
      chain.if(U32.is_eq(i, k), a, rest, zo, k, i, vs, m, h0, h1 => chain(rest, zo, k, U32.inc(i), vs, m, h1))
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+a, +b, +d} h0:
      K.ff(Fine(zo, Sh.Code.set{a, b, d}, k, i, vs, m), h0)
    case Sh.Code.put{+a, +b, +d, +e} h0:
      K.ff(Fine(zo, Sh.Code.put{a, b, d, e}, k, i, vs, m), h0)
    case Sh.Code.if{+a, +b, +d, +e} h0:
      K.ff(Fine(zo, Sh.Code.if{a, b, d, e}, k, i, vs, m), h0)
    case Sh.Code.switch{+a, +b, +d} h0:
      K.ff(Fine(zo, Sh.Code.switch{a, b, d}, k, i, vs, m), h0)
