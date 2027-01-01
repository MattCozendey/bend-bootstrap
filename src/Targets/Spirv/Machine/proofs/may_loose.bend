import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./run.bend as R
import ./together.bend as T
import ./touched.bend as To

# The words of control that the turns of a program touch
# ======================================================
#
# One fact for the two modules of a program with forks. The first module (./wait.bend) counts and asks in the words 1, 3 and 46 to 49 of control: a turn reads none of them, and
# writes none of them but the word 3, its request. And the lanes have their words behind the machine of the first one (../../Build/proofs/lanes_first.bend): a turn writes none
# of the words from the end of the frames on. A turn may touch each word of the other buffers. This is what holds of each turn.
# ./may.bend has the rule of most turns, which allows less, and ./may_answer.bend, ./may_pages.bend and ./may_arrays.bend those of three other kinds.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Among(hs: List<&2, U32>, +i: U32) -> Bool:
  match hs:
    case Nil{}:
      False{}
    case Con{h, rest}:
      U32.is_eq(h, i) || Among(rest, i)

# the word after the frames of 16 calls, each with two frames of two / 2 words of 64 bits
def End(two: U32) -> U32:
  U32.add(128, U32.mul(two, 32))

def Reads(+i: U32) -> Bool:
  Bool.not(Among([1, 3, 46, 47, 48, 49], i)) && Bool.not(Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i))

# a word of control that a lane has: one before the frames, or in them
def Under(+two: U32, +i: U32) -> Bool:
  U32.is_lt(i, 128) || U32.is_lt(i, End(two))

def Reads.in(+two: U32, +i: U32) -> Bool:
  Reads(i) && Under(two, i)

def Writes(+two: U32, +i: U32) -> Bool:
  Bool.not(Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)) && (U32.is_lt(i, 128) || U32.is_lt(i, End(two)))

# both words from i on
def Loads.in(+two: U32, +i: U32) -> Bool:
  Reads.in(two, i) && Reads.in(two, U32.add(i, 1))

def Puts(+two: U32, +i: U32) -> Bool:
  Writes(two, i) && Writes(two, U32.add(i, 1))

def Touch.may(+two: U32, t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      Bool.not(U32.is_eq(b, 0)) || Reads.in(two, i)
    case T.Touch{True{}, b, +i}:
      Bool.not(U32.is_eq(b, 0)) || Writes(two, i)

def Touches.may(+two: U32, ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.may(two, t) && Touches.may(two, rest)

# in a run of c, and of e, from the variables vs on
def Fine(+two: U32, +c: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> Data:
  Yes(Touches.may(two, T.Code.touches(c, 0, k, i, vs, m)))

def Fine.exp(+two: U32, +e: Sh.Exp, +vs: List<&2, U32>, +m: Mm.Buffers) -> Data:
  Yes(Touches.may(two, T.Exp.touches(e, 0, vs, m)))

# A turn that looks how many pages there are
# -----------------------------------------

# it reads the word 34 of control (Pages.all of ../group.bend)
def Touch.pages(t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      U32.is_eq(b, 0) && U32.is_eq(34, i)
    case T.Touch{True{}, _, _}:
      False{}

def Touches.pages(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Touch.pages(t) || Touches.pages(rest)

# it reads the word 38, how many pages the arrays have
def Touch.arrays(t: T.Touch) -> Bool:
  match t:
    case T.Touch{False{}, b, +i}:
      U32.is_eq(b, 0) && U32.is_eq(38, i)
    case T.Touch{True{}, _, _}:
      False{}

def Touches.arrays(ts: T.Touches()) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{t, rest}:
      Touch.arrays(t) || Touches.arrays(rest)

# What follows for one touch of control, for a read of the word i when it is in no other buffer (a)
def under(a: Bool, b: Bool, +u: Bool, f: Yes(a) -> Yes(b), h: Yes(a && u)) -> Yes(b && u):
  match a h:
    case True{} h0:
      K.and.i(b, u, f({==}), h0)
    case False{} h0:
      K.ff(Yes(b && u), h0)

def not.or(a: Bool, +b: Bool, h: Yes(Bool.not(a || b))) -> Yes(Bool.not(b)):
  match a:
    case True{}:
      K.ff(Yes(Bool.not(b)), h)
    case False{}:
      h

# one that is not the answer of the host too
def rest(+i: U32, h: Yes(Bool.not(Among([4, 5, 2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i)))) -> Yes(Bool.not(Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i))):
  not.or(U32.is_eq(5, i), Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i), not.or(U32.is_eq(4, i), U32.is_eq(5, i) || Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i), h))

def by(a: Bool, +x: Bool, +y: Bool, f: Yes(x) -> Yes(y), h: Yes(a || x)) -> Yes(a || y):
  match a:
    case True{}:
      {==}
    case False{}:
      f(h)

def drop.if(b: Bool, +x: Bool, +y: Bool, h: Yes(Bool.not(b || x)), go: Yes(Bool.not(x)) -> Yes(Bool.not(y))) -> Yes(Bool.not(b || y)):
  match b:
    case True{}:
      h
    case False{}:
      go(h)

# The last words that no turn writes: 2 says how many turns a dispatch has, in 6 to 10 the machine keeps its variables between two dispatches, and 52 and 53 are those of
# Wait.wide of ../group.bend. 40 and 41 say where the memory of the program starts, and 54 and 55 where its watched frames are. Only the start of the program writes 52 and 53 and these four
# 5 is the high half of an answer of the host
def Fixed() -> List<&2, U32>:
  [40, 41, 54, 55, 5, 64, 65]

def Own() -> List<&2, U32>:
  [2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65]

def Within(hs: List<&2, U32>, +ks: List<&2, U32>) -> Bool:
  match hs:
    case Nil{}:
      True{}
    case Con{+a, rest}:
      Among(ks, a) && Within(rest, ks)

def none(b: Bool, x: Bool, h: {b == False{} : Bool}, g: Yes(Bool.not(x))) -> Yes(Bool.not(b || x)):
  match b h:
    case True{} h0:
      Equal.sym(Bool, True{}, False{}, h0)
    case False{} _:
      g

def other(q: Bool, +ks: List<&2, U32>, +a: U32, +i: U32, +e: {U32.is_eq(a, i) == q : Bool}, +m: Yes(Among(ks, a)), h: Yes(Bool.not(Among(ks, i)))) -> {q == False{} : Bool}:
  match q:
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, (%m : {Bool.not(_) == True{} : Bool}; (%Equal.sym(U32, a, i, U.u32.eq(a, i, e)) : Yes(Bool.not(Among(ks, _))); h))))
    case False{}:
      {==}

# a word that is none of ks is none of some of them
def within(hs: List<&2, U32>, +ks: List<&2, U32>, +i: U32, +s: Yes(Within(hs, ks)), +h: Yes(Bool.not(Among(ks, i)))) -> Yes(Bool.not(Among(hs, i))):
  match hs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      none(U32.is_eq(a, i), Among(rest, i), other(U32.is_eq(a, i), ks, a, i, {==}, K.and.l(Among(ks, a), Within(rest, ks), s), h), within(rest, ks, i, K.and.r(Among(ks, a), Within(rest, ks), s), h))

def joined(hs: List<&2, U32>, +ks: List<&2, U32>, +i: U32, h: Yes(Bool.not(Among(hs, i))), +t: Yes(Bool.not(Among(ks, i)))) -> Yes(Bool.not(Among(List.append(&2, U32, hs, ks), i))):
  match hs:
    case Nil{}:
      t
    case Con{+a, +rest}:
      drop.if(U32.is_eq(a, i), Among(rest, i), Among(List.append(&2, U32, rest, ks), i), h, g => joined(rest, ks, i, g, t))

# what a turn does not read, it does not write
def own.of(+i: U32, +h: Yes(Bool.not(Among([2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i))), +t: Yes(Bool.not(Among(Fixed(), i)))) -> Yes(Bool.not(Among(Own(), i))):
  joined([2, 6, 7, 8, 9, 10, 52, 53], Fixed(), i, within([2, 6, 7, 8, 9, 10, 52, 53], [2, 6, 7, 8, 9, 10, 0, 11, 12, 13, 14, 15, 52, 53], i, {==}, h), t)

def drop.two(hs: List<&2, U32>, +i: U32, h: Yes(Bool.not(Among(List.append(&2, U32, hs, Own()), i)))) -> Yes(Bool.not(Among(hs, i))):
  match hs:
    case Nil{}:
      {==}
    case Con{+a, +rest}:
      drop.if(U32.is_eq(a, i), Among(List.append(&2, U32, rest, Own()), i), Among(rest, i), h, g => drop.two(rest, i, g))

def with.two(hs: List<&2, U32>, +i: U32, h: Yes(Bool.not(Among(hs, i))), +t: Yes(Bool.not(Among(Own(), i)))) -> Yes(Bool.not(Among(List.append(&2, U32, hs, Own()), i))):
  joined(hs, Own(), i, h, t)

# a turn that may not write the word 34 writes no word that none may
def less(a: Bool, b: Bool, +c: Bool, h: Yes(Bool.not(a || (b || c)))) -> Yes(Bool.not(a || c)):
  match a b h:
    case True{} _ h0:
      h0
    case False{} True{} h0:
      K.ft(Yes(Bool.not(c)), Equal.sym(Bool, False{}, True{}, h0))
    case False{} False{} h0:
      h0

def writes(+i: U32, +x: Bool, +h: Yes(Bool.not(Among([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)) && x)) -> Yes(Bool.not(Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)) && x):
  K.and.i(Bool.not(Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), x, less(U32.is_eq(1, i), U32.is_eq(34, i), Among([46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i), K.and.l(Bool.not(Among([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), x, h)), K.and.r(Bool.not(Among([1, 34, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], i)), x, h))

def no.of(a: Bool, +x: Bool, c: Bool, f: Yes(x) -> Yes(Bool.not(c)), h: Yes(Bool.not(a) || x)) -> {(a && c) == False{} : Bool}:
  match a c:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      K.ft({True{} == False{} : Bool}, Equal.sym(Bool, False{}, True{}, f(h)))

def no.or(a: Bool, b: Bool, p: {a == False{} : Bool}, q: {b == False{} : Bool}) -> {(a || b) == False{} : Bool}:
  match a p:
    case True{} p0:
      p0
    case False{} _:
      q

# Parts
# -----

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def both(xs: T.Touches(), +ys: T.Touches(), +two: U32, h: Yes(Touches.may(two, xs)), g: Yes(Touches.may(two, ys))) -> Yes(Touches.may(two, T.Both(xs, ys))):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, +rest} +h0:
      K.and.i(Touch.may(two, t), Touches.may(two, T.Both(rest, ys)), K.and.l(Touch.may(two, t), Touches.may(two, rest), h0), both(rest, ys, two, K.and.r(Touch.may(two, t), Touches.may(two, rest), h0), g))

def one(+t: T.Touch, +ts: T.Touches(), +two: U32, h: Yes(Touch.may(two, t)), g: Yes(Touches.may(two, ts))) -> Yes(Touches.may(two, Con{t, ts})):
  K.and.i(Touch.may(two, t), Touches.may(two, ts), h, g)

def next(x: Maybe<&2, U32>, -f: U32 -> T.Touches(), +two: U32, g: @+y: U32 -> @+e: {x == Some{y} : Maybe<&2, U32>} -> Yes(Touches.may(two, f(y)))) -> Yes(Touches.may(two, T.Next(x, f))):
  match x:
    case None{}:
      {==}
    case Some{+y}:
      g(y)({==})

def after(s: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +two: U32,
  g: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {s == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> Yes(Touches.may(two, f(ws)(ds)))) -> Yes(Touches.may(two, T.After(s, f))):
  match s:
    case None{}:
      {==}
    case Some{Me.St{+ws, +ds}}:
      g(ws)(ds)({==})

def next.is(-x: Maybe<&2, U32>, -f: U32 -> T.Touches(), +two: U32, +y: U32, e: {x == Some{y} : Maybe<&2, U32>}, h: Yes(Touches.may(two, f(y)))) -> Yes(Touches.may(two, T.Next(x, f))):
  %Equal.sym(Maybe<&2, U32>, x, Some{y}, e) : Yes(Touches.may(two, T.Next(_, f)))
  h

def after.is(-s: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +two: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, e: {s == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Yes(Touches.may(two, f(ws)(ds)))) -> Yes(Touches.may(two, T.After(s, f))):
  %Equal.sym(Maybe<&2, Me.St>, s, Some{Me.St{ws, ds}}, e) : Yes(Touches.may(two, T.After(_, f)))
  h

# Code
# ----

# the value of e counts
def set.is(+two: U32, +v: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(e, vs, m, x), a: Fine.exp(two, e, vs, m), go: Fine(two, d, k, i, Me.With(U32, vs, v, 0, x), m)) -> Fine(two, Sh.Code.set{v, e, d}, k, i, vs, m):
  both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m)), two, a,
    next.is(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m), two, x, h, go))

# it does not
def set.any(+two: U32, +v: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, a: Fine.exp(two, e, vs, m), go: @+x: U32 -> Fine(two, d, k, i, Me.With(U32, vs, v, 0, x), m)) -> Fine(two, Sh.Code.set{v, e, d}, k, i, vs, m):
  both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m)), two, a,
    next(Me.Exp.eval(e, 0, vs, m), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, v, 0, x), m), two, +y => +_ => go(y)))

def wrote(w: Maybe<&2, Mm.Buffers>, +vs: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +two: U32, g: @+c: Mm.Buffers -> Yes(Touches.may(two, f(vs)(c)))) ->
  Yes(Touches.may(two, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, w), f))):
  match w:
    case None{}:
      {==}
    case Some{+c}:
      g(c)

def put(+two: U32, +b: U32, +at: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +j: U32, h: R.Is(at, vs, m, j), a: Fine.exp(two, at, vs, m), g: Fine.exp(two, e, vs, m), t: Yes(Touch.may(two, T.Touch{True{}, b, j})),
  go: @+c: Mm.Buffers -> Fine(two, d, k, i, vs, c)) -> Fine(two, Sh.Code.put{b, at, e, d}, k, i, vs, m):
  both(T.Exp.touches(at, 0, vs, m), T.Both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j},
      T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), two, a,
    both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j},
        T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}), two, g,
      next.is(Me.Exp.eval(at, 0, vs, m), +j => Con{T.Touch{True{}, b, j},
          T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, two, j, h,
        one(T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), two, t,
          next(Me.Exp.eval(e, 0, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), two,
            +x => +_ => wrote(Me.Write(m, b, j, x), vs, ws => cs => T.Code.touches(d, 0, k, i, ws, cs), two, go))))))

# x is not 0: a runs, or else b
def if.is(+two: U32, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x), e: Fine.exp(two, t, vs, m),
  g: Yes(Touches.may(two, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)))),
  go: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> Fine(two, d, k, i, ws, ds)) ->
  Fine(two, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), two, e,
    next.is(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), two, x, h,
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), two, g,
        after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), two, go))))

# the same, when that one ends with ws and ds
def if.run(+two: U32, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x), e: Fine.exp(two, t, vs, m),
  g: Yes(Touches.may(two, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)))), +ws: List<&2, U32>, +ds: Mm.Buffers,
  r: {Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, go: Fine(two, d, k, i, ws, ds)) ->
  Fine(two, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), two, e,
    next.is(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), two, x, h,
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), two, g,
        after.is(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), two, ws, ds, r, go))))

# the same, and then comes d
def if.then(+two: U32, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(t, vs, m, x), e: Fine.exp(two, t, vs, m),
  g: Yes(Touches.may(two, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)))),
  go: Yes(Touches.may(two, T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))))) ->
  Fine(two, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), two, e,
    next.is(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), two, x, h,
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), two, g,
        go)))

# which one runs does not count
def pick(b: Bool, +xs: T.Touches(), +ys: T.Touches(), +two: U32, h: Yes(Touches.may(two, xs)), g: Yes(Touches.may(two, ys))) -> Yes(Touches.may(two, Bool.pick(T.Touches(), b, xs, ys))):
  match b:
    case True{}:
      h
    case False{}:
      g

def if.any(+two: U32, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, e: Fine.exp(two, t, vs, m), +g: Fine(two, a, k, i, vs, m), +h: Fine(two, b, k, i, vs, m),
  go: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> Fine(two, d, k, i, ws, ds)) -> Fine(two, Sh.Code.if{t, a, b, d}, k, i, vs, m):
  both(T.Exp.touches(t, 0, vs, m), T.Next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
      T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))), two, e,
    next(Me.Exp.eval(t, 0, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), two, +x => +_ =>
      both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m)),
        T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), two,
        pick(U32.is_ne(x, 0), T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(b, 0, k, i, vs, m), two, g, h),
        after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, k, i, vs, m), Me.Code.run(b, 0, k, i, vs, m)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs), two, +ws => +ds => +_ => go(ws)(ds)))))

# the case x of cs ends with ws and ds, and then comes d
def switch(+two: U32, +e: Sh.Exp, +cs: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +x: U32, h: R.Is(e, vs, m, x), a: Fine.exp(two, e, vs, m), g: Fine(two, cs, x, 0, vs, m), +ws: List<&2, U32>, +ds: Mm.Buffers,
  r: {Me.Code.run(cs, 0, x, 0, vs, m) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, go: Fine(two, d, k, i, ws, ds)) -> Fine(two, Sh.Code.switch{e, cs, d}, k, i, vs, m):
  both(T.Exp.touches(e, 0, vs, m), T.Next(Me.Exp.eval(e, 0, vs, m), +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, m), T.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)))), two, a,
    next.is(Me.Exp.eval(e, 0, vs, m), +x => T.Both(T.Code.touches(cs, 0, x, 0, vs, m), T.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), two, x, h,
      both(T.Code.touches(cs, 0, x, 0, vs, m), T.After(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)), two, g,
        after.is(Me.Code.run(cs, 0, x, 0, vs, m), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), two, ws, ds, r, go))))

# two facts at once
def map(-A: Data, -B: Data, -C: Data, -D: Data, h: K.P2(A, B), f: A -> C, g: B -> D) -> K.P2(C, D):
  (a, b) = h
  (f(a), g(b))

# Code whose places in control are fixed in its text
# --------------------------------------------------

# the word c, whatever the size of the frames
def Word.quiet(w: Bool, +c: U32) -> Bool:
  match w:
    case True{}:
      Bool.not(Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], c)) && U32.is_lt(c, 128)
    case False{}:
      Reads(c) && U32.is_lt(c, 128)

def Place.quiet(w: Bool, i: Sh.Exp) -> Bool:
  match i:
    case Sh.Exp.k{+c}:
      Word.quiet(w, c)
    case _:
      False{}

def Sites.quiet(ss: To.Sites()) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{w, b, i}, rest}:
      (Bool.not(U32.is_eq(b, 0)) || Place.quiet(w, i)) && Sites.quiet(rest)

def Quiet(c: Sh.Code) -> Bool:
  Sites.quiet(To.Code.sites(c, Nil{}))

def or.l(a: Bool, +b: Bool, h: Yes(a)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      K.ff(Yes(b), h)

def or.map(a: Bool, +b: Bool, +c: Bool, h: Yes(a || b), g: Yes(b) -> Yes(c)) -> Yes(a || c):
  match a:
    case True{}:
      {==}
    case False{}:
      g(h)

def word.quiet(w: Bool, +b: U32, +c: U32, +two: U32, h: Yes(Bool.not(U32.is_eq(b, 0)) || Word.quiet(w, c))) -> Yes(Touch.may(two, T.Touch{w, b, c})):
  match w:
    case True{}:
      or.map(Bool.not(U32.is_eq(b, 0)), Word.quiet(True{}, c), Writes(two, c), h, +g =>
        K.and.i(Bool.not(Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], c)), U32.is_lt(c, 128) || U32.is_lt(c, End(two)), K.and.l(Bool.not(Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], c)), U32.is_lt(c, 128), g),
          or.l(U32.is_lt(c, 128), U32.is_lt(c, End(two)), K.and.r(Bool.not(Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10, 52, 53, 40, 41, 54, 55, 5, 64, 65], c)), U32.is_lt(c, 128), g))))
    case False{}:
      or.map(Bool.not(U32.is_eq(b, 0)), Word.quiet(False{}, c), Reads.in(two, c), h, +g =>
        K.and.i(Reads(c), Under(two, c), K.and.l(Reads(c), U32.is_lt(c, 128), g), or.l(U32.is_lt(c, 128), U32.is_lt(c, End(two)), K.and.r(Reads(c), U32.is_lt(c, 128), g))))

def far(a: Bool, w: Bool, +b: U32, +j: U32, +two: U32, +e: {Bool.not(U32.is_eq(b, 0)) == a : Bool}, h: Yes(a || False{})) -> Yes(Touch.may(two, T.Touch{w, b, j})):
  match a w:
    case True{} True{}:
      or.l(Bool.not(U32.is_eq(b, 0)), Writes(two, j), e)
    case True{} False{}:
      or.l(Bool.not(U32.is_eq(b, 0)), Reads.in(two, j), e)
    case False{} +w0:
      K.ff(Yes(Touch.may(two, T.Touch{w0, b, j})), h)

def place.quiet(i: Sh.Exp, +w: Bool, +b: U32, +j: U32, +two: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, e: {Me.Exp.eval(i, 0, ws, ds) == Some{j} : Maybe<&2, U32>}, h: Yes(Bool.not(U32.is_eq(b, 0)) || Place.quiet(w, i))) -> Yes(Touch.may(two, T.Touch{w, b, j})):
  match i:
    case Sh.Exp.k{+c}:
      %K.some.inj(U32, c, j, e) : Yes(Touch.may(two, T.Touch{w, b, _}))
      word.quiet(w, b, c, two, h)
    case Sh.Exp.var{_}:
      far(Bool.not(U32.is_eq(b, 0)), w, b, j, two, {==}, h)
    case Sh.Exp.at{_, _}:
      far(Bool.not(U32.is_eq(b, 0)), w, b, j, two, {==}, h)
    case Sh.Exp.op{_, _, _}:
      far(Bool.not(U32.is_eq(b, 0)), w, b, j, two, {==}, h)
    case Sh.Exp.ones{_}:
      far(Bool.not(U32.is_eq(b, 0)), w, b, j, two, {==}, h)
    case Sh.Exp.pick{_, _, _}:
      far(Bool.not(U32.is_eq(b, 0)), w, b, j, two, {==}, h)
    case Sh.Exp.lane{}:
      far(Bool.not(U32.is_eq(b, 0)), w, b, j, two, {==}, h)

def quiet.one(ss: To.Sites(), +t: T.Touch, +ws: List<&2, U32>, +ds: Mm.Buffers, +two: U32, h: To.One.of(ss, t, 0, ws, ds), q: Yes(Sites.quiet(ss))) -> Yes(Touch.may(two, t)):
  match ss t h:
    case Nil{} +t0 h0:
      Empty.absurd(Yes(Touch.may(two, t0)), h0)
    case Con{To.Site{+v, +c, +e}, +rest} T.Touch{+w, +b, +j} Inl{((ev, eb), ej)}:
      place.quiet(e, w, b, j, two, ws, ds, ej, (%Equal.sym(U32, b, c, eb) : Yes(Bool.not(U32.is_eq(_, 0)) || Place.quiet(w, e)); %Equal.sym(Bool, w, v, ev) : Yes(Bool.not(U32.is_eq(c, 0)) || Place.quiet(_, e));
        K.and.l(Bool.not(U32.is_eq(c, 0)) || Place.quiet(v, e), Sites.quiet(rest), q)))
    case Con{To.Site{+v, +c, +e}, +rest} +t0 Inr{h0}:
      quiet.one(rest, t0, ws, ds, two, h0, K.and.r(Bool.not(U32.is_eq(c, 0)) || Place.quiet(v, e), Sites.quiet(rest), q))

def quiet.all(ts: T.Touches(), +ss: To.Sites(), +fs: List<&2, U32>, +vs: List<&2, U32>, +two: U32, h: To.All.reached(ts, ss, fs, 0, vs), +q: Yes(Sites.quiet(ss))) -> Yes(Touches.may(two, ts)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{(+ws, (+ds, (_, h0))), more}:
      one(t, rest, two, quiet.one(ss, t, ws, ds, two, h0, q), quiet.all(rest, ss, fs, vs, two, more, q))

def quiet(+c: Sh.Code, +two: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +q: Yes(Quiet(c)), +l: Yes(To.Code.leaves(c, Nil{}))) -> Fine(two, c, k, i, vs, m):
  quiet.all(T.Code.touches(c, 0, k, i, vs, m), To.Code.sites(c, Nil{}), Nil{}, vs, two, To.code(c, Nil{}, 0, k, i, Nil{}, vs, vs, m, l, Unit{}), q)

# the case k is quiet; i: the number of the first one
def Chain(c: Sh.Code, +k: U32, +i: U32) -> Bool:
  match c:
    case Sh.Code.case{+a, rest}:
      Bool.pick(Bool, U32.is_eq(i, k), Quiet(a) && To.Code.leaves(a, Nil{}), Chain(rest, k, U32.inc(i)))
    case Sh.Code.end{}:
      True{}
    case _:
      False{}

def chain.if(b: Bool, +a: Sh.Code, +rest: Sh.Code, +two: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: Yes(Bool.pick(Bool, b, Quiet(a) && To.Code.leaves(a, Nil{}), Chain(rest, k, U32.inc(i)))),
  go: Yes(Chain(rest, k, U32.inc(i))) -> Fine(two, rest, k, U32.inc(i), vs, m)) -> Yes(Touches.may(two, Bool.pick(T.Touches(), b, T.Code.touches(a, 0, k, i, vs, m), T.Code.touches(rest, 0, k, U32.inc(i), vs, m)))):
  match b h:
    case True{} +h0:
      quiet(a, two, k, i, vs, m, K.and.l(Quiet(a), To.Code.leaves(a, Nil{}), h0), K.and.r(Quiet(a), To.Code.leaves(a, Nil{}), h0))
    case False{} h0:
      go(h0)

def chain(c: Sh.Code, +two: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, h: Yes(Chain(c, k, i))) -> Fine(two, c, k, i, vs, m):
  match c h:
    case Sh.Code.case{+a, +rest} h0:
      chain.if(U32.is_eq(i, k), a, rest, two, k, i, vs, m, h0, h1 => chain(rest, two, k, U32.inc(i), vs, m, h1))
    case Sh.Code.end{} _:
      {==}
    case Sh.Code.set{+a, +b, +d} h0:
      K.ff(Fine(two, Sh.Code.set{a, b, d}, k, i, vs, m), h0)
    case Sh.Code.put{+a, +b, +d, +e} h0:
      K.ff(Fine(two, Sh.Code.put{a, b, d, e}, k, i, vs, m), h0)
    case Sh.Code.if{+a, +b, +d, +e} h0:
      K.ff(Fine(two, Sh.Code.if{a, b, d, e}, k, i, vs, m), h0)
    case Sh.Code.switch{+a, +b, +d} h0:
      K.ff(Fine(two, Sh.Code.switch{a, b, d}, k, i, vs, m), h0)
