import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./together.bend as T
import ./touched.bend as To
import ./writes.bend as W
import ./may_loose.bend as My
import ./may_wide.bend as Wd

# A word that no touch writes is left as it was
# =============================================
#
# LEMMA code: for any code, any word. The word counts also when the buffer ends before it (Raw), so that it is known after the buffer grows.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Wd() -> Data:
  Maybe<&2, Word(Nu.n32())>

def Raw.of(a: Maybe<&2, Mm.Buffer>, +j: U32) -> Wd():
  Maybe.map(&2, Mm.Buffer, Word(Nu.n32()), d => Mm.Buffer.word(d, j), a)

def Raw(m: Mm.Buffers, b: U32, +j: U32) -> Wd():
  Raw.of(Mm.Buffers.at(m, b), j)

# the touch does not write the word j of the buffer b
def Touch.spares(t: T.Touch, b: U32, j: U32) -> Bool:
  match t:
    case T.Touch{w, c, i}:
      Bool.not(w && (U32.is_eq(b, c) && U32.is_eq(j, i)))

def All.spare(ts: T.Touches(), +b: U32, +j: U32) -> Bool:
  match ts:
    case Nil{}:
      True{}
    case Con{t, rest}:
      Touch.spares(t, b, j) && All.spare(rest, b, j)

def Left(y: Maybe<&2, Me.St>, +b: U32, +j: U32, +r: Wd()) -> Data:
  match y:
    case None{}:
      Unit
    case Some{Me.St{_, d}}:
      {Raw(d, b, j) == r : Wd()}

# Parts of the touches
# --------------------

def both.l(xs: T.Touches(), +ys: T.Touches(), +b: U32, +j: U32, h: Yes(All.spare(T.Both(xs, ys), b, j))) -> Yes(All.spare(xs, b, j)):
  match xs h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} +h0:
      K.and.i(Touch.spares(t, b, j), All.spare(rest, b, j), K.and.l(Touch.spares(t, b, j), All.spare(T.Both(rest, ys), b, j), h0), both.l(rest, ys, b, j, K.and.r(Touch.spares(t, b, j), All.spare(T.Both(rest, ys), b, j), h0)))

def both.r(xs: T.Touches(), +ys: T.Touches(), +b: U32, +j: U32, h: Yes(All.spare(T.Both(xs, ys), b, j))) -> Yes(All.spare(ys, b, j)):
  match xs h:
    case Nil{} h0:
      h0
    case Con{+t, +rest} h0:
      both.r(rest, ys, b, j, K.and.r(Touch.spares(t, b, j), All.spare(T.Both(rest, ys), b, j), h0))

def next(y: Maybe<&2, U32>, -f: U32 -> T.Touches(), -g: U32 -> Maybe<&2, Me.St>, +b: U32, +j: U32, +r: Wd(), h: Yes(All.spare(T.Next(y, f), b, j)), k: @+x: U32 -> Yes(All.spare(f(x), b, j)) -> Left(g(x), b, j, r)) ->
  Left(Maybe.bind(&2, U32, Me.St, y, g), b, j, r):
  match y h:
    case None{} _:
      Unit{}
    case Some{+x} h0:
      k(x)(h0)

def after(y: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -g: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, +b: U32, +j: U32, +r: Wd(), h: Yes(All.spare(T.After(y, f), b, j)), l: Left(y, b, j, r),
  k: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> Yes(All.spare(f(ws)(ds), b, j)) -> {Raw(ds, b, j) == r : Wd()} -> Left(g(ws)(ds), b, j, r)) -> Left(Me.St.then(y, g), b, j, r):
  match y h l:
    case None{} _ _:
      Unit{}
    case Some{Me.St{+ws, +ds}} h0 l0:
      k(ws)(ds)(h0)(l0)

def picked(c: Bool, +xs: T.Touches(), +ys: T.Touches(), -p: Maybe<&2, Me.St>, -q: Maybe<&2, Me.St>, +b: U32, +j: U32, +r: Wd(), h: Yes(All.spare(Bool.pick(T.Touches(), c, xs, ys), b, j)),
  f: Yes(All.spare(xs, b, j)) -> Left(p, b, j, r), g: Yes(All.spare(ys, b, j)) -> Left(q, b, j, r)) -> Left(Bool.pick(Maybe<&2, Me.St>, c, p, q), b, j, r):
  match c h:
    case True{} h0:
      f(h0)
    case False{} h0:
      g(h0)

# One write
# ---------

def word.other(d: Mm.Buffer, +i: U32, +x: Word(Nu.n32()), +j: U32, h: {U32.is_eq(j, i) == False{} : Bool}) -> {Mm.Buffer.word(Mm.Buffer.with_word(d, i, x), j) == Mm.Buffer.word(d, j) : Word(Nu.n32())}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Maybe<&2, Word(Nu.n32())>, Word(Nu.n32()), z => Maybe.default(&2, Word(Nu.n32()), z, Word.zero(Nu.n32())),
        Tr.Tree.get(Word(Nu.n32()), Tr.Tree.set(Word(Nu.n32()), ws, i, x), j), Tr.Tree.get(Word(Nu.n32()), ws, j), Tp.other(Word(Nu.n32()), j, i, x, ws, h))

def is.off(q: Bool, h: Yes(Bool.not(q))) -> {q == False{} : Bool}:
  match q:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# the word i of the buffer c gets x
def put.raw(s: Bool, +m: Mm.Buffers, +c: U32, +i: U32, +x: Word(Nu.n32()), +d: Mm.Buffer, +b: U32, +j: U32, +e: {Mm.Buffers.at(m, c) == Some{d} : Maybe<&2, Mm.Buffer>}, +es: {U32.is_eq(b, c) == s : Bool}, h: Yes(Bool.not(s && U32.is_eq(j, i)))) ->
  {Raw(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, i, x)), b, j) == Raw(m, b, j) : Wd()}:
  match s:
    case True{}:
      +o = U.u32.eq(b, c, es)
      %Equal.sym(U32, b, c, o) : {Raw(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, i, x)), _, j) == Raw(m, _, j) : Wd()}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, i, x)), c), Some{Mm.Buffer.with_word(d, i, x)}, W.with.same(m, c, Mm.Buffer.with_word(d, i, x))) : {Raw.of(_, j) == Raw(m, c, j) : Wd()}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, c), Some{d}, e) : {Some{Mm.Buffer.word(Mm.Buffer.with_word(d, i, x), j)} == Raw.of(_, j) : Wd()}
      Equal.cong(Word(Nu.n32()), Wd(), z => Some{z}, Mm.Buffer.word(Mm.Buffer.with_word(d, i, x), j), Mm.Buffer.word(d, j), word.other(d, i, x, j, is.off(U32.is_eq(j, i), h)))
    case False{}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Wd(), a => Raw.of(a, j), Mm.Buffers.at(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, i, x)), b), Mm.Buffers.at(m, b), W.with.other(m, c, Mm.Buffer.with_word(d, i, x), b, es))

def wrote.if(p: Bool, +m: Mm.Buffers, +c: U32, +i: U32, +x: U32, +d: Mm.Buffer, +b: U32, +j: U32, +vs: List<&2, U32>, +r: Wd(), +e: {Mm.Buffers.at(m, c) == Some{d} : Maybe<&2, Mm.Buffer>}, h: Yes(Bool.not(U32.is_eq(b, c) && U32.is_eq(j, i))), g: {Raw(m, b, j) == r : Wd()}) ->
  Left(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Bool.pick(Maybe<&2, Mm.Buffers>, p, Some{Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, i, Me.Word.of(x)))}, None{})), b, j, r):
  match p:
    case True{}:
      Equal.trans(Wd(), Raw(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, i, Me.Word.of(x))), b, j), Raw(m, b, j), r, put.raw(U32.is_eq(b, c), m, c, i, Me.Word.of(x), d, b, j, e, {==}, h), g)
    case False{}:
      Unit{}

def wrote(a: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +c: U32, +i: U32, +x: U32, +b: U32, +j: U32, +vs: List<&2, U32>, +r: Wd(), +e: {Mm.Buffers.at(m, c) == a : Maybe<&2, Mm.Buffer>}, h: Yes(Bool.not(U32.is_eq(b, c) && U32.is_eq(j, i))), g: {Raw(m, b, j) == r : Wd()}) ->
  Left(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Maybe.bind(&2, Mm.Buffer, Mm.Buffers, a, d => Me.Write.of(m, c, i, x, d))), b, j, r):
  match a:
    case None{}:
      Unit{}
    case Some{+d}:
      wrote.if(Me.Has(d, i), m, c, i, x, d, b, j, vs, r, e, h, g)

# after the write comes the rest
def then.put(y: Maybe<&2, Mm.Buffers>, +vs: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -g: Mm.Buffers -> Maybe<&2, Me.St>, +b: U32, +j: U32, +r: Wd(), h: Yes(All.spare(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, y), f), b, j)),
  l: Left(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, y), b, j, r), k: @+ds: Mm.Buffers -> Yes(All.spare(f(vs)(ds), b, j)) -> {Raw(ds, b, j) == r : Wd()} -> Left(g(ds), b, j, r)) -> Left(Maybe.bind(&2, Mm.Buffers, Me.St, y, g), b, j, r):
  match y h l:
    case None{} _ _:
      Unit{}
    case Some{+ds} h0 l0:
      k(ds)(h0)(l0)

# Code
# ----

# LEMMA. r: the word before
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +b: U32, +j: U32, +r: Wd(), +h: Yes(All.spare(T.Code.touches(c, n, k, i, vs, m), b, j)), +g: {Raw(m, b, j) == r : Wd()}) -> Left(Me.Code.run(c, n, k, i, vs, m), b, j, r):
  match c:
    case Sh.Code.end{}:
      g
    case Sh.Code.set{+v, +e, +d}:
      next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), b, j, r,
        both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), b, j, h), +x => h0 => code(d, n, k, i, Me.With(U32, vs, v, 0, x), m, b, j, r, h0, g))
    case Sh.Code.put{+c0, +at, +e, +d}:
      next(Me.Exp.eval(at, n, vs, m), +y => Con{T.Touch{True{}, c0, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, c0, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))},
        +y => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, c0, y, x), cs => Me.Code.run(d, n, k, i, vs, cs))), b, j, r,
        both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +y => Con{T.Touch{True{}, c0, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, c0, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), b, j,
          both.r(T.Exp.touches(at, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(at, n, vs, m), +y => Con{T.Touch{True{}, c0, y}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, c0, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), b, j, h)),
        +y => +h0 =>
          +more = T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, c0, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))
          next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, c0, y, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, c0, y, x), cs => Me.Code.run(d, n, k, i, vs, cs)), b, j, r,
            K.and.r(Touch.spares(T.Touch{True{}, c0, y}, b, j), All.spare(more, b, j), h0), +x => h1 =>
              then.put(Me.Write(m, c0, y, x), vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), cs => Me.Code.run(d, n, k, i, vs, cs), b, j, r, h1,
                wrote(Mm.Buffers.at(m, c0), m, c0, y, x, b, j, vs, r, {==}, K.and.l(Touch.spares(T.Touch{True{}, c0, y}, b, j), All.spare(more, b, j), h0), g), +ds => h2 => g2 => code(d, n, k, i, vs, ds, b, j, r, h2, g2))))
    case Sh.Code.if{+t, +a, +z, +d}:
      next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(z, n, k, i, vs, m)),
          T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(z, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))),
        x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(z, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), b, j, r,
        both.r(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(z, n, k, i, vs, m)),
          T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(z, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), b, j, h),
        +x => +h0 =>
          +ta = Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(z, n, k, i, vs, m))
          +td = T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(z, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))
          after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(z, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => Me.Code.run(d, n, k, i, ws, cs), b, j, r, both.r(ta, td, b, j, h0),
            picked(U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(z, n, k, i, vs, m), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(z, n, k, i, vs, m), b, j, r, both.l(ta, td, b, j, h0),
              h1 => code(a, n, k, i, vs, m, b, j, r, h1, g), h1 => code(z, n, k, i, vs, m, b, j, r, h1, g)),
            +ws => +ds => h2 => g2 => code(d, n, k, i, ws, ds, b, j, r, h2, g2)))
    case Sh.Code.switch{+e, +cs, +d}:
      next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))),
        x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), b, j, r,
        both.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), b, j, h),
        +x => +h0 =>
          +ta = T.Code.touches(cs, n, x, 0, vs, m)
          +td = T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))
          after(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds), ws => ds => Me.Code.run(d, n, k, i, ws, ds), b, j, r, both.r(ta, td, b, j, h0),
            code(cs, n, x, 0, vs, m, b, j, r, both.l(ta, td, b, j, h0), g), +ws => +ds => h2 => g2 => code(d, n, k, i, ws, ds, b, j, r, h2, g2)))
    case Sh.Code.case{+a, +rest}:
      picked(U32.is_eq(i, k), T.Code.touches(a, n, k, i, vs, m), T.Code.touches(rest, n, k, U32.inc(i), vs, m), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(rest, n, k, U32.inc(i), vs, m), b, j, r, h,
        h1 => code(a, n, k, i, vs, m, b, j, r, h1, g), h1 => code(rest, n, k, U32.inc(i), vs, m, b, j, r, h1, g))

# Which touches spare a word
# --------------------------

# a word of control after the frames of two
def Past(+two: U32, +j: U32) -> Data:
  {(U32.is_lt(j, 128) || U32.is_lt(j, My.End(two))) == False{} : Bool}

def past.word(q: Bool, +i: U32, +two: U32, +j: U32, +e: {U32.is_eq(j, i) == q : Bool}, +p: Past(two, j), h: Yes(Wd.Writes(two, i))) -> Yes(Bool.not(q)):
  match q:
    case True{}:
      K.ft(Yes(False{}), Equal.trans(Bool, True{}, U32.is_lt(j, 128) || U32.is_lt(j, My.End(two)), False{}, Equal.sym(Bool, U32.is_lt(j, 128) || U32.is_lt(j, My.End(two)), True{},
        K.and.r(Bool.not(My.Among([1, 46, 47, 48, 49, 2, 6, 7, 8, 9, 10], j)), U32.is_lt(j, 128) || U32.is_lt(j, My.End(two)), (%Equal.sym(U32, j, i, U.u32.eq(j, i, e)) : Yes(Wd.Writes(two, _)); h))), p))
    case False{}:
      {==}

def past.buffer(s: Bool, +c: U32, +i: U32, +two: U32, +j: U32, +e: {U32.is_eq(0, c) == s : Bool}, +p: Past(two, j), h: Yes(Wd.Touch.may(two, T.Touch{True{}, c, i}))) -> Yes(Bool.not(s && U32.is_eq(j, i))):
  match s:
    case True{}:
      past.word(U32.is_eq(j, i), i, two, j, {==}, p, (%Equal.sym(U32, 0, c, U.u32.eq(0, c, e)) : Yes(Wd.Touch.may(two, T.Touch{True{}, _, i})); h))
    case False{}:
      {==}

def past.touch(w: Bool, +c: U32, +i: U32, +two: U32, +j: U32, +p: Past(two, j), h: Yes(Wd.Touch.may(two, T.Touch{w, c, i}))) -> Yes(Touch.spares(T.Touch{w, c, i}, 0, j)):
  match w h:
    case True{} h0:
      past.buffer(U32.is_eq(0, c), c, i, two, j, {==}, p, h0)
    case False{} _:
      {==}

# LEMMA: what may be touched spares each word after the frames
def past(ts: T.Touches(), +two: U32, +j: U32, +p: Past(two, j), h: Yes(Wd.Touches.may(two, ts))) -> Yes(All.spare(ts, 0, j)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{T.Touch{+w, +c, +i}, +rest} +h0:
      K.and.i(Touch.spares(T.Touch{w, c, i}, 0, j), All.spare(rest, 0, j), past.touch(w, c, i, two, j, p, K.and.l(Wd.Touch.may(two, T.Touch{w, c, i}), Wd.Touches.may(two, rest), h0)),
        past(rest, two, j, p, K.and.r(Wd.Touch.may(two, T.Touch{w, c, i}), Wd.Touches.may(two, rest), h0)))

# no site of the code writes the buffer b
def Sites.spare(ss: To.Sites(), +b: U32) -> Bool:
  match ss:
    case Nil{}:
      True{}
    case Con{To.Site{w, c, _}, rest}:
      Bool.not(w && U32.is_eq(b, c)) && Sites.spare(rest, b)

def not.more(a: Bool, s: Bool, +q: Bool, h: Yes(Bool.not(a && s))) -> Yes(Bool.not(a && (s && q))):
  match a s h:
    case True{} True{} h0:
      K.ff(Yes(Bool.not(q)), h0)
    case True{} False{} _:
      {==}
    case False{} _ _:
      {==}

def site.is(t: T.Touch, +v: Bool, +c: U32, +y: Sh.Exp, +ws: List<&2, U32>, +ds: Mm.Buffers, +n: U32, +b: U32, +j: U32, h: To.Is(t, To.Site{v, c, y}, n, ws, ds), +q: Yes(Bool.not(v && U32.is_eq(b, c)))) -> Yes(Touch.spares(t, b, j)):
  match t h:
    case T.Touch{+w, +d, +i} Tuple{Tuple{+e1, +e2}, _}:
      not.more(w, U32.is_eq(b, d), U32.is_eq(j, i), (%Equal.sym(Bool, w, v, e1) : Yes(Bool.not(_ && U32.is_eq(b, d))); %Equal.sym(U32, d, c, e2) : Yes(Bool.not(v && U32.is_eq(b, _))); q))

def site.one(ss: To.Sites(), t: T.Touch, +ws: List<&2, U32>, +ds: Mm.Buffers, +n: U32, +b: U32, +j: U32, h: To.One.of(ss, t, n, ws, ds), q: Yes(Sites.spare(ss, b))) -> Yes(Touch.spares(t, b, j)):
  match ss h q:
    case Nil{} h0 _:
      Empty.absurd(Yes(Touch.spares(t, b, j)), h0)
    case Con{To.Site{+v, +c, +y}, +rest} Inl{h0} q0:
      site.is(t, v, c, y, ws, ds, n, b, j, h0, K.and.l(Bool.not(v && U32.is_eq(b, c)), Sites.spare(rest, b), q0))
    case Con{To.Site{+v, +c, +y}, +rest} Inr{h0} q0:
      site.one(rest, t, ws, ds, n, b, j, h0, K.and.r(Bool.not(v && U32.is_eq(b, c)), Sites.spare(rest, b), q0))

# LEMMA: so no touch of a run writes it
def sites(ts: T.Touches(), +ss: To.Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, +b: U32, +j: U32, h: To.All.reached(ts, ss, fs, n, vs), +q: Yes(Sites.spare(ss, b))) -> Yes(All.spare(ts, b, j)):
  match ts h:
    case Nil{} _:
      {==}
    case Con{+t, +rest} Tuple{(+ws, (+ds, (_, h0))), more}:
      K.and.i(Touch.spares(t, b, j), All.spare(rest, b, j), site.one(ss, t, ws, ds, n, b, j, h0, q), sites(rest, ss, fs, n, vs, b, j, more, q))
