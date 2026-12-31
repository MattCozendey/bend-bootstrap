import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ./together.bend as T
import ./together_writes.bend as Wr
import ./together_marks.bend as Ma
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_code.bend as Ct
import ./together_shader.bend as Ss

# What a shader means on other buffers
# ====================================
#
# When the buffers u have the same words as m wherever the shader touches one, it means the same on u: the same variables, and the same writes.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# m and u have the same word at each place of ts
def Agree(ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{_, +b, +i}, rest}:
      K.P2({Me.Read(m, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}, Agree(rest, m, u))

def Buf(t: T.Touch) -> U32:
  match t:
    case T.Touch{_, b, _}:
      b

def Place(t: T.Touch) -> U32:
  match t:
    case T.Touch{_, _, i}:
      i

def agree.at(ts: T.Touches(), +w: Bool, +b: U32, +i: U32, +m: Mm.Buffers, +u: Mm.Buffers, h: Agree(ts, m, u), g: St.In(T.Touch{w, b, i}, ts)) -> {Me.Read(m, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}:
  match ts h g:
    case Nil{} _ z:
      Empty.absurd({Me.Read(m, b, i) == Me.Read(u, b, i) : Maybe<&2, U32>}, z)
    case Con{T.Touch{+v, +c, +j}, rest} Tuple{a, _} Inl{+e}:
      %Equal.sym(U32, b, c, Equal.cong(T.Touch, U32, t => Buf(t), T.Touch{w, b, i}, T.Touch{v, c, j}, e)) : {Me.Read(m, _, i) == Me.Read(u, _, i) : Maybe<&2, U32>}
      %Equal.sym(U32, i, j, Equal.cong(T.Touch, U32, t => Place(t), T.Touch{w, b, i}, T.Touch{v, c, j}, e)) : {Me.Read(m, c, _) == Me.Read(u, c, _) : Maybe<&2, U32>}
      a
    case Con{T.Touch{+v, +c, +j}, rest} Tuple{_, r} Inr{z}:
      agree.at(rest, w, b, i, m, u, r, z)

# A write
# -------

def word.of(d: Mm.Buffer, +j: U32, +x: Word(32n)) -> {Me.Read.of(Mm.Buffer.with_word(d, j, x), j) == Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, j)) : Maybe<&2, U32>}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      %Equal.sym(Maybe<&2, Word(32n)>, Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, j, x), j), Some{x}, Tp.set(Word(32n), j, x, ws)) :
        {Bool.pick(Maybe<&2, U32>, U32.is_lt(j, 1073741824) && U32.is_lt(j, n), Some{U32{Maybe.default(&2, Word(32n), _, Word.zero(32n))}}, None{})
          == Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(Mm.Buffer{n, ws, cs}, j)) : Maybe<&2, U32>}
      Ma.pick.map(U32.is_lt(j, 1073741824) && U32.is_lt(j, n), U32{Mm.Buffer.word(Mm.Buffer{n, ws, cs}, j)}, U32{x})

def word.other(d: Mm.Buffer, +i: U32, +j: U32, +x: Word(32n), h: {U32.is_eq(i, j) == False{} : Bool}) -> {Me.Read.of(Mm.Buffer.with_word(d, j, x), i) == Me.Read.of(d, i) : Maybe<&2, U32>}:
  match d:
    case Mm.Buffer{+n, +ws, +cs}:
      Equal.cong(Maybe<&2, Word(32n)>, Maybe<&2, U32>, z => Bool.pick(Maybe<&2, U32>, U32.is_lt(i, 1073741824) && U32.is_lt(i, n), Some{U32{Maybe.default(&2, Word(32n), z, Word.zero(32n))}}, None{}),
        Tr.Tree.get(Word(32n), Tr.Tree.set(Word(32n), ws, j, x), i), Tr.Tree.get(Word(32n), ws, i), Tp.other(Word(32n), i, j, x, ws, h))

def word.new(s: Bool, +d: Mm.Buffer, +i: U32, +j: U32, +x: Word(32n), +h: {U32.is_eq(i, j) == s : Bool}) ->
  {Me.Read.of(Mm.Buffer.with_word(d, j, x), i) == Bool.pick(Maybe<&2, U32>, s, Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, i)), Me.Read.of(d, i)) : Maybe<&2, U32>}:
  match s:
    case False{}:
      word.other(d, i, j, x, h)
    case True{}:
      %Equal.sym(U32, i, j, U.u32.eq(i, j, h)) : {Me.Read.of(Mm.Buffer.with_word(d, j, x), _) == Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, _)) : Maybe<&2, U32>}
      word.of(d, j, x)

def put.new(s: Bool, +m: Mm.Buffers, +d: Mm.Buffer, +b: U32, +i: U32, +c: U32, +j: U32, +x: Word(32n), +h: {U32.is_eq(b, c) == s : Bool}, +e: {Mm.Buffers.at(m, c) == Some{d} : Maybe<&2, Mm.Buffer>}) ->
  {Me.Read(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, j, x)), b, i) == Bool.pick(Maybe<&2, U32>, s && U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read(m, b, i)), Me.Read(m, b, i)) : Maybe<&2, U32>}:
  match s:
    case False{}:
      Equal.cong(Maybe<&2, Mm.Buffer>, Maybe<&2, U32>, z => Ma.Reads(z, i), Mm.Buffers.at(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, j, x)), b), Mm.Buffers.at(m, b), Wr.at.other(m, c, b, Mm.Buffer.with_word(d, j, x), h))
    case True{}:
      %Equal.sym(U32, b, c, U.u32.eq(b, c, h)) :
        {Me.Read(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, j, x)), _, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read(m, _, i)), Me.Read(m, _, i)) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(m, c), Some{d}, e) :
        {Me.Read(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, j, x)), c, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Ma.Reads(_, i)), Ma.Reads(_, i)) : Maybe<&2, U32>}
      %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(Mm.Buffers.with(m, c, Mm.Buffer.with_word(d, j, x)), c), Some{Mm.Buffer.with_word(d, j, x)}, Wr.at.new(m, c, Mm.Buffer.with_word(d, j, x))) :
        {Ma.Reads(_, i) == Bool.pick(Maybe<&2, U32>, U32.is_eq(i, j), Maybe.map(&2, U32, U32, _ => U32{x}, Me.Read.of(d, i)), Me.Read.of(d, i)) : Maybe<&2, U32>}
      word.new(U32.is_eq(i, j), d, i, j, x, {==})

# the buffers u after a write of x to a word that is there
def Wrote(+u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +u2: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffer, +d => K.P2({Mm.Buffers.at(u, b) == Some{d} : Maybe<&2, Mm.Buffer>}, {Mm.Buffers.with(u, b, Mm.Buffer.with_word(d, j, Me.Word.of(x))) == u2 : Mm.Buffers})>

def wrote(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +m2: Mm.Buffers, e: {Mm.Buffers.at(m, b) == q : Maybe<&2, Mm.Buffer>},
  h: {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, q, c => Me.Write.of(m, b, j, x, c)) == Some{m2} : Maybe<&2, Mm.Buffers>}) -> K.P2(Wrote(m, b, j, x, m2), Yes(Maybe.is_some(&2, U32, Ma.Reads(q, j)))):
  match q:
    case None{}:
      Tp.none.some(K.P2(Wrote(m, b, j, x, m2), Yes(False{})), Mm.Buffers, m2, h)
    case Some{+d}:
      +p = E.pick.is(Mm.Buffers, Me.Has(d, j), Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(x))), m2, h)
      ((d, (e, K.p2.snd(Yes(Me.Has(d, j)), {Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(x))) == m2 : Mm.Buffers}, p))),
        Xt.read.some(Me.Has(d, j), U32{Mm.Buffer.word(d, j)}, K.p2.fst(Yes(Me.Has(d, j)), {Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(x))) == m2 : Mm.Buffers}, p)))

def some.has(b: Bool, -x: U32, h: Yes(Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{x}, None{})))) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

# a word that can be read can be written
def Writes(+u: Mm.Buffers, +b: U32, +j: U32, +x: U32) -> Data:
  Sigma<&2, &2, Mm.Buffers, +u2 => K.P2({Me.Write(u, b, j, x) == Some{u2} : Maybe<&2, Mm.Buffers>}, Wrote(u, b, j, x, u2))>

def writes(q: Maybe<&2, Mm.Buffer>, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +e: {Mm.Buffers.at(u, b) == q : Maybe<&2, Mm.Buffer>}, h: Yes(Maybe.is_some(&2, U32, Ma.Reads(q, j)))) -> Writes(u, b, j, x):
  match q:
    case None{}:
      K.ff(Writes(u, b, j, x), h)
    case Some{+d}:
      (Mm.Buffers.with(u, b, Mm.Buffer.with_word(d, j, Me.Word.of(x))), ((%Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(u, b), Some{d}, e) :
          {Maybe.bind(&2, Mm.Buffer, Mm.Buffers, _, c => Me.Write.of(u, b, j, x, c)) == Some{Mm.Buffers.with(u, b, Mm.Buffer.with_word(d, j, Me.Word.of(x)))} : Maybe<&2, Mm.Buffers>};
          Equal.cong(Bool, Maybe<&2, Mm.Buffers>, z => Bool.pick(Maybe<&2, Mm.Buffers>, z, Some{Mm.Buffers.with(u, b, Mm.Buffer.with_word(d, j, Me.Word.of(x)))}, None{}), Me.Has(d, j), True{}, some.has(Me.Has(d, j), U32{Mm.Buffer.word(d, j)}, h))),
        (d, (e, {==}))))

def wrote.new(+m: Mm.Buffers, +c: U32, +j: U32, +x: U32, +m2: Mm.Buffers, h: Wrote(m, c, j, x, m2), +b: U32, +i: U32) -> {Me.Read(m2, b, i) == Ma.New(Wr.Ev.write{c, j, Me.Word.of(x)}, b, i, Me.Read(m, b, i)) : Maybe<&2, U32>}:
  match h:
    case (+d, (+e, g)):
      %g : {Me.Read(_, b, i) == Ma.New(Wr.Ev.write{c, j, Me.Word.of(x)}, b, i, Me.Read(m, b, i)) : Maybe<&2, U32>}
      put.new(U32.is_eq(b, c), m, d, b, i, c, j, Me.Word.of(x), {==}, e)

def agree.write(ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +m2: Mm.Buffers, +u2: Mm.Buffers, h: Agree(ts, m, u), +p: Wrote(m, b, j, x, m2), +q: Wrote(u, b, j, x, u2)) -> Agree(ts, m2, u2):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +c, +i}, rest} Tuple{a, r}:
      (K.trans3(Maybe<&2, U32>, Me.Read(m2, c, i), Ma.New(Wr.Ev.write{b, j, Me.Word.of(x)}, c, i, Me.Read(m, c, i)), Ma.New(Wr.Ev.write{b, j, Me.Word.of(x)}, c, i, Me.Read(u, c, i)), Me.Read(u2, c, i),
          wrote.new(m, b, j, x, m2, p, c, i), Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Ma.New(Wr.Ev.write{b, j, Me.Word.of(x)}, c, i, z), Me.Read(m, c, i), Me.Read(u, c, i), a),
          Equal.sym(Maybe<&2, U32>, Me.Read(u2, c, i), Ma.New(Wr.Ev.write{b, j, Me.Word.of(x)}, c, i, Me.Read(u, c, i)), wrote.new(u, b, j, x, u2, q, c, i))),
        agree.write(rest, m, u, b, j, x, m2, u2, r, p, q))

# Expressions
# -----------

def exp(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, +tc: Xt.Subs(T.Exp.touches(e, n, vs, m), ts), +a: Agree(ts, m, u)) ->
  {Me.Exp.eval(e, n, vs, u) == Some{x} : Maybe<&2, U32>}:
  match e:
    case Sh.Exp.k{+k}:
      h
    case Sh.Exp.var{+i}:
      h
    case Sh.Exp.lane{}:
      h
    case Sh.Exp.at{+b, +i}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.at{b, i}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(i, n, vs, m), v => Me.Read(m, b, v), x, h,
        v => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(i, n, vs, u), Some{v}, exp(i, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, tc), a)) :
          {Maybe.bind(&2, U32, U32, _, j => Me.Read(u, b, j)) == Some{x} : Maybe<&2, U32>};
          Equal.trans(Maybe<&2, U32>, Me.Read(u, b, v), Me.Read(m, b, v), Some{x}, Equal.sym(Maybe<&2, U32>, Me.Read(m, b, v), Me.Read(u, b, v), agree.at(ts, False{}, b, v, m, u, a,
            K.p2.fst(St.In(T.Touch{False{}, b, v}, ts), Unit, Xt.subs.next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], v, ts,
              Xt.subs.r(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, tc), p)))), q)))
    case Sh.Exp.op{+o, +y, +z}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g)), x, h,
        v => p => q => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.op{o, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(z, n, vs, m), g => Me.Bin.eval(o, v, g), x, q,
          g => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(y, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tc), a)) :
            {Maybe.bind(&2, U32, U32, _, +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), d => Me.Bin.eval(o, c, d))) == Some{x} : Maybe<&2, U32>};
            (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(z, n, vs, u), Some{g}, exp(z, n, vs, ts, m, u, g, p2, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tc), a)) :
              {Maybe.bind(&2, U32, U32, _, d => Me.Bin.eval(o, v, d)) == Some{x} : Maybe<&2, U32>}; q2))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.ones{y}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), v => Some{Me.Ones(v)}, x, h,
        v => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(y, n, vs, ts, m, u, v, p, tc, a)) : {Maybe.bind(&2, U32, U32, _, c => Some{Me.Ones(c)}) == Some{x} : Maybe<&2, U32>}; q))
    case Sh.Exp.pick{+c, +y, +z}:
      +tr = Xt.subs.r(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m)), ts, tc)
      X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(c, n, vs, m),
        +v => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)})), x, h,
        v => p => q => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(y, n, vs, m), +g => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}), x, q,
          g => p2 => q2 => X.given(U32, U32, {Me.Exp.eval(Sh.Exp.pick{c, y, z}, n, vs, u) == Some{x} : Maybe<&2, U32>}, Me.Exp.eval(z, n, vs, m), s => Some{Me.Pick(v, g, s)}, x, q2,
            s => p3 => q3 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(c, n, vs, u), Some{v}, exp(c, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m)), ts, tc), a)) :
              {Maybe.bind(&2, U32, U32, _, +i => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, u), +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), k => Some{Me.Pick(i, j, k)}))) == Some{x} : Maybe<&2, U32>};
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{g}, exp(y, n, vs, ts, m, u, g, p2, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tr), a)) :
                {Maybe.bind(&2, U32, U32, _, +j => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, u), k => Some{Me.Pick(v, j, k)})) == Some{x} : Maybe<&2, U32>};
                (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(z, n, vs, u), Some{s}, exp(z, n, vs, ts, m, u, s, p3, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Exp.touches(z, n, vs, m), ts, tr), a)) :
                  {Maybe.bind(&2, U32, U32, _, k => Some{Me.Pick(v, g, k)}) == Some{x} : Maybe<&2, U32>}; q3))))))

# Code
# ----

# r, what the code gives on u, is the same as s, what it gives on m
def Res(+ts: T.Touches(), r: Maybe<&2, Me.St>, +s: Me.St) -> Data:
  Sigma<&2, &2, Mm.Buffers, +u2 => K.P2({r == Some{Me.St{C.St.vs(s), u2}} : Maybe<&2, Me.St>}, Agree(ts, C.St.bs(s), u2))>

def then(+ts: T.Touches(), -r: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, +p: Me.St, +s: Me.St, h: Res(ts, r, p),
  k: @+u2: Mm.Buffers -> @+a: Agree(ts, C.St.bs(p), u2) -> Res(ts, f(C.St.vs(p))(u2), s)) -> Res(ts, Me.St.then(r, f), s):
  match h:
    case (+u2, (+e, +a)):
      %Equal.sym(Maybe<&2, Me.St>, r, Some{Me.St{C.St.vs(p), u2}}, e) : Res(ts, Me.St.then(_, f), s)
      k(u2)(a)

def branch(b: Bool, +ts: T.Touches(), -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -A2: Maybe<&2, Me.St>, -B2: Maybe<&2, Me.St>, -TA: T.Touches(), -TB: T.Touches(), +s: Me.St,
  h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, g: Xt.Subs(Bool.pick(T.Touches(), b, TA, TB), ts),
  x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TA, ts) -> Res(ts, A2, s), y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TB, ts) -> Res(ts, B2, s)) ->
  Res(ts, Bool.pick(Maybe<&2, Me.St>, b, A2, B2), s):
  match b:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

def some.yes(-m: Maybe<&2, U32>, -r: Maybe<&2, U32>, e: {m == r : Maybe<&2, U32>}, h: Yes(Maybe.is_some(&2, U32, m))) -> Yes(Maybe.is_some(&2, U32, r)):
  %e : Yes(Maybe.is_some(&2, U32, _))
  h

def put.go(+ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, -f: Mm.Buffers -> Maybe<&2, Me.St>, +s: Me.St, +w: Wrote(m, b, j, x, z), +a: Agree(ts, m, u),
  v: Writes(u, b, j, x), k: @+u2: Mm.Buffers -> @+a: Agree(ts, z, u2) -> Res(ts, f(u2), s)) -> Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), f), s):
  match v:
    case (+u2, (e, +w2)):
      %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(u, b, j, x), Some{u2}, e) : Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, _, f), s)
      k(u2)(agree.write(ts, m, u, b, j, x, z, u2, a, w, w2))

def put(+ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, -f: Mm.Buffers -> Maybe<&2, Me.St>, +s: Me.St, +p: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>},
  +a: Agree(ts, m, u), +g: St.In(T.Touch{True{}, b, j}, ts), k: @+u2: Mm.Buffers -> @+a: Agree(ts, z, u2) -> Res(ts, f(u2), s)) -> Res(ts, Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, j, x), f), s):
  +w = wrote(Mm.Buffers.at(m, b), m, b, j, x, z, {==}, p)
  put.go(ts, m, u, b, j, x, z, f, s, K.p2.fst(Wrote(m, b, j, x, z), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j))), w), a,
    writes(Mm.Buffers.at(u, b), u, b, j, x, {==}, some.yes(Me.Read(m, b, j), Me.Read(u, b, j), agree.at(ts, True{}, b, j, m, u, a, g), K.p2.snd(Wrote(m, b, j, x, z), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j))), w))), k)

def ended(+ts: T.Touches(), +vs: List<&2, U32>, +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}, +a: Agree(ts, m, u)) -> Res(ts, Some{Me.St{vs, u}}, s):
  %Tp.some.inj(Me.St, Me.St{vs, m}, s, h) : Res(ts, Some{Me.St{vs, u}}, _)
  (u, ({==}, a))

# LAW: code gives the same on u
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts), +a: Agree(ts, m, u)) -> Res(ts, Me.Code.run(c, n, k, i, vs, u), s):
  match c:
    case Sh.Code.end{}:
      ended(ts, vs, m, u, s, h, a)
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.set{v, e, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        x => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), a)) :
          Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, y), u)), s);
          code(d, n, k, i, Me.With(U32, vs, v, 0, x), ts, m, u, s, q, Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), p), a)))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        v => p => q => X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Res(ts, Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, u), s), Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            z => p3 => q3 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, u), Some{v}, exp(y, n, vs, ts, m, u, v, p, Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc), a)) :
              Res(ts, Maybe.bind(&2, U32, Me.St, _, +w => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, u), o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, w, o), cs => Me.Code.run(d, n, k, i, vs, cs)))), s);
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p2, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), a)) :
                Res(ts, Maybe.bind(&2, U32, Me.St, _, o => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(u, b, v, o), cs => Me.Code.run(d, n, k, i, vs, cs))), s);
                put(ts, m, u, b, v, x, z, cs => Me.Code.run(d, n, k, i, vs, cs), s, p3, a,
                  K.p2.fst(St.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), p)),
                  u2 => a2 => code(d, n, k, i, vs, ts, z, u2, s, q3, Ct.subs.write(Me.Write(m, b, v, x), vs, ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), z, ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), x, ts, K.p2.snd(St.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), ts), Xt.subs.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))})), ts, tc)), p)), p2), p3), a2)))))))
    case Sh.Code.if{+e, +a1, +b, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), s, h,
        x => p => q => C.ran(Res(ts, Me.Code.run(Sh.Code.if{e, a1, b, d}, n, k, i, vs, u), s), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), s, q,
          ws => cs => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), a)) :
            Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs))), s);
            then(ts, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u)), ws => cs => Me.Code.run(d, n, k, i, ws, cs), Me.St{ws, cs}, s,
              branch(U32.is_ne(x, 0), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(b, n, k, i, vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), Me.St{ws, cs}, p2,
                Xt.subs.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)),
                p3 => tg => code(a1, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a), p3 => tg => code(b, n, k, i, vs, ts, m, u, Me.St{ws, cs}, p3, tg, a)),
              u2 => a2 => code(d, n, k, i, ws, ts, cs, u2, s, q2, Ct.subs.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), ws, cs, ts, Xt.subs.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), p2), a2)))))
    case Sh.Code.switch{+e, +cs, +d}:
      X.given(U32, Me.St, Res(ts, Me.Code.run(Sh.Code.switch{e, cs, d}, n, k, i, vs, u), s), Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds)), s, h,
        x => p => q => C.ran(Res(ts, Me.Code.run(Sh.Code.switch{e, cs, d}, n, k, i, vs, u), s), Me.Code.run(cs, n, x, 0, vs, m), ws => ds => Me.Code.run(d, n, k, i, ws, ds), s, q,
          ws => ds => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, u), Some{x}, exp(e, n, vs, ts, m, u, x, p, Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), a)) :
            Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Me.St.then(Me.Code.run(cs, n, y, 0, vs, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds))), s);
            then(ts, Me.Code.run(cs, n, x, 0, vs, u), ws => ds => Me.Code.run(d, n, k, i, ws, ds), Me.St{ws, ds}, s,
              code(cs, n, x, 0, vs, ts, m, u, Me.St{ws, ds}, p2, Xt.subs.l(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), a),
              u2 => a2 => code(d, n, k, i, ws, ts, ds, u2, s, q2, Ct.subs.after(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2), ws, ds, ts, Xt.subs.r(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)), ts, Xt.subs.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs2 => T.Code.touches(d, n, k, i, ws, cs2)))), ts, tc), p)), p2), a2)))))
    case Sh.Code.case{+a1, +cs}:
      branch(U32.is_eq(i, k), ts, Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(cs, n, k, U32.inc(i), vs, m), Me.Code.run(a1, n, k, i, vs, u), Me.Code.run(cs, n, k, U32.inc(i), vs, u), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(cs, n, k, U32.inc(i), vs, m), s, h, tc,
        p => tg => code(a1, n, k, i, vs, ts, m, u, s, p, tg, a), p => tg => code(cs, n, k, U32.inc(i), vs, ts, m, u, s, p, tg, a))

# The loop, and the whole shader
# ------------------------------

def loop(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St, h: {Lo.Loop.run(k, t, b, n, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Loop.touches(k, t, b, n, vs, m), ts), +a: Agree(ts, m, u)) -> Res(ts, Lo.Loop.run(k, t, b, n, vs, u), s):
  match k:
    case 0n:
      X.given(U32, Me.St, Res(ts, Lo.Loop.run(0n, t, b, n, vs, u), s), Me.Exp.eval(t, n, vs, m), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, h,
        x => q0 => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, u), Some{x}, exp(t, n, vs, ts, m, u, x, q0, tc, a)) :
          Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), None{}, Some{Me.St{vs, u}})), s);
          branch(U32.is_ne(x, 0), ts, None{}, Some{Me.St{vs, m}}, None{}, Some{Me.St{vs, u}}, Nil{}, Nil{}, s, q, Ss.subs.nil(U32.is_ne(x, 0), ts),
            e => tg => Tp.none.some(Res(ts, None{}, s), Me.St, s, e), e => tg => ended(ts, vs, m, u, s, e, a))))
    case 1n++p:
      X.given(U32, Me.St, Res(ts, Lo.Loop.run(1n+p, t, b, n, vs, u), s), Me.Exp.eval(t, n, vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}), s, h,
        x => q0 => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, n, vs, u), Some{x}, exp(t, n, vs, ts, m, u, x, q0, Xt.subs.l(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{})), ts, tc), a)) :
          Res(ts, Maybe.bind(&2, U32, Me.St, _, y => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(y, 0), Me.St.then(Me.Code.run(b, n, 0, 0, vs, u), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, u}})), s);
          branch(U32.is_ne(x, 0), ts, Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}, Me.St.then(Me.Code.run(b, n, 0, 0, vs, u), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, u}},
            T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{}, s, q, Xt.subs.next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{}), x, ts, Xt.subs.r(T.Exp.touches(t, n, vs, m), T.Next(Me.Exp.eval(t, n, vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds))), Nil{})), ts, tc), q0),
            e => tg => C.ran(Res(ts, Me.St.then(Me.Code.run(b, n, 0, 0, vs, u), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds)), s), Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), s, e,
              ws => ds => e2 => e3 => then(ts, Me.Code.run(b, n, 0, 0, vs, u), ws => ds => Lo.Loop.run(p, t, b, n, ws, ds), Me.St{ws, ds}, s,
                code(b, n, 0, 0, vs, ts, m, u, Me.St{ws, ds}, e2, Xt.subs.l(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)), ts, tg), a),
                u2 => a2 => loop(p, t, b, n, ws, ts, ds, u2, s, e3, Ct.subs.after(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds), ws, ds, ts, Xt.subs.r(T.Code.touches(b, n, 0, 0, vs, m), T.After(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, n, ws, ds)), ts, tg), e2), a2))),
            e => tg => ended(ts, vs, m, u, s, e, a))))

# LAW: a shader gives the same on u
def shader(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +u: Mm.Buffers, +s: Me.St,
  h: {Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)) == Some{s} : Maybe<&2, Me.St>}, +tc: Xt.Subs(Ss.Touched(a, t, b, c, k, n, vs, m), ts), +g: Agree(ts, m, u)) -> Res(ts, Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, u), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)), s):
  C.ran(Res(ts, Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, u), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)), s), Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs), s, h,
    ws => ds => p => q => C.ran(Res(ts, Me.St.then(Me.St.then(Me.Code.run(a, n, 0, 0, vs, u), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs)), s), Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs), Me.St{ws, ds}, p,
      us => cs => p2 => q2 => then(ts, Me.St.then(Me.Code.run(a, n, 0, 0, vs, u), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => Me.Code.run(c, n, 0, 0, ws, bs), Me.St{ws, ds}, s,
        then(ts, Me.Code.run(a, n, 0, 0, vs, u), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs), Me.St{us, cs}, Me.St{ws, ds},
          code(a, n, 0, 0, vs, ts, m, u, Me.St{us, cs}, p2, Xt.subs.l(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))), ts, tc), g),
          u2 => a2 => loop(k, t, b, n, us, ts, cs, u2, Me.St{ws, ds}, q2, Ct.subs.after(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs), us, cs, ts, Xt.subs.l(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs)), ts, Xt.subs.r(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))), ts, tc)), p2), a2)),
        u2 => a2 => code(c, n, 0, 0, ws, ts, ds, u2, s, q, Ct.subs.after(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs), ws, ds, ts, Xt.subs.r(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs)), ts, Xt.subs.r(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => T.Loop.touches(k, t, b, n, ws, bs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))), ts, tc)), p), a2))))
