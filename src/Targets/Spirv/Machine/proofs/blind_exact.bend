# The other run ends in the same buffers, with the same words written
# ===================================================================
#
# As ./blind.bend, and more: two writes to different words have no order (./together_writes.bend), so the end of the run on the buffers with the marks is the end of the run on those without, with the same marks. LEMMA exact. LEMMA back: a
# code that leaves all as it is (Stays of ../../Build/proofs/lanes_lane.bend) does so on the others too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./writes.bend as W
import ./together.bend as T
import ./together_writes.bend as Tw
import ./together_exp.bend as Xt
import ./together_same.bend as Sa
import ./together_law.bend as Tl
import ./blind.bend as Bl

# the words are written, one after the other
def On(ws: Bl.Marks(), m: Mm.Buffers) -> Mm.Buffers:
  match ws:
    case Nil{}:
      m
    case Con{Bl.Mark{+i, +x}, rest}:
      On(rest, Tw.Put(m, 0, i, Me.Word.of(x)))

# no touch of ts is a word of ws
def Far(ts: T.Touches(), +ws: Bl.Marks()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{_, +c, +i}, rest}:
      K.P2(Bl.Other(ws, c, i), Far(rest, ws))

def far.l(xs: T.Touches(), -ys: T.Touches(), +ws0: Bl.Marks(), h: Far(T.Both(xs, ys), ws0)) -> Far(xs, ws0):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +c, +i}, rest} Tuple{a, r}:
      (a, far.l(rest, ys, ws0, r))

def far.r(xs: T.Touches(), -ys: T.Touches(), +ws0: Bl.Marks(), h: Far(T.Both(xs, ys), ws0)) -> Far(ys, ws0):
  match xs h:
    case Nil{} z:
      z
    case Con{T.Touch{_, +c, +i}, rest} Tuple{_, r}:
      far.r(rest, ys, ws0, r)

def far.both(xs: T.Touches(), -ys: T.Touches(), +ws0: Bl.Marks(), h: Far(xs, ws0), g: Far(ys, ws0)) -> Far(T.Both(xs, ys), ws0):
  match xs h:
    case Nil{} _:
      g
    case Con{T.Touch{_, +c, +i}, rest} Tuple{a, r}:
      (a, far.both(rest, ys, ws0, r, g))

def far.next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), -x: U32, +ws0: Bl.Marks(), h: Far(T.Next(m, f), ws0), e: {m == Some{x} : Maybe<&2, U32>}) -> Far(f(x), ws0):
  %e : Far(T.Next(_, f), ws0)
  h

def far.after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -vs: List<&2, U32>, -bs: Mm.Buffers, +ws0: Bl.Marks(), h: Far(T.After(m, f), ws0), e: {m == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>}) -> Far(f(vs)(bs), ws0):
  %e : Far(T.After(_, f), ws0)
  h

def far.write(m: Maybe<&2, Mm.Buffers>, -vs: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -z: Mm.Buffers, +ws0: Bl.Marks(), h: Far(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), f), ws0), e: {m == Some{z} : Maybe<&2, Mm.Buffers>}) -> Far(f(vs)(z), ws0):
  %e : Far(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), f), ws0)
  h

def far.none(ts: T.Touches()) -> Far(ts, Nil{}):
  match ts:
    case Nil{}:
      Unit{}
    case Con{T.Touch{_, +c, +i}, rest}:
      (Unit{}, far.none(rest))

def far.add(ts: T.Touches(), +i: U32, +x: U32, +ws: Bl.Marks(), a: Bl.Miss(ts, 0, i), h: Far(ts, ws)) -> Far(ts, Con{Bl.Mark{i, x}, ws}):
  match ts a h:
    case Nil{} _ _:
      Unit{}
    case Con{T.Touch{_, +c, +j}, rest} Tuple{a1, a2} Tuple{h1, h2}:
      ((Bl.apart.flip(c, j, 0, i, a1), h1), far.add(rest, i, x, ws, a2, h2))

def far.of(ws: Bl.Marks(), +ts: T.Touches(), h: Bl.Misses(ts, ws)) -> Far(ts, ws):
  match ws h:
    case Nil{} _:
      far.none(ts)
    case Con{Bl.Mark{+i, +x}, +rest} Tuple{a, r}:
      far.add(ts, i, x, rest, a, far.of(rest, ts, r))

# Reading and writing
# -------------------

def wrote(+m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, h: Sa.Wrote(m, b, j, x, z)) -> {Tw.Put(m, b, j, Me.Word.of(x)) == z : Mm.Buffers}:
  match h:
    case (+d, (+e, g)):
      Equal.trans(Mm.Buffers, Tw.Put(m, b, j, Me.Word.of(x)), Mm.Buffers.with(m, b, Mm.Buffer.with_word(d, j, Me.Word.of(x))), z, Tw.put.some(m, b, j, Me.Word.of(x), d, e), g)

def new.no(a: Bool, b: Bool, -p: Maybe<&2, U32>, +r: Maybe<&2, U32>, h: {Bool.or(Bool.not(a), Bool.not(b)) == True{} : Bool}) -> {Bool.pick(Maybe<&2, U32>, a && b, p, r) == r : Maybe<&2, U32>}:
  match a b:
    case True{} True{}:
      K.ff({Bool.pick(Maybe<&2, U32>, True{}, p, r) == r : Maybe<&2, U32>}, h)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def read.if(q: Maybe<&2, Mm.Buffer>, +m: Mm.Buffers, +i: U32, +x: U32, +c: U32, +j: U32, +e: {Mm.Buffers.at(m, 0) == q : Maybe<&2, Mm.Buffer>}, h: {W.Apart(0, i, c, j) == True{} : Bool}) -> Bl.Reads(Tw.Put(m, 0, i, Me.Word.of(x)), m, c, j):
  match q:
    case None{}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, Me.Word.of(x)), m, Tw.put.none(m, 0, i, Me.Word.of(x), e)) : Bl.Reads(_, m, c, j)
      {==}
    case Some{+d}:
      %Equal.sym(Mm.Buffers, Tw.Put(m, 0, i, Me.Word.of(x)), Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x))), Tw.put.some(m, 0, i, Me.Word.of(x), d, e)) : Bl.Reads(_, m, c, j)
      Equal.trans(Maybe<&2, U32>, Me.Read(Mm.Buffers.with(m, 0, Mm.Buffer.with_word(d, i, Me.Word.of(x))), c, j), Bool.pick(Maybe<&2, U32>, U32.is_eq(c, 0) && U32.is_eq(j, i), Maybe.map(&2, U32, U32, _ => U32{Me.Word.of(x)}, Me.Read(m, c, j)), Me.Read(m, c, j)), Me.Read(m, c, j), Sa.put.new(U32.is_eq(c, 0), m, d, c, j, 0, i, Me.Word.of(x), {==}, e), new.no(U32.is_eq(c, 0), U32.is_eq(j, i), Maybe.map(&2, U32, U32, _ => U32{Me.Word.of(x)}, Me.Read(m, c, j)), Me.Read(m, c, j), h))

def on.read(ws: Bl.Marks(), +m: Mm.Buffers, +c: U32, +j: U32, h: Bl.Other(ws, c, j)) -> Bl.Reads(On(ws, m), m, c, j):
  match ws h:
    case Nil{} _:
      {==}
    case Con{Bl.Mark{+i, +x}, +rest} Tuple{a, r}:
      Bl.two(On(rest, Tw.Put(m, 0, i, Me.Word.of(x))), Tw.Put(m, 0, i, Me.Word.of(x)), m, c, j, on.read(rest, Tw.Put(m, 0, i, Me.Word.of(x)), c, j, r), read.if(Mm.Buffers.at(m, 0), m, i, x, c, j, {==}, a))

def agree(ts: T.Touches(), +ws: Bl.Marks(), +m: Mm.Buffers, h: Far(ts, ws)) -> Sa.Agree(ts, m, On(ws, m)):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{_, +c, +j}, rest} Tuple{a, r}:
      (Equal.sym(Maybe<&2, U32>, Me.Read(On(ws, m), c, j), Me.Read(m, c, j), on.read(ws, m, c, j, a)), agree(rest, ws, m, r))

def flip3(a: Bool, b: Bool, h: {Bool.or(a, b) == True{} : Bool}) -> {a || b || False{} == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      h

def apart.or(+i: U32, +b: U32, +j: U32, h: {W.Apart(0, i, b, j) == True{} : Bool}) -> Tw.Yes(Bool.not(U32.is_eq(0, b)) || Bool.not(U32.is_eq(i, j)) || False{}):
  flip3(Bool.not(U32.is_eq(0, b)), Bool.not(U32.is_eq(i, j)), (%Bl.flip.eq(b, 0) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(i, j))) == True{} : Bool}; (%Bl.flip.eq(j, i) : {Bool.or(Bool.not(U32.is_eq(b, 0)), Bool.not(_)) == True{} : Bool}; h)))

def swap(+m: Mm.Buffers, +i: U32, +b: U32, +j: U32, +x: Word(32n), +y: Word(32n), h: {W.Apart(0, i, b, j) == True{} : Bool}) -> {Tw.Put(Tw.Put(m, 0, i, x), b, j, y) == Tw.Put(Tw.Put(m, b, j, y), 0, i, x) : Mm.Buffers}:
  Tw.swap.if(U32.is_eq(0, b), m, 0, b, i, j, x, y, {==}, apart.or(i, b, j, h))

# a write to another word goes past them
def on.put(ws: Bl.Marks(), +m: Mm.Buffers, +b: U32, +j: U32, +y: Word(32n), h: Bl.Other(ws, b, j)) -> {Tw.Put(On(ws, m), b, j, y) == On(ws, Tw.Put(m, b, j, y)) : Mm.Buffers}:
  match ws h:
    case Nil{} _:
      {==}
    case Con{Bl.Mark{+i, +x}, +rest} Tuple{a, r}:
      Equal.trans(Mm.Buffers, Tw.Put(On(rest, Tw.Put(m, 0, i, Me.Word.of(x))), b, j, y), On(rest, Tw.Put(Tw.Put(m, 0, i, Me.Word.of(x)), b, j, y)), On(rest, Tw.Put(Tw.Put(m, b, j, y), 0, i, Me.Word.of(x))),
        on.put(rest, Tw.Put(m, 0, i, Me.Word.of(x)), b, j, y, r), Equal.cong(Mm.Buffers, Mm.Buffers, z => On(rest, z), Tw.Put(Tw.Put(m, 0, i, Me.Word.of(x)), b, j, y), Tw.Put(Tw.Put(m, b, j, y), 0, i, Me.Word.of(x)),
          swap(m, i, b, j, Me.Word.of(x), y, a)))

def write.go(+m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, v: Sa.Writes(u, b, j, x)) -> {Me.Write(u, b, j, x) == Some{Tw.Put(u, b, j, Me.Word.of(x))} : Maybe<&2, Mm.Buffers>}:
  match v:
    case (+u2, (+e, +w)):
      %Equal.sym(Mm.Buffers, Tw.Put(u, b, j, Me.Word.of(x)), u2, wrote(u, b, j, x, u2, w)) : {Me.Write(u, b, j, x) == Some{_} : Maybe<&2, Mm.Buffers>}
      e

def write.of(+ws: Bl.Marks(), +m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, w: K.P2(Sa.Wrote(m, b, j, x, z), Sa.Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j)))), +o: Bl.Other(ws, b, j)) -> {Me.Write(On(ws, m), b, j, x) == Some{On(ws, z)} : Maybe<&2, Mm.Buffers>}:
  match w:
    case Tuple{+a, r}:
      Equal.trans(Maybe<&2, Mm.Buffers>, Me.Write(On(ws, m), b, j, x), Some{Tw.Put(On(ws, m), b, j, Me.Word.of(x))}, Some{On(ws, z)},
        write.go(m, On(ws, m), b, j, x, Sa.writes(Mm.Buffers.at(On(ws, m), b), On(ws, m), b, j, x, {==}, Sa.some.yes(Me.Read(m, b, j), Me.Read(On(ws, m), b, j), Equal.sym(Maybe<&2, U32>, Me.Read(On(ws, m), b, j), Me.Read(m, b, j), on.read(ws, m, b, j, o)), r))),
        Equal.cong(Mm.Buffers, Maybe<&2, Mm.Buffers>, q => Some{q}, Tw.Put(On(ws, m), b, j, Me.Word.of(x)), On(ws, z), Equal.trans(Mm.Buffers, Tw.Put(On(ws, m), b, j, Me.Word.of(x)), On(ws, Tw.Put(m, b, j, Me.Word.of(x))), On(ws, z),
          on.put(ws, m, b, j, Me.Word.of(x), o), Equal.cong(Mm.Buffers, Mm.Buffers, q => On(ws, q), Tw.Put(m, b, j, Me.Word.of(x)), z, wrote(m, b, j, x, z, a)))))

def write(+ws: Bl.Marks(), +m: Mm.Buffers, +b: U32, +j: U32, +x: U32, +z: Mm.Buffers, +h: {Me.Write(m, b, j, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +o: Bl.Other(ws, b, j)) -> {Me.Write(On(ws, m), b, j, x) == Some{On(ws, z)} : Maybe<&2, Mm.Buffers>}:
  write.of(ws, m, b, j, x, z, Sa.wrote(Mm.Buffers.at(m, b), m, b, j, x, z, {==}, h), o)

# The run
# -------

def Ends(+ws: Bl.Marks(), -r: Maybe<&2, Me.St>, +s: Me.St) -> Data:
  {r == Some{Me.St{C.St.vs(s), On(ws, C.St.bs(s))}} : Maybe<&2, Me.St>}

def exp(+e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +ws: Bl.Marks(), +m: Mm.Buffers, +x: U32, +p: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}, f: Far(T.Exp.touches(e, n, vs, m), ws)) -> {Me.Exp.eval(e, n, vs, On(ws, m)) == Some{x} : Maybe<&2, U32>}:
  Sa.exp(e, n, vs, T.Exp.touches(e, n, vs, m), m, On(ws, m), x, p, Tl.subs.all(T.Exp.touches(e, n, vs, m)), agree(T.Exp.touches(e, n, vs, m), ws, m, f))

def branch(q: Bool, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -A2: Maybe<&2, Me.St>, -B2: Maybe<&2, Me.St>, -TA: T.Touches(), -TB: T.Touches(), +ws: Bl.Marks(), +s: Me.St, h: {Bool.pick(Maybe<&2, Me.St>, q, A, B) == Some{s} : Maybe<&2, Me.St>}, g: Far(Bool.pick(T.Touches(), q, TA, TB), ws),
  x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @+g: Far(TA, ws) -> Ends(ws, A2, s), y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @+g: Far(TB, ws) -> Ends(ws, B2, s)) -> Ends(ws, Bool.pick(Maybe<&2, Me.St>, q, A2, B2), s):
  match q:
    case True{}:
      x(h)(g)
    case False{}:
      y(h)(g)

def put.on(+d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +ws: Bl.Marks(), +u: U32, +y: Sh.Exp, +e: Sh.Exp, +v: U32, +x: U32, +z: Mm.Buffers, +ev: {Me.Exp.eval(y, n, vs, On(ws, m)) == Some{v} : Maybe<&2, U32>}, +ex: {Me.Exp.eval(e, n, vs, On(ws, m)) == Some{x} : Maybe<&2, U32>}, +p2: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>},
  +p3: {Me.Write(m, u, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, t: Far(Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)))}, ws), f: @+tt: Far(T.Code.touches(d, n, k, i, vs, z), ws) -> Ends(ws, Me.Code.run(d, n, k, i, vs, On(ws, z)), s)) -> Ends(ws, Me.Code.run(Sh.Code.put{u, y, e, d}, n, k, i, vs, On(ws, m)), s):
  match t:
    case Tuple{+a, r}:
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(y, n, vs, On(ws, m)), Some{v}, ev) : Ends(ws, Maybe.bind(&2, U32, Me.St, _, +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, On(ws, m)), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(On(ws, m), u, v, x), z => Me.Code.run(d, n, k, i, vs, z)))), s)
      %Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, On(ws, m)), Some{x}, ex) : Ends(ws, Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(On(ws, m), u, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s)
      %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(On(ws, m), u, v, x), Some{On(ws, z)}, write(ws, m, u, v, x, z, p3, a)) : Ends(ws, Maybe.bind(&2, Mm.Buffers, Me.St, _, z => Me.Code.run(d, n, k, i, vs, z)), s)
      f(far.write(Me.Write(m, u, v, x), vs, us => cs2 => T.Code.touches(d, n, k, i, us, cs2), z, ws, far.next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)), x, ws, r, p2), p3))

# LEMMA
def exact(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +ws: Bl.Marks(), h: {Me.Code.run(c, n, k, i, vs, m) == Some{s} : Maybe<&2, Me.St>}, +t: Far(T.Code.touches(c, n, k, i, vs, m), ws)) -> Ends(ws, Me.Code.run(c, n, k, i, vs, On(ws, m)), s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, m}, s, h) : Ends(ws, Some{Me.St{vs, On(ws, m)}}, _)
      {==}
    case Sh.Code.set{+v, +e, +d}:
      X.given(U32, Me.St, Ends(ws, Me.Code.run(Sh.Code.set{v, e, d}, n, k, i, vs, On(ws, m)), s), Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        x => p => q => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, On(ws, m)), Some{x}, exp(e, n, vs, ws, m, x, p, far.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ws, t))) : Ends(ws, Maybe.bind(&2, U32, Me.St, _, y => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, y), On(ws, m))), s);
          exact(d, n, k, i, Me.With(U32, vs, v, 0, x), m, s, ws, q, far.next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x, ws, far.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ws, t), p))))
    case Sh.Code.put{+u, +y, +e, +d}:
      X.given(U32, Me.St, Ends(ws, Me.Code.run(Sh.Code.put{u, y, e, d}, n, k, i, vs, On(ws, m)), s), Me.Exp.eval(y, n, vs, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, u, v, x), z => Me.Code.run(d, n, k, i, vs, z))), s, h,
        v => p => q => X.given(U32, Me.St, Ends(ws, Me.Code.run(Sh.Code.put{u, y, e, d}, n, k, i, vs, On(ws, m)), s), Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, u, v, x), z => Me.Code.run(d, n, k, i, vs, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Ends(ws, Me.Code.run(Sh.Code.put{u, y, e, d}, n, k, i, vs, On(ws, m)), s), Me.Write(m, u, v, x), z => Me.Code.run(d, n, k, i, vs, z), s, q2,
            z => p3 => q3 => put.on(d, n, k, i, vs, m, s, ws, u, y, e, v, x, z, exp(y, n, vs, ws, m, v, p, far.l(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)))})), ws, t)), exp(e, n, vs, ws, m, x, p2, far.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)))}), ws, far.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)))})), ws, t))), p2, p3,
              far.next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)))}, v, ws, far.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)))}), ws, far.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +v => Con{T.Touch{True{}, u, v}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, u, v, x)), us => cs2 => T.Code.touches(d, n, k, i, us, cs2)))})), ws, t)), p), tt => exact(d, n, k, i, vs, z, s, ws, q3, tt)))))
    case Sh.Code.if{+e, +a1, +a2, +d}:
      X.given(U32, Me.St, Ends(ws, Me.Code.run(Sh.Code.if{e, a1, a2, d}, n, k, i, vs, On(ws, m)), s), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => q => C.ran(Ends(ws, Me.Code.run(Sh.Code.if{e, a1, a2, d}, n, k, i, vs, On(ws, m)), s), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, On(ws, m)), Some{x}, exp(e, n, vs, ws, m, x, p, far.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)))), ws, t))) : Ends(ws, Maybe.bind(&2, U32, Me.St, _, +x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, On(ws, m)), Me.Code.run(a2, n, k, i, vs, On(ws, m))), us => cs => Me.Code.run(d, n, k, i, us, cs))), s);
            %Equal.sym(Maybe<&2, Me.St>, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, On(ws, m)), Me.Code.run(a2, n, k, i, vs, On(ws, m))), Some{Me.St{us, On(ws, cs)}}, branch(U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, On(ws, m)), Me.Code.run(a2, n, k, i, vs, On(ws, m)), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m), ws, Me.St{us, cs}, p2, far.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)), ws, far.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, ws, far.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)))), ws, t), p)), p3 => tg => exact(a1, n, k, i, vs, m, Me.St{us, cs}, ws, p3, tg), p3 => tg => exact(a2, n, k, i, vs, m, Me.St{us, cs}, ws, p3, tg))) : Ends(ws, Me.St.then(_, us => cs => Me.Code.run(d, n, k, i, us, cs)), s);
            exact(d, n, k, i, us, cs, s, ws, q2, far.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs), us, cs, ws, far.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)), ws, far.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, ws, far.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(a2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(a2, n, k, i, vs, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)))), ws, t), p)), p2)))))
    case Sh.Code.switch{+e, +cc, +d}:
      X.given(U32, Me.St, Ends(ws, Me.Code.run(Sh.Code.switch{e, cc, d}, n, k, i, vs, On(ws, m)), s), Me.Exp.eval(e, n, vs, m), +x => Me.St.then(Me.Code.run(cc, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => q => C.ran(Ends(ws, Me.Code.run(Sh.Code.switch{e, cc, d}, n, k, i, vs, On(ws, m)), s), Me.Code.run(cc, n, x, 0, vs, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(e, n, vs, On(ws, m)), Some{x}, exp(e, n, vs, ws, m, x, p, far.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs)))), ws, t))) : Ends(ws, Maybe.bind(&2, U32, Me.St, _, +x => Me.St.then(Me.Code.run(cc, n, x, 0, vs, On(ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs))), s);
            %Equal.sym(Maybe<&2, Me.St>, Me.Code.run(cc, n, x, 0, vs, On(ws, m)), Some{Me.St{us, On(ws, cs)}}, exact(cc, n, x, 0, vs, m, Me.St{us, cs}, ws, p2, far.l(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs)), ws, far.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, ws, far.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs)))), ws, t), p)))) : Ends(ws, Me.St.then(_, us => cs => Me.Code.run(d, n, k, i, us, cs)), s);
            exact(d, n, k, i, us, cs, s, ws, q2, far.after(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs), us, cs, ws, far.r(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs)), ws, far.next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, ws, far.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cc, n, x, 0, vs, m), T.After(Me.Code.run(cc, n, x, 0, vs, m), us => cs => T.Code.touches(d, n, k, i, us, cs)))), ws, t), p)), p2)))))
    case Sh.Code.case{+a1, +cc}:
      branch(U32.is_eq(i, k), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(cc, n, k, U32.inc(i), vs, m), Me.Code.run(a1, n, k, i, vs, On(ws, m)), Me.Code.run(cc, n, k, U32.inc(i), vs, On(ws, m)), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(cc, n, k, U32.inc(i), vs, m), ws, s, h, t,
        p => tg => exact(a1, n, k, i, vs, m, s, ws, p, tg), p => tg => exact(cc, n, k, U32.inc(i), vs, m, s, ws, p, tg))

# LEMMA: a code that leaves all as it is
def back(+c: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +ws: Bl.Marks(), h: Bl.Runs(c, n, vs, m, Me.St{vs, m}), +t: Bl.Misses(Bl.Touch(c, n, vs, m), ws)) -> Bl.Runs(c, n, vs, On(ws, m), Me.St{vs, On(ws, m)}):
  exact(c, n, 0, 0, vs, m, Me.St{vs, m}, ws, h, far.of(ws, Bl.Touch(c, n, vs, m), t))
