import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../group.bend as G
import ./slice.bend as Sc
import ./together.bend as T

# What a slice touches
# ====================
#
# Group.slice(c) touches in the buffers what c touches on the view of its lane, with each word of control moved to the slice. So a fact about the touches of c, whose control has only the
# words of one lane, says which words of the shared control the lane touches, and which words of the other buffers.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Moved(ts: T.Touches(), +start: U32) -> T.Touches():
  match ts:
    case Nil{}:
      Nil{}
    case Con{T.Touch{w, +b, i}, rest}:
      Con{T.Touch{w, b, Sc.Slot(b, start, i)}, Moved(rest, start)}

def moved.both(xs: T.Touches(), +ys: T.Touches(), +start: U32) -> {T.Both(Moved(xs, start), Moved(ys, start)) == Moved(T.Both(xs, ys), start) : T.Touches()}:
  match xs:
    case Nil{}:
      {==}
    case Con{T.Touch{+w, +b, +i}, +rest}:
      Equal.cong(T.Touches(), T.Touches(), z => Con{T.Touch{w, b, Sc.Slot(b, start, i)}, z}, T.Both(Moved(rest, start), Moved(ys, start)), Moved(T.Both(rest, ys), start), moved.both(rest, ys, start))

# xs, in the buffers, is xs2, on the view, moved
def Is(xs: T.Touches(), xs2: T.Touches(), +start: U32) -> Data:
  {xs == Moved(xs2, start) : T.Touches()}

def both(+xs: T.Touches(), +ys: T.Touches(), +xs2: T.Touches(), +ys2: T.Touches(), +start: U32, h: Is(xs, xs2, start), g: Is(ys, ys2, start)) -> Is(T.Both(xs, ys), T.Both(xs2, ys2), start):
  Equal.trans(T.Touches(), T.Both(xs, ys), T.Both(Moved(xs2, start), Moved(ys2, start)), Moved(T.Both(xs2, ys2), start),
    K.cong2(T.Touches(), T.Touches(), T.Touches(), x => y => T.Both(x, y), xs, Moved(xs2, start), ys, Moved(ys2, start), h, g), moved.both(xs2, ys2, start))

def next(+m: Maybe<&2, U32>, +m2: Maybe<&2, U32>, -f: U32 -> T.Touches(), -f2: U32 -> T.Touches(), +y: U32, +x: U32, +start: U32, e: {m == Some{y} : Maybe<&2, U32>}, e2: {m2 == Some{x} : Maybe<&2, U32>},
  h: Is(f(y), f2(x), start)) -> Is(T.Next(m, f), T.Next(m2, f2), start):
  %Equal.sym(Maybe<&2, U32>, m, Some{y}, e) : Is(T.Next(_, f), T.Next(m2, f2), start)
  %Equal.sym(Maybe<&2, U32>, m2, Some{x}, e2) : Is(f(y), T.Next(_, f2), start)
  h

def after(+m: Maybe<&2, Me.St>, +m2: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -f2: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ws: List<&2, U32>, +cs: Mm.Buffers, +u: Mm.Buffers, +start: U32,
  e: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}, e2: {m2 == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}, h: Is(f(ws)(cs), f2(ws)(u), start)) -> Is(T.After(m, f), T.After(m2, f2), start):
  %Equal.sym(Maybe<&2, Me.St>, m, Some{Me.St{ws, cs}}, e) : Is(T.After(_, f), T.After(m2, f2), start)
  %Equal.sym(Maybe<&2, Me.St>, m2, Some{Me.St{ws, u}}, e2) : Is(f(ws)(cs), T.After(_, f2), start)
  h

def wrote(+m: Maybe<&2, Mm.Buffers>, +m2: Maybe<&2, Mm.Buffers>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -f2: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ws: List<&2, U32>, +cs: Mm.Buffers, +u: Mm.Buffers, +start: U32,
  e: {m == Some{cs} : Maybe<&2, Mm.Buffers>}, e2: {m2 == Some{u} : Maybe<&2, Mm.Buffers>}, h: Is(f(ws)(cs), f2(ws)(u), start)) ->
  Is(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{ws, ds}, m), f), T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{ws, ds}, m2), f2), start):
  %Equal.sym(Maybe<&2, Mm.Buffers>, m, Some{cs}, e) : Is(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{ws, ds}, _), f), T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{ws, ds}, m2), f2), start)
  %Equal.sym(Maybe<&2, Mm.Buffers>, m2, Some{u}, e2) : Is(f(ws)(cs), T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{ws, ds}, _), f2), start)
  h

def pick(t: Bool, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -xs: T.Touches(), -ys: T.Touches(), -xs2: T.Touches(), -ys2: T.Touches(), +start: U32, -s: Me.St, h: {Bool.pick(Maybe<&2, Me.St>, t, A, B) == Some{s} : Maybe<&2, Me.St>},
  f: @p: {A == Some{s} : Maybe<&2, Me.St>} -> Is(xs, xs2, start), g: @p: {B == Some{s} : Maybe<&2, Me.St>} -> Is(ys, ys2, start)) -> Is(Bool.pick(T.Touches(), t, xs, ys), Bool.pick(T.Touches(), t, xs2, ys2), start):
  match t:
    case True{}:
      f(h)
    case False{}:
      g(h)

# Expressions
# -----------

# the start of the slice is a variable, so to add it touches nothing more
def index(+b: U32, +e: Sh.Exp, +l: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, k: Yes(Sc.Buffer.is_known(b))) -> {T.Exp.touches(G.Group.index(b, e), l, vs, bs) == T.Exp.touches(e, l, vs, bs) : T.Touches()}:
  Sc.known(b, c => {T.Exp.touches(G.Group.index(c, e), l, vs, bs) == T.Exp.touches(e, l, vs, bs) : T.Touches()}, k, {==}, {==}, {==}, {==})

def at.index(+b: U32, +i: Sh.Exp, +l: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, k: Yes(Sc.Buffer.is_known(b)), h: Is(T.Exp.touches(Sc.Exp.slice(i), l, vs, bs), T.Exp.touches(i, n, vs, v), start)) -> Is(T.Exp.touches(G.Group.index(b, Sc.Exp.slice(i)), l, vs, bs), T.Exp.touches(i, n, vs, v), start):
  %Equal.sym(T.Touches(), T.Exp.touches(G.Group.index(b, Sc.Exp.slice(i)), l, vs, bs), T.Exp.touches(Sc.Exp.slice(i), l, vs, bs), index(b, Sc.Exp.slice(i), l, vs, bs, k)) : Is(_, T.Exp.touches(i, n, vs, v), start)
  h

def exp(e: Sh.Exp, +l: U32, +n: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +x: U32, +fits: Yes(N.fits(Nu.n32(), size)), +ok: Yes(Sc.Exp.is_local(e)), +base: Sc.Based(vs, start), +view: Sc.View(v, bs, start, size),
  h: {Me.Exp.eval(e, n, vs, v) == Some{x} : Maybe<&2, U32>}) -> Is(T.Exp.touches(Sc.Exp.slice(e), l, vs, bs), T.Exp.touches(e, n, vs, v), start):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      K.ff(Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.lane{}), l, vs, bs), T.Exp.touches(Sh.Exp.lane{}, n, vs, v), start), ok)
    case Sh.Exp.at{+b, +i}:
      +kb = K.and.l(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok)
      +oi = K.and.r(Sc.Buffer.is_known(b), Sc.Exp.is_local(i), ok)
      X.given(U32, U32, Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.at{b, i}), l, vs, bs), T.Exp.touches(Sh.Exp.at{b, i}, n, vs, v), start), Me.Exp.eval(i, n, vs, v), j => Me.Read(v, b, j), x, h, j => p => r =>
        both(T.Exp.touches(G.Group.index(b, Sc.Exp.slice(i)), l, vs, bs), T.Next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(i)), l, vs, bs), j => [T.Touch{False{}, b, j}]), T.Exp.touches(i, n, vs, v), T.Next(Me.Exp.eval(i, n, vs, v), j => [T.Touch{False{}, b, j}]), start,
          at.index(b, i, l, n, vs, v, bs, start, size, kb, exp(i, l, n, vs, v, bs, start, size, j, fits, oi, base, view, p)),
          next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(i)), l, vs, bs), Me.Exp.eval(i, n, vs, v), j => [T.Touch{False{}, b, j}], j => [T.Touch{False{}, b, j}], Sc.Slot(b, start, j), j, start,
            Sc.index(b, Sc.Exp.slice(i), l, vs, bs, start, j, kb, base, Sc.exp(i, l, n, vs, v, bs, start, size, j, fits, oi, base, view, p)), p, {==})))
    case Sh.Exp.op{+o, +y, +z}:
      +oy = K.and.l(Sc.Exp.is_local(y), Sc.Exp.is_local(z), ok)
      +oz = K.and.r(Sc.Exp.is_local(y), Sc.Exp.is_local(z), ok)
      X.given(U32, U32, Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.op{o, y, z}), l, vs, bs), T.Exp.touches(Sh.Exp.op{o, y, z}, n, vs, v), start), Me.Exp.eval(y, n, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, v), b => Me.Bin.eval(o, a, b)), x, h, a => p => r =>
        X.given(U32, U32, Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.op{o, y, z}), l, vs, bs), T.Exp.touches(Sh.Exp.op{o, y, z}, n, vs, v), start), Me.Exp.eval(z, n, vs, v), b => Me.Bin.eval(o, a, b), x, r, b => p2 => r2 =>
          both(T.Exp.touches(Sc.Exp.slice(y), l, vs, bs), T.Exp.touches(Sc.Exp.slice(z), l, vs, bs), T.Exp.touches(y, n, vs, v), T.Exp.touches(z, n, vs, v), start, exp(y, l, n, vs, v, bs, start, size, a, fits, oy, base, view, p), exp(z, l, n, vs, v, bs, start, size, b, fits, oz, base, view, p2))))
    case Sh.Exp.ones{+y}:
      X.given(U32, U32, Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.ones{y}), l, vs, bs), T.Exp.touches(Sh.Exp.ones{y}, n, vs, v), start), Me.Exp.eval(y, n, vs, v), a => Some{Me.Ones(a)}, x, h, a => p => r => exp(y, l, n, vs, v, bs, start, size, a, fits, ok, base, view, p))
    case Sh.Exp.pick{+c, +y, +z}:
      +oc = K.and.l(Sc.Exp.is_local(c), Sc.Exp.is_local(y) && Sc.Exp.is_local(z), ok)
      +k2 = K.and.r(Sc.Exp.is_local(c), Sc.Exp.is_local(y) && Sc.Exp.is_local(z), ok)
      +oy = K.and.l(Sc.Exp.is_local(y), Sc.Exp.is_local(z), k2)
      +oz = K.and.r(Sc.Exp.is_local(y), Sc.Exp.is_local(z), k2)
      X.given(U32, U32, Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.pick{c, y, z}), l, vs, bs), T.Exp.touches(Sh.Exp.pick{c, y, z}, n, vs, v), start), Me.Exp.eval(c, n, vs, v), +t => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, v), b => Some{Me.Pick(t, a, b)})), x, h, t => p => r =>
        X.given(U32, U32, Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.pick{c, y, z}), l, vs, bs), T.Exp.touches(Sh.Exp.pick{c, y, z}, n, vs, v), start), Me.Exp.eval(y, n, vs, v), +a => Maybe.bind(&2, U32, U32, Me.Exp.eval(z, n, vs, v), b => Some{Me.Pick(t, a, b)}), x, r, a => p2 => r2 =>
          X.given(U32, U32, Is(T.Exp.touches(Sc.Exp.slice(Sh.Exp.pick{c, y, z}), l, vs, bs), T.Exp.touches(Sh.Exp.pick{c, y, z}, n, vs, v), start), Me.Exp.eval(z, n, vs, v), b => Some{Me.Pick(t, a, b)}, x, r2, b => p3 => r3 =>
            both(T.Exp.touches(Sc.Exp.slice(c), l, vs, bs), T.Both(T.Exp.touches(Sc.Exp.slice(y), l, vs, bs), T.Exp.touches(Sc.Exp.slice(z), l, vs, bs)), T.Exp.touches(c, n, vs, v), T.Both(T.Exp.touches(y, n, vs, v), T.Exp.touches(z, n, vs, v)), start, exp(c, l, n, vs, v, bs, start, size, t, fits, oc, base, view, p),
              both(T.Exp.touches(Sc.Exp.slice(y), l, vs, bs), T.Exp.touches(Sc.Exp.slice(z), l, vs, bs), T.Exp.touches(y, n, vs, v), T.Exp.touches(z, n, vs, v), start, exp(y, l, n, vs, v, bs, start, size, a, fits, oy, base, view, p2), exp(z, l, n, vs, v, bs, start, size, b, fits, oz, base, view, p3))))))

# Code
# ----

# from the end of a code on the slice
def ended(+r: Maybe<&2, Me.St>, +m2: Maybe<&2, Me.St>, +start: U32, +size: Nat, +bs: Mm.Buffers, +us: List<&2, U32>, +y: Mm.Buffers, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -f2: List<&2, U32> -> Mm.Buffers -> T.Touches(),
  h: Sc.Ends(r, start, size, bs, us, y, 0), e2: {m2 == Some{Me.St{us, y}} : Maybe<&2, Me.St>}, k: @+cs: Mm.Buffers -> @+b: Sc.Based(us, start) -> @+w: Sc.View(y, cs, start, size) -> Is(f(us)(cs), f2(us)(y), start)) ->
  Is(T.After(r, f), T.After(m2, f2), start):
  match h:
    case (+cs, (e, (+w, (+b, _)))):
      after(r, m2, f, f2, us, cs, y, start, e, e2, k(cs)(b)(w))

def put(+b: U32, +j: U32, +x: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +y: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -f2: List<&2, U32> -> Mm.Buffers -> T.Touches(),
  h: Sc.Wrote(b, y, bs, start, size, j, x, 0), e2: {Me.Write(v, b, j, x) == Some{y} : Maybe<&2, Mm.Buffers>}, k: @+cs: Mm.Buffers -> @+w: Sc.View(y, cs, start, size) -> Is(f(vs)(cs), f2(vs)(y), start)) ->
  Is(T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(bs, b, Sc.Slot(b, start, j), x)), f), T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(v, b, j, x)), f2), start):
  match h:
    case (+cs, (e, (+w, _))):
      wrote(Me.Write(bs, b, Sc.Slot(b, start, j), x), Me.Write(v, b, j, x), f, f2, vs, cs, y, start, e, e2, k(cs)(w))

# LAW: what the slice of c touches on the lane l is what c touches on the view of that lane, moved to the slice
def code(c: Sh.Code, +l: U32, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +ws: List<&2, U32>, +u: Mm.Buffers, +fits: Yes(N.fits(Nu.n32(), size)), +ok: Yes(Sc.Code.is_local(c)),
  +base: Sc.Based(vs, start), +view: Sc.View(v, bs, start, size), run: {Me.Code.run(c, n, k, i, vs, v) == Some{Me.St{ws, u}} : Maybe<&2, Me.St>}) -> Is(T.Code.touches(G.Group.slice(c), l, k, i, vs, bs), T.Code.touches(c, n, k, i, vs, v), start):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +o1 = Bool.not(U32.is_eq(w, G.Base()))
      +o2 = Sc.Exp.is_local(e)
      +o3 = Sc.Code.is_local(d)
      +k2 = K.and.r(o1, o2 && o3, ok)
      +oe = K.and.l(o2, o3, k2)
      X.given(U32, Me.St, Is(T.Code.touches(G.Group.slice(Sh.Code.set{w, e, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.set{w, e, d}, n, k, i, vs, v), start), Me.Exp.eval(e, n, vs, v), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, w, 0, x), v), Me.St{ws, u}, run, x => p => r =>
        both(T.Exp.touches(Sc.Exp.slice(e), l, vs, bs), T.Next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), x => T.Code.touches(G.Group.slice(d), l, k, i, Me.With(U32, vs, w, 0, x), bs)), T.Exp.touches(e, n, vs, v), T.Next(Me.Exp.eval(e, n, vs, v), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, w, 0, x), v)), start, exp(e, l, n, vs, v, bs, start, size, x, fits, oe, base, view, p),
          next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), Me.Exp.eval(e, n, vs, v), x => T.Code.touches(G.Group.slice(d), l, k, i, Me.With(U32, vs, w, 0, x), bs), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, w, 0, x), v), x, x, start, Sc.exp(e, l, n, vs, v, bs, start, size, x, fits, oe, base, view, p), p,
            code(d, l, n, k, i, Me.With(U32, vs, w, 0, x), v, bs, start, size, ws, u, fits, K.and.r(o2, o3, k2), Sc.base.set(vs, w, x, start, K.and.l(o1, o2 && o3, ok), base), view, r))))
    case Sh.Code.put{+b, +at, +e, +d}:
      +o1 = Sc.Buffer.is_known(b)
      +o2 = Sc.Exp.is_local(at)
      +o3 = Sc.Exp.is_local(e)
      +o4 = Sc.Code.is_local(d)
      +kb = K.and.l(o1, o2 && (o3 && o4), ok)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +k3 = K.and.r(o2, o3 && o4, k2)
      +oa = K.and.l(o2, o3 && o4, k2)
      +oe = K.and.l(o3, o4, k3)
      X.given(U32, Me.St, Is(T.Code.touches(G.Group.slice(Sh.Code.put{b, at, e, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.put{b, at, e, d}, n, k, i, vs, v), start), Me.Exp.eval(at, n, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs))), Me.St{ws, u}, run, j => p => r =>
        X.given(U32, Me.St, Is(T.Code.touches(G.Group.slice(Sh.Code.put{b, at, e, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.put{b, at, e, d}, n, k, i, vs, v), start), Me.Exp.eval(e, n, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs)), Me.St{ws, u}, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Is(T.Code.touches(G.Group.slice(Sh.Code.put{b, at, e, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.put{b, at, e, d}, n, k, i, vs, v), start), Me.Write(v, b, j, x), cs => Me.Code.run(d, n, k, i, vs, cs), Me.St{ws, u}, r2, y => p3 => r3 =>
            both(T.Exp.touches(G.Group.index(b, Sc.Exp.slice(at)), l, vs, bs), T.Both(T.Exp.touches(Sc.Exp.slice(e), l, vs, bs), T.Next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(at)), l, vs, bs), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(bs, b, j, x)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)))})), T.Exp.touches(at, n, vs, v), T.Both(T.Exp.touches(e, n, vs, v), T.Next(Me.Exp.eval(at, n, vs, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(v, b, j, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))})), start,
              at.index(b, at, l, n, vs, v, bs, start, size, kb, exp(at, l, n, vs, v, bs, start, size, j, fits, oa, base, view, p)),
              both(T.Exp.touches(Sc.Exp.slice(e), l, vs, bs), T.Next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(at)), l, vs, bs), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(bs, b, j, x)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)))}), T.Exp.touches(e, n, vs, v), T.Next(Me.Exp.eval(at, n, vs, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(v, b, j, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}), start, exp(e, l, n, vs, v, bs, start, size, x, fits, oe, base, view, p2),
                next(Me.Exp.eval(G.Group.index(b, Sc.Exp.slice(at)), l, vs, bs), Me.Exp.eval(at, n, vs, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(bs, b, j, x)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)))}, +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(v, b, j, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}, Sc.Slot(b, start, j), j, start, Sc.index(b, Sc.Exp.slice(at), l, vs, bs, start, j, kb, base, Sc.exp(at, l, n, vs, v, bs, start, size, j, fits, oa, base, view, p)), p,
                  Equal.cong(T.Touches(), T.Touches(), z => Con{T.Touch{True{}, b, Sc.Slot(b, start, j)}, z}, T.Next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(bs, b, Sc.Slot(b, start, j), x)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs))), Moved(T.Next(Me.Exp.eval(e, n, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(v, b, j, x)), us => cs => T.Code.touches(d, n, k, i, us, cs))), start),
                    next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), Me.Exp.eval(e, n, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(bs, b, Sc.Slot(b, start, j), x)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, ds => Me.St{vs, ds}, Me.Write(v, b, j, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)), x, x, start, Sc.exp(e, l, n, vs, v, bs, start, size, x, fits, oe, base, view, p2), p2,
                      put(b, j, x, vs, v, y, bs, start, size, us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs), us => cs => T.Code.touches(d, n, k, i, us, cs), Sc.write(b, v, bs, start, size, j, x, y, 0, fits, view, kb, p3), p3,
                        cs => w => code(d, l, n, k, i, vs, y, cs, start, size, ws, u, fits, K.and.r(o3, o4, k3), base, w, r3))))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      +o1 = Sc.Exp.is_local(t)
      +o2 = Sc.Code.is_local(a)
      +o3 = Sc.Code.is_local(b)
      +o4 = Sc.Code.is_local(d)
      +ot = K.and.l(o1, o2 && (o3 && o4), ok)
      +k2 = K.and.r(o1, o2 && (o3 && o4), ok)
      +oa = K.and.l(o2, o3 && o4, k2)
      +k3 = K.and.r(o2, o3 && o4, k2)
      +ob = K.and.l(o3, o4, k3)
      X.given(U32, Me.St, Is(T.Code.touches(G.Group.slice(Sh.Code.if{t, a, b, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.if{t, a, b, d}, n, k, i, vs, v), start), Me.Exp.eval(t, n, vs, v), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => Me.Code.run(d, n, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        C.ran(Is(T.Code.touches(G.Group.slice(Sh.Code.if{t, a, b, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.if{t, a, b, d}, n, k, i, vs, v), start), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => Me.Code.run(d, n, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
          both(T.Exp.touches(Sc.Exp.slice(t), l, vs, bs), T.Next(Me.Exp.eval(Sc.Exp.slice(t), l, vs, bs), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(G.Group.slice(a), l, k, i, vs, bs), T.Code.touches(G.Group.slice(b), l, k, i, vs, bs)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)))), T.Exp.touches(t, n, vs, v), T.Next(Me.Exp.eval(t, n, vs, v), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, v), T.Code.touches(b, n, k, i, vs, v)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => T.Code.touches(d, n, k, i, us, cs)))), start, exp(t, l, n, vs, v, bs, start, size, x, fits, ot, base, view, p),
            next(Me.Exp.eval(Sc.Exp.slice(t), l, vs, bs), Me.Exp.eval(t, n, vs, v), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(G.Group.slice(a), l, k, i, vs, bs), T.Code.touches(G.Group.slice(b), l, k, i, vs, bs)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs))), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, v), T.Code.touches(b, n, k, i, vs, v)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, x, start, Sc.exp(t, l, n, vs, v, bs, start, size, x, fits, ot, base, view, p), p,
              both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(G.Group.slice(a), l, k, i, vs, bs), T.Code.touches(G.Group.slice(b), l, k, i, vs, bs)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs)), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)), Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, n, k, i, vs, v), T.Code.touches(b, n, k, i, vs, v)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), us => cs => T.Code.touches(d, n, k, i, us, cs)), start,
                pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v), T.Code.touches(G.Group.slice(a), l, k, i, vs, bs), T.Code.touches(G.Group.slice(b), l, k, i, vs, bs), T.Code.touches(a, n, k, i, vs, v), T.Code.touches(b, n, k, i, vs, v), start, Me.St{us, y}, p2, g => code(a, l, n, k, i, vs, v, bs, start, size, us, y, fits, oa, base, view, g), g => code(b, l, n, k, i, vs, v, bs, start, size, us, y, fits, ob, base, view, g)),
                ended(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs)), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v)), start, size, bs, us, y, us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs), us => cs => T.Code.touches(d, n, k, i, us, cs),
                  Sc.ends.pick(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(b, n, k, i, vs, v), Me.Code.run(G.Group.slice(a), l, k, i, vs, bs), Me.Code.run(G.Group.slice(b), l, k, i, vs, bs), start, size, bs, us, y, 0, p2, g => Sc.slice(a, l, n, k, i, vs, v, bs, start, size, us, y, 0, fits, oa, base, view, g), g => Sc.slice(b, l, n, k, i, vs, v, bs, start, size, us, y, 0, fits, ob, base, view, g)), p2,
                  cs => bb => w => code(d, l, n, k, i, us, y, cs, start, size, ws, u, fits, K.and.r(o3, o4, k3), bb, w, r2)))))))
    case Sh.Code.switch{+e, +a, +d}:
      +o1 = Sc.Exp.is_local(e)
      +o2 = Sc.Code.is_local(a)
      +o3 = Sc.Code.is_local(d)
      +oe = K.and.l(o1, o2 && o3, ok)
      +k2 = K.and.r(o1, o2 && o3, ok)
      +oa = K.and.l(o2, o3, k2)
      X.given(U32, Me.St, Is(T.Code.touches(G.Group.slice(Sh.Code.switch{e, a, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.switch{e, a, d}, n, k, i, vs, v), start), Me.Exp.eval(e, n, vs, v), x => Me.St.then(Me.Code.run(a, n, x, 0, vs, v), us => cs => Me.Code.run(d, n, k, i, us, cs)), Me.St{ws, u}, run, x => p => r =>
        C.ran(Is(T.Code.touches(G.Group.slice(Sh.Code.switch{e, a, d}), l, k, i, vs, bs), T.Code.touches(Sh.Code.switch{e, a, d}, n, k, i, vs, v), start), Me.Code.run(a, n, x, 0, vs, v), us => cs => Me.Code.run(d, n, k, i, us, cs), Me.St{ws, u}, r, us => y => p2 => r2 =>
          both(T.Exp.touches(Sc.Exp.slice(e), l, vs, bs), T.Next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), +x => T.Both(T.Code.touches(G.Group.slice(a), l, x, 0, vs, bs), T.After(Me.Code.run(G.Group.slice(a), l, x, 0, vs, bs), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)))), T.Exp.touches(e, n, vs, v), T.Next(Me.Exp.eval(e, n, vs, v), +x => T.Both(T.Code.touches(a, n, x, 0, vs, v), T.After(Me.Code.run(a, n, x, 0, vs, v), us => cs => T.Code.touches(d, n, k, i, us, cs)))), start, exp(e, l, n, vs, v, bs, start, size, x, fits, oe, base, view, p),
            next(Me.Exp.eval(Sc.Exp.slice(e), l, vs, bs), Me.Exp.eval(e, n, vs, v), +x => T.Both(T.Code.touches(G.Group.slice(a), l, x, 0, vs, bs), T.After(Me.Code.run(G.Group.slice(a), l, x, 0, vs, bs), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs))), +x => T.Both(T.Code.touches(a, n, x, 0, vs, v), T.After(Me.Code.run(a, n, x, 0, vs, v), us => cs => T.Code.touches(d, n, k, i, us, cs))), x, x, start, Sc.exp(e, l, n, vs, v, bs, start, size, x, fits, oe, base, view, p), p,
              both(T.Code.touches(G.Group.slice(a), l, x, 0, vs, bs), T.After(Me.Code.run(G.Group.slice(a), l, x, 0, vs, bs), us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs)), T.Code.touches(a, n, x, 0, vs, v), T.After(Me.Code.run(a, n, x, 0, vs, v), us => cs => T.Code.touches(d, n, k, i, us, cs)), start, code(a, l, n, x, 0, vs, v, bs, start, size, us, y, fits, oa, base, view, p2),
                ended(Me.Code.run(G.Group.slice(a), l, x, 0, vs, bs), Me.Code.run(a, n, x, 0, vs, v), start, size, bs, us, y, us => cs => T.Code.touches(G.Group.slice(d), l, k, i, us, cs), us => cs => T.Code.touches(d, n, k, i, us, cs), Sc.slice(a, l, n, x, 0, vs, v, bs, start, size, us, y, 0, fits, oa, base, view, p2), p2,
                  cs => bb => w => code(d, l, n, k, i, us, y, cs, start, size, ws, u, fits, K.and.r(o2, o3, k2), bb, w, r2)))))))
    case Sh.Code.case{+a, +d}:
      +o1 = Sc.Code.is_local(a)
      +o2 = Sc.Code.is_local(d)
      pick(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, v), Me.Code.run(d, n, k, U32.inc(i), vs, v), T.Code.touches(G.Group.slice(a), l, k, i, vs, bs), T.Code.touches(G.Group.slice(d), l, k, U32.inc(i), vs, bs), T.Code.touches(a, n, k, i, vs, v), T.Code.touches(d, n, k, U32.inc(i), vs, v), start, Me.St{ws, u}, run,
        g => code(a, l, n, k, i, vs, v, bs, start, size, ws, u, fits, K.and.l(o1, o2, ok), base, view, g), g => code(d, l, n, k, U32.inc(i), vs, v, bs, start, size, ws, u, fits, K.and.r(o1, o2, ok), base, view, g))
