import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../group.bend as G
import ./control.bend as C
import ./control_own.bend as Co
import ./together.bend as T
import ./touched.bend as To
import ./control_sites.bend as Cs
import ./flow_facts.bend as Fa
import ./flow_places.bend as Pl

# What a code of the lane machine touches, step by step
# =====================================================
#
# As ./control_sites.bend, but with the facts that the code itself makes (./flow_facts.bend): a site is open only when its place does not follow from them. The open sites are a list
# that the solver computes from the text of the code, and each touch is in the zones of control of the lane or at an open site.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the lane l, in a program of the size two, in a dispatch of w lanes that reads the bank b
type At is Data:
  At{l: Nat, two: Nat, b: Bool, w: U32}

def At.l(q: At) -> Nat:
  match q:
    case At{l, _, _, _}:
      l

def At.two(q: At) -> Nat:
  match q:
    case At{_, two, _, _}:
      two

def At.b(q: At) -> Bool:
  match q:
    case At{_, _, b, _}:
      b

def At.w(q: At) -> U32:
  match q:
    case At{_, _, _, w}:
      w

# The open sites
# --------------

def Add(+s: To.Site, +ss: To.Sites(), fs: Fa.Facts(), +q: At) -> To.Sites():
  Bool.pick(To.Sites(), Pl.Known(s, fs, At.l(q), At.b(q)), ss, Con{s, ss})

def Exp.open(e: Sh.Exp, ss: To.Sites(), +fs: Fa.Facts(), +q: At) -> To.Sites():
  match e:
    case Sh.Exp.at{+b, +i}:
      Add(To.Site{False{}, b, i}, Exp.open(i, ss, fs, q), fs, q)
    case Sh.Exp.op{_, x, y}:
      Exp.open(x, Exp.open(y, ss, fs, q), fs, q)
    case Sh.Exp.ones{x}:
      Exp.open(x, ss, fs, q)
    case Sh.Exp.pick{c, x, y}:
      Exp.open(c, Exp.open(x, Exp.open(y, ss, fs, q), fs, q), fs, q)
    case _:
      ss

def Code.open(c: Sh.Code, ss: To.Sites(), +fs: Fa.Facts(), +q: At) -> To.Sites():
  match c:
    case Sh.Code.end{}:
      ss
    case Sh.Code.set{+u, +e, d}:
      Exp.open(e, Code.open(d, ss, Fa.Facts.set(fs, u, e), q), fs, q)
    case Sh.Code.put{+b, +i, e, d}:
      Add(To.Site{True{}, b, i}, Exp.open(i, Exp.open(e, Code.open(d, ss, fs, q), fs, q), fs, q), fs, q)
    case Sh.Code.if{t, +a, +b, d}:
      Exp.open(t, Code.open(a, Code.open(b, Code.open(d, ss, Fa.Facts.after(Fa.Facts.after(fs, a), b), q), fs, q), fs, q), fs, q)
    case Sh.Code.switch{e, +cs, d}:
      Exp.open(e, Code.open(cs, Code.open(d, ss, Fa.Facts.after(fs, cs), q), fs, q), fs, q)
    case Sh.Code.case{a, cs}:
      Code.open(a, Code.open(cs, ss, fs, q), fs, q)

# Touches
# -------

def Lane(+q: At, +ws: List<&2, U32>) -> Data:
  Pl.Lane(At.l(q), At.two(q), ws)

def Zoned(+q: At, +t: T.Touch) -> Data:
  Cs.Zoned(At.l(q), At.two(q), At.b(q), At.w(q), t)

# in the zones, or at one of the sites ss at a time when the lane knows where its slice is
def Flow(+t: T.Touch, +ss: To.Sites(), +n: U32, +q: At) -> Data:
  Either<&2, &2, Zoned(q, t), Sigma<&2, &2, List<&2, U32>, +ws => Sigma<&2, &2, Mm.Buffers, +ds => K.P2(Lane(q, ws), To.One.of(ss, t, n, ws, ds))>>>

def All.flow(ts: T.Touches(), +ss: To.Sites(), +n: U32, +q: At) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{+t, rest}:
      K.P2(Flow(t, ss, n, q), All.flow(rest, ss, n, q))

# More open sites
# ---------------

def one.pick(x: Bool, +s: To.Site, +ss: To.Sites(), +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, h: To.One.of(ss, t, n, ws, ds)) -> To.One.of(Bool.pick(To.Sites(), x, ss, Con{s, ss}), t, n, ws, ds):
  match x:
    case True{}:
      h
    case False{}:
      Inr{h}

def one.add(+s: To.Site, +ss: To.Sites(), +fs: Fa.Facts(), +q: At, +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, h: To.One.of(ss, t, n, ws, ds)) -> To.One.of(Add(s, ss, fs, q), t, n, ws, ds):
  one.pick(Pl.Known(s, fs, At.l(q), At.b(q)), s, ss, t, n, ws, ds, h)

def one.exp(e: Sh.Exp, +ss: To.Sites(), +fs: Fa.Facts(), +q: At, +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, h: To.One.of(ss, t, n, ws, ds)) -> To.One.of(Exp.open(e, ss, fs, q), t, n, ws, ds):
  match e:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.lane{}:
      h
    case Sh.Exp.at{+b, +i}:
      one.add(To.Site{False{}, b, i}, Exp.open(i, ss, fs, q), fs, q, t, n, ws, ds, one.exp(i, ss, fs, q, t, n, ws, ds, h))
    case Sh.Exp.op{_, +x, +y}:
      one.exp(x, Exp.open(y, ss, fs, q), fs, q, t, n, ws, ds, one.exp(y, ss, fs, q, t, n, ws, ds, h))
    case Sh.Exp.ones{+x}:
      one.exp(x, ss, fs, q, t, n, ws, ds, h)
    case Sh.Exp.pick{+c, +x, +y}:
      one.exp(c, Exp.open(x, Exp.open(y, ss, fs, q), fs, q), fs, q, t, n, ws, ds, one.exp(x, Exp.open(y, ss, fs, q), fs, q, t, n, ws, ds, one.exp(y, ss, fs, q, t, n, ws, ds, h)))

def one.code(c: Sh.Code, +ss: To.Sites(), +fs: Fa.Facts(), +q: At, +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, h: To.One.of(ss, t, n, ws, ds)) -> To.One.of(Code.open(c, ss, fs, q), t, n, ws, ds):
  match c:
    case Sh.Code.end{}:
      h
    case Sh.Code.set{+u, +e, +d}:
      one.exp(e, Code.open(d, ss, Fa.Facts.set(fs, u, e), q), fs, q, t, n, ws, ds, one.code(d, ss, Fa.Facts.set(fs, u, e), q, t, n, ws, ds, h))
    case Sh.Code.put{+b, +i, +e, +d}:
      one.add(To.Site{True{}, b, i}, Exp.open(i, Exp.open(e, Code.open(d, ss, fs, q), fs, q), fs, q), fs, q, t, n, ws, ds, one.exp(i, Exp.open(e, Code.open(d, ss, fs, q), fs, q), fs, q, t, n, ws, ds, one.exp(e, Code.open(d, ss, fs, q), fs, q, t, n, ws, ds, one.code(d, ss, fs, q, t, n, ws, ds, h))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +f2 = Fa.Facts.after(Fa.Facts.after(fs, a), b)
      one.exp(e, Code.open(a, Code.open(b, Code.open(d, ss, f2, q), fs, q), fs, q), fs, q, t, n, ws, ds, one.code(a, Code.open(b, Code.open(d, ss, f2, q), fs, q), fs, q, t, n, ws, ds, one.code(b, Code.open(d, ss, f2, q), fs, q, t, n, ws, ds, one.code(d, ss, f2, q, t, n, ws, ds, h))))
    case Sh.Code.switch{+e, +c2, +d}:
      +f2 = Fa.Facts.after(fs, c2)
      one.exp(e, Code.open(c2, Code.open(d, ss, f2, q), fs, q), fs, q, t, n, ws, ds, one.code(c2, Code.open(d, ss, f2, q), fs, q, t, n, ws, ds, one.code(d, ss, f2, q, t, n, ws, ds, h)))
    case Sh.Code.case{+a, +c2}:
      one.code(a, Code.open(c2, ss, fs, q), fs, q, t, n, ws, ds, one.code(c2, ss, fs, q, t, n, ws, ds, h))

def flow.add(+t: T.Touch, +s: To.Site, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, h: Flow(t, ss, n, q)) -> Flow(t, Add(s, ss, fs, q), n, q):
  match h:
    case Inl{z}:
      Inl{z}
    case Inr{(+ws, (+ds, (+a, +b)))}:
      Inr{(ws, (ds, (a, one.add(s, ss, fs, q, t, n, ws, ds, b))))}

def all.add(ts: T.Touches(), +s: To.Site, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, h: All.flow(ts, ss, n, q)) -> All.flow(ts, Add(s, ss, fs, q), n, q):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{a, r}:
      (flow.add(t, s, ss, fs, n, q, a), all.add(rest, s, ss, fs, n, q, r))

def flow.exp(+t: T.Touch, +e: Sh.Exp, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, h: Flow(t, ss, n, q)) -> Flow(t, Exp.open(e, ss, fs, q), n, q):
  match h:
    case Inl{z}:
      Inl{z}
    case Inr{(+ws, (+ds, (+a, +b)))}:
      Inr{(ws, (ds, (a, one.exp(e, ss, fs, q, t, n, ws, ds, b))))}

def all.exp(ts: T.Touches(), +e: Sh.Exp, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, h: All.flow(ts, ss, n, q)) -> All.flow(ts, Exp.open(e, ss, fs, q), n, q):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{a, r}:
      (flow.exp(t, e, ss, fs, n, q, a), all.exp(rest, e, ss, fs, n, q, r))

def flow.code(+t: T.Touch, +c: Sh.Code, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, h: Flow(t, ss, n, q)) -> Flow(t, Code.open(c, ss, fs, q), n, q):
  match h:
    case Inl{z}:
      Inl{z}
    case Inr{(+ws, (+ds, (+a, +b)))}:
      Inr{(ws, (ds, (a, one.code(c, ss, fs, q, t, n, ws, ds, b))))}

def all.code(ts: T.Touches(), +c: Sh.Code, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, h: All.flow(ts, ss, n, q)) -> All.flow(ts, Code.open(c, ss, fs, q), n, q):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{a, r}:
      (flow.code(t, c, ss, fs, n, q, a), all.code(rest, c, ss, fs, n, q, r))

def both(xs: T.Touches(), +ys: T.Touches(), +ss: To.Sites(), +n: U32, +q: At, h: All.flow(xs, ss, n, q), g: All.flow(ys, ss, n, q)) -> All.flow(T.Both(xs, ys), ss, n, q):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, rest} Tuple{a, b}:
      (a, both(rest, ys, ss, n, q, b, g))

def next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +ss: To.Sites(), +n: U32, +q: At, k: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> All.flow(f(x), ss, n, q)) -> All.flow(T.Next(m, f), ss, n, q):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)({==})

def after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ss: To.Sites(), +n: U32, +q: At,
  k: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> All.flow(f(ws)(ds), ss, n, q)) -> All.flow(T.After(m, f), ss, n, q):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +ds}}:
      k(ws)(ds)({==})

def wrote(m: Maybe<&2, Mm.Buffers>, +us: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ss: To.Sites(), +n: U32, +q: At,
  k: @+z: Mm.Buffers -> All.flow(f(us)(z), ss, n, q)) -> All.flow(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, m), f), ss, n, q):
  match m:
    case None{}:
      Unit{}
    case Some{+z}:
      k(z)

def pick(b: Bool, +xs: T.Touches(), +ys: T.Touches(), +ss: To.Sites(), +n: U32, +q: At, h: All.flow(xs, ss, n, q), g: All.flow(ys, ss, n, q)) -> All.flow(Bool.pick(T.Touches(), b, xs, ys), ss, n, q):
  match b:
    case True{}:
      h
    case False{}:
      g

# A touch at a site
# -----------------

def hit.if(x: Bool, +s: To.Site, +t: T.Touch, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, +ws: List<&2, U32>, +ds: Mm.Buffers, +f: Cs.Fits(At.two(q)), +o: Yes(Nat.is_lt(At.l(q), 64n)), +g: Lane(q, ws), +hs: Fa.Holds(fs, ws),
  +ex: {Pl.Known(s, fs, At.l(q), At.b(q)) == x : Bool}, e: To.Is(t, s, n, ws, ds)) -> Flow(t, Bool.pick(To.Sites(), x, ss, Con{s, ss}), n, q):
  match x:
    case True{}:
      Inl{Pl.known(s, t, fs, At.l(q), At.two(q), At.b(q), At.w(q), n, ws, ds, f, o, hs, g, ex, e)}
    case False{}:
      Inr{(ws, (ds, (g, Inl{e})))}

def hit(+s: To.Site, +t: T.Touch, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, +ws: List<&2, U32>, +ds: Mm.Buffers, +f: Cs.Fits(At.two(q)), +o: Yes(Nat.is_lt(At.l(q), 64n)), +g: Lane(q, ws), +hs: Fa.Holds(fs, ws), e: To.Is(t, s, n, ws, ds)) ->
  Flow(t, Add(s, ss, fs, q), n, q):
  hit.if(Pl.Known(s, fs, At.l(q), At.b(q)), s, t, ss, fs, n, q, ws, ds, f, o, g, hs, {==}, e)

# The slice and the links stay
# ----------------------------

def Ends() -> List<&2, U32>:
  [G.Base(), G.Rel()]

def lane.kept(+q: At, +vs: List<&2, U32>, +ws: List<&2, U32>, g: Lane(q, vs), h: To.Kept(Ends(), vs, ws)) -> Lane(q, ws):
  match g h:
    case Tuple{g1, g2} Tuple{+h1, Tuple{+h2, _}}:
      ((%h1 : {_ == Some{Gr.U(Nat.mul(At.l(q), C.Size(At.two(q))))} : Maybe<&2, U32>}; g1), (%h2 : {_ == Some{Gr.U(Co.Rel(At.two(q)))} : Maybe<&2, U32>}; g2))

def lane.set(+q: At, +u: U32, +x: U32, +ws: List<&2, U32>, +o: Yes(To.Other(u, Ends())), g: Lane(q, ws)) -> Lane(q, Me.With(U32, ws, u, 0, x)):
  lane.kept(q, ws, Me.With(U32, ws, u, 0, x), g, To.kept.set(Ends(), ws, ws, u, x, o, To.kept.all(Ends(), ws)))

def lane.ran(+q: At, +c: Sh.Code, +n: U32, +k: U32, +i: U32, +ws: List<&2, U32>, +m: Mm.Buffers, +us: List<&2, U32>, +cs: Mm.Buffers, +o: Yes(To.Code.leaves(c, Ends())), g: Lane(q, ws), +r: {Me.Code.run(c, n, k, i, ws, m) == Some{Me.St{us, cs}} : Maybe<&2, Me.St>}) -> Lane(q, us):
  lane.kept(q, ws, us, g, To.kept(c, n, k, i, Ends(), ws, ws, m, Me.St{us, cs}, r, o, To.kept.all(Ends(), ws)))

# Expressions, and code
# ---------------------

def exp(e: Sh.Exp, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +q: At, +ws: List<&2, U32>, +m: Mm.Buffers, +f: Cs.Fits(At.two(q)), +o: Yes(Nat.is_lt(At.l(q), 64n)), +g: Lane(q, ws), +hs: Fa.Holds(fs, ws)) -> All.flow(T.Exp.touches(e, n, ws, m), Exp.open(e, ss, fs, q), n, q):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{+b, +i}:
      +s : To.Site = To.Site{False{}, b, i}
      +si = Exp.open(i, ss, fs, q)
      both(T.Exp.touches(i, n, ws, m), T.Next(Me.Exp.eval(i, n, ws, m), j => [T.Touch{False{}, b, j}]), Add(s, si, fs, q), n, q, all.add(T.Exp.touches(i, n, ws, m), s, si, fs, n, q, exp(i, ss, fs, n, q, ws, m, f, o, g, hs)),
        next(Me.Exp.eval(i, n, ws, m), j => [T.Touch{False{}, b, j}], Add(s, si, fs, q), n, q, j => p => (hit(s, T.Touch{False{}, b, j}, si, fs, n, q, ws, m, f, o, g, hs, (({==}, {==}), p)), Unit{})))
    case Sh.Exp.op{+p, +x, +y}:
      +sy = Exp.open(y, ss, fs, q)
      both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m), Exp.open(x, sy, fs, q), n, q, exp(x, sy, fs, n, q, ws, m, f, o, g, hs), all.exp(T.Exp.touches(y, n, ws, m), x, sy, fs, n, q, exp(y, ss, fs, n, q, ws, m, f, o, g, hs)))
    case Sh.Exp.ones{+x}:
      exp(x, ss, fs, n, q, ws, m, f, o, g, hs)
    case Sh.Exp.pick{+c, +x, +y}:
      +sy = Exp.open(y, ss, fs, q)
      +sx = Exp.open(x, sy, fs, q)
      both(T.Exp.touches(c, n, ws, m), T.Both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m)), Exp.open(c, sx, fs, q), n, q, exp(c, sx, fs, n, q, ws, m, f, o, g, hs),
        all.exp(T.Both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m)), c, sx, fs, n, q,
          both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m), sx, n, q, exp(x, sy, fs, n, q, ws, m, f, o, g, hs), all.exp(T.Exp.touches(y, n, ws, m), x, sy, fs, n, q, exp(y, ss, fs, n, q, ws, m, f, o, g, hs)))))

# LAW: each touch of a code is in the zones of control of its lane, or at one of its open sites
def code(c: Sh.Code, +ss: To.Sites(), +fs: Fa.Facts(), +n: U32, +k: U32, +i: U32, +q: At, +ws: List<&2, U32>, +m: Mm.Buffers, +f: Cs.Fits(At.two(q)), +o: Yes(Nat.is_lt(At.l(q), 64n)), +lv: Yes(To.Code.leaves(c, Ends())), +g: Lane(q, ws), +hs: Fa.Holds(fs, ws)) ->
  All.flow(T.Code.touches(c, n, k, i, ws, m), Code.open(c, ss, fs, q), n, q):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+u, +e, +d}:
      +f2 = Fa.Facts.set(fs, u, e)
      +sd = Code.open(d, ss, f2, q)
      both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(e, n, ws, m), x => T.Code.touches(d, n, k, i, Me.With(U32, ws, u, 0, x), m)), Exp.open(e, sd, fs, q), n, q, exp(e, sd, fs, n, q, ws, m, f, o, g, hs),
        next(Me.Exp.eval(e, n, ws, m), x => T.Code.touches(d, n, k, i, Me.With(U32, ws, u, 0, x), m), Exp.open(e, sd, fs, q), n, q,
          x => p => all.exp(T.Code.touches(d, n, k, i, Me.With(U32, ws, u, 0, x), m), e, sd, fs, n, q,
            code(d, ss, f2, n, k, i, q, Me.With(U32, ws, u, 0, x), m, f, o, K.and.r(To.Other(u, Ends()), To.Code.leaves(d, Ends()), lv), lane.set(q, u, x, ws, K.and.l(To.Other(u, Ends()), To.Code.leaves(d, Ends()), lv), g),
              Fa.set(fs, u, e, n, ws, m, x, hs, p)))))
    case Sh.Code.put{+b, +y, +e, +d}:
      +s : To.Site = To.Site{True{}, b, y}
      +sd = Code.open(d, ss, fs, q)
      +se = Exp.open(e, sd, fs, q)
      +sy = Exp.open(y, se, fs, q)
      +tt = Add(s, sy, fs, q)
      both(T.Exp.touches(y, n, ws, m), T.Both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(y, n, ws, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))})), tt, n, q,
        all.add(T.Exp.touches(y, n, ws, m), s, sy, fs, n, q, exp(y, se, fs, n, q, ws, m, f, o, g, hs)),
        both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(y, n, ws, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}), tt, n, q,
          all.add(T.Exp.touches(e, n, ws, m), s, sy, fs, n, q, all.exp(T.Exp.touches(e, n, ws, m), y, se, fs, n, q, exp(e, sd, fs, n, q, ws, m, f, o, g, hs))),
          next(Me.Exp.eval(y, n, ws, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}, tt, n, q,
            v => p => (hit(s, T.Touch{True{}, b, v}, sy, fs, n, q, ws, m, f, o, g, hs, (({==}, {==}), p)), next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)), tt, n, q,
              x => p2 => wrote(Me.Write(m, b, v, x), ws, us => cs => T.Code.touches(d, n, k, i, us, cs), tt, n, q,
                z => all.add(T.Code.touches(d, n, k, i, ws, z), s, sy, fs, n, q, all.exp(T.Code.touches(d, n, k, i, ws, z), y, se, fs, n, q, all.exp(T.Code.touches(d, n, k, i, ws, z), e, sd, fs, n, q,
                  code(d, ss, fs, n, k, i, q, ws, z, f, o, lv, g, hs))))))))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +o2 = K.and.r(To.Code.leaves(a, Ends()), To.Code.leaves(b, Ends()) && To.Code.leaves(d, Ends()), lv)
      +oa = K.and.l(To.Code.leaves(a, Ends()), To.Code.leaves(b, Ends()) && To.Code.leaves(d, Ends()), lv)
      +ob = K.and.l(To.Code.leaves(b, Ends()), To.Code.leaves(d, Ends()), o2)
      +fa = Fa.Facts.after(fs, a)
      +f2 = Fa.Facts.after(fa, b)
      +sd = Code.open(d, ss, f2, q)
      +sb = Code.open(b, sd, fs, q)
      +sa = Code.open(a, sb, fs, q)
      +se = Exp.open(e, sa, fs, q)
      +ta = T.Code.touches(a, n, k, i, ws, m)
      +tb = T.Code.touches(b, n, k, i, ws, m)
      both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(e, n, ws, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)))), se, n, q, exp(e, sa, fs, n, q, ws, m, f, o, g, hs),
        next(Me.Exp.eval(e, n, ws, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs))), se, n, q,
          x => p => both(Bool.pick(T.Touches(), U32.is_ne(x, 0), ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)), se, n, q,
            pick(U32.is_ne(x, 0), ta, tb, se, n, q, all.exp(ta, e, sa, fs, n, q, code(a, sb, fs, n, k, i, q, ws, m, f, o, oa, g, hs)),
              all.exp(tb, e, sa, fs, n, q, all.code(tb, a, sb, fs, n, q, code(b, sd, fs, n, k, i, q, ws, m, f, o, ob, g, hs)))),
            after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs), se, n, q,
              us => cs => p2 => all.exp(T.Code.touches(d, n, k, i, us, cs), e, sa, fs, n, q, all.code(T.Code.touches(d, n, k, i, us, cs), a, sb, fs, n, q, all.code(T.Code.touches(d, n, k, i, us, cs), b, sd, fs, n, q,
                code(d, ss, f2, n, k, i, q, us, cs, f, o, K.and.r(To.Code.leaves(b, Ends()), To.Code.leaves(d, Ends()), o2),
                  To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), Lane(q, us), Me.St{us, cs}, p2, p3 => lane.ran(q, a, n, k, i, ws, m, us, cs, oa, g, p3), p3 => lane.ran(q, b, n, k, i, ws, m, us, cs, ob, g, p3)),
                  To.pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), Fa.Holds(f2, us), Me.St{us, cs}, p2, p3 => Fa.less(fa, b, us, Fa.ran(fs, a, n, k, i, ws, m, us, cs, p3, hs)),
                    p3 => Fa.ran(fa, b, n, k, i, ws, m, us, cs, p3, Fa.less(fs, a, ws, hs)))))))))))
    case Sh.Code.switch{+e, +c2, +d}:
      +oc = K.and.l(To.Code.leaves(c2, Ends()), To.Code.leaves(d, Ends()), lv)
      +f2 = Fa.Facts.after(fs, c2)
      +sd = Code.open(d, ss, f2, q)
      +sc = Code.open(c2, sd, fs, q)
      +se = Exp.open(e, sc, fs, q)
      both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(e, n, ws, m), +x => T.Both(T.Code.touches(c2, n, x, 0, ws, m), T.After(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs)))), se, n, q, exp(e, sc, fs, n, q, ws, m, f, o, g, hs),
        next(Me.Exp.eval(e, n, ws, m), +x => T.Both(T.Code.touches(c2, n, x, 0, ws, m), T.After(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs))), se, n, q,
          x => p => both(T.Code.touches(c2, n, x, 0, ws, m), T.After(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs)), se, n, q, all.exp(T.Code.touches(c2, n, x, 0, ws, m), e, sc, fs, n, q, code(c2, sd, fs, n, x, 0, q, ws, m, f, o, oc, g, hs)),
            after(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs), se, n, q,
              us => cs => +p2 => all.exp(T.Code.touches(d, n, k, i, us, cs), e, sc, fs, n, q, all.code(T.Code.touches(d, n, k, i, us, cs), c2, sd, fs, n, q,
                code(d, ss, f2, n, k, i, q, us, cs, f, o, K.and.r(To.Code.leaves(c2, Ends()), To.Code.leaves(d, Ends()), lv), lane.ran(q, c2, n, x, 0, ws, m, us, cs, oc, g, p2), Fa.ran(fs, c2, n, x, 0, ws, m, us, cs, p2, hs))))))))
    case Sh.Code.case{+a, +c2}:
      +sc = Code.open(c2, ss, fs, q)
      pick(U32.is_eq(i, k), T.Code.touches(a, n, k, i, ws, m), T.Code.touches(c2, n, k, U32.inc(i), ws, m), Code.open(a, sc, fs, q), n, q,
        code(a, sc, fs, n, k, i, q, ws, m, f, o, K.and.l(To.Code.leaves(a, Ends()), To.Code.leaves(c2, Ends()), lv), g, hs),
        all.code(T.Code.touches(c2, n, k, U32.inc(i), ws, m), a, sc, fs, n, q, code(c2, ss, fs, n, k, U32.inc(i), q, ws, m, f, o, K.and.r(To.Code.leaves(a, Ends()), To.Code.leaves(c2, Ends()), lv), g, hs)))
