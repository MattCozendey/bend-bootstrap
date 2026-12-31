import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ./together.bend as T

# Which words a code touches
# ==========================
#
# Touches of ./together.bend says it for one run. This says it for all runs, by the text of the code alone: a site is a place in the text that reads or writes a word, with
# the expression for the number of the word. The solver can compute the sites of a whole shader, and check each of them.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# w: whether it writes
type Site is Data:
  Site{w: Bool, b: U32, i: Sh.Exp}

def Sites() -> Data:
  List<&2, Site>

def Exp.sites(e: Sh.Exp, rest: Sites()) -> Sites():
  match e:
    case Sh.Exp.at{b, +i}:
      Con{Site{False{}, b, i}, Exp.sites(i, rest)}
    case Sh.Exp.op{_, x, y}:
      Exp.sites(x, Exp.sites(y, rest))
    case Sh.Exp.ones{x}:
      Exp.sites(x, rest)
    case Sh.Exp.pick{c, x, y}:
      Exp.sites(c, Exp.sites(x, Exp.sites(y, rest)))
    case _:
      rest

def Code.sites(c: Sh.Code, rest: Sites()) -> Sites():
  match c:
    case Sh.Code.end{}:
      rest
    case Sh.Code.set{_, e, d}:
      Exp.sites(e, Code.sites(d, rest))
    case Sh.Code.put{b, +i, e, d}:
      Con{Site{True{}, b, i}, Exp.sites(i, Exp.sites(e, Code.sites(d, rest)))}
    case Sh.Code.if{t, a, b, d}:
      Exp.sites(t, Code.sites(a, Code.sites(b, Code.sites(d, rest))))
    case Sh.Code.switch{e, cs, d}:
      Exp.sites(e, Code.sites(cs, Code.sites(d, rest)))
    case Sh.Code.case{a, cs}:
      Code.sites(a, Code.sites(cs, rest))

# whether u is none of fs
def Other(+u: U32, fs: List<&2, U32>) -> Bool:
  match fs:
    case Nil{}:
      True{}
    case Con{v, rest}:
      Bool.not(U32.is_eq(u, v)) && Other(u, rest)

# whether the code never sets one of the variables fs
def Code.leaves(c: Sh.Code, +fs: List<&2, U32>) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{u, _, d}:
      Other(u, fs) && Code.leaves(d, fs)
    case Sh.Code.put{_, _, _, d}:
      Code.leaves(d, fs)
    case Sh.Code.if{_, a, b, d}:
      Code.leaves(a, fs) && (Code.leaves(b, fs) && Code.leaves(d, fs))
    case Sh.Code.switch{_, cs, d}:
      Code.leaves(cs, fs) && Code.leaves(d, fs)
    case Sh.Code.case{a, cs}:
      Code.leaves(a, fs) && Code.leaves(cs, fs)

# the variables fs are the same in vs and ws
def Kept(fs: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>) -> Data:
  match fs:
    case Nil{}:
      Unit
    case Con{+v, rest}:
      K.P2({Me.At(U32, vs, v, 0) == Me.At(U32, ws, v, 0) : Maybe<&2, U32>}, Kept(rest, vs, ws))

# at some time, when the variables are ws and the buffers ds, the site s is the touch t
def Is(t: T.Touch, s: Site, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers) -> Data:
  match t s:
    case T.Touch{w, b, j} Site{v, c, i}:
      K.P2(K.P2({w == v : Bool}, {b == c : U32}), {Me.Exp.eval(i, n, ws, ds) == Some{j} : Maybe<&2, U32>})

def One.of(ss: Sites(), +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers) -> Data:
  match ss:
    case Nil{}:
      Empty
    case Con{s, rest}:
      Either<&2, &2, Is(t, s, n, ws, ds), One.of(rest, t, n, ws, ds)>

# the touch t of the lane n is a site of ss, at a time when the variables fs are what they were in vs
def Reached(+t: T.Touch, +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>) -> Data:
  Sigma<&2, &2, List<&2, U32>, +ws => Sigma<&2, &2, Mm.Buffers, +ds => K.P2(Kept(fs, vs, ws), One.of(ss, t, n, ws, ds))>>

def All.reached(ts: T.Touches(), +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      K.P2(Reached(t, ss, fs, n, vs), All.reached(rest, ss, fs, n, vs))

# Kept
# ----

def with.pick(b: Bool, c: Bool, +y: U32, +x: U32, +rest: List<&2, U32>, +u: U32, +v: U32, +j: U32, eb: {U32.is_eq(j, u) == b : Bool}, ec: {U32.is_eq(j, v) == c : Bool}, h: {U32.is_eq(u, v) == False{} : Bool},
  go: @g: {U32.is_eq(u, v) == False{} : Bool} -> {Me.At(U32, Me.With(U32, rest, u, U32.inc(j), x), v, U32.inc(j)) == Me.At(U32, rest, v, U32.inc(j)) : Maybe<&2, U32>}) ->
  {Me.At(U32, Bool.pick(List<&2, U32>, b, Con{x, rest}, Con{y, Me.With(U32, rest, u, U32.inc(j), x)}), v, j) == Bool.pick(Maybe<&2, U32>, c, Some{y}, Me.At(U32, rest, v, U32.inc(j))) : Maybe<&2, U32>}:
  match b c:
    case True{} True{}:
      Tp.clash({Me.At(U32, Con{x, rest}, v, j) == Some{y} : Maybe<&2, U32>}, Equal.trans(Bool, True{}, U32.is_eq(j, v), False{}, Equal.sym(Bool, U32.is_eq(j, v), True{}, ec), (%Equal.sym(U32, j, u, U.u32.eq(j, u, eb)) : {U32.is_eq(_, v) == False{} : Bool}; h)))
    case True{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, v), False{}, ec) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, v, U32.inc(j))) == Me.At(U32, rest, v, U32.inc(j)) : Maybe<&2, U32>}
      {==}
    case False{} True{}:
      %Equal.sym(Bool, U32.is_eq(j, v), True{}, ec) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, u, U32.inc(j), x), v, U32.inc(j))) == Some{y} : Maybe<&2, U32>}
      {==}
    case False{} False{}:
      %Equal.sym(Bool, U32.is_eq(j, v), False{}, ec) : {Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, Me.With(U32, rest, u, U32.inc(j), x), v, U32.inc(j))) == Me.At(U32, rest, v, U32.inc(j)) : Maybe<&2, U32>}
      go(h)

# another variable is as it was
def with.other(xs: List<&2, U32>, +u: U32, +v: U32, +j: U32, +x: U32, h: {U32.is_eq(u, v) == False{} : Bool}) -> {Me.At(U32, Me.With(U32, xs, u, j, x), v, j) == Me.At(U32, xs, v, j) : Maybe<&2, U32>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+y, +rest}:
      with.pick(U32.is_eq(j, u), U32.is_eq(j, v), y, x, rest, u, v, j, {==}, {==}, h, g => with.other(rest, u, v, U32.inc(j), x, g))

def kept.set(fs: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +u: U32, +x: U32, +o: Yes(Other(u, fs)), h: Kept(fs, vs, ws)) -> Kept(fs, vs, Me.With(U32, ws, u, 0, x)):
  match fs h:
    case Nil{} _:
      Unit{}
    case Con{+v, +rest} Tuple{a, b}:
      (Equal.trans(Maybe<&2, U32>, Me.At(U32, vs, v, 0), Me.At(U32, ws, v, 0), Me.At(U32, Me.With(U32, ws, u, 0, x), v, 0), a,
          Equal.sym(Maybe<&2, U32>, Me.At(U32, Me.With(U32, ws, u, 0, x), v, 0), Me.At(U32, ws, v, 0), with.other(ws, u, v, 0, x, K.not.t(U32.is_eq(u, v), K.and.l(Bool.not(U32.is_eq(u, v)), Other(u, rest), o))))),
        kept.set(rest, vs, ws, u, x, K.and.r(Bool.not(U32.is_eq(u, v)), Other(u, rest), o), b))

def kept.all(fs: List<&2, U32>, +vs: List<&2, U32>) -> Kept(fs, vs, vs):
  match fs:
    case Nil{}:
      Unit{}
    case Con{+v, rest}:
      ({==}, kept.all(rest, vs))

def pick.runs(b: Bool, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -G: Type, -s: Me.St, h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, x: @p: {A == Some{s} : Maybe<&2, Me.St>} -> G,
  y: @p: {B == Some{s} : Maybe<&2, Me.St>} -> G) -> G:
  match b:
    case True{}:
      x(h)
    case False{}:
      y(h)

# LAW: what a code never sets is what it was
def kept(c: Sh.Code, +n: U32, +k: U32, +i: U32, +fs: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Me.Code.run(c, n, k, i, ws, m) == Some{s} : Maybe<&2, Me.St>}, +o: Yes(Code.leaves(c, fs)),
  +g: Kept(fs, vs, ws)) -> Kept(fs, vs, C.St.vs(s)):
  match c:
    case Sh.Code.end{}:
      %Tp.some.inj(Me.St, Me.St{ws, m}, s, h) : Kept(fs, vs, C.St.vs(_))
      g
    case Sh.Code.set{+u, +e, +d}:
      X.given(U32, Me.St, Kept(fs, vs, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Me.Code.run(d, n, k, i, Me.With(U32, ws, u, 0, x), m), s, h,
        x => p => q => kept(d, n, k, i, fs, vs, Me.With(U32, ws, u, 0, x), m, s, q, K.and.r(Other(u, fs), Code.leaves(d, fs), o), kept.set(fs, vs, ws, u, x, K.and.l(Other(u, fs), Code.leaves(d, fs), o), g)))
    case Sh.Code.put{+b, +y, +e, +d}:
      X.given(U32, Me.St, Kept(fs, vs, C.St.vs(s)), Me.Exp.eval(y, n, ws, m), +v => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z))), s, h,
        v => p => q => X.given(U32, Me.St, Kept(fs, vs, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Kept(fs, vs, C.St.vs(s)), Me.Write(m, b, v, x), z => Me.Code.run(d, n, k, i, ws, z), s, q2, z => p3 => q3 => kept(d, n, k, i, fs, vs, ws, z, s, q3, o, g))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +o2 = K.and.r(Code.leaves(a, fs), Code.leaves(b, fs) && Code.leaves(d, fs), o)
      X.given(U32, Me.St, Kept(fs, vs, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => q => C.ran(Kept(fs, vs, C.St.vs(s)), Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => kept(d, n, k, i, fs, vs, us, cs, s, q2, K.and.r(Code.leaves(b, fs), Code.leaves(d, fs), o2),
            pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), Kept(fs, vs, us), Me.St{us, cs}, p2,
              p3 => kept(a, n, k, i, fs, vs, ws, m, Me.St{us, cs}, p3, K.and.l(Code.leaves(a, fs), Code.leaves(b, fs) && Code.leaves(d, fs), o), g),
              p3 => kept(b, n, k, i, fs, vs, ws, m, Me.St{us, cs}, p3, K.and.l(Code.leaves(b, fs), Code.leaves(d, fs), o2), g)))))
    case Sh.Code.switch{+e, +c2, +d}:
      X.given(U32, Me.St, Kept(fs, vs, C.St.vs(s)), Me.Exp.eval(e, n, ws, m), x => Me.St.then(Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs)), s, h,
        x => p => q => C.ran(Kept(fs, vs, C.St.vs(s)), Me.Code.run(c2, n, x, 0, ws, m), us => cs => Me.Code.run(d, n, k, i, us, cs), s, q,
          us => cs => p2 => q2 => kept(d, n, k, i, fs, vs, us, cs, s, q2, K.and.r(Code.leaves(c2, fs), Code.leaves(d, fs), o),
            kept(c2, n, x, 0, fs, vs, ws, m, Me.St{us, cs}, p2, K.and.l(Code.leaves(c2, fs), Code.leaves(d, fs), o), g))))
    case Sh.Code.case{+a, +c2}:
      pick.runs(U32.is_eq(i, k), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(c2, n, k, U32.inc(i), ws, m), Kept(fs, vs, C.St.vs(s)), s, h,
        p => kept(a, n, k, i, fs, vs, ws, m, s, p, K.and.l(Code.leaves(a, fs), Code.leaves(c2, fs), o), g),
        p => kept(c2, n, k, U32.inc(i), fs, vs, ws, m, s, p, K.and.r(Code.leaves(a, fs), Code.leaves(c2, fs), o), g))

# More sites
# ----------

def one.exp(e: Sh.Exp, +ss: Sites(), +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, h: One.of(ss, t, n, ws, ds)) -> One.of(Exp.sites(e, ss), t, n, ws, ds):
  match e:
    case Sh.Exp.k{_}:
      h
    case Sh.Exp.var{_}:
      h
    case Sh.Exp.lane{}:
      h
    case Sh.Exp.at{+b, +i}:
      Inr{one.exp(i, ss, t, n, ws, ds, h)}
    case Sh.Exp.op{_, +x, +y}:
      one.exp(x, Exp.sites(y, ss), t, n, ws, ds, one.exp(y, ss, t, n, ws, ds, h))
    case Sh.Exp.ones{+x}:
      one.exp(x, ss, t, n, ws, ds, h)
    case Sh.Exp.pick{+c, +x, +y}:
      one.exp(c, Exp.sites(x, Exp.sites(y, ss)), t, n, ws, ds, one.exp(x, Exp.sites(y, ss), t, n, ws, ds, one.exp(y, ss, t, n, ws, ds, h)))

def one.code(c: Sh.Code, +ss: Sites(), +t: T.Touch, +n: U32, +ws: List<&2, U32>, +ds: Mm.Buffers, h: One.of(ss, t, n, ws, ds)) -> One.of(Code.sites(c, ss), t, n, ws, ds):
  match c:
    case Sh.Code.end{}:
      h
    case Sh.Code.set{_, +e, +d}:
      one.exp(e, Code.sites(d, ss), t, n, ws, ds, one.code(d, ss, t, n, ws, ds, h))
    case Sh.Code.put{+b, +i, +e, +d}:
      Inr{one.exp(i, Exp.sites(e, Code.sites(d, ss)), t, n, ws, ds, one.exp(e, Code.sites(d, ss), t, n, ws, ds, one.code(d, ss, t, n, ws, ds, h)))}
    case Sh.Code.if{+e, +a, +b, +d}:
      one.exp(e, Code.sites(a, Code.sites(b, Code.sites(d, ss))), t, n, ws, ds, one.code(a, Code.sites(b, Code.sites(d, ss)), t, n, ws, ds, one.code(b, Code.sites(d, ss), t, n, ws, ds, one.code(d, ss, t, n, ws, ds, h))))
    case Sh.Code.switch{+e, +c2, +d}:
      one.exp(e, Code.sites(c2, Code.sites(d, ss)), t, n, ws, ds, one.code(c2, Code.sites(d, ss), t, n, ws, ds, one.code(d, ss, t, n, ws, ds, h)))
    case Sh.Code.case{+a, +c2}:
      one.code(a, Code.sites(c2, ss), t, n, ws, ds, one.code(c2, ss, t, n, ws, ds, h))

def all.con(ts: T.Touches(), +s: Site, +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, h: All.reached(ts, ss, fs, n, vs)) -> All.reached(ts, Con{s, ss}, fs, n, vs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{(+ws, (+ds, (a, b))), r}:
      ((ws, (ds, (a, Inr{b}))), all.con(rest, s, ss, fs, n, vs, r))

def all.exp(ts: T.Touches(), +e: Sh.Exp, +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, h: All.reached(ts, ss, fs, n, vs)) -> All.reached(ts, Exp.sites(e, ss), fs, n, vs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{(+ws, (+ds, (a, b))), r}:
      ((ws, (ds, (a, one.exp(e, ss, t, n, ws, ds, b)))), all.exp(rest, e, ss, fs, n, vs, r))

def all.code(ts: T.Touches(), +c: Sh.Code, +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, h: All.reached(ts, ss, fs, n, vs)) -> All.reached(ts, Code.sites(c, ss), fs, n, vs):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{+t, rest} Tuple{(+ws, (+ds, (a, b))), r}:
      ((ws, (ds, (a, one.code(c, ss, t, n, ws, ds, b)))), all.code(rest, c, ss, fs, n, vs, r))

def both(xs: T.Touches(), +ys: T.Touches(), +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, h: All.reached(xs, ss, fs, n, vs), g: All.reached(ys, ss, fs, n, vs)) -> All.reached(T.Both(xs, ys), ss, fs, n, vs):
  match xs h:
    case Nil{} _:
      g
    case Con{+t, rest} Tuple{a, b}:
      (a, both(rest, ys, ss, fs, n, vs, b, g))

def next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, k: @+x: U32 -> @+e: {m == Some{x} : Maybe<&2, U32>} -> All.reached(f(x), ss, fs, n, vs)) -> All.reached(T.Next(m, f), ss, fs, n, vs):
  match m:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)({==})

def after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>,
  k: @+ws: List<&2, U32> -> @+ds: Mm.Buffers -> @+e: {m == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>} -> All.reached(f(ws)(ds), ss, fs, n, vs)) -> All.reached(T.After(m, f), ss, fs, n, vs):
  match m:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +ds}}:
      k(ws)(ds)({==})

def wrote(m: Maybe<&2, Mm.Buffers>, +us: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>,
  k: @+z: Mm.Buffers -> All.reached(f(us)(z), ss, fs, n, vs)) -> All.reached(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, m), f), ss, fs, n, vs):
  match m:
    case None{}:
      Unit{}
    case Some{+z}:
      k(z)

def pick(b: Bool, +xs: T.Touches(), +ys: T.Touches(), +ss: Sites(), +fs: List<&2, U32>, +n: U32, +vs: List<&2, U32>, h: All.reached(xs, ss, fs, n, vs), g: All.reached(ys, ss, fs, n, vs)) -> All.reached(Bool.pick(T.Touches(), b, xs, ys), ss, fs, n, vs):
  match b:
    case True{}:
      h
    case False{}:
      g

# Expressions, and code
# ---------------------

def exp(e: Sh.Exp, +ss: Sites(), +n: U32, +fs: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +g: Kept(fs, vs, ws)) -> All.reached(T.Exp.touches(e, n, ws, m), Exp.sites(e, ss), fs, n, vs):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{+b, +i}:
      +tt : Sites() = Con{Site{False{}, b, i}, Exp.sites(i, ss)}
      both(T.Exp.touches(i, n, ws, m), T.Next(Me.Exp.eval(i, n, ws, m), j => [T.Touch{False{}, b, j}]), tt, fs, n, vs,
        all.con(T.Exp.touches(i, n, ws, m), Site{False{}, b, i}, Exp.sites(i, ss), fs, n, vs, exp(i, ss, n, fs, vs, ws, m, g)),
        next(Me.Exp.eval(i, n, ws, m), j => [T.Touch{False{}, b, j}], tt, fs, n, vs, j => q => ((ws, (m, (g, Inl{(({==}, {==}), q)}))), Unit{})))
    case Sh.Exp.op{+o, +x, +y}:
      both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m), Exp.sites(x, Exp.sites(y, ss)), fs, n, vs, exp(x, Exp.sites(y, ss), n, fs, vs, ws, m, g),
        all.exp(T.Exp.touches(y, n, ws, m), x, Exp.sites(y, ss), fs, n, vs, exp(y, ss, n, fs, vs, ws, m, g)))
    case Sh.Exp.ones{+x}:
      exp(x, ss, n, fs, vs, ws, m, g)
    case Sh.Exp.pick{+c, +x, +y}:
      +sx = Exp.sites(x, Exp.sites(y, ss))
      both(T.Exp.touches(c, n, ws, m), T.Both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m)), Exp.sites(c, sx), fs, n, vs, exp(c, sx, n, fs, vs, ws, m, g),
        all.exp(T.Both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m)), c, sx, fs, n, vs,
          both(T.Exp.touches(x, n, ws, m), T.Exp.touches(y, n, ws, m), sx, fs, n, vs, exp(x, Exp.sites(y, ss), n, fs, vs, ws, m, g),
            all.exp(T.Exp.touches(y, n, ws, m), x, Exp.sites(y, ss), fs, n, vs, exp(y, ss, n, fs, vs, ws, m, g)))))

# LAW: each touch of a code is one of its sites, at a time when the variables that it never sets are what they were
def code(c: Sh.Code, +ss: Sites(), +n: U32, +k: U32, +i: U32, +fs: List<&2, U32>, +vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +o: Yes(Code.leaves(c, fs)), +g: Kept(fs, vs, ws)) ->
  All.reached(T.Code.touches(c, n, k, i, ws, m), Code.sites(c, ss), fs, n, vs):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+u, +e, +d}:
      +sd = Code.sites(d, ss)
      both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(e, n, ws, m), x => T.Code.touches(d, n, k, i, Me.With(U32, ws, u, 0, x), m)), Exp.sites(e, sd), fs, n, vs, exp(e, sd, n, fs, vs, ws, m, g),
        next(Me.Exp.eval(e, n, ws, m), x => T.Code.touches(d, n, k, i, Me.With(U32, ws, u, 0, x), m), Exp.sites(e, sd), fs, n, vs,
          x => q => all.exp(T.Code.touches(d, n, k, i, Me.With(U32, ws, u, 0, x), m), e, sd, fs, n, vs,
            code(d, ss, n, k, i, fs, vs, Me.With(U32, ws, u, 0, x), m, K.and.r(Other(u, fs), Code.leaves(d, fs), o), kept.set(fs, vs, ws, u, x, K.and.l(Other(u, fs), Code.leaves(d, fs), o), g)))))
    case Sh.Code.put{+b, +y, +e, +d}:
      +sd = Code.sites(d, ss)
      +se = Exp.sites(e, sd)
      +sy = Exp.sites(y, se)
      +tt : Sites() = Con{Site{True{}, b, y}, sy}
      both(T.Exp.touches(y, n, ws, m), T.Both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(y, n, ws, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))})), tt, fs, n, vs,
        all.con(T.Exp.touches(y, n, ws, m), Site{True{}, b, y}, sy, fs, n, vs, exp(y, se, n, fs, vs, ws, m, g)),
        both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(y, n, ws, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}), tt, fs, n, vs,
          all.con(T.Exp.touches(e, n, ws, m), Site{True{}, b, y}, sy, fs, n, vs, all.exp(T.Exp.touches(e, n, ws, m), y, se, fs, n, vs, exp(e, sd, n, fs, vs, ws, m, g))),
          next(Me.Exp.eval(y, n, ws, m), +v => Con{T.Touch{True{}, b, v}, T.Next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)))}, tt, fs, n, vs,
            v => q => ((ws, (m, (g, Inl{(({==}, {==}), q)}))), next(Me.Exp.eval(e, n, ws, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{ws, cs}, Me.Write(m, b, v, x)), us => cs => T.Code.touches(d, n, k, i, us, cs)), tt, fs, n, vs,
              x => q2 => wrote(Me.Write(m, b, v, x), ws, us => cs => T.Code.touches(d, n, k, i, us, cs), tt, fs, n, vs,
                z => all.con(T.Code.touches(d, n, k, i, ws, z), Site{True{}, b, y}, sy, fs, n, vs, all.exp(T.Code.touches(d, n, k, i, ws, z), y, se, fs, n, vs, all.exp(T.Code.touches(d, n, k, i, ws, z), e, sd, fs, n, vs,
                  code(d, ss, n, k, i, fs, vs, ws, z, o, g))))))))))
    case Sh.Code.if{+e, +a, +b, +d}:
      +o2 = K.and.r(Code.leaves(a, fs), Code.leaves(b, fs) && Code.leaves(d, fs), o)
      +oa = K.and.l(Code.leaves(a, fs), Code.leaves(b, fs) && Code.leaves(d, fs), o)
      +ob = K.and.l(Code.leaves(b, fs), Code.leaves(d, fs), o2)
      +sd = Code.sites(d, ss)
      +sb = Code.sites(b, sd)
      +sa = Code.sites(a, sb)
      +se = Exp.sites(e, sa)
      +ta = T.Code.touches(a, n, k, i, ws, m)
      +tb = T.Code.touches(b, n, k, i, ws, m)
      both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(e, n, ws, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)))), se, fs, n, vs, exp(e, sa, n, fs, vs, ws, m, g),
        next(Me.Exp.eval(e, n, ws, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs))), se, fs, n, vs,
          x => q => both(Bool.pick(T.Touches(), U32.is_ne(x, 0), ta, tb), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs)), se, fs, n, vs,
            pick(U32.is_ne(x, 0), ta, tb, se, fs, n, vs, all.exp(ta, e, sa, fs, n, vs, code(a, sb, n, k, i, fs, vs, ws, m, oa, g)),
              all.exp(tb, e, sa, fs, n, vs, all.code(tb, a, sb, fs, n, vs, code(b, sd, n, k, i, fs, vs, ws, m, ob, g)))),
            after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m)), us => cs => T.Code.touches(d, n, k, i, us, cs), se, fs, n, vs,
              us => cs => p2 => all.exp(T.Code.touches(d, n, k, i, us, cs), e, sa, fs, n, vs, all.code(T.Code.touches(d, n, k, i, us, cs), a, sb, fs, n, vs, all.code(T.Code.touches(d, n, k, i, us, cs), b, sd, fs, n, vs,
                code(d, ss, n, k, i, fs, vs, us, cs, K.and.r(Code.leaves(b, fs), Code.leaves(d, fs), o2),
                  pick.runs(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, ws, m), Me.Code.run(b, n, k, i, ws, m), Kept(fs, vs, us), Me.St{us, cs}, p2,
                    p3 => kept(a, n, k, i, fs, vs, ws, m, Me.St{us, cs}, p3, oa, g), p3 => kept(b, n, k, i, fs, vs, ws, m, Me.St{us, cs}, p3, ob, g))))))))))
    case Sh.Code.switch{+e, +c2, +d}:
      +oc = K.and.l(Code.leaves(c2, fs), Code.leaves(d, fs), o)
      +sd = Code.sites(d, ss)
      +sc = Code.sites(c2, sd)
      +se = Exp.sites(e, sc)
      both(T.Exp.touches(e, n, ws, m), T.Next(Me.Exp.eval(e, n, ws, m), +x => T.Both(T.Code.touches(c2, n, x, 0, ws, m), T.After(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs)))), se, fs, n, vs, exp(e, sc, n, fs, vs, ws, m, g),
        next(Me.Exp.eval(e, n, ws, m), +x => T.Both(T.Code.touches(c2, n, x, 0, ws, m), T.After(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs))), se, fs, n, vs,
          x => q => both(T.Code.touches(c2, n, x, 0, ws, m), T.After(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs)), se, fs, n, vs, all.exp(T.Code.touches(c2, n, x, 0, ws, m), e, sc, fs, n, vs, code(c2, sd, n, x, 0, fs, vs, ws, m, oc, g)),
            after(Me.Code.run(c2, n, x, 0, ws, m), us => cs => T.Code.touches(d, n, k, i, us, cs), se, fs, n, vs,
              us => cs => p2 => all.exp(T.Code.touches(d, n, k, i, us, cs), e, sc, fs, n, vs, all.code(T.Code.touches(d, n, k, i, us, cs), c2, sd, fs, n, vs,
                code(d, ss, n, k, i, fs, vs, us, cs, K.and.r(Code.leaves(c2, fs), Code.leaves(d, fs), o), kept(c2, n, x, 0, fs, vs, ws, m, Me.St{us, cs}, p2, oc, g))))))))
    case Sh.Code.case{+a, +c2}:
      +sc = Code.sites(c2, ss)
      pick(U32.is_eq(i, k), T.Code.touches(a, n, k, i, ws, m), T.Code.touches(c2, n, k, U32.inc(i), ws, m), Code.sites(a, sc), fs, n, vs,
        code(a, sc, n, k, i, fs, vs, ws, m, K.and.l(Code.leaves(a, fs), Code.leaves(c2, fs), o), g),
        all.code(T.Code.touches(c2, n, k, U32.inc(i), ws, m), a, sc, fs, n, vs, code(c2, ss, n, k, U32.inc(i), fs, vs, ws, m, K.and.r(Code.leaves(a, fs), Code.leaves(c2, fs), o), g)))
