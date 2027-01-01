import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./like_flow.bend as Lf
import ./like_same.bend as Sa
import ./like_bulk.bend as Lb

# A code that comes to no end
# ===========================
#
# m and u as in ./like_same.bend. The code may come to no end with m, when m is shorter. Up to there it touches only words that it touches with u

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffers>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Vs() -> Data:
  List<&2, U32>

def both(xs: T.Touches(), +ys: T.Touches(), +ts: T.Touches(), h: Xt.Subs(xs, ts), g: Xt.Subs(ys, ts)) -> Xt.Subs(T.Both(xs, ys), ts):
  match xs h:
    case Nil{} _:
      g
    case Con{_, rest} Tuple{a, b}:
      (a, both(rest, ys, ts, b, g))

def nexts(M: Mu(), -f: U32 -> T.Touches(), +ts: T.Touches(), k: @+x: U32 -> @+e: {M == Some{x} : Mu()} -> Xt.Subs(f(x), ts)) -> Xt.Subs(T.Next(M, f), ts):
  match M:
    case None{}:
      Unit{}
    case Some{+x}:
      k(x)({==})

def afters(M: Ms(), -f: Vs() -> Mm.Buffers -> T.Touches(), +ts: T.Touches(), k: @+ws: Vs() -> @+cs: Mm.Buffers -> @+e: {M == Some{Me.St{ws, cs}} : Ms()} -> Xt.Subs(f(ws)(cs), ts)) -> Xt.Subs(T.After(M, f), ts):
  match M:
    case None{}:
      Unit{}
    case Some{Me.St{+ws, +cs}}:
      k(ws)(cs)({==})

# what comes behind a run that is there
def after.there(M: Ms(), -f: Vs() -> Mm.Buffers -> T.Touches(), -ws: Vs(), -cs: Mm.Buffers, +ts: T.Touches(), h: Xt.Subs(T.After(M, f), ts), e: {M == Some{Me.St{ws, cs}} : Ms()}) -> Xt.Subs(f(ws)(cs), ts):
  %e : Xt.Subs(T.After(_, f), ts)
  h

# An expression
# -------------

def val(+r: Sa.Run, +e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +x: U32, h: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, lo: Yes(Lf.Exp.low(e)), t: Xt.Subs(T.Exp.touches(e, n, vs, m), Sa.Run.ts(r)), a: Sa.Same(r, m, u)) -> {Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}:
  K.p2.fst({Me.Exp.eval(e, n, vs, u) == Some{x} : Mu()}, {T.Exp.touches(e, n, vs, u) == T.Exp.touches(e, n, vs, m) : T.Touches()}, Lf.exp(~Sa.Run, ~Unit, ~Lb.Rel, ~Sa.Run.ts, ~Lb.reads, r, Unit{}, e, n, vs, m, u, x, h, lo, t, a))

def exp(+r: Sa.Run, e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +lo: Yes(Lf.Exp.low(e)), +a: Sa.Same(r, m, u), +h: Xt.Subs(T.Exp.touches(e, n, vs, u), Sa.Run.ts(r))) -> Xt.Subs(T.Exp.touches(e, n, vs, m), Sa.Run.ts(r)):
  match e:
    case Sh.Exp.k{_}:
      Unit{}
    case Sh.Exp.var{_}:
      Unit{}
    case Sh.Exp.lane{}:
      Unit{}
    case Sh.Exp.at{+b, +i}:
      +li : Yes(Lf.Exp.low(i)) = K.and.r(Lf.Four(b), Lf.Exp.low(i), lo)
      +hi = exp(r, i, n, vs, m, u, li, a, Xt.subs.l(T.Exp.touches(i, n, vs, u), T.Next(Me.Exp.eval(i, n, vs, u), j => [T.Touch{False{}, b, j}]), Sa.Run.ts(r), h))
      both(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), Sa.Run.ts(r), hi, nexts(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}], Sa.Run.ts(r), +j => +e1 =>
        Xt.subs.next(Me.Exp.eval(i, n, vs, u), j => [T.Touch{False{}, b, j}], j, Sa.Run.ts(r), Xt.subs.r(T.Exp.touches(i, n, vs, u), T.Next(Me.Exp.eval(i, n, vs, u), j => [T.Touch{False{}, b, j}]), Sa.Run.ts(r), h), val(r, i, n, vs, m, u, j, e1, li, hi, a))))
    case Sh.Exp.op{_, +x, +y}:
      both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), Sa.Run.ts(r), exp(r, x, n, vs, m, u, K.and.l(Lf.Exp.low(x), Lf.Exp.low(y), lo), a, Xt.subs.l(T.Exp.touches(x, n, vs, u), T.Exp.touches(y, n, vs, u), Sa.Run.ts(r), h)),
        exp(r, y, n, vs, m, u, K.and.r(Lf.Exp.low(x), Lf.Exp.low(y), lo), a, Xt.subs.r(T.Exp.touches(x, n, vs, u), T.Exp.touches(y, n, vs, u), Sa.Run.ts(r), h)))
    case Sh.Exp.ones{x}:
      exp(r, x, n, vs, m, u, lo, a, h)
    case Sh.Exp.pick{+c, +x, +y}:
      +l1 : Yes(Lf.Exp.low(x) && Lf.Exp.low(y)) = K.and.r(Lf.Exp.low(c), Lf.Exp.low(x) && Lf.Exp.low(y), lo)
      +h1 : Xt.Subs(T.Both(T.Exp.touches(x, n, vs, u), T.Exp.touches(y, n, vs, u)), Sa.Run.ts(r)) = Xt.subs.r(T.Exp.touches(c, n, vs, u), T.Both(T.Exp.touches(x, n, vs, u), T.Exp.touches(y, n, vs, u)), Sa.Run.ts(r), h)
      both(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), Sa.Run.ts(r), exp(r, c, n, vs, m, u, K.and.l(Lf.Exp.low(c), Lf.Exp.low(x) && Lf.Exp.low(y), lo), a, Xt.subs.l(T.Exp.touches(c, n, vs, u), T.Both(T.Exp.touches(x, n, vs, u), T.Exp.touches(y, n, vs, u)), Sa.Run.ts(r), h)),
        both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), Sa.Run.ts(r), exp(r, x, n, vs, m, u, K.and.l(Lf.Exp.low(x), Lf.Exp.low(y), l1), a, Xt.subs.l(T.Exp.touches(x, n, vs, u), T.Exp.touches(y, n, vs, u), Sa.Run.ts(r), h1)),
          exp(r, y, n, vs, m, u, K.and.r(Lf.Exp.low(x), Lf.Exp.low(y), l1), a, Xt.subs.r(T.Exp.touches(x, n, vs, u), T.Exp.touches(y, n, vs, u), Sa.Run.ts(r), h1))))

# The code writes only the first three buffers
# --------------------------------------------

def Puts(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Puts(d)
    case Sh.Code.put{+b, _, _, d}:
      Sa.Three(b) && Puts(d)
    case Sh.Code.if{_, a, b, d}:
      Puts(a) && (Puts(b) && Puts(d))
    case Sh.Code.switch{_, cs, d}:
      Puts(cs) && Puts(d)
    case Sh.Code.case{a, rest}:
      Puts(a) && Puts(rest)

def Flow(c: Sh.Code) -> Maybe<&2, Unit>:
  Lf.Flow(~Unit, ~Lb.clear, ~Lb.puts, ~Lb.meet, c, Unit{})

def unit(x: Unit, -A: Maybe<&2, Unit>, h: {A == Some{Unit{}} : Maybe<&2, Unit>}) -> {A == Some{Unit{}} : Maybe<&2, Unit>}:
  h

def flow(c: Sh.Code, +h: Yes(Puts(c))) -> {Flow(c) == Some{Unit{}} : Maybe<&2, Unit>}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{_, _, d}:
      flow(d, h)
    case Sh.Code.put{+b, _, _, +d}:
      %Equal.sym(Bool, Sa.Three(b), True{}, K.and.l(Sa.Three(b), Puts(d), h)) : {Maybe.bind(&2, Unit, Unit, Lb.When(_), q2 => Lf.Flow(~Unit, ~Lb.clear, ~Lb.puts, ~Lb.meet, d, q2)) == Some{Unit{}} : Maybe<&2, Unit>}
      flow(d, K.and.r(Sa.Three(b), Puts(d), h))
    case Sh.Code.if{_, +a, +b, +d}:
      +h1 : Yes(Puts(b) && Puts(d)) = K.and.r(Puts(a), Puts(b) && Puts(d), h)
      %Equal.sym(Maybe<&2, Unit>, Flow(a), Some{Unit{}}, flow(a, K.and.l(Puts(a), Puts(b) && Puts(d), h))) : {Maybe.bind(&2, Unit, Unit, _, +x => Maybe.bind(&2, Unit, Unit, Flow(b), y => Lf.Flow(~Unit, ~Lb.clear, ~Lb.puts, ~Lb.meet, d, Lb.meet(x, y)))) == Some{Unit{}} : Maybe<&2, Unit>}
      %Equal.sym(Maybe<&2, Unit>, Flow(b), Some{Unit{}}, flow(b, K.and.l(Puts(b), Puts(d), h1))) : {Maybe.bind(&2, Unit, Unit, _, y => Lf.Flow(~Unit, ~Lb.clear, ~Lb.puts, ~Lb.meet, d, Lb.meet(Unit{}, y))) == Some{Unit{}} : Maybe<&2, Unit>}
      flow(d, K.and.r(Puts(b), Puts(d), h1))
    case Sh.Code.switch{_, +cs, +d}:
      %Equal.sym(Maybe<&2, Unit>, Flow(cs), Some{Unit{}}, flow(cs, K.and.l(Puts(cs), Puts(d), h))) : {Maybe.bind(&2, Unit, Unit, _, x => Lf.Flow(~Unit, ~Lb.clear, ~Lb.puts, ~Lb.meet, d, x)) == Some{Unit{}} : Maybe<&2, Unit>}
      flow(d, K.and.r(Puts(cs), Puts(d), h))
    case Sh.Code.case{+a, +rest}:
      %Equal.sym(Maybe<&2, Unit>, Flow(a), Some{Unit{}}, flow(a, K.and.l(Puts(a), Puts(rest), h))) : {Maybe.bind(&2, Unit, Unit, _, +x => Maybe.bind(&2, Unit, Unit, Flow(rest), y => Some{Lb.meet(x, y)})) == Some{Unit{}} : Maybe<&2, Unit>}
      %Equal.sym(Maybe<&2, Unit>, Flow(rest), Some{Unit{}}, flow(rest, K.and.r(Puts(a), Puts(rest), h))) : {Maybe.bind(&2, Unit, Unit, _, y => Some{Lb.meet(Unit{}, y)}) == Some{Unit{}} : Maybe<&2, Unit>}
      {==}

# a run to its end
def Ran(+r: Sa.Run, R: Ms(), +ws: Vs(), +z: Mm.Buffers) -> Data:
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({R == Some{Me.St{ws, u2}} : Ms()}, Sa.Same(r, z, u2))>

def ran.of(+r: Sa.Run, +R: Ms(), -tu: T.Touches(), -tm: T.Touches(), +ws: Vs(), +z: Mm.Buffers, h: Lf.Out(~Sa.Run, ~Unit, ~Lb.Rel, r, Unit{}, R, tu, tm, Me.St{ws, z})) -> Ran(r, R, ws, z):
  (+u2, h1) = h
  (e, h2) = h1
  (s, _) = h2
  (u2, (e, s))

def run(+r: Sa.Run, +c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +ws: Vs(), +z: Mm.Buffers, h: {Me.Code.run(c, n, k, i, vs, m) == Some{Me.St{ws, z}} : Ms()}, +lo: Yes(Lf.Code.low(c)), +pu: Yes(Puts(c)), t: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), Sa.Run.ts(r)), a: Sa.Same(r, m, u)) ->
  Ran(r, Me.Code.run(c, n, k, i, vs, u), ws, z):
  ran.of(r, Me.Code.run(c, n, k, i, vs, u), T.Code.touches(c, n, k, i, vs, u), T.Code.touches(c, n, k, i, vs, m), ws, z,
    Lf.code(~Sa.Run, ~Unit, ~Lb.Rel, ~Sa.Run.ts, ~Lb.reads, ~Lb.clear, ~Lb.puts, ~Lb.meet, ~Lb.sets, ~Lb.one, ~Lb.other, ~Lb.writes, r, c, Unit{}, Unit{}, n, k, i, vs, m, u, Me.St{ws, z}, h, flow(c, pu), lo, t, a))

def part.end(+r: Sa.Run, +c: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +k2: U32, +i2: U32, +vs: Vs(), +u: Mm.Buffers, +ws: Vs(), +z: Mm.Buffers, w: Ran(r, Me.Code.run(c, n, k, i, vs, u), ws, z),
  +h: Xt.Subs(T.Both(T.Code.touches(c, n, k, i, vs, u), T.After(Me.Code.run(c, n, k, i, vs, u), ws => cs => T.Code.touches(d, n, k2, i2, ws, cs))), Sa.Run.ts(r)),
  f: @+ws: Vs() -> @+z: Mm.Buffers -> @+y: Mm.Buffers -> @+a: Sa.Same(r, z, y) -> Xt.Subs(T.Code.touches(d, n, k2, i2, ws, y), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(d, n, k2, i2, ws, z), Sa.Run.ts(r))) -> Xt.Subs(T.Code.touches(d, n, k2, i2, ws, z), Sa.Run.ts(r)):
  (+y, w1) = w
  (e, +s) = w1
  f(ws)(z)(y)(s)(after.there(Me.Code.run(c, n, k, i, vs, u), ws => cs => T.Code.touches(d, n, k2, i2, ws, cs), ws, y, Sa.Run.ts(r), Xt.subs.r(T.Code.touches(c, n, k, i, vs, u), T.After(Me.Code.run(c, n, k, i, vs, u), ws => cs => T.Code.touches(d, n, k2, i2, ws, cs)), Sa.Run.ts(r), h), e))

def part(+r: Sa.Run, +c: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +k2: U32, +i2: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +lo: Yes(Lf.Code.low(c)), +pu: Yes(Puts(c)), +a: Sa.Same(r, m, u),
  +h: Xt.Subs(T.Both(T.Code.touches(c, n, k, i, vs, u), T.After(Me.Code.run(c, n, k, i, vs, u), ws => cs => T.Code.touches(d, n, k2, i2, ws, cs))), Sa.Run.ts(r)), +t: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), Sa.Run.ts(r)),
  f: @+ws: Vs() -> @+z: Mm.Buffers -> @+y: Mm.Buffers -> @+a: Sa.Same(r, z, y) -> Xt.Subs(T.Code.touches(d, n, k2, i2, ws, y), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(d, n, k2, i2, ws, z), Sa.Run.ts(r))) ->
  Xt.Subs(T.Both(T.Code.touches(c, n, k, i, vs, m), T.After(Me.Code.run(c, n, k, i, vs, m), ws => cs => T.Code.touches(d, n, k2, i2, ws, cs))), Sa.Run.ts(r)):
  both(T.Code.touches(c, n, k, i, vs, m), T.After(Me.Code.run(c, n, k, i, vs, m), ws => cs => T.Code.touches(d, n, k2, i2, ws, cs)), Sa.Run.ts(r), t, afters(Me.Code.run(c, n, k, i, vs, m), ws => cs => T.Code.touches(d, n, k2, i2, ws, cs), Sa.Run.ts(r), +ws => +z => +e =>
    part.end(r, c, d, n, k, i, k2, i2, vs, u, ws, z, run(r, c, n, k, i, vs, m, u, ws, z, e, lo, pu, t, a), h, f)))

def wrote(+r: Sa.Run, +u: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, +x: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), w: Sa.Wrote(r, u, z, b, j, x),
  h: Xt.Subs(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), Sa.Run.ts(r)),
  f: @+y: Mm.Buffers -> @+a: Sa.Same(r, z, y) -> Xt.Subs(T.Code.touches(d, n, k, i, vs, y), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(d, n, k, i, vs, z), Sa.Run.ts(r))) -> Xt.Subs(T.Code.touches(d, n, k, i, vs, z), Sa.Run.ts(r)):
  (+y, w1) = w
  (e, +s) = w1
  f(y)(s)(%e : Xt.Subs(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), Sa.Run.ts(r)); h)

def writes(M: Mb(), +r: Sa.Run, +m: Mm.Buffers, +u: Mm.Buffers, +b: U32, +j: U32, +x: U32, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +e: {Me.Write(m, b, j, x) == M : Mb()}, lo: Yes(Sa.Three(b)), a: Sa.Same(r, m, u),
  h: Xt.Subs(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), Sa.Run.ts(r)),
  f: @+z: Mm.Buffers -> @+y: Mm.Buffers -> @+a: Sa.Same(r, z, y) -> Xt.Subs(T.Code.touches(d, n, k, i, vs, y), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(d, n, k, i, vs, z), Sa.Run.ts(r))) ->
  Xt.Subs(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, M), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), Sa.Run.ts(r)):
  match M:
    case None{}:
      Unit{}
    case Some{+z}:
      wrote(r, u, z, b, j, x, d, n, k, i, vs, Sa.writes(r, b, j, x, m, u, z, a, lo, e), h, f(z))

def both.if(z: Bool, +r: Sa.Run, +c1: Sh.Code, +c2: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +lo: Yes(Lf.Code.low(c1) && Lf.Code.low(c2)), +pu: Yes(Puts(c1) && Puts(c2)), +a: Sa.Same(r, m, u),
  +h: Xt.Subs(T.Both(Bool.pick(T.Touches(), z, T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u)), T.After(Bool.pick(Maybe<&2, Me.St>, z, Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), Sa.Run.ts(r)),
  g1: Xt.Subs(T.Code.touches(c1, n, k, i, vs, u), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(c1, n, k, i, vs, m), Sa.Run.ts(r)), g2: Xt.Subs(T.Code.touches(c2, n, k, i, vs, u), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(c2, n, k, i, vs, m), Sa.Run.ts(r)),
  f: @+ws: Vs() -> @+z: Mm.Buffers -> @+y: Mm.Buffers -> @+a: Sa.Same(r, z, y) -> Xt.Subs(T.Code.touches(d, n, k, i, ws, y), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(d, n, k, i, ws, z), Sa.Run.ts(r))) ->
  Xt.Subs(T.Both(Bool.pick(T.Touches(), z, T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, z, Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), Sa.Run.ts(r)):
  match z:
    case True{}:
      part(r, c1, d, n, k, i, k, i, vs, m, u, K.and.l(Lf.Code.low(c1), Lf.Code.low(c2), lo), K.and.l(Puts(c1), Puts(c2), pu), a, h, g1(Xt.subs.l(T.Code.touches(c1, n, k, i, vs, u), T.After(Me.Code.run(c1, n, k, i, vs, u), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), Sa.Run.ts(r), h)), f)
    case False{}:
      part(r, c2, d, n, k, i, k, i, vs, m, u, K.and.r(Lf.Code.low(c1), Lf.Code.low(c2), lo), K.and.r(Puts(c1), Puts(c2), pu), a, h, g2(Xt.subs.l(T.Code.touches(c2, n, k, i, vs, u), T.After(Me.Code.run(c2, n, k, i, vs, u), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), Sa.Run.ts(r), h)), f)

def case.if(z: Bool, +ts: T.Touches(), -a1: T.Touches(), -b1: T.Touches(), -a2: T.Touches(), -b2: T.Touches(), h: Xt.Subs(Bool.pick(T.Touches(), z, a1, b1), ts), f: Xt.Subs(a1, ts) -> Xt.Subs(a2, ts), g: Xt.Subs(b1, ts) -> Xt.Subs(b2, ts)) -> Xt.Subs(Bool.pick(T.Touches(), z, a2, b2), ts):
  match z:
    case True{}:
      f(h)
    case False{}:
      g(h)

def put.at(-A: Data, -B: Data, -C: Data, h: K.P2(A, B), f: B -> C) -> K.P2(A, C):
  (a, b) = h
  (a, f(b))

def switch.at(+r: Sa.Run, +cs: Sh.Code, +d: Sh.Code, +n: U32, +k: U32, +i: U32, +x: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +lo: Yes(Lf.Code.low(cs)), +pu: Yes(Puts(cs)), +a: Sa.Same(r, m, u), +h: Xt.Subs(T.Both(T.Code.touches(cs, n, x, 0, vs, u), T.After(Me.Code.run(cs, n, x, 0, vs, u), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), Sa.Run.ts(r)), g: Xt.Subs(T.Code.touches(cs, n, x, 0, vs, u), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(cs, n, x, 0, vs, m), Sa.Run.ts(r)),
  f: @+ws: Vs() -> @+z: Mm.Buffers -> @+y: Mm.Buffers -> @+a: Sa.Same(r, z, y) -> Xt.Subs(T.Code.touches(d, n, k, i, ws, y), Sa.Run.ts(r)) -> Xt.Subs(T.Code.touches(d, n, k, i, ws, z), Sa.Run.ts(r))) -> Xt.Subs(T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), Sa.Run.ts(r)):
  part(r, cs, d, n, x, 0, k, i, vs, m, u, lo, pu, a, h, g(Xt.subs.l(T.Code.touches(cs, n, x, 0, vs, u), T.After(Me.Code.run(cs, n, x, 0, vs, u), ws => ds => T.Code.touches(d, n, k, i, ws, ds)), Sa.Run.ts(r), h)), f)

# LEMMA
def code(c: Sh.Code, +r: Sa.Run, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +lo: Yes(Lf.Code.low(c)), +pu: Yes(Puts(c)), +a: Sa.Same(r, m, u), +h: Xt.Subs(T.Code.touches(c, n, k, i, vs, u), Sa.Run.ts(r))) -> Xt.Subs(T.Code.touches(c, n, k, i, vs, m), Sa.Run.ts(r)):
  match c:
    case Sh.Code.end{}:
      Unit{}
    case Sh.Code.set{+v, +e, +d}:
      +he = exp(r, e, n, vs, m, u, K.and.l(Lf.Exp.low(e), Lf.Code.low(d), lo), a, Xt.subs.l(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), u)), Sa.Run.ts(r), h))
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), Sa.Run.ts(r), he, nexts(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), Sa.Run.ts(r), +x => +e1 =>
        code(d, r, n, k, i, Me.With(U32, vs, v, 0, x), m, u, K.and.r(Lf.Exp.low(e), Lf.Code.low(d), lo), pu, a, Xt.subs.next(Me.Exp.eval(e, n, vs, u), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), u), x, Sa.Run.ts(r), Xt.subs.r(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), u)), Sa.Run.ts(r), h), val(r, e, n, vs, m, u, x, e1, K.and.l(Lf.Exp.low(e), Lf.Code.low(d), lo), he, a)))))
    case Sh.Code.put{+b, +y, +e, +d}:
      +lo1 : Yes((Lf.Exp.low(y) && (Lf.Exp.low(e) && Lf.Code.low(d)))) = K.and.r(Lf.Four(b), (Lf.Exp.low(y) && (Lf.Exp.low(e) && Lf.Code.low(d))), lo)
      +lo2 : Yes((Lf.Exp.low(e) && Lf.Code.low(d))) = K.and.r(Lf.Exp.low(y), (Lf.Exp.low(e) && Lf.Code.low(d)), lo1)
      +ly = K.and.l(Lf.Exp.low(y), (Lf.Exp.low(e) && Lf.Code.low(d)), lo1)
      +le = K.and.l(Lf.Exp.low(e), Lf.Code.low(d), lo2)
      +h1 : Xt.Subs(T.Both(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), Sa.Run.ts(r)) = Xt.subs.r(T.Exp.touches(y, n, vs, u), T.Both(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), Sa.Run.ts(r), h)
      +hy = exp(r, y, n, vs, m, u, ly, a, Xt.subs.l(T.Exp.touches(y, n, vs, u), T.Both(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), Sa.Run.ts(r), h))
      +he = exp(r, e, n, vs, m, u, le, a, Xt.subs.l(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), Sa.Run.ts(r), h1))
      both(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))})), Sa.Run.ts(r), hy, both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), Sa.Run.ts(r), he, nexts(Me.Exp.eval(y, n, vs, m), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, Sa.Run.ts(r), +j => +e1 =>
        put.at(St.In(T.Touch{True{}, b, j}, Sa.Run.ts(r)), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), Sa.Run.ts(r)), Xt.Subs(T.Next(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), Sa.Run.ts(r)), Xt.subs.next(Me.Exp.eval(y, n, vs, u), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}, j, Sa.Run.ts(r), Xt.subs.r(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(y, n, vs, u), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))}), Sa.Run.ts(r), h1), val(r, y, n, vs, m, u, j, e1, ly, hy, a)),
          h2 => nexts(Me.Exp.eval(e, n, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), Sa.Run.ts(r), +x => +e2 => writes(Me.Write(m, b, j, x), r, m, u, b, j, x, d, n, k, i, vs, {==}, K.and.l(Sa.Three(b), Puts(d), pu), a, Xt.subs.next(Me.Exp.eval(e, n, vs, u), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(u, b, j, x)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), x, Sa.Run.ts(r), h2, val(r, e, n, vs, m, u, x, e2, le, he, a)),
            +z => +y2 => +a2 => h3 => code(d, r, n, k, i, vs, z, y2, K.and.r(Lf.Exp.low(e), Lf.Code.low(d), lo2), K.and.r(Sa.Three(b), Puts(d), pu), a2, h3)))))))
    case Sh.Code.if{+e, +c1, +c2, +d}:
      +lo1 : Yes((Lf.Code.low(c1) && (Lf.Code.low(c2) && Lf.Code.low(d)))) = K.and.r(Lf.Exp.low(e), (Lf.Code.low(c1) && (Lf.Code.low(c2) && Lf.Code.low(d))), lo)
      +lo2 : Yes((Lf.Code.low(c2) && Lf.Code.low(d))) = K.and.r(Lf.Code.low(c1), (Lf.Code.low(c2) && Lf.Code.low(d)), lo1)
      +pu1 : Yes((Puts(c2) && Puts(d))) = K.and.r(Puts(c1), (Puts(c2) && Puts(d)), pu)
      +he = exp(r, e, n, vs, m, u, K.and.l(Lf.Exp.low(e), (Lf.Code.low(c1) && (Lf.Code.low(c2) && Lf.Code.low(d))), lo), a, Xt.subs.l(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), Sa.Run.ts(r), h))
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), Sa.Run.ts(r), he, nexts(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(c2, n, k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, m), Me.Code.run(c2, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), Sa.Run.ts(r), +x => +e1 =>
        both.if(U32.is_ne(x, 0), r, c1, c2, d, n, k, i, vs, m, u, K.and.i(Lf.Code.low(c1), Lf.Code.low(c2), K.and.l(Lf.Code.low(c1), (Lf.Code.low(c2) && Lf.Code.low(d)), lo1), K.and.l(Lf.Code.low(c2), Lf.Code.low(d), lo2)), K.and.i(Puts(c1), Puts(c2), K.and.l(Puts(c1), (Puts(c2) && Puts(d)), pu), K.and.l(Puts(c2), Puts(d), pu1)), a, Xt.subs.next(Me.Exp.eval(e, n, vs, u), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x, Sa.Run.ts(r), Xt.subs.r(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(c2, n, k, i, vs, u)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(c1, n, k, i, vs, u), Me.Code.run(c2, n, k, i, vs, u)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), Sa.Run.ts(r), h), val(r, e, n, vs, m, u, x, e1, K.and.l(Lf.Exp.low(e), (Lf.Code.low(c1) && (Lf.Code.low(c2) && Lf.Code.low(d))), lo), he, a)),
          h1 => code(c1, r, n, k, i, vs, m, u, K.and.l(Lf.Code.low(c1), (Lf.Code.low(c2) && Lf.Code.low(d)), lo1), K.and.l(Puts(c1), (Puts(c2) && Puts(d)), pu), a, h1), h2 => code(c2, r, n, k, i, vs, m, u, K.and.l(Lf.Code.low(c2), Lf.Code.low(d), lo2), K.and.l(Puts(c2), Puts(d), pu1), a, h2),
          +ws => +z => +y => +a2 => h3 => code(d, r, n, k, i, ws, z, y, K.and.r(Lf.Code.low(c2), Lf.Code.low(d), lo2), K.and.r(Puts(c2), Puts(d), pu1), a2, h3))))
    case Sh.Code.switch{+e, +cs, +d}:
      +lo1 : Yes((Lf.Code.low(cs) && Lf.Code.low(d))) = K.and.r(Lf.Exp.low(e), (Lf.Code.low(cs) && Lf.Code.low(d)), lo)
      +he = exp(r, e, n, vs, m, u, K.and.l(Lf.Exp.low(e), (Lf.Code.low(cs) && Lf.Code.low(d)), lo), a, Xt.subs.l(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, u), T.After(Me.Code.run(cs, n, x, 0, vs, u), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), Sa.Run.ts(r), h))
      both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), Sa.Run.ts(r), he, nexts(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), Sa.Run.ts(r), +x => +e1 =>
        switch.at(r, cs, d, n, k, i, x, vs, m, u, K.and.l(Lf.Code.low(cs), Lf.Code.low(d), lo1), K.and.l(Puts(cs), Puts(d), pu), a, Xt.subs.next(Me.Exp.eval(e, n, vs, u), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, u), T.After(Me.Code.run(cs, n, x, 0, vs, u), ws => ds => T.Code.touches(d, n, k, i, ws, ds))), x, Sa.Run.ts(r), Xt.subs.r(T.Exp.touches(e, n, vs, u), T.Next(Me.Exp.eval(e, n, vs, u), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, u), T.After(Me.Code.run(cs, n, x, 0, vs, u), ws => ds => T.Code.touches(d, n, k, i, ws, ds)))), Sa.Run.ts(r), h), val(r, e, n, vs, m, u, x, e1, K.and.l(Lf.Exp.low(e), (Lf.Code.low(cs) && Lf.Code.low(d)), lo), he, a)),
          h1 => code(cs, r, n, x, 0, vs, m, u, K.and.l(Lf.Code.low(cs), Lf.Code.low(d), lo1), K.and.l(Puts(cs), Puts(d), pu), a, h1), +ws => +z => +y => +a2 => h3 => code(d, r, n, k, i, ws, z, y, K.and.r(Lf.Code.low(cs), Lf.Code.low(d), lo1), K.and.r(Puts(cs), Puts(d), pu), a2, h3))))
    case Sh.Code.case{+c1, +rest}:
      case.if(U32.is_eq(i, k), Sa.Run.ts(r), T.Code.touches(c1, n, k, i, vs, u), T.Code.touches(rest, n, k, U32.inc(i), vs, u), T.Code.touches(c1, n, k, i, vs, m), T.Code.touches(rest, n, k, U32.inc(i), vs, m), h, h1 => code(c1, r, n, k, i, vs, m, u, K.and.l(Lf.Code.low(c1), Lf.Code.low(rest), lo), K.and.l(Puts(c1), Puts(rest), pu), a, h1),
        h2 => code(rest, r, n, k, U32.inc(i), vs, m, u, K.and.r(Lf.Code.low(c1), Lf.Code.low(rest), lo), K.and.r(Puts(c1), Puts(rest), pu), a, h2))

def turn.puts() -> Yes(Puts(Ma.Turn())):
  {==}

# LEMMA
def turn(+r: Sa.Run, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Sa.Same(r, m, u), h: Xt.Subs(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, u), Sa.Run.ts(r))) -> Xt.Subs(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, m), Sa.Run.ts(r)):
  code(Ma.Turn(), r, 0, 0, 0, vs, m, u, Lb.plain.low(), turn.puts(), a, h)
