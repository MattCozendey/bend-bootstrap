# What a turn touches, from two sets of variables
# ===============================================
#
# Two runs that begin with the same values in the variables that the code reads, and the same buffers, touch the same words: as ../../Machine/proofs/turn_same.bend, which says that they end the same. LEMMA turn: for a turn by a jump that is sure (./lanes_sprung.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32.bend as U32p
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/turn_same.bend as Ts
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_over_run.bend as Ov
import ./lanes_sprung.bend as Sp

def Vs() -> Data:
  List<&2, U32>

def Mu() -> Data:
  Maybe<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def E(+xs: T.Touches(), +ys: T.Touches()) -> Data:
  {xs == ys : T.Touches()}

# Parts
# -----

def both(-a: T.Touches(), -b: T.Touches(), -c: T.Touches(), -d: T.Touches(), e: E(a, c), f: E(b, d)) -> E(T.Both(a, b), T.Both(c, d)):
  %e : E(T.Both(a, b), T.Both(_, d))
  %f : E(T.Both(a, b), T.Both(a, _))
  {==}

def next(+a: T.Touches(), +b: T.Touches(), +p: Mu(), +q: Mu(), -f: U32 -> T.Touches(), -g: U32 -> T.Touches(), +x: U32, e: E(a, b), ep: {p == Some{x} : Mu()}, eq: {q == Some{x} : Mu()}, h: E(f(x), g(x))) -> E(T.Both(a, T.Next(p, f)), T.Both(b, T.Next(q, g))):
  %Equal.sym(Mu(), p, Some{x}, ep) : E(T.Both(a, T.Next(_, f)), T.Both(b, T.Next(q, g)))
  %Equal.sym(Mu(), q, Some{x}, eq) : E(T.Both(a, f(x)), T.Both(b, T.Next(_, g)))
  both(a, f(x), b, g(x), e, h)

def after(+a: T.Touches(), +b: T.Touches(), +p: R.End(), +r: R.End(), -f: Vs() -> Mm.Buffers -> T.Touches(), +n: Ts.Mask(), +ws: Vs(), +u: Mm.Buffers, e: E(a, b), ep: {p == Some{Me.St{ws, u}} : R.End()}, k: Ts.Same(n, r, Me.St{ws, u}),
  h: @+xs: Vs() -> @+q: {Ts.Only(ws, n) == Ts.Only(xs, n) : Vs()} -> @+a: Gt.Full(ws) -> @+b: Gt.Full(xs) -> E(f(ws)(u), f(xs)(u))) -> E(T.Both(a, T.After(p, f)), T.Both(b, T.After(r, f))):
  match k:
    case Tuple{+xs, Tuple{+er, Tuple{+q, Tuple{+f1, +f2}}}}:
      %Equal.sym(R.End(), p, Some{Me.St{ws, u}}, ep) : E(T.Both(a, T.After(_, f)), T.Both(b, T.After(r, f)))
      %Equal.sym(R.End(), r, Some{Me.St{xs, u}}, er) : E(T.Both(a, f(ws)(u)), T.Both(b, T.After(_, f)))
      both(a, f(ws)(u), b, f(xs)(u), e, h(xs)(q)(f1)(f2))

def pick(y: Bool, +a: T.Touches(), +b: T.Touches(), +c: T.Touches(), +d: T.Touches(), +p: R.End(), +q: R.End(), +s: Me.St, h: {Bool.pick(R.End(), y, p, q) == Some{s} : R.End()}, f: {p == Some{s} : R.End()} -> E(a, c), g: {q == Some{s} : R.End()} -> E(b, d)) -> E(Bool.pick(T.Touches(), y, a, b), Bool.pick(T.Touches(), y, c, d)):
  match y:
    case True{}:
      f(h)
    case False{}:
      g(h)

# LEMMA
def exp(e: Sh.Exp, +m: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +ok: Yes(Ts.Exp.reads(e, m)), +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Vs()}) -> E(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v)):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.lane{}:
      {==}
    case Sh.Exp.at{+b, +i}:
      %Ts.exp(i, m, vs, us, v, ok, q) : E(T.Exp.touches(Sh.Exp.at{b, i}, 0, vs, v), T.Both(T.Exp.touches(i, 0, us, v), T.Next(_, j => [T.Touch{False{}, b, j}])))
      both(T.Exp.touches(i, 0, vs, v), T.Next(Me.Exp.eval(i, 0, vs, v), j => [T.Touch{False{}, b, j}]), T.Exp.touches(i, 0, us, v), T.Next(Me.Exp.eval(i, 0, vs, v), j => [T.Touch{False{}, b, j}]), exp(i, m, vs, us, v, ok, q), {==})
    case Sh.Exp.op{_, +x, +y}:
      both(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v), T.Exp.touches(x, 0, us, v), T.Exp.touches(y, 0, us, v), exp(x, m, vs, us, v, K.and.l(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok), q), exp(y, m, vs, us, v, K.and.r(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok), q))
    case Sh.Exp.ones{+x}:
      exp(x, m, vs, us, v, ok, q)
    case Sh.Exp.pick{+c, +x, +y}:
      +ok2 = K.and.r(Ts.Exp.reads(c, m), Ts.Exp.reads(x, m) && Ts.Exp.reads(y, m), ok)
      both(T.Exp.touches(c, 0, vs, v), T.Both(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v)), T.Exp.touches(c, 0, us, v), T.Both(T.Exp.touches(x, 0, us, v), T.Exp.touches(y, 0, us, v)), exp(c, m, vs, us, v, K.and.l(Ts.Exp.reads(c, m), Ts.Exp.reads(x, m) && Ts.Exp.reads(y, m), ok), q),
        both(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v), T.Exp.touches(x, 0, us, v), T.Exp.touches(y, 0, us, v), exp(x, m, vs, us, v, K.and.l(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok2), q), exp(y, m, vs, us, v, K.and.r(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok2), q)))

# Code that only sets variables touches nothing
# ---------------------------------------------

def none(e: Sh.Exp, +vs: Vs(), +v: Mm.Buffers, +ok: Yes(Ts.Exp.total(e))) -> E(T.Exp.touches(e, 0, vs, v), Nil{}):
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.op{+o, +x, +y}:
      +ok2 = K.and.r(Ts.Bin.total(o), Ts.Exp.total(x) && Ts.Exp.total(y), ok)
      both(T.Exp.touches(x, 0, vs, v), T.Exp.touches(y, 0, vs, v), Nil{}, Nil{}, none(x, vs, v, K.and.l(Ts.Exp.total(x), Ts.Exp.total(y), ok2)), none(y, vs, v, K.and.r(Ts.Exp.total(x), Ts.Exp.total(y), ok2)))
    case Sh.Exp.at{+b, +i}:
      K.ff(E(T.Exp.touches(Sh.Exp.at{b, i}, 0, vs, v), Nil{}), ok)
    case Sh.Exp.ones{+y}:
      K.ff(E(T.Exp.touches(Sh.Exp.ones{y}, 0, vs, v), Nil{}), ok)
    case Sh.Exp.pick{+c, +y, +z}:
      K.ff(E(T.Exp.touches(Sh.Exp.pick{c, y, z}, 0, vs, v), Nil{}), ok)
    case Sh.Exp.lane{}:
      K.ff(E(T.Exp.touches(Sh.Exp.lane{}, 0, vs, v), Nil{}), ok)

def next.none(p: Mu(), -f: U32 -> T.Touches(), h: @+x: U32 -> E(f(x), Nil{})) -> E(T.Next(p, f), Nil{}):
  match p:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def sets(c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +v: Mm.Buffers, +h: {Ts.Code.sets(c, m) == Some{n} : Ts.Masks()}) -> E(T.Code.touches(c, 0, k, i, vs, v), Nil{}):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, False{})
      +f = Ts.when.r(Ts.Exp.total(e), Ts.Code.sets(d, m1), n, h)
      both(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v)), Nil{}, Nil{}, none(e, vs, v, Ts.when.l(Ts.Exp.total(e), Ts.Code.sets(d, m1), n, h)), next.none(Me.Exp.eval(e, 0, vs, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), +x => sets(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), v, f)))
    case Sh.Code.put{+b, +x, +y, +d}:
      K.none.some(Ts.Mask(), E(T.Code.touches(Sh.Code.put{b, x, y, d}, 0, k, i, vs, v), Nil{}), n, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.none.some(Ts.Mask(), E(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v), Nil{}), n, h)
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(Ts.Mask(), E(T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, vs, v), Nil{}), n, h)
    case Sh.Code.case{+a, +rest}:
      K.none.some(Ts.Mask(), E(T.Code.touches(Sh.Code.case{a, rest}, 0, k, i, vs, v), Nil{}), n, h)

# a test whose branches are such code: dd comes next in any case. d is the code that runs, dd that whose touches count
def Skips(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +dd: Sh.Code, +k: U32, +i: U32, +n: Ts.Mask(), +vs: Vs(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Vs(), ws => K.P2({R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == R.Run(d, k, i, ws, v) : R.End()}, K.P2({Ts.Only(vs, n) == Ts.Only(ws, n) : Vs()}, K.P2(Gt.Full(ws), E(T.Both(T.Exp.touches(t, 0, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))))), T.Code.touches(dd, 0, k, i, ws, v)))))>

def rest.of(+a: T.Touches(), +b: T.Touches(), +p: R.End(), -f: Vs() -> Mm.Buffers -> T.Touches(), +ws: Vs(), +v: Mm.Buffers, e: E(a, Nil{}), h: {p == Some{Me.St{ws, v}} : R.End()}) -> E(T.Both(a, T.After(p, f)), f(ws)(v)):
  %Equal.sym(R.End(), p, Some{Me.St{ws, v}}, h) : E(T.Both(a, T.After(_, f)), f(ws)(v))
  %Equal.sym(T.Touches(), a, Nil{}, e) : E(T.Both(_, f(ws)(v)), f(ws)(v))
  {==}

def skips.if(y: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +dd: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +x: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +v: Mm.Buffers, +z: U32, +p: R.Is(t, vs, v, z), +e: {U32.is_ne(z, 0) == y : Bool}, +tt: Yes(Ts.Exp.total(t)), +fa: {Ts.Code.sets(a, m) == Some{x} : Ts.Masks()}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()},
  ha: Ts.Quiet(a, k, i, x, vs, v), hb: Ts.Quiet(b, k, i, n, vs, v)) -> Skips(t, a, b, d, dd, k, i, n, vs, v):
  match y ha hb:
    case True{} Tuple{+ws, Tuple{+r, Tuple{+q, +g}}} _:
      (ws, (R.if.yes(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(a, k, i, vs, v), d, k, i, ws, v, r, {==})),
        (Ts.move(n, x, vs, ws, q, Ts.sets.thru(b, x, n, vs, fb), Ts.sets.thru(b, x, n, ws, fb)), (g,
          (%Equal.sym(Mu(), Me.Exp.eval(t, 0, vs, v), Some{z}, p) : E(T.Both(T.Exp.touches(t, 0, vs, v), T.Next(_, z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))))), T.Code.touches(dd, 0, k, i, ws, v));
            (%Equal.sym(T.Touches(), T.Exp.touches(t, 0, vs, v), Nil{}, none(t, vs, v, tt)) : E(T.Both(_, T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds)))), T.Code.touches(dd, 0, k, i, ws, v));
              (%Equal.sym(Bool, U32.is_ne(z, 0), True{}, e) : E(T.Both(Bool.pick(T.Touches(), _, T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), _, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))), T.Code.touches(dd, 0, k, i, ws, v));
                rest.of(T.Code.touches(a, 0, k, i, vs, v), Nil{}, R.Run(a, k, i, vs, v), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds), ws, v, sets(a, k, i, m, x, vs, v, fa), r))))))))
    case False{} _ Tuple{+ws, Tuple{+r, Tuple{+q, +g}}}:
      (ws, (R.if.no(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(b, k, i, vs, v), d, k, i, ws, v, r, {==})),
        (q, (g,
          (%Equal.sym(Mu(), Me.Exp.eval(t, 0, vs, v), Some{z}, p) : E(T.Both(T.Exp.touches(t, 0, vs, v), T.Next(_, z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))))), T.Code.touches(dd, 0, k, i, ws, v));
            (%Equal.sym(T.Touches(), T.Exp.touches(t, 0, vs, v), Nil{}, none(t, vs, v, tt)) : E(T.Both(_, T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds)))), T.Code.touches(dd, 0, k, i, ws, v));
              (%Equal.sym(Bool, U32.is_ne(z, 0), False{}, e) : E(T.Both(Bool.pick(T.Touches(), _, T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), _, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))), T.Code.touches(dd, 0, k, i, ws, v));
                rest.of(T.Code.touches(b, 0, k, i, vs, v), Nil{}, R.Run(b, k, i, vs, v), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds), ws, v, sets(b, k, i, x, n, vs, v, fb), r))))))))

def skips.of(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +dd: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +x: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +v: Mm.Buffers, +tt: Yes(Ts.Exp.total(t)), +fa: {Ts.Code.sets(a, m) == Some{x} : Ts.Masks()}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()}, p: Sigma<&2, &2, U32, z => R.Is(t, vs, v, z)>,
  ha: Ts.Quiet(a, k, i, x, vs, v), hb: Ts.Quiet(b, k, i, n, vs, v)) -> Skips(t, a, b, d, dd, k, i, n, vs, v):
  match p:
    case Tuple{+z, +h}:
      skips.if(U32.is_ne(z, 0), t, a, b, d, dd, k, i, m, x, n, vs, v, z, h, {==}, tt, fa, fb, ha, hb)

def skips(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +dd: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +x: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +v: Mm.Buffers, +ok: Yes(Ts.Exp.total(t)), +fa: {Ts.Code.sets(a, m) == Some{x} : Ts.Masks()}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()}, +full: Gt.Full(vs)) ->
  Skips(t, a, b, d, dd, k, i, n, vs, v):
  skips.of(t, a, b, d, dd, k, i, m, x, n, vs, v, ok, fa, fb, Ts.total(t, vs, v, ok, full), Ts.sets(a, k, i, m, x, vs, v, fa, full), Ts.sets(b, k, i, x, n, vs, v, fb, full))

def skipped(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +dd: Sh.Code, +k: U32, +i: U32, +y: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, y) == Ts.Only(us, y) : Vs()}, +run: {R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == Some{s} : R.End()},
  h1: Skips(t, a, b, d, dd, k, i, y, vs, v), h2: Skips(t, a, b, d, dd, k, i, y, us, v),
  g: @+ws: Vs() -> @+xs: Vs() -> @+e: {Ts.Only(ws, y) == Ts.Only(xs, y) : Vs()} -> @+f1: Gt.Full(ws) -> @+f2: Gt.Full(xs) -> @+r: {R.Run(d, k, i, ws, v) == Some{s} : R.End()} -> E(T.Code.touches(dd, 0, k, i, ws, v), T.Code.touches(dd, 0, k, i, xs, v))) -> E(T.Both(T.Exp.touches(t, 0, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))))), T.Both(T.Exp.touches(t, 0, us, v), T.Next(Me.Exp.eval(t, 0, us, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds)))))):
  match h1 h2:
    case Tuple{+ws, Tuple{+e1, Tuple{+q1, Tuple{+f1, +t1}}}} Tuple{+xs, Tuple{+e2, Tuple{+q2, Tuple{+f2, +t2}}}}:
      K.trans3(T.Touches(), T.Both(T.Exp.touches(t, 0, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))))), T.Code.touches(dd, 0, k, i, ws, v), T.Code.touches(dd, 0, k, i, xs, v), T.Both(T.Exp.touches(t, 0, us, v), T.Next(Me.Exp.eval(t, 0, us, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))))), t1,
        g(ws)(xs)(K.trans3(Vs(), Ts.Only(ws, y), Ts.Only(vs, y), Ts.Only(us, y), Ts.Only(xs, y), Equal.sym(Vs(), Ts.Only(vs, y), Ts.Only(ws, y), q1), q, q2))(f1)(f2)(Equal.trans(R.End(), R.Run(d, k, i, ws, v), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), R.Run(d, k, i, ws, v), e1), run)),
        Equal.sym(T.Touches(), T.Both(T.Exp.touches(t, 0, us, v), T.Next(Me.Exp.eval(t, 0, us, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(dd, 0, k, i, ws, ds))))), T.Code.touches(dd, 0, k, i, xs, v), t2))

# Code
# ----

# LEMMA: two runs of c that begin with the same values in the variables of m, and the same buffers, touch the same words
def alike(c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +f: {Ts.Code.flow(c, m) == Some{n} : Ts.Masks()}, +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Vs()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> E(T.Code.touches(c, 0, k, i, vs, v), T.Code.touches(c, 0, k, i, us, v)):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, True{})
      +ok = Ts.when.l(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f)
      X.given(U32, Me.St, E(T.Code.touches(Sh.Code.set{w, e, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.set{w, e, d}, 0, k, i, us, v)), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v), s, run, x => p => r =>
        next(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v), Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x => T.Code.touches(d, 0, k, i, Me.With(U32, vs, w, 0, x), v), x => T.Code.touches(d, 0, k, i, Me.With(U32, us, w, 0, x), v), x, exp(e, m, vs, us, v, ok, q), p, Ts.value(e, m, vs, us, v, x, ok, q, p),
          alike(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x), v, s, Ts.when.r(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f),
            K.trans3(Vs(), Ts.Only(Me.With(U32, vs, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(vs, m), w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.Only(Me.With(U32, us, w, 0, x), m1),
            Ts.with(vs, m, w, 0, True{}, x), Equal.cong(Vs(), Vs(), z => Ts.Only(Me.With(U32, z, w, 0, x), m1), Ts.Only(vs, m), Ts.Only(us, m), q),
            Equal.sym(Vs(), Ts.Only(Me.With(U32, us, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.with(us, m, w, 0, True{}, x))),
            Ts.full.with(vs, w, x, fv), Ts.full.with(us, w, x, fu), r)))
    case Sh.Code.put{+b, +a, +e, +d}:
      +ok = Ts.when.l(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Ts.Code.flow(d, m), n, f)
      X.given(U32, Me.St, E(T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, us, v)), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, run, j => p => r =>
        X.given(U32, Me.St, E(T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, us, v)), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, E(T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.put{b, a, e, d}, 0, k, i, us, v)), Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, cs => w => r3 =>
            both(T.Exp.touches(a, 0, vs, v), T.Both(T.Exp.touches(e, 0, vs, v), T.Next(Me.Exp.eval(a, 0, vs, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), T.Exp.touches(a, 0, us, v), T.Both(T.Exp.touches(e, 0, us, v), T.Next(Me.Exp.eval(a, 0, us, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, us, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))})), exp(a, m, vs, us, v, K.and.l(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok), q),
              next(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v), Me.Exp.eval(a, 0, vs, v), Me.Exp.eval(a, 0, us, v), +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, +j => Con{T.Touch{True{}, b, j}, T.Next(Me.Exp.eval(e, 0, us, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)))}, j, exp(e, m, vs, us, v, K.and.r(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok), q), p, Ts.value(a, m, vs, us, v, j, K.and.l(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok), q, p),
                both([T.Touch{True{}, b, j}], T.Next(Me.Exp.eval(e, 0, vs, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), [T.Touch{True{}, b, j}], T.Next(Me.Exp.eval(e, 0, us, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))), {==},
                  next(Nil{}, Nil{}, Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, Me.Write(v, b, j, x)), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), x, {==}, p2, Ts.value(e, m, vs, us, v, x, K.and.r(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok), q, p2),
                    (%Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(v, b, j, x), Some{cs}, w) : E(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)), T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, _), ws => cs => T.Code.touches(d, 0, k, i, ws, cs))); alike(d, k, i, m, n, vs, us, cs, s, Ts.when.r(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Ts.Code.flow(d, m), n, f), q, fv, fu, r3)))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      Ts.way(Ts.Exp.reads(t, m), E(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v)), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)))), Ts.When(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)))), n, f,
        ok => g => X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v)), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y))), n, g, x => fa1 => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v)), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)), n, g2, y => fb => fd =>
            X.given(U32, Me.St, E(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v)), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => p => r =>
              next(T.Exp.touches(t, 0, vs, v), T.Exp.touches(t, 0, us, v), Me.Exp.eval(t, 0, vs, v), Me.Exp.eval(t, 0, us, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), z, exp(t, m, vs, us, v, ok, q), p, Ts.value(t, m, vs, us, v, z, ok, q, p),
                C.ran(E(T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)))), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
                  after(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), Ts.Mask.meet(x, y), ws, u,
                    pick(U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, h, ha => alike(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa1, q, fv, fu, ha), hb => alike(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)), h,
                    Ts.fork(U32.is_ne(z, 0), x, y, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v), Me.St{ws, u}, h, ha => Ts.same(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa1, q, fv, fu, ha), hb => Ts.same(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)),
                    xs => q2 => fw => fx => alike(d, k, i, Ts.Mask.meet(x, y), n, ws, xs, u, s, fd, q2, fw, fx, r2))))))),
        g => X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v)), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)), n, Ts.when.r(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g), x => fa1 => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.if{t, a, b, d}, 0, k, i, us, v)), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y), n, g2, y => fb => fd =>
            (+tt = Ts.when.l(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g);
              +q1 = Ts.move(x, m, vs, us, q, Ts.sets.thru(a, m, x, vs, fa1), Ts.sets.thru(a, m, x, us, fa1));
              skipped(t, a, b, d, d, k, i, y, vs, us, v, s, Ts.move(y, x, vs, us, q1, Ts.sets.thru(b, x, y, vs, fb), Ts.sets.thru(b, x, y, us, fb)), run,
                skips(t, a, b, d, d, k, i, m, x, y, vs, v, tt, fa1, fb, fv), skips(t, a, b, d, d, k, i, m, x, y, us, v, tt, fa1, fb, fu),
                ws => xs => e => f1 => f2 => r => alike(d, k, i, y, n, ws, xs, v, s, fd, e, f1, f2, r))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +ok = Ts.when.l(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x)), n, f)
      X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, us, v)), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x), n, Ts.when.r(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x)), n, f), x => fc => fd =>
        X.given(U32, Me.St, E(T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, vs, v), T.Code.touches(Sh.Code.switch{e, cs, d}, 0, k, i, us, v)), Me.Exp.eval(e, 0, vs, v), z => R.Then(R.Run(cs, z, 0, vs, v), d, k, i), s, run, z => p => r =>
          next(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v), Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), +z => T.Both(T.Code.touches(cs, 0, z, 0, vs, v), T.After(R.Run(cs, z, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), +z => T.Both(T.Code.touches(cs, 0, z, 0, us, v), T.After(R.Run(cs, z, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), z, exp(e, m, vs, us, v, ok, q), p, Ts.value(e, m, vs, us, v, z, ok, q, p),
            C.ran(E(T.Both(T.Code.touches(cs, 0, z, 0, vs, v), T.After(R.Run(cs, z, 0, vs, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds))), T.Both(T.Code.touches(cs, 0, z, 0, us, v), T.After(R.Run(cs, z, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds)))), R.Run(cs, z, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
              after(T.Code.touches(cs, 0, z, 0, vs, v), T.Code.touches(cs, 0, z, 0, us, v), R.Run(cs, z, 0, vs, v), R.Run(cs, z, 0, us, v), ws => ds => T.Code.touches(d, 0, k, i, ws, ds), x, ws, u, alike(cs, z, 0, m, x, vs, us, v, Me.St{ws, u}, fc, q, fv, fu, h), h, Ts.same(cs, z, 0, m, x, vs, us, v, Me.St{ws, u}, fc, q, fv, fu, h),
                xs => q2 => fw => fx => alike(d, k, i, x, n, ws, xs, u, s, fd, q2, fw, fx, r2))))))
    case Sh.Code.case{+a, +rest}:
      X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Sh.Code.case{a, rest}, 0, k, i, vs, v), T.Code.touches(Sh.Code.case{a, rest}, 0, k, i, us, v)), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(rest, m), y => Some{Ts.Mask.meet(x, y)}), n, f, x => fa => g =>
        X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Sh.Code.case{a, rest}, 0, k, i, vs, v), T.Code.touches(Sh.Code.case{a, rest}, 0, k, i, us, v)), Ts.Code.flow(rest, m), y => Some{Ts.Mask.meet(x, y)}, n, g, y => fb => e =>
          pick(U32.is_eq(i, k), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(rest, 0, k, U32.inc(i), vs, v), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(rest, 0, k, U32.inc(i), us, v), R.Run(a, k, i, vs, v), R.Run(rest, k, U32.inc(i), vs, v), s, run,
            ha => alike(a, k, i, m, x, vs, us, v, s, fa, q, fv, fu, ha), hb => alike(rest, k, U32.inc(i), m, y, vs, us, v, s, fb, q, fv, fu, hb))))

# One code after another
# ----------------------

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

def Then(+q0: Sh.Code, +k: U32, +i: U32, +n: Ts.Mask(), s: Me.St) -> Type:
  match s:
    case Me.St{+ws, +u}:
      @+xs: Vs() -> @+q: {Ts.Only(ws, n) == Ts.Only(xs, n) : Vs()} -> @+a: Gt.Full(ws) -> @+b: Gt.Full(xs) -> E(T.Code.touches(q0, 0, k, i, ws, u), T.Code.touches(q0, 0, k, i, xs, u))

# as way of turn_same.bend, for any type
def way(b: Bool, -G: Type, +A: Ts.Masks(), +B: Ts.Masks(), +n: Ts.Mask(), h: {Bool.pick(Ts.Masks(), b, A, B) == Some{n} : Ts.Masks()}, f: @+p: Yes(b) -> @+q: {A == Some{n} : Ts.Masks()} -> G, g: @+q: {B == Some{n} : Ts.Masks()} -> G) -> G:
  match b:
    case True{}:
      f({==})(h)
    case False{}:
      g(h)

def then.at(+q0: Sh.Code, +k: U32, +i: U32, +n: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, z0: Then(q0, k, i, n, Me.St{vs, v}), +q: {Ts.Only(vs, n) == Ts.Only(us, n) : Vs()}, +fv: Gt.Full(vs), +fu: Gt.Full(us)) -> E(T.Code.touches(q0, 0, k, i, vs, v), T.Code.touches(q0, 0, k, i, us, v)):
  z0(us)(q)(fv)(fu)

def end(+q0: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +f: {Some{m} == Some{n} : Ts.Masks()}, +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Vs()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), e: {Me.St{vs, v} == s : Me.St}, z0: Then(q0, k, i, n, s)) -> E(T.Code.touches(q0, 0, k, i, vs, v), T.Code.touches(q0, 0, k, i, us, v)):
  then.at(q0, k, i, n, vs, us, v, (%Equal.sym(Me.St, Me.St{vs, v}, s, e) : Then(q0, k, i, n, _); z0), (%K.some.inj(Ts.Mask(), m, n, f) : {Ts.Only(vs, _) == Ts.Only(us, _) : Vs()}; q), fv, fu)

def seq(c: Sh.Code, +q0: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +fa: Yes(Flat(c)), +f: {Ts.Code.flow(c, m) == Some{n} : Ts.Masks()}, +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Vs()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}, z0: Then(q0, k, i, n, s)) -> E(T.Code.touches(Ks.Seq(c, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(c, q0), 0, k, i, us, v)):
  match c:
    case Sh.Code.end{}:
      end(q0, k, i, m, n, vs, us, v, s, f, q, fv, fu, K.some.inj(Me.St, Me.St{vs, v}, s, run), z0)
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, True{})
      +ok = Ts.when.l(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f)
      X.given(U32, Me.St, E(T.Code.touches(Ks.Seq(Sh.Code.set{w, e, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.set{w, e, d}, q0), 0, k, i, us, v)), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v), s, run, x => p => r =>
        next(T.Exp.touches(e, 0, vs, v), T.Exp.touches(e, 0, us, v), Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x => T.Code.touches(Ks.Seq(d, q0), 0, k, i, Me.With(U32, vs, w, 0, x), v), x => T.Code.touches(Ks.Seq(d, q0), 0, k, i, Me.With(U32, us, w, 0, x), v), x, exp(e, m, vs, us, v, ok, q), p, Ts.value(e, m, vs, us, v, x, ok, q, p),
          seq(d, q0, k, i, m1, n, Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x), v, s, fa, Ts.when.r(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f),
            K.trans3(Vs(), Ts.Only(Me.With(U32, vs, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(vs, m), w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.Only(Me.With(U32, us, w, 0, x), m1),
            Ts.with(vs, m, w, 0, True{}, x), Equal.cong(Vs(), Vs(), z => Ts.Only(Me.With(U32, z, w, 0, x), m1), Ts.Only(vs, m), Ts.Only(us, m), q),
            Equal.sym(Vs(), Ts.Only(Me.With(U32, us, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.with(us, m, w, 0, True{}, x))),
            Ts.full.with(vs, w, x, fv), Ts.full.with(us, w, x, fu), r, z0)))
    case Sh.Code.if{+t, +a, +b, +d}:
      way(Ts.Exp.reads(t, m), Then(q0, k, i, n, s) -> E(T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, us, v)), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)))), Ts.When(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)))), n, f,
        ok => g => z0 => X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, us, v)), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y))), n, g, x => fa1 => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, us, v)), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)), n, g2, y => fb => fd =>
            X.given(U32, Me.St, E(T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, us, v)), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => p => r =>
              next(T.Exp.touches(t, 0, vs, v), T.Exp.touches(t, 0, us, v), Me.Exp.eval(t, 0, vs, v), Me.Exp.eval(t, 0, us, v), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(Ks.Seq(d, q0), 0, k, i, ws, ds))), z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(Ks.Seq(d, q0), 0, k, i, ws, ds))), z, exp(t, m, vs, us, v, ok, q), p, Ts.value(t, m, vs, us, v, z, ok, q, p),
                C.ran(E(T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => T.Code.touches(Ks.Seq(d, q0), 0, k, i, ws, ds))), T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(Ks.Seq(d, q0), 0, k, i, ws, ds)))), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
                  after(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v)), Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v)), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws => ds => T.Code.touches(Ks.Seq(d, q0), 0, k, i, ws, ds), Ts.Mask.meet(x, y), ws, u,
                    pick(U32.is_ne(z, 0), T.Code.touches(a, 0, k, i, vs, v), T.Code.touches(b, 0, k, i, vs, v), T.Code.touches(a, 0, k, i, us, v), T.Code.touches(b, 0, k, i, us, v), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, h, ha => alike(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa1, q, fv, fu, ha), hb => alike(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)), h,
                    Ts.fork(U32.is_ne(z, 0), x, y, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v), Me.St{ws, u}, h, ha => Ts.same(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa1, q, fv, fu, ha), hb => Ts.same(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)),
                    xs => q2 => fw => fx => seq(d, q0, k, i, Ts.Mask.meet(x, y), n, ws, xs, u, s, fa, fd, q2, fw, fx, r2, z0))))))),
        g => z0 => X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, us, v)), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)), n, Ts.when.r(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g), x => fa1 => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), E(T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.if{t, a, b, d}, q0), 0, k, i, us, v)), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y), n, g2, y => fb => fd =>
            (+tt = Ts.when.l(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g);
              +q1 = Ts.move(x, m, vs, us, q, Ts.sets.thru(a, m, x, vs, fa1), Ts.sets.thru(a, m, x, us, fa1));
              skipped(t, a, b, d, Ks.Seq(d, q0), k, i, y, vs, us, v, s, Ts.move(y, x, vs, us, q1, Ts.sets.thru(b, x, y, vs, fb), Ts.sets.thru(b, x, y, us, fb)), run,
                skips(t, a, b, d, Ks.Seq(d, q0), k, i, m, x, y, vs, v, tt, fa1, fb, fv), skips(t, a, b, d, Ks.Seq(d, q0), k, i, m, x, y, us, v, tt, fa1, fb, fu),
                ws => xs => e => f1 => f2 => r => seq(d, q0, k, i, y, n, ws, xs, v, s, fa, fd, e, f1, f2, r, z0))))))(z0)
    case Sh.Code.put{+b, +x, +y, +d}:
      K.ff(E(T.Code.touches(Ks.Seq(Sh.Code.put{b, x, y, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.put{b, x, y, d}, q0), 0, k, i, us, v)), fa)
    case Sh.Code.switch{+e, +cs, +d}:
      K.ff(E(T.Code.touches(Ks.Seq(Sh.Code.switch{e, cs, d}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.switch{e, cs, d}, q0), 0, k, i, us, v)), fa)
    case Sh.Code.case{+a, +rest}:
      K.ff(E(T.Code.touches(Ks.Seq(Sh.Code.case{a, rest}, q0), 0, k, i, vs, v), T.Code.touches(Ks.Seq(Sh.Code.case{a, rest}, q0), 0, k, i, us, v)), fa)

# The turn
# --------

def Low() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def Ops() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

def Last() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Mid() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Low(), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}

# as tested.no of turn_same.bend
def tested.no(+ws: Vs(), +u: Mm.Buffers, +k: U32, +a: R.Is(Low(), ws, u, k), +l: {U32.is_lt(k, 6) == False{} : Bool}) -> E(T.Code.touches(Last(), 0, 0, 0, ws, u), T.Code.touches(Ts.No(), 0, 0, 0, ws, u)):
  +e = {R.bin(Sh.Bin.lt{}, Low(), Ma.K(6), ws, u, k, 6, 0, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 6), False{}, l) : {Some{Me.Bit(_)} == Some{0} : Mu()}; {==})) : R.Is(Ma.Lt(Low(), Ma.K(6)), ws, u, 0)}
  %Equal.sym(Mu(), Me.Exp.eval(Ma.Lt(Low(), Ma.K(6)), 0, ws, u), Some{0}, e) : E(T.Next(_, z => T.Both(Bool.pick(T.Touches(), U32.is_ne(z, 0), T.Code.touches(Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, 0, 0, 0, ws, u), T.Code.touches(Mid(), 0, 0, 0, ws, u)), T.After(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}, 0, 0, ws, u), R.Run(Mid(), 0, 0, ws, u)), xs => ds => T.Code.touches(Ks.Turn.tail(), 0, 0, 0, xs, ds)))), T.Code.touches(Ts.No(), 0, 0, 0, ws, u))
  {==}

# the code after the operation k: no test
def rest(+k: U32, +ws: Vs(), +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +l: {U32.is_lt(k, 6) == False{} : Bool}, +a: R.Is(Low(), ws, u, k), +q: {Ts.Only(ws, Ts.Seen()) == Ts.Only(xs, Ts.Seen()) : Vs()}, +f1: Gt.Full(ws), +f2: Gt.Full(xs), run: {R.Run(Last(), 0, 0, ws, u) == Some{s} : R.End()}) -> E(T.Code.touches(Last(), 0, 0, 0, ws, u), T.Code.touches(Last(), 0, 0, 0, xs, u)):
  K.trans3(T.Touches(), T.Code.touches(Last(), 0, 0, 0, ws, u), T.Code.touches(Ts.No(), 0, 0, 0, ws, u), T.Code.touches(Ts.No(), 0, 0, 0, xs, u), T.Code.touches(Last(), 0, 0, 0, xs, u), tested.no(ws, u, k, a, l),
    alike(Ts.No(), 0, 0, Ts.Seen(), Ts.Ends(Ts.Code.flow(Ts.No(), Ts.Seen())), ws, xs, u, s, Ts.flow.no(), q, f1, f2, Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, ws, u), R.Run(Last(), 0, 0, ws, u), Some{s}, Equal.sym(R.End(), R.Run(Last(), 0, 0, ws, u), R.Run(Ts.No(), 0, 0, ws, u), Ts.tested.no(ws, u, k, a, l)), run)),
    Equal.sym(T.Touches(), T.Code.touches(Last(), 0, 0, 0, xs, u), T.Code.touches(Ts.No(), 0, 0, 0, xs, u), tested.no(xs, u, k, Ts.value(Low(), Ts.Seen(), ws, xs, u, k, {==}, q, a), l)))

def sw(+k: U32, +ws: Vs(), +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +l: {U32.is_lt(k, 6) == False{} : Bool}, +p: R.Is(Low(), ws, u, k), +q: {Ts.Only(ws, Ts.Seen()) == Ts.Only(xs, Ts.Seen()) : Vs()}, +f1: Gt.Full(ws), +f2: Gt.Full(xs), run: {R.Run(Ks.Turn.sw(), 0, 0, ws, u) == Some{s} : R.End()}) -> E(T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, u), T.Code.touches(Ks.Turn.sw(), 0, 0, 0, xs, u)):
  +r = {(%p : {Maybe.bind(&2, U32, Me.St, _, k => R.Then(R.Run(Ops(), k, 0, ws, u), Last(), 0, 0)) == Some{s} : R.End()}; run) : {R.Then(R.Run(Ops(), k, 0, ws, u), Last(), 0, 0) == Some{s} : R.End()}}
  next(T.Exp.touches(Low(), 0, ws, u), T.Exp.touches(Low(), 0, xs, u), Me.Exp.eval(Low(), 0, ws, u), Me.Exp.eval(Low(), 0, xs, u), +z => T.Both(T.Code.touches(Ops(), 0, z, 0, ws, u), T.After(R.Run(Ops(), z, 0, ws, u), us => ds => T.Code.touches(Last(), 0, 0, 0, us, ds))), +z => T.Both(T.Code.touches(Ops(), 0, z, 0, xs, u), T.After(R.Run(Ops(), z, 0, xs, u), us => ds => T.Code.touches(Last(), 0, 0, 0, us, ds))), k, {==}, p, Ts.value(Low(), Ts.Seen(), ws, xs, u, k, {==}, q, p),
    C.ran(E(T.Both(T.Code.touches(Ops(), 0, k, 0, ws, u), T.After(R.Run(Ops(), k, 0, ws, u), us => ds => T.Code.touches(Last(), 0, 0, 0, us, ds))), T.Both(T.Code.touches(Ops(), 0, k, 0, xs, u), T.After(R.Run(Ops(), k, 0, xs, u), us => ds => T.Code.touches(Last(), 0, 0, 0, us, ds)))), R.Run(Ops(), k, 0, ws, u), us => ds => R.Run(Last(), 0, 0, us, ds), s, r, +us => +ds => +h => +r2 =>
      after(T.Code.touches(Ops(), 0, k, 0, ws, u), T.Code.touches(Ops(), 0, k, 0, xs, u), R.Run(Ops(), k, 0, ws, u), R.Run(Ops(), k, 0, xs, u), us => ds => T.Code.touches(Last(), 0, 0, 0, us, ds), Ts.Seen(), us, ds, alike(Ops(), k, 0, Ts.Seen(), Ts.Seen(), ws, xs, u, Me.St{us, ds}, Ts.flow.ops(), q, f1, f2, h), h, Ts.same(Ops(), k, 0, Ts.Seen(), Ts.Seen(), ws, xs, u, Me.St{us, ds}, Ts.flow.ops(), q, f1, f2, h),
        +zs => +q2 => +g1 => +g2 => rest(k, us, zs, ds, s, l, Equal.trans(Mu(), Me.Exp.eval(Low(), 0, us, ds), Me.Exp.eval(Low(), 0, ws, u), Some{k}, Equal.cong(Mu(), Mu(), z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, us, Ma.Code(), 0), Me.At(U32, ws, Ma.Code(), 0), Ts.stays(Ops(), k, 0, Ma.Code(), ws, u, Me.St{us, ds}, {==}, h)), p), q2, g1, g2, r2))))

# such a jump is no test
def more(+c: U32, h: Sp.Springs(c)) -> {U32.is_lt(U32.and(c, 127), 6) == False{} : Bool}:
  match h:
    case Inl{+e}:
      %Equal.sym(U32, c, 66, U32p.u32.eq(c, 66, e)) : {U32.is_lt(U32.and(_, 127), 6) == False{} : Bool}
      {==}
    case Inr{Inl{+e}}:
      %Equal.sym(U32, U32.and(c, 127), 63, U32p.u32.eq(U32.and(c, 127), 63, e)) : {U32.is_lt(_, 6) == False{} : Bool}
      {==}
    case Inr{Inr{+e}}:
      %Equal.sym(U32, U32.and(c, 127), 64, U32p.u32.eq(U32.and(c, 127), 64, e)) : {U32.is_lt(_, 6) == False{} : Bool}
      {==}

def sw.at(+v: Mm.Buffers, +pc: U32, +ws: Vs(), +xs: Vs(), +u: Mm.Buffers, +s: Me.St, +k: U32, +r: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +sp: Sp.Springs(U32.and(k, 255)), h: Sp.Headed(v, pc, ws), +q: {Ts.Only(ws, Ts.Seen()) == Ts.Only(xs, Ts.Seen()) : Vs()}, +f1: Gt.Full(ws), +f2: Gt.Full(xs), run: {R.Run(Ks.Turn.sw(), 0, 0, ws, u) == Some{s} : R.End()}) -> E(T.Code.touches(Ks.Turn.sw(), 0, 0, 0, ws, u), T.Code.touches(Ks.Turn.sw(), 0, 0, 0, xs, u)):
  match h:
    case Tuple{+k2, Tuple{+r2, +c}}:
      sw(U32.and(U32.and(k2, 255), 127), ws, xs, u, s, more(U32.and(k2, 255), Sp.same.word(v, pc, k, k2, r, r2, sp)), Ov.code.is(ws, u, U32.and(k2, 255), c), q, f1, f2, run)

# LEMMA. The word k at pc is that of such a jump, and the run of vs ends
def turn(+vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +pc: U32, +k: U32, +q: {Ts.Only(vs, Ts.Kept()) == Ts.Only(us, Ts.Kept()) : Vs()}, +fv: Gt.Full(vs), +fu: Gt.Full(us), +full: La.Fits(vs), +hp: La.V(vs, Ma.Pc(), pc), +r0: {Me.Read(v, 3, pc) == Some{k} : Mu()}, +sp: Sp.Springs(U32.and(k, 255)), run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> E(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), T.Code.touches(Ma.Turn(), 0, 0, 0, us, v)):
  C.ran(E(T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v), T.Code.touches(Ma.Turn(), 0, 0, 0, us, v)), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Ks.Turn.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    +ws => +u => +h => +r => seq(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, Ts.Kept(), Ts.Seen(), vs, us, v, Me.St{ws, u}, {==}, Ts.flow.head(), q, fv, fu, h, +xs => +q2 => +f1 => +f2 => sw.at(v, pc, ws, xs, u, s, k, r0, sp, Sp.headed(vs, v, pc, ws, u, full, hp, h), q2, f1, f2, r)))
