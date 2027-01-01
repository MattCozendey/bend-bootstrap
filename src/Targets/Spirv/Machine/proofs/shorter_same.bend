import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ./together.bend as T
import ./together_step.bend as St
import ./together_exp.bend as Xt
import ./together_same.bend as Sm
import ./loose_same.bend as Lo
import ./may_loose.bend as Ls

# What code means on shorter buffers
# ==================================
#
# z has the same words as m, but for the word 34 of control, where the program has how many pages there are. A buffer of m may be shorter: then a run on z may go on where the one on m has no next step. LAW code: when the run on z
# does not read the word 34, the one on m does not either, and it ends with the same variables or not at all.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Off(b: Bool) -> Data:
  {b == False{} : Bool}

def Mu() -> Data:
  Maybe<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

def Calm(ts: T.Touches()) -> Data:
  Off(Ls.Touches.pages(ts))

# No read of the word 34
# ----------------------

def or.l(a: Bool, -b: Bool, h: Off(a || b)) -> Off(a):
  match a:
    case True{}:
      h
    case False{}:
      {==}

def or.r(a: Bool, -b: Bool, h: Off(a || b)) -> Off(b):
  match a:
    case True{}:
      K.ft(Off(b), h)
    case False{}:
      h

def or.i(a: Bool, -b: Bool, h: Off(a), g: Off(b)) -> Off(a || b):
  match a:
    case True{}:
      h
    case False{}:
      g

def calm.l(xs: T.Touches(), -ys: T.Touches(), +h: Calm(T.Both(xs, ys))) -> Calm(xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      or.i(Ls.Touch.pages(x), Ls.Touches.pages(rest), or.l(Ls.Touch.pages(x), Ls.Touches.pages(T.Both(rest, ys)), h), calm.l(rest, ys, or.r(Ls.Touch.pages(x), Ls.Touches.pages(T.Both(rest, ys)), h)))

def calm.r(xs: T.Touches(), -ys: T.Touches(), h: Calm(T.Both(xs, ys))) -> Calm(ys):
  match xs:
    case Nil{}:
      h
    case Con{+x, +rest}:
      calm.r(rest, ys, or.r(Ls.Touch.pages(x), Ls.Touches.pages(T.Both(rest, ys)), h))

def calm.i(xs: T.Touches(), -ys: T.Touches(), +h: Calm(xs), +g: Calm(ys)) -> Calm(T.Both(xs, ys)):
  match xs:
    case Nil{}:
      g
    case Con{+x, +rest}:
      or.i(Ls.Touch.pages(x), Ls.Touches.pages(T.Both(rest, ys)), or.l(Ls.Touch.pages(x), Ls.Touches.pages(rest), h), calm.i(rest, ys, or.r(Ls.Touch.pages(x), Ls.Touches.pages(rest), h), g))

# The same words
# --------------

def If(s: Bool, A: Data) -> Data:
  match s:
    case True{}:
      Unit
    case False{}:
      A

def Agree(ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{T.Touch{+w, +b, +i}, rest}:
      K.P2(If(Ls.Touch.pages(T.Touch{w, b, i}), Lo.One(w, b, i, m, z)), Agree(rest, m, z))

def if.off(s: Bool, -A: Data, e: Off(s), h: If(s, A)) -> A:
  match s:
    case True{}:
      K.ft(A, e)
    case False{}:
      h

def agree.at(ts: T.Touches(), +w: Bool, +b: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, h: Agree(ts, m, z), g: St.In(T.Touch{w, b, i}, ts), +n: Off(Ls.Touch.pages(T.Touch{w, b, i}))) -> Lo.One(w, b, i, m, z):
  match ts h g:
    case Nil{} _ x:
      Empty.absurd(Lo.One(w, b, i, m, z), x)
    case Con{T.Touch{+v, +c, +j}, rest} Tuple{a, _} Inl{+e}:
      if.off(Ls.Touch.pages(T.Touch{w, b, i}), Lo.One(w, b, i, m, z), n, (%Equal.sym(T.Touch, T.Touch{w, b, i}, T.Touch{v, c, j}, e) : If(Ls.Touch.pages(_), Lo.One(Lo.Way(_), Sm.Buf(_), Sm.Place(_), m, z)); a))
    case Con{T.Touch{+v, +c, +j}, rest} Tuple{_, r} Inr{x}:
      agree.at(rest, w, b, i, m, z, r, x, n)

def if.write(s: Bool, +w: Bool, +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, +x: U32, +m2: Mm.Buffers, +z2: Mm.Buffers, +c: U32, +i: U32, h: If(s, Lo.One(w, c, i, m, z)), +p: Sm.Wrote(m, b, j, x, m2), +q: Sm.Wrote(z, b, j, x, z2)) -> If(s, Lo.One(w, c, i, m2, z2)):
  match s:
    case True{}:
      Unit{}
    case False{}:
      Lo.one.write(w, m, z, b, j, x, m2, z2, c, i, h, p, q)

def agree.write(ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, +x: U32, +m2: Mm.Buffers, +z2: Mm.Buffers, h: Agree(ts, m, z), +p: Sm.Wrote(m, b, j, x, m2), +q: Sm.Wrote(z, b, j, x, z2)) -> Agree(ts, m2, z2):
  match ts h:
    case Nil{} _:
      Unit{}
    case Con{T.Touch{+w, +c, +i}, rest} Tuple{a, r}:
      (if.write(Ls.Touch.pages(T.Touch{w, c, i}), w, m, z, b, j, x, m2, z2, c, i, a, p, q), agree.write(rest, m, z, b, j, x, m2, z2, r, p, q))

# Expressions
# -----------

def Ev(+r: Mu(), +q: Mu()) -> Data:
  Lo.Alt({r == None{} : Mu()}, {r == q : Mu()})

def bind.none(-f: U32 -> Mu(), r: Mu()) -> {Maybe.bind(&2, U32, U32, r, _ => None{}) == None{} : Mu()}:
  match r:
    case None{}:
      {==}
    case Some{_}:
      {==}

def ev.bind(r: Mu(), +q: Mu(), -f: U32 -> Mu(), -g: U32 -> Mu(), a: Ev(r, q), k: @+x: U32 -> Ev(f(x), g(x))) -> Ev(Maybe.bind(&2, U32, U32, r, f), Maybe.bind(&2, U32, U32, q, g)):
  match r a:
    case None{} _:
      Inl{{==}}
    case Some{+x} Inl{e}:
      K.none.some(U32, Ev(f(x), Maybe.bind(&2, U32, U32, q, g)), x, Equal.sym(Mu(), Some{x}, None{}, e))
    case Some{+x} Inr{e}:
      %e : Ev(f(x), Maybe.bind(&2, U32, U32, _, g))
      k(x)

def Ex(+tm: T.Touches(), +r: Mu(), +q: Mu()) -> Data:
  K.P2(Calm(tm), Ev(r, q))

# a word that is read
def read(r: Mu(), +q: Mu(), +b: U32, +ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +tm: T.Touches(), +tz: T.Touches(), +c: Calm(tm), e: Ev(r, q), h: Calm(T.Both(tz, T.Next(q, j => [T.Touch{False{}, b, j}]))), s: Xt.Subs(T.Both(tm, T.Next(r, j => [T.Touch{False{}, b, j}])), ts), +a: Agree(ts, m, z)) ->
  Ex(T.Both(tm, T.Next(r, j => [T.Touch{False{}, b, j}])), Maybe.bind(&2, U32, U32, r, j => Me.Read(m, b, j)), Maybe.bind(&2, U32, U32, q, j => Me.Read(z, b, j))):
  match r e:
    case None{} _:
      (calm.i(tm, Nil{}, c, {==}), Inl{{==}})
    case Some{+x} Inl{f}:
      K.none.some(U32, Ex(T.Both(tm, [T.Touch{False{}, b, x}]), Me.Read(m, b, x), Maybe.bind(&2, U32, U32, q, j => Me.Read(z, b, j))), x, Equal.sym(Mu(), Some{x}, None{}, f))
    case Some{+x} Inr{+f}:
      +g = {calm.r(tz, [T.Touch{False{}, b, x}], (%Equal.sym(Mu(), Some{x}, q, f) : Calm(T.Both(tz, T.Next(_, j => [T.Touch{False{}, b, j}]))); h)) : Calm([T.Touch{False{}, b, x}])}
      %f : Ex(T.Both(tm, [T.Touch{False{}, b, x}]), Me.Read(m, b, x), Maybe.bind(&2, U32, U32, _, j => Me.Read(z, b, j)))
      (calm.i(tm, [T.Touch{False{}, b, x}], c, g), agree.at(ts, False{}, b, x, m, z, a, K.p2.fst(St.In(T.Touch{False{}, b, x}, ts), Unit, Xt.subs.r(tm, [T.Touch{False{}, b, x}], ts, s)), or.l(Ls.Touch.pages(T.Touch{False{}, b, x}), False{}, g)))

def ex.calm(+tm: T.Touches(), +r: Mu(), +q: Mu(), h: Ex(tm, r, q)) -> Calm(tm):
  (a, _) = h
  a

def ex.ev(+tm: T.Touches(), +r: Mu(), +q: Mu(), h: Ex(tm, r, q)) -> Ev(r, q):
  (_, b) = h
  b

def exp(e: Sh.Exp, +n: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +h: Calm(T.Exp.touches(e, n, vs, z)), +s: Xt.Subs(T.Exp.touches(e, n, vs, m), ts), +a: Agree(ts, m, z)) -> Ex(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z)):
  match e:
    case Sh.Exp.k{+k}:
      ({==}, Inr{{==}})
    case Sh.Exp.var{+i}:
      ({==}, Inr{{==}})
    case Sh.Exp.lane{}:
      ({==}, Inr{{==}})
    case Sh.Exp.at{+b, +i}:
      read(Me.Exp.eval(i, n, vs, m), Me.Exp.eval(i, n, vs, z), b, ts, m, z, T.Exp.touches(i, n, vs, m), T.Exp.touches(i, n, vs, z),
        ex.calm(T.Exp.touches(i, n, vs, m), Me.Exp.eval(i, n, vs, m), Me.Exp.eval(i, n, vs, z), exp(i, n, vs, ts, m, z, calm.l(T.Exp.touches(i, n, vs, z), T.Next(Me.Exp.eval(i, n, vs, z), j => [T.Touch{False{}, b, j}]), h), Xt.subs.l(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, s), a)), ex.ev(T.Exp.touches(i, n, vs, m), Me.Exp.eval(i, n, vs, m), Me.Exp.eval(i, n, vs, z), exp(i, n, vs, ts, m, z, calm.l(T.Exp.touches(i, n, vs, z), T.Next(Me.Exp.eval(i, n, vs, z), j => [T.Touch{False{}, b, j}]), h), Xt.subs.l(T.Exp.touches(i, n, vs, m), T.Next(Me.Exp.eval(i, n, vs, m), j => [T.Touch{False{}, b, j}]), ts, s), a)), h, s, a)
    case Sh.Exp.op{+o, +x, +y}:
      +p = {exp(x, n, vs, ts, m, z, calm.l(T.Exp.touches(x, n, vs, z), T.Exp.touches(y, n, vs, z), h), Xt.subs.l(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), ts, s), a) : Ex(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z))}
      +q = {exp(y, n, vs, ts, m, z, calm.r(T.Exp.touches(x, n, vs, z), T.Exp.touches(y, n, vs, z), h), Xt.subs.r(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), ts, s), a) : Ex(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z))}
      (calm.i(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), ex.calm(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), p), ex.calm(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), q)),
        ev.bind(Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), d => Me.Bin.eval(o, c, d)), +c => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, z), d => Me.Bin.eval(o, c, d)), ex.ev(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), p),
          +c => ev.bind(Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), d => Me.Bin.eval(o, c, d), d => Me.Bin.eval(o, c, d), ex.ev(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), q), +d => Inr{{==}})))
    case Sh.Exp.ones{+x}:
      +p = {exp(x, n, vs, ts, m, z, h, s, a) : Ex(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z))}
      (ex.calm(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), p), ev.bind(Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), c => Some{Me.Ones(c)}, c => Some{Me.Ones(c)}, ex.ev(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), p), +c => Inr{{==}}))
    case Sh.Exp.pick{+c, +x, +y}:
      +hr = {calm.r(T.Exp.touches(c, n, vs, z), T.Both(T.Exp.touches(x, n, vs, z), T.Exp.touches(y, n, vs, z)), h) : Calm(T.Both(T.Exp.touches(x, n, vs, z), T.Exp.touches(y, n, vs, z)))}
      +sr = {Xt.subs.r(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), ts, s) : Xt.Subs(T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), ts)}
      +o = {exp(c, n, vs, ts, m, z, calm.l(T.Exp.touches(c, n, vs, z), T.Both(T.Exp.touches(x, n, vs, z), T.Exp.touches(y, n, vs, z)), h), Xt.subs.l(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), ts, s), a) : Ex(T.Exp.touches(c, n, vs, m), Me.Exp.eval(c, n, vs, m), Me.Exp.eval(c, n, vs, z))}
      +p = {exp(x, n, vs, ts, m, z, calm.l(T.Exp.touches(x, n, vs, z), T.Exp.touches(y, n, vs, z), hr), Xt.subs.l(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), ts, sr), a) : Ex(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z))}
      +q = {exp(y, n, vs, ts, m, z, calm.r(T.Exp.touches(x, n, vs, z), T.Exp.touches(y, n, vs, z), hr), Xt.subs.r(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), ts, sr), a) : Ex(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z))}
      (calm.i(T.Exp.touches(c, n, vs, m), T.Both(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m)), ex.calm(T.Exp.touches(c, n, vs, m), Me.Exp.eval(c, n, vs, m), Me.Exp.eval(c, n, vs, z), o), calm.i(T.Exp.touches(x, n, vs, m), T.Exp.touches(y, n, vs, m), ex.calm(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), p), ex.calm(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), q))),
        ev.bind(Me.Exp.eval(c, n, vs, m), Me.Exp.eval(c, n, vs, z), +d => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, m), +f => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), g => Some{Me.Pick(d, f, g)})), +d => Maybe.bind(&2, U32, U32, Me.Exp.eval(x, n, vs, z), +f => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, z), g => Some{Me.Pick(d, f, g)})), ex.ev(T.Exp.touches(c, n, vs, m), Me.Exp.eval(c, n, vs, m), Me.Exp.eval(c, n, vs, z), o),
          +d => ev.bind(Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), +f => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, m), g => Some{Me.Pick(d, f, g)}), +f => Maybe.bind(&2, U32, U32, Me.Exp.eval(y, n, vs, z), g => Some{Me.Pick(d, f, g)}), ex.ev(T.Exp.touches(x, n, vs, m), Me.Exp.eval(x, n, vs, m), Me.Exp.eval(x, n, vs, z), p),
            +f => ev.bind(Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), g => Some{Me.Pick(d, f, g)}, g => Some{Me.Pick(d, f, g)}, ex.ev(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), q), +g => Inr{{==}}))))

# Code
# ----

def Both(+ts: T.Touches(), +r: Ms(), +q: Ms()) -> Data:
  Sigma<&2, &2, List<&2, U32>, ws => Sigma<&2, &2, Mm.Buffers, m2 => Sigma<&2, &2, Mm.Buffers, z2 => K.P2({r == Some{Me.St{ws, m2}} : Ms()}, K.P2({q == Some{Me.St{ws, z2}} : Ms()}, Agree(ts, m2, z2)))>>>

def Out(+ts: T.Touches(), +tm: T.Touches(), +r: Ms(), +q: Ms()) -> Data:
  K.P2(Calm(tm), Lo.Alt({r == None{} : Ms()}, Both(ts, r, q)))

def out.l(+ts: T.Touches(), +xs: T.Touches(), -tm: T.Touches(), -r: Ms(), -q: Ms(), +c: Calm(xs), h: K.P2(Calm(tm), Lo.Alt({r == None{} : Ms()}, Both(ts, r, q)))) -> Out(ts, T.Both(xs, tm), r, q):
  (+d, e) = h
  (calm.i(xs, tm, c, d), e)

# behind an expression
def with.exp(r: Mu(), +q: Mu(), +ts: T.Touches(), +tx: T.Touches(), +tz: T.Touches(), -fm: U32 -> T.Touches(), -fz: U32 -> T.Touches(), -gm: U32 -> Ms(), -gz: U32 -> Ms(), +h: Calm(T.Both(tz, T.Next(q, fz))), +s: Xt.Subs(T.Both(tx, T.Next(r, fm)), ts),
  +c: Calm(tx), e: Ev(r, q), k: @+x: U32 -> @+c: Calm(fz(x)) -> @+t: Xt.Subs(fm(x), ts) -> Out(ts, fm(x), gm(x), gz(x))) -> Out(ts, T.Both(tx, T.Next(r, fm)), Maybe.bind(&2, U32, Me.St, r, gm), Maybe.bind(&2, U32, Me.St, q, gz)):
  match r e:
    case None{} _:
      (calm.i(tx, Nil{}, c, {==}), Inl{{==}})
    case Some{+x} Inl{f}:
      K.none.some(U32, Out(ts, T.Both(tx, fm(x)), gm(x), Maybe.bind(&2, U32, Me.St, q, gz)), x, Equal.sym(Mu(), Some{x}, None{}, f))
    case Some{+x} Inr{+f}:
      %f : Out(ts, T.Both(tx, fm(x)), gm(x), Maybe.bind(&2, U32, Me.St, _, gz))
      out.l(ts, tx, fm(x), gm(x), gz(x), c, k(x)(calm.r(tz, fz(x), (%Equal.sym(Mu(), Some{x}, q, f) : Calm(T.Both(tz, T.Next(_, fz))); h)))(Xt.subs.r(tx, fm(x), ts, s)))

# behind a code
def with.run(+r: Ms(), +q: Ms(), +ts: T.Touches(), +tm: T.Touches(), +tz: T.Touches(), -fm: List<&2, U32> -> Mm.Buffers -> T.Touches(), -fz: List<&2, U32> -> Mm.Buffers -> T.Touches(), -gm: List<&2, U32> -> Mm.Buffers -> Ms(), -gz: List<&2, U32> -> Mm.Buffers -> Ms(), +h: Calm(T.Both(tz, T.After(q, fz))), +s: Xt.Subs(T.Both(tm, T.After(r, fm)), ts),
  p: Out(ts, tm, r, q), k: @+ws: List<&2, U32> -> @+m2: Mm.Buffers -> @+z2: Mm.Buffers -> @+a: Agree(ts, m2, z2) -> @+c: Calm(fz(ws)(z2)) -> @+t: Xt.Subs(fm(ws)(m2), ts) -> Out(ts, fm(ws)(m2), gm(ws)(m2), gz(ws)(z2))) -> Out(ts, T.Both(tm, T.After(r, fm)), Me.St.then(r, gm), Me.St.then(q, gz)):
  (+c, e) = p
  match e:
    case Inl{+f}:
      %Equal.sym(Ms(), r, None{}, f) : Out(ts, T.Both(tm, T.After(_, fm)), Me.St.then(_, gm), Me.St.then(q, gz))
      (calm.i(tm, Nil{}, c, {==}), Inl{{==}})
    case Inr{Tuple{+ws, Tuple{+m2, Tuple{+z2, Tuple{+f, Tuple{+g, +a}}}}}}:
      +h2 = {calm.r(tz, fz(ws)(z2), (%g : Calm(T.Both(tz, T.After(_, fz))); h)) : Calm(fz(ws)(z2))}
      +s2 = {Xt.subs.r(tm, fm(ws)(m2), ts, (%f : Xt.Subs(T.Both(tm, T.After(_, fm)), ts); s)) : Xt.Subs(fm(ws)(m2), ts)}
      %Equal.sym(Ms(), r, Some{Me.St{ws, m2}}, f) : Out(ts, T.Both(tm, T.After(_, fm)), Me.St.then(_, gm), Me.St.then(q, gz))
      %Equal.sym(Ms(), q, Some{Me.St{ws, z2}}, g) : Out(ts, T.Both(tm, fm(ws)(m2)), gm(ws)(m2), Me.St.then(_, gz))
      out.l(ts, tm, fm(ws)(m2), gm(ws)(m2), gz(ws)(z2), c, k(ws)(m2)(z2)(a)(h2)(s2))

# a write
def Put(+b: U32, +j: U32, +vs: List<&2, U32>, w: Maybe<&2, Mm.Buffers>, f: List<&2, U32> -> Mm.Buffers -> T.Touches()) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, w), f)}

def put.end(+ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, +x: U32, +vs: List<&2, U32>, -fm: List<&2, U32> -> Mm.Buffers -> T.Touches(), -gm: Mm.Buffers -> Ms(), -gz: Mm.Buffers -> Ms(), +m2: Mm.Buffers, +a: Agree(ts, m, z), +p: Sm.Wrote(m, b, j, x, m2), +s: Xt.Subs(fm(vs)(m2), ts),
  w: Sm.Writes(z, b, j, x), -fz: List<&2, U32> -> Mm.Buffers -> T.Touches(), +h: Calm(Put(b, j, vs, Me.Write(z, b, j, x), fz)), k: @+y2: Mm.Buffers -> @+z2: Mm.Buffers -> @+a: Agree(ts, y2, z2) -> @+c: Calm(fz(vs)(z2)) -> @+t: Xt.Subs(fm(vs)(y2), ts) -> Out(ts, fm(vs)(y2), gm(y2), gz(z2))) ->
  Out(ts, Con{T.Touch{True{}, b, j}, fm(vs)(m2)}, gm(m2), Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, x), gz)):
  (+z2, w1) = w
  (+e, +q) = w1
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(z, b, j, x), Some{z2}, e) : Out(ts, Con{T.Touch{True{}, b, j}, fm(vs)(m2)}, gm(m2), Maybe.bind(&2, Mm.Buffers, Me.St, _, gz))
  out.l(ts, [T.Touch{True{}, b, j}], fm(vs)(m2), gm(m2), gz(z2), {==}, k(m2)(z2)(agree.write(ts, m, z, b, j, x, m2, z2, a, p, q))((%e : Calm(Put(b, j, vs, _, fz)); h))(s))

def put.at(r: Maybe<&2, Mm.Buffers>, +ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, +x: U32, +vs: List<&2, U32>, -fm: List<&2, U32> -> Mm.Buffers -> T.Touches(), -fz: List<&2, U32> -> Mm.Buffers -> T.Touches(), -gm: Mm.Buffers -> Ms(), -gz: Mm.Buffers -> Ms(), +e: {Me.Write(m, b, j, x) == r : Maybe<&2, Mm.Buffers>}, +a: Agree(ts, m, z),
  +h: Calm(Put(b, j, vs, Me.Write(z, b, j, x), fz)), +s: Xt.Subs(Put(b, j, vs, r, fm), ts), k: @+y2: Mm.Buffers -> @+z2: Mm.Buffers -> @+a: Agree(ts, y2, z2) -> @+c: Calm(fz(vs)(z2)) -> @+t: Xt.Subs(fm(vs)(y2), ts) -> Out(ts, fm(vs)(y2), gm(y2), gz(z2))) ->
  Out(ts, Put(b, j, vs, r, fm), Maybe.bind(&2, Mm.Buffers, Me.St, r, gm), Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, x), gz)):
  match r:
    case None{}:
      ({==}, Inl{{==}})
    case Some{+m2}:
      +w = {Sm.wrote(Mm.Buffers.at(m, b), m, b, j, x, m2, {==}, e) : K.P2(Sm.Wrote(m, b, j, x, m2), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j))))}
      put.end(ts, m, z, b, j, x, vs, fm, gm, gz, m2, a, K.p2.fst(Sm.Wrote(m, b, j, x, m2), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j))), w), K.p2.snd(St.In(T.Touch{True{}, b, j}, ts), Xt.Subs(fm(vs)(m2), ts), s),
        Sm.writes(Mm.Buffers.at(z, b), z, b, j, x, {==}, Lo.some.in(Maybe.is_some(&2, U32, Me.Read(m, b, j)), Maybe.is_some(&2, U32, Me.Read(z, b, j)), agree.at(ts, True{}, b, j, m, z, a, K.p2.fst(St.In(T.Touch{True{}, b, j}, ts), Xt.Subs(fm(vs)(m2), ts), s), {==}), K.p2.snd(Sm.Wrote(m, b, j, x, m2), Yes(Maybe.is_some(&2, U32, Me.Read(m, b, j))), w))), fz, h, k)

# the place j, and then the value
def Pt(+b: U32, +j: U32, +vs: List<&2, U32>, +m: Mm.Buffers, x: Mu(), f: List<&2, U32> -> Mm.Buffers -> T.Touches()) -> T.Touches():
  Con{T.Touch{True{}, b, j}, T.Next(x, y => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, j, y)), f))}

def put.val(r: Mu(), +q: Mu(), +ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +j: U32, +vs: List<&2, U32>, -fm: List<&2, U32> -> Mm.Buffers -> T.Touches(), -fz: List<&2, U32> -> Mm.Buffers -> T.Touches(), -gm: Mm.Buffers -> Ms(), -gz: Mm.Buffers -> Ms(), +e: Ev(r, q), +a: Agree(ts, m, z),
  +h: Calm(Pt(b, j, vs, z, q, fz)), +s: Xt.Subs(Pt(b, j, vs, m, r, fm), ts), k: @+y2: Mm.Buffers -> @+z2: Mm.Buffers -> @+a: Agree(ts, y2, z2) -> @+c: Calm(fz(vs)(z2)) -> @+t: Xt.Subs(fm(vs)(y2), ts) -> Out(ts, fm(vs)(y2), gm(y2), gz(z2))) ->
  Out(ts, Pt(b, j, vs, m, r, fm), Maybe.bind(&2, U32, Me.St, r, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), gm)), Maybe.bind(&2, U32, Me.St, q, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, x), gz))):
  match r e:
    case None{} _:
      ({==}, Inl{{==}})
    case Some{+x} Inl{f}:
      K.none.some(U32, Out(ts, Pt(b, j, vs, m, Some{x}, fm), Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), gm), Maybe.bind(&2, U32, Me.St, q, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, x), gz))), x, Equal.sym(Mu(), Some{x}, None{}, f))
    case Some{+x} Inr{+f}:
      %f : Out(ts, Pt(b, j, vs, m, Some{x}, fm), Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), gm), Maybe.bind(&2, U32, Me.St, _, x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, x), gz)))
      put.at(Me.Write(m, b, j, x), ts, m, z, b, j, x, vs, fm, fz, gm, gz, {==}, a, (%Equal.sym(Mu(), Some{x}, q, f) : Calm(Pt(b, j, vs, z, _, fz)); h), s, k)

def put.place(r: Mu(), +q: Mu(), +x: Mu(), +y: Mu(), +ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +vs: List<&2, U32>, -fm: List<&2, U32> -> Mm.Buffers -> T.Touches(), -fz: List<&2, U32> -> Mm.Buffers -> T.Touches(), -gm: Mm.Buffers -> Ms(), -gz: Mm.Buffers -> Ms(), +e: Ev(r, q), +v: Ev(x, y), +a: Agree(ts, m, z),
  +h: Calm(T.Next(q, j => Pt(b, j, vs, z, y, fz))), +s: Xt.Subs(T.Next(r, j => Pt(b, j, vs, m, x, fm)), ts), k: @+y2: Mm.Buffers -> @+z2: Mm.Buffers -> @+a: Agree(ts, y2, z2) -> @+c: Calm(fz(vs)(z2)) -> @+t: Xt.Subs(fm(vs)(y2), ts) -> Out(ts, fm(vs)(y2), gm(y2), gz(z2))) ->
  Out(ts, T.Next(r, j => Pt(b, j, vs, m, x, fm)), Maybe.bind(&2, U32, Me.St, r, +j => Maybe.bind(&2, U32, Me.St, x, w => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, w), gm))), Maybe.bind(&2, U32, Me.St, q, +j => Maybe.bind(&2, U32, Me.St, y, w => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, w), gz)))):
  match r e:
    case None{} _:
      ({==}, Inl{{==}})
    case Some{+j} Inl{f}:
      K.none.some(U32, Out(ts, Pt(b, j, vs, m, x, fm), Maybe.bind(&2, U32, Me.St, x, w => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, w), gm)), Maybe.bind(&2, U32, Me.St, q, +j => Maybe.bind(&2, U32, Me.St, y, w => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, w), gz)))), j, Equal.sym(Mu(), Some{j}, None{}, f))
    case Some{+j} Inr{+f}:
      %f : Out(ts, Pt(b, j, vs, m, x, fm), Maybe.bind(&2, U32, Me.St, x, w => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, w), gm)), Maybe.bind(&2, U32, Me.St, _, +j => Maybe.bind(&2, U32, Me.St, y, w => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(z, b, j, w), gz))))
      put.val(x, y, ts, m, z, b, j, vs, fm, fz, gm, gz, v, a, (%Equal.sym(Mu(), Some{j}, q, f) : Calm(T.Next(_, j => Pt(b, j, vs, z, y, fz))); h), s, k)

def out.two(+ts: T.Touches(), +xs: T.Touches(), +ys: T.Touches(), -tm: T.Touches(), -r: Ms(), -q: Ms(), +c: Calm(xs), +d: Calm(ys), h: Out(ts, tm, r, q)) -> Out(ts, T.Both(xs, T.Both(ys, tm)), r, q):
  out.l(ts, xs, T.Both(ys, tm), r, q, c, out.l(ts, ys, tm, r, q, d, h))

def branch(t: Bool, +ts: T.Touches(), -ta: T.Touches(), -tb: T.Touches(), -za: T.Touches(), -zb: T.Touches(), -ra: Ms(), -rb: Ms(), -qa: Ms(), -qb: Ms(), +h: Calm(Bool.pick(T.Touches(), t, za, zb)), +s: Xt.Subs(Bool.pick(T.Touches(), t, ta, tb), ts), x: Calm(za) -> Xt.Subs(ta, ts) -> Out(ts, ta, ra, qa), y: Calm(zb) -> Xt.Subs(tb, ts) -> Out(ts, tb, rb, qb)) ->
  Out(ts, Bool.pick(T.Touches(), t, ta, tb), Bool.pick(Ms(), t, ra, rb), Bool.pick(Ms(), t, qa, qb)):
  match t:
    case True{}:
      x(h)(s)
    case False{}:
      y(h)(s)

# LAW
def code(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: List<&2, U32>, +ts: T.Touches(), +m: Mm.Buffers, +z: Mm.Buffers, +h: Calm(T.Code.touches(c, n, k, i, vs, z)), +s: Xt.Subs(T.Code.touches(c, n, k, i, vs, m), ts), +a: Agree(ts, m, z)) -> Out(ts, T.Code.touches(c, n, k, i, vs, m), Me.Code.run(c, n, k, i, vs, m), Me.Code.run(c, n, k, i, vs, z)):
  match c:
    case Sh.Code.end{}:
      ({==}, Inr{(vs, (m, (z, ({==}, ({==}, a)))))})
    case Sh.Code.set{+v, +e, +d}:
      with.exp(Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), ts, T.Exp.touches(e, n, vs, m), T.Exp.touches(e, n, vs, z), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), z), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), z), h, s,
        ex.calm(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), exp(e, n, vs, ts, m, z, calm.l(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(e, n, vs, z), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), z)), h), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, s), a)), ex.ev(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), exp(e, n, vs, ts, m, z, calm.l(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(e, n, vs, z), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), z)), h), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), x => T.Code.touches(d, n, k, i, Me.With(U32, vs, v, 0, x), m)), ts, s), a)), +x => +c2 => +t2 => code(d, n, k, i, Me.With(U32, vs, v, 0, x), ts, m, z, c2, t2, a))
    case Sh.Code.put{+b, +y, +e, +d}:
      +hr = {calm.r(T.Exp.touches(y, n, vs, z), T.Both(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), j => Pt(b, j, vs, z, Me.Exp.eval(e, n, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), h) : Calm(T.Both(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), j => Pt(b, j, vs, z, Me.Exp.eval(e, n, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))))}
      +sr = {Xt.subs.r(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), j => Pt(b, j, vs, m, Me.Exp.eval(e, n, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), ts, s) : Xt.Subs(T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), j => Pt(b, j, vs, m, Me.Exp.eval(e, n, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), ts)}
      +p = {exp(y, n, vs, ts, m, z, calm.l(T.Exp.touches(y, n, vs, z), T.Both(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), j => Pt(b, j, vs, z, Me.Exp.eval(e, n, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), h), Xt.subs.l(T.Exp.touches(y, n, vs, m), T.Both(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), j => Pt(b, j, vs, m, Me.Exp.eval(e, n, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), ts, s), a) : Ex(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z))}
      +q = {exp(e, n, vs, ts, m, z, calm.l(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), j => Pt(b, j, vs, z, Me.Exp.eval(e, n, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), hr), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), j => Pt(b, j, vs, m, Me.Exp.eval(e, n, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), ts, sr), a) : Ex(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z))}
      out.two(ts, T.Exp.touches(y, n, vs, m), T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), j => Pt(b, j, vs, m, Me.Exp.eval(e, n, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, m), Me.Code.run(Sh.Code.put{b, y, e, d}, n, k, i, vs, z), ex.calm(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), p), ex.calm(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), q),
        put.place(Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), ts, m, z, b, vs, ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), cs => Me.Code.run(d, n, k, i, vs, cs), cs => Me.Code.run(d, n, k, i, vs, cs), ex.ev(T.Exp.touches(y, n, vs, m), Me.Exp.eval(y, n, vs, m), Me.Exp.eval(y, n, vs, z), p), ex.ev(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), q), a, calm.r(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(y, n, vs, z), j => Pt(b, j, vs, z, Me.Exp.eval(e, n, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), hr), Xt.subs.r(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(y, n, vs, m), j => Pt(b, j, vs, m, Me.Exp.eval(e, n, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), ts, sr),
          +y2 => +z2 => +a2 => +c2 => +t2 => code(d, n, k, i, vs, ts, y2, z2, c2, t2, a2)))
    case Sh.Code.if{+e, +a1, +b, +d}:
      with.exp(Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), ts, T.Exp.touches(e, n, vs, m), T.Exp.touches(e, n, vs, z), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, z), T.Code.touches(b, n, k, i, vs, z)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(b, n, k, i, vs, z)), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), x => Me.St.then(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(b, n, k, i, vs, z)), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), h, s, ex.calm(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), exp(e, n, vs, ts, m, z, calm.l(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(e, n, vs, z), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, z), T.Code.touches(b, n, k, i, vs, z)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(b, n, k, i, vs, z)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), h), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), ts, s), a)), ex.ev(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), exp(e, n, vs, ts, m, z, calm.l(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(e, n, vs, z), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, z), T.Code.touches(b, n, k, i, vs, z)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(b, n, k, i, vs, z)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), h), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), ts, s), a)),
        +x => +c1 => +t1 => with.run(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(b, n, k, i, vs, z)), ts, Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, z), T.Code.touches(b, n, k, i, vs, z)), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => Me.Code.run(d, n, k, i, ws, cs), ws => cs => Me.Code.run(d, n, k, i, ws, cs), c1, t1,
          branch(U32.is_ne(x, 0), ts, T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m), T.Code.touches(a1, n, k, i, vs, z), T.Code.touches(b, n, k, i, vs, z), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(b, n, k, i, vs, z), calm.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, z), T.Code.touches(b, n, k, i, vs, z)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(b, n, k, i, vs, z)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), c1), Xt.subs.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(b, n, k, i, vs, m)), T.After(Bool.pick(Ms(), U32.is_ne(x, 0), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), ts, t1),
            c3 => t3 => code(a1, n, k, i, vs, ts, m, z, c3, t3, a), c3 => t3 => code(b, n, k, i, vs, ts, m, z, c3, t3, a)),
          +ws => +m2 => +z2 => +a2 => +c2 => +t2 => code(d, n, k, i, ws, ts, m2, z2, c2, t2, a2)))
    case Sh.Code.switch{+e, +cs, +d}:
      with.exp(Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), ts, T.Exp.touches(e, n, vs, m), T.Exp.touches(e, n, vs, z), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, z), T.After(Me.Code.run(cs, n, x, 0, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs))), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, m), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, z), ws => cs => Me.Code.run(d, n, k, i, ws, cs)), h, s, ex.calm(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), exp(e, n, vs, ts, m, z, calm.l(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(e, n, vs, z), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, z), T.After(Me.Code.run(cs, n, x, 0, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), h), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), ts, s), a)), ex.ev(T.Exp.touches(e, n, vs, m), Me.Exp.eval(e, n, vs, m), Me.Exp.eval(e, n, vs, z), exp(e, n, vs, ts, m, z, calm.l(T.Exp.touches(e, n, vs, z), T.Next(Me.Exp.eval(e, n, vs, z), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, z), T.After(Me.Code.run(cs, n, x, 0, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), h), Xt.subs.l(T.Exp.touches(e, n, vs, m), T.Next(Me.Exp.eval(e, n, vs, m), +x => T.Both(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)))), ts, s), a)),
        +x => +c1 => +t1 => with.run(Me.Code.run(cs, n, x, 0, vs, m), Me.Code.run(cs, n, x, 0, vs, z), ts, T.Code.touches(cs, n, x, 0, vs, m), T.Code.touches(cs, n, x, 0, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => T.Code.touches(d, n, k, i, ws, cs), ws => cs => Me.Code.run(d, n, k, i, ws, cs), ws => cs => Me.Code.run(d, n, k, i, ws, cs), c1, t1,
          code(cs, n, x, 0, vs, ts, m, z, calm.l(T.Code.touches(cs, n, x, 0, vs, z), T.After(Me.Code.run(cs, n, x, 0, vs, z), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), c1), Xt.subs.l(T.Code.touches(cs, n, x, 0, vs, m), T.After(Me.Code.run(cs, n, x, 0, vs, m), ws => cs => T.Code.touches(d, n, k, i, ws, cs)), ts, t1), a),
          +ws => +m2 => +z2 => +a2 => +c2 => +t2 => code(d, n, k, i, ws, ts, m2, z2, c2, t2, a2)))
    case Sh.Code.case{+a1, +cs}:
      branch(U32.is_eq(i, k), ts, T.Code.touches(a1, n, k, i, vs, m), T.Code.touches(cs, n, k, U32.inc(i), vs, m), T.Code.touches(a1, n, k, i, vs, z), T.Code.touches(cs, n, k, U32.inc(i), vs, z), Me.Code.run(a1, n, k, i, vs, m), Me.Code.run(cs, n, k, U32.inc(i), vs, m), Me.Code.run(a1, n, k, i, vs, z), Me.Code.run(cs, n, k, U32.inc(i), vs, z), h, s,
        c3 => t3 => code(a1, n, k, i, vs, ts, m, z, c3, t3, a), c3 => t3 => code(cs, n, k, U32.inc(i), vs, ts, m, z, c3, t3, a))
