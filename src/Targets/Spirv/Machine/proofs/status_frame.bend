import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ./may_loose.bend as Ls
import ./together.bend as T
import ./together_exp.bend as Xt
import ./together_law.bend as Tl
import ./writes.bend as W
import ./like_flow.bend as Lf
import ./like_same.bend as Sa
import ./lets.bend as Lt
import ./together_step.bend as St
import ./status_turn.bend as Mst

# A turn that leaves a status stays in its frame
# ==============================================
#
# As ./status_turn.bend, for the register of the frame: when a turn from the status 0 leaves another one in the word 0 of control, the machine is in the frame where it was. The text says it: Fp is set only when no status was written,
# and where one is written, Fp was not set. LEMMA stays.

# free: the word 0 is 0. same: Fp is as at the start of the turn. ok: one of the two is so
type Now is Data:
  Now{free: Bool, same: Bool, ok: Bool, hot: Mst.Hot}

def clear(q: Now, +i: U32, e: Sh.Exp) -> Now:
  match q:
    case Now{+a, b, c, _}:
      Now{a, Bool.not(U32.is_eq(i, Ma.Fp())) && b, (Bool.not(U32.is_eq(i, Ma.Fp())) || a) && c, Mst.Hot.none{}}

def meet(q: Now, r: Now) -> Now:
  match q r:
    case Now{a, b, c, _} Now{a2, b2, c2, _}:
      Now{a && a2, b && b2, c && c2, Mst.Hot.none{}}

def When(b: Bool, q: Now) -> Maybe<&2, Now>:
  match b:
    case True{}:
      Some{q}
    case False{}:
      None{}

def puts.k(zero: Bool, +calm: Bool, q: Now) -> Maybe<&2, Now>:
  match zero q:
    case True{} Now{_, +b, _, h}:
      Some{Now{calm, b, calm || b, h}}
    case False{} q:
      Some{q}

def puts.var(q: Now, +u: U32, +k: U32, +d: Sh.Code) -> Maybe<&2, Now>:
  match q:
    case Now{a, b, c, +h}:
      When(Mst.Hot.is(h, u, k) || Mst.Next.is(d, u, U32.add(k, 1)), Now{a, b, c, Mst.Hot.next(Mst.Next.is(d, u, U32.add(k, 1)), u, U32.add(k, 1))})

def puts.spot(s: Mst.Spot, +q: Now, +e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  match s:
    case Mst.Spot.k{+k}:
      puts.k(U32.is_eq(k, 0), Mst.Calm(e), q)
    case Mst.Spot.var{+u, +k}:
      puts.var(q, u, k, d)
    case Mst.Spot.other{}:
      None{}

def puts.at(three: Bool, control: Bool, +q: Now, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  match three control:
    case True{} True{}:
      puts.spot(Mst.Spot.of(y), q, e, d)
    case True{} False{}:
      Some{q}
    case False{} _:
      None{}

def puts(+q: Now, +b: U32, +y: Sh.Exp, +e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  puts.at(Sa.Three(b), U32.is_eq(b, 0), q, y, e, d)

def Start() -> Now:
  Now{True{}, True{}, True{}, Mst.Hot.none{}}

def End() -> Now:
  Now{False{}, False{}, True{}, Mst.Hot.none{}}

def turn.flow() -> {Lf.Flow(~Now, ~clear, ~puts, ~meet, Ma.Turn(), Start()) == Some{End()} : Maybe<&2, Now>}:
  {==}

# What the state says
# -------------------

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# f: Fp at the start
type Pp is Data:
  Pp{ts: T.Touches(), two: U32, f: Maybe<&2, U32>}

def Pp.ts(p: Pp) -> T.Touches():
  match p:
    case Pp{ts, _, _}:
      ts

def Pp.f(p: Pp) -> Mu():
  match p:
    case Pp{_, _, f}:
      f

def Same(+f: Mu(), +vs: Vs()) -> Data:
  {Mst.At(vs, Ma.Fp()) == f : Mu()}

def OneOf(+f: Mu(), +vs: Vs(), +r: Mu()) -> Data:
  Sa.Alt(Yes(Mst.Nope(r)), Same(f, vs))

# r: the word 0
def Told(q: Now, +f: Mu(), +vs: Vs(), +r: Mu()) -> Data:
  match q:
    case Now{+a, +b, +c, +h}:
      K.P2(Mst.If(a, Yes(Mst.Nope(r))), K.P2(Mst.If(b, Same(f, vs)), K.P2(Mst.If(c, OneOf(f, vs, r)), Mst.Cool(h, vs))))

def Rel(pp: Pp, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match pp:
    case Pp{+r, +two, +f}:
      K.P2({m == u : Mm.Buffers}, K.P2(Yes(Ls.Touches.may(two, r)), Told(q, f, vs, Me.Read(m, 0, 0))))

def reads(+pp: Pp, +q: Now, +vs: Vs(), +b: U32, +i: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u), lo: Yes(Lf.Four(b)), g: St.In(T.Touch{False{}, b, i}, Pp.ts(pp)), h: Lf.Got(m, b, i, y)) -> Lf.Got(u, b, i, y):
  match pp:
    case Pp{+r, +two, +f}:
      (s, _) = a
      (%s : Lf.Got(_, b, i, y); h)

def same.set(z: Bool, b: Bool, +f: Mu(), +vs: Vs(), +i: U32, +x: U32, e: {U32.is_eq(i, Ma.Fp()) == z : Bool}, h: Mst.If(b, Same(f, vs))) -> Mst.If(Bool.not(z) && b, Same(f, Me.With(U32, vs, i, 0, x))):
  match z b:
    case True{} _:
      Unit{}
    case False{} False{}:
      Unit{}
    case False{} True{}:
      %Equal.sym(Mu(), Mst.At(Me.With(U32, vs, i, 0, x), Ma.Fp()), Mst.At(vs, Ma.Fp()), Lt.with.other(vs, i, Ma.Fp(), 0, x, e)) : {_ == f : Mu()}
      h

def either.keep(+f: Mu(), +vs: Vs(), +r: Mu(), +i: U32, +x: U32, e: {U32.is_eq(i, Ma.Fp()) == False{} : Bool}, h: OneOf(f, vs, r)) -> OneOf(f, Me.With(U32, vs, i, 0, x), r):
  match h:
    case Inl{n}:
      Inl{n}
    case Inr{s}:
      Inr{same.set(False{}, True{}, f, vs, i, x, e, s)}

def either.set(z: Bool, a: Bool, c: Bool, +f: Mu(), +vs: Vs(), +r: Mu(), +i: U32, +x: U32, e: {U32.is_eq(i, Ma.Fp()) == z : Bool}, n: Mst.If(a, Yes(Mst.Nope(r))), h: Mst.If(c, OneOf(f, vs, r))) -> Mst.If((Bool.not(z) || a) && c, OneOf(f, Me.With(U32, vs, i, 0, x), r)):
  match z a c:
    case False{} _ True{}:
      either.keep(f, vs, r, i, x, e, h)
    case False{} _ False{}:
      Unit{}
    case True{} True{} True{}:
      Inl{n}
    case True{} True{} False{}:
      Unit{}
    case True{} False{} _:
      Unit{}

def sets(+pp: Pp, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, +i: U32, +x: U32, +e: Sh.Exp, +n: U32, g: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Rel(pp, q, vs, m, u)) -> Rel(pp, clear(q, i, e), Me.With(U32, vs, i, 0, x), m, u):
  match pp q:
    case Pp{+r, +two, +f} Now{+c, +d, +o, +h}:
      (s, (t, (+p1, (p2, (p3, _))))) = a
      (s, (t, (p1, (same.set(U32.is_eq(i, Ma.Fp()), d, f, vs, i, x, {==}, p2), (either.set(U32.is_eq(i, Ma.Fp()), c, o, f, vs, Me.Read(m, 0, 0), i, x, {==}, p1, p3), Unit{})))))

def one(+pp: Pp, +q: Now, +q2: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u)) -> Rel(pp, meet(q, q2), vs, m, u):
  match pp q q2:
    case Pp{+r, +two, +f} Now{+c, +d, +o, +h} Now{+c2, +d2, +o2, +h2}:
      (s, (t, (p1, (p2, (p3, _))))) = a
      (s, (t, (Mst.if.l(c, c2, Yes(Mst.Nope(Me.Read(m, 0, 0))), p1), (Mst.if.l(d, d2, Same(f, vs), p2), (Mst.if.l(o, o2, OneOf(f, vs, Me.Read(m, 0, 0)), p3), Unit{})))))

def other(+pp: Pp, +q2: Now, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u)) -> Rel(pp, meet(q2, q), vs, m, u):
  match pp q2 q:
    case Pp{+r, +two, +f} Now{+c2, +d2, +o2, +h2} Now{+c, +d, +o, +h}:
      (s, (t, (p1, (p2, (p3, _))))) = a
      (s, (t, (Mst.if.r(c2, c, Yes(Mst.Nope(Me.Read(m, 0, 0))), p1), (Mst.if.r(d2, d, Same(f, vs), p2), (Mst.if.r(o2, o, OneOf(f, vs, Me.Read(m, 0, 0)), p3), Unit{})))))

# One write
# ---------

def when(b: Bool, +q: Now, +q2: Now, e: {When(b, q) == Some{q2} : Maybe<&2, Now>}) -> K.P2(Yes(b), {q == q2 : Now}):
  match b:
    case True{}:
      ({==}, K.some.inj(Now, q, q2, e))
    case False{}:
      K.none.some(Now, K.P2(Yes(False{}), {q == q2 : Now}), q2, e)

def calm.if(f: Bool, +e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, ef: {Mst.Calm(e) == f : Bool}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}) -> Mst.If(f, Yes(Mst.Nope(Some{x}))):
  match f:
    case True{}:
      Mst.calm(e, n, vs, m, x, ef, ex)
    case False{}:
      Unit{}

def either.now(c: Bool, b: Bool, +f: Mu(), +vs: Vs(), +r: Mu(), n: Mst.If(c, Yes(Mst.Nope(r))), h: Mst.If(b, Same(f, vs))) -> Mst.If(c || b, OneOf(f, vs, r)):
  match c b:
    case True{} _:
      Inl{n}
    case False{} True{}:
      Inr{h}
    case False{} False{}:
      Unit{}

def told.zero(q: Now, +q2: Now, +c: Bool, +f: Mu(), +vs: Vs(), +r: Mu(), +x: U32, e: {puts.k(True{}, c, q) == Some{q2} : Maybe<&2, Now>}, +n: Mst.If(c, Yes(Mst.Nope(Some{x}))), a: Told(q, f, vs, r)) -> Told(q2, f, vs, Some{x}):
  match q:
    case Now{+a0, +b, +o, +h}:
      (_, (+p2, (_, l))) = a
      %K.some.inj(Now, Now{c, b, c || b, h}, q2, e) : Told(_, f, vs, Some{x})
      (n, (p2, (either.now(c, b, f, vs, Some{x}, n, p2), l)))

# the word 0 behind a write to another place
def told.keep(+q: Now, +f: Mu(), +vs: Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, e: {W.Apart(b, v, 0, 0) == True{} : Bool}, a: Told(q, f, vs, Me.Read(m, 0, 0))) -> Told(q, f, vs, Me.Read(z, 0, 0)):
  %Equal.sym(Mu(), Me.Read(z, 0, 0), Me.Read(m, 0, 0), W.other(m, b, v, x, z, 0, 0, h, e)) : Told(q, f, vs, _)
  a

def apart.zero(+v: U32, e: {U32.is_eq(0, v) == False{} : Bool}) -> {W.Apart(0, v, 0, 0) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, v), False{}, e) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

def puts.same(q: Now, +q2: Now, +c: Bool, e: {puts.k(False{}, c, q) == Some{q2} : Maybe<&2, Now>}) -> {q == q2 : Now}:
  match q:
    case Now{+a, +b, +o, +h}:
      K.some.inj(Now, Now{a, b, o, h}, q2, e)

def told.k(o: Bool, +q: Now, +q2: Now, +f: Mu(), +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +e: Sh.Exp, +n: U32, +vs: Vs(), +eo: {U32.is_eq(v, 0) == o : Bool}, g: {puts.k(o, Mst.Calm(e), q) == Some{q2} : Maybe<&2, Now>}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Told(q, f, vs, Me.Read(m, 0, 0))) -> Told(q2, f, vs, Me.Read(z, 0, 0)):
  match o:
    case True{}:
      +ev : {v == 0 : U32} = Q.eq.of(v, 0, eo)
      %Equal.sym(Mu(), Me.Read(z, 0, 0), Some{x}, W.there(m, 0, 0, x, z, (%ev : {Me.Write(m, 0, _, x) == Some{z} : Maybe<&2, Mm.Buffers>}; h))) : Told(q2, f, vs, _)
      told.zero(q, q2, Mst.Calm(e), f, vs, Me.Read(m, 0, 0), x, g, calm.if(Mst.Calm(e), e, n, vs, m, x, {==}, ex), a)
    case False{}:
      %puts.same(q, q2, Mst.Calm(e), g) : Told(_, f, vs, Me.Read(z, 0, 0))
      told.keep(q, f, vs, m, z, 0, v, x, h, apart.zero(v, Q.eq.sym(v, 0, False{}, eo)), a)

# A place that the machine works out
# ----------------------------------

def told.hot.to(+c: Bool, +e: Bool, +o: Bool, +s: Mst.Hot, +q2: Now, +f: Mu(), +u0: U32, +k: U32, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, +ev: {Mst.Plus(Mst.At(vs, u0), k) == Some{v} : Mu()},
  a: Told(Now{c, e, o, s}, f, vs, Me.Read(m, 0, 0)), +t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), +may: Yes(Ls.Touches.may(two, ts)), g: K.P2(Yes(Mst.Hot.is(s, u0, k) || Mst.Next.is(d, u0, U32.add(k, 1))), {Now{c, e, o, Mst.Hot.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1))} == q2 : Now})) -> Told(q2, f, vs, Me.Read(z, 0, 0)):
  (p1, (p2, (p3, +l))) = a
  (+w, w2) = g
  %w2 : Told(_, f, vs, Me.Read(z, 0, 0))
  told.keep(Now{c, e, o, Mst.Hot.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1))}, f, vs, m, z, 0, v, x, h, apart.zero(v, Mst.var.off(Mst.Hot.is(s, u0, k), Mst.Next.is(d, u0, U32.add(k, 1)), s, u0, k, d, n, kk, i, vs, z, v, ts, two, {==}, {==}, w, ev, l, t, may)),
    (p1, (p2, (p3, Mst.cool.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, k, v, vs, ev, Mst.small(m, v, Sa.wrote.in.of(m, 0, v, x, z, W.changed(m, 0, v, x, z, h))))))))

def told.hot(q: Now, +q2: Now, +f: Mu(), +u0: U32, +k: U32, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, g: {puts.var(q, u0, k, d) == Some{q2} : Maybe<&2, Now>}, +ev: {Mst.Plus(Mst.At(vs, u0), k) == Some{v} : Mu()},
  a: Told(q, f, vs, Me.Read(m, 0, 0)), +t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), +may: Yes(Ls.Touches.may(two, ts))) -> Told(q2, f, vs, Me.Read(z, 0, 0)):
  match q:
    case Now{+c, +e, +o, +s}:
      told.hot.to(c, e, o, s, q2, f, u0, k, d, n, kk, i, m, z, v, x, h, vs, ts, two, ev, a, t, may, when(Mst.Hot.is(s, u0, k) || Mst.Next.is(d, u0, U32.add(k, 1)), Now{c, e, o, Mst.Hot.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1))}, q2, g))

def told.spot(s: Mst.Spot, +q: Now, +q2: Now, +f: Mu(), +e: Sh.Exp, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, +r: Mu(), g: {puts.spot(s, q, e, d) == Some{q2} : Maybe<&2, Now>}, mn: Mst.Means(s, r, vs), +er: {r == Some{v} : Mu()}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()},
  a: Told(q, f, vs, Me.Read(m, 0, 0)), t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), may: Yes(Ls.Touches.may(two, ts))) -> Told(q2, f, vs, Me.Read(z, 0, 0)):
  match s:
    case Mst.Spot.k{+k}:
      +e0 : {k == v : U32} = K.some.inj(U32, k, v, Equal.trans(Mu(), Some{k}, r, Some{v}, Equal.sym(Mu(), r, Some{k}, mn), er))
      told.k(U32.is_eq(v, 0), q, q2, f, m, z, v, x, h, e, n, vs, {==}, (%e0 : {puts.k(U32.is_eq(_, 0), Mst.Calm(e), q) == Some{q2} : Maybe<&2, Now>}; g), ex, a)
    case Mst.Spot.var{+u0, +k}:
      told.hot(q, q2, f, u0, k, d, n, kk, i, m, z, v, x, h, vs, ts, two, g, Equal.trans(Mu(), Mst.Plus(Mst.At(vs, u0), k), r, Some{v}, Equal.sym(Mu(), r, Mst.Plus(Mst.At(vs, u0), k), mn), er), a, t, may)
    case Mst.Spot.other{}:
      K.none.some(Now, Told(q2, f, vs, Me.Read(z, 0, 0)), q2, g)

def told.at(c: Bool, o: Bool, +q: Now, +q2: Now, +f: Mu(), +b: U32, +yy: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, +eo: {U32.is_eq(b, 0) == o : Bool}, g: {puts.at(c, o, q, yy, e, d) == Some{q2} : Maybe<&2, Now>},
  ey: {Me.Exp.eval(yy, n, vs, m) == Some{v} : Mu()}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Told(q, f, vs, Me.Read(m, 0, 0)), t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), may: Yes(Ls.Touches.may(two, ts))) -> Told(q2, f, vs, Me.Read(z, 0, 0)):
  match c o:
    case True{} True{}:
      told.spot(Mst.Spot.of(yy), q, q2, f, e, d, n, kk, i, m, z, v, x, (%Q.eq.of(b, 0, eo) : {Me.Write(m, _, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}; h), vs, ts, two, Me.Exp.eval(yy, n, vs, m), g, Mst.spot(yy, n, vs, m), ey, ex, a, t, may)
    case True{} False{}:
      %K.some.inj(Now, q, q2, g) : Told(_, f, vs, Me.Read(z, 0, 0))
      told.keep(q, f, vs, m, z, b, v, x, h, (%Equal.sym(Bool, U32.is_eq(0, b), False{}, Q.eq.sym(b, 0, False{}, eo)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(0, v))) == True{} : Bool}; {==}), a)
    case False{} _:
      K.none.some(Now, Told(q2, f, vs, Me.Read(z, 0, 0)), q2, g)

def writes(+pp: Pp, +q: Now, +q2: Now, +w: Lf.Put.at, +u: Mm.Buffers, a: Rel(pp, q, Lf.Put.vs(w), Lf.Put.m(w), u), +f: {puts(q, Lf.Put.b(w), Lf.Put.y(w), Lf.Put.e(w), Lf.Put.d(w)) == Some{q2} : Maybe<&2, Now>}, ok: Lf.Put.ok(w, Pp.ts(pp))) ->
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Write(u, Lf.Put.b(w), Lf.Put.v(w), Lf.Put.x(w)) == Some{u2} : Maybe<&2, Mm.Buffers>}, Rel(pp, q2, Lf.Put.vs(w), Lf.Put.z(w), u2))>:
  match pp w:
    case Pp{+r, +two, +p} Lf.Put.at{+b, +yy, +e, +d, +n, +kk, +i, +vs, +v, +x, +m, +z}:
      (s, (+may, t)) = a
      (_, (ey, (ex, (_, (tc, +h))))) = ok
      (z, ((%s : {Me.Write(_, b, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}; h), ({==}, (may, told.at(Sa.Three(b), U32.is_eq(b, 0), q, q2, p, b, yy, e, d, n, kk, i, m, z, v, x, h, vs, r, two, {==}, f, ey, ex, t, tc, may)))))

def end.of(+pp: Pp, r: Maybe<&2, Me.St>, -tu: T.Touches(), -tm: T.Touches(), +ws: Vs(), +w: Mm.Buffers, h: Lf.Out(~Pp, ~Now, ~Rel, pp, End(), r, tu, tm, Me.St{ws, w})) -> OneOf(Pp.f(pp), ws, Me.Read(w, 0, 0)):
  match pp h:
    case Pp{+ts, +two, +f} Tuple{+u, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}, _}}}:
      a

# LEMMA. From the status 0: the status behind the turn is 0, or the machine is in the frame where it was
def stays(+two: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, may: Yes(Ls.Touches.may(two, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))), h: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}) -> Sa.Alt(Yes(Mst.Nope(Me.Read(w, 0, 0))), {Mst.At(ws, Ma.Fp()) == Mst.At(vs, Ma.Fp()) : Mu()}):
  +ts = T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v)
  +n = {(%Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, z) : Yes(Mst.Nope(_)); {==}) : Yes(Mst.Nope(Me.Read(v, 0, 0)))}
  end.of(Pp{ts, two, Mst.At(vs, Ma.Fp())}, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), ts, ts, ws, w, Lf.code(~Pp, ~Now, ~Rel, ~Pp.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, Pp{ts, two, Mst.At(vs, Ma.Fp())}, Ma.Turn(), Start(), End(), 0, 0, 0, vs, v, v, Me.St{ws, w}, h, turn.flow(), Mst.turn.low(), Tl.subs.all(ts), ({==}, (may, (n, ({==}, (Inl{n}, Unit{})))))))
