import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/may_first.bend as Fi
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_exp.bend as Xt
import ../../Machine/proofs/together_law.bend as Tl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/like_flow.bend as Lf
import ../../Machine/proofs/like_same.bend as Sa
import ../../Machine/proofs/lets.bend as Lt
import ../../Machine/proofs/together_step.bend as St
import ../../Machine/proofs/status_turn.bend as Mst
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/exp.bend as X
import ../../Machine/proofs/asks_turn.bend as Aq
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/spares.bend as Sps
import ../../Machine/proofs/touches_seq.bend as Sq
import ../../Machine/proofs/turn_must.bend as Tm
import ../../Machine/proofs/turn_ops.bend as To

# A turn that leaves a status does not write the word 5
# =====================================================
#
# The word 5 of control is the high half of an answer of the host. A question needs it to be 0. As ../../Machine/proofs/status_frame.bend: an operation that leaves a status writes the words 0, 3 and 4 only, and it gives nothing (Many), so the rest of the turn puts
# nothing. LEMMA five.

# free: the word 0 is 0. same: Many is 0 and the word 5 is as at the start. ok: one of the two is so
type Now is Data:
  Now{free: Bool, same: Bool, ok: Bool, hot: Mst.Hot}

def clear(q: Now, +i: U32, e: Sh.Exp) -> Now:
  match q:
    case Now{+a, b, c, _}:
      Now{a, Bool.not(U32.is_eq(i, Ma.Many.var())) && b, (Bool.not(U32.is_eq(i, Ma.Many.var())) || a) && c, Mst.Hot.none{}}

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

# five: whether it is the word 5
def puts.k(zero: Bool, five: Bool, +calm: Bool, q: Now) -> Maybe<&2, Now>:
  match zero five q:
    case True{} _ Now{_, +b, _, h}:
      Some{Now{calm, b, calm || b, h}}
    case False{} False{} q:
      Some{q}
    case False{} True{} Now{+a, _, +c, h}:
      Some{Now{a, False{}, a && c, h}}

def puts.var(q: Now, +u: U32, +k: U32, +d: Sh.Code) -> Maybe<&2, Now>:
  match q:
    case Now{+a, _, c, +h}:
      When(Mst.Hot.is(h, u, k) || Mst.Next.is(d, u, U32.add(k, 1)), Now{a, False{}, a && c, Mst.Hot.next(Mst.Next.is(d, u, U32.add(k, 1)), u, U32.add(k, 1))})

def puts.spot(s: Mst.Spot, +q: Now, +e: Sh.Exp, +d: Sh.Code) -> Maybe<&2, Now>:
  match s:
    case Mst.Spot.k{+k}:
      puts.k(U32.is_eq(k, 0), U32.is_eq(k, 5), Mst.Calm(e), q)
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

def Ops() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

def ops.flow() -> {Lf.Flow(~Now, ~clear, ~puts, ~meet, Ops(), Start()) == Some{End()} : Maybe<&2, Now>}:
  {==}

def ops.low() -> {Lf.Code.low(Ops()) == True{} : Bool}:
  {==}

# What the state says
# -------------------

def Mu() -> Data:
  Maybe<&2, U32>

def Vs() -> Data:
  List<&2, U32>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# f: the word 5 at the start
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

def None.more(+vs: Vs()) -> Data:
  {Mst.At(vs, Ma.Many.var()) == Some{0} : Mu()}

# r5: the word 5
def Same(+f: Mu(), +vs: Vs(), +r5: Mu()) -> Data:
  K.P2(None.more(vs), {r5 == f : Mu()})

def OneOf(+f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu()) -> Data:
  Sa.Alt(Yes(Mst.Nope(r)), Same(f, vs, r5))

# r: the word 0
def Told(q: Now, +f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu()) -> Data:
  match q:
    case Now{+a, +b, +c, +h}:
      K.P2(Mst.If(a, Yes(Mst.Nope(r))), K.P2(Mst.If(b, Same(f, vs, r5)), K.P2(Mst.If(c, OneOf(f, vs, r, r5)), Mst.Cool(h, vs))))

def Rel(pp: Pp, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match pp:
    case Pp{+r, +two, +f}:
      K.P2({m == u : Mm.Buffers}, K.P2(Yes(Fi.Touches.may(two, r)), Told(q, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5))))

def reads(+pp: Pp, +q: Now, +vs: Vs(), +b: U32, +i: U32, +y: U32, +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u), lo: Yes(Lf.Four(b)), g: St.In(T.Touch{False{}, b, i}, Pp.ts(pp)), h: Lf.Got(m, b, i, y)) -> Lf.Got(u, b, i, y):
  match pp:
    case Pp{+r, +two, +f}:
      (s, _) = a
      (%s : Lf.Got(_, b, i, y); h)

def same.set(z: Bool, b: Bool, +f: Mu(), +vs: Vs(), +r5: Mu(), +i: U32, +x: U32, e: {U32.is_eq(i, Ma.Many.var()) == z : Bool}, h: Mst.If(b, Same(f, vs, r5))) -> Mst.If(Bool.not(z) && b, Same(f, Me.With(U32, vs, i, 0, x), r5)):
  match z b:
    case True{} _:
      Unit{}
    case False{} False{}:
      Unit{}
    case False{} True{}:
      (h1, h2) = h
      ((%Equal.sym(Mu(), Mst.At(Me.With(U32, vs, i, 0, x), Ma.Many.var()), Mst.At(vs, Ma.Many.var()), Lt.with.other(vs, i, Ma.Many.var(), 0, x, e)) : {_ == Some{0} : Mu()}; h1), h2)

def either.keep(+f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu(), +i: U32, +x: U32, e: {U32.is_eq(i, Ma.Many.var()) == False{} : Bool}, h: OneOf(f, vs, r, r5)) -> OneOf(f, Me.With(U32, vs, i, 0, x), r, r5):
  match h:
    case Inl{n}:
      Inl{n}
    case Inr{s}:
      Inr{same.set(False{}, True{}, f, vs, r5, i, x, e, s)}

def either.set(z: Bool, a: Bool, c: Bool, +f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu(), +i: U32, +x: U32, e: {U32.is_eq(i, Ma.Many.var()) == z : Bool}, n: Mst.If(a, Yes(Mst.Nope(r))), h: Mst.If(c, OneOf(f, vs, r, r5))) -> Mst.If((Bool.not(z) || a) && c, OneOf(f, Me.With(U32, vs, i, 0, x), r, r5)):
  match z a c:
    case False{} _ True{}:
      either.keep(f, vs, r, r5, i, x, e, h)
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
      (s, (t, (p1, (same.set(U32.is_eq(i, Ma.Many.var()), d, f, vs, Me.Read(m, 0, 5), i, x, {==}, p2), (either.set(U32.is_eq(i, Ma.Many.var()), c, o, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5), i, x, {==}, p1, p3), Unit{})))))

def one(+pp: Pp, +q: Now, +q2: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u)) -> Rel(pp, meet(q, q2), vs, m, u):
  match pp q q2:
    case Pp{+r, +two, +f} Now{+c, +d, +o, +h} Now{+c2, +d2, +o2, +h2}:
      (s, (t, (p1, (p2, (p3, _))))) = a
      (s, (t, (Mst.if.l(c, c2, Yes(Mst.Nope(Me.Read(m, 0, 0))), p1), (Mst.if.l(d, d2, Same(f, vs, Me.Read(m, 0, 5)), p2), (Mst.if.l(o, o2, OneOf(f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5)), p3), Unit{})))))

def other(+pp: Pp, +q2: Now, +q: Now, +vs: Vs(), +m: Mm.Buffers, +u: Mm.Buffers, a: Rel(pp, q, vs, m, u)) -> Rel(pp, meet(q2, q), vs, m, u):
  match pp q2 q:
    case Pp{+r, +two, +f} Now{+c2, +d2, +o2, +h2} Now{+c, +d, +o, +h}:
      (s, (t, (p1, (p2, (p3, _))))) = a
      (s, (t, (Mst.if.r(c2, c, Yes(Mst.Nope(Me.Read(m, 0, 0))), p1), (Mst.if.r(d2, d, Same(f, vs, Me.Read(m, 0, 5)), p2), (Mst.if.r(o2, o, OneOf(f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5)), p3), Unit{})))))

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

def either.now(c: Bool, b: Bool, +f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu(), n: Mst.If(c, Yes(Mst.Nope(r))), h: Mst.If(b, Same(f, vs, r5))) -> Mst.If(c || b, OneOf(f, vs, r, r5)):
  match c b:
    case True{} _:
      Inl{n}
    case False{} True{}:
      Inr{h}
    case False{} False{}:
      Unit{}

# the status is known to be 0
def either.free(c: Bool, b: Bool, +f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu(), n: Mst.If(c, Yes(Mst.Nope(r)))) -> Mst.If(c && b, OneOf(f, vs, r, r5)):
  match c b:
    case True{} True{}:
      Inl{n}
    case True{} False{}:
      Unit{}
    case False{} _:
      Unit{}

def told.zero(q: Now, +q2: Now, +five: Bool, +c: Bool, +f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu(), +x: U32, e: {puts.k(True{}, five, c, q) == Some{q2} : Maybe<&2, Now>}, +n: Mst.If(c, Yes(Mst.Nope(Some{x}))), a: Told(q, f, vs, r, r5)) -> Told(q2, f, vs, Some{x}, r5):
  match q:
    case Now{+a0, +b, +o, +h}:
      (_, (+p2, (_, l))) = a
      %K.some.inj(Now, Now{c, b, c || b, h}, q2, e) : Told(_, f, vs, Some{x}, r5)
      (n, (p2, (either.now(c, b, f, vs, Some{x}, r5, n, p2), l)))

# another word of the buffers
def keeps(+m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +v: U32, +x: U32, +j: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, e: {W.Apart(b, v, 0, j) == True{} : Bool}) -> {Me.Read(z, 0, j) == Me.Read(m, 0, j) : Mu()}:
  W.other(m, b, v, x, z, 0, j, h, e)

def apart.to(+v: U32, +j: U32, e: {U32.is_eq(j, v) == False{} : Bool}) -> {W.Apart(0, v, 0, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(j, v), False{}, e) : {Bool.or(Bool.not(U32.is_eq(0, 0)), Bool.not(_)) == True{} : Bool}
  {==}

def told.keep(+q: Now, +f: Mu(), +vs: Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +b: U32, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, e: {W.Apart(b, v, 0, 0) == True{} : Bool}, e5: {W.Apart(b, v, 0, 5) == True{} : Bool}, a: Told(q, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5))) -> Told(q, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)):
  %Equal.sym(Mu(), Me.Read(z, 0, 0), Me.Read(m, 0, 0), keeps(m, z, b, v, x, 0, h, e)) : Told(q, f, vs, _, Me.Read(z, 0, 5))
  %Equal.sym(Mu(), Me.Read(z, 0, 5), Me.Read(m, 0, 5), keeps(m, z, b, v, x, 5, h, e5)) : Told(q, f, vs, Me.Read(m, 0, 0), _)
  a

def puts.same(q: Now, +q2: Now, +c: Bool, e: {puts.k(False{}, False{}, c, q) == Some{q2} : Maybe<&2, Now>}) -> {q == q2 : Now}:
  match q:
    case Now{+a, +b, +o, +h}:
      K.some.inj(Now, Now{a, b, o, h}, q2, e)

# a write in control to a place that is not 0
def told.any(+a: Bool, +b: Bool, +c: Bool, +h: Mst.Hot, +h2: Mst.Hot, +f: Mu(), +vs: Vs(), +r: Mu(), +r5: Mu(), +y: Mu(), t: Told(Now{a, b, c, h}, f, vs, r, r5), +l: Mst.Cool(h2, vs)) -> Told(Now{a, False{}, a && c, h2}, f, vs, r, y):
  (+p1, _) = t
  (p1, (Unit{}, (either.free(a, c, f, vs, r, y, p1), l)))

def told.five(q: Now, +q2: Now, +c: Bool, +f: Mu(), +vs: Vs(), +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, e: {W.Apart(0, v, 0, 0) == True{} : Bool}, g: {puts.k(False{}, True{}, c, q) == Some{q2} : Maybe<&2, Now>}, a: Told(q, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5))) -> Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)):
  match q:
    case Now{+a0, +b, +o, +s}:
      (+p1, (_, (_, l))) = a
      %K.some.inj(Now, Now{a0, False{}, a0 && o, s}, q2, g) : Told(_, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5))
      %Equal.sym(Mu(), Me.Read(z, 0, 0), Me.Read(m, 0, 0), keeps(m, z, 0, v, x, 0, h, e)) : Told(Now{a0, False{}, a0 && o, s}, f, vs, _, Me.Read(z, 0, 5))
      (p1, (Unit{}, (either.free(a0, o, f, vs, Me.Read(m, 0, 0), Me.Read(z, 0, 5), p1), l)))

def told.k(o: Bool, five: Bool, +q: Now, +q2: Now, +f: Mu(), +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +e: Sh.Exp, +n: U32, +vs: Vs(), +eo: {U32.is_eq(v, 0) == o : Bool}, +e5: {U32.is_eq(v, 5) == five : Bool}, g: {puts.k(o, five, Mst.Calm(e), q) == Some{q2} : Maybe<&2, Now>}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Told(q, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5))) -> Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)):
  match o five:
    case True{} +w:
      +ev : {v == 0 : U32} = Q.eq.of(v, 0, eo)
      +h0 : {Me.Write(m, 0, 0, x) == Some{z} : Maybe<&2, Mm.Buffers>} = (%ev : {Me.Write(m, 0, _, x) == Some{z} : Maybe<&2, Mm.Buffers>}; h)
      %Equal.sym(Mu(), Me.Read(z, 0, 0), Some{x}, W.there(m, 0, 0, x, z, h0)) : Told(q2, f, vs, _, Me.Read(z, 0, 5))
      %Equal.sym(Mu(), Me.Read(z, 0, 5), Me.Read(m, 0, 5), keeps(m, z, 0, 0, x, 5, h0, {==})) : Told(q2, f, vs, Some{x}, _)
      told.zero(q, q2, w, Mst.Calm(e), f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5), x, g, calm.if(Mst.Calm(e), e, n, vs, m, x, {==}, ex), a)
    case False{} False{}:
      %puts.same(q, q2, Mst.Calm(e), g) : Told(_, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5))
      told.keep(q, f, vs, m, z, 0, v, x, h, apart.to(v, 0, Q.eq.sym(v, 0, False{}, eo)), apart.to(v, 5, Q.eq.sym(v, 5, False{}, e5)), a)
    case False{} True{}:
      told.five(q, q2, Mst.Calm(e), f, vs, m, z, v, x, h, apart.to(v, 0, Q.eq.sym(v, 0, False{}, eo)), g, a)

# A place that the machine works out
# ----------------------------------

def told.hot.to(+c: Bool, +e: Bool, +o: Bool, +s: Mst.Hot, +q2: Now, +f: Mu(), +u0: U32, +k: U32, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, +ev: {Mst.Plus(Mst.At(vs, u0), k) == Some{v} : Mu()},
  a: Told(Now{c, e, o, s}, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5)), +t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), +may: Yes(Fi.Touches.may(two, ts)), g: K.P2(Yes(Mst.Hot.is(s, u0, k) || Mst.Next.is(d, u0, U32.add(k, 1))), {Now{c, False{}, c && o, Mst.Hot.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1))} == q2 : Now})) -> Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)):
  (+p1, (_, (_, +l))) = a
  (+w, w2) = g
  +h2 = {Mst.Hot.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1)) : Mst.Hot}
  %w2 : Told(_, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5))
  %Equal.sym(Mu(), Me.Read(z, 0, 0), Me.Read(m, 0, 0), keeps(m, z, 0, v, x, 0, h, apart.to(v, 0, Mst.var.off(Mst.Hot.is(s, u0, k), Mst.Next.is(d, u0, U32.add(k, 1)), s, u0, k, d, n, kk, i, vs, z, v, ts, two, {==}, {==}, w, ev, l, t, may)))) : Told(Now{c, False{}, c && o, h2}, f, vs, _, Me.Read(z, 0, 5))
  (p1, (Unit{}, (either.free(c, o, f, vs, Me.Read(m, 0, 0), Me.Read(z, 0, 5), p1), Mst.cool.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, k, v, vs, ev, Mst.small(m, v, Sa.wrote.in.of(m, 0, v, x, z, W.changed(m, 0, v, x, z, h)))))))

def told.hot(q: Now, +q2: Now, +f: Mu(), +u0: U32, +k: U32, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, g: {puts.var(q, u0, k, d) == Some{q2} : Maybe<&2, Now>}, +ev: {Mst.Plus(Mst.At(vs, u0), k) == Some{v} : Mu()},
  a: Told(q, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5)), +t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), +may: Yes(Fi.Touches.may(two, ts))) -> Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)):
  match q:
    case Now{+c, +e, +o, +s}:
      told.hot.to(c, e, o, s, q2, f, u0, k, d, n, kk, i, m, z, v, x, h, vs, ts, two, ev, a, t, may, when(Mst.Hot.is(s, u0, k) || Mst.Next.is(d, u0, U32.add(k, 1)), Now{c, False{}, c && o, Mst.Hot.next(Mst.Next.is(d, u0, U32.add(k, 1)), u0, U32.add(k, 1))}, q2, g))

def told.spot(s: Mst.Spot, +q: Now, +q2: Now, +f: Mu(), +e: Sh.Exp, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, 0, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, +r: Mu(), g: {puts.spot(s, q, e, d) == Some{q2} : Maybe<&2, Now>}, mn: Mst.Means(s, r, vs), +er: {r == Some{v} : Mu()}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()},
  a: Told(q, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5)), t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), may: Yes(Fi.Touches.may(two, ts))) -> Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)):
  match s:
    case Mst.Spot.k{+k}:
      +e0 : {k == v : U32} = K.some.inj(U32, k, v, Equal.trans(Mu(), Some{k}, r, Some{v}, Equal.sym(Mu(), r, Some{k}, mn), er))
      told.k(U32.is_eq(v, 0), U32.is_eq(v, 5), q, q2, f, m, z, v, x, h, e, n, vs, {==}, {==}, (%e0 : {puts.k(U32.is_eq(_, 0), U32.is_eq(_, 5), Mst.Calm(e), q) == Some{q2} : Maybe<&2, Now>}; g), ex, a)
    case Mst.Spot.var{+u0, +k}:
      told.hot(q, q2, f, u0, k, d, n, kk, i, m, z, v, x, h, vs, ts, two, g, Equal.trans(Mu(), Mst.Plus(Mst.At(vs, u0), k), r, Some{v}, Equal.sym(Mu(), r, Mst.Plus(Mst.At(vs, u0), k), mn), er), a, t, may)
    case Mst.Spot.other{}:
      K.none.some(Now, Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)), q2, g)

def other.buffer(+b: U32, +v: U32, +j: U32, eo: {U32.is_eq(b, 0) == False{} : Bool}) -> {W.Apart(b, v, 0, j) == True{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(0, b), False{}, Q.eq.sym(b, 0, False{}, eo)) : {Bool.or(Bool.not(_), Bool.not(U32.is_eq(j, v))) == True{} : Bool}
  {==}

def told.at(c: Bool, o: Bool, +q: Now, +q2: Now, +f: Mu(), +b: U32, +yy: Sh.Exp, +e: Sh.Exp, +d: Sh.Code, +n: U32, +kk: U32, +i: U32, +m: Mm.Buffers, +z: Mm.Buffers, +v: U32, +x: U32, +h: {Me.Write(m, b, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}, +vs: Vs(), +ts: T.Touches(), +two: U32, +eo: {U32.is_eq(b, 0) == o : Bool}, g: {puts.at(c, o, q, yy, e, d) == Some{q2} : Maybe<&2, Now>},
  ey: {Me.Exp.eval(yy, n, vs, m) == Some{v} : Mu()}, ex: {Me.Exp.eval(e, n, vs, m) == Some{x} : Mu()}, a: Told(q, f, vs, Me.Read(m, 0, 0), Me.Read(m, 0, 5)), t: Xt.Subs(T.Code.touches(d, n, kk, i, vs, z), ts), may: Yes(Fi.Touches.may(two, ts))) -> Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)):
  match c o:
    case True{} True{}:
      told.spot(Mst.Spot.of(yy), q, q2, f, e, d, n, kk, i, m, z, v, x, (%Q.eq.of(b, 0, eo) : {Me.Write(m, _, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}; h), vs, ts, two, Me.Exp.eval(yy, n, vs, m), g, Mst.spot(yy, n, vs, m), ey, ex, a, t, may)
    case True{} False{}:
      %K.some.inj(Now, q, q2, g) : Told(_, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5))
      told.keep(q, f, vs, m, z, b, v, x, h, other.buffer(b, v, 0, eo), other.buffer(b, v, 5, eo), a)
    case False{} _:
      K.none.some(Now, Told(q2, f, vs, Me.Read(z, 0, 0), Me.Read(z, 0, 5)), q2, g)

def writes(+pp: Pp, +q: Now, +q2: Now, +w: Lf.Put.at, +u: Mm.Buffers, a: Rel(pp, q, Lf.Put.vs(w), Lf.Put.m(w), u), +f: {puts(q, Lf.Put.b(w), Lf.Put.y(w), Lf.Put.e(w), Lf.Put.d(w)) == Some{q2} : Maybe<&2, Now>}, ok: Lf.Put.ok(w, Pp.ts(pp))) ->
  Sigma<&2, &2, Mm.Buffers, u2 => K.P2({Me.Write(u, Lf.Put.b(w), Lf.Put.v(w), Lf.Put.x(w)) == Some{u2} : Maybe<&2, Mm.Buffers>}, Rel(pp, q2, Lf.Put.vs(w), Lf.Put.z(w), u2))>:
  match pp w:
    case Pp{+r, +two, +p} Lf.Put.at{+b, +yy, +e, +d, +n, +kk, +i, +vs, +v, +x, +m, +z}:
      (s, (+may, t)) = a
      (_, (ey, (ex, (_, (tc, +h))))) = ok
      (z, ((%s : {Me.Write(_, b, v, x) == Some{z} : Maybe<&2, Mm.Buffers>}; h), ({==}, (may, told.at(Sa.Three(b), U32.is_eq(b, 0), q, q2, p, b, yy, e, d, n, kk, i, m, z, v, x, h, vs, r, two, {==}, f, ey, ex, t, tc, may)))))

def end.of(+pp: Pp, r: Maybe<&2, Me.St>, -tu: T.Touches(), -tm: T.Touches(), +ws: Vs(), +w: Mm.Buffers, h: Lf.Out(~Pp, ~Now, ~Rel, pp, End(), r, tu, tm, Me.St{ws, w})) -> OneOf(Pp.f(pp), ws, Me.Read(w, 0, 0), Me.Read(w, 0, 5)):
  match pp h:
    case Pp{+ts, +two, +f} Tuple{+u, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{a, _}}}}}, _}}}:
      a

# LEMMA. From the status 0 and Many 0: behind the operation the status is 0, or Many is 0 and the word 5 is as before
def ops(+two: U32, +k: U32, +xs: Vs(), +v: Mm.Buffers, +ys: Vs(), +u: Mm.Buffers, +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, +m: None.more(xs), may: Yes(Fi.Touches.may(two, T.Code.touches(Ops(), 0, k, 0, xs, v))), h: {Me.Code.run(Ops(), 0, k, 0, xs, v) == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}) -> OneOf(Me.Read(v, 0, 5), ys, Me.Read(u, 0, 0), Me.Read(u, 0, 5)):
  +ts = T.Code.touches(Ops(), 0, k, 0, xs, v)
  +n = {(%Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, z) : Yes(Mst.Nope(_)); {==}) : Yes(Mst.Nope(Me.Read(v, 0, 0)))}
  end.of(Pp{ts, two, Me.Read(v, 0, 5)}, Me.Code.run(Ops(), 0, k, 0, xs, v), ts, ts, ys, u, Lf.code(~Pp, ~Now, ~Rel, ~Pp.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, Pp{ts, two, Me.Read(v, 0, 5)}, Ops(), Start(), End(), 0, k, 0, xs, v, v, Me.St{ys, u}, h, ops.flow(), ops.low(), Tl.subs.all(ts), ({==}, (may, (n, ((m, {==}), (Inl{n}, Unit{})))))))

# Behind the operation
# --------------------

def Calm() -> Now:
  Now{True{}, False{}, True{}, Mst.Hot.none{}}

def rest.flow() -> {Lf.Flow(~Now, ~clear, ~puts, ~meet, To.Tested(), Calm()) == Some{Calm()} : Maybe<&2, Now>}:
  {==}

def rest.low() -> {Lf.Code.low(To.Tested()) == True{} : Bool}:
  {==}

def calm.of(+pp: Pp, r: Maybe<&2, Me.St>, -tu: T.Touches(), -tm: T.Touches(), +ws: Vs(), +w: Mm.Buffers, h: Lf.Out(~Pp, ~Now, ~Rel, pp, Calm(), r, tu, tm, Me.St{ws, w})) -> Yes(Mst.Nope(Me.Read(w, 0, 0))):
  match pp h:
    case Pp{+ts, +two, +f} Tuple{+u, Tuple{_, Tuple{Tuple{_, Tuple{_, Tuple{a, _}}}, _}}}:
      a

# the status 0 stays
def zero(+two: U32, +ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +n: Yes(Mst.Nope(Me.Read(u, 0, 0))), may: Yes(Fi.Touches.may(two, T.Code.touches(To.Tested(), 0, 0, 0, ys, u))), h: {Me.Code.run(To.Tested(), 0, 0, 0, ys, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}) -> Yes(Mst.Nope(Me.Read(w, 0, 0))):
  +ts = T.Code.touches(To.Tested(), 0, 0, 0, ys, u)
  calm.of(Pp{ts, two, None{}}, Me.Code.run(To.Tested(), 0, 0, 0, ys, u), ts, ts, ws, w, Lf.code(~Pp, ~Now, ~Rel, ~Pp.ts, ~reads, ~clear, ~puts, ~meet, ~sets, ~one, ~other, ~writes, Pp{ts, two, None{}}, To.Tested(), Calm(), Calm(), 0, 0, 0, ys, u, u, Me.St{ws, w}, h, rest.flow(), rest.low(), Tl.subs.all(ts), ({==}, (may, (n, (Unit{}, (Inl{n}, Unit{})))))))

def Mid() -> Sh.Code:
  Sh.Code.if{Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given()}

def Ends(+c: Sh.Code, +ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers) -> Data:
  {Me.Code.run(c, 0, 0, 0, ys, u) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}

def Arm(c: Sh.Code) -> Sh.Code:
  match c:
    case Sh.Code.if{_, a, _, _}:
      a
    case Sh.Code.end{}:
      Sh.Code.end{}
    case Sh.Code.set{_, _, _}:
      Sh.Code.end{}
    case Sh.Code.put{_, _, _, _}:
      Sh.Code.end{}
    case Sh.Code.switch{_, _, _}:
      Sh.Code.end{}
    case Sh.Code.case{_, _}:
      Sh.Code.end{}

# nothing is given: the memory stays
def given.none(+ys: Vs(), +u: Mm.Buffers, +m: None.more(ys)) -> Ends(Ma.Given(), ys, u, ys, u):
  R.if.no(q => {q == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}, Ma.V(Ma.Many.var()), Arm(Ma.Given()), Ma.End(), Ma.End(), 0, 0, ys, u, 0, m, {==}, {==})

def same.st(+ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, h: {Some{Me.St{ys, u}} == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}) -> {w == u : Mm.Buffers}:
  Sps.quiet.end(ys, u, ws, w, h)

def either.still(b: Bool, +p: Maybe<&2, Me.St>, +q: Maybe<&2, Me.St>, +u: Mm.Buffers, +us: Vs(), +d: Mm.Buffers, h: {Bool.pick(Maybe<&2, Me.St>, b, p, q) == Some{Me.St{us, d}} : Maybe<&2, Me.St>}, f: {p == Some{Me.St{us, d}} : Maybe<&2, Me.St>} -> {d == u : Mm.Buffers}, g: {q == Some{Me.St{us, d}} : Maybe<&2, Me.St>} -> {d == u : Mm.Buffers}) -> {d == u : Mm.Buffers}:
  match b:
    case True{}:
      f(h)
    case False{}:
      g(h)

# a code that puts nothing
def still(c: Sh.Code, +q: Yes(Sps.Quiet(c)), +ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, h: Ends(c, ys, u, ws, w)) -> {w == u : Mm.Buffers}:
  match c:
    case Sh.Code.end{}:
      same.st(ys, u, ws, w, h)
    case Sh.Code.set{+i, +e, +d}:
      X.given(U32, Me.St, {w == u : Mm.Buffers}, Me.Exp.eval(e, 0, ys, u), x => Me.Code.run(d, 0, 0, 0, Me.With(U32, ys, i, 0, x), u), Me.St{ws, w}, h, +x => _ => r => still(d, q, Me.With(U32, ys, i, 0, x), u, ws, w, r))
    case Sh.Code.put{+b, +a, +e, +d}:
      K.ff({w == u : Mm.Buffers}, q)
    case Sh.Code.if{+t, +a, +b, +d}:
      +r0 = K.and.r(Sps.Quiet(a), Sps.Quiet(b) && Sps.Quiet(d), q)
      X.given(U32, Me.St, {w == u : Mm.Buffers}, Me.Exp.eval(t, 0, ys, u), x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, 0, 0, ys, u), Me.Code.run(b, 0, 0, 0, ys, u)), us => m => Me.Code.run(d, 0, 0, 0, us, m)), Me.St{ws, w}, h,
        +x => _ => g => C.ran({w == u : Mm.Buffers}, Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, 0, 0, 0, ys, u), Me.Code.run(b, 0, 0, 0, ys, u)), us => m => Me.Code.run(d, 0, 0, 0, us, m), Me.St{ws, w}, g,
          +us => +m => e => r => Equal.trans(Mm.Buffers, w, m, u, still(d, K.and.r(Sps.Quiet(b), Sps.Quiet(d), r0), us, m, ws, w, r),
            either.still(U32.is_ne(x, 0), Me.Code.run(a, 0, 0, 0, ys, u), Me.Code.run(b, 0, 0, 0, ys, u), u, us, m, e,
              k => still(a, K.and.l(Sps.Quiet(a), Sps.Quiet(b) && Sps.Quiet(d), q), ys, u, us, m, k), k => still(b, K.and.l(Sps.Quiet(b), Sps.Quiet(d), r0), ys, u, us, m, k)))))
    case Sh.Code.switch{+e, +a, +d}:
      K.ff({w == u : Mm.Buffers}, q)
    case Sh.Code.case{+a, +d}:
      K.ff({w == u : Mm.Buffers}, q)

# the numbers under 71 are operations: no float
def mid.still(+ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +c: U32, +hc: To.Var(ys, Ma.Code(), c), +l: Yes(U32.is_lt(U32.and(c, 127), 71)), +m: None.more(ys), h: Ends(Mid(), ys, u, ws, w)) -> {w == u : Mm.Buffers}:
  same.st(ys, u, ws, w, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{ys, u}}, Me.Code.run(Mid(), 0, 0, 0, ys, u), Some{Me.St{ws, w}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Mid(), 0, 0, 0, ys, u), Some{Me.St{ys, u}},
    R.if.yes(q => {q == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}, Ks.Tested.e2(), Ma.End(), Ma.Floats(), Ma.Given(), 0, 0, ys, u, Me.Bit(U32.is_lt(U32.and(c, 127), 71)), Tm.below(ys, u, c, 71, hc), Tm.bit.yes(U32.is_lt(U32.and(c, 127), 71), l), given.none(ys, u, m))), h))

def tail.still(+a: Sh.Code, +ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +h: {R.Then(Me.Code.run(a, 0, 0, 0, ys, u), Ks.Turn.tail(), 0, 0) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}, f: @+us: Vs() -> @+d: Mm.Buffers -> Ends(a, ys, u, us, d) -> {d == u : Mm.Buffers}) -> {w == u : Mm.Buffers}:
  C.ran({w == u : Mm.Buffers}, Me.Code.run(a, 0, 0, 0, ys, u), us => d => Me.Code.run(Ks.Turn.tail(), 0, 0, 0, us, d), Me.St{ws, w}, h,
    +us => +d => e => r => Equal.trans(Mm.Buffers, w, d, u, still(Ks.Turn.tail(), {==}, us, d, ws, w, r), f(us)(d)(e)))

def bit.not(b: Bool, h: {b == False{} : Bool}) -> {U32.is_ne(Me.Bit(b), 0) == False{} : Bool}:
  match b:
    case True{}:
      K.ft({U32.is_ne(Me.Bit(True{}), 0) == False{} : Bool}, h)
    case False{}:
      {==}

def rest.by(b: Bool, +ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +c: U32, +hc: To.Var(ys, Ma.Code(), c), +l: Yes(U32.is_lt(U32.and(c, 127), 71)), +m: None.more(ys), +e: {U32.is_lt(U32.and(c, 127), 6) == b : Bool}, h: Ends(To.Tested(), ys, u, ws, w)) -> {w == u : Mm.Buffers}:
  match b:
    case True{}:
      tail.still(Ks.Tested.b1(), ys, u, ws, w,
        Equal.trans(Maybe<&2, Me.St>, R.Then(Me.Code.run(Ks.Tested.b1(), 0, 0, 0, ys, u), Ks.Turn.tail(), 0, 0), Me.Code.run(To.Tested(), 0, 0, 0, ys, u), Some{Me.St{ws, w}},
          Equal.sym(Maybe<&2, Me.St>, Me.Code.run(To.Tested(), 0, 0, 0, ys, u), R.Then(Me.Code.run(Ks.Tested.b1(), 0, 0, 0, ys, u), Ks.Turn.tail(), 0, 0),
            R.if.yes(q => {q == R.Then(Me.Code.run(Ks.Tested.b1(), 0, 0, 0, ys, u), Ks.Turn.tail(), 0, 0) : Maybe<&2, Me.St>}, Ks.Tested.e1(), Ks.Tested.b1(), Mid(), Ks.Turn.tail(), 0, 0, ys, u, Me.Bit(U32.is_lt(U32.and(c, 127), 6)), Tm.below(ys, u, c, 6, hc), Tm.bit.yes(U32.is_lt(U32.and(c, 127), 6), e), {==})), h),
        +us => +d => r => still(Ks.Tested.b1(), {==}, ys, u, us, d, r))
    case False{}:
      tail.still(Mid(), ys, u, ws, w, Equal.trans(Maybe<&2, Me.St>, R.Then(Me.Code.run(Mid(), 0, 0, 0, ys, u), Ks.Turn.tail(), 0, 0), Me.Code.run(To.Tested(), 0, 0, 0, ys, u), Some{Me.St{ws, w}},
        Equal.sym(Maybe<&2, Me.St>, Me.Code.run(To.Tested(), 0, 0, 0, ys, u), R.Then(Me.Code.run(Mid(), 0, 0, 0, ys, u), Ks.Turn.tail(), 0, 0), To.run.no(Ks.Tested.e1(), Ks.Tested.b1(), Mid(), Ks.Turn.tail(), ys, u, Me.Bit(U32.is_lt(U32.and(c, 127), 6)), Tm.below(ys, u, c, 6, hc), bit.not(U32.is_lt(U32.and(c, 127), 6), e))), h),
        +us => +d => r => mid.still(ys, u, us, d, c, hc, l, m, r))

# A number from 71 on is no operation
# -----------------------------------

def Under(c: Sh.Code, +i: U32) -> Bool:
  match c:
    case Sh.Code.case{_, rest}:
      U32.is_lt(i, 71) && Under(rest, U32.inc(i))
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, _}:
      False{}
    case Sh.Code.put{_, _, _, _}:
      False{}
    case Sh.Code.if{_, _, _, _}:
      False{}
    case Sh.Code.switch{_, _, _}:
      False{}

def apart.of(b: Bool, +i: U32, +k: U32, +e: {U32.is_eq(i, k) == b : Bool}, +l: Yes(U32.is_lt(i, 71)), +h: {U32.is_lt(k, 71) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ft({True{} == False{} : Bool}, Equal.trans(Bool, True{}, U32.is_lt(i, 71), False{}, Equal.sym(Bool, U32.is_lt(i, 71), True{}, l), (%Equal.sym(U32, i, k, Q.eq.of(i, k, e)) : {U32.is_lt(_, 71) == False{} : Bool}; h)))

def none(c: Sh.Code, +k: U32, +i: U32, +h: {U32.is_lt(k, 71) == False{} : Bool}, +o: Yes(Under(c, i)), +xs: Vs(), +v: Mm.Buffers) -> {Me.Code.run(c, 0, k, i, xs, v) == Some{Me.St{xs, v}} : Maybe<&2, Me.St>}:
  match c:
    case Sh.Code.case{+a, +rest}:
      %Equal.sym(Bool, U32.is_eq(i, k), False{}, apart.of(U32.is_eq(i, k), i, k, {==}, K.and.l(U32.is_lt(i, 71), Under(rest, U32.inc(i)), o), h)) : {Bool.pick(Maybe<&2, Me.St>, _, Me.Code.run(a, 0, k, i, xs, v), Me.Code.run(rest, 0, k, U32.inc(i), xs, v)) == Some{Me.St{xs, v}} : Maybe<&2, Me.St>}
      none(rest, k, U32.inc(i), h, K.and.r(U32.is_lt(i, 71), Under(rest, U32.inc(i)), o), xs, v)
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+a, +b, +d}:
      K.ff({Me.Code.run(Sh.Code.set{a, b, d}, 0, k, i, xs, v) == Some{Me.St{xs, v}} : Maybe<&2, Me.St>}, o)
    case Sh.Code.put{+a, +b, +e, +d}:
      K.ff({Me.Code.run(Sh.Code.put{a, b, e, d}, 0, k, i, xs, v) == Some{Me.St{xs, v}} : Maybe<&2, Me.St>}, o)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.ff({Me.Code.run(Sh.Code.if{t, a, b, d}, 0, k, i, xs, v) == Some{Me.St{xs, v}} : Maybe<&2, Me.St>}, o)
    case Sh.Code.switch{+e, +a, +d}:
      K.ff({Me.Code.run(Sh.Code.switch{e, a, d}, 0, k, i, xs, v) == Some{Me.St{xs, v}} : Maybe<&2, Me.St>}, o)

def under.all() -> Yes(Under(Ops(), 0)):
  {==}

# The whole turn
# --------------

def Five(+v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  Sa.Alt(Yes(Mst.Nope(Me.Read(w, 0, 0))), {Me.Read(w, 0, 5) == Me.Read(v, 0, 5) : Mu()})

def from.ops(+two: U32, +v: Mm.Buffers, +ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +c: U32, +hc: To.Var(ys, Ma.Code(), c), +l: Yes(U32.is_lt(U32.and(c, 127), 71)), +may: Yes(Fi.Touches.may(two, T.Code.touches(To.Tested(), 0, 0, 0, ys, u))), +h: Ends(To.Tested(), ys, u, ws, w), o: OneOf(Me.Read(v, 0, 5), ys, Me.Read(u, 0, 0), Me.Read(u, 0, 5))) -> Five(v, w):
  match o:
    case Inl{+n}:
      Inl{zero(two, ys, u, ws, w, n, may, h)}
    case Inr{Tuple{+m, +f}}:
      Inr{(%Equal.sym(Mm.Buffers, w, u, rest.by(U32.is_lt(U32.and(c, 127), 6), ys, u, ws, w, c, hc, l, m, {==}, h)) : {Me.Read(_, 0, 5) == Me.Read(v, 0, 5) : Mu()}; f)}

def by.code(b: Bool, +two: U32, +xs: Vs(), +v: Mm.Buffers, +ys: Vs(), +u: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +c: U32, +hc: To.Var(xs, Ma.Code(), c), +e: {U32.is_lt(U32.and(c, 127), 71) == b : Bool}, +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, +m: None.more(xs), +m1: Yes(Fi.Touches.may(two, T.Code.touches(Ops(), 0, U32.and(c, 127), 0, xs, v))), +m2: Yes(Fi.Touches.may(two, T.Code.touches(To.Tested(), 0, 0, 0, ys, u))),
  +r: {Me.Code.run(Ops(), 0, U32.and(c, 127), 0, xs, v) == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}, +h: Ends(To.Tested(), ys, u, ws, w)) -> Five(v, w):
  match b:
    case True{}:
      from.ops(two, v, ys, u, ws, w, c, To.kept(Ma.Code(), xs, v, U32.and(c, 127), ys, u, c, {==}, r, hc), e, m2, h, ops(two, U32.and(c, 127), xs, v, ys, u, z, m, m1, r))
    case False{}:
      +uv = {same.st(xs, v, ys, u, Equal.trans(Maybe<&2, Me.St>, Some{Me.St{xs, v}}, Me.Code.run(Ops(), 0, U32.and(c, 127), 0, xs, v), Some{Me.St{ys, u}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ops(), 0, U32.and(c, 127), 0, xs, v), Some{Me.St{xs, v}}, none(Ops(), U32.and(c, 127), 0, e, under.all(), xs, v)), r)) : {u == v : Mm.Buffers}}
      Inl{zero(two, ys, u, ws, w, (%Equal.sym(Mm.Buffers, u, v, uv) : Yes(Mst.Nope(Me.Read(_, 0, 0))); (%Equal.sym(Mu(), Me.Read(v, 0, 0), Some{0}, z) : Yes(Mst.Nope(_)); {==})), m2, h)}

def May(+two: U32, +ts: T.Touches()) -> Data:
  Yes(Fi.Touches.may(two, ts))

# a list of two parts
def may.l(xs: T.Touches(), +ys: T.Touches(), +two: U32, h: May(two, T.Both(xs, ys))) -> May(two, xs):
  match xs:
    case Nil{}:
      {==}
    case Con{+t, +rest}:
      +h0 = h
      K.and.i(Fi.Touch.may(two, t), Fi.Touches.may(two, rest), K.and.l(Fi.Touch.may(two, t), Fi.Touches.may(two, T.Both(rest, ys)), h0), may.l(rest, ys, two, K.and.r(Fi.Touch.may(two, t), Fi.Touches.may(two, T.Both(rest, ys)), h0)))

def may.r(xs: T.Touches(), +ys: T.Touches(), +two: U32, h: May(two, T.Both(xs, ys))) -> May(two, ys):
  match xs:
    case Nil{}:
      h
    case Con{+t, +rest}:
      may.r(rest, ys, two, K.and.r(Fi.Touch.may(two, t), Fi.Touches.may(two, T.Both(rest, ys)), h))

def may.after(+m: Maybe<&2, Me.St>, -f: Vs() -> Mm.Buffers -> T.Touches(), +two: U32, +us: Vs(), +u: Mm.Buffers, +e: {m == Some{Me.St{us, u}} : Maybe<&2, Me.St>}, h: May(two, T.After(m, f))) -> May(two, f(us)(u)):
  (%e : May(two, T.After(_, f)); h)

# what the parts of the turn touch
def may.sw(+two: U32, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +may: May(two, Sq.Of(Ma.Turn(), 0, 0, vs, v)), +h: Ends(Ks.Turn.head(), vs, v, xs, v)) -> May(two, Sq.Of(Ks.Turn.sw(), 0, 0, xs, v)):
  may.r(Sq.Of(Ks.Turn.head(), 0, 0, vs, v), Sq.Of(Ks.Turn.sw(), 0, 0, xs, v), two,
    (%Sq.ran(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, v, xs, v, {==}, h) : May(two, _); (%Ks.turn.split() : May(two, Sq.Of(_, 0, 0, vs, v)); may)))

def may.both(+two: U32, +xs: Vs(), +v: Mm.Buffers, +n: U32, +e: {Me.Exp.eval(To.Which(), 0, xs, v) == Some{n} : Mu()}, +may: May(two, Sq.Of(Ks.Turn.sw(), 0, 0, xs, v))) -> May(two, T.Both(Sq.Of(Ops(), n, 0, xs, v), T.After(Me.Code.run(Ops(), 0, n, 0, xs, v), ws => w => Sq.Of(To.Tested(), 0, 0, ws, w)))):
  (%To.choice(Ops(), To.Tested(), xs, v, n, e) : May(two, _); may)

def five.at(+two: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +full: Gt.Full(vs), +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, +may: May(two, Sq.Of(Ma.Turn(), 0, 0, vs, v)), +run: Ends(Ma.Turn(), vs, v, ws, w), +xs: Vs(), +ys: Vs(), +u: Mm.Buffers, +h: Ends(Ks.Turn.head(), vs, v, xs, v), +c: U32, +hc: To.Var(xs, Ma.Code(), c),
  +a: {Me.Exp.eval(To.Which(), 0, xs, v) == Some{U32.and(c, 127)} : Mu()}, +r: {Me.Code.run(Ops(), 0, U32.and(c, 127), 0, xs, v) == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}) -> Five(v, w):
  +A = T.After(Me.Code.run(Ops(), 0, U32.and(c, 127), 0, xs, v), ws => w => Sq.Of(To.Tested(), 0, 0, ws, w))
  +b = may.both(two, xs, v, U32.and(c, 127), a, may.sw(two, vs, v, xs, may, h))
  by.code(U32.is_lt(U32.and(c, 127), 71), two, xs, v, ys, u, ws, w, c, hc, {==}, z, Aq.many(vs, v, xs, full, h),
    may.l(Sq.Of(Ops(), U32.and(c, 127), 0, xs, v), A, two, b),
    may.after(Me.Code.run(Ops(), 0, U32.and(c, 127), 0, xs, v), ws => w => Sq.Of(To.Tested(), 0, 0, ws, w), two, ys, u, r, may.r(Sq.Of(Ops(), U32.and(c, 127), 0, xs, v), A, two, b)),
    r, Equal.trans(Maybe<&2, Me.St>, Me.Code.run(To.Tested(), 0, 0, 0, ys, u), Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), Some{Me.St{ws, w}}, Equal.sym(Maybe<&2, Me.St>, Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v), Me.Code.run(To.Tested(), 0, 0, 0, ys, u), Gt.turn.last(U32.and(c, 127), vs, v, xs, v, ys, u, h, a, r)), run))

def five.mid(+two: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +full: Gt.Full(vs), +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, +may: May(two, Sq.Of(Ma.Turn(), 0, 0, vs, v)), +run: Ends(Ma.Turn(), vs, v, ws, w), +k: U32, +xs: Vs(), +ys: Vs(), +u: Mm.Buffers, +h: Ends(Ks.Turn.head(), vs, v, xs, v), +a: {Me.Exp.eval(To.Which(), 0, xs, v) == Some{k} : Mu()},
  +r: {Me.Code.run(Ops(), 0, k, 0, xs, v) == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}) -> Five(v, w):
  X.given(U32, U32, Five(v, w), Me.At(U32, xs, Ma.Code(), 0), +x => Me.Bin.eval(Sh.Bin.and{}, x, 127), k, a, +c => +hc => e =>
    +q = {Equal.sym(U32, U32.and(c, 127), k, K.some.inj(U32, U32.and(c, 127), k, e)) : {k == U32.and(c, 127) : U32}}
    five.at(two, vs, v, ws, w, full, z, may, run, xs, ys, u, h, c, hc, (%q : {Me.Exp.eval(To.Which(), 0, xs, v) == Some{_} : Mu()}; a), (%q : {Me.Code.run(Ops(), 0, _, 0, xs, v) == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}; r)))

def five.of(+two: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +full: Gt.Full(vs), +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, +may: May(two, Sq.Of(Ma.Turn(), 0, 0, vs, v)), +run: Ends(Ma.Turn(), vs, v, ws, w), m: Sigma<&2, &2, Gt.Mid, m => Gt.Mid.is(vs, v, m)>) -> Five(v, w):
  match m:
    case Tuple{Gt.Mid{+k, +xs, +y, +ys, +u}, Tuple{+h, Tuple{+a, +r}}}:
      +e = {still(Ks.Turn.head(), {==}, vs, v, xs, y, h) : {y == v : Mm.Buffers}}
      five.mid(two, vs, v, ws, w, full, z, may, run, k, xs, ys, u, (%e : Ends(Ks.Turn.head(), vs, v, xs, _); h), (%e : {Me.Exp.eval(To.Which(), 0, xs, _) == Some{k} : Mu()}; a), (%e : {Me.Code.run(Ops(), 0, k, 0, xs, _) == Some{Me.St{ys, u}} : Maybe<&2, Me.St>}; r))

# LEMMA. From the status 0: the status behind the turn is 0, or the word 5 is as before
def five(+two: U32, +vs: Vs(), +v: Mm.Buffers, +ws: Vs(), +w: Mm.Buffers, +full: Gt.Full(vs), +z: {Me.Read(v, 0, 0) == Some{0} : Mu()}, +may: Yes(Fi.Touches.may(two, T.Code.touches(Ma.Turn(), 0, 0, 0, vs, v))), +run: {Me.Code.run(Ma.Turn(), 0, 0, 0, vs, v) == Some{Me.St{ws, w}} : Maybe<&2, Me.St>}) -> Five(v, w):
  five.of(two, vs, v, ws, w, full, z, may, run, Gt.mid(vs, v, Me.St{ws, w}, run))
