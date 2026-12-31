import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./run.bend as R
import ./group_turn.bend as Gt
import ./turn_same.bend as Ts
import ./lets.bend as Le
import ./lane_same.bend as La

# What a turn at a marked instruction reads of the lane's own variables
# =====================================================================
#
# LEMMA turn of ./lane_same.bend leaves the variables of the machine open. Here those of the lane are open too, but for five: On, Rel, Goes, Again, and Early.var, by which Go.early takes one of two functions.
# So the walk of the plain machine and the lane do the same turn, although only the lane has read boards and looked at frames before it.

def Falses(n: Nat) -> Ts.Mask():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{False{}, Falses(p)}

# m, and these five
def Five(+m: Ts.Mask()) -> Ts.Mask():
  Ts.Mask.with(Ts.Mask.with(Ts.Mask.with(Ts.Mask.with(Ts.Mask.with(List.append(&2, Bool, m, Falses(La.More())), G.On(), 0, True{}), G.Rel(), 0, True{}), G.Goes(), 0, True{}), G.Again(), 0, True{}), G.Early.var(), 0, True{})

def Kept() -> Ts.Mask():
  Five(Ts.Kept())

def Seen() -> Ts.Mask():
  Five(Ts.Seen())

def Last() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Ts.No(), Seen()))

def flow.head() -> {Ts.Code.flow(Ks.Turn.head(), Kept()) == Some{Seen()} : Ts.Masks()}:
  {==}

def flow.no() -> {Ts.Code.flow(Ts.No(), Seen()) == Some{Last()} : Ts.Masks()}:
  {==}

# r ends as s, and k is the part of the mask that counts
def kept(+k: Ts.Mask(), +n: Ts.Mask(), +r: R.End(), +s: Me.St, e: {Ts.Mask.meet(k, n) == k : Ts.Mask()}, h: La.Same(n, r, s)) -> La.Same(k, r, s):
  %e : La.Same(_, r, s)
  La.less(Ts.Mask.meet(k, n), n, r, s, h, vs => Ts.meet.r(vs, k, n), vs => Ts.meet.r(vs, k, n))

# Two runs of a part of the turn
# ------------------------------

def Vs() -> Data:
  Gt.Vars()

# they agree on m
def Ag(+m: Ts.Mask(), +vs: Vs(), +us: Vs()) -> Data:
  Gc.And({Ts.Only(vs, m) == Ts.Only(us, m) : Vs()}, Gc.And(La.Fits(vs), La.Fits(us)))

# the other run ends too, with the same buffers, and Q says what the variables have then
def Ends(-Q: Vs() -> Vs() -> Data, +r: R.End(), s: Me.St) -> Data:
  match s:
    case Me.St{+ws, +u}:
      Hp.Ex(Vs(), xs => Gc.And({r == Some{Me.St{xs, u}} : R.End()}, Q(ws, xs)))

def of.same(+n: Ts.Mask(), +r: R.End(), s: Me.St, h: La.Same(n, r, s)) -> Ends(vs => us => Ag(n, vs, us), r, s):
  match s h:
    case Me.St{_, _} Tuple{+xs, Tuple{e, Tuple{q, Tuple{a, b}}}}:
      (xs, (e, (q, (a, b))))

def to.same(+n: Ts.Mask(), +r: R.End(), s: Me.St, h: Ends(vs => us => Ag(n, vs, us), r, s)) -> La.Same(n, r, s):
  match s h:
    case Me.St{_, _} Tuple{+xs, Tuple{e, Tuple{q, Tuple{a, b}}}}:
      (xs, (e, (q, (a, b))))

def part(+m: Ts.Mask(), +n: Ts.Mask(), +vs: Vs(), +us: Vs(), +e: {Ts.Mask.meet(m, n) == m : Ts.Mask()}, h: Ag(n, vs, us)) -> Ag(m, vs, us):
  (q, fs) = h
  ((%e : {Ts.Only(vs, _) == Ts.Only(us, _) : Vs()}; Ts.move(Ts.Mask.meet(m, n), n, vs, us, q, Ts.meet.r(vs, m, n), Ts.meet.r(us, m, n))), fs)

# a part whose code says it alone. n: the mask after it, m2: what counts of it
def flows(+c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +m2: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +f: {Ts.Code.flow(c, m) == Some{n} : Ts.Masks()}, +e: {Ts.Mask.meet(m2, n) == m2 : Ts.Mask()}, h: Ag(m, vs, us), run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) ->
  Ends(ws => xs => Ag(m2, ws, xs), R.Run(c, k, i, us, v), s):
  (q, (fv, fu)) = h
  of.same(m2, R.Run(c, k, i, us, v), s, kept(m2, n, R.Run(c, k, i, us, v), s, e, La.same(c, k, i, m, n, vs, us, v, s, f, q, fv, fu, run)))

def end.is(o: R.End(), +k: U32, +i: U32) -> {R.Then(o, Ma.End(), k, i) == o : R.End()}:
  match o:
    case None{}:
      {==}
    case Some{Me.St{_, _}}:
      {==}

def end.on(-Q: Vs() -> Vs() -> Data, +o: R.End(), +k: U32, +i: U32, +s: Me.St, h: Ends(Q, o, s)) -> Ends(Q, R.Then(o, Ma.End(), k, i), s):
  %Equal.sym(R.End(), R.Then(o, Ma.End(), k, i), o, end.is(o, k, i)) : Ends(Q, _, s)
  h

def end.off(+o: R.End(), +k: U32, +i: U32, +s: Me.St, h: {R.Then(o, Ma.End(), k, i) == Some{s} : R.End()}) -> {o == Some{s} : R.End()}:
  %end.is(o, k, i) : {_ == Some{s} : R.End()}
  h

def Case(-Q: Vs() -> Vs() -> Data, +b: Bool, +t: Sh.Exp, +c: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St) -> Type:
  @+z: U32 -> R.Is(t, vs, v, z) -> {U32.is_ne(z, 0) == b : Bool} -> {R.Run(c, k, i, vs, v) == Some{s} : R.End()} -> Ends(Q, R.Run(c, k, i, us, v), s)

def test.at(b: Bool, -Q: Vs() -> Vs() -> Data, +t: Sh.Exp, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +z: U32, +p: R.Is(t, vs, v, z), +g: R.Is(t, us, v, z), +e: {U32.is_ne(z, 0) == b : Bool},
  run: {R.Then(Bool.pick(R.End(), b, R.Run(c, k, i, vs, v), R.Run(d, k, i, vs, v)), Ma.End(), k, i) == Some{s} : R.End()}, yes: Case(Q, True{}, t, c, k, i, vs, us, v, s), no: Case(Q, False{}, t, d, k, i, vs, us, v, s)) -> Ends(Q, R.Run(Sh.Code.if{t, c, d, Ma.End()}, k, i, us, v), s):
  match b:
    case True{}:
      R.if.yes(o => Ends(Q, o, s), t, c, d, Ma.End(), k, i, us, v, z, g, e, end.on(Q, R.Run(c, k, i, us, v), k, i, s, yes(z)(p)(e)(end.off(R.Run(c, k, i, vs, v), k, i, s, run))))
    case False{}:
      R.if.no(o => Ends(Q, o, s), t, c, d, Ma.End(), k, i, us, v, z, g, e, end.on(Q, R.Run(d, k, i, us, v), k, i, s, no(z)(p)(e)(end.off(R.Run(d, k, i, vs, v), k, i, s, run))))

# a test, and nothing behind it
def test(-Q: Vs() -> Vs() -> Data, +t: Sh.Exp, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +ok: Ts.Yes(Ts.Exp.reads(t, m)), h: Ag(m, vs, us), run: {R.Run(Sh.Code.if{t, c, d, Ma.End()}, k, i, vs, v) == Some{s} : R.End()},
  yes: Case(Q, True{}, t, c, k, i, vs, us, v, s), no: Case(Q, False{}, t, d, k, i, vs, us, v, s)) -> Ends(Q, R.Run(Sh.Code.if{t, c, d, Ma.End()}, k, i, us, v), s):
  (+q, _) = h
  X.given(U32, Me.St, Ends(Q, R.Run(Sh.Code.if{t, c, d, Ma.End()}, k, i, us, v), s), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(c, k, i, vs, v), R.Run(d, k, i, vs, v)), Ma.End(), k, i), s, run, +z => +p => r =>
    test.at(U32.is_ne(z, 0), Q, t, c, d, k, i, vs, us, v, s, z, p, Ts.value(t, m, vs, us, v, z, ok, q, p), {==}, r, yes, no))

# one part and the next. P: what the variables have between the two
def Next(-P: Vs() -> Vs() -> Data, -Q: Vs() -> Vs() -> Data, +d: Sh.Code, +k: U32, +i: U32, +s: Me.St) -> Type:
  @+ws: Vs() -> @+xs: Vs() -> @+u: Mm.Buffers -> P(ws, xs) -> {R.Run(d, k, i, ws, u) == Some{s} : R.End()} -> Ends(Q, R.Run(d, k, i, xs, u), s)

def on.of(-P: Vs() -> Vs() -> Data, -Q: Vs() -> Vs() -> Data, +d: Sh.Code, +k: U32, +i: U32, +ws: Vs(), +u: Mm.Buffers, +s: Me.St, +r: R.End(), h: Ends(P, r, Me.St{ws, u}), run: {R.Run(d, k, i, ws, u) == Some{s} : R.End()}, f: Next(P, Q, d, k, i, s)) -> Ends(Q, R.Then(r, d, k, i), s):
  (+xs, (e, p)) = h
  R.then(o => Ends(Q, o, s), r, d, k, i, xs, u, e, f(ws)(xs)(u)(p)(run))

def on(-P: Vs() -> Vs() -> Data, -Q: Vs() -> Vs() -> Data, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, run: {R.Run(G.Seq(c, d), k, i, vs, v) == Some{s} : R.End()},
  g: @+t: Me.St -> {R.Run(c, k, i, vs, v) == Some{t} : R.End()} -> Ends(P, R.Run(c, k, i, us, v), t), f: Next(P, Q, d, k, i, s)) -> Ends(Q, R.Run(G.Seq(c, d), k, i, us, v), s):
  C.ran(Ends(Q, R.Then(R.Run(c, k, i, us, v), d, k, i), s), R.Run(c, k, i, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, run, +ws => +u => h => r => on.of(P, Q, d, k, i, ws, u, s, R.Run(c, k, i, us, v), g(Me.St{ws, u})(h), r, f))

# The search of a scan
# --------------------
#
# Scan.find leaves in GL and GH the word that it looked at last. It says by T whether that word points to a cell to move, and nobody reads the two when it did not. So they are the same in both runs, or T is 0

def Two(+m: Ts.Mask()) -> Ts.Mask():
  Ts.Mask.with(Ts.Mask.with(m, G.GL(), 0, True{}), G.GH(), 0, True{})

def Low() -> Ts.Mask():
  Ts.Mask.with(Ts.Mask.with(Seen(), G.T(), 0, True{}), G.KL(), 0, True{})

def High() -> Ts.Mask():
  Two(Low())

# T is 0, or the list has no such variable, and then nobody can read it
def Zero(+vs: Vs()) -> Data:
  Gc.Alt(La.V(vs, G.T(), 0), {Me.At(U32, vs, G.T(), 0) == None{} : Maybe<&2, U32>})

def Found(+vs: Vs(), +us: Vs()) -> Data:
  Gc.And(Ag(Low(), vs, us), Gc.Alt(Zero(vs), Ag(High(), vs, us)))

def found(+vs: Vs(), +us: Vs(), +h: Ag(High(), vs, us)) -> Found(vs, us):
  (part(Low(), High(), vs, us, {==}, h), Inr{h})

def found.end(+r: R.End(), s: Me.St, h: Ends(ws => xs => Ag(High(), ws, xs), r, s)) -> Ends(ws => xs => Found(ws, xs), r, s):
  match s h:
    case Me.St{+ws, +u} Tuple{+xs, Tuple{e, +a}}:
      (xs, (e, found(ws, xs, a)))

def Looks() -> Sh.Exp:
  Ma.And(Ma.Eq(G.V(G.T()), G.K(0)), Ma.Lt(G.V(G.KL()), G.Reg(24)))

def Look() -> Sh.Code:
  Ma.Let(G.GL(), G.Bulk.at(G.V(G.KL())), Ma.Let(G.GH(), G.Bulk.high(G.V(G.KL())),
    Ma.Let(G.T(), G.Bulk.within(G.Reg(20), G.Reg(22)), G.When(Ma.Eq(G.V(G.T()), G.K(0)), Ma.Let(G.KL(), Ma.Add(G.V(G.KL()), G.K(8)), Ma.End())))))

def find.is() -> {G.Scan.find() == G.When(Looks(), Look()) : Sh.Code}:
  {==}

def Lk() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Look(), Low()))

def Fd() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(G.Scan.find(), High()))

def stop.is(+vs: Vs(), +us: Vs(), +v: Mm.Buffers, s: Me.St, h: Found(vs, us), e: {Some{Me.St{vs, v}} == Some{s} : R.End()}) -> Ends(ws => xs => Found(ws, xs), Some{Me.St{us, v}}, s):
  %K.some.inj(Me.St, Me.St{vs, v}, s, e) : Ends(ws => xs => Found(ws, xs), Some{Me.St{us, v}}, _)
  (us, ({==}, h))

def find.of(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +l: Ag(Low(), vs, us), h: Gc.Alt(Zero(vs), Ag(High(), vs, us)), run: {R.Run(G.Scan.find(), k, i, vs, v) == Some{s} : R.End()}) -> Ends(ws => xs => Found(ws, xs), R.Run(G.Scan.find(), k, i, us, v), s):
  match h:
    case Inl{+z}:
      test(ws => xs => Found(ws, xs), Looks(), Look(), Ma.End(), k, i, Low(), vs, us, v, s, {==}, l, run, _ => _ => _ => r => found.end(R.Run(Look(), k, i, us, v), s, flows(Look(), k, i, Low(), Lk(), High(), vs, us, v, s, {==}, {==}, l, r)), _ => _ => _ => r => stop.is(vs, us, v, s, (l, Inl{z}), r))
    case Inr{a}:
      found.end(R.Run(G.Scan.find(), k, i, us, v), s, flows(G.Scan.find(), k, i, High(), Fd(), High(), vs, us, v, s, {==}, {==}, a, run))

# LEMMA
def find(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, h: Found(vs, us), run: {R.Run(G.Scan.find(), k, i, vs, v) == Some{s} : R.End()}) -> Ends(ws => xs => Found(ws, xs), R.Run(G.Scan.find(), k, i, us, v), s):
  (+l, a) = h
  find.of(k, i, vs, us, v, s, l, a, run)

def finds(n: Nat, +j: U32, +k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, h: Found(vs, us), run: {R.Run(G.Each(~(_ => G.Scan.find()), n, j), k, i, vs, v) == Some{s} : R.End()}) -> Ends(ws => xs => Found(ws, xs), R.Run(G.Each(~(_ => G.Scan.find()), n, j), k, i, us, v), s):
  match n:
    case 0n:
      stop.is(vs, us, v, s, h, run)
    case 1n+(+p):
      on(ws => xs => Found(ws, xs), ws => xs => Found(ws, xs), G.Scan.find(), G.Each(~(_ => G.Scan.find()), p, U32.inc(j)), k, i, vs, us, v, s, run, +t => r => find(k, i, vs, us, v, t, h, r), +ws => +xs => +u => g => r => finds(p, U32.inc(j), k, i, ws, xs, u, s, g, r))

# T says that a word is there, so it is the same in both
def there(+vs: Vs(), +us: Vs(), +v: Mm.Buffers, +z: U32, +p: R.Is(G.V(G.T()), vs, v, z), +e: {U32.is_ne(z, 0) == True{} : Bool}, h: Gc.Alt(Zero(vs), Ag(High(), vs, us))) -> Ag(High(), vs, us):
  match h:
    case Inl{Inl{o}}:
      K.ft(Ag(High(), vs, us), Equal.trans(Bool, True{}, U32.is_ne(z, 0), False{}, Equal.sym(Bool, U32.is_ne(z, 0), True{}, e), Equal.cong(U32, Bool, x => U32.is_ne(x, 0), z, 0, K.some.inj(U32, z, 0, Equal.trans(Maybe<&2, U32>, Some{z}, Me.At(U32, vs, G.T(), 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.T(), 0), Some{z}, p), o)))))
    case Inl{Inr{o}}:
      K.none.some(U32, Ag(High(), vs, us), z, Equal.trans(Maybe<&2, U32>, None{}, Me.At(U32, vs, G.T(), 0), Some{z}, Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, G.T(), 0), None{}, o), p))
    case Inr{a}:
      a

# The scan
# --------

def ag.with(+m: Ts.Mask(), +w: U32, +x: U32, +vs: Vs(), +us: Vs(), h: Ag(m, vs, us)) -> Ag(Ts.Mask.with(m, w, 0, True{}), Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x)):
  (q, (fv, fu)) = h
  +n = Ts.Mask.with(m, w, 0, True{})
  (K.trans3(Vs(), Ts.Only(Me.With(U32, vs, w, 0, x), n), Ts.Only(Me.With(U32, Ts.Only(vs, m), w, 0, x), n), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), n), Ts.Only(Me.With(U32, us, w, 0, x), n),
    Ts.with(vs, m, w, 0, True{}, x), Equal.cong(Vs(), Vs(), z => Ts.Only(Me.With(U32, z, w, 0, x), n), Ts.Only(vs, m), Ts.Only(us, m), q), Equal.sym(Vs(), Ts.Only(Me.With(U32, us, w, 0, x), n), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), n), Ts.with(us, m, w, 0, True{}, x))),
    (La.full.with(vs, w, x, fv), La.full.with(us, w, x, fu)))

# a variable is set, and then the rest runs
def lets(-Q: Vs() -> Vs() -> Data, +w: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +ok: Ts.Yes(Ts.Exp.reads(e, m)), +h: Ag(m, vs, us), run: {R.Run(Ma.Let(w, e, d), k, i, vs, v) == Some{s} : R.End()},
  f: @+x: U32 -> R.Is(e, vs, v, x) -> Ag(Ts.Mask.with(m, w, 0, True{}), Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x)) -> {R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v) == Some{s} : R.End()} -> Ends(Q, R.Run(d, k, i, Me.With(U32, us, w, 0, x), v), s)) -> Ends(Q, R.Run(Ma.Let(w, e, d), k, i, us, v), s):
  (+q, _) = h
  X.given(U32, Me.St, Ends(Q, R.Run(Ma.Let(w, e, d), k, i, us, v), s), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v), s, run, +x => +p => r =>
    R.set(o => Ends(Q, o, s), w, e, d, k, i, us, v, x, Ts.value(e, m, vs, us, v, x, ok, q, p), f(x)(p)(ag.with(m, w, x, vs, us, h))(r)))

def Goal(+r: R.End(), +s: Me.St) -> Data:
  Ends(ws => xs => Ag(Seen(), ws, xs), r, s)

def Follow(+e: Sh.Exp) -> Sh.Code:
  G.Hold(G.K(G.At.follow()), e, Ma.End())

def First() -> Sh.Code:
  G.Seq(G.Scan.find(), G.Seq(G.When(G.V(G.T()), G.Scan.move()), Follow(G.V(G.T()))))

def Moves() -> Sh.Code:
  Ma.Put(0, G.Bulk.local(0), Ma.Add(G.V(G.KL()), G.K(8)), G.Seq(G.Scan.move(), Follow(G.V(G.T()))))

def Rests() -> Sh.Code:
  Ma.Put(0, G.Bulk.local(0), G.V(G.KL()), G.When(Ma.Ge(G.V(G.KL()), G.Reg(24)), Ma.Let(Ma.Next(), Ma.Add(G.V(Ma.Pc()), G.K(4)), Ma.End())))

def Others() -> Sh.Code:
  G.Seq(G.Each(~(_ => G.Scan.find()), 4n, 0), Sh.Code.if{G.V(G.T()), Moves(), Rests(), Ma.End()})

def Looked() -> Sh.Code:
  Sh.Code.if{G.M(G.K(G.At.follow())), Ma.Let(G.KL(), Ma.Sub(G.Reg(24), G.K(8)), First()), Ma.Let(G.KL(), Sh.Exp.at{0, G.Bulk.local(0)}, Others()), Ma.End()}

def Scans() -> Sh.Code:
  Sh.Code.if{G.M(G.K(G.At.copy())), G.Scan.rest(), Ma.Let(G.T(), G.K(0), Looked()), Ma.End()}

def scan.is() -> {G.Scan.bulk() == Ma.Let(Ma.Next(), G.V(Ma.Pc()), Scans()) : Sh.Code}:
  {==}

def move.of(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, l: Ag(Low(), vs, us), h: Gc.Alt(Zero(vs), Ag(High(), vs, us)), run: {R.Run(G.When(G.V(G.T()), G.Scan.move()), k, i, vs, v) == Some{s} : R.End()}) -> Ends(ws => xs => Ag(Low(), ws, xs), R.Run(G.When(G.V(G.T()), G.Scan.move()), k, i, us, v), s):
  +l2 = l
  test(ws => xs => Ag(Low(), ws, xs), G.V(G.T()), G.Scan.move(), Ma.End(), k, i, Low(), vs, us, v, s, {==}, l2, run,
    +z => p => e => r => flows(G.Scan.move(), k, i, High(), Ts.Ends(Ts.Code.flow(G.Scan.move(), High())), Low(), vs, us, v, s, {==}, {==}, there(vs, us, v, z, p, e, h), r),
    _ => _ => _ => r => flows(Ma.End(), k, i, Low(), Low(), Low(), vs, us, v, s, {==}, {==}, l2, r))

def moved(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, h: Found(vs, us), run: {R.Run(G.When(G.V(G.T()), G.Scan.move()), k, i, vs, v) == Some{s} : R.End()}) -> Ends(ws => xs => Ag(Low(), ws, xs), R.Run(G.When(G.V(G.T()), G.Scan.move()), k, i, us, v), s):
  (l, a) = h
  move.of(k, i, vs, us, v, s, l, a, run)

def first(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +h: Found(vs, us), run: {R.Run(First(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(First(), k, i, us, v), s):
  on(ws => xs => Found(ws, xs), ws => xs => Ag(Seen(), ws, xs), G.Scan.find(), G.Seq(G.When(G.V(G.T()), G.Scan.move()), Follow(G.V(G.T()))), k, i, vs, us, v, s, run, +t => r => find(k, i, vs, us, v, t, h, r),
    +ws => +xs => +u => +g => r => on(ys => zs => Ag(Low(), ys, zs), ys => zs => Ag(Seen(), ys, zs), G.When(G.V(G.T()), G.Scan.move()), Follow(G.V(G.T())), k, i, ws, xs, u, s, r, +t => r2 => moved(k, i, ws, xs, u, t, g, r2),
      +ys => +zs => +c => a => r2 => flows(Follow(G.V(G.T())), k, i, Low(), Low(), Seen(), ys, zs, c, s, {==}, {==}, a, r2)))

def ends.of(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +l: Ag(Low(), vs, us), h: Gc.Alt(Zero(vs), Ag(High(), vs, us)), run: {R.Run(Sh.Code.if{G.V(G.T()), Moves(), Rests(), Ma.End()}, k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(Sh.Code.if{G.V(G.T()), Moves(), Rests(), Ma.End()}, k, i, us, v), s):
  test(ws => xs => Ag(Seen(), ws, xs), G.V(G.T()), Moves(), Rests(), k, i, Low(), vs, us, v, s, {==}, l, run,
    +z => p => e => r => flows(Moves(), k, i, High(), Ts.Ends(Ts.Code.flow(Moves(), High())), Seen(), vs, us, v, s, {==}, {==}, there(vs, us, v, z, p, e, h), r),
    _ => _ => _ => r => flows(Rests(), k, i, Low(), Ts.Ends(Ts.Code.flow(Rests(), Low())), Seen(), vs, us, v, s, {==}, {==}, l, r))

def ends(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, h: Found(vs, us), run: {R.Run(Sh.Code.if{G.V(G.T()), Moves(), Rests(), Ma.End()}, k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(Sh.Code.if{G.V(G.T()), Moves(), Rests(), Ma.End()}, k, i, us, v), s):
  (l, a) = h
  ends.of(k, i, vs, us, v, s, l, a, run)

def others(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +h: Found(vs, us), run: {R.Run(Others(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(Others(), k, i, us, v), s):
  on(ws => xs => Found(ws, xs), ws => xs => Ag(Seen(), ws, xs), G.Each(~(_ => G.Scan.find()), 4n, 0), Sh.Code.if{G.V(G.T()), Moves(), Rests(), Ma.End()}, k, i, vs, us, v, s, run, +t => r => finds(4n, 0, k, i, vs, us, v, t, h, r),
    +ws => +xs => +u => g => r => ends(k, i, ws, xs, u, s, g, r))

# T is 0 and KL is set
def Start() -> Ts.Mask():
  Ts.Mask.with(Ts.Mask.with(Seen(), Ma.Next(), 0, True{}), G.T(), 0, True{})

def zero.kept(+vs: Vs(), +x: U32, h: Zero(vs)) -> Zero(Me.With(U32, vs, G.KL(), 0, x)):
  match h:
    case Inl{z}:
      Inl{Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, G.KL(), 0, x), G.T(), 0), Me.At(U32, vs, G.T(), 0), Some{0}, Le.with.other(vs, G.KL(), G.T(), 0, x, {==}), z)}
    case Inr{z}:
      Inr{Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, G.KL(), 0, x), G.T(), 0), Me.At(U32, vs, G.T(), 0), None{}, Le.with.other(vs, G.KL(), G.T(), 0, x, {==}), z)}

def start(+vs: Vs(), +us: Vs(), +x: U32, z: Zero(vs), h: Ag(Ts.Mask.with(Start(), G.KL(), 0, True{}), Me.With(U32, vs, G.KL(), 0, x), Me.With(U32, us, G.KL(), 0, x))) -> Found(Me.With(U32, vs, G.KL(), 0, x), Me.With(U32, us, G.KL(), 0, x)):
  (part(Low(), Ts.Mask.with(Start(), G.KL(), 0, True{}), Me.With(U32, vs, G.KL(), 0, x), Me.With(U32, us, G.KL(), 0, x), {==}, h), Inl{zero.kept(vs, x, z)})

def looked(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +z: Zero(vs), +h: Ag(Start(), vs, us), run: {R.Run(Looked(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(Looked(), k, i, us, v), s):
  test(ws => xs => Ag(Seen(), ws, xs), G.M(G.K(G.At.follow())), Ma.Let(G.KL(), Ma.Sub(G.Reg(24), G.K(8)), First()), Ma.Let(G.KL(), Sh.Exp.at{0, G.Bulk.local(0)}, Others()), k, i, Start(), vs, us, v, s, {==}, h, run,
    _ => _ => _ => r => lets(ws => xs => Ag(Seen(), ws, xs), G.KL(), Ma.Sub(G.Reg(24), G.K(8)), First(), k, i, Start(), vs, us, v, s, {==}, h, r, +x => _ => a => r2 => first(k, i, Me.With(U32, vs, G.KL(), 0, x), Me.With(U32, us, G.KL(), 0, x), v, s, start(vs, us, x, z, a), r2)),
    _ => _ => _ => r => lets(ws => xs => Ag(Seen(), ws, xs), G.KL(), Sh.Exp.at{0, G.Bulk.local(0)}, Others(), k, i, Start(), vs, us, v, s, {==}, h, r, +x => _ => a => r2 => others(k, i, Me.With(U32, vs, G.KL(), 0, x), Me.With(U32, us, G.KL(), 0, x), v, s, start(vs, us, x, z, a), r2)))

# what is set to x is x, if the list has it
def Putting(b: Bool, +y: U32, +i: U32, +j: U32, +x: U32, +rest: Vs(), +n: Vs()) -> Data:
  Gc.Alt({Me.At(U32, Bool.pick(Vs(), b, Con{x, rest}, Con{y, n}), i, j) == Some{x} : Maybe<&2, U32>}, {Me.At(U32, Bool.pick(Vs(), b, Con{x, rest}, Con{y, n}), i, j) == None{} : Maybe<&2, U32>})

def set.if(b: Bool, +y: U32, +i: U32, +j: U32, +x: U32, +rest: Vs(), +n: Vs(), +e: {U32.is_eq(j, i) == b : Bool}, h: Gc.Alt({Me.At(U32, n, i, U32.inc(j)) == Some{x} : Maybe<&2, U32>}, {Me.At(U32, n, i, U32.inc(j)) == None{} : Maybe<&2, U32>})) -> Putting(b, y, i, j, x, rest, n):
  match b:
    case True{}:
      Inl{(%Equal.sym(Bool, U32.is_eq(j, i), True{}, e) : {Bool.pick(Maybe<&2, U32>, _, Some{x}, Me.At(U32, rest, i, U32.inc(j))) == Some{x} : Maybe<&2, U32>}; {==})}
    case False{}:
      %Equal.sym(Bool, U32.is_eq(j, i), False{}, e) : Gc.Alt({Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, n, i, U32.inc(j))) == Some{x} : Maybe<&2, U32>}, {Bool.pick(Maybe<&2, U32>, _, Some{y}, Me.At(U32, n, i, U32.inc(j))) == None{} : Maybe<&2, U32>})
      h

def set(vs: Vs(), +i: U32, +j: U32, +x: U32) -> Gc.Alt({Me.At(U32, Me.With(U32, vs, i, j, x), i, j) == Some{x} : Maybe<&2, U32>}, {Me.At(U32, Me.With(U32, vs, i, j, x), i, j) == None{} : Maybe<&2, U32>}):
  match vs:
    case Nil{}:
      Inr{{==}}
    case Con{+y, +rest}:
      set.if(U32.is_eq(j, i), y, i, j, x, rest, Me.With(U32, rest, i, U32.inc(j), x), {==}, set(rest, i, U32.inc(j), x))

def zeroed(+vs: Vs(), +x: U32, +e: {0 == x : U32}) -> Zero(Me.With(U32, vs, G.T(), 0, x)):
  %e : Zero(Me.With(U32, vs, G.T(), 0, _))
  set(vs, G.T(), 0, 0)

def scans(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +h: Ag(Ts.Mask.with(Seen(), Ma.Next(), 0, True{}), vs, us), run: {R.Run(Scans(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(Scans(), k, i, us, v), s):
  +m = Ts.Mask.with(Seen(), Ma.Next(), 0, True{})
  test(ws => xs => Ag(Seen(), ws, xs), G.M(G.K(G.At.copy())), G.Scan.rest(), Ma.Let(G.T(), G.K(0), Looked()), k, i, m, vs, us, v, s, {==}, h, run,
    _ => _ => _ => r => flows(G.Scan.rest(), k, i, m, Ts.Ends(Ts.Code.flow(G.Scan.rest(), m)), Seen(), vs, us, v, s, {==}, {==}, h, r),
    _ => _ => _ => r => lets(ws => xs => Ag(Seen(), ws, xs), G.T(), G.K(0), Looked(), k, i, m, vs, us, v, s, {==}, h, r, +x => p => a => r2 => looked(k, i, Me.With(U32, vs, G.T(), 0, x), Me.With(U32, us, G.T(), 0, x), v, s, zeroed(vs, x, K.some.inj(U32, 0, x, p)), a, r2)))

def scan(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +h: Ag(Seen(), vs, us), run: {R.Run(G.Scan.bulk(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(G.Scan.bulk(), k, i, us, v), s):
  lets(ws => xs => Ag(Seen(), ws, xs), Ma.Next(), G.V(Ma.Pc()), Scans(), k, i, Seen(), vs, us, v, s, {==}, h, run, +x => _ => a => r => scans(k, i, Me.With(U32, vs, Ma.Next(), 0, x), Me.With(U32, us, Ma.Next(), 0, x), v, s, a, r))

# All of the operation
# --------------------

def Bulks() -> Sh.Code:
  Sh.Code.if{Ma.Eq(G.V(Ma.PA()), G.K(2)), G.Scan.bulk(), G.Go.early(), Ma.End()}

def bulks(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +h: Ag(Seen(), vs, us), run: {R.Run(Bulks(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(Bulks(), k, i, us, v), s):
  test(ws => xs => Ag(Seen(), ws, xs), Ma.Eq(G.V(Ma.PA()), G.K(2)), G.Scan.bulk(), G.Go.early(), k, i, Seen(), vs, us, v, s, {==}, h, run,
    _ => _ => _ => r => scan(k, i, vs, us, v, s, h, r), _ => _ => _ => r => flows(G.Go.early(), k, i, Seen(), Ts.Ends(Ts.Code.flow(G.Go.early(), Seen())), Seen(), vs, us, v, s, {==}, {==}, h, r))

def bulk(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +h: Ag(Seen(), vs, us), run: {R.Run(G.Bulk(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(G.Bulk(), k, i, us, v), s):
  test(ws => xs => Ag(Seen(), ws, xs), Ma.Eq(G.V(Ma.PA()), G.K(1)), G.Slide.bulk(), Bulks(), k, i, Seen(), vs, us, v, s, {==}, h, run,
    _ => _ => _ => r => flows(G.Slide.bulk(), k, i, Seen(), Ts.Ends(Ts.Code.flow(G.Slide.bulk(), Seen())), Seen(), vs, us, v, s, {==}, {==}, h, r), _ => _ => _ => r => bulks(k, i, vs, us, v, s, h, r))

def Mark() -> Sh.Exp:
  Ma.And(Ma.Shr(G.V(Ma.Code()), 7), G.V(G.On()))

def go(+k: U32, +i: U32, +vs: Vs(), +us: Vs(), +v: Mm.Buffers, +s: Me.St, +h: Ag(Seen(), vs, us), run: {R.Run(La.Go(), k, i, vs, v) == Some{s} : R.End()}) -> Goal(R.Run(La.Go(), k, i, us, v), s):
  +c = Ma.Op.code(Ma.Op.go{})
  on(ws => xs => Ag(Seen(), ws, xs), ws => xs => Ag(Seen(), ws, xs), c, G.When(Mark(), G.Bulk()), k, i, vs, us, v, s, run, +t => r => flows(c, k, i, Seen(), Ts.Ends(Ts.Code.flow(c, Seen())), Seen(), vs, us, v, t, {==}, {==}, h, r),
    +ws => +xs => +u => +g => r => test(ys => zs => Ag(Seen(), ys, zs), Mark(), G.Bulk(), Ma.End(), k, i, Seen(), ws, xs, u, s, {==}, g, r, _ => _ => _ => r2 => bulk(k, i, ws, xs, u, s, g, r2), _ => _ => _ => r2 => flows(Ma.End(), k, i, Seen(), Seen(), Seen(), ws, xs, u, s, {==}, {==}, g, r2)))

# The turn
# --------

def last(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Seen()) == Ts.Only(us, Seen()) : Gt.Vars()}, +fv: La.Fits(vs), +fu: La.Fits(us), +c: La.V(vs, Ma.Code(), 189), +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0),
  run: {R.Run(Gt.Group.tail(), 0, 0, vs, v) == Some{s} : R.End()}) -> La.Same(Kept(), R.Run(Gt.Group.tail(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, us, v), R.Run(Ts.No(), 0, 0, us, v), La.tail.is(us, v, Ts.value(Ma.V(Ma.Code()), Seen(), vs, us, v, 189, {==}, q, c), Ts.value(Ma.V(G.Goes()), Seen(), vs, us, v, 0, {==}, q, g), Ts.value(Ma.V(G.Again()), Seen(), vs, us, v, 0, {==}, q, a))) : La.Same(Kept(), _, s)
  kept(Kept(), Last(), R.Run(Ts.No(), 0, 0, us, v), s, {==}, La.same(Ts.No(), 0, 0, Seen(), Last(), vs, us, v, s, flow.no(), q, fv, fu,
    Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, vs, v), R.Run(Gt.Group.tail(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, vs, v), R.Run(Ts.No(), 0, 0, vs, v), La.tail.is(vs, v, c, g, a)), run)))

def op(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Seen()) == Ts.Only(us, Seen()) : Gt.Vars()}, +fv: La.Fits(vs), +fu: La.Fits(us), +c: La.V(vs, Ma.Code(), 189), +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0),
  run: {R.Run(Gt.Group.sw(), 0, 0, vs, v) == Some{s} : R.End()}) -> La.Same(Kept(), R.Run(Gt.Group.sw(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, us, v), R.Then(R.Run(La.Go(), 61, 61, us, v), Gt.Group.tail(), 0, 0), La.sw.is(us, v, Ts.value(Ma.V(Ma.Code()), Seen(), vs, us, v, 189, {==}, q, c))) : La.Same(Kept(), _, s)
  C.ran(La.Same(Kept(), R.Then(R.Run(La.Go(), 61, 61, us, v), Gt.Group.tail(), 0, 0), s), R.Run(La.Go(), 61, 61, vs, v), ws => ds => R.Run(Gt.Group.tail(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(La.Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), R.Run(Gt.Group.sw(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, vs, v), R.Then(R.Run(La.Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), La.sw.is(vs, v, c)), run),
    +xs => +y => +h => +r => La.then(Seen(), Kept(), Gt.Group.tail(), 0, 0, R.Run(La.Go(), 61, 61, us, v), xs, y, s, to.same(Seen(), R.Run(La.Go(), 61, 61, us, v), Me.St{xs, y}, go(61, 61, vs, us, v, Me.St{xs, y}, (q, (fv, fu)), h)), +zs => +q2 => +fx => +fz =>
      last(xs, zs, y, s, q2, fx, fz, La.stays(La.Go(), 61, 61, Ma.Code(), 189, vs, v, xs, y, {==}, h, c), La.stays(La.Go(), 61, 61, G.Goes(), 0, vs, v, xs, y, {==}, h, g), La.stays(La.Go(), 61, 61, G.Again(), 0, vs, v, xs, y, {==}, h, a), r)))

# LEMMA: from any variables that agree on the registers of the machine and on the five, such a turn ends with the same buffers, and they agree again
def turn(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +pc: U32, +q: {Ts.Only(vs, Kept()) == Ts.Only(us, Kept()) : Gt.Vars()}, +fv: La.Fits(vs), +fu: La.Fits(us), +hp: La.V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}, +g: La.V(vs, G.Goes(), 0), +a: La.V(vs, G.Again(), 0),
  run: {R.Run(G.Group.turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> La.Same(Kept(), R.Run(G.Group.turn(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, us, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Gt.Group.sw(), 0, 0), La.turn.is(us, v)) : La.Same(Kept(), _, s)
  C.ran(La.Same(Kept(), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Gt.Group.sw(), 0, 0), s), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Gt.Group.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), La.turn.is(vs, v)), run),
    +xs => +y => +h => +r => La.then(Seen(), Kept(), Gt.Group.sw(), 0, 0, R.Run(Ks.Turn.head(), 0, 0, us, v), xs, y, s, La.same(Ks.Turn.head(), 0, 0, Kept(), Seen(), vs, us, v, Me.St{xs, y}, flow.head(), q, fv, fu, h), +zs => +q2 => +fx => +fz =>
      op(xs, zs, y, s, q2, fx, fz, La.head.code(vs, v, pc, xs, y, fv, hp, c, h), La.stays(Ks.Turn.head(), 0, 0, G.Goes(), 0, vs, v, xs, y, {==}, h, g), La.stays(Ks.Turn.head(), 0, 0, G.Again(), 0, vs, v, xs, y, {==}, h, a), r)))
