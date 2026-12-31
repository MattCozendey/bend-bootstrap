# When the work of a lane fails, its loop ends
# ============================================
#
# In a turn, each place of ../group.bend that sets Fail sets Run to 0 next (GiveUp), and no place sets Run to anything else. This is a property of the text of the code (Quiet), so it is found by looking
# at the code once, and it holds for any lane, any buffers and any instruction. LEMMA stops: after a turn from Fail 0, either Fail is 0 still, or Run is 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../impl.bend as Ma
import ../group.bend as G
import ./lets.bend as Le
import ../../../../Shared/proofs/numop.bend as Q

def Vs() -> Data:
  List<&2, U32>

def End() -> Data:
  Maybe<&2, Me.St>

# The text
# --------

def Is.zero(e: Sh.Exp) -> Bool:
  match e:
    case Sh.Exp.k{+n}:
      U32.is_eq(n, 0)
    case _:
      False{}

# the code begins with Run = 0
def Stops(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.set{+v, e, _}:
      Bool.and(U32.is_eq(v, Ma.Run()), Is.zero(e))
    case _:
      False{}

def Quiet.set(+v: U32, +e: Sh.Exp, +d: Sh.Code) -> Bool:
  Bool.and(Bool.or(Bool.not(U32.is_eq(v, Ma.Run())), Is.zero(e)), Bool.or(Bool.not(U32.is_eq(v, G.Fail())), Stops(d)))

# Run is only set to 0, and Fail only right before that
def Quiet(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{+v, +e, +d}:
      Bool.and(Quiet.set(v, e, d), Quiet(d))
    case Sh.Code.put{_, _, _, d}:
      Quiet(d)
    case Sh.Code.if{_, a, b, d}:
      Bool.and(Quiet(a), Bool.and(Quiet(b), Quiet(d)))
    case Sh.Code.switch{_, cs, d}:
      Bool.and(Quiet(cs), Quiet(d))
    case Sh.Code.case{a, rest}:
      Bool.and(Quiet(a), Quiet(rest))

# What it keeps
# -------------

def Has(+vs: Vs(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def Fine(+vs: Vs()) -> Data:
  Gc.And(Le.There(vs, Ma.Run()), Gc.Alt(Has(vs, G.Fail(), 0), Has(vs, Ma.Run(), 0)))

# before the code c: when it sets Run to 0 next, Fail may be anything
def Pre(q: Bool, +vs: Vs()) -> Data:
  match q:
    case True{}:
      Le.There(vs, Ma.Run())
    case False{}:
      Fine(vs)

def Post(e: End()) -> Data:
  match e:
    case None{}:
      Unit
    case Some{Me.St{vs, _}}:
      Fine(vs)

def pre(q: Bool, +vs: Vs(), h: Fine(vs)) -> Pre(q, vs):
  match q h:
    case True{} Tuple{t, _}:
      t
    case False{} h0:
      h0

# A step that sets a variable
# ---------------------------

def zero.of(e: Sh.Exp, +n: U32, +vs: Vs(), +m: Mm.Buffers, +x: U32, h: {Is.zero(e) == True{} : Bool}, g: {Me.Exp.eval(e, n, vs, m) == Some{x} : Maybe<&2, U32>}) -> {x == 0 : U32}:
  match e h:
    case Sh.Exp.k{+a} +h0:
      Equal.trans(U32, x, a, 0, Equal.sym(U32, a, x, K.some.inj(U32, a, x, g)), Q.eq.of(a, 0, h0))
    case Sh.Exp.var{_} h0:
      K.ff({x == 0 : U32}, h0)
    case Sh.Exp.ones{_} h0:
      K.ff({x == 0 : U32}, h0)
    case Sh.Exp.at{_, _} h0:
      K.ff({x == 0 : U32}, h0)
    case Sh.Exp.op{_, _, _} h0:
      K.ff({x == 0 : U32}, h0)
    case Sh.Exp.pick{_, _, _} h0:
      K.ff({x == 0 : U32}, h0)
    case Sh.Exp.lane{} h0:
      K.ff({x == 0 : U32}, h0)

def Quiet.if(r: Bool, f: Bool, +z: Bool, +s: Bool) -> Bool:
  Bool.and(Bool.or(Bool.not(r), z), Bool.or(Bool.not(f), s))

def set.pre(r: Bool, f: Bool, +z: Bool, +s: Bool, +v: U32, +x: U32, +vs: Vs(), +er: {U32.is_eq(v, Ma.Run()) == r : Bool}, +ef: {U32.is_eq(v, G.Fail()) == f : Bool}, +q: {Quiet.if(r, f, z, s) == True{} : Bool}, zx: {z == True{} : Bool} -> {x == 0 : U32}, h: Pre(Bool.and(r, z), vs)) -> Pre(s, Me.With(U32, vs, v, 0, x)):
  match r f z s q h:
    case True{} _ True{} +s0 _ +t:
      pre(s0, Me.With(U32, vs, v, 0, x), (Le.there.with(vs, v, x, Ma.Run(), t), Inr{(%Equal.sym(U32, x, 0, zx({==})) : Has(Me.With(U32, vs, v, 0, _), Ma.Run(), 0);
        %Equal.sym(U32, v, Ma.Run(), Q.eq.of(v, Ma.Run(), er)) : Has(Me.With(U32, vs, _, 0, 0), Ma.Run(), 0); Le.with.same(vs, Ma.Run(), 0, 0, t))}))
    case True{} _ False{} _ q0 _:
      K.ff(Pre(s, Me.With(U32, vs, v, 0, x)), q0)
    case False{} True{} _ True{} _ Tuple{t, _}:
      Le.there.with(vs, v, x, Ma.Run(), t)
    case False{} True{} _ False{} q0 _:
      K.ff(Fine(Me.With(U32, vs, v, 0, x)), q0)
    case False{} False{} _ +s0 _ Tuple{+t, Inl{a}}:
      pre(s0, Me.With(U32, vs, v, 0, x), (Le.there.with(vs, v, x, Ma.Run(), t), Inl{Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, v, 0, x), G.Fail(), 0), Me.At(U32, vs, G.Fail(), 0), Some{0}, Le.with.other(vs, v, G.Fail(), 0, x, ef), a)}))
    case False{} False{} _ +s0 _ Tuple{+t, Inr{a}}:
      pre(s0, Me.With(U32, vs, v, 0, x), (Le.there.with(vs, v, x, Ma.Run(), t), Inr{Equal.trans(Maybe<&2, U32>, Me.At(U32, Me.With(U32, vs, v, 0, x), Ma.Run(), 0), Me.At(U32, vs, Ma.Run(), 0), Some{0}, Le.with.other(vs, v, Ma.Run(), 0, x, er), a)}))

# The run
# -------

def bind(-A: Data, m: Maybe<&2, A>, -f: A -> End(), next: @+x: A -> {m == Some{x} : Maybe<&2, A>} -> Post(f(x))) -> Post(Maybe.bind(&2, A, Me.St, m, f)):
  match m next:
    case None{} _:
      Unit{}
    case Some{+x} go:
      go(x)({==})

def then(e: End(), -f: Vs() -> Mm.Buffers -> End(), h: Post(e), next: @+ws: Vs() -> @+u: Mm.Buffers -> Fine(ws) -> Post(f(ws)(u))) -> Post(Me.St.then(e, f)):
  match e h:
    case None{} _:
      Unit{}
    case Some{Me.St{+ws, +u}} g:
      next(ws)(u)(g)

def either(q: Bool, +a: End(), +b: End(), h: Post(a), g: Post(b)) -> Post(Bool.pick(End(), q, a, b)):
  match q:
    case True{}:
      h
    case False{}:
      g

# LEMMA
def quiet(c: Sh.Code, +n: U32, +k: U32, +i: U32, +vs: Vs(), +m: Mm.Buffers, +q: {Quiet(c) == True{} : Bool}, +h: Pre(Stops(c), vs)) -> Post(Me.Code.run(c, n, k, i, vs, m)):
  match c q h:
    case Sh.Code.end{} _ +h:
      h
    case Sh.Code.set{+v, +e, +d} +q +h:
      bind(U32, Me.Exp.eval(e, n, vs, m), x => Me.Code.run(d, n, k, i, Me.With(U32, vs, v, 0, x), m),
        +x => +g => quiet(d, n, k, i, Me.With(U32, vs, v, 0, x), m, K.and.r(Quiet.set(v, e, d), Quiet(d), q),
          set.pre(U32.is_eq(v, Ma.Run()), U32.is_eq(v, G.Fail()), Is.zero(e), Stops(d), v, x, vs, {==}, {==}, K.and.l(Quiet.set(v, e, d), Quiet(d), q), z => zero.of(e, n, vs, m, x, z, g), h)))
    case Sh.Code.put{+b, +a, +e, +d} +q +h:
      bind(U32, Me.Exp.eval(a, n, vs, m), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), u => Me.Code.run(d, n, k, i, vs, u))),
        +j => _ => bind(U32, Me.Exp.eval(e, n, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, j, x), u => Me.Code.run(d, n, k, i, vs, u)),
          +x => _ => bind(Mm.Buffers, Me.Write(m, b, j, x), u => Me.Code.run(d, n, k, i, vs, u), +u => _ => quiet(d, n, k, i, vs, u, q, pre(Stops(d), vs, h)))))
    case Sh.Code.if{+t, +a, +b, +d} +q +h:
      +q2 = K.and.r(Quiet(a), Bool.and(Quiet(b), Quiet(d)), q)
      bind(U32, Me.Exp.eval(t, n, vs, m), x => Me.St.then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => u => Me.Code.run(d, n, k, i, ws, u)),
        +x => _ => then(Bool.pick(End(), U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m)), ws => u => Me.Code.run(d, n, k, i, ws, u),
          either(U32.is_ne(x, 0), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(b, n, k, i, vs, m), quiet(a, n, k, i, vs, m, K.and.l(Quiet(a), Bool.and(Quiet(b), Quiet(d)), q), pre(Stops(a), vs, h)), quiet(b, n, k, i, vs, m, K.and.l(Quiet(b), Quiet(d), q2), pre(Stops(b), vs, h))),
          +ws => +u => g => quiet(d, n, k, i, ws, u, K.and.r(Quiet(b), Quiet(d), q2), pre(Stops(d), ws, g))))
    case Sh.Code.switch{+e, +cs, +d} +q +h:
      bind(U32, Me.Exp.eval(e, n, vs, m), x => Me.St.then(Me.Code.run(cs, n, x, 0, vs, m), ws => u => Me.Code.run(d, n, k, i, ws, u)),
        +x => _ => then(Me.Code.run(cs, n, x, 0, vs, m), ws => u => Me.Code.run(d, n, k, i, ws, u), quiet(cs, n, x, 0, vs, m, K.and.l(Quiet(cs), Quiet(d), q), pre(Stops(cs), vs, h)),
          +ws => +u => g => quiet(d, n, k, i, ws, u, K.and.r(Quiet(cs), Quiet(d), q), pre(Stops(d), ws, g))))
    case Sh.Code.case{+a, +rest} +q +h:
      either(U32.is_eq(i, k), Me.Code.run(a, n, k, i, vs, m), Me.Code.run(rest, n, k, U32.inc(i), vs, m), quiet(a, n, k, i, vs, m, K.and.l(Quiet(a), Quiet(rest), q), pre(Stops(a), vs, h)), quiet(rest, n, k, U32.inc(i), vs, m, K.and.r(Quiet(a), Quiet(rest), q), pre(Stops(rest), vs, h)))

# A turn
# ------

def turn.quiet() -> {Quiet(G.Group.slice(G.Group.turn())) == True{} : Bool}:
  {==}

def ends(e: End(), +ws: Vs(), +u: Mm.Buffers, +g: {e == Some{Me.St{ws, u}} : End()}, h: Post(e)) -> Fine(ws):
  (%g : Post(_); h)

def fails.of(+ws: Vs(), +f: U32, +nz: {U32.is_eq(f, 0) == False{} : Bool}, +hf: Has(ws, G.Fail(), f), h: Fine(ws)) -> Has(ws, Ma.Run(), 0):
  match h:
    case Tuple{_, Inr{a}}:
      a
    case Tuple{_, Inl{+a}}:
      K.ft(Has(ws, Ma.Run(), 0), (%nz : {True{} == _ : Bool}; %Equal.sym(U32, f, 0, K.some.inj(U32, f, 0, Equal.trans(Maybe<&2, U32>, Some{f}, Me.At(U32, ws, G.Fail(), 0), Some{0}, Equal.sym(Maybe<&2, U32>, Me.At(U32, ws, G.Fail(), 0), Some{f}, hf), a))) : {True{} == U32.is_eq(_, 0) : Bool}; {==}))

# LEMMA: a turn that ends with Fail ends the loop
def stops(+n: U32, +vs: Vs(), +m: Mm.Buffers, +ws: Vs(), +u: Mm.Buffers, +f: U32, +room: Le.Room(vs), +h0: Has(vs, G.Fail(), 0), +run: {Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m) == Some{Me.St{ws, u}} : End()}, +hf: Has(ws, G.Fail(), f), +nz: {U32.is_eq(f, 0) == False{} : Bool}) -> Has(ws, Ma.Run(), 0):
  fails.of(ws, f, nz, hf, ends(Me.Code.run(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m), ws, u, run, quiet(G.Group.slice(G.Group.turn()), n, 0, 0, vs, m, turn.quiet(), (Le.there(vs, Ma.Run(), room, {==}), Inl{h0}))))
