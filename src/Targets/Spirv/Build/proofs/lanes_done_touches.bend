import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/run.bend as R
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/together_alike.bend as Al
import ../../Machine/proofs/turn_same.bend as Ts

# A code touches the same words from variables that it can not tell apart
# =======================================================================
#
# ../../Machine/proofs/turn_same.bend: two runs of a turn that begin with the same buffers, and the same values in the variables that control keeps, end alike. Here: they also touch the same words. So what a way says of its turns
# holds in the real dispatch, where the other variables have other values.
# LEMMA code: any code of Ts.Code.flow
# LEMMA turn: a turn of the machine

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Tc() -> Data:
  T.Touches()

def Cs(+c: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers) -> Tc():
  T.Code.touches(c, 0, k, i, vs, v)

def Alike(+c: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers) -> Data:
  {Cs(c, k, i, vs, v) == Cs(c, k, i, us, v) : Tc()}

def Like(+vs: Gt.Vars(), +us: Gt.Vars(), +m: Ts.Mask()) -> Data:
  {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}

# Expressions
# -----------

def E(+e: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers) -> Tc():
  T.Exp.touches(e, 0, vs, v)

def exp(e: Sh.Exp, +m: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Ts.Exp.reads(e, m)), +q: Like(vs, us, m)) -> {E(e, vs, v) == E(e, us, v) : Tc()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      Al.both.same(E(i, vs, v), Al.Read(i, b, 0, vs, v), E(i, us, v), Al.Read(i, b, 0, us, v), exp(i, m, vs, us, v, ok, q),
        Equal.cong(Maybe<&2, U32>, Tc(), z => T.Next(z, j => [T.Touch{False{}, b, j}]), Me.Exp.eval(i, 0, vs, v), Me.Exp.eval(i, 0, us, v), Ts.exp(i, m, vs, us, v, ok, q)))
    case Sh.Exp.op{+o, +x, +y}:
      Al.both.same(E(x, vs, v), E(y, vs, v), E(x, us, v), E(y, us, v), exp(x, m, vs, us, v, K.and.l(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok), q), exp(y, m, vs, us, v, K.and.r(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok), q))
    case Sh.Exp.ones{+x}:
      exp(x, m, vs, us, v, ok, q)
    case Sh.Exp.pick{+c, +x, +y}:
      +ok2 = K.and.r(Ts.Exp.reads(c, m), Ts.Exp.reads(x, m) && Ts.Exp.reads(y, m), ok)
      Al.both.same(E(c, vs, v), T.Both(E(x, vs, v), E(y, vs, v)), E(c, us, v), T.Both(E(x, us, v), E(y, us, v)), exp(c, m, vs, us, v, K.and.l(Ts.Exp.reads(c, m), Ts.Exp.reads(x, m) && Ts.Exp.reads(y, m), ok), q),
        Al.both.same(E(x, vs, v), E(y, vs, v), E(x, us, v), E(y, us, v), exp(x, m, vs, us, v, K.and.l(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok2), q), exp(y, m, vs, us, v, K.and.r(Ts.Exp.reads(x, m), Ts.Exp.reads(y, m), ok2), q)))
    case Sh.Exp.lane{}:
      {==}

# such an expression reads no buffer
def dry(e: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Ts.Exp.total(e))) -> {E(e, vs, v) == Nil{} : Tc()}:
  match e:
    case Sh.Exp.k{_}:
      {==}
    case Sh.Exp.var{_}:
      {==}
    case Sh.Exp.at{+b, +i}:
      K.ff({E(Sh.Exp.at{b, i}, vs, v) == Nil{} : Tc()}, ok)
    case Sh.Exp.op{+o, +x, +y}:
      +ok2 = K.and.r(Ts.Bin.total(o), Ts.Exp.total(x) && Ts.Exp.total(y), ok)
      Al.both.same(E(x, vs, v), E(y, vs, v), Nil{}, Nil{}, dry(x, vs, v, K.and.l(Ts.Exp.total(x), Ts.Exp.total(y), ok2)), dry(y, vs, v, K.and.r(Ts.Exp.total(x), Ts.Exp.total(y), ok2)))
    case Sh.Exp.ones{+x}:
      K.ff({E(Sh.Exp.ones{x}, vs, v) == Nil{} : Tc()}, ok)
    case Sh.Exp.pick{+c, +x, +y}:
      K.ff({E(Sh.Exp.pick{c, x, y}, vs, v) == Nil{} : Tc()}, ok)
    case Sh.Exp.lane{}:
      {==}

# Code that only sets variables
# -----------------------------

def next.nil(m: Maybe<&2, U32>, -f: U32 -> Tc(), h: @+x: U32 -> {f(x) == Nil{} : Tc()}) -> {T.Next(m, f) == Nil{} : Tc()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      h(x)

def quiet(c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +h: {Ts.Code.sets(c, m) == Some{n} : Ts.Masks()}) -> {Cs(c, k, i, vs, v) == Nil{} : Tc()}:
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, False{})
      Al.both.same(E(e, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => Cs(d, k, i, Me.With(U32, vs, w, 0, x), v)), Nil{}, Nil{}, dry(e, vs, v, Ts.when.l(Ts.Exp.total(e), Ts.Code.sets(d, m1), n, h)),
        next.nil(Me.Exp.eval(e, 0, vs, v), x => Cs(d, k, i, Me.With(U32, vs, w, 0, x), v), x => quiet(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), v, Ts.when.r(Ts.Exp.total(e), Ts.Code.sets(d, m1), n, h))))
    case Sh.Code.put{+b, +x, +y, +d}:
      K.none.some(Ts.Mask(), {Cs(Sh.Code.put{b, x, y, d}, k, i, vs, v) == Nil{} : Tc()}, n, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.none.some(Ts.Mask(), {Cs(Sh.Code.if{t, a, b, d}, k, i, vs, v) == Nil{} : Tc()}, n, h)
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(Ts.Mask(), {Cs(Sh.Code.switch{e, cs, d}, k, i, vs, v) == Nil{} : Tc()}, n, h)
    case Sh.Code.case{+a, +rest}:
      K.none.some(Ts.Mask(), {Cs(Sh.Code.case{a, rest}, k, i, vs, v) == Nil{} : Tc()}, n, h)

# Parts
# -----

def next.is(-f: U32 -> Tc(), +p: Maybe<&2, U32>, +x: U32, +r: Tc(), ep: {p == Some{x} : Maybe<&2, U32>}, h: {f(x) == r : Tc()}) -> {T.Next(p, f) == r : Tc()}:
  %Equal.sym(Maybe<&2, U32>, p, Some{x}, ep) : {T.Next(_, f) == r : Tc()}
  h

def after.is(-f: Gt.Vars() -> Mm.Buffers -> Tc(), +p: R.End(), +ws: Gt.Vars(), +d: Mm.Buffers, +r: Tc(), ep: {p == Some{Me.St{ws, d}} : R.End()}, h: {f(ws)(d) == r : Tc()}) -> {T.After(p, f) == r : Tc()}:
  %Equal.sym(R.End(), p, Some{Me.St{ws, d}}, ep) : {T.After(_, f) == r : Tc()}
  h

def after.two(-f: Gt.Vars() -> Mm.Buffers -> Tc(), +p: R.End(), +q: R.End(), +ws: Gt.Vars(), +xs: Gt.Vars(), +d: Mm.Buffers, ep: {p == Some{Me.St{ws, d}} : R.End()}, eq: {q == Some{Me.St{xs, d}} : R.End()}, h: {f(ws)(d) == f(xs)(d) : Tc()}) -> {T.After(p, f) == T.After(q, f) : Tc()}:
  %Equal.sym(R.End(), p, Some{Me.St{ws, d}}, ep) : {T.After(_, f) == T.After(q, f) : Tc()}
  %Equal.sym(R.End(), q, Some{Me.St{xs, d}}, eq) : {f(ws)(d) == T.After(_, f) : Tc()}
  h

def fork(b: Bool, +A: Tc(), +B: Tc(), +C: Tc(), +D: Tc(), +P: R.End(), +Q: R.End(), +s: Me.St, run: {Bool.pick(R.End(), b, P, Q) == Some{s} : R.End()}, f: {P == Some{s} : R.End()} -> {A == C : Tc()}, g: {Q == Some{s} : R.End()} -> {B == D : Tc()}) ->
  {Bool.pick(Tc(), b, A, B) == Bool.pick(Tc(), b, C, D) : Tc()}:
  match b:
    case True{}:
      f(run)
    case False{}:
      g(run)

# what comes after a part
def then(+n2: Ts.Mask(), +d: Sh.Code, +k: U32, +i: U32, +p: R.End(), +r: R.End(), +ws: Gt.Vars(), +u: Mm.Buffers, +ep: {p == Some{Me.St{ws, u}} : R.End()}, h: Ts.Same(n2, r, Me.St{ws, u}),
  g: @+xs: Gt.Vars() -> @+q: Like(ws, xs, n2) -> @+a: Gt.Full(ws) -> @+b: Gt.Full(xs) -> Alike(d, k, i, ws, xs, u)) -> {T.After(p, ws => cs => Cs(d, k, i, ws, cs)) == T.After(r, ws => cs => Cs(d, k, i, ws, cs)) : Tc()}:
  match h:
    case Tuple{+xs, Tuple{+e, Tuple{+q, Tuple{+a, +b}}}}:
      after.two(ws => cs => Cs(d, k, i, ws, cs), p, r, ws, xs, u, ep, e, g(xs)(q)(a)(b))

# A test whose branches only set variables
# ----------------------------------------

def Drops(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Gt.Vars(), ws => K.P2({Cs(Sh.Code.if{t, a, b, d}, k, i, vs, v) == Cs(d, k, i, ws, v) : Tc()}, K.P2({R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == R.Run(d, k, i, ws, v) : R.End()}, K.P2(Like(vs, ws, n), Gt.Full(ws))))>

def drop(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +z: U32, +ws: Gt.Vars(), et: {E(t, vs, v) == Nil{} : Tc()}, p: R.Is(t, vs, v, z), na: {Al.Two.touches(a, b, 0, k, i, vs, v, z) == Nil{} : Tc()}, r: {Al.Two(a, b, 0, k, i, vs, v, z) == Some{Me.St{ws, v}} : R.End()}) ->
  {Cs(Sh.Code.if{t, a, b, d}, k, i, vs, v) == Cs(d, k, i, ws, v) : Tc()}:
  Al.both.same(E(t, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), x => Al.Ifs(a, b, d, 0, k, i, vs, v, x)), Nil{}, Cs(d, k, i, ws, v), et,
    next.is(x => Al.Ifs(a, b, d, 0, k, i, vs, v, x), Me.Exp.eval(t, 0, vs, v), z, Cs(d, k, i, ws, v), p,
      Al.both.same(Al.Two.touches(a, b, 0, k, i, vs, v, z), T.After(Al.Two(a, b, 0, k, i, vs, v, z), ws => cs => Cs(d, k, i, ws, cs)), Nil{}, Cs(d, k, i, ws, v), na,
        after.is(ws => cs => Cs(d, k, i, ws, cs), Al.Two(a, b, 0, k, i, vs, v, z), ws, v, Cs(d, k, i, ws, v), r, {==}))))

def arm(y: Bool, +z: U32, -A: Data, +a: A, +b: A, +r: A, +e: {U32.is_ne(z, 0) == y : Bool}, h: {Bool.pick(A, y, a, b) == r : A}) -> {Bool.pick(A, U32.is_ne(z, 0), a, b) == r : A}:
  %Equal.sym(Bool, U32.is_ne(z, 0), y, e) : {Bool.pick(A, _, a, b) == r : A}
  h

def drops.if(y: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +z: U32, +p: R.Is(t, vs, v, z), +e: {U32.is_ne(z, 0) == y : Bool}, +et: {E(t, vs, v) == Nil{} : Tc()}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()},
  ha: Ts.Quiet(a, k, i, x, vs, v), hb: Ts.Quiet(b, k, i, n, vs, v), +na: {Cs(a, k, i, vs, v) == Nil{} : Tc()}, +nb: {Cs(b, k, i, vs, v) == Nil{} : Tc()}) -> Drops(t, a, b, d, k, i, n, vs, v):
  match y ha hb:
    case True{} Tuple{+ws, Tuple{+r, Tuple{+q, +g}}} _:
      (ws, (drop(t, a, b, d, k, i, vs, v, z, ws, et, p, arm(True{}, z, Tc(), Cs(a, k, i, vs, v), Cs(b, k, i, vs, v), Nil{}, e, na), arm(True{}, z, R.End(), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Some{Me.St{ws, v}}, e, r)),
        (R.if.yes(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(a, k, i, vs, v), d, k, i, ws, v, r, {==})),
          (Ts.move(n, x, vs, ws, q, Ts.sets.thru(b, x, n, vs, fb), Ts.sets.thru(b, x, n, ws, fb)), g))))
    case False{} _ Tuple{+ws, Tuple{+r, Tuple{+q, +g}}}:
      (ws, (drop(t, a, b, d, k, i, vs, v, z, ws, et, p, arm(False{}, z, Tc(), Cs(a, k, i, vs, v), Cs(b, k, i, vs, v), Nil{}, e, nb), arm(False{}, z, R.End(), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Some{Me.St{ws, v}}, e, r)),
        (R.if.no(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(b, k, i, vs, v), d, k, i, ws, v, r, {==})), (q, g))))

def drops.of(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +et: {E(t, vs, v) == Nil{} : Tc()}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()}, p: Sigma<&2, &2, U32, z => R.Is(t, vs, v, z)>,
  ha: Ts.Quiet(a, k, i, x, vs, v), hb: Ts.Quiet(b, k, i, n, vs, v), +na: {Cs(a, k, i, vs, v) == Nil{} : Tc()}, +nb: {Cs(b, k, i, vs, v) == Nil{} : Tc()}) -> Drops(t, a, b, d, k, i, n, vs, v):
  match p:
    case Tuple{+z, +h}:
      drops.if(U32.is_ne(z, 0), t, a, b, d, k, i, x, n, vs, v, z, h, {==}, et, fb, ha, hb, na, nb)

def drops(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +x: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Ts.Exp.total(t)), +fa: {Ts.Code.sets(a, m) == Some{x} : Ts.Masks()}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()}, +full: Gt.Full(vs)) ->
  Drops(t, a, b, d, k, i, n, vs, v):
  drops.of(t, a, b, d, k, i, x, n, vs, v, dry(t, vs, v, ok), fb, Ts.total(t, vs, v, ok, full), Ts.sets(a, k, i, m, x, vs, v, fa, full), Ts.sets(b, k, i, x, n, vs, v, fb, full), quiet(a, k, i, m, x, vs, v, fa), quiet(b, k, i, x, n, vs, v, fb))

def dropped(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +y: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: Like(vs, us, y), +run: {R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == Some{s} : R.End()},
  h1: Drops(t, a, b, d, k, i, y, vs, v), h2: Drops(t, a, b, d, k, i, y, us, v),
  g: @+ws: Gt.Vars() -> @+xs: Gt.Vars() -> @+e: Like(ws, xs, y) -> @+f1: Gt.Full(ws) -> @+f2: Gt.Full(xs) -> @+r: {R.Run(d, k, i, ws, v) == Some{s} : R.End()} -> Alike(d, k, i, ws, xs, v)) -> Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v):
  match h1 h2:
    case Tuple{+ws, Tuple{+t1, Tuple{+e1, Tuple{+q1, +f1}}}} Tuple{+xs, Tuple{+t2, Tuple{+e2, Tuple{+q2, +f2}}}}:
      K.trans3(Tc(), Cs(Sh.Code.if{t, a, b, d}, k, i, vs, v), Cs(d, k, i, ws, v), Cs(d, k, i, xs, v), Cs(Sh.Code.if{t, a, b, d}, k, i, us, v), t1,
        g(ws)(xs)(K.trans3(Gt.Vars(), Ts.Only(ws, y), Ts.Only(vs, y), Ts.Only(us, y), Ts.Only(xs, y), Equal.sym(Gt.Vars(), Ts.Only(vs, y), Ts.Only(ws, y), q1), q, q2))(f1)(f2)(
          Equal.trans(R.End(), R.Run(d, k, i, ws, v), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), R.Run(d, k, i, ws, v), e1), run)),
        Equal.sym(Tc(), Cs(Sh.Code.if{t, a, b, d}, k, i, us, v), Cs(d, k, i, xs, v), t2))

# LEMMA
# -----

def with(+vs: Gt.Vars(), +us: Gt.Vars(), +m: Ts.Mask(), +w: U32, +x: U32, +q: Like(vs, us, m)) -> Like(Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x), Ts.Mask.with(m, w, 0, True{})):
  +m1 = Ts.Mask.with(m, w, 0, True{})
  K.trans3(Gt.Vars(), Ts.Only(Me.With(U32, vs, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(vs, m), w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.Only(Me.With(U32, us, w, 0, x), m1),
    Ts.with(vs, m, w, 0, True{}, x), Equal.cong(Gt.Vars(), Gt.Vars(), z => Ts.Only(Me.With(U32, z, w, 0, x), m1), Ts.Only(vs, m), Ts.Only(us, m), q),
    Equal.sym(Gt.Vars(), Ts.Only(Me.With(U32, us, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.with(us, m, w, 0, True{}, x)))

# the write of x at the word j: what comes after it
def wrote(+b: U32, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +j: U32, +x: U32, +cs: Mm.Buffers, +w: {Me.Write(v, b, j, x) == Some{cs} : Maybe<&2, Mm.Buffers>}, h: Alike(d, k, i, vs, us, cs)) -> {Al.Wrote(b, d, 0, k, i, vs, v, j, x) == Al.Wrote(b, d, 0, k, i, us, v, j, x) : Tc()}:
  %Equal.sym(Maybe<&2, Mm.Buffers>, Me.Write(v, b, j, x), Some{cs}, w) :
    {T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) == T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{us, cs}, _), ws => cs => T.Code.touches(d, 0, k, i, ws, cs)) : Tc()}
  h

def puts(+b: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +j: U32, +x: U32, p: R.Is(e, vs, v, x), q: R.Is(e, us, v, x), h: {Al.Wrote(b, d, 0, k, i, vs, v, j, x) == Al.Wrote(b, d, 0, k, i, us, v, j, x) : Tc()}) -> {Al.Puts(b, e, d, 0, k, i, vs, v, j) == Al.Puts(b, e, d, 0, k, i, us, v, j) : Tc()}:
  Equal.cong(Tc(), Tc(), z => Con{T.Touch{True{}, b, j}, z}, T.Next(Me.Exp.eval(e, 0, vs, v), x => Al.Wrote(b, d, 0, k, i, vs, v, j, x)), T.Next(Me.Exp.eval(e, 0, us, v), x => Al.Wrote(b, d, 0, k, i, us, v, j, x)),
    Al.next.same(x => Al.Wrote(b, d, 0, k, i, vs, v, j, x), x => Al.Wrote(b, d, 0, k, i, us, v, j, x), Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x, p, q, h))

def code(c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +f: {Ts.Code.flow(c, m) == Some{n} : Ts.Masks()}, +q: Like(vs, us, m), +fv: Gt.Full(vs), +fu: Gt.Full(us),
  +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> Alike(c, k, i, vs, us, v):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, True{})
      +ok = Ts.when.l(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f)
      X.given(U32, Me.St, Alike(Sh.Code.set{w, e, d}, k, i, vs, us, v), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v), s, run, x => p => r =>
        Al.both.same(E(e, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => Al.Sets(w, d, 0, k, i, vs, v, x)), E(e, us, v), T.Next(Me.Exp.eval(e, 0, us, v), x => Al.Sets(w, d, 0, k, i, us, v, x)), exp(e, m, vs, us, v, ok, q),
          Al.next.same(x => Al.Sets(w, d, 0, k, i, vs, v, x), x => Al.Sets(w, d, 0, k, i, us, v, x), Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), x, p, Ts.value(e, m, vs, us, v, x, ok, q, p),
            code(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x), v, s, Ts.when.r(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f), with(vs, us, m, w, x, q), Ts.full.with(vs, w, x, fv), Ts.full.with(us, w, x, fu), r))))
    case Sh.Code.put{+b, +a, +e, +d}:
      +ok = Ts.when.l(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Ts.Code.flow(d, m), n, f)
      +oa = K.and.l(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok)
      +oe = K.and.r(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok)
      X.given(U32, Me.St, Alike(Sh.Code.put{b, a, e, d}, k, i, vs, us, v), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, run, j => p => r =>
        X.given(U32, Me.St, Alike(Sh.Code.put{b, a, e, d}, k, i, vs, us, v), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Alike(Sh.Code.put{b, a, e, d}, k, i, vs, us, v), Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, cs => w => r3 =>
            Al.both.same(E(a, vs, v), T.Both(E(e, vs, v), T.Next(Me.Exp.eval(a, 0, vs, v), j => Al.Puts(b, e, d, 0, k, i, vs, v, j))), E(a, us, v), T.Both(E(e, us, v), T.Next(Me.Exp.eval(a, 0, us, v), j => Al.Puts(b, e, d, 0, k, i, us, v, j))), exp(a, m, vs, us, v, oa, q),
              Al.both.same(E(e, vs, v), T.Next(Me.Exp.eval(a, 0, vs, v), j => Al.Puts(b, e, d, 0, k, i, vs, v, j)), E(e, us, v), T.Next(Me.Exp.eval(a, 0, us, v), j => Al.Puts(b, e, d, 0, k, i, us, v, j)), exp(e, m, vs, us, v, oe, q),
                Al.next.same(j => Al.Puts(b, e, d, 0, k, i, vs, v, j), j => Al.Puts(b, e, d, 0, k, i, us, v, j), Me.Exp.eval(a, 0, vs, v), Me.Exp.eval(a, 0, us, v), j, p, Ts.value(a, m, vs, us, v, j, oa, q, p),
                  puts(b, e, d, k, i, vs, us, v, j, x, p2, Ts.value(e, m, vs, us, v, x, oe, q, p2),
                    wrote(b, d, k, i, vs, us, v, j, x, cs, w, code(d, k, i, m, n, vs, us, cs, s, Ts.when.r(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Ts.Code.flow(d, m), n, f), q, fv, fu, r3)))))))))
    case Sh.Code.if{+t, +a, +b, +d}:
      Ts.way(Ts.Exp.reads(t, m), Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)))),
        Ts.When(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)))), n, f,
        ok => g => X.given(Ts.Mask(), Ts.Mask(), Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y))), n, g, x => fa => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)), n, g2, y => fb => fd =>
            X.given(U32, Me.St, Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => p => r =>
              C.ran(Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
                Al.both.same(E(t, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), x => Al.Ifs(a, b, d, 0, k, i, vs, v, x)), E(t, us, v), T.Next(Me.Exp.eval(t, 0, us, v), x => Al.Ifs(a, b, d, 0, k, i, us, v, x)), exp(t, m, vs, us, v, ok, q),
                  Al.next.same(x => Al.Ifs(a, b, d, 0, k, i, vs, v, x), x => Al.Ifs(a, b, d, 0, k, i, us, v, x), Me.Exp.eval(t, 0, vs, v), Me.Exp.eval(t, 0, us, v), z, p, Ts.value(t, m, vs, us, v, z, ok, q, p),
                    Al.both.same(Al.Two.touches(a, b, 0, k, i, vs, v, z), T.After(Al.Two(a, b, 0, k, i, vs, v, z), ws => cs => Cs(d, k, i, ws, cs)), Al.Two.touches(a, b, 0, k, i, us, v, z), T.After(Al.Two(a, b, 0, k, i, us, v, z), ws => cs => Cs(d, k, i, ws, cs)),
                      fork(U32.is_ne(z, 0), Cs(a, k, i, vs, v), Cs(b, k, i, vs, v), Cs(a, k, i, us, v), Cs(b, k, i, us, v), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), Me.St{ws, u}, h,
                        ha => code(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa, q, fv, fu, ha), hb => code(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)),
                      then(Ts.Mask.meet(x, y), d, k, i, Al.Two(a, b, 0, k, i, vs, v, z), Al.Two(a, b, 0, k, i, us, v, z), ws, u, h,
                        Ts.fork(U32.is_ne(z, 0), x, y, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v), Me.St{ws, u}, h,
                          ha => Ts.same(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa, q, fv, fu, ha), hb => Ts.same(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)),
                        xs => q2 => fw => fx => code(d, k, i, Ts.Mask.meet(x, y), n, ws, xs, u, s, fd, q2, fw, fx, r2))))))))),
        g => X.given(Ts.Mask(), Ts.Mask(), Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)), n,
          Ts.when.r(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g), x => fa => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), Alike(Sh.Code.if{t, a, b, d}, k, i, vs, us, v), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y), n, g2, y => fb => fd =>
            (+tt = Ts.when.l(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g);
              +q1 = Ts.move(x, m, vs, us, q, Ts.sets.thru(a, m, x, vs, fa), Ts.sets.thru(a, m, x, us, fa));
              dropped(t, a, b, d, k, i, y, vs, us, v, s, Ts.move(y, x, vs, us, q1, Ts.sets.thru(b, x, y, vs, fb), Ts.sets.thru(b, x, y, us, fb)), run,
                drops(t, a, b, d, k, i, m, x, y, vs, v, tt, fa, fb, fv), drops(t, a, b, d, k, i, m, x, y, us, v, tt, fa, fb, fu),
                ws => xs => e => f1 => f2 => r => code(d, k, i, y, n, ws, xs, v, s, fd, e, f1, f2, r))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +ok = Ts.when.l(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x)), n, f)
      X.given(Ts.Mask(), Ts.Mask(), Alike(Sh.Code.switch{e, cs, d}, k, i, vs, us, v), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x), n, Ts.when.r(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x)), n, f), x => fc => fd =>
        X.given(U32, Me.St, Alike(Sh.Code.switch{e, cs, d}, k, i, vs, us, v), Me.Exp.eval(e, 0, vs, v), z => R.Then(R.Run(cs, z, 0, vs, v), d, k, i), s, run, z => p => r =>
          C.ran(Alike(Sh.Code.switch{e, cs, d}, k, i, vs, us, v), R.Run(cs, z, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
            Al.both.same(E(e, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => Al.Switch(cs, d, 0, k, i, vs, v, x)), E(e, us, v), T.Next(Me.Exp.eval(e, 0, us, v), x => Al.Switch(cs, d, 0, k, i, us, v, x)), exp(e, m, vs, us, v, ok, q),
              Al.next.same(x => Al.Switch(cs, d, 0, k, i, vs, v, x), x => Al.Switch(cs, d, 0, k, i, us, v, x), Me.Exp.eval(e, 0, vs, v), Me.Exp.eval(e, 0, us, v), z, p, Ts.value(e, m, vs, us, v, z, ok, q, p),
                Al.both.same(Cs(cs, z, 0, vs, v), T.After(R.Run(cs, z, 0, vs, v), ws => cs => Cs(d, k, i, ws, cs)), Cs(cs, z, 0, us, v), T.After(R.Run(cs, z, 0, us, v), ws => cs => Cs(d, k, i, ws, cs)), code(cs, z, 0, m, x, vs, us, v, Me.St{ws, u}, fc, q, fv, fu, h),
                  then(x, d, k, i, R.Run(cs, z, 0, vs, v), R.Run(cs, z, 0, us, v), ws, u, h, Ts.same(cs, z, 0, m, x, vs, us, v, Me.St{ws, u}, fc, q, fv, fu, h), xs => q2 => fw => fx => code(d, k, i, x, n, ws, xs, u, s, fd, q2, fw, fx, r2))))))))
    case Sh.Code.case{+a, +rest}:
      X.given(Ts.Mask(), Ts.Mask(), Alike(Sh.Code.case{a, rest}, k, i, vs, us, v), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(rest, m), y => Some{Ts.Mask.meet(x, y)}), n, f, x => fa => g =>
        X.given(Ts.Mask(), Ts.Mask(), Alike(Sh.Code.case{a, rest}, k, i, vs, us, v), Ts.Code.flow(rest, m), y => Some{Ts.Mask.meet(x, y)}, n, g, y => fb => _ =>
          fork(U32.is_eq(i, k), Cs(a, k, i, vs, v), Cs(rest, k, U32.inc(i), vs, v), Cs(a, k, i, us, v), Cs(rest, k, U32.inc(i), us, v), R.Run(a, k, i, vs, v), R.Run(rest, k, U32.inc(i), vs, v), s, run,
            ha => code(a, k, i, m, x, vs, us, v, s, fa, q, fv, fu, ha), hb => code(rest, k, U32.inc(i), m, y, vs, us, v, s, fb, q, fv, fu, hb))))

# One code after another one
# --------------------------

def assoc(xs: Tc(), +ys: Tc(), +zs: Tc()) -> {T.Both(T.Both(xs, ys), zs) == T.Both(xs, T.Both(ys, zs)) : Tc()}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.cong(Tc(), Tc(), z => Con{x, z}, T.Both(T.Both(rest, ys), zs), T.Both(rest, T.Both(ys, zs)), assoc(rest, ys, zs))

# c has sets and tests, one behind the other
def Line(c: Sh.Code) -> Bool:
  match c:
    case Sh.Code.end{}:
      True{}
    case Sh.Code.set{_, _, d}:
      Line(d)
    case Sh.Code.if{_, _, _, d}:
      Line(d)
    case _:
      False{}

def Parts(+c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  {Cs(Ks.Seq(c, d), k, i, vs, v) == T.Both(Cs(c, k, i, vs, v), T.After(R.Run(c, k, i, vs, v), ws => cs => Cs(d, k, i, ws, cs))) : Tc()}

def both.l(+a: Tc(), +b: Tc(), +c: Tc(), +d: Tc(), h: {b == T.Both(c, d) : Tc()}) -> {T.Both(a, b) == T.Both(T.Both(a, c), d) : Tc()}:
  Equal.trans(Tc(), T.Both(a, b), T.Both(a, T.Both(c, d)), T.Both(T.Both(a, c), d), Equal.cong(Tc(), Tc(), z => T.Both(a, z), b, T.Both(c, d), h), Equal.sym(Tc(), T.Both(T.Both(a, c), d), T.Both(a, T.Both(c, d)), assoc(a, c, d)))

def line.set(m: Maybe<&2, U32>, +w: U32, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers, r: @+x: U32 -> Parts(c, d, k, i, Me.With(U32, vs, w, 0, x), v)) ->
  {T.Next(m, x => Cs(Ks.Seq(c, d), k, i, Me.With(U32, vs, w, 0, x), v)) == T.Both(T.Next(m, x => Cs(c, k, i, Me.With(U32, vs, w, 0, x), v)), T.After(Maybe.bind(&2, U32, Me.St, m, x => Me.Code.run(c, 0, k, i, Me.With(U32, vs, w, 0, x), v)), ws => cs => Cs(d, k, i, ws, cs))) : Tc()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      r(x)

def line.then(m: R.End(), +t: Tc(), +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, r: @+vs: Gt.Vars() -> @+v: Mm.Buffers -> Parts(c, d, k, i, vs, v)) ->
  {T.Both(t, T.After(m, ws => cs => Cs(Ks.Seq(c, d), k, i, ws, cs))) == T.Both(T.Both(t, T.After(m, ws => cs => Cs(c, k, i, ws, cs))), T.After(R.Then(m, c, k, i), ws => cs => Cs(d, k, i, ws, cs))) : Tc()}:
  match m:
    case None{}:
      Equal.sym(Tc(), T.Both(T.Both(t, Nil{}), Nil{}), T.Both(t, Nil{}), assoc(t, Nil{}, Nil{}))
    case Some{Me.St{+vs, +v}}:
      both.l(t, Cs(Ks.Seq(c, d), k, i, vs, v), Cs(c, k, i, vs, v), T.After(R.Run(c, k, i, vs, v), ws => cs => Cs(d, k, i, ws, cs)), r(vs)(v))

def line.if(m: Maybe<&2, U32>, +a: Sh.Code, +b: Sh.Code, +c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers, r: @+us: Gt.Vars() -> @+u: Mm.Buffers -> Parts(c, d, k, i, us, u)) ->
  {T.Next(m, x => Al.Ifs(a, b, Ks.Seq(c, d), 0, k, i, vs, v, x)) ==
    T.Both(T.Next(m, x => Al.Ifs(a, b, c, 0, k, i, vs, v, x)), T.After(Maybe.bind(&2, U32, Me.St, m, x => R.Then(Al.Two(a, b, 0, k, i, vs, v, x), c, k, i)), ws => cs => Cs(d, k, i, ws, cs))) : Tc()}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      line.then(Al.Two(a, b, 0, k, i, vs, v, x), Al.Two.touches(a, b, 0, k, i, vs, v, x), c, d, k, i, r)

def line(c: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Yes(Line(c))) -> Parts(c, d, k, i, vs, v):
  match c:
    case Sh.Code.end{}:
      {==}
    case Sh.Code.set{+w, +e, +c2}:
      both.l(E(e, vs, v), T.Next(Me.Exp.eval(e, 0, vs, v), x => Cs(Ks.Seq(c2, d), k, i, Me.With(U32, vs, w, 0, x), v)), T.Next(Me.Exp.eval(e, 0, vs, v), x => Cs(c2, k, i, Me.With(U32, vs, w, 0, x), v)),
        T.After(R.Run(Sh.Code.set{w, e, c2}, k, i, vs, v), ws => cs => Cs(d, k, i, ws, cs)), line.set(Me.Exp.eval(e, 0, vs, v), w, c2, d, k, i, vs, v, x => line(c2, d, k, i, Me.With(U32, vs, w, 0, x), v, ok)))
    case Sh.Code.if{+t, +a, +b, +c2}:
      both.l(E(t, vs, v), T.Next(Me.Exp.eval(t, 0, vs, v), x => Al.Ifs(a, b, Ks.Seq(c2, d), 0, k, i, vs, v, x)), T.Next(Me.Exp.eval(t, 0, vs, v), x => Al.Ifs(a, b, c2, 0, k, i, vs, v, x)),
        T.After(R.Run(Sh.Code.if{t, a, b, c2}, k, i, vs, v), ws => cs => Cs(d, k, i, ws, cs)), line.if(Me.Exp.eval(t, 0, vs, v), a, b, c2, d, k, i, vs, v, us => u => line(c2, d, k, i, us, u, ok)))
    case Sh.Code.put{+b, +a, +e, +c2}:
      K.ff(Parts(Sh.Code.put{b, a, e, c2}, d, k, i, vs, v), ok)
    case Sh.Code.switch{+e, +a, +c2}:
      K.ff(Parts(Sh.Code.switch{e, a, c2}, d, k, i, vs, v), ok)
    case Sh.Code.case{+a, +c2}:
      K.ff(Parts(Sh.Code.case{a, c2}, d, k, i, vs, v), ok)

# The turn
# --------

def Op.k() -> Sh.Exp:
  Ma.And(Ma.V(Ma.Code()), Ma.K(127))

def End.code() -> Sh.Code:
  Ma.Tested(Ks.Turn.tail())

def Cases() -> Sh.Code:
  Ma.Ops.cases(Ma.Ops.all())

def B1() -> Sh.Code:
  Sh.Code.if{Ma.Eq(Ma.V(Ma.Ok()), Ma.Shr(Ma.V(Ma.Code()), 7)), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.V(Ma.PD())), Ma.End()), Ma.End(), Ma.End()}

def B2() -> Sh.Code:
  Sh.Code.if{Ma.Lt(Op.k(), Ma.K(71)), Ma.End(), Ma.Floats(), Ma.Given()}

# the end of a turn that is no test reads no flag
def no(+zs: Gt.Vars(), +v: Mm.Buffers, +k: U32, +a: R.Is(Op.k(), zs, v, k), +l: {U32.is_lt(k, 6) == False{} : Bool}) -> {Cs(End.code(), 0, 0, zs, v) == Cs(Ts.No(), 0, 0, zs, v) : Tc()}:
  Equal.cong(Maybe<&2, U32>, Tc(), z => T.Next(z, x => Al.Ifs(B1(), B2(), Ks.Turn.tail(), 0, 0, 0, zs, v, x)), Me.Exp.eval(Ma.Lt(Op.k(), Ma.K(6)), 0, zs, v), Some{0},
    R.bin(Sh.Bin.lt{}, Op.k(), Ma.K(6), zs, v, k, 6, 0, a, {==}, (%Equal.sym(Bool, U32.is_lt(k, 6), False{}, l) : {Some{Me.Bit(_)} == Some{0} : Maybe<&2, U32>}; {==})))

def last.if(b: Bool, +k: U32, +xs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, +l: {U32.is_lt(k, 6) == b : Bool}, +a: R.Is(Op.k(), xs, v, k), +q: Like(xs, us, Ts.Seen()), +fx: Gt.Full(xs), +fu: Gt.Full(us),
  +run: Gt.Runs(Cases(), k, 0, xs, v, ws, u), +last: {R.Run(End.code(), 0, 0, ws, u) == Some{s} : R.End()}) -> {T.After(R.Run(Cases(), k, 0, xs, v), ws => cs => Cs(End.code(), 0, 0, ws, cs)) == T.After(R.Run(Cases(), k, 0, us, v), ws => cs => Cs(End.code(), 0, 0, ws, cs)) : Tc()}:
  match b:
    case True{}:
      then(Ts.Seen.test(), End.code(), 0, 0, R.Run(Cases(), k, 0, xs, v), R.Run(Cases(), k, 0, us, v), ws, u, run, Ts.test(U32.to_nat(k), k, xs, us, v, Me.St{ws, u}, U321.back(k), Nt.to.fits(k), l, q, fx, fu, run), zs => q2 => fw => fz =>
        code(End.code(), 0, 0, Ts.Seen.test(), Ts.Ends(Ts.Code.flow(End.code(), Ts.Seen.test())), ws, zs, u, s, Ts.flow.test(), q2, fw, fz, last))
    case False{}:
      then(Ts.Seen(), End.code(), 0, 0, R.Run(Cases(), k, 0, xs, v), R.Run(Cases(), k, 0, us, v), ws, u, run, Ts.same(Cases(), k, 0, Ts.Seen(), Ts.Seen(), xs, us, v, Me.St{ws, u}, Ts.flow.ops(), q, fx, fu, run), zs => q2 => fw => fz =>
        (+a1 = Equal.trans(Maybe<&2, U32>, Me.Exp.eval(Op.k(), 0, ws, u), Me.Exp.eval(Op.k(), 0, xs, v), Some{k},
            Equal.cong(Maybe<&2, U32>, Maybe<&2, U32>, z => Maybe.bind(&2, U32, U32, z, x => Some{U32.and(x, 127)}), Me.At(U32, ws, Ma.Code(), 0), Me.At(U32, xs, Ma.Code(), 0), Ts.stays(Cases(), k, 0, Ma.Code(), xs, v, Me.St{ws, u}, {==}, run)), a);
          K.trans3(Tc(), Cs(End.code(), 0, 0, ws, u), Cs(Ts.No(), 0, 0, ws, u), Cs(Ts.No(), 0, 0, zs, u), Cs(End.code(), 0, 0, zs, u), no(ws, u, k, a1, l),
            code(Ts.No(), 0, 0, Ts.Seen(), Ts.Ends(Ts.Code.flow(Ts.No(), Ts.Seen())), ws, zs, u, s, Ts.flow.no(), q2, fw, fz,
              Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, ws, u), R.Run(End.code(), 0, 0, ws, u), Some{s}, Equal.sym(R.End(), R.Run(End.code(), 0, 0, ws, u), R.Run(Ts.No(), 0, 0, ws, u), Ts.tested.no(ws, u, k, a1, l)), last)),
            Equal.sym(Tc(), Cs(End.code(), 0, 0, zs, u), Cs(Ts.No(), 0, 0, zs, u), no(zs, u, k, Ts.value(Op.k(), Ts.Seen(), ws, zs, u, k, {==}, q2, a1), l)))))

# the operation and the end
def sw(+xs: Gt.Vars(), +zs: Gt.Vars(), +y: Mm.Buffers, +s: Me.St, +q: Like(xs, zs, Ts.Seen()), +fx: Gt.Full(xs), +fz: Gt.Full(zs), +r: {R.Run(Ks.Turn.sw(), 0, 0, xs, y) == Some{s} : R.End()}) -> Alike(Ks.Turn.sw(), 0, 0, xs, zs, y):
  X.given(U32, Me.St, Alike(Ks.Turn.sw(), 0, 0, xs, zs, y), Me.Exp.eval(Op.k(), 0, xs, y), k => R.Then(R.Run(Cases(), k, 0, xs, y), End.code(), 0, 0), s, r, k => a => r2 =>
    C.ran(Alike(Ks.Turn.sw(), 0, 0, xs, zs, y), R.Run(Cases(), k, 0, xs, y), ws => ds => R.Run(End.code(), 0, 0, ws, ds), s, r2, ws => u => c => r3 =>
      Al.next.same(x => Al.Switch(Cases(), End.code(), 0, 0, 0, xs, y, x), x => Al.Switch(Cases(), End.code(), 0, 0, 0, zs, y, x), Me.Exp.eval(Op.k(), 0, xs, y), Me.Exp.eval(Op.k(), 0, zs, y), k, a, Ts.value(Op.k(), Ts.Seen(), xs, zs, y, k, {==}, q, a),
        Al.both.same(Cs(Cases(), k, 0, xs, y), T.After(R.Run(Cases(), k, 0, xs, y), ws => cs => Cs(End.code(), 0, 0, ws, cs)), Cs(Cases(), k, 0, zs, y), T.After(R.Run(Cases(), k, 0, zs, y), ws => cs => Cs(End.code(), 0, 0, ws, cs)),
          code(Cases(), k, 0, Ts.Seen(), Ts.Seen(), xs, zs, y, Me.St{ws, u}, Ts.flow.ops(), q, fx, fz, c), last.if(U32.is_lt(k, 6), k, xs, zs, y, ws, u, s, {==}, a, q, fx, fz, c, r3)))))

def split(+vs: Gt.Vars(), +v: Mm.Buffers) -> {Cs(Ma.Turn(), 0, 0, vs, v) == T.Both(Cs(Ks.Turn.head(), 0, 0, vs, v), T.After(R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => cs => Cs(Ks.Turn.sw(), 0, 0, ws, cs))) : Tc()}:
  %Equal.sym(Sh.Code, Ma.Turn(), Ks.Seq(Ks.Turn.head(), Ks.Turn.sw()), Ks.turn.split()) : {Cs(_, 0, 0, vs, v) == T.Both(Cs(Ks.Turn.head(), 0, 0, vs, v), T.After(R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => cs => Cs(Ks.Turn.sw(), 0, 0, ws, cs))) : Tc()}
  line(Ks.Turn.head(), Ks.Turn.sw(), 0, 0, vs, v, {==})

# LEMMA
def turn(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: Like(vs, us, Ts.Kept()), +fv: Gt.Full(vs), +fu: Gt.Full(us), +run: {R.Run(Ma.Turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> Alike(Ma.Turn(), 0, 0, vs, us, v):
  C.ran(Alike(Ma.Turn(), 0, 0, vs, us, v), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Ks.Turn.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), R.Run(Ma.Turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Ma.Turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Ks.Turn.sw(), 0, 0), Ts.turn.split(vs, v)), run),
    xs => y => h => r => K.trans3(Tc(), Cs(Ma.Turn(), 0, 0, vs, v), T.Both(Cs(Ks.Turn.head(), 0, 0, vs, v), T.After(R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => cs => Cs(Ks.Turn.sw(), 0, 0, ws, cs))),
      T.Both(Cs(Ks.Turn.head(), 0, 0, us, v), T.After(R.Run(Ks.Turn.head(), 0, 0, us, v), ws => cs => Cs(Ks.Turn.sw(), 0, 0, ws, cs))), Cs(Ma.Turn(), 0, 0, us, v), split(vs, v),
      Al.both.same(Cs(Ks.Turn.head(), 0, 0, vs, v), T.After(R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => cs => Cs(Ks.Turn.sw(), 0, 0, ws, cs)), Cs(Ks.Turn.head(), 0, 0, us, v), T.After(R.Run(Ks.Turn.head(), 0, 0, us, v), ws => cs => Cs(Ks.Turn.sw(), 0, 0, ws, cs)),
        code(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, us, v, Me.St{xs, y}, Ts.flow.head(), q, fv, fu, h),
        then(Ts.Seen(), Ks.Turn.sw(), 0, 0, R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Run(Ks.Turn.head(), 0, 0, us, v), xs, y, h, Ts.same(Ks.Turn.head(), 0, 0, Ts.Kept(), Ts.Seen(), vs, us, v, Me.St{xs, y}, Ts.flow.head(), q, fv, fu, h),
          zs => q2 => fx => fz => sw(xs, zs, y, s, q2, fx, fz, r))),
      Equal.sym(Tc(), Cs(Ma.Turn(), 0, 0, us, v), T.Both(Cs(Ks.Turn.head(), 0, 0, us, v), T.After(R.Run(Ks.Turn.head(), 0, 0, us, v), ws => cs => Cs(Ks.Turn.sw(), 0, 0, ws, cs))), split(us, v))))
