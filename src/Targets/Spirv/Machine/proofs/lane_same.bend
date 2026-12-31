import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nat.bend as Nt
import ../../../../Shared/proofs/u32.bend as U321
import ../../../../Shared/proofs/sums.bend as Su
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/code.bend as C
import ../impl.bend as Ma
import ../group.bend as G
import ./ks.bend as Ks
import ./run.bend as R
import ./slice.bend as Sc
import ./group_turn.bend as Gt
import ./turn_same.bend as Ts
import ./lets.bend as Le

# What a turn of a lane reads of its variables
# ============================================
#
# LEMMA same of ./turn_same.bend, for lists that have more variables after those of the machine

# the first ones are those of the machine
def Fits(vs: Gt.Vars()) -> Data:
  Sigma<&2, &2, Gt.Vars(), ms => {Gt.Shape(vs) == List.append(&2, U32, Gt.First(), ms) : Gt.Vars()}>

def has.app.if(b: Bool, +y: U32, +A: Maybe<&2, U32>, +B: Maybe<&2, U32>, h: Ts.Yes(Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{y}, A))), r: Ts.Yes(Maybe.is_some(&2, U32, A)) -> Ts.Yes(Maybe.is_some(&2, U32, B))) ->
  Ts.Yes(Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{y}, B))):
  match b:
    case True{}:
      {==}
    case False{}:
      r(h)

def has.app(zs: Gt.Vars(), +ms: Gt.Vars(), +i: U32, +j: U32, h: Ts.Yes(Gt.Has(zs, i, j))) -> Ts.Yes(Gt.Has(List.append(&2, U32, zs, ms), i, j)):
  match zs:
    case Nil{}:
      K.ff(Ts.Yes(Gt.Has(ms, i, j)), h)
    case Con{+y, +rest}:
      has.app.if(U32.is_eq(j, i), y, Me.At(U32, rest, i, U32.inc(j)), Me.At(U32, List.append(&2, U32, rest, ms), i, U32.inc(j)), h, g => has.app(rest, ms, i, U32.inc(j), g))

def fits.has(+vs: Gt.Vars(), +i: U32, full: Fits(vs), h: Ts.Yes(Gt.Has(Gt.First(), i, 0))) -> Ts.Yes(Gt.Has(Gt.Shape(vs), i, 0)):
  match full:
    case Tuple{+ms, +e}:
      %Equal.sym(Gt.Vars(), Gt.Shape(vs), List.append(&2, U32, Gt.First(), ms), e) : Ts.Yes(Gt.Has(_, i, 0))
      has.app(Gt.First(), ms, i, 0, h)

def Same(+n: Ts.Mask(), +r: R.End(), s: Me.St) -> Data:
  match s:
    case Me.St{+ws, +u}:
      Sigma<&2, &2, Gt.Vars(), xs => K.P2({r == Some{Me.St{xs, u}} : R.End()}, K.P2({Ts.Only(ws, n) == Ts.Only(xs, n) : Gt.Vars()}, K.P2(Fits(ws), Fits(xs))))>
def total.op(+o: Sh.Bin, +x: Sh.Exp, +y: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Ts.Yes(Ts.Bin.total(o)), p: Sigma<&2, &2, U32, a => R.Is(x, vs, v, a)>, q: Sigma<&2, &2, U32, b => R.Is(y, vs, v, b)>) -> Sigma<&2, &2, U32, z => R.Is(Sh.Exp.op{o, x, y}, vs, v, z)>:
  match p q:
    case Tuple{+a, +ha} Tuple{+b, +hb}:
      Ts.total.bin(o, x, y, vs, v, a, b, ok, ha, hb)

# LEMMA: such an expression has a value
def total(e: Sh.Exp, +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Ts.Yes(Ts.Exp.total(e)), +full: Fits(vs)) -> Sigma<&2, &2, U32, x => R.Is(e, vs, v, x)>:
  match e:
    case Sh.Exp.k{+x}:
      (x, {==})
    case Sh.Exp.var{+i}:
      Ts.some(vs, i, 0, fits.has(vs, i, full, ok))
    case Sh.Exp.op{+o, +x, +y}:
      +ok2 = K.and.r(Ts.Bin.total(o), Ts.Exp.total(x) && Ts.Exp.total(y), ok)
      total.op(o, x, y, vs, v, K.and.l(Ts.Bin.total(o), Ts.Exp.total(x) && Ts.Exp.total(y), ok), total(x, vs, v, K.and.l(Ts.Exp.total(x), Ts.Exp.total(y), ok2), full), total(y, vs, v, K.and.r(Ts.Exp.total(x), Ts.Exp.total(y), ok2), full))
    case Sh.Exp.at{+b, +i}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.at{b, i}, vs, v, x)>, ok)
    case Sh.Exp.ones{+y}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.ones{y}, vs, v, x)>, ok)
    case Sh.Exp.pick{+c, +y, +z}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.pick{c, y, z}, vs, v, x)>, ok)
    case Sh.Exp.lane{}:
      K.ff(Sigma<&2, &2, U32, x => R.Is(Sh.Exp.lane{}, vs, v, x)>, ok)

def full.with(+vs: Gt.Vars(), +w: U32, +x: U32, full: Fits(vs)) -> Fits(Me.With(U32, vs, w, 0, x)):
  match full:
    case Tuple{+ms, +e}:
      (ms, Equal.trans(Gt.Vars(), Gt.Shape(Me.With(U32, vs, w, 0, x)), Gt.Shape(vs), List.append(&2, U32, Gt.First(), ms), Gt.shape.with(vs, w, 0, x), e))

# such code ends, with the same buffers
def Quiet(+c: Sh.Code, +k: U32, +i: U32, +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Gt.Vars(), ws => K.P2(Gt.Runs(c, k, i, vs, v, ws, v), K.P2({Ts.Only(vs, n) == Ts.Only(ws, n) : Gt.Vars()}, Fits(ws)))>

def sets.set(+w: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +x: U32, +p: R.Is(e, vs, v, x), +f: {Ts.Code.sets(d, Ts.Mask.with(m, w, 0, False{})) == Some{n} : Ts.Masks()}, h: Quiet(d, k, i, n, Me.With(U32, vs, w, 0, x), v)) ->
  Quiet(Sh.Code.set{w, e, d}, k, i, n, vs, v):
  match h:
    case Tuple{+ws, Tuple{+r, Tuple{+q, +g}}}:
      +m1 = Ts.Mask.with(m, w, 0, False{})
      +us = Me.With(U32, vs, w, 0, x)
      (ws, (R.set(q => {q == Some{Me.St{ws, v}} : R.End()}, w, e, d, k, i, vs, v, x, p, r),
        (Equal.trans(Gt.Vars(), Ts.Only(vs, n), Ts.Only(us, n), Ts.Only(ws, n), Ts.move(n, m1, vs, us, Equal.sym(Gt.Vars(), Ts.Only(us, m1), Ts.Only(vs, m1), Ts.clear(vs, m, w, 0, x)), Ts.sets.thru(d, m1, n, vs, f), Ts.sets.thru(d, m1, n, us, f)), q), g)))

def sets.of(+w: U32, +e: Sh.Exp, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +f: {Ts.Code.sets(d, Ts.Mask.with(m, w, 0, False{})) == Some{n} : Ts.Masks()}, p: Sigma<&2, &2, U32, x => R.Is(e, vs, v, x)>,
  h: @+x: U32 -> Quiet(d, k, i, n, Me.With(U32, vs, w, 0, x), v)) -> Quiet(Sh.Code.set{w, e, d}, k, i, n, vs, v):
  match p:
    case Tuple{+x, +hx}:
      sets.set(w, e, d, k, i, m, n, vs, v, x, hx, f, h(x))

def sets(c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +h: {Ts.Code.sets(c, m) == Some{n} : Ts.Masks()}, +full: Fits(vs)) -> Quiet(c, k, i, n, vs, v):
  match c:
    case Sh.Code.end{}:
      (vs, ({==}, ({==}, full)))
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, False{})
      +f = Ts.when.r(Ts.Exp.total(e), Ts.Code.sets(d, m1), n, h)
      sets.of(w, e, d, k, i, m, n, vs, v, f, total(e, vs, v, Ts.when.l(Ts.Exp.total(e), Ts.Code.sets(d, m1), n, h), full), x => sets(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), v, f, full.with(vs, w, x, full)))
    case Sh.Code.put{+b, +x, +y, +d}:
      K.none.some(Ts.Mask(), Quiet(Sh.Code.put{b, x, y, d}, k, i, n, vs, v), n, h)
    case Sh.Code.if{+t, +a, +b, +d}:
      K.none.some(Ts.Mask(), Quiet(Sh.Code.if{t, a, b, d}, k, i, n, vs, v), n, h)
    case Sh.Code.switch{+e, +cs, +d}:
      K.none.some(Ts.Mask(), Quiet(Sh.Code.switch{e, cs, d}, k, i, n, vs, v), n, h)
    case Sh.Code.case{+a, +rest}:
      K.none.some(Ts.Mask(), Quiet(Sh.Code.case{a, rest}, k, i, n, vs, v), n, h)

# a test whose branches are such code: d comes next in any case
def Skips(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers) -> Data:
  Sigma<&2, &2, Gt.Vars(), ws => K.P2({R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == R.Run(d, k, i, ws, v) : R.End()}, K.P2({Ts.Only(vs, n) == Ts.Only(ws, n) : Gt.Vars()}, Fits(ws)))>

def skips.if(y: Bool, +t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +z: U32, +p: R.Is(t, vs, v, z), +e: {U32.is_ne(z, 0) == y : Bool}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()},
  ha: Quiet(a, k, i, x, vs, v), hb: Quiet(b, k, i, n, vs, v)) -> Skips(t, a, b, d, k, i, n, vs, v):
  match y ha hb:
    case True{} Tuple{+ws, Tuple{+r, Tuple{+q, +g}}} _:
      (ws, (R.if.yes(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(a, k, i, vs, v), d, k, i, ws, v, r, {==})),
        (Ts.move(n, x, vs, ws, q, Ts.sets.thru(b, x, n, vs, fb), Ts.sets.thru(b, x, n, ws, fb)), g)))
    case False{} _ Tuple{+ws, Tuple{+r, Tuple{+q, +g}}}:
      (ws, (R.if.no(o => {o == R.Run(d, k, i, ws, v) : R.End()}, t, a, b, d, k, i, vs, v, z, p, e, R.then(o => {o == R.Run(d, k, i, ws, v) : R.End()}, R.Run(b, k, i, vs, v), d, k, i, ws, v, r, {==})), (q, g)))

def skips.of(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +x: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()}, p: Sigma<&2, &2, U32, z => R.Is(t, vs, v, z)>,
  ha: Quiet(a, k, i, x, vs, v), hb: Quiet(b, k, i, n, vs, v)) -> Skips(t, a, b, d, k, i, n, vs, v):
  match p:
    case Tuple{+z, +h}:
      skips.if(U32.is_ne(z, 0), t, a, b, d, k, i, x, n, vs, v, z, h, {==}, fb, ha, hb)

def skips(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +x: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +v: Mm.Buffers, +ok: Ts.Yes(Ts.Exp.total(t)), +fa: {Ts.Code.sets(a, m) == Some{x} : Ts.Masks()}, +fb: {Ts.Code.sets(b, x) == Some{n} : Ts.Masks()}, +full: Fits(vs)) ->
  Skips(t, a, b, d, k, i, n, vs, v):
  skips.of(t, a, b, d, k, i, x, n, vs, v, fb, total(t, vs, v, ok, full), sets(a, k, i, m, x, vs, v, fa, full), sets(b, k, i, x, n, vs, v, fb, full))

# Code
# ----

# after a part that ends the same way, d
def then(+n2: Ts.Mask(), +n: Ts.Mask(), +d: Sh.Code, +k: U32, +i: U32, +r: R.End(), +ws: Gt.Vars(), +u: Mm.Buffers, +s: Me.St, h: Same(n2, r, Me.St{ws, u}),
  g: @+xs: Gt.Vars() -> @+q: {Ts.Only(ws, n2) == Ts.Only(xs, n2) : Gt.Vars()} -> @+a: Fits(ws) -> @+b: Fits(xs) -> Same(n, R.Run(d, k, i, xs, u), s)) -> Same(n, R.Then(r, d, k, i), s):
  match h:
    case Tuple{+xs, Tuple{+e, Tuple{+q, Tuple{+a, +b}}}}:
      R.then(o => Same(n, o, s), r, d, k, i, xs, u, e, g(xs)(q)(a)(b))

# a smaller mask
def less(+n2: Ts.Mask(), +n: Ts.Mask(), +r: R.End(), s: Me.St, h: Same(n, r, s), t: @+vs: Gt.Vars() -> Ts.Thru(n2, n, vs), t2: @+vs: Gt.Vars() -> Ts.Thru(n2, n, vs)) -> Same(n2, r, s):
  match s h:
    case Me.St{+ws, +u} Tuple{+xs, Tuple{+e, Tuple{+q, +f}}}:
      (xs, (e, (Ts.move(n2, n, ws, xs, q, t(ws), t2(xs)), f)))

def fork(b: Bool, +x: Ts.Mask(), +y: Ts.Mask(), +A: R.End(), +B: R.End(), +C: R.End(), +D: R.End(), +s: Me.St, run: {Bool.pick(R.End(), b, A, B) == Some{s} : R.End()}, f: {A == Some{s} : R.End()} -> Same(x, C, s), g: {B == Some{s} : R.End()} -> Same(y, D, s)) ->
  Same(Ts.Mask.meet(x, y), Bool.pick(R.End(), b, C, D), s):
  match b:
    case True{}:
      less(Ts.Mask.meet(x, y), x, C, s, f(run), vs => Ts.meet.l(vs, x, y), vs => Ts.meet.l(vs, x, y))
    case False{}:
      less(Ts.Mask.meet(x, y), y, D, s, g(run), vs => Ts.meet.r(vs, x, y), vs => Ts.meet.r(vs, x, y))

# which of the two ways the flow of a test goes
def way(b: Bool, -G: Data, +A: Ts.Masks(), +B: Ts.Masks(), +n: Ts.Mask(), h: {Bool.pick(Ts.Masks(), b, A, B) == Some{n} : Ts.Masks()}, f: @+p: Ts.Yes(b) -> @+q: {A == Some{n} : Ts.Masks()} -> G, g: @+q: {B == Some{n} : Ts.Masks()} -> G) -> G:
  match b:
    case True{}:
      f({==})(h)
    case False{}:
      g(h)

def skipped(+t: Sh.Exp, +a: Sh.Code, +b: Sh.Code, +d: Sh.Code, +k: U32, +i: U32, +y: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, y) == Ts.Only(us, y) : Gt.Vars()}, +run: {R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v) == Some{s} : R.End()},
  h1: Skips(t, a, b, d, k, i, y, vs, v), h2: Skips(t, a, b, d, k, i, y, us, v),
  g: @+ws: Gt.Vars() -> @+xs: Gt.Vars() -> @+e: {Ts.Only(ws, y) == Ts.Only(xs, y) : Gt.Vars()} -> @+f1: Fits(ws) -> @+f2: Fits(xs) -> @+r: {R.Run(d, k, i, ws, v) == Some{s} : R.End()} -> Same(n, R.Run(d, k, i, xs, v), s)) -> Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s):
  match h1 h2:
    case Tuple{+ws, Tuple{+e1, Tuple{+q1, +f1}}} Tuple{+xs, Tuple{+e2, Tuple{+q2, +f2}}}:
      %Equal.sym(R.End(), R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), R.Run(d, k, i, xs, v), e2) : Same(n, _, s)
      g(ws)(xs)(K.trans3(Gt.Vars(), Ts.Only(ws, y), Ts.Only(vs, y), Ts.Only(us, y), Ts.Only(xs, y), Equal.sym(Gt.Vars(), Ts.Only(vs, y), Ts.Only(ws, y), q1), q, q2))(f1)(f2)(
        Equal.trans(R.End(), R.Run(d, k, i, ws, v), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Sh.Code.if{t, a, b, d}, k, i, vs, v), R.Run(d, k, i, ws, v), e1), run))

# LEMMA: two runs of c that begin with the same values in the variables of m, and the same buffers, end with the same buffers and the same values in those of n
def same(c: Sh.Code, +k: U32, +i: U32, +m: Ts.Mask(), +n: Ts.Mask(), +vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +f: {Ts.Code.flow(c, m) == Some{n} : Ts.Masks()}, +q: {Ts.Only(vs, m) == Ts.Only(us, m) : Gt.Vars()}, +fv: Fits(vs), +fu: Fits(us),
  +run: {R.Run(c, k, i, vs, v) == Some{s} : R.End()}) -> Same(n, R.Run(c, k, i, us, v), s):
  match c:
    case Sh.Code.end{}:
      %K.some.inj(Me.St, Me.St{vs, v}, s, run) : Same(n, Some{Me.St{us, v}}, _)
      %K.some.inj(Ts.Mask(), m, n, f) : Same(_, Some{Me.St{us, v}}, Me.St{vs, v})
      (us, ({==}, (q, (fv, fu))))
    case Sh.Code.set{+w, +e, +d}:
      +m1 = Ts.Mask.with(m, w, 0, True{})
      +ok = Ts.when.l(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f)
      X.given(U32, Me.St, Same(n, R.Run(Sh.Code.set{w, e, d}, k, i, us, v), s), Me.Exp.eval(e, 0, vs, v), x => R.Run(d, k, i, Me.With(U32, vs, w, 0, x), v), s, run, x => p => r =>
        R.set(o => Same(n, o, s), w, e, d, k, i, us, v, x, Ts.value(e, m, vs, us, v, x, ok, q, p),
          same(d, k, i, m1, n, Me.With(U32, vs, w, 0, x), Me.With(U32, us, w, 0, x), v, s, Ts.when.r(Ts.Exp.reads(e, m), Ts.Code.flow(d, m1), n, f),
            K.trans3(Gt.Vars(), Ts.Only(Me.With(U32, vs, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(vs, m), w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.Only(Me.With(U32, us, w, 0, x), m1),
              Ts.with(vs, m, w, 0, True{}, x), Equal.cong(Gt.Vars(), Gt.Vars(), z => Ts.Only(Me.With(U32, z, w, 0, x), m1), Ts.Only(vs, m), Ts.Only(us, m), q),
              Equal.sym(Gt.Vars(), Ts.Only(Me.With(U32, us, w, 0, x), m1), Ts.Only(Me.With(U32, Ts.Only(us, m), w, 0, x), m1), Ts.with(us, m, w, 0, True{}, x))),
            full.with(vs, w, x, fv), full.with(us, w, x, fu), r)))
    case Sh.Code.put{+b, +a, +e, +d}:
      +ok = Ts.when.l(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Ts.Code.flow(d, m), n, f)
      X.given(U32, Me.St, Same(n, R.Run(Sh.Code.put{b, a, e, d}, k, i, us, v), s), Me.Exp.eval(a, 0, vs, v), +j => Maybe.bind(&2, U32, Me.St, Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs))), s, run, j => p => r =>
        X.given(U32, Me.St, Same(n, R.Run(Sh.Code.put{b, a, e, d}, k, i, us, v), s), Me.Exp.eval(e, 0, vs, v), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs)), s, r, x => p2 => r2 =>
          X.given(Mm.Buffers, Me.St, Same(n, R.Run(Sh.Code.put{b, a, e, d}, k, i, us, v), s), Me.Write(v, b, j, x), cs => R.Run(d, k, i, vs, cs), s, r2, cs => w => r3 =>
            R.put(o => Same(n, o, s), b, a, e, d, k, i, us, v, j, x, cs, Ts.value(a, m, vs, us, v, j, K.and.l(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok), q, p), Ts.value(e, m, vs, us, v, x, K.and.r(Ts.Exp.reads(a, m), Ts.Exp.reads(e, m), ok), q, p2), w,
              same(d, k, i, m, n, vs, us, cs, s, Ts.when.r(Ts.Exp.reads(a, m) && Ts.Exp.reads(e, m), Ts.Code.flow(d, m), n, f), q, fv, fu, r3)))))
    case Sh.Code.if{+t, +a, +b, +d}:
      way(Ts.Exp.reads(t, m), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)))),
        Ts.When(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)))), n, f,
        ok => g => X.given(Ts.Mask(), Ts.Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y))), n, g, x => fa => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Ts.Code.flow(b, m), y => Ts.Code.flow(d, Ts.Mask.meet(x, y)), n, g2, y => fb => fd =>
            X.given(U32, Me.St, Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Me.Exp.eval(t, 0, vs, v), z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), d, k, i), s, run, z => p => r =>
              (%Equal.sym(Maybe<&2, U32>, Me.Exp.eval(t, 0, us, v), Some{z}, Ts.value(t, m, vs, us, v, z, ok, q, p)) :
                Same(n, Maybe.bind(&2, U32, Me.St, _, z => R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i)), s);
                C.ran(Same(n, R.Then(Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), d, k, i), s), Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v)), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
                  then(Ts.Mask.meet(x, y), n, d, k, i, Bool.pick(R.End(), U32.is_ne(z, 0), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v)), ws, u, s,
                    fork(U32.is_ne(z, 0), x, y, R.Run(a, k, i, vs, v), R.Run(b, k, i, vs, v), R.Run(a, k, i, us, v), R.Run(b, k, i, us, v), Me.St{ws, u}, h,
                      ha => same(a, k, i, m, x, vs, us, v, Me.St{ws, u}, fa, q, fv, fu, ha), hb => same(b, k, i, m, y, vs, us, v, Me.St{ws, u}, fb, q, fv, fu, hb)),
                    xs => q2 => fw => fx => same(d, k, i, Ts.Mask.meet(x, y), n, ws, xs, u, s, fd, q2, fw, fx, r2))))))),
        g => X.given(Ts.Mask(), Ts.Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y)), n,
          Ts.when.r(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g), x => fa => g2 =>
          X.given(Ts.Mask(), Ts.Mask(), Same(n, R.Run(Sh.Code.if{t, a, b, d}, k, i, us, v), s), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y), n, g2, y => fb => fd =>
            (+tt = Ts.when.l(Ts.Exp.total(t), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(a, m), x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.sets(b, x), y => Ts.Code.flow(d, y))), n, g);
              +q1 = Ts.move(x, m, vs, us, q, Ts.sets.thru(a, m, x, vs, fa), Ts.sets.thru(a, m, x, us, fa));
              skipped(t, a, b, d, k, i, y, n, vs, us, v, s, Ts.move(y, x, vs, us, q1, Ts.sets.thru(b, x, y, vs, fb), Ts.sets.thru(b, x, y, us, fb)), run,
                skips(t, a, b, d, k, i, m, x, y, vs, v, tt, fa, fb, fv), skips(t, a, b, d, k, i, m, x, y, us, v, tt, fa, fb, fu),
                ws => xs => e => f1 => f2 => r => same(d, k, i, y, n, ws, xs, v, s, fd, e, f1, f2, r))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +ok = Ts.when.l(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x)), n, f)
      X.given(Ts.Mask(), Ts.Mask(), Same(n, R.Run(Sh.Code.switch{e, cs, d}, k, i, us, v), s), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x), n, Ts.when.r(Ts.Exp.reads(e, m), Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(cs, m), x => Ts.Code.flow(d, x)), n, f), x => fc => fd =>
        X.given(U32, Me.St, Same(n, R.Run(Sh.Code.switch{e, cs, d}, k, i, us, v), s), Me.Exp.eval(e, 0, vs, v), z => R.Then(R.Run(cs, z, 0, vs, v), d, k, i), s, run, z => p => r =>
          R.switch(o => Same(n, o, s), e, cs, d, k, i, us, v, z, Ts.value(e, m, vs, us, v, z, ok, q, p),
            C.ran(Same(n, R.Then(R.Run(cs, z, 0, us, v), d, k, i), s), R.Run(cs, z, 0, vs, v), ws => ds => R.Run(d, k, i, ws, ds), s, r, ws => u => h => r2 =>
              then(x, n, d, k, i, R.Run(cs, z, 0, us, v), ws, u, s, same(cs, z, 0, m, x, vs, us, v, Me.St{ws, u}, fc, q, fv, fu, h), xs => q2 => fw => fx => same(d, k, i, x, n, ws, xs, u, s, fd, q2, fw, fx, r2))))))
    case Sh.Code.case{+a, +rest}:
      X.given(Ts.Mask(), Ts.Mask(), Same(n, R.Run(Sh.Code.case{a, rest}, k, i, us, v), s), Ts.Code.flow(a, m), +x => Maybe.bind(&2, Ts.Mask(), Ts.Mask(), Ts.Code.flow(rest, m), y => Some{Ts.Mask.meet(x, y)}), n, f, x => fa => g =>
        X.given(Ts.Mask(), Ts.Mask(), Same(n, R.Run(Sh.Code.case{a, rest}, k, i, us, v), s), Ts.Code.flow(rest, m), y => Some{Ts.Mask.meet(x, y)}, n, g, y => fb => e =>
          (%K.some.inj(Ts.Mask(), Ts.Mask.meet(x, y), n, e) : Same(_, R.Run(Sh.Code.case{a, rest}, k, i, us, v), s);
            fork(U32.is_eq(i, k), x, y, R.Run(a, k, i, vs, v), R.Run(rest, k, U32.inc(i), vs, v), R.Run(a, k, i, us, v), R.Run(rest, k, U32.inc(i), us, v), s, run,
              ha => same(a, k, i, m, x, vs, us, v, s, fa, q, fv, fu, ha), hb => same(rest, k, U32.inc(i), m, y, vs, us, v, s, fb, q, fv, fu, hb)))))

# A turn of a lane
# ----------------

def Trues(n: Nat) -> Ts.Mask():
  match n:
    case 0n:
      Nil{}
    case 1n+p:
      Con{True{}, Trues(p)}

# the registers of the machine, and all variables that the lane has more
def More() -> Nat:
  60n

def Kept() -> Ts.Mask():
  List.append(&2, Bool, Ts.Kept(), Trues(More()))

def Seen() -> Ts.Mask():
  List.append(&2, Bool, Ts.Seen(), Trues(More()))

def V(vs: Gt.Vars(), +i: U32, +x: U32) -> Data:
  {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}

def flow.head() -> {Ts.Code.flow(Ks.Turn.head(), Kept()) == Some{Seen()} : Ts.Masks()}:
  {==}

# the operation of a marked instruction
def Go() -> Sh.Code:
  G.Group.op(Ma.Op.go{})

def flow.go() -> {Ts.Code.flow(Go(), Seen()) == Some{Seen()} : Ts.Masks()}:
  {==}

def Last() -> Ts.Mask():
  Ts.Ends(Ts.Code.flow(Ts.No(), Seen()))

def flow.no() -> {Ts.Code.flow(Ts.No(), Seen()) == Some{Last()} : Ts.Masks()}:
  {==}

def kept.no() -> {Ts.Mask.meet(Kept(), Last()) == Kept() : Ts.Mask()}:
  {==}

def kept(+n: Ts.Mask(), +r: R.End(), +s: Me.St, e: {Ts.Mask.meet(Kept(), n) == Kept() : Ts.Mask()}, h: Same(n, r, s)) -> Same(Kept(), r, s):
  %e : Same(_, r, s)
  less(Ts.Mask.meet(Kept(), n), n, r, s, h, vs => Ts.meet.r(vs, Kept(), n), vs => Ts.meet.r(vs, Kept(), n))

# a variable that c does not set
def stays(+c: Sh.Code, +k: U32, +i: U32, +w: U32, +x: U32, +vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +ok: Ts.Yes(Ts.Code.keeps(c, w)), run: Gt.Runs(c, k, i, vs, v, ws, u), h: V(vs, w, x)) -> V(ws, w, x):
  Equal.trans(Maybe<&2, U32>, Me.At(U32, ws, w, 0), Me.At(U32, vs, w, 0), Some{x}, Ts.stays(c, k, i, w, vs, v, Me.St{ws, u}, ok, run), h)

# The number of the instruction, after the head
# ---------------------------------------------

def Head.one() -> Sh.Code:
  Ma.Let(Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.End())

def Head.mid() -> Sh.Code:
  Ma.Let(Ma.PA(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(1))}, Ma.Let(Ma.PB(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(2))}, Ma.Let(Ma.PD(), Sh.Exp.at{3, Ma.Add(Ma.V(Ma.Pc()), Ma.K(3))},
    Ma.Let(Ma.PE(), Ma.Shr(Ma.V(Ma.Code()), 12), Ma.Let(Ma.Next(), Ma.Add(Ma.V(Ma.Pc()), Ma.K(4)), Ma.Let(Ma.To(), Ma.V(Ma.Fp()), Ma.Let(Ma.Many.var(), Ma.K(0),
      Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 8), Ma.PA(), Ma.XL(), Ma.XHi(), Ma.Operand(Ma.Shr(Ma.V(Ma.Code()), 10), Ma.PB(), Ma.YL(), Ma.YHi(),
        Ma.Let(Ma.RL(), Ma.X(), Ma.Let(Ma.RH(), Ma.XH(), Ma.End())))))))))))

def Head.end() -> Sh.Code:
  Ma.Let(Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End())

def head.split() -> {Ks.Turn.head() == Ks.Seq(Head.one(), Ks.Seq(Head.mid(), Head.end())) : Sh.Code}:
  {==}

def head.is(+vs: Gt.Vars(), +v: Mm.Buffers) -> {R.Run(Ks.Turn.head(), 0, 0, vs, v) == R.Then(R.Run(Head.one(), 0, 0, vs, v), Ks.Seq(Head.mid(), Head.end()), 0, 0) : R.End()}:
  %Equal.sym(Sh.Code, Ks.Turn.head(), Ks.Seq(Head.one(), Ks.Seq(Head.mid(), Head.end())), head.split()) : {R.Run(_, 0, 0, vs, v) == R.Then(R.Run(Head.one(), 0, 0, vs, v), Ks.Seq(Head.mid(), Head.end()), 0, 0) : R.End()}
  Gt.seq(Head.one(), Ks.Seq(Head.mid(), Head.end()), 0, 0, vs, v, {==})

def some.of(+vs: Gt.Vars(), +i: U32, p: Sigma<&2, &2, U32, x => {Me.At(U32, vs, i, 0) == Some{x} : Maybe<&2, U32>}>) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0))):
  match p:
    case Tuple{+x, +e}:
      %Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, i, 0), Some{x}, e) : Ts.Yes(Maybe.is_some(&2, U32, _))
      {==}

def fits.some(+vs: Gt.Vars(), +i: U32, +full: Fits(vs), +h: Ts.Yes(Gt.Has(Gt.First(), i, 0))) -> Ts.Yes(Maybe.is_some(&2, U32, Me.At(U32, vs, i, 0))):
  some.of(vs, i, Ts.some(vs, i, 0, fits.has(vs, i, full, h)))

def end.code(+vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +c: V(vs, Ma.Code(), 189), run: Gt.Runs(Head.end(), 0, 0, vs, v, ws, u)) -> V(ws, Ma.Code(), 189):
  +ws2 = Me.With(U32, vs, Ma.Code(), 0, 189)
  +e = Equal.trans(R.End(), Some{Me.St{ws2, v}}, R.Run(Head.end(), 0, 0, vs, v), Some{Me.St{ws, u}},
    Equal.sym(R.End(), R.Run(Head.end(), 0, 0, vs, v), Some{Me.St{ws2, v}}, R.set(o => {o == Some{Me.St{ws2, v}} : R.End()}, Ma.Code(), Ma.And(Ma.V(Ma.Code()), Ma.K(255)), Ma.End(), 0, 0, vs, v, 189, R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(255), vs, v, 189, 255, 189, c, {==}, {==}), {==})), run)
  %K.some.inj(Me.St, Me.St{ws2, v}, Me.St{ws, u}, e) : V(Ts.St.vs(_), Ma.Code(), 189)
  Le.with.same(vs, Ma.Code(), 0, 189, (%Equal.sym(Maybe<&2, U32>, Me.At(U32, vs, Ma.Code(), 0), Some{189}, c) : Ts.Yes(Maybe.is_some(&2, U32, _)); {==}))

def mid.code(+vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +c: V(vs, Ma.Code(), 189), run: {R.Run(Ks.Seq(Head.mid(), Head.end()), 0, 0, vs, v) == Some{Me.St{ws, u}} : R.End()}) -> V(ws, Ma.Code(), 189):
  C.ran(V(ws, Ma.Code(), 189), R.Run(Head.mid(), 0, 0, vs, v), xs => ds => R.Run(Head.end(), 0, 0, xs, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Head.mid(), 0, 0, vs, v), Head.end(), 0, 0), R.Run(Ks.Seq(Head.mid(), Head.end()), 0, 0, vs, v), Some{Me.St{ws, u}},
      Equal.sym(R.End(), R.Run(Ks.Seq(Head.mid(), Head.end()), 0, 0, vs, v), R.Then(R.Run(Head.mid(), 0, 0, vs, v), Head.end(), 0, 0), Gt.seq(Head.mid(), Head.end(), 0, 0, vs, v, {==})), run),
    +xs => +y => +p => +q => end.code(xs, y, ws, u, stays(Head.mid(), 0, 0, Ma.Code(), 189, vs, v, xs, y, {==}, p, c), q))

def head.code(+vs: Gt.Vars(), +v: Mm.Buffers, +pc: U32, +ws: Gt.Vars(), +u: Mm.Buffers, +full: Fits(vs), +hp: V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}, run: Gt.Runs(Ks.Turn.head(), 0, 0, vs, v, ws, u)) -> V(ws, Ma.Code(), 189):
  +vs1 = Me.With(U32, vs, Ma.Code(), 0, 189)
  +rest = Ks.Seq(Head.mid(), Head.end())
  +one = R.set(o => {o == Some{Me.St{vs1, v}} : R.End()}, Ma.Code(), Sh.Exp.at{3, Ma.V(Ma.Pc())}, Ma.End(), 0, 0, vs, v, 189, R.at(3, Ma.V(Ma.Pc()), vs, v, pc, 189, hp, c), {==})
  mid.code(vs1, v, ws, u, Le.with.same(vs, Ma.Code(), 0, 189, fits.some(vs, Ma.Code(), full, {==})),
    Equal.trans(R.End(), R.Run(rest, 0, 0, vs1, v), R.Run(Ks.Turn.head(), 0, 0, vs, v), Some{Me.St{ws, u}},
      Equal.sym(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Run(rest, 0, 0, vs1, v), Equal.trans(R.End(), R.Run(Ks.Turn.head(), 0, 0, vs, v), R.Then(R.Run(Head.one(), 0, 0, vs, v), rest, 0, 0), R.Run(rest, 0, 0, vs1, v), head.is(vs, v),
        R.then(o => {o == R.Run(rest, 0, 0, vs1, v) : R.End()}, R.Run(Head.one(), 0, 0, vs, v), rest, 0, 0, vs1, v, one, {==}))), run))

# The turn in parts
# -----------------

def turn.is(+vs: Gt.Vars(), +v: Mm.Buffers) -> {R.Run(G.Group.turn(), 0, 0, vs, v) == R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0) : R.End()}:
  %Equal.sym(Sh.Code, G.Group.turn(), Ks.Seq(Ks.Turn.head(), Gt.Group.sw()), Gt.group.split()) : {R.Run(_, 0, 0, vs, v) == R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0) : R.End()}
  Gt.seq(Ks.Turn.head(), Gt.Group.sw(), 0, 0, vs, v, {==})

def number(+vs: Gt.Vars(), +v: Mm.Buffers, c: V(vs, Ma.Code(), 189)) -> R.Is(Ma.And(Ma.V(Ma.Code()), Ma.K(127)), vs, v, 61):
  R.bin(Sh.Bin.and{}, Ma.V(Ma.Code()), Ma.K(127), vs, v, 189, 127, 61, c, {==}, {==})

def go.is(+vs: Gt.Vars(), +v: Mm.Buffers) -> {R.Run(G.Group.cases(Ma.Ops.all()), 61, 0, vs, v) == R.Run(Go(), 61, 61, vs, v) : R.End()}:
  {==}

def sw.is(+vs: Gt.Vars(), +v: Mm.Buffers, +c: V(vs, Ma.Code(), 189)) -> {R.Run(Gt.Group.sw(), 0, 0, vs, v) == R.Then(R.Run(Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0) : R.End()}:
  R.switch(o => {o == R.Then(R.Run(Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0) : R.End()}, Ma.And(Ma.V(Ma.Code()), Ma.K(127)), G.Group.cases(Ma.Ops.all()), Gt.Group.tail(), 0, 0, vs, v, 61, number(vs, v, c),
    Equal.cong(R.End(), R.End(), o => R.Then(o, Gt.Group.tail(), 0, 0), R.Run(G.Group.cases(Ma.Ops.all()), 61, 0, vs, v), R.Run(Go(), 61, 61, vs, v), go.is(vs, v)))

def Asks() -> Sh.Exp:
  Ma.Join(Ma.V(G.Goes()), Ma.V(G.Again()))

def Looks() -> Sh.Code:
  G.Seq(G.When(Ma.V(G.Goes()), G.Jumps()), G.Top.late())

# no jump is left to do, so after the operation only the turn counts itself
def tail.is(+vs: Gt.Vars(), +v: Mm.Buffers, +c: V(vs, Ma.Code(), 189), +g: V(vs, G.Goes(), 0), +a: V(vs, G.Again(), 0)) -> {R.Run(Gt.Group.tail(), 0, 0, vs, v) == R.Run(Ts.No(), 0, 0, vs, v) : R.End()}:
  +td = Ma.Tested(Ks.Turn.tail())
  Equal.trans(R.End(), R.Run(Gt.Group.tail(), 0, 0, vs, v), R.Run(td, 0, 0, vs, v), R.Run(Ts.No(), 0, 0, vs, v),
    R.if.yes(q => {q == R.Run(td, 0, 0, vs, v) : R.End()}, Ma.K(1), G.When(Asks(), Looks()), Ma.End(), td, 0, 0, vs, v, 1, {==}, {==},
      R.then(q => {q == R.Run(td, 0, 0, vs, v) : R.End()}, R.Run(G.When(Asks(), Looks()), 0, 0, vs, v), td, 0, 0, vs, v, Gt.leave(Asks(), Looks(), 0, 0, vs, v, 0, R.bin(Sh.Bin.or{}, Ma.V(G.Goes()), Ma.V(G.Again()), vs, v, 0, 0, 0, g, a, {==}), {==}), {==})),
    Ts.tested.no(vs, v, 61, number(vs, v, c), {==}))

def last(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Seen()) == Ts.Only(us, Seen()) : Gt.Vars()}, +fv: Fits(vs), +fu: Fits(us), +c: V(vs, Ma.Code(), 189), +g: V(vs, G.Goes(), 0), +a: V(vs, G.Again(), 0),
  run: {R.Run(Gt.Group.tail(), 0, 0, vs, v) == Some{s} : R.End()}) -> Same(Kept(), R.Run(Gt.Group.tail(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, us, v), R.Run(Ts.No(), 0, 0, us, v), tail.is(us, v, Ts.value(Ma.V(Ma.Code()), Seen(), vs, us, v, 189, {==}, q, c), Ts.value(Ma.V(G.Goes()), Seen(), vs, us, v, 0, {==}, q, g), Ts.value(Ma.V(G.Again()), Seen(), vs, us, v, 0, {==}, q, a))) : Same(Kept(), _, s)
  kept(Last(), R.Run(Ts.No(), 0, 0, us, v), s, kept.no(), same(Ts.No(), 0, 0, Seen(), Last(), vs, us, v, s, flow.no(), q, fv, fu,
    Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, vs, v), R.Run(Gt.Group.tail(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, vs, v), R.Run(Ts.No(), 0, 0, vs, v), tail.is(vs, v, c, g, a)), run)))

def op(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +q: {Ts.Only(vs, Seen()) == Ts.Only(us, Seen()) : Gt.Vars()}, +fv: Fits(vs), +fu: Fits(us), +c: V(vs, Ma.Code(), 189), +g: V(vs, G.Goes(), 0), +a: V(vs, G.Again(), 0),
  run: {R.Run(Gt.Group.sw(), 0, 0, vs, v) == Some{s} : R.End()}) -> Same(Kept(), R.Run(Gt.Group.sw(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, us, v), R.Then(R.Run(Go(), 61, 61, us, v), Gt.Group.tail(), 0, 0), sw.is(us, v, Ts.value(Ma.V(Ma.Code()), Seen(), vs, us, v, 189, {==}, q, c))) : Same(Kept(), _, s)
  C.ran(Same(Kept(), R.Then(R.Run(Go(), 61, 61, us, v), Gt.Group.tail(), 0, 0), s), R.Run(Go(), 61, 61, vs, v), ws => ds => R.Run(Gt.Group.tail(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), R.Run(Gt.Group.sw(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, vs, v), R.Then(R.Run(Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), sw.is(vs, v, c)), run),
    +xs => +y => +h => +r => then(Seen(), Kept(), Gt.Group.tail(), 0, 0, R.Run(Go(), 61, 61, us, v), xs, y, s, same(Go(), 61, 61, Seen(), Seen(), vs, us, v, Me.St{xs, y}, flow.go(), q, fv, fu, h), +zs => +q2 => +fx => +fz =>
      last(xs, zs, y, s, q2, fx, fz, stays(Go(), 61, 61, Ma.Code(), 189, vs, v, xs, y, {==}, h, c), stays(Go(), 61, 61, G.Goes(), 0, vs, v, xs, y, {==}, h, g), stays(Go(), 61, 61, G.Again(), 0, vs, v, xs, y, {==}, h, a), r)))

# LEMMA: a turn at a marked instruction, when the turn before it left nothing to do, reads no variable of the machine but its registers. From others it ends with the same buffers and
# the same values in the registers and in the own variables of the lane
def turn(+vs: Gt.Vars(), +us: Gt.Vars(), +v: Mm.Buffers, +s: Me.St, +pc: U32, +q: {Ts.Only(vs, Kept()) == Ts.Only(us, Kept()) : Gt.Vars()}, +fv: Fits(vs), +fu: Fits(us), +hp: V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}, +g: V(vs, G.Goes(), 0), +a: V(vs, G.Again(), 0),
  run: {R.Run(G.Group.turn(), 0, 0, vs, v) == Some{s} : R.End()}) -> Same(Kept(), R.Run(G.Group.turn(), 0, 0, us, v), s):
  %Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, us, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Gt.Group.sw(), 0, 0), turn.is(us, v)) : Same(Kept(), _, s)
  C.ran(Same(Kept(), R.Then(R.Run(Ks.Turn.head(), 0, 0, us, v), Gt.Group.sw(), 0, 0), s), R.Run(Ks.Turn.head(), 0, 0, vs, v), ws => ds => R.Run(Gt.Group.sw(), 0, 0, ws, ds), s,
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, vs, v), Some{s}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), turn.is(vs, v)), run),
    +xs => +y => +h => +r => then(Seen(), Kept(), Gt.Group.sw(), 0, 0, R.Run(Ks.Turn.head(), 0, 0, us, v), xs, y, s, same(Ks.Turn.head(), 0, 0, Kept(), Seen(), vs, us, v, Me.St{xs, y}, flow.head(), q, fv, fu, h), +zs => +q2 => +fx => +fz =>
      op(xs, zs, y, s, q2, fx, fz, head.code(vs, v, pc, xs, y, fv, hp, c, h), stays(Ks.Turn.head(), 0, 0, G.Goes(), 0, vs, v, xs, y, {==}, h, g), stays(Ks.Turn.head(), 0, 0, G.Again(), 0, vs, v, xs, y, {==}, h, a), r)))

# LEMMA: such a turn leaves a variable alone that no part of it sets
def Leaves(+w: U32) -> Bool:
  Ts.Code.keeps(Ks.Turn.head(), w) && (Ts.Code.keeps(Go(), w) && Ts.Code.keeps(Ts.No(), w))

def op.stays(+vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +w: U32, +x: U32, +ok: Ts.Yes(Ts.Code.keeps(Go(), w) && Ts.Code.keeps(Ts.No(), w)), +c: V(vs, Ma.Code(), 189), +g: V(vs, G.Goes(), 0), +a: V(vs, G.Again(), 0), +h: V(vs, w, x), run: Gt.Runs(Gt.Group.sw(), 0, 0, vs, v, ws, u)) -> V(ws, w, x):
  C.ran(V(ws, w, x), R.Run(Go(), 61, 61, vs, v), us => ds => R.Run(Gt.Group.tail(), 0, 0, us, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), R.Run(Gt.Group.sw(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Gt.Group.sw(), 0, 0, vs, v), R.Then(R.Run(Go(), 61, 61, vs, v), Gt.Group.tail(), 0, 0), sw.is(vs, v, c)), run),
    +xs => +y => +p => +r => stays(Ts.No(), 0, 0, w, x, xs, y, ws, u, K.and.r(Ts.Code.keeps(Go(), w), Ts.Code.keeps(Ts.No(), w), ok),
      Equal.trans(R.End(), R.Run(Ts.No(), 0, 0, xs, y), R.Run(Gt.Group.tail(), 0, 0, xs, y), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(Gt.Group.tail(), 0, 0, xs, y), R.Run(Ts.No(), 0, 0, xs, y),
        tail.is(xs, y, stays(Go(), 61, 61, Ma.Code(), 189, vs, v, xs, y, {==}, p, c), stays(Go(), 61, 61, G.Goes(), 0, vs, v, xs, y, {==}, p, g), stays(Go(), 61, 61, G.Again(), 0, vs, v, xs, y, {==}, p, a))), r),
      stays(Go(), 61, 61, w, x, vs, v, xs, y, K.and.l(Ts.Code.keeps(Go(), w), Ts.Code.keeps(Ts.No(), w), ok), p, h)))

def turn.stays(+vs: Gt.Vars(), +v: Mm.Buffers, +ws: Gt.Vars(), +u: Mm.Buffers, +pc: U32, +w: U32, +x: U32, +ok: Ts.Yes(Leaves(w)), +fv: Fits(vs), +hp: V(vs, Ma.Pc(), pc), +c: {Me.Read(v, 3, pc) == Some{189} : Maybe<&2, U32>}, +g: V(vs, G.Goes(), 0), +a: V(vs, G.Again(), 0), +h: V(vs, w, x),
  run: Gt.Runs(G.Group.turn(), 0, 0, vs, v, ws, u)) -> V(ws, w, x):
  C.ran(V(ws, w, x), R.Run(Ks.Turn.head(), 0, 0, vs, v), us => ds => R.Run(Gt.Group.sw(), 0, 0, us, ds), Me.St{ws, u},
    Equal.trans(R.End(), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), R.Run(G.Group.turn(), 0, 0, vs, v), Some{Me.St{ws, u}}, Equal.sym(R.End(), R.Run(G.Group.turn(), 0, 0, vs, v), R.Then(R.Run(Ks.Turn.head(), 0, 0, vs, v), Gt.Group.sw(), 0, 0), turn.is(vs, v)), run),
    +xs => +y => +p => +r => op.stays(xs, y, ws, u, w, x, K.and.r(Ts.Code.keeps(Ks.Turn.head(), w), Ts.Code.keeps(Go(), w) && Ts.Code.keeps(Ts.No(), w), ok), head.code(vs, v, pc, xs, y, fv, hp, c, p), stays(Ks.Turn.head(), 0, 0, G.Goes(), 0, vs, v, xs, y, {==}, p, g), stays(Ks.Turn.head(), 0, 0, G.Again(), 0, vs, v, xs, y, {==}, p, a),
      stays(Ks.Turn.head(), 0, 0, w, x, vs, v, xs, y, K.and.l(Ts.Code.keeps(Ks.Turn.head(), w), Ts.Code.keeps(Go(), w) && Ts.Code.keeps(Ts.No(), w), ok), p, h), r))
