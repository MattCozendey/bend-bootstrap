import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/value.bend as Vl
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/spot.bend as Spo
import ../../Shader/proofs/ops.bend as O
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/exp.bend as X
import ./together.bend as T
import ./together_step.bend as St
import ./together_order.bend as Or

# What an expression touches
# ==========================
#
# As ../../Shader/proofs/exp.bend, and no step touches a word that is not in ts, when ts has all that Exp.touches of ./together.bend says.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# all of xs are in ts
def Subs(xs: T.Touches(), +ts: T.Touches()) -> Data:
  match xs:
    case Nil{}:
      Unit
    case Con{x, rest}:
      K.P2(St.In(x, ts), Subs(rest, ts))

def subs.l(xs: T.Touches(), -ys: T.Touches(), +ts: T.Touches(), h: Subs(T.Both(xs, ys), ts)) -> Subs(xs, ts):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, rest} Tuple{a, b}:
      (a, subs.l(rest, ys, ts, b))

def subs.r(xs: T.Touches(), -ys: T.Touches(), +ts: T.Touches(), h: Subs(T.Both(xs, ys), ts)) -> Subs(ys, ts):
  match xs h:
    case Nil{} h:
      h
    case Con{+x, rest} Tuple{_, b}:
      subs.r(rest, ys, ts, b)

# what comes after a value that is there
def subs.next(m: Maybe<&2, U32>, -f: U32 -> T.Touches(), -x: U32, +ts: T.Touches(), h: Subs(T.Next(m, f), ts), e: {m == Some{x} : Maybe<&2, U32>}) -> Subs(f(x), ts):
  %e : Subs(T.Next(_, f), ts)
  h

def goes.step(-k: Nat, -c: Ln.Code, -me: Mm.Self, -ts: T.Touches(), -t: Mm.Buffers, -l: Ln.Lane, -bs: Mm.Buffers, -m: Ln.Lane, -ds: Mm.Buffers, f: St.Fair(l, c, me, ts, bs),
  h: {Ln.Lane.step(l, c, bs) == Some{Ln.Stepped{Some{m}, ds}} : Maybe<&2, Ln.Stepped>}, g: Or.Goes(k, c, me, ts, t, m, ds)) -> Or.Goes(1n+k, c, me, ts, t, l, bs):
  (f, (%Equal.sym(Maybe<&2, Ln.Stepped>, Ln.Lane.step(l, c, bs), Some{Ln.Stepped{Some{m}, ds}}, h) : L.After(_, m => ds => Or.Goes(k, c, me, ts, t, m, ds), t); g))

# a pointer to a variable
def near.var(+l: Ln.Lane, +c: Ln.Code, +p: U32, +s: U32, +u: Sx.Ty, +w: Bool, +sh: Bool, +ts: T.Touches(), +bs: Mm.Buffers, h: Sp.Holds(l, c, p, Sp.Var(s, u))) -> St.Near(Ln.Lane.pointer(l, c, p), w, sh, ts, bs):
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Sp.Var(s, u)}, h) : St.Near(Maybe.bind(&2, Sx.Val, Ln.Pointer, _, v => Ln.Val.pointer(v)), w, sh, ts, bs)
  Unit{}

def read.some(b: Bool, -x: U32, h: Yes(b)) -> Yes(Maybe.is_some(&2, U32, Bool.pick(Maybe<&2, U32>, b, Some{x}, None{}))):
  match b:
    case True{}:
      {==}
    case False{}:
      h

# the word is there
def has(+a: U32, +bs: Mm.Buffers, +b: U32, +j: U32, +d: Mm.Buffer, +t: E.There(a, bs, b, j, d)) -> Yes(Maybe.is_some(&2, U32, Me.Read(bs, b, j))):
  %Equal.sym(Maybe<&2, Mm.Buffer>, Mm.Buffers.at(bs, b), Some{d}, E.there.at(a, bs, b, j, d, t)) : Yes(Maybe.is_some(&2, U32, Maybe.bind(&2, Mm.Buffer, U32, _, c => Me.Read.of(c, j))))
  read.some(Me.Has(d, j), U32{Mm.Buffer.word(d, j)}, K.and.i(U32.is_lt(j, 1073741824), U32.is_lt(j, Mm.Buffer.size(d)), E.there.low(a, bs, b, j, d, t), E.there.size(a, bs, b, j, d, t)))

def near.word(+l: Ln.Lane, +c: Ln.Code, +p: U32, +w: Bool, +b: U32, +j: U32, +ts: T.Touches(), +a: U32, +bs: Mm.Buffers, +d: Mm.Buffer, h: Sp.Holds(l, c, p, Sp.Spot(b, j)),
  +t: E.There(a, bs, b, j, d), +g: St.In(T.Touch{w, b, j}, ts)) -> St.Near(Ln.Lane.pointer(l, c, p), w, True{}, ts, bs):
  +low = E.there.low(a, bs, b, j, d, t)
  +e = Equal.sym(U32, Ln.U32.div4(Spo.Four(j)), j, Spo.back(j, low))
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Sp.Spot(b, j)}, h) : St.Near(Maybe.bind(&2, Sx.Val, Ln.Pointer, _, v => Ln.Val.pointer(v)), w, True{}, ts, bs)
  ((((%e : {Spo.Four(_) == Spo.Four(j) : U32}; {==}), {==}), ({==}, (%e : Yes(U32.is_lt(_, 1073741824)); low))),
    ((%e : St.In(T.Touch{w, b, _}, ts); g), (%e : Yes(Maybe.is_some(&2, U32, Me.Read(bs, b, _))); has(a, bs, b, j, d, t))))

def Touch(e: Sh.Exp, +w: X.Here) -> T.Touches():
  T.Exp.touches(e, F.Fix.lane(X.Here.f(w)), X.Here.vs(w), X.Here.m(w))

# As in exp.bend
# --------------

def Go(+ts: T.Touches(), +w: X.Here, r: Nat, vals: F.Vals(), code: List<&2, Sx.Ins>, left: Nat, bs: Mm.Buffers) -> Data:
  Or.Goes(r, X.C(w), F.Fix.me(X.Here.f(w)), ts, F.Fix.t(X.Here.f(w)), X.At(w, vals, code, left), bs)

# from the instructions code on, r steps are enough, when the temporaries ks have the values xs
def Next(+ts: T.Touches(), +w: X.Here, +code: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat) -> Type:
  @+vals: F.Vals() -> @+bs: Mm.Buffers -> @+left: Nat -> @+env: X.Env(w, ks, xs, vals, bs) -> @+le: L.Le(r, left) -> Go(ts, w, r, vals, code, left, bs)

# One instruction
# ---------------

def ins(+ts: T.Touches(), -w: X.Here, -i: Sx.Ins, -rest: List<&2, Sx.Ins>, -vals: F.Vals(), -n: U32, -v: Sx.Val, -bs: Mm.Buffers, -ds: Mm.Buffers, -r: Nat, left: Nat, le: L.Le(1n+r, left),
  fair: @+p: Nat -> St.Ins.fair(i, X.At(w, vals, rest, p), X.C(w), ts, bs),
  h: @+p: Nat -> Sp.Does(i, X.At(w, vals, rest, p), X.C(w), bs, X.At(w, Tr.Tree.set(Sx.Val, vals, n, v), rest, p), ds),
  g: @+p: Nat -> @+l: L.Le(r, p) -> Go(ts, w, r, Tr.Tree.set(Sx.Val, vals, n, v), rest, p, ds)) -> Go(ts, w, 1n+r, vals, Con{i, rest}, left, bs):
  match left:
    case 0n:
      Tp.clash(Go(ts, w, 1n+r, vals, Con{i, rest}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      goes.step(r, X.C(w), F.Fix.me(X.Here.f(w)), ts, F.Fix.t(X.Here.f(w)), X.At(w, vals, Con{i, rest}, 1n+p), bs, X.At(w, Tr.Tree.set(Sx.Val, vals, n, v), rest, p), ds, ({==}, fair(p)), h(p), g(p)(le))

def pure.go(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +o: Sx.Opc, +as: List<&2, U32>, +ns: List<&2, U32>,
  +ws: List<&2, Sx.Val>, +v: Sx.Val, +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), ks)), +g: {Vl.Val.apply(o, ws, ns, t, Ln.Code.exact(X.C(w))) == Some{v} : Maybe<&2, Sx.Val>},
  +vals: F.Vals(), +bs: Mm.Buffers, left: Nat, +env: X.Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left), +a: X.Args(as, ws, X.Here.f(w), vals), next: Next(ts, w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Go(ts, w, 1n+r, vals, Con{Sx.Ins.pure{n, t, o, as, ns}, rest}, left, bs):
  ins(ts, w, Sx.Ins.pure{n, t, o, as, ns}, rest, vals, n, v, bs, bs, r, left, le, p => Unit{},
    p => Sp.pure(n, t, o, as, ns, X.At(w, vals, rest, p), X.C(w), bs, ws, v, X.args(as, ws, w, vals, rest, p, a), g),
    p => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(bs)(p)(X.env.new(w, ks, xs, vals, bs, bs, n, v, env, ok, X.env.mem(w, ks, xs, vals, bs, env)))(l))

def pure(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +o: Sx.Opc, +as: List<&2, U32>, +ns: List<&2, U32>, +ws: List<&2, Sx.Val>,
  +v: Sx.Val, +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), ks)), a: @+vals: F.Vals() -> @h: F.Regs(X.Here.f(w), ks, xs, vals) -> X.Args(as, ws, X.Here.f(w), vals),
  +g: {Vl.Val.apply(o, ws, ns, t, Ln.Code.exact(X.C(w))) == Some{v} : Maybe<&2, Sx.Val>}, next: Next(ts, w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Next(ts, w, Con{Sx.Ins.pure{n, t, o, as, ns}, rest}, ks, xs, 1n+r):
  vals => bs => left => env => le => pure.go(ts, w, rest, ks, xs, r, n, t, o, as, ns, ws, v, ok, g, vals, bs, left, env, le,
    a(vals)(X.env.regs(w, ks, xs, vals, bs, env)), next)

# Temporaries
# -----------

# the second temporary is not used any more
def forget(+ts: T.Touches(), -w: X.Here, -rest: List<&2, Sx.Ins>, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -r: Nat, -i: U32, -j: U32, -x: Sx.Val, -y: Sx.Val, next: Next(ts, w, rest, Con{i, ks}, Con{x, xs}, r)) ->
  Next(ts, w, rest, Con{i, Con{j, ks}}, Con{x, Con{y, xs}}, r):
  vals => bs => left => env => le => next(vals)(bs)(left)(X.env.forget(w, ks, xs, vals, bs, i, j, x, y, env))(le)

def constant(+ts: T.Touches(), +w: X.Here, -rest: List<&2, Sx.Ins>, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -r: Nat, +x: U32, +ok: X.Yes(E.Const.ok(X.Here.f(w), x)),
  next: Next(ts, w, rest, Con{Sh.Ids.const(X.Ids(w), x), ks}, Con{Sp.Lit(x), xs}, r)) -> Next(ts, w, rest, ks, xs, r):
  vals => bs => left => env => le => next(vals)(bs)(left)(X.env.know(w, ks, xs, vals, bs, Sh.Ids.const(X.Ids(w), x), Sp.Lit(x),
    E.const(X.Here.f(w), vals, x, X.env.globals(w, ks, xs, vals, bs, env), ok), env))(le)

# Loads of variables
# ------------------

def load.go(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +i: U32, +s: U32, +u: Sx.Ty, +v: Sx.Val,
  +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), ks)), +vals: F.Vals(), +bs: Mm.Buffers, left: Nat, +env: X.Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left),
  +a: F.Has(X.Here.f(w), vals, i, Sp.Var(s, u)), +g: {Tr.Tree.get(Sx.Val, X.Here.vt(w), s) == Some{v} : Maybe<&2, Sx.Val>}, next: Next(ts, w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Go(ts, w, 1n+r, vals, Con{Sx.Ins.load{n, t, i, False{}}, rest}, left, bs):
  ins(ts, w, Sx.Ins.load{n, t, i, False{}}, rest, vals, n, v, bs, bs, r, left, le, p => near.var(X.At(w, vals, rest, p), X.C(w), i, s, u, False{}, False{}, ts, bs, a),
    p => Sp.load.var(n, t, i, s, u, v, X.At(w, vals, rest, p), X.C(w), bs, a, g),
    p => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(bs)(p)(X.env.new(w, ks, xs, vals, bs, bs, n, v, env, ok, X.env.mem(w, ks, xs, vals, bs, env)))(l))

def var.home(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +x: U32, +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), ks)), +vals: F.Vals(),
  +bs: Mm.Buffers, left: Nat, +env: X.Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left), h: E.Home(X.Here.f(w), vals, X.Here.vt(w), i, x), next: Next(ts, w, rest, Con{n, ks}, Con{Sp.Lit(x), xs}, r)) ->
  Go(ts, w, 1n+r, vals, Con{Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(X.Ids(w), i), False{}}, rest}, left, bs):
  match h:
    case (+s, (a, g)):
      load.go(ts, w, rest, ks, xs, r, n, Tt.Ty.word(), Sh.Ids.var(X.Ids(w), i), s, Tt.Ty.word(), Sp.Lit(x), ok, vals, bs, left, env, le, a, g, next)

def var(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +x: U32, +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), ks)),
  +h: {Me.At(U32, X.Here.vs(w), i, 0) == Some{x} : Maybe<&2, U32>}, next: Next(ts, w, rest, Con{n, ks}, Con{Sp.Lit(x), xs}, r)) ->
  Next(ts, w, Con{Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(X.Ids(w), i), False{}}, rest}, ks, xs, 1n+r):
  vals => bs => left => env => le => var.home(ts, w, rest, ks, xs, r, n, i, x, ok, vals, bs, left, env, le,
    E.var(X.Here.f(w), vals, X.Here.vs(w), X.Here.vt(w), i, x, X.env.globals(w, ks, xs, vals, bs, env), X.seen.slots(X.Here.f(w), X.Here.vs(w), X.Here.vt(w), X.env.seen(w, ks, xs, vals, bs, env)), h), next)

def input(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), ks)),
  next: Next(ts, w, rest, Con{n, ks}, Con{X.Input(w), xs}, r)) -> Next(ts, w, Con{Sx.Ins.load{n, Tt.Ty.three(), 12, False{}}, rest}, ks, xs, 1n+r):
  vals => bs => left => env => le => load.go(ts, w, rest, ks, xs, r, n, Tt.Ty.three(), 12, 12, Tt.Ty.three(), X.Input(w), ok, vals, bs, left, env, le,
    X.input.has(X.Here.f(w), vals, X.env.globals(w, ks, xs, vals, bs, env)), X.seen.lane(X.Here.f(w), X.Here.vs(w), X.Here.vt(w), X.env.seen(w, ks, xs, vals, bs, env)), next)

# Loads of buffers
# ----------------

def word.go(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +p: U32, +b: U32, +j: U32, +d: Mm.Buffer, +vals: F.Vals(), +bs: Mm.Buffers, left: Nat,
  +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), Con{p, ks})), +env: X.Env(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs), le: L.Le(1n+r, left), +t: E.There(F.Fix.a(X.Here.f(w)), bs, b, j, d),
  +g: St.In(T.Touch{False{}, b, j}, ts), next: Next(ts, w, rest, Con{n, Con{p, ks}}, Con{Sx.Val.w32{Mm.Buffer.word(d, j)}, Con{Sp.Spot(b, j), xs}}, r)) ->
  Go(ts, w, 1n+r, vals, Con{Sx.Ins.load{n, Tt.Ty.word(), p, True{}}, rest}, left, bs):
  +a = F.Fix.a(X.Here.f(w))
  +ds = Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, j, F.Fix.me(X.Here.f(w))))
  +v = Sp.Lit(U32{Mm.Buffer.word(d, j)})
  ins(ts, w, Sx.Ins.load{n, Tt.Ty.word(), p, True{}}, rest, vals, n, v, bs, ds, r, left, le, q => near.word(X.At(w, vals, rest, q), X.C(w), p, False{}, b, j, ts, a, bs, d, X.top(X.Here.f(w), p, ks, Sp.Spot(b, j), xs, vals, X.env.regs(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs, env)), t, g),
    q => Sp.load.word(n, Tt.Ty.word(), p, b, j, d, X.At(w, vals, rest, q), X.C(w), bs, a, F.Fix.n(X.Here.f(w)), F.Fix.k(X.Here.f(w)), {==},
      X.top(X.Here.f(w), p, ks, Sp.Spot(b, j), xs, vals, X.env.regs(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs, env)), E.there.at(a, bs, b, j, d, t), E.there.own(a, bs, b, j, d, t),
      E.there.size(a, bs, b, j, d, t), E.there.low(a, bs, b, j, d, t)),
    q => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(ds)(q)(X.env.new(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs, ds, n, v, env, ok,
      E.mem.read(a, F.Fix.n(X.Here.f(w)), F.Fix.k(X.Here.f(w)), bs, X.Here.m(w), b, j, d, X.env.mem(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs, env), t)))(l))

# the pointer to the word j
def place(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +b: U32, +j: U32, +vals: F.Vals(), +bs: Mm.Buffers, left: Nat,
  +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), ks)), +okb: X.Yes(E.Buf.ok(4n, 0, b)), +okz: X.Yes(E.Const.ok(X.Here.f(w), 0)), +env: X.Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left),
  +a: F.Has(X.Here.f(w), vals, i, Sp.Lit(j)), +low: X.Yes(U32.is_lt(j, 1073741824)),
  next: @+q: Nat -> @+e: X.Env(w, Con{n, ks}, Con{Sp.Spot(b, j), xs}, Tr.Tree.set(Sx.Val, vals, n, Sp.Spot(b, j)), bs) -> @+l: L.Le(r, q) ->
    Go(ts, w, r, Tr.Tree.set(Sx.Val, vals, n, Sp.Spot(b, j)), rest, q, bs)) -> Go(ts, w, 1n+r, vals, Con{Tt.Place.ins(b, i, X.Ids(w), n), rest}, left, bs):
  +g = X.env.globals(w, ks, xs, vals, bs, env)
  ins(ts, w, Tt.Place.ins(b, i, X.Ids(w), n), rest, vals, n, Sp.Spot(b, j), bs, bs, r, left, le, q => Unit{},
    q => Sp.place(n, Tt.Ty.to_word(), U32.add(14, b), Sh.Ids.const(X.Ids(w), 0), i, b, j, X.At(w, vals, rest, q), X.C(w), bs, E.buf(X.Here.f(w), vals, b, g, okb), E.const(X.Here.f(w), vals, 0, g, okz), a, low),
    q => l => next(q)(X.env.new(w, ks, xs, vals, bs, bs, n, Sp.Spot(b, j), env, ok, X.env.mem(w, ks, xs, vals, bs, env)))(l))

def at.go(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +b: U32, +j: U32, +x: U32, +vals: F.Vals(), +bs: Mm.Buffers, left: Nat,
  +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), Con{i, ks})), +ok2: X.Yes(F.New(U32.inc(n), F.Fix.n0(X.Here.f(w)), Con{n, Con{i, ks}})), +okb: X.Yes(E.Buf.ok(4n, 0, b)),
  +okz: X.Yes(E.Const.ok(X.Here.f(w), 0)), +env: X.Env(w, Con{i, ks}, Con{Sp.Lit(j), xs}, vals, bs), le: L.Le(2n+r, left), rd: E.Reads(F.Fix.a(X.Here.f(w)), bs, b, j, x),
  +g: St.In(T.Touch{False{}, b, j}, ts), next: Next(ts, w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(x), xs}, r)) ->
  Go(ts, w, 2n+r, vals, Con{Tt.Place.ins(b, i, X.Ids(w), n), Con{Sx.Ins.load{U32.inc(n), Tt.Ty.word(), n, True{}}, rest}}, left, bs):
  match rd:
    case (+d, (+t, v)):
      place(ts, w, Con{Sx.Ins.load{U32.inc(n), Tt.Ty.word(), n, True{}}, rest}, Con{i, ks}, Con{Sp.Lit(j), xs}, 1n+r, n, i, b, j, vals, bs, left, ok, okb, okz, env, le,
        X.top(X.Here.f(w), i, ks, Sp.Lit(j), xs, vals, X.env.regs(w, Con{i, ks}, Con{Sp.Lit(j), xs}, vals, bs, env)), E.there.low(F.Fix.a(X.Here.f(w)), bs, b, j, d, t),
        q => e => l => word.go(ts, w, rest, Con{i, ks}, Con{Sp.Lit(j), xs}, r, U32.inc(n), n, b, j, d, Tr.Tree.set(Sx.Val, vals, n, Sp.Spot(b, j)), bs, q, ok2, e, l, t, g,
          forget(ts, w, rest, Con{i, ks}, Con{Sp.Lit(j), xs}, r, U32.inc(n), n, Sx.Val.w32{Mm.Buffer.word(d, j)}, Sp.Spot(b, j),
            forget(ts, w, rest, ks, xs, r, U32.inc(n), i, Sx.Val.w32{Mm.Buffer.word(d, j)}, Sp.Lit(j),
              (%Equal.sym(U32, U32{Mm.Buffer.word(d, j)}, x, v) : Next(ts, w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(_), xs}, r); next)))))

def at(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +b: U32, +j: U32, +x: U32,
  +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), Con{i, ks})), +ok2: X.Yes(F.New(U32.inc(n), F.Fix.n0(X.Here.f(w)), Con{n, Con{i, ks}})), +okb: X.Yes(E.Buf.ok(4n, 0, b)),
  +okz: X.Yes(E.Const.ok(X.Here.f(w), 0)), +h: {Me.Read(X.Here.m(w), b, j) == Some{x} : Maybe<&2, U32>}, +g: St.In(T.Touch{False{}, b, j}, ts), next: Next(ts, w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(x), xs}, r)) ->
  Next(ts, w, Con{Tt.Place.ins(b, i, X.Ids(w), n), Con{Sx.Ins.load{U32.inc(n), Tt.Ty.word(), n, True{}}, rest}}, Con{i, ks}, Con{Sp.Lit(j), xs}, 2n+r):
  vals => bs => left => env => le => at.go(ts, w, rest, ks, xs, r, n, i, b, j, x, vals, bs, left, ok, ok2, okb, okz, env, le,
    E.reads(F.Fix.a(X.Here.f(w)), bs, X.Here.m(w), b, j, x, X.env.mem(w, Con{i, ks}, Con{Sp.Lit(j), xs}, vals, bs, env), h), g, next)

# Operations
# ----------

def bin(+ts: T.Touches(), t: Bool, +o: Sh.Bin, +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +j: U32, +x: U32, +y: U32, +z: U32,
  +e: {Sh.Bin.is_test(o) == t : Bool}, +ok: X.Yes(X.Bin.ok(t, X.Here.f(w), n, Con{j, Con{i, ks}})), +h: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>},
  next: Next(ts, w, rest, Con{Tt.Bin.id(t, n), ks}, Con{Sp.Lit(z), xs}, r)) ->
  Next(ts, w, Tt.Bin.ins(t, Tt.Bin.opc(o), i, j, X.Ids(w), n, rest), Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, X.Bin.cost(t, r)):
  match t:
    case False{}:
      pure(ts, w, rest, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, r, n, Tt.Ty.word(), Tt.Bin.opc(o), [i, j], Nil{}, [Sp.Lit(x), Sp.Lit(y)], Sp.Lit(z), ok,
        vals => g => X.two(X.Here.f(w), vals, i, j, Sp.Lit(x), Sp.Lit(y), ks, xs, g),
        Equal.trans(Maybe<&2, Sx.Val>, Vl.Val.apply(Tt.Bin.opc(o), [Sp.Lit(x), Sp.Lit(y)], Nil{}, Tt.Ty.word(), Ln.Code.exact(X.C(w))), O.Gives(Sh.Bin.is_test(o), o, x, y), Some{Sp.Lit(z)},
          O.bin(o, x, y, Tt.Ty.word(), Ln.Code.exact(X.C(w))),
          (%Equal.sym(Bool, Sh.Bin.is_test(o), False{}, e) : {O.Gives(_, o, x, y) == Some{Sp.Lit(z)} : Maybe<&2, Sx.Val>};
            Equal.cong(Maybe<&2, U32>, Maybe<&2, Sx.Val>, m => O.Lits(m), Me.Bin.eval(o, x, y), Some{z}, h))),
        forget(ts, w, rest, Con{i, ks}, Con{Sp.Lit(x), xs}, r, n, j, Sp.Lit(z), Sp.Lit(y), forget(ts, w, rest, ks, xs, r, n, i, Sp.Lit(z), Sp.Lit(x), next)))
    case True{}:
      +f = X.Here.f(w)
      +a1 = F.New(n, F.Fix.n0(f), Con{j, Con{i, ks}})
      +a2 = F.New(U32.inc(n), F.Fix.n0(f), Con{n, Con{j, Con{i, ks}}})
      +a3 = E.Const.ok(f, 1)
      +a4 = E.Const.ok(f, 0)
      +k2 = Al.and.r(a1, a2 && (a3 && a4), ok)
      +k3 = Al.and.r(a2, a3 && a4, k2)
      +b = O.Test(o, x, y)
      pure(ts, w, Con{Tt.Pure(U32.inc(n), Tt.Ty.word(), Sx.Opc.Select{}, [n, Sh.Ids.const(X.Ids(w), 1), Sh.Ids.const(X.Ids(w), 0)]), rest}, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, 1n+r, n,
        Tt.Ty.bool(), Tt.Bin.opc(o), [i, j], Nil{}, [Sp.Lit(x), Sp.Lit(y)], Sx.Val.bool{b}, Al.and.l(a1, a2 && (a3 && a4), ok),
        vals => g => X.two(f, vals, i, j, Sp.Lit(x), Sp.Lit(y), ks, xs, g),
        Equal.trans(Maybe<&2, Sx.Val>, Vl.Val.apply(Tt.Bin.opc(o), [Sp.Lit(x), Sp.Lit(y)], Nil{}, Tt.Ty.bool(), Ln.Code.exact(X.C(w))), O.Gives(Sh.Bin.is_test(o), o, x, y), Some{Sx.Val.bool{b}},
          O.bin(o, x, y, Tt.Ty.bool(), Ln.Code.exact(X.C(w))), (%Equal.sym(Bool, Sh.Bin.is_test(o), True{}, e) : {O.Gives(_, o, x, y) == Some{Sx.Val.bool{b}} : Maybe<&2, Sx.Val>}; {==})),
        pure(ts, w, rest, Con{n, Con{j, Con{i, ks}}}, Con{Sx.Val.bool{b}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}}, r, U32.inc(n), Tt.Ty.word(), Sx.Opc.Select{},
          [n, Sh.Ids.const(X.Ids(w), 1), Sh.Ids.const(X.Ids(w), 0)], Nil{}, [Sx.Val.bool{b}, Sp.Lit(1), Sp.Lit(0)], Sp.Lit(Me.Bit(b)), Al.and.l(a2, a3 && a4, k2),
          vals => g => X.bit.args(f, vals, n, Sx.Val.bool{b}, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, g, Al.and.l(a3, a4, k3), Al.and.r(a3, a4, k3)),
          O.select(b, 1, 0, Tt.Ty.word(), Ln.Code.exact(X.C(w))),
          forget(ts, w, rest, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, r, U32.inc(n), n, Sp.Lit(Me.Bit(b)), Sx.Val.bool{b},
            forget(ts, w, rest, Con{i, ks}, Con{Sp.Lit(x), xs}, r, U32.inc(n), j, Sp.Lit(Me.Bit(b)), Sp.Lit(y),
              forget(ts, w, rest, ks, xs, r, U32.inc(n), i, Sp.Lit(Me.Bit(b)), Sp.Lit(x),
                (%Tp.some.inj(U32, z, Me.Bit(b), Equal.trans(Maybe<&2, U32>, Some{z}, Me.Bin.eval(o, x, y), Some{Me.Bit(b)}, Equal.sym(Maybe<&2, U32>, Me.Bin.eval(o, x, y), Some{z}, h),
                  O.test(o, x, y, e))) : Next(ts, w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(_), xs}, r); next))))))

# whether x is not 0, as a bool
def test(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +x: U32, +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), Con{i, ks})),
  +okz: X.Yes(E.Const.ok(X.Here.f(w), 0)), next: Next(ts, w, rest, Con{n, ks}, Con{Sx.Val.bool{U32.is_ne(x, 0)}, xs}, r)) ->
  Next(ts, w, Con{Tt.Test.ins(i, X.Ids(w), n), rest}, Con{i, ks}, Con{Sp.Lit(x), xs}, 1n+r):
  pure(ts, w, rest, Con{i, ks}, Con{Sp.Lit(x), xs}, r, n, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [i, Sh.Ids.const(X.Ids(w), 0)], Nil{}, [Sp.Lit(x), Sp.Lit(0)], Sx.Val.bool{U32.is_ne(x, 0)}, ok,
    vals => g => X.test.args(X.Here.f(w), vals, i, Sp.Lit(x), ks, xs, g, okz), O.not_zero(x, Tt.Ty.bool(), Ln.Code.exact(X.C(w))),
    forget(ts, w, rest, ks, xs, r, n, i, Sx.Val.bool{U32.is_ne(x, 0)}, Sp.Lit(x), next))

def choose(+ts: T.Touches(), +w: X.Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: U32, +i: U32, +j: U32, +b: Bool, +x: U32, +y: U32,
  +ok: X.Yes(F.New(n, F.Fix.n0(X.Here.f(w)), Con{j, Con{i, Con{t, ks}}})), next: Next(ts, w, rest, Con{n, ks}, Con{Sp.Lit(Bool.pick(U32, b, x, y)), xs}, r)) ->
  Next(ts, w, Con{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.Select{}, [t, i, j]), rest}, Con{j, Con{i, Con{t, ks}}}, Con{Sp.Lit(y), Con{Sp.Lit(x), Con{Sx.Val.bool{b}, xs}}}, 1n+r):
  +v = Sp.Lit(Bool.pick(U32, b, x, y))
  pure(ts, w, rest, Con{j, Con{i, Con{t, ks}}}, Con{Sp.Lit(y), Con{Sp.Lit(x), Con{Sx.Val.bool{b}, xs}}}, r, n, Tt.Ty.word(), Sx.Opc.Select{}, [t, i, j], Nil{},
    [Sx.Val.bool{b}, Sp.Lit(x), Sp.Lit(y)], v, ok, vals => g => X.three(X.Here.f(w), vals, t, i, j, Sx.Val.bool{b}, Sp.Lit(x), Sp.Lit(y), ks, xs, g),
    O.select(b, x, y, Tt.Ty.word(), Ln.Code.exact(X.C(w))),
    forget(ts, w, rest, Con{i, Con{t, ks}}, Con{Sp.Lit(x), Con{Sx.Val.bool{b}, xs}}, r, n, j, v, Sp.Lit(y),
      forget(ts, w, rest, Con{t, ks}, Con{Sx.Val.bool{b}, xs}, r, n, i, v, Sp.Lit(x), forget(ts, w, rest, ks, xs, r, n, t, v, Sx.Val.bool{b}, next))))

# Expressions
# -----------

# LAW: the instructions of an expression give its value, in as many steps as its cost
def exp(+ts: T.Touches(), e: Sh.Exp, +w: X.Here, +rest: List<&2, Sx.Ins>, +n: U32, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +x: U32, +ok: X.Yes(X.Exp.ok(e, X.Here.f(w), n, ks)),
  h: {X.Eval(e, w) == Some{x} : Maybe<&2, U32>}, +tc: Subs(Touch(e, w), ts),
  next: Next(ts, w, rest, Con{Tt.Exp.id(e, X.Ids(w), n), ks}, Con{Sp.Lit(x), xs}, r)) -> Next(ts, w, Tt.Exp.ins(e, X.Ids(w), n, rest), ks, xs, X.Exp.cost(e, r)):
  match e:
    case Sh.Exp.k{+k}:
      constant(ts, w, rest, ks, xs, r, k, ok, (%Equal.sym(U32, k, x, Tp.some.inj(U32, k, x, h)) : Next(ts, w, rest, Con{Sh.Ids.const(X.Ids(w), k), ks}, Con{Sp.Lit(_), xs}, r); next))
    case Sh.Exp.var{+i}:
      var(ts, w, rest, ks, xs, r, n, i, x, ok, h, next)
    case Sh.Exp.at{+b, +i}:
      +f = X.Here.f(w)
      +j = Tt.Exp.next(i, n)
      +a = Tt.Exp.id(i, X.Ids(w), n)
      +c1 = X.Exp.ok(i, f, n, ks)
      +c2 = F.New(j, F.Fix.n0(f), Con{a, ks})
      +c3 = F.New(U32.inc(j), F.Fix.n0(f), Con{j, Con{a, ks}})
      +c4 = E.Buf.ok(4n, 0, b)
      +c5 = E.Const.ok(f, 0)
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && c5)), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && c5), k2)
      +k4 = Al.and.r(c3, c4 && c5, k3)
      X.given(U32, U32, Next(ts, w, Tt.Exp.ins(Sh.Exp.at{b, i}, X.Ids(w), n, rest), ks, xs, X.Exp.cost(i, 2n+r)), X.Eval(i, w), v => Me.Read(X.Here.m(w), b, v), x, h,
        v => p => q => exp(ts, i, w, Con{Tt.Place.ins(b, a, X.Ids(w), j), Con{Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}, rest}}, n, ks, xs, 2n+r, v,
          Al.and.l(c1, c2 && (c3 && (c4 && c5)), ok), p, subs.l(Touch(i, w), T.Next(X.Eval(i, w), j => [T.Touch{False{}, b, j}]), ts, tc),
          at(ts, w, rest, ks, xs, r, j, a, b, v, x, Al.and.l(c2, c3 && (c4 && c5), k2), Al.and.l(c3, c4 && c5, k3), Al.and.l(c4, c5, k4), Al.and.r(c4, c5, k4), q,
            K.p2.fst(St.In(T.Touch{False{}, b, v}, ts), Unit, subs.next(X.Eval(i, w), j => [T.Touch{False{}, b, j}], v, ts, subs.r(Touch(i, w), T.Next(X.Eval(i, w), j => [T.Touch{False{}, b, j}]), ts, tc), p)), next)))
    case Sh.Exp.op{+o, +y, +z}:
      +f = X.Here.f(w)
      +j = Tt.Exp.next(y, n)
      +a = Tt.Exp.id(y, X.Ids(w), n)
      +d = Tt.Exp.id(z, X.Ids(w), j)
      +u = Tt.Exp.next(z, j)
      +t = Sh.Bin.is_test(o)
      +c1 = X.Exp.ok(y, f, n, ks)
      +c2 = X.Exp.ok(z, f, j, Con{a, ks})
      +c3 = X.Bin.ok(t, f, u, Con{d, Con{a, ks}})
      +k2 = Al.and.r(c1, c2 && c3, ok)
      X.given(U32, U32, Next(ts, w, Tt.Exp.ins(Sh.Exp.op{o, y, z}, X.Ids(w), n, rest), ks, xs, X.Exp.cost(Sh.Exp.op{o, y, z}, r)), X.Eval(y, w),
        +v => Maybe.bind(&2, U32, U32, X.Eval(z, w), g => Me.Bin.eval(o, v, g)), x, h,
        v => p => q => X.given(U32, U32, Next(ts, w, Tt.Exp.ins(Sh.Exp.op{o, y, z}, X.Ids(w), n, rest), ks, xs, X.Exp.cost(Sh.Exp.op{o, y, z}, r)), X.Eval(z, w), g => Me.Bin.eval(o, v, g), x, q,
          g => p2 => q2 => exp(ts, y, w, Tt.Exp.ins(z, X.Ids(w), j, Tt.Bin.ins(t, Tt.Bin.opc(o), a, d, X.Ids(w), u, rest)), n, ks, xs, X.Exp.cost(z, X.Bin.cost(t, r)), v, Al.and.l(c1, c2 && c3, ok), p, subs.l(Touch(y, w), Touch(z, w), ts, tc),
            exp(ts, z, w, Tt.Bin.ins(t, Tt.Bin.opc(o), a, d, X.Ids(w), u, rest), j, Con{a, ks}, Con{Sp.Lit(v), xs}, X.Bin.cost(t, r), g, Al.and.l(c2, c3, k2), p2, subs.r(Touch(y, w), Touch(z, w), ts, tc),
              bin(ts, t, o, w, rest, ks, xs, r, u, a, d, v, g, x, {==}, Al.and.r(c2, c3, k2), q2, next)))))
    case Sh.Exp.ones{+y}:
      +f = X.Here.f(w)
      +a = Tt.Exp.id(y, X.Ids(w), n)
      +j = Tt.Exp.next(y, n)
      +c1 = X.Exp.ok(y, f, n, ks)
      +c2 = F.New(j, F.Fix.n0(f), Con{a, ks})
      X.given(U32, U32, Next(ts, w, Tt.Exp.ins(Sh.Exp.ones{y}, X.Ids(w), n, rest), ks, xs, X.Exp.cost(y, 1n+r)), X.Eval(y, w), v => Some{Me.Ones(v)}, x, h,
        v => p => q => exp(ts, y, w, Con{Tt.Pure(j, Tt.Ty.word(), Sx.Opc.BitCount{}, [a]), rest}, n, ks, xs, 1n+r, v, Al.and.l(c1, c2, ok), p, tc,
          pure(ts, w, rest, Con{a, ks}, Con{Sp.Lit(v), xs}, r, j, Tt.Ty.word(), Sx.Opc.BitCount{}, [a], Nil{}, [Sp.Lit(v)], Sp.Lit(Me.Ones(v)), Al.and.r(c1, c2, ok),
            vals => g => X.one(f, vals, a, Sp.Lit(v), ks, xs, g), O.ones(v, Tt.Ty.word(), Ln.Code.exact(X.C(w))),
            forget(ts, w, rest, ks, xs, r, j, a, Sp.Lit(Me.Ones(v)), Sp.Lit(v),
              (%Equal.sym(U32, Me.Ones(v), x, Tp.some.inj(U32, Me.Ones(v), x, q)) : Next(ts, w, rest, Con{j, ks}, Con{Sp.Lit(_), xs}, r); next)))))
    case Sh.Exp.pick{+c, +y, +z}:
      +f = X.Here.f(w)
      +i = Tt.Exp.id(c, X.Ids(w), n)
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(y, U32.inc(t))
      +a = Tt.Exp.id(y, X.Ids(w), U32.inc(t))
      +d = Tt.Exp.id(z, X.Ids(w), j)
      +u = Tt.Exp.next(z, j)
      +c1 = X.Exp.ok(c, f, n, ks)
      +c2 = F.New(t, F.Fix.n0(f), Con{i, ks})
      +c3 = E.Const.ok(f, 0)
      +c4 = X.Exp.ok(y, f, U32.inc(t), Con{t, ks})
      +c5 = X.Exp.ok(z, f, j, Con{a, Con{t, ks}})
      +c6 = F.New(u, F.Fix.n0(f), Con{d, Con{a, Con{t, ks}}})
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = Al.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = Al.and.r(c4, c5 && c6, k4)
      X.given(U32, U32, Next(ts, w, Tt.Exp.ins(Sh.Exp.pick{c, y, z}, X.Ids(w), n, rest), ks, xs, X.Exp.cost(Sh.Exp.pick{c, y, z}, r)), X.Eval(c, w),
        +v => Maybe.bind(&2, U32, U32, X.Eval(y, w), +g => Maybe.bind(&2, U32, U32, X.Eval(z, w), s => Some{Me.Pick(v, g, s)})), x, h,
        v => p => q => X.given(U32, U32, Next(ts, w, Tt.Exp.ins(Sh.Exp.pick{c, y, z}, X.Ids(w), n, rest), ks, xs, X.Exp.cost(Sh.Exp.pick{c, y, z}, r)), X.Eval(y, w),
          +g => Maybe.bind(&2, U32, U32, X.Eval(z, w), s => Some{Me.Pick(v, g, s)}), x, q,
          g => p2 => q2 => X.given(U32, U32, Next(ts, w, Tt.Exp.ins(Sh.Exp.pick{c, y, z}, X.Ids(w), n, rest), ks, xs, X.Exp.cost(Sh.Exp.pick{c, y, z}, r)), X.Eval(z, w), s => Some{Me.Pick(v, g, s)}, x, q2,
            s => p3 => q3 => exp(ts, c, w, Con{Tt.Test.ins(i, X.Ids(w), t), Tt.Exp.ins(y, X.Ids(w), U32.inc(t), Tt.Exp.ins(z, X.Ids(w), j,
                Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}))}, n, ks, xs, 1n+X.Exp.cost(y, X.Exp.cost(z, 1n+r)), v, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p, subs.l(Touch(c, w), T.Both(Touch(y, w), Touch(z, w)), ts, tc),
              test(ts, w, Tt.Exp.ins(y, X.Ids(w), U32.inc(t), Tt.Exp.ins(z, X.Ids(w), j, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest})), ks, xs, X.Exp.cost(y, X.Exp.cost(z, 1n+r)), t, i, v,
                Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2), Al.and.l(c3, c4 && (c5 && c6), k3),
                exp(ts, y, w, Tt.Exp.ins(z, X.Ids(w), j, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}), U32.inc(t), Con{t, ks}, Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs},
                  X.Exp.cost(z, 1n+r), g, Al.and.l(c4, c5 && c6, k4), p2, subs.l(Touch(y, w), Touch(z, w), ts, subs.r(Touch(c, w), T.Both(Touch(y, w), Touch(z, w)), ts, tc)),
                  exp(ts, z, w, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}, j, Con{a, Con{t, ks}}, Con{Sp.Lit(g), Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs}}, 1n+r, s,
                    Al.and.l(c5, c6, k5), p3, subs.r(Touch(y, w), Touch(z, w), ts, subs.r(Touch(c, w), T.Both(Touch(y, w), Touch(z, w)), ts, tc)),
                    choose(ts, w, rest, ks, xs, r, u, t, a, d, U32.is_ne(v, 0), g, s, Al.and.r(c5, c6, k5),
                      (%Equal.sym(U32, Me.Pick(v, g, s), x, Tp.some.inj(U32, Me.Pick(v, g, s), x, q3)) : Next(ts, w, rest, Con{u, ks}, Con{Sp.Lit(_), xs}, r); next)))))))))
    case Sh.Exp.lane{}:
      +f = X.Here.f(w)
      +c1 = F.New(n, F.Fix.n0(f), ks)
      +c2 = F.New(U32.inc(n), F.Fix.n0(f), Con{n, ks})
      input(ts, w, Con{Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest}, ks, xs, 1n+r, n, Al.and.l(c1, c2, ok),
        pure(ts, w, rest, Con{n, ks}, Con{X.Input(w), xs}, r, U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0], [X.Input(w)], Sp.Lit(F.Fix.lane(f)), Al.and.r(c1, c2, ok),
          vals => g => X.one(f, vals, n, X.Input(w), ks, xs, g), O.extract(Sp.Lit(F.Fix.lane(f)), F.Fix.more(f), Tt.Ty.word(), Ln.Code.exact(X.C(w))),
          forget(ts, w, rest, ks, xs, r, U32.inc(n), n, Sp.Lit(F.Fix.lane(f)), X.Input(w),
            (%Equal.sym(U32, F.Fix.lane(f), x, Tp.some.inj(U32, F.Fix.lane(f), x, h)) : Next(ts, w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(_), xs}, r); next))))
