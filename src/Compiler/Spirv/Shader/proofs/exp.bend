import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/value.bend as Vl
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./lane.bend as L
import ./steps.bend as Sp
import ./ops.bend as O
import ./facts.bend as F
import ./env.bend as E

# The instructions of an expression give its value
# ================================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# Where the lane is: b, a block, and end, how it ends; vs, the values of the variables, that are in vt; m, the
# buffers with no marks
type Here is Data:
  Here{f: F.Fix, b: U32, end: Sx.Term, vs: List<&2, U32>, vt: Tr.Tree<Sx.Val>, m: Mm.Buffers}

def Here.f(w: Here) -> F.Fix:
  match w:
    case Here{f, _, _, _, _, _}:
      f

def Here.b(w: Here) -> U32:
  match w:
    case Here{_, b, _, _, _, _}:
      b

def Here.end(w: Here) -> Sx.Term:
  match w:
    case Here{_, _, e, _, _, _}:
      e

def Here.vs(w: Here) -> List<&2, U32>:
  match w:
    case Here{_, _, _, vs, _, _}:
      vs

def Here.vt(w: Here) -> Tr.Tree<Sx.Val>:
  match w:
    case Here{_, _, _, _, vt, _}:
      vt

def Here.m(w: Here) -> Mm.Buffers:
  match w:
    case Here{_, _, _, _, _, m}:
      m

def Ids(w: Here) -> Sh.Ids:
  F.Fix.ids(Here.f(w))

def C(w: Here) -> Ln.Code:
  F.Fix.c(Here.f(w))

def At(+w: Here, vals: F.Vals(), code: List<&2, Sx.Ins>, left: Nat) -> Ln.Lane:
  F.Lane.at(Here.f(w), vals, Here.vt(w), Here.b(w), code, Here.end(w), left)

def Go(+w: Here, r: Nat, vals: F.Vals(), code: List<&2, Sx.Ins>, left: Nat, bs: Mm.Buffers) -> Data:
  L.Goes(r, C(w), F.Fix.t(Here.f(w)), At(w, vals, code, left), bs)

# the variables, and the number that the shader sees
def Seen(+f: F.Fix, vs: List<&2, U32>, +vt: F.Vals()) -> Data:
  K.P2(E.Slots(F.Fix.ss(f), vs, vt), {Tr.Tree.get(Sx.Val, vt, 12) == Some{Sx.Val.parts{Con{Sp.Lit(F.Fix.lane(f)), F.Fix.more(f)}}} : Maybe<&2, Sx.Val>})

def Env(+w: Here, ks: List<&2, U32>, xs: List<&2, Sx.Val>, +vals: F.Vals(), +bs: Mm.Buffers) -> Data:
  K.P2(K.P2(F.Regs(Here.f(w), ks, xs, vals), Seen(Here.f(w), Here.vs(w), Here.vt(w))), E.Mem(F.Fix.a(Here.f(w)), bs, Here.m(w)))

# from the instructions code on, r steps are enough, when the temporaries ks have the values xs
def Next(+w: Here, +code: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat) -> Type:
  @+vals: F.Vals() -> @+bs: Mm.Buffers -> @+left: Nat -> @+env: Env(w, ks, xs, vals, bs) -> @+le: L.Le(r, left) -> Go(w, r, vals, code, left, bs)

# One instruction
# ---------------

def ins(-w: Here, -i: Sx.Ins, -rest: List<&2, Sx.Ins>, -vals: F.Vals(), -n: U32, -v: Sx.Val, -bs: Mm.Buffers, -ds: Mm.Buffers, -r: Nat, left: Nat, le: L.Le(1n+r, left),
  h: @+p: Nat -> Sp.Does(i, At(w, vals, rest, p), C(w), bs, At(w, Tr.Tree.set(Sx.Val, vals, n, v), rest, p), ds),
  g: @+p: Nat -> @+l: L.Le(r, p) -> Go(w, r, Tr.Tree.set(Sx.Val, vals, n, v), rest, p, ds)) -> Go(w, 1n+r, vals, Con{i, rest}, left, bs):
  match left:
    case 0n:
      T.clash(Go(w, 1n+r, vals, Con{i, rest}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      L.goes.step(r, C(w), F.Fix.t(Here.f(w)), At(w, vals, Con{i, rest}, 1n+p), bs, At(w, Tr.Tree.set(Sx.Val, vals, n, v), rest, p), ds, h(p), g(p)(le))

def Args(as: List<&2, U32>, ws: List<&2, Sx.Val>, +f: F.Fix, +vals: F.Vals()) -> Data:
  match as ws:
    case Nil{} Nil{}:
      Unit
    case Con{a, rest} Con{x, more}:
      K.P2(F.Has(f, vals, a, x), Args(rest, more, f, vals))
    case _ _:
      Empty

def args(as: List<&2, U32>, ws: List<&2, Sx.Val>, +w: Here, +vals: F.Vals(), +rest: List<&2, Sx.Ins>, +p: Nat, h: Args(as, ws, Here.f(w), vals)) ->
  {Ln.Lane.values(as, At(w, vals, rest, p), C(w)) == Some{ws} : Maybe<&2, List<&2, Sx.Val>>}:
  match as ws h:
    case Nil{} Nil{} _:
      {==}
    case Con{+a, +as2} Con{+x, +ws2} Tuple{g, k}:
      Sp.values.con(At(w, vals, rest, p), C(w), a, x, as2, ws2, g, args(as2, ws2, w, vals, rest, p, k))
    case Nil{} Con{+x, +ws2} z:
      Empty.absurd({Some{Nil{}} == Some{Con{x, ws2}} : Maybe<&2, List<&2, Sx.Val>>}, z)
    case Con{+a, +as2} Nil{} z:
      Empty.absurd({Ln.Lane.values(Con{a, as2}, At(w, vals, rest, p), C(w)) == Some{Nil{}} : Maybe<&2, List<&2, Sx.Val>>}, z)

def env.new(+w: Here, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +vals: F.Vals(), +bs: Mm.Buffers, +ds: Mm.Buffers, +n: U32, +v: Sx.Val, h: Env(w, ks, xs, vals, bs),
  ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), m: E.Mem(F.Fix.a(Here.f(w)), ds, Here.m(w))) -> Env(w, Con{n, ks}, Con{v, xs}, Tr.Tree.set(Sx.Val, vals, n, v), ds):
  match h:
    case ((r, s), _):
      ((F.regs.new(Here.f(w), ks, xs, vals, n, v, r, ok), s), m)

def env.mem(-w: Here, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -vals: F.Vals(), -bs: Mm.Buffers, h: Env(w, ks, xs, vals, bs)) -> E.Mem(F.Fix.a(Here.f(w)), bs, Here.m(w)):
  match h:
    case (_, m):
      m

def env.regs(-w: Here, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -vals: F.Vals(), -bs: Mm.Buffers, h: Env(w, ks, xs, vals, bs)) -> F.Regs(Here.f(w), ks, xs, vals):
  match h:
    case ((r, _), _):
      r

def env.globals(-w: Here, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -vals: F.Vals(), -bs: Mm.Buffers, h: Env(w, ks, xs, vals, bs)) -> F.Globals(Here.f(w), vals):
  match h:
    case (((g, _), _), _):
      g

def env.seen(-w: Here, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -vals: F.Vals(), -bs: Mm.Buffers, h: Env(w, ks, xs, vals, bs)) -> Seen(Here.f(w), Here.vs(w), Here.vt(w)):
  match h:
    case ((_, s), _):
      s

def pure.go(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +o: Sx.Opc, +as: List<&2, U32>, +ns: List<&2, U32>,
  +ws: List<&2, Sx.Val>, +v: Sx.Val, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), +g: {Vl.Val.apply(o, ws, ns, t, Ln.Code.exact(C(w))) == Some{v} : Maybe<&2, Sx.Val>},
  +vals: F.Vals(), +bs: Mm.Buffers, left: Nat, +env: Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left), +a: Args(as, ws, Here.f(w), vals), next: Next(w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Go(w, 1n+r, vals, Con{Sx.Ins.pure{n, t, o, as, ns}, rest}, left, bs):
  ins(w, Sx.Ins.pure{n, t, o, as, ns}, rest, vals, n, v, bs, bs, r, left, le,
    p => Sp.pure(n, t, o, as, ns, At(w, vals, rest, p), C(w), bs, ws, v, args(as, ws, w, vals, rest, p, a), g),
    p => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(bs)(p)(env.new(w, ks, xs, vals, bs, bs, n, v, env, ok, env.mem(w, ks, xs, vals, bs, env)))(l))

def pure(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +o: Sx.Opc, +as: List<&2, U32>, +ns: List<&2, U32>, +ws: List<&2, Sx.Val>,
  +v: Sx.Val, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), a: @+vals: F.Vals() -> @h: F.Regs(Here.f(w), ks, xs, vals) -> Args(as, ws, Here.f(w), vals),
  +g: {Vl.Val.apply(o, ws, ns, t, Ln.Code.exact(C(w))) == Some{v} : Maybe<&2, Sx.Val>}, next: Next(w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Next(w, Con{Sx.Ins.pure{n, t, o, as, ns}, rest}, ks, xs, 1n+r):
  vals => bs => left => env => le => pure.go(w, rest, ks, xs, r, n, t, o, as, ns, ws, v, ok, g, vals, bs, left, env, le,
    a(vals)(env.regs(w, ks, xs, vals, bs, env)), next)

# Temporaries
# -----------

def env.forget(-w: Here, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -vals: F.Vals(), -bs: Mm.Buffers, -i: U32, -j: U32, -x: Sx.Val, -y: Sx.Val,
  h: Env(w, Con{i, Con{j, ks}}, Con{x, Con{y, xs}}, vals, bs)) -> Env(w, Con{i, ks}, Con{x, xs}, vals, bs):
  match h:
    case (((g, (a, (_, t))), s), m):
      (((g, (a, t)), s), m)

# the second temporary is not used any more
def forget(-w: Here, -rest: List<&2, Sx.Ins>, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -r: Nat, -i: U32, -j: U32, -x: Sx.Val, -y: Sx.Val, next: Next(w, rest, Con{i, ks}, Con{x, xs}, r)) ->
  Next(w, rest, Con{i, Con{j, ks}}, Con{x, Con{y, xs}}, r):
  vals => bs => left => env => le => next(vals)(bs)(left)(env.forget(w, ks, xs, vals, bs, i, j, x, y, env))(le)

def env.know(-w: Here, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -vals: F.Vals(), -bs: Mm.Buffers, -i: U32, -x: Sx.Val, a: F.Has(Here.f(w), vals, i, x), h: Env(w, ks, xs, vals, bs)) ->
  Env(w, Con{i, ks}, Con{x, xs}, vals, bs):
  match h:
    case (((g, t), s), m):
      (((g, (a, t)), s), m)

def constant(+w: Here, -rest: List<&2, Sx.Ins>, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -r: Nat, +x: U32, +ok: Yes(E.Const.ok(Here.f(w), x)),
  next: Next(w, rest, Con{Sh.Ids.const(Ids(w), x), ks}, Con{Sp.Lit(x), xs}, r)) -> Next(w, rest, ks, xs, r):
  vals => bs => left => env => le => next(vals)(bs)(left)(env.know(w, ks, xs, vals, bs, Sh.Ids.const(Ids(w), x), Sp.Lit(x),
    E.const(Here.f(w), vals, x, env.globals(w, ks, xs, vals, bs, env), ok), env))(le)

# Loads of variables
# ------------------

def load.go(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +i: U32, +s: U32, +u: Sx.Ty, +v: Sx.Val,
  +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), +vals: F.Vals(), +bs: Mm.Buffers, left: Nat, +env: Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left),
  +a: F.Has(Here.f(w), vals, i, Sp.Var(s, u)), +g: {Tr.Tree.get(Sx.Val, Here.vt(w), s) == Some{v} : Maybe<&2, Sx.Val>}, next: Next(w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Go(w, 1n+r, vals, Con{Sx.Ins.load{n, t, i, False{}}, rest}, left, bs):
  ins(w, Sx.Ins.load{n, t, i, False{}}, rest, vals, n, v, bs, bs, r, left, le,
    p => Sp.load.var(n, t, i, s, u, v, At(w, vals, rest, p), C(w), bs, a, g),
    p => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(bs)(p)(env.new(w, ks, xs, vals, bs, bs, n, v, env, ok, env.mem(w, ks, xs, vals, bs, env)))(l))

def var.home(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +x: U32, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), +vals: F.Vals(),
  +bs: Mm.Buffers, left: Nat, +env: Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left), h: E.Home(Here.f(w), vals, Here.vt(w), i, x), next: Next(w, rest, Con{n, ks}, Con{Sp.Lit(x), xs}, r)) ->
  Go(w, 1n+r, vals, Con{Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(Ids(w), i), False{}}, rest}, left, bs):
  match h:
    case (+s, (a, g)):
      load.go(w, rest, ks, xs, r, n, Tt.Ty.word(), Sh.Ids.var(Ids(w), i), s, Tt.Ty.word(), Sp.Lit(x), ok, vals, bs, left, env, le, a, g, next)

def seen.slots(-f: F.Fix, -vs: List<&2, U32>, -vt: F.Vals(), h: Seen(f, vs, vt)) -> E.Slots(F.Fix.ss(f), vs, vt):
  match h:
    case (a, _):
      a

def seen.lane(-f: F.Fix, -vs: List<&2, U32>, -vt: F.Vals(), h: Seen(f, vs, vt)) ->
  {Tr.Tree.get(Sx.Val, vt, 12) == Some{Sx.Val.parts{Con{Sp.Lit(F.Fix.lane(f)), F.Fix.more(f)}}} : Maybe<&2, Sx.Val>}:
  match h:
    case (_, b):
      b

def var(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +x: U32, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)),
  +h: {Me.At(U32, Here.vs(w), i, 0) == Some{x} : Maybe<&2, U32>}, next: Next(w, rest, Con{n, ks}, Con{Sp.Lit(x), xs}, r)) ->
  Next(w, Con{Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(Ids(w), i), False{}}, rest}, ks, xs, 1n+r):
  vals => bs => left => env => le => var.home(w, rest, ks, xs, r, n, i, x, ok, vals, bs, left, env, le,
    E.var(Here.f(w), vals, Here.vs(w), Here.vt(w), i, x, env.globals(w, ks, xs, vals, bs, env), seen.slots(Here.f(w), Here.vs(w), Here.vt(w), env.seen(w, ks, xs, vals, bs, env)), h), next)

def input.has(-f: F.Fix, -vals: F.Vals(), h: F.Globals(f, vals)) -> F.Has(f, vals, 12, Sp.Var(12, Tt.Ty.three())):
  match h:
    case (_, (_, (a, _))):
      a

def Input(+w: Here) -> Sx.Val:
  Sx.Val.parts{Con{Sp.Lit(F.Fix.lane(Here.f(w))), F.Fix.more(Here.f(w))}}

def input(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)),
  next: Next(w, rest, Con{n, ks}, Con{Input(w), xs}, r)) -> Next(w, Con{Sx.Ins.load{n, Tt.Ty.three(), 12, False{}}, rest}, ks, xs, 1n+r):
  vals => bs => left => env => le => load.go(w, rest, ks, xs, r, n, Tt.Ty.three(), 12, 12, Tt.Ty.three(), Input(w), ok, vals, bs, left, env, le,
    input.has(Here.f(w), vals, env.globals(w, ks, xs, vals, bs, env)), seen.lane(Here.f(w), Here.vs(w), Here.vt(w), env.seen(w, ks, xs, vals, bs, env)), next)

# Loads of buffers
# ----------------

def top(-f: F.Fix, -i: U32, -ks: List<&2, U32>, -x: Sx.Val, -xs: List<&2, Sx.Val>, -vals: F.Vals(), h: F.Regs(f, Con{i, ks}, Con{x, xs}, vals)) -> F.Has(f, vals, i, x):
  match h:
    case (_, (a, _)):
      a

def word.go(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +p: U32, +b: U32, +j: U32, +d: Mm.Buffer, +vals: F.Vals(), +bs: Mm.Buffers, left: Nat,
  +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), Con{p, ks})), +env: Env(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs), le: L.Le(1n+r, left), +t: E.There(F.Fix.a(Here.f(w)), bs, b, j, d),
  next: Next(w, rest, Con{n, Con{p, ks}}, Con{Sx.Val.w32{Mm.Buffer.word(d, j)}, Con{Sp.Spot(b, j), xs}}, r)) ->
  Go(w, 1n+r, vals, Con{Sx.Ins.load{n, Tt.Ty.word(), p, True{}}, rest}, left, bs):
  +a = F.Fix.a(Here.f(w))
  +ds = Mm.Buffers.with(bs, b, Al.Buffer.read_by(d, j, F.Fix.me(Here.f(w))))
  +v = Sp.Lit(U32{Mm.Buffer.word(d, j)})
  ins(w, Sx.Ins.load{n, Tt.Ty.word(), p, True{}}, rest, vals, n, v, bs, ds, r, left, le,
    q => Sp.load.word(n, Tt.Ty.word(), p, b, j, d, At(w, vals, rest, q), C(w), bs, a, F.Fix.n(Here.f(w)), F.Fix.k(Here.f(w)), {==},
      top(Here.f(w), p, ks, Sp.Spot(b, j), xs, vals, env.regs(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs, env)), E.there.at(a, bs, b, j, d, t), E.there.own(a, bs, b, j, d, t),
      E.there.size(a, bs, b, j, d, t), E.there.low(a, bs, b, j, d, t)),
    q => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(ds)(q)(env.new(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs, ds, n, v, env, ok,
      E.mem.read(a, F.Fix.n(Here.f(w)), F.Fix.k(Here.f(w)), bs, Here.m(w), b, j, d, env.mem(w, Con{p, ks}, Con{Sp.Spot(b, j), xs}, vals, bs, env), t)))(l))

# the pointer to the word j
def place(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +b: U32, +j: U32, +vals: F.Vals(), +bs: Mm.Buffers, left: Nat,
  +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), +okb: Yes(E.Buf.ok(4n, 0, b)), +okz: Yes(E.Const.ok(Here.f(w), 0)), +env: Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left),
  +a: F.Has(Here.f(w), vals, i, Sp.Lit(j)), +low: Yes(U32.is_lt(j, 1073741824)),
  next: @+q: Nat -> @+e: Env(w, Con{n, ks}, Con{Sp.Spot(b, j), xs}, Tr.Tree.set(Sx.Val, vals, n, Sp.Spot(b, j)), bs) -> @+l: L.Le(r, q) ->
    Go(w, r, Tr.Tree.set(Sx.Val, vals, n, Sp.Spot(b, j)), rest, q, bs)) -> Go(w, 1n+r, vals, Con{Tt.Place.ins(b, i, Ids(w), n), rest}, left, bs):
  +g = env.globals(w, ks, xs, vals, bs, env)
  ins(w, Tt.Place.ins(b, i, Ids(w), n), rest, vals, n, Sp.Spot(b, j), bs, bs, r, left, le,
    q => Sp.place(n, Tt.Ty.to_word(), U32.add(14, b), Sh.Ids.const(Ids(w), 0), i, b, j, At(w, vals, rest, q), C(w), bs, E.buf(Here.f(w), vals, b, g, okb), E.const(Here.f(w), vals, 0, g, okz), a, low),
    q => l => next(q)(env.new(w, ks, xs, vals, bs, bs, n, Sp.Spot(b, j), env, ok, env.mem(w, ks, xs, vals, bs, env)))(l))

def at.go(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +b: U32, +j: U32, +x: U32, +vals: F.Vals(), +bs: Mm.Buffers, left: Nat,
  +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), Con{i, ks})), +ok2: Yes(F.New(U32.inc(n), F.Fix.n0(Here.f(w)), Con{n, Con{i, ks}})), +okb: Yes(E.Buf.ok(4n, 0, b)),
  +okz: Yes(E.Const.ok(Here.f(w), 0)), +env: Env(w, Con{i, ks}, Con{Sp.Lit(j), xs}, vals, bs), le: L.Le(2n+r, left), rd: E.Reads(F.Fix.a(Here.f(w)), bs, b, j, x),
  next: Next(w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(x), xs}, r)) ->
  Go(w, 2n+r, vals, Con{Tt.Place.ins(b, i, Ids(w), n), Con{Sx.Ins.load{U32.inc(n), Tt.Ty.word(), n, True{}}, rest}}, left, bs):
  match rd:
    case (+d, (+t, v)):
      place(w, Con{Sx.Ins.load{U32.inc(n), Tt.Ty.word(), n, True{}}, rest}, Con{i, ks}, Con{Sp.Lit(j), xs}, 1n+r, n, i, b, j, vals, bs, left, ok, okb, okz, env, le,
        top(Here.f(w), i, ks, Sp.Lit(j), xs, vals, env.regs(w, Con{i, ks}, Con{Sp.Lit(j), xs}, vals, bs, env)), E.there.low(F.Fix.a(Here.f(w)), bs, b, j, d, t),
        q => e => l => word.go(w, rest, Con{i, ks}, Con{Sp.Lit(j), xs}, r, U32.inc(n), n, b, j, d, Tr.Tree.set(Sx.Val, vals, n, Sp.Spot(b, j)), bs, q, ok2, e, l, t,
          forget(w, rest, Con{i, ks}, Con{Sp.Lit(j), xs}, r, U32.inc(n), n, Sx.Val.w32{Mm.Buffer.word(d, j)}, Sp.Spot(b, j),
            forget(w, rest, ks, xs, r, U32.inc(n), i, Sx.Val.w32{Mm.Buffer.word(d, j)}, Sp.Lit(j),
              (%Equal.sym(U32, U32{Mm.Buffer.word(d, j)}, x, v) : Next(w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(_), xs}, r); next)))))

def at(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +b: U32, +j: U32, +x: U32,
  +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), Con{i, ks})), +ok2: Yes(F.New(U32.inc(n), F.Fix.n0(Here.f(w)), Con{n, Con{i, ks}})), +okb: Yes(E.Buf.ok(4n, 0, b)),
  +okz: Yes(E.Const.ok(Here.f(w), 0)), +h: {Me.Read(Here.m(w), b, j) == Some{x} : Maybe<&2, U32>}, next: Next(w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(x), xs}, r)) ->
  Next(w, Con{Tt.Place.ins(b, i, Ids(w), n), Con{Sx.Ins.load{U32.inc(n), Tt.Ty.word(), n, True{}}, rest}}, Con{i, ks}, Con{Sp.Lit(j), xs}, 2n+r):
  vals => bs => left => env => le => at.go(w, rest, ks, xs, r, n, i, b, j, x, vals, bs, left, ok, ok2, okb, okz, env, le,
    E.reads(F.Fix.a(Here.f(w)), bs, Here.m(w), b, j, x, env.mem(w, Con{i, ks}, Con{Sp.Lit(j), xs}, vals, bs, env), h), next)

# Operations
# ----------

def Bin.cost(is_test: Bool, r: Nat) -> Nat:
  match is_test:
    case True{}:
      2n+r
    case False{}:
      1n+r

def Bin.ok(is_test: Bool, +f: F.Fix, +n: U32, +ks: List<&2, U32>) -> Bool:
  match is_test:
    case True{}:
      F.New(n, F.Fix.n0(f), ks) && (F.New(U32.inc(n), F.Fix.n0(f), Con{n, ks}) && (E.Const.ok(f, 1) && E.Const.ok(f, 0)))
    case False{}:
      F.New(n, F.Fix.n0(f), ks)

def two(-f: F.Fix, -vals: F.Vals(), -i: U32, -j: U32, -x: Sx.Val, -y: Sx.Val, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, h: F.Regs(f, Con{j, Con{i, ks}}, Con{y, Con{x, xs}}, vals)) ->
  Args([i, j], [x, y], f, vals):
  match h:
    case (_, (b, (a, _))):
      (a, (b, Unit{}))

def one(-f: F.Fix, -vals: F.Vals(), -i: U32, -x: Sx.Val, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, h: F.Regs(f, Con{i, ks}, Con{x, xs}, vals)) -> Args([i], [x], f, vals):
  match h:
    case (_, (a, _)):
      (a, Unit{})

# the first temporary and two constants
def bit.args(+f: F.Fix, +vals: F.Vals(), -i: U32, -x: Sx.Val, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, h: F.Regs(f, Con{i, ks}, Con{x, xs}, vals), +o: Yes(E.Const.ok(f, 1)),
  +z: Yes(E.Const.ok(f, 0))) -> Args([i, Sh.Ids.const(F.Fix.ids(f), 1), Sh.Ids.const(F.Fix.ids(f), 0)], [x, Sp.Lit(1), Sp.Lit(0)], f, vals):
  match h:
    case (+g, (a, _)):
      (a, (E.const(f, vals, 1, g, o), (E.const(f, vals, 0, g, z), Unit{})))

# the first temporary and the constant 0
def test.args(+f: F.Fix, +vals: F.Vals(), -i: U32, -x: Sx.Val, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, h: F.Regs(f, Con{i, ks}, Con{x, xs}, vals), +z: Yes(E.Const.ok(f, 0))) ->
  Args([i, Sh.Ids.const(F.Fix.ids(f), 0)], [x, Sp.Lit(0)], f, vals):
  match h:
    case (+g, (a, _)):
      (a, (E.const(f, vals, 0, g, z), Unit{}))

def bin(t: Bool, +o: Sh.Bin, +w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +j: U32, +x: U32, +y: U32, +z: U32,
  +e: {Sh.Bin.is_test(o) == t : Bool}, +ok: Yes(Bin.ok(t, Here.f(w), n, Con{j, Con{i, ks}})), +h: {Me.Bin.eval(o, x, y) == Some{z} : Maybe<&2, U32>},
  next: Next(w, rest, Con{Tt.Bin.id(t, n), ks}, Con{Sp.Lit(z), xs}, r)) ->
  Next(w, Tt.Bin.ins(t, Tt.Bin.opc(o), i, j, Ids(w), n, rest), Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, Bin.cost(t, r)):
  match t:
    case False{}:
      pure(w, rest, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, r, n, Tt.Ty.word(), Tt.Bin.opc(o), [i, j], Nil{}, [Sp.Lit(x), Sp.Lit(y)], Sp.Lit(z), ok,
        vals => g => two(Here.f(w), vals, i, j, Sp.Lit(x), Sp.Lit(y), ks, xs, g),
        Equal.trans(Maybe<&2, Sx.Val>, Vl.Val.apply(Tt.Bin.opc(o), [Sp.Lit(x), Sp.Lit(y)], Nil{}, Tt.Ty.word(), Ln.Code.exact(C(w))), O.Gives(Sh.Bin.is_test(o), o, x, y), Some{Sp.Lit(z)},
          O.bin(o, x, y, Tt.Ty.word(), Ln.Code.exact(C(w))),
          (%Equal.sym(Bool, Sh.Bin.is_test(o), False{}, e) : {O.Gives(_, o, x, y) == Some{Sp.Lit(z)} : Maybe<&2, Sx.Val>};
            Equal.cong(Maybe<&2, U32>, Maybe<&2, Sx.Val>, m => O.Lits(m), Me.Bin.eval(o, x, y), Some{z}, h))),
        forget(w, rest, Con{i, ks}, Con{Sp.Lit(x), xs}, r, n, j, Sp.Lit(z), Sp.Lit(y), forget(w, rest, ks, xs, r, n, i, Sp.Lit(z), Sp.Lit(x), next)))
    case True{}:
      +f = Here.f(w)
      +a1 = F.New(n, F.Fix.n0(f), Con{j, Con{i, ks}})
      +a2 = F.New(U32.inc(n), F.Fix.n0(f), Con{n, Con{j, Con{i, ks}}})
      +a3 = E.Const.ok(f, 1)
      +a4 = E.Const.ok(f, 0)
      +k2 = Al.and.r(a1, a2 && (a3 && a4), ok)
      +k3 = Al.and.r(a2, a3 && a4, k2)
      +b = O.Test(o, x, y)
      pure(w, Con{Tt.Pure(U32.inc(n), Tt.Ty.word(), Sx.Opc.Select{}, [n, Sh.Ids.const(Ids(w), 1), Sh.Ids.const(Ids(w), 0)]), rest}, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, 1n+r, n,
        Tt.Ty.bool(), Tt.Bin.opc(o), [i, j], Nil{}, [Sp.Lit(x), Sp.Lit(y)], Sx.Val.bool{b}, Al.and.l(a1, a2 && (a3 && a4), ok),
        vals => g => two(f, vals, i, j, Sp.Lit(x), Sp.Lit(y), ks, xs, g),
        Equal.trans(Maybe<&2, Sx.Val>, Vl.Val.apply(Tt.Bin.opc(o), [Sp.Lit(x), Sp.Lit(y)], Nil{}, Tt.Ty.bool(), Ln.Code.exact(C(w))), O.Gives(Sh.Bin.is_test(o), o, x, y), Some{Sx.Val.bool{b}},
          O.bin(o, x, y, Tt.Ty.bool(), Ln.Code.exact(C(w))), (%Equal.sym(Bool, Sh.Bin.is_test(o), True{}, e) : {O.Gives(_, o, x, y) == Some{Sx.Val.bool{b}} : Maybe<&2, Sx.Val>}; {==})),
        pure(w, rest, Con{n, Con{j, Con{i, ks}}}, Con{Sx.Val.bool{b}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}}, r, U32.inc(n), Tt.Ty.word(), Sx.Opc.Select{},
          [n, Sh.Ids.const(Ids(w), 1), Sh.Ids.const(Ids(w), 0)], Nil{}, [Sx.Val.bool{b}, Sp.Lit(1), Sp.Lit(0)], Sp.Lit(Me.Bit(b)), Al.and.l(a2, a3 && a4, k2),
          vals => g => bit.args(f, vals, n, Sx.Val.bool{b}, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, g, Al.and.l(a3, a4, k3), Al.and.r(a3, a4, k3)),
          O.select(b, 1, 0, Tt.Ty.word(), Ln.Code.exact(C(w))),
          forget(w, rest, Con{j, Con{i, ks}}, Con{Sp.Lit(y), Con{Sp.Lit(x), xs}}, r, U32.inc(n), n, Sp.Lit(Me.Bit(b)), Sx.Val.bool{b},
            forget(w, rest, Con{i, ks}, Con{Sp.Lit(x), xs}, r, U32.inc(n), j, Sp.Lit(Me.Bit(b)), Sp.Lit(y),
              forget(w, rest, ks, xs, r, U32.inc(n), i, Sp.Lit(Me.Bit(b)), Sp.Lit(x),
                (%T.some.inj(U32, z, Me.Bit(b), Equal.trans(Maybe<&2, U32>, Some{z}, Me.Bin.eval(o, x, y), Some{Me.Bit(b)}, Equal.sym(Maybe<&2, U32>, Me.Bin.eval(o, x, y), Some{z}, h),
                  O.test(o, x, y, e))) : Next(w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(_), xs}, r); next))))))

# whether x is not 0, as a bool
def test(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +x: U32, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), Con{i, ks})),
  +okz: Yes(E.Const.ok(Here.f(w), 0)), next: Next(w, rest, Con{n, ks}, Con{Sx.Val.bool{U32.is_ne(x, 0)}, xs}, r)) ->
  Next(w, Con{Tt.Test.ins(i, Ids(w), n), rest}, Con{i, ks}, Con{Sp.Lit(x), xs}, 1n+r):
  pure(w, rest, Con{i, ks}, Con{Sp.Lit(x), xs}, r, n, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [i, Sh.Ids.const(Ids(w), 0)], Nil{}, [Sp.Lit(x), Sp.Lit(0)], Sx.Val.bool{U32.is_ne(x, 0)}, ok,
    vals => g => test.args(Here.f(w), vals, i, Sp.Lit(x), ks, xs, g, okz), O.not_zero(x, Tt.Ty.bool(), Ln.Code.exact(C(w))),
    forget(w, rest, ks, xs, r, n, i, Sx.Val.bool{U32.is_ne(x, 0)}, Sp.Lit(x), next))

def three(-f: F.Fix, -vals: F.Vals(), -i: U32, -j: U32, -k: U32, -x: Sx.Val, -y: Sx.Val, -z: Sx.Val, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>,
  h: F.Regs(f, Con{k, Con{j, Con{i, ks}}}, Con{z, Con{y, Con{x, xs}}}, vals)) -> Args([i, j, k], [x, y, z], f, vals):
  match h:
    case (_, (c, (b, (a, _)))):
      (a, (b, (c, Unit{})))

def choose(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: U32, +i: U32, +j: U32, +b: Bool, +x: U32, +y: U32,
  +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), Con{j, Con{i, Con{t, ks}}})), next: Next(w, rest, Con{n, ks}, Con{Sp.Lit(Bool.pick(U32, b, x, y)), xs}, r)) ->
  Next(w, Con{Tt.Pure(n, Tt.Ty.word(), Sx.Opc.Select{}, [t, i, j]), rest}, Con{j, Con{i, Con{t, ks}}}, Con{Sp.Lit(y), Con{Sp.Lit(x), Con{Sx.Val.bool{b}, xs}}}, 1n+r):
  +v = Sp.Lit(Bool.pick(U32, b, x, y))
  pure(w, rest, Con{j, Con{i, Con{t, ks}}}, Con{Sp.Lit(y), Con{Sp.Lit(x), Con{Sx.Val.bool{b}, xs}}}, r, n, Tt.Ty.word(), Sx.Opc.Select{}, [t, i, j], Nil{},
    [Sx.Val.bool{b}, Sp.Lit(x), Sp.Lit(y)], v, ok, vals => g => three(Here.f(w), vals, t, i, j, Sx.Val.bool{b}, Sp.Lit(x), Sp.Lit(y), ks, xs, g),
    O.select(b, x, y, Tt.Ty.word(), Ln.Code.exact(C(w))),
    forget(w, rest, Con{i, Con{t, ks}}, Con{Sp.Lit(x), Con{Sx.Val.bool{b}, xs}}, r, n, j, v, Sp.Lit(y),
      forget(w, rest, Con{t, ks}, Con{Sx.Val.bool{b}, xs}, r, n, i, v, Sp.Lit(x), forget(w, rest, ks, xs, r, n, t, v, Sx.Val.bool{b}, next))))

# Expressions
# -----------

# the steps for the value, then r more
def Exp.cost(e: Sh.Exp, r: Nat) -> Nat:
  match e:
    case Sh.Exp.k{_}:
      r
    case Sh.Exp.var{_}:
      1n+r
    case Sh.Exp.at{_, i}:
      Exp.cost(i, 2n+r)
    case Sh.Exp.op{o, x, y}:
      Exp.cost(x, Exp.cost(y, Bin.cost(Sh.Bin.is_test(o), r)))
    case Sh.Exp.ones{x}:
      Exp.cost(x, 1n+r)
    case Sh.Exp.pick{c, x, y}:
      Exp.cost(c, 1n+Exp.cost(x, Exp.cost(y, 1n+r)))
    case Sh.Exp.lane{}:
      2n+r

# whether each id is new, and each constant and buffer is there: ks, the temporaries in use
def Exp.ok(e: Sh.Exp, +f: F.Fix, +n: U32, +ks: List<&2, U32>) -> Bool:
  match e:
    case Sh.Exp.k{x}:
      E.Const.ok(f, x)
    case Sh.Exp.var{_}:
      F.New(n, F.Fix.n0(f), ks)
    case Sh.Exp.at{b, +i}:
      +j = Tt.Exp.next(i, n)
      +a = Tt.Exp.id(i, F.Fix.ids(f), n)
      Exp.ok(i, f, n, ks) && (F.New(j, F.Fix.n0(f), Con{a, ks}) && (F.New(U32.inc(j), F.Fix.n0(f), Con{j, Con{a, ks}}) && (E.Buf.ok(4n, 0, b) && E.Const.ok(f, 0))))
    case Sh.Exp.op{o, +x, +y}:
      +j = Tt.Exp.next(x, n)
      +a = Tt.Exp.id(x, F.Fix.ids(f), n)
      Exp.ok(x, f, n, ks) && (Exp.ok(y, f, j, Con{a, ks}) && Bin.ok(Sh.Bin.is_test(o), f, Tt.Exp.next(y, j), Con{Tt.Exp.id(y, F.Fix.ids(f), j), Con{a, ks}}))
    case Sh.Exp.ones{+x}:
      Exp.ok(x, f, n, ks) && F.New(Tt.Exp.next(x, n), F.Fix.n0(f), Con{Tt.Exp.id(x, F.Fix.ids(f), n), ks})
    case Sh.Exp.pick{+c, +x, +y}:
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(x, U32.inc(t))
      +a = Tt.Exp.id(x, F.Fix.ids(f), U32.inc(t))
      Exp.ok(c, f, n, ks) && (F.New(t, F.Fix.n0(f), Con{Tt.Exp.id(c, F.Fix.ids(f), n), ks}) && (E.Const.ok(f, 0) && (Exp.ok(x, f, U32.inc(t), Con{t, ks}) &&
        (Exp.ok(y, f, j, Con{a, Con{t, ks}}) && F.New(Tt.Exp.next(y, j), F.Fix.n0(f), Con{Tt.Exp.id(y, F.Fix.ids(f), j), Con{a, Con{t, ks}}})))))
    case Sh.Exp.lane{}:
      F.New(n, F.Fix.n0(f), ks) && F.New(U32.inc(n), F.Fix.n0(f), Con{n, ks})

# from what a bind that gives something had
def given(-A: Data, -B: Data, -G: Type, m: Maybe<&2, A>, -g: A -> Maybe<&2, B>, -y: B, h: {Maybe.bind(&2, A, B, m, g) == Some{y} : Maybe<&2, B>},
  k: @+a: A -> @+p: {m == Some{a} : Maybe<&2, A>} -> @+q: {g(a) == Some{y} : Maybe<&2, B>} -> G) -> G:
  match m:
    case None{}:
      T.none.some(G, B, y, h)
    case Some{+a}:
      k(a)({==})(h)

def Eval(e: Sh.Exp, +w: Here) -> Maybe<&2, U32>:
  Me.Exp.eval(e, F.Fix.lane(Here.f(w)), Here.vs(w), Here.m(w))

# LAW: the instructions of an expression give its value, in as many steps as its cost
def exp(e: Sh.Exp, +w: Here, +rest: List<&2, Sx.Ins>, +n: U32, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +x: U32, +ok: Yes(Exp.ok(e, Here.f(w), n, ks)),
  h: {Eval(e, w) == Some{x} : Maybe<&2, U32>}, next: Next(w, rest, Con{Tt.Exp.id(e, Ids(w), n), ks}, Con{Sp.Lit(x), xs}, r)) -> Next(w, Tt.Exp.ins(e, Ids(w), n, rest), ks, xs, Exp.cost(e, r)):
  match e:
    case Sh.Exp.k{+k}:
      constant(w, rest, ks, xs, r, k, ok, (%Equal.sym(U32, k, x, T.some.inj(U32, k, x, h)) : Next(w, rest, Con{Sh.Ids.const(Ids(w), k), ks}, Con{Sp.Lit(_), xs}, r); next))
    case Sh.Exp.var{+i}:
      var(w, rest, ks, xs, r, n, i, x, ok, h, next)
    case Sh.Exp.at{+b, +i}:
      +f = Here.f(w)
      +j = Tt.Exp.next(i, n)
      +a = Tt.Exp.id(i, Ids(w), n)
      +c1 = Exp.ok(i, f, n, ks)
      +c2 = F.New(j, F.Fix.n0(f), Con{a, ks})
      +c3 = F.New(U32.inc(j), F.Fix.n0(f), Con{j, Con{a, ks}})
      +c4 = E.Buf.ok(4n, 0, b)
      +c5 = E.Const.ok(f, 0)
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && c5)), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && c5), k2)
      +k4 = Al.and.r(c3, c4 && c5, k3)
      given(U32, U32, Next(w, Tt.Exp.ins(Sh.Exp.at{b, i}, Ids(w), n, rest), ks, xs, Exp.cost(i, 2n+r)), Eval(i, w), v => Me.Read(Here.m(w), b, v), x, h,
        v => p => q => exp(i, w, Con{Tt.Place.ins(b, a, Ids(w), j), Con{Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}, rest}}, n, ks, xs, 2n+r, v,
          Al.and.l(c1, c2 && (c3 && (c4 && c5)), ok), p,
          at(w, rest, ks, xs, r, j, a, b, v, x, Al.and.l(c2, c3 && (c4 && c5), k2), Al.and.l(c3, c4 && c5, k3), Al.and.l(c4, c5, k4), Al.and.r(c4, c5, k4), q, next)))
    case Sh.Exp.op{+o, +y, +z}:
      +f = Here.f(w)
      +j = Tt.Exp.next(y, n)
      +a = Tt.Exp.id(y, Ids(w), n)
      +d = Tt.Exp.id(z, Ids(w), j)
      +u = Tt.Exp.next(z, j)
      +t = Sh.Bin.is_test(o)
      +c1 = Exp.ok(y, f, n, ks)
      +c2 = Exp.ok(z, f, j, Con{a, ks})
      +c3 = Bin.ok(t, f, u, Con{d, Con{a, ks}})
      +k2 = Al.and.r(c1, c2 && c3, ok)
      given(U32, U32, Next(w, Tt.Exp.ins(Sh.Exp.op{o, y, z}, Ids(w), n, rest), ks, xs, Exp.cost(Sh.Exp.op{o, y, z}, r)), Eval(y, w),
        +v => Maybe.bind(&2, U32, U32, Eval(z, w), g => Me.Bin.eval(o, v, g)), x, h,
        v => p => q => given(U32, U32, Next(w, Tt.Exp.ins(Sh.Exp.op{o, y, z}, Ids(w), n, rest), ks, xs, Exp.cost(Sh.Exp.op{o, y, z}, r)), Eval(z, w), g => Me.Bin.eval(o, v, g), x, q,
          g => p2 => q2 => exp(y, w, Tt.Exp.ins(z, Ids(w), j, Tt.Bin.ins(t, Tt.Bin.opc(o), a, d, Ids(w), u, rest)), n, ks, xs, Exp.cost(z, Bin.cost(t, r)), v, Al.and.l(c1, c2 && c3, ok), p,
            exp(z, w, Tt.Bin.ins(t, Tt.Bin.opc(o), a, d, Ids(w), u, rest), j, Con{a, ks}, Con{Sp.Lit(v), xs}, Bin.cost(t, r), g, Al.and.l(c2, c3, k2), p2,
              bin(t, o, w, rest, ks, xs, r, u, a, d, v, g, x, {==}, Al.and.r(c2, c3, k2), q2, next)))))
    case Sh.Exp.ones{+y}:
      +f = Here.f(w)
      +a = Tt.Exp.id(y, Ids(w), n)
      +j = Tt.Exp.next(y, n)
      +c1 = Exp.ok(y, f, n, ks)
      +c2 = F.New(j, F.Fix.n0(f), Con{a, ks})
      given(U32, U32, Next(w, Tt.Exp.ins(Sh.Exp.ones{y}, Ids(w), n, rest), ks, xs, Exp.cost(y, 1n+r)), Eval(y, w), v => Some{Me.Ones(v)}, x, h,
        v => p => q => exp(y, w, Con{Tt.Pure(j, Tt.Ty.word(), Sx.Opc.BitCount{}, [a]), rest}, n, ks, xs, 1n+r, v, Al.and.l(c1, c2, ok), p,
          pure(w, rest, Con{a, ks}, Con{Sp.Lit(v), xs}, r, j, Tt.Ty.word(), Sx.Opc.BitCount{}, [a], Nil{}, [Sp.Lit(v)], Sp.Lit(Me.Ones(v)), Al.and.r(c1, c2, ok),
            vals => g => one(f, vals, a, Sp.Lit(v), ks, xs, g), O.ones(v, Tt.Ty.word(), Ln.Code.exact(C(w))),
            forget(w, rest, ks, xs, r, j, a, Sp.Lit(Me.Ones(v)), Sp.Lit(v),
              (%Equal.sym(U32, Me.Ones(v), x, T.some.inj(U32, Me.Ones(v), x, q)) : Next(w, rest, Con{j, ks}, Con{Sp.Lit(_), xs}, r); next)))))
    case Sh.Exp.pick{+c, +y, +z}:
      +f = Here.f(w)
      +i = Tt.Exp.id(c, Ids(w), n)
      +t = Tt.Exp.next(c, n)
      +j = Tt.Exp.next(y, U32.inc(t))
      +a = Tt.Exp.id(y, Ids(w), U32.inc(t))
      +d = Tt.Exp.id(z, Ids(w), j)
      +u = Tt.Exp.next(z, j)
      +c1 = Exp.ok(c, f, n, ks)
      +c2 = F.New(t, F.Fix.n0(f), Con{i, ks})
      +c3 = E.Const.ok(f, 0)
      +c4 = Exp.ok(y, f, U32.inc(t), Con{t, ks})
      +c5 = Exp.ok(z, f, j, Con{a, Con{t, ks}})
      +c6 = F.New(u, F.Fix.n0(f), Con{d, Con{a, Con{t, ks}}})
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = Al.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = Al.and.r(c4, c5 && c6, k4)
      given(U32, U32, Next(w, Tt.Exp.ins(Sh.Exp.pick{c, y, z}, Ids(w), n, rest), ks, xs, Exp.cost(Sh.Exp.pick{c, y, z}, r)), Eval(c, w),
        +v => Maybe.bind(&2, U32, U32, Eval(y, w), +g => Maybe.bind(&2, U32, U32, Eval(z, w), s => Some{Me.Pick(v, g, s)})), x, h,
        v => p => q => given(U32, U32, Next(w, Tt.Exp.ins(Sh.Exp.pick{c, y, z}, Ids(w), n, rest), ks, xs, Exp.cost(Sh.Exp.pick{c, y, z}, r)), Eval(y, w),
          +g => Maybe.bind(&2, U32, U32, Eval(z, w), s => Some{Me.Pick(v, g, s)}), x, q,
          g => p2 => q2 => given(U32, U32, Next(w, Tt.Exp.ins(Sh.Exp.pick{c, y, z}, Ids(w), n, rest), ks, xs, Exp.cost(Sh.Exp.pick{c, y, z}, r)), Eval(z, w), s => Some{Me.Pick(v, g, s)}, x, q2,
            s => p3 => q3 => exp(c, w, Con{Tt.Test.ins(i, Ids(w), t), Tt.Exp.ins(y, Ids(w), U32.inc(t), Tt.Exp.ins(z, Ids(w), j,
                Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}))}, n, ks, xs, 1n+Exp.cost(y, Exp.cost(z, 1n+r)), v, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
              test(w, Tt.Exp.ins(y, Ids(w), U32.inc(t), Tt.Exp.ins(z, Ids(w), j, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest})), ks, xs, Exp.cost(y, Exp.cost(z, 1n+r)), t, i, v,
                Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2), Al.and.l(c3, c4 && (c5 && c6), k3),
                exp(y, w, Tt.Exp.ins(z, Ids(w), j, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}), U32.inc(t), Con{t, ks}, Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs},
                  Exp.cost(z, 1n+r), g, Al.and.l(c4, c5 && c6, k4), p2,
                  exp(z, w, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}, j, Con{a, Con{t, ks}}, Con{Sp.Lit(g), Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs}}, 1n+r, s,
                    Al.and.l(c5, c6, k5), p3,
                    choose(w, rest, ks, xs, r, u, t, a, d, U32.is_ne(v, 0), g, s, Al.and.r(c5, c6, k5),
                      (%Equal.sym(U32, Me.Pick(v, g, s), x, T.some.inj(U32, Me.Pick(v, g, s), x, q3)) : Next(w, rest, Con{u, ks}, Con{Sp.Lit(_), xs}, r); next)))))))))
    case Sh.Exp.lane{}:
      +f = Here.f(w)
      +c1 = F.New(n, F.Fix.n0(f), ks)
      +c2 = F.New(U32.inc(n), F.Fix.n0(f), Con{n, ks})
      input(w, Con{Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest}, ks, xs, 1n+r, n, Al.and.l(c1, c2, ok),
        pure(w, rest, Con{n, ks}, Con{Input(w), xs}, r, U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0], [Input(w)], Sp.Lit(F.Fix.lane(f)), Al.and.r(c1, c2, ok),
          vals => g => one(f, vals, n, Input(w), ks, xs, g), O.extract(Sp.Lit(F.Fix.lane(f)), F.Fix.more(f), Tt.Ty.word(), Ln.Code.exact(C(w))),
          forget(w, rest, ks, xs, r, U32.inc(n), n, Sp.Lit(F.Fix.lane(f)), Input(w),
            (%Equal.sym(U32, F.Fix.lane(f), x, T.some.inj(U32, F.Fix.lane(f), x, h)) : Next(w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(_), xs}, r); next))))
