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
import ../../../../Shared/proofs/split.bend as By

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
    case Nil{} Con{_, _} z:
      Empty.absurd({Some{as} == Some{ws} : Maybe<&2, List<&2, Sx.Val>>}, z)
    case Con{_, _} Nil{} z:
      Empty.absurd({Ln.Lane.values(as, At(w, vals, rest, p), C(w)) == Some{ws} : Maybe<&2, List<&2, Sx.Val>>}, z)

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

def pure(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +o: Sx.Opc, +as: List<&2, U32>, +ns: List<&2, U32>, +ws: List<&2, Sx.Val>,
  +v: Sx.Val, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), a: @+vals: F.Vals() -> @h: F.Regs(Here.f(w), ks, xs, vals) -> Args(as, ws, Here.f(w), vals),
  +g: {Vl.Val.apply(o, ws, ns, t, Ln.Code.exact(C(w))) == Some{v} : Maybe<&2, Sx.Val>}, next: Next(w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Next(w, Con{Sx.Ins.pure{n, t, o, as, ns}, rest}, ks, xs, 1n+r):
  +vals => +bs => left => +env => le => ins(w, Sx.Ins.pure{n, t, o, as, ns}, rest, vals, n, v, bs, bs, r, left, le, p => Sp.pure(n, t, o, as, ns, At(w, vals, rest, p), C(w), bs, ws, v, args(as, ws, w, vals, rest, p, a(vals)(env.regs(w, ks, xs, vals, bs, env))), g), p => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(bs)(p)(env.new(w, ks, xs, vals, bs, bs, n, v, env, ok, env.mem(w, ks, xs, vals, bs, env)))(l))

# the second temporary is not used any more
def forget(-w: Here, -rest: List<&2, Sx.Ins>, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -r: Nat, -i: U32, -j: U32, -x: Sx.Val, -y: Sx.Val, next: Next(w, rest, Con{i, ks}, Con{x, xs}, r)) ->
  Next(w, rest, Con{i, Con{j, ks}}, Con{x, Con{y, xs}}, r):
  vals => bs => left => env => le => next(vals)(bs)(left)({\{Tuple: \{Tuple: \{Tuple: g => \{Tuple: a => \{Tuple: _ => t => s => m => (((g, (a, t)), s), m); \{}}; \{}}; \{}}; \{}}; \{}} : @h2: Env(w, Con{i, Con{j, ks}}, Con{x, Con{y, xs}}, vals, bs) -> Env(w, Con{i, ks}, Con{x, xs}, vals, bs)}(env))(le)

def constant(+w: Here, -rest: List<&2, Sx.Ins>, -ks: List<&2, U32>, -xs: List<&2, Sx.Val>, -r: Nat, +x: U32, +ok: Yes(E.Const.ok(Here.f(w), x)),
  next: Next(w, rest, Con{Sh.Ids.const(Ids(w), x), ks}, Con{Sp.Lit(x), xs}, r)) -> Next(w, rest, ks, xs, r):
  vals => bs => left => env => le => next(vals)(bs)(left)({\{Tuple: \{Tuple: \{Tuple: g => t => s => m => (((g, (E.const(Here.f(w), vals, x, env.globals(w, ks, xs, vals, bs, env), ok), t)), s), m); \{}}; \{}}; \{}} : @h2: Env(w, ks, xs, vals, bs) -> Env(w, Con{Sh.Ids.const(Ids(w), x), ks}, Con{Sp.Lit(x), xs}, vals, bs)}(env))(le)

# Loads of variables
# ------------------

def load.go(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +t: Sx.Ty, +i: U32, +s: U32, +u: Sx.Ty, +v: Sx.Val,
  +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), ks)), +vals: F.Vals(), +bs: Mm.Buffers, left: Nat, +env: Env(w, ks, xs, vals, bs), le: L.Le(1n+r, left),
  +a: F.Has(Here.f(w), vals, i, Sp.Var(s, u)), +g: {Tr.Tree.get(Sx.Val, Here.vt(w), s) == Some{v} : Maybe<&2, Sx.Val>}, next: Next(w, rest, Con{n, ks}, Con{v, xs}, r)) ->
  Go(w, 1n+r, vals, Con{Sx.Ins.load{n, t, i, False{}}, rest}, left, bs):
  ins(w, Sx.Ins.load{n, t, i, False{}}, rest, vals, n, v, bs, bs, r, left, le,
    p => Sp.load.var(n, t, i, s, u, v, At(w, vals, rest, p), C(w), bs, a, g),
    p => l => next(Tr.Tree.set(Sx.Val, vals, n, v))(bs)(p)(env.new(w, ks, xs, vals, bs, bs, n, v, env, ok, env.mem(w, ks, xs, vals, bs, env)))(l))

def seen.slots(-f: F.Fix, -vs: List<&2, U32>, -vt: F.Vals(), h: Seen(f, vs, vt)) -> E.Slots(F.Fix.ss(f), vs, vt):
  match h:
    case (a, _):
      a

def Input(+w: Here) -> Sx.Val:
  Sx.Val.parts{Con{Sp.Lit(F.Fix.lane(Here.f(w))), F.Fix.more(Here.f(w))}}

# Loads of buffers
# ----------------

def top(-f: F.Fix, -i: U32, -ks: List<&2, U32>, -x: Sx.Val, -xs: List<&2, Sx.Val>, -vals: F.Vals(), h: F.Regs(f, Con{i, ks}, Con{x, xs}, vals)) -> F.Has(f, vals, i, x):
  match h:
    case (_, (a, _)):
      a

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

# whether x is not 0, as a bool
def test(+w: Here, +rest: List<&2, Sx.Ins>, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +r: Nat, +n: U32, +i: U32, +x: U32, +ok: Yes(F.New(n, F.Fix.n0(Here.f(w)), Con{i, ks})),
  +okz: Yes(E.Const.ok(Here.f(w), 0)), next: Next(w, rest, Con{n, ks}, Con{Sx.Val.bool{U32.is_ne(x, 0)}, xs}, r)) ->
  Next(w, Con{Tt.Test.ins(i, Ids(w), n), rest}, Con{i, ks}, Con{Sp.Lit(x), xs}, 1n+r):
  pure(w, rest, Con{i, ks}, Con{Sp.Lit(x), xs}, r, n, Tt.Ty.bool(), Sx.Opc.INotEqual{}, [i, Sh.Ids.const(Ids(w), 0)], Nil{}, [Sp.Lit(x), Sp.Lit(0)], Sx.Val.bool{U32.is_ne(x, 0)}, ok,
    vals => g => {\{Tuple: +g2 => \{Tuple: a => _ => (a, (E.const(Here.f(w), vals, 0, g2, okz), Unit{})); \{}}; \{}} : @h2: F.Regs(Here.f(w), Con{i, ks}, Con{Sp.Lit(x), xs}, vals) -> Args([i, Sh.Ids.const(F.Fix.ids(Here.f(w)), 0)], [Sp.Lit(x), Sp.Lit(0)], Here.f(w), vals)}(g), O.not_zero(x, Tt.Ty.bool(), Ln.Code.exact(C(w))),
    forget(w, rest, ks, xs, r, n, i, Sx.Val.bool{U32.is_ne(x, 0)}, Sp.Lit(x), next))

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
      vals3 => bs => left => env => le => {\{Tuple: +s2 => \{Tuple: a5 => g3 => load.go(w, rest, ks, xs, r, n, Tt.Ty.word(), Sh.Ids.var(Ids(w), i), s2, Tt.Ty.word(), Sp.Lit(x), ok, vals3, bs, left, env, le, a5, g3, next); \{}}; \{}} : @h2: E.Home(Here.f(w), vals3, Here.vt(w), i, x) -> Go(w, 1n+r, vals3, Con{Sx.Ins.load{n, Tt.Ty.word(), Sh.Ids.var(Ids(w), i), False{}}, rest}, left, bs)}(E.var(Here.f(w), vals3, Here.vs(w), Here.vt(w), i, x, env.globals(w, ks, xs, vals3, bs, env), seen.slots(Here.f(w), Here.vs(w), Here.vt(w), env.seen(w, ks, xs, vals3, bs, env)), h))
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
        +v => p => q => exp(i, w, Con{Tt.Place.ins(b, a, Ids(w), j), Con{Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}, rest}}, n, ks, xs, 2n+r, v,
          Al.and.l(c1, c2 && (c3 && (c4 && c5)), ok), p,
          +vals5 => +bs3 => left3 => +env3 => le3 => {\{Tuple: +d2 => \{Tuple: +t3 => v3 => place(w, Con{Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}, rest}, Con{a, ks}, Con{Sp.Lit(v), xs}, 1n+r, j, a, b, v, vals5, bs3, left3, Al.and.l(c2, c3 && (c4 && c5), k2), Al.and.l(c4, c5, k4), Al.and.r(c4, c5, k4), env3, le3, top(Here.f(w), a, ks, Sp.Lit(v), xs, vals5, env.regs(w, Con{a, ks}, Con{Sp.Lit(v), xs}, vals5, bs3, env3)), E.there.low(F.Fix.a(Here.f(w)), bs3, b, v, d2, t3), q4 => +e3 => l => (+a7 = F.Fix.a(Here.f(w)); +ds = Mm.Buffers.with(bs3, b, Al.Buffer.read_by(d2, v, F.Fix.me(Here.f(w)))); +v2 = Sp.Lit(U32{Mm.Buffer.word(d2, v)}); ins(w, Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}, rest, Tr.Tree.set(Sx.Val, vals5, j, Sp.Spot(b, v)), U32.inc(j), v2, bs3, ds, r, q4, l, q22 => Sp.load.word(U32.inc(j), Tt.Ty.word(), j, b, v, d2, At(w, Tr.Tree.set(Sx.Val, vals5, j, Sp.Spot(b, v)), rest, q22), C(w), bs3, a7, F.Fix.n(Here.f(w)), F.Fix.k(Here.f(w)), {==}, top(Here.f(w), j, Con{a, ks}, Sp.Spot(b, v), Con{Sp.Lit(v), xs}, Tr.Tree.set(Sx.Val, vals5, j, Sp.Spot(b, v)), env.regs(w, Con{j, Con{a, ks}}, Con{Sp.Spot(b, v), Con{Sp.Lit(v), xs}}, Tr.Tree.set(Sx.Val, vals5, j, Sp.Spot(b, v)), bs3, e3)), E.there.at(a7, bs3, b, v, d2, t3), E.there.own(a7, bs3, b, v, d2, t3), E.there.size(a7, bs3, b, v, d2, t3), E.there.low(a7, bs3, b, v, d2, t3)), q22 => l2 => forget(w, rest, Con{a, ks}, Con{Sp.Lit(v), xs}, r, U32.inc(j), j, Sx.Val.w32{Mm.Buffer.word(d2, v)}, Sp.Spot(b, v), forget(w, rest, ks, xs, r, U32.inc(j), a, Sx.Val.w32{Mm.Buffer.word(d2, v)}, Sp.Lit(v), (%Equal.sym(U32, U32{Mm.Buffer.word(d2, v)}, x, v3) : Next(w, rest, Con{U32.inc(j), ks}, Con{Sp.Lit(_), xs}, r); next)))(Tr.Tree.set(Sx.Val, Tr.Tree.set(Sx.Val, vals5, j, Sp.Spot(b, v)), U32.inc(j), v2))(ds)(q22)(env.new(w, Con{j, Con{a, ks}}, Con{Sp.Spot(b, v), Con{Sp.Lit(v), xs}}, Tr.Tree.set(Sx.Val, vals5, j, Sp.Spot(b, v)), bs3, ds, U32.inc(j), v2, e3, Al.and.l(c3, c4 && c5, k3), E.mem.read(a7, F.Fix.n(Here.f(w)), F.Fix.k(Here.f(w)), bs3, Here.m(w), b, v, d2, env.mem(w, Con{j, Con{a, ks}}, Con{Sp.Spot(b, v), Con{Sp.Lit(v), xs}}, Tr.Tree.set(Sx.Val, vals5, j, Sp.Spot(b, v)), bs3, e3), t3)))(l2)))); \{}}; \{}} : @rd2: E.Reads(F.Fix.a(Here.f(w)), bs3, b, v, x) -> Go(w, 2n+r, vals5, Con{Tt.Place.ins(b, a, Ids(w), j), Con{Sx.Ins.load{U32.inc(j), Tt.Ty.word(), j, True{}}, rest}}, left3, bs3)}(E.reads(F.Fix.a(Here.f(w)), bs3, Here.m(w), b, v, x, env.mem(w, Con{a, ks}, Con{Sp.Lit(v), xs}, vals5, bs3, env3), q))))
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
      given(U32, U32, Next(w, Tt.Exp.ins(e, Ids(w), n, rest), ks, xs, Exp.cost(e, r)), Eval(y, w),
        +v => Maybe.bind(&2, U32, U32, Eval(z, w), g => Me.Bin.eval(o, v, g)), x, h,
        v => p => q => given(U32, U32, Next(w, Tt.Exp.ins(e, Ids(w), n, rest), ks, xs, Exp.cost(e, r)), Eval(z, w), g => Me.Bin.eval(o, v, g), x, q,
          g => p2 => q2 => exp(y, w, Tt.Exp.ins(z, Ids(w), j, Tt.Bin.ins(t, Tt.Bin.opc(o), a, d, Ids(w), u, rest)), n, ks, xs, Exp.cost(z, Bin.cost(t, r)), v, Al.and.l(c1, c2 && c3, ok), p,
            exp(z, w, Tt.Bin.ins(t, Tt.Bin.opc(o), a, d, Ids(w), u, rest), j, Con{a, ks}, Con{Sp.Lit(v), xs}, Bin.cost(t, r), g, Al.and.l(c2, c3, k2), p2,
              By.bool(t, t2 => @+e2: {Sh.Bin.is_test(o) == t2 : Bool} -> @+ok2: Yes(Bin.ok(t2, Here.f(w), u, Con{d, Con{a, ks}})) -> @next2: Next(w, rest, Con{Tt.Bin.id(t2, u), ks}, Con{Sp.Lit(x), xs}, r) -> Next(w, Tt.Bin.ins(t2, Tt.Bin.opc(o), a, d, Ids(w), u, rest), Con{d, Con{a, ks}}, Con{Sp.Lit(g), Con{Sp.Lit(v), xs}}, Bin.cost(t2, r)), +e2 => +ok2 => next2 => (+f2 = Here.f(w); +a1 = F.New(u, F.Fix.n0(f2), Con{d, Con{a, ks}}); +a2 = F.New(U32.inc(u), F.Fix.n0(f2), Con{u, Con{d, Con{a, ks}}}); +a3 = E.Const.ok(f2, 1); +a4 = E.Const.ok(f2, 0); +k22 = Al.and.r(a1, a2 && (a3 && a4), ok2); +k32 = Al.and.r(a2, a3 && a4, k22); +b2 = O.Test(o, v, g); pure(w, Con{Tt.Pure(U32.inc(u), Tt.Ty.word(), Sx.Opc.Select{}, [u, Sh.Ids.const(Ids(w), 1), Sh.Ids.const(Ids(w), 0)]), rest}, Con{d, Con{a, ks}}, Con{Sp.Lit(g), Con{Sp.Lit(v), xs}}, 1n+r, u, Tt.Ty.bool(), Tt.Bin.opc(o), [a, d], Nil{}, [Sp.Lit(v), Sp.Lit(g)], Sx.Val.bool{b2}, Al.and.l(a1, a2 && (a3 && a4), ok2), vals2 => g2 => two(f2, vals2, a, d, Sp.Lit(v), Sp.Lit(g), ks, xs, g2), Equal.trans(Maybe<&2, Sx.Val>, Vl.Val.apply(Tt.Bin.opc(o), [Sp.Lit(v), Sp.Lit(g)], Nil{}, Tt.Ty.bool(), Ln.Code.exact(C(w))), O.Gives(Sh.Bin.is_test(o), o, v, g), Some{Sx.Val.bool{b2}}, O.bin(o, v, g, Tt.Ty.bool(), Ln.Code.exact(C(w))), (%Equal.sym(Bool, Sh.Bin.is_test(o), True{}, e2) : {O.Gives(_, o, v, g) == Some{Sx.Val.bool{b2}} : Maybe<&2, Sx.Val>}; {==})), pure(w, rest, Con{u, Con{d, Con{a, ks}}}, Con{Sx.Val.bool{b2}, Con{Sp.Lit(g), Con{Sp.Lit(v), xs}}}, r, U32.inc(u), Tt.Ty.word(), Sx.Opc.Select{}, [u, Sh.Ids.const(Ids(w), 1), Sh.Ids.const(Ids(w), 0)], Nil{}, [Sx.Val.bool{b2}, Sp.Lit(1), Sp.Lit(0)], Sp.Lit(Me.Bit(b2)), Al.and.l(a2, a3 && a4, k22), +vals2 => g2 => {\{Tuple: +g4 => \{Tuple: a8 => _ => (a8, (E.const(f2, vals2, 1, g4, Al.and.l(a3, a4, k32)), (E.const(f2, vals2, 0, g4, Al.and.r(a3, a4, k32)), Unit{}))); \{}}; \{}} : @h4: F.Regs(f2, Con{u, Con{d, Con{a, ks}}}, Con{Sx.Val.bool{b2}, Con{Sp.Lit(g), Con{Sp.Lit(v), xs}}}, vals2) -> Args([u, Sh.Ids.const(F.Fix.ids(f2), 1), Sh.Ids.const(F.Fix.ids(f2), 0)], [Sx.Val.bool{b2}, Sp.Lit(1), Sp.Lit(0)], f2, vals2)}(g2), O.select(b2, 1, 0, Tt.Ty.word(), Ln.Code.exact(C(w))), forget(w, rest, Con{d, Con{a, ks}}, Con{Sp.Lit(g), Con{Sp.Lit(v), xs}}, r, U32.inc(u), u, Sp.Lit(Me.Bit(b2)), Sx.Val.bool{b2}, forget(w, rest, Con{a, ks}, Con{Sp.Lit(v), xs}, r, U32.inc(u), d, Sp.Lit(Me.Bit(b2)), Sp.Lit(g), forget(w, rest, ks, xs, r, U32.inc(u), a, Sp.Lit(Me.Bit(b2)), Sp.Lit(v), (%T.some.inj(U32, x, Me.Bit(b2), Equal.trans(Maybe<&2, U32>, Some{x}, Me.Bin.eval(o, v, g), Some{Me.Bit(b2)}, Equal.sym(Maybe<&2, U32>, Me.Bin.eval(o, v, g), Some{x}, q2), O.test(o, v, g, e2))) : Next(w, rest, Con{U32.inc(u), ks}, Con{Sp.Lit(_), xs}, r); next2))))))), +e2 => +ok2 => next2 => pure(w, rest, Con{d, Con{a, ks}}, Con{Sp.Lit(g), Con{Sp.Lit(v), xs}}, r, u, Tt.Ty.word(), Tt.Bin.opc(o), [a, d], Nil{}, [Sp.Lit(v), Sp.Lit(g)], Sp.Lit(x), ok2, vals2 => g2 => two(Here.f(w), vals2, a, d, Sp.Lit(v), Sp.Lit(g), ks, xs, g2), Equal.trans(Maybe<&2, Sx.Val>, Vl.Val.apply(Tt.Bin.opc(o), [Sp.Lit(v), Sp.Lit(g)], Nil{}, Tt.Ty.word(), Ln.Code.exact(C(w))), O.Gives(Sh.Bin.is_test(o), o, v, g), Some{Sp.Lit(x)}, O.bin(o, v, g, Tt.Ty.word(), Ln.Code.exact(C(w))), (%Equal.sym(Bool, Sh.Bin.is_test(o), False{}, e2) : {O.Gives(_, o, v, g) == Some{Sp.Lit(x)} : Maybe<&2, Sx.Val>}; Equal.cong(Maybe<&2, U32>, Maybe<&2, Sx.Val>, m => O.Lits(m), Me.Bin.eval(o, v, g), Some{x}, q2))), forget(w, rest, Con{a, ks}, Con{Sp.Lit(v), xs}, r, u, d, Sp.Lit(x), Sp.Lit(g), forget(w, rest, ks, xs, r, u, a, Sp.Lit(x), Sp.Lit(v), next2))))({==})(Al.and.r(c2, c3, k2))(next)))))
    case Sh.Exp.ones{+y}:
      +f = Here.f(w)
      +a = Tt.Exp.id(y, Ids(w), n)
      +j = Tt.Exp.next(y, n)
      +c1 = Exp.ok(y, f, n, ks)
      +c2 = F.New(j, F.Fix.n0(f), Con{a, ks})
      given(U32, U32, Next(w, Tt.Exp.ins(e, Ids(w), n, rest), ks, xs, Exp.cost(y, 1n+r)), Eval(y, w), v => Some{Me.Ones(v)}, x, h,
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
      given(U32, U32, Next(w, Tt.Exp.ins(e, Ids(w), n, rest), ks, xs, Exp.cost(e, r)), Eval(c, w),
        +v => Maybe.bind(&2, U32, U32, Eval(y, w), +g => Maybe.bind(&2, U32, U32, Eval(z, w), s => Some{Me.Pick(v, g, s)})), x, h,
        +v => p => q => given(U32, U32, Next(w, Tt.Exp.ins(e, Ids(w), n, rest), ks, xs, Exp.cost(e, r)), Eval(y, w),
          +g => Maybe.bind(&2, U32, U32, Eval(z, w), s => Some{Me.Pick(v, g, s)}), x, q,
          +g => p2 => q2 => given(U32, U32, Next(w, Tt.Exp.ins(e, Ids(w), n, rest), ks, xs, Exp.cost(e, r)), Eval(z, w), s => Some{Me.Pick(v, g, s)}, x, q2,
            +s => p3 => q3 => exp(c, w, Con{Tt.Test.ins(i, Ids(w), t), Tt.Exp.ins(y, Ids(w), U32.inc(t), Tt.Exp.ins(z, Ids(w), j,
                Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}))}, n, ks, xs, 1n+Exp.cost(y, Exp.cost(z, 1n+r)), v, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
              test(w, Tt.Exp.ins(y, Ids(w), U32.inc(t), Tt.Exp.ins(z, Ids(w), j, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest})), ks, xs, Exp.cost(y, Exp.cost(z, 1n+r)), t, i, v,
                Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2), Al.and.l(c3, c4 && (c5 && c6), k3),
                exp(y, w, Tt.Exp.ins(z, Ids(w), j, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}), U32.inc(t), Con{t, ks}, Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs},
                  Exp.cost(z, 1n+r), g, Al.and.l(c4, c5 && c6, k4), p2,
                  exp(z, w, Con{Tt.Pure(u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d]), rest}, j, Con{a, Con{t, ks}}, Con{Sp.Lit(g), Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs}}, 1n+r, s,
                    Al.and.l(c5, c6, k5), p3,
                    (+v4 = Sp.Lit(Bool.pick(U32, U32.is_ne(v, 0), g, s)); pure(w, rest, Con{d, Con{a, Con{t, ks}}}, Con{Sp.Lit(s), Con{Sp.Lit(g), Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs}}}, r, u, Tt.Ty.word(), Sx.Opc.Select{}, [t, a, d], Nil{}, [Sx.Val.bool{U32.is_ne(v, 0)}, Sp.Lit(g), Sp.Lit(s)], v4, Al.and.r(c5, c6, k5), vals6 => g5 => {\{Tuple: _ => \{Tuple: c7 => \{Tuple: b22 => \{Tuple: a9 => _ => (a9, (b22, (c7, Unit{}))); \{}}; \{}}; \{}}; \{}} : @h23: F.Regs(Here.f(w), Con{d, Con{a, Con{t, ks}}}, Con{Sp.Lit(s), Con{Sp.Lit(g), Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs}}}, vals6) -> Args([t, a, d], [Sx.Val.bool{U32.is_ne(v, 0)}, Sp.Lit(g), Sp.Lit(s)], Here.f(w), vals6)}(g5), O.select(U32.is_ne(v, 0), g, s, Tt.Ty.word(), Ln.Code.exact(C(w))), forget(w, rest, Con{a, Con{t, ks}}, Con{Sp.Lit(g), Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs}}, r, u, d, v4, Sp.Lit(s), forget(w, rest, Con{t, ks}, Con{Sx.Val.bool{U32.is_ne(v, 0)}, xs}, r, u, a, v4, Sp.Lit(g), forget(w, rest, ks, xs, r, u, t, v4, Sx.Val.bool{U32.is_ne(v, 0)}, (%Equal.sym(U32, Me.Pick(v, g, s), x, T.some.inj(U32, Me.Pick(v, g, s), x, q3)) : Next(w, rest, Con{u, ks}, Con{Sp.Lit(_), xs}, r); next)))))))))))))
    case Sh.Exp.lane{}:
      +f = Here.f(w)
      +c1 = F.New(n, F.Fix.n0(f), ks)
      +c2 = F.New(U32.inc(n), F.Fix.n0(f), Con{n, ks})
      vals4 => bs2 => left2 => env2 => le2 => load.go(w, Con{Sx.Ins.pure{U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0]}, rest}, ks, xs, 1n+r, n, Tt.Ty.three(), 12, 12, Tt.Ty.three(), Input(w), Al.and.l(c1, c2, ok), vals4, bs2, left2, env2, le2, {\{Tuple: _ => \{Tuple: _ => \{Tuple: a6 => _ => a6; \{}}; \{}}; \{}} : @h3: F.Globals(Here.f(w), vals4) -> F.Has(Here.f(w), vals4, 12, Sp.Var(12, Tt.Ty.three()))}(env.globals(w, ks, xs, vals4, bs2, env2)), {\{Tuple: _ => b3 => b3; \{}} : @h22: Seen(Here.f(w), Here.vs(w), Here.vt(w)) -> {Tr.Tree.get(Sx.Val, Here.vt(w), 12) == Some{Sx.Val.parts{Con{Sp.Lit(F.Fix.lane(Here.f(w))), F.Fix.more(Here.f(w))}}} : Maybe<&2, Sx.Val>}}(env.seen(w, ks, xs, vals4, bs2, env2)), pure(w, rest, Con{n, ks}, Con{Input(w), xs}, r, U32.inc(n), Tt.Ty.word(), Sx.Opc.CompositeExtract{}, [n], [0], [Input(w)], Sp.Lit(F.Fix.lane(f)), Al.and.r(c1, c2, ok), vals => g => one(f, vals, n, Input(w), ks, xs, g), O.extract(Sp.Lit(F.Fix.lane(f)), F.Fix.more(f), Tt.Ty.word(), Ln.Code.exact(C(w))), forget(w, rest, ks, xs, r, U32.inc(n), n, Sp.Lit(F.Fix.lane(f)), Input(w), (%Equal.sym(U32, F.Fix.lane(f), x, T.some.inj(U32, F.Fix.lane(f), x, h)) : Next(w, rest, Con{U32.inc(n), ks}, Con{Sp.Lit(_), xs}, r); next))))
