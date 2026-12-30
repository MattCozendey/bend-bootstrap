import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as T
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./lane.bend as L
import ./steps.bend as Sp
import ./facts.bend as F
import ./env.bend as E
import ./slots.bend as S
import ./exp.bend as X
import ./jump.bend as J
import ../../../../Shared/proofs/nums.bend as Nu

# The blocks of a piece of code do what it means
# ==============================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# from the start of the tail t on, when the temporaries ks have the values xs
def From(+f: F.Fix, +t: Tt.Tail, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  @+vt: F.Vals() -> @+b: U32 -> X.Next(X.Here{f, b, Tt.Tail.end(t), vs, vt, m}, Tt.Tail.code(t), ks, xs, r)

def exp(e: Sh.Exp, +f: F.Fix, +n: U32, t: Tt.Tail, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +ok: Yes(X.Exp.ok(e, f, n, ks)),
  h: {Me.Exp.eval(e, F.Fix.lane(f), vs, m) == Some{x} : Maybe<&2, U32>}, next: From(f, t, Con{Tt.Exp.id(e, F.Fix.ids(f), n), ks}, Con{Sp.Lit(x), xs}, vs, m, r)) ->
  From(f, Tt.Tail.exp(e, F.Fix.ids(f), n, t), ks, xs, vs, m, X.Exp.cost(e, r)):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => b => X.exp(e, X.Here{f, b, end, vs, vt, m}, code, n, ks, xs, r, x, ok, h, next(vt)(b))

# A new value for a variable
# --------------------------

# no two variables are the same, and none is the number that the shader sees
def Vars.ok(+f: F.Fix) -> Bool:
  S.Distinct(F.Fix.ss(f)) && S.Apart(12, F.Fix.ss(f))

def set.env(-b: U32, -end: Sx.Term, +f: F.Fix, -i: U32, -vs: List<&2, U32>, +ws: List<&2, U32>, +vt: F.Vals(), -m: Mm.Buffers, +x: Sx.Val, +s: U32, -vals: F.Vals(), -bs: Mm.Buffers, -y: Sx.Val,
  h: X.Env(X.Here{f, b, end, vs, vt, m}, [i], [y], vals, bs), g: E.Slots(F.Fix.ss(f), ws, Tr.Tree.set(Sx.Val, vt, s, x)), a: {U32.is_eq(12, s) == False{} : Bool}) ->
  X.Env(X.Here{f, b, end, ws, Tr.Tree.set(Sx.Val, vt, s, x), m}, Nil{}, Nil{}, vals, bs):
  match h:
    case (((q, _), (_, l)), z):
      (((q, Unit{}), (g, (%Equal.sym(Maybe<&2, Sx.Val>, Tr.Tree.get(Sx.Val, Tr.Tree.set(Sx.Val, vt, s, x), 12), Tr.Tree.get(Sx.Val, vt, 12), T.other(Sx.Val, 12, s, x, vt, a)) :
        {_ == Some{Sx.Val.parts{Con{Sp.Lit(F.Fix.lane(f)), F.Fix.more(f)}}} : Maybe<&2, Sx.Val>}; l))), z)

def set.go(left: Nat, +f: F.Fix, +i: U32, +j: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +vt: F.Vals(), +b: U32,
  +vals: F.Vals(), +bs: Mm.Buffers, +env: X.Env(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs), +le: L.Le(1n+r, left), +ok: Yes(Vars.ok(f)),
  +s: U32, +a: F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), j), Sp.Var(s, Tt.Ty.word())), +old: U32, +o: E.Slot(vt, s, old), +g: E.Slots(F.Fix.ss(f), ws, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x))),
  +q: Yes(S.In(s, F.Fix.ss(f))), next: @+vt: F.Vals() -> @+b: U32 -> X.Next(X.Here{f, b, end, ws, vt, m}, code, Nil{}, Nil{}, r)) ->
  X.Go(X.Here{f, b, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, left, bs):
  match left:
    case 0n:
      T.clash(X.Go(X.Here{f, b, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      +w : X.Here = X.Here{f, b, end, vs, vt, m}
      +w2 : X.Here = X.Here{f, b, end, ws, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x)), m}
      L.goes.step(r, F.Fix.c(f), F.Fix.t(f), X.At(w, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, 1n+p), bs, X.At(w2, vals, code, p), bs,
        Sp.store.var(Sh.Ids.var(F.Fix.ids(f), j), i, s, Tt.Ty.word(), Sp.Lit(old), Sp.Lit(x), X.At(w, vals, code, p), F.Fix.c(f), bs, a,
          X.top(f, i, Nil{}, Sp.Lit(x), Nil{}, vals, X.env.regs(w, [i], [Sp.Lit(x)], vals, bs, env)), o),
        next(Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x)))(b)(vals)(bs)(p)(set.env(b, end, f, i, vs, ws, vt, m, Sp.Lit(x), s, vals, bs, Sp.Lit(x), env, g,
          S.apart.in(F.Fix.ss(f), 12, s, Al.and.r(S.Distinct(F.Fix.ss(f)), S.Apart(12, F.Fix.ss(f)), ok), q)))(le))

def set.put(left: Nat, +f: F.Fix, +i: U32, +j: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +vt: F.Vals(), +b: U32,
  +vals: F.Vals(), +bs: Mm.Buffers, +env: X.Env(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs), +le: L.Le(1n+r, left), +ok: Yes(Vars.ok(f)),
  h: S.Put(f, vals, vt, F.Fix.ss(f), ws, j, x), next: @+vt: F.Vals() -> @+b: U32 -> X.Next(X.Here{f, b, end, ws, vt, m}, code, Nil{}, Nil{}, r)) ->
  X.Go(X.Here{f, b, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, left, bs):
  match h:
    case (+s, ((a, (+old, o)), (g, q))):
      set.go(left, f, i, j, code, end, vs, ws, m, r, x, vt, b, vals, bs, env, le, ok, s, a, old, o, g, q, next)

# the variable j gets the value x of the temporary i
def set(t: Tt.Tail, +f: F.Fix, +i: U32, +j: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +ok: Yes(Vars.ok(f)), +o: Yes(S.Var.ok(F.Fix.ss(f), 0, j)),
  next: J.Then(f, t, Me.With(U32, vs, j, 0, x), m, r)) -> From(f, Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, t), [i], [Sp.Lit(x)], vs, m, 1n+r):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => b => vals => bs => left => env => le => set.put(left, f, i, j, code, end, vs, Me.With(U32, vs, j, 0, x), m, r, x, vt, b, vals, bs, env, le, ok,
        S.put(f, vals, vs, vt, j, x, X.env.globals(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs, env),
          X.seen.slots(f, vs, vt, X.env.seen(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs, env)), o, Al.and.l(S.Distinct(F.Fix.ss(f)), S.Apart(12, F.Fix.ss(f)), ok)), next)

# A new word in a buffer
# ----------------------

def put.env(-b: U32, -end: Sx.Term, -f: F.Fix, -vs: List<&2, U32>, -vt: F.Vals(), -m: Mm.Buffers, -m2: Mm.Buffers, -vals: F.Vals(), -bs: Mm.Buffers, -ds: Mm.Buffers, -ks: List<&2, U32>,
  -xs: List<&2, Sx.Val>, h: X.Env(X.Here{f, b, end, vs, vt, m}, ks, xs, vals, bs), g: E.Mem(F.Fix.a(f), ds, m2)) -> X.Env(X.Here{f, b, end, vs, vt, m2}, Nil{}, Nil{}, vals, ds):
  match h:
    case (((q, _), s), _):
      (((q, Unit{}), s), g)

def second(-f: F.Fix, -i: U32, -j: U32, -ks: List<&2, U32>, -x: Sx.Val, -y: Sx.Val, -xs: List<&2, Sx.Val>, -vals: F.Vals(), h: F.Regs(f, Con{i, Con{j, ks}}, Con{x, Con{y, xs}}, vals)) ->
  F.Has(f, vals, j, y):
  match h:
    case (_, (_, (a, _))):
      a

def word.go(left: Nat, +f: F.Fix, +p: U32, +i: U32, +i2: U32, +b: U32, +j: U32, +x: U32, +d: Mm.Buffer, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +r: Nat, +vt: F.Vals(), +q: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, q, end, vs, vt, m}, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], vals, bs), +le: L.Le(1n+r, left), +t: E.There(F.Fix.a(f), bs, b, j, d),
  g: {Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), j, Me.Word.of(x))) == m2 : Mm.Buffers},
  next: @+vt: F.Vals() -> @+b: U32 -> X.Next(X.Here{f, b, end, vs, vt, m2}, code, Nil{}, Nil{}, r)) ->
  X.Go(X.Here{f, q, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{p, i2, True{}}, code}, left, bs):
  match left:
    case 0n:
      T.clash(X.Go(X.Here{f, q, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{p, i2, True{}}, code}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++u:
      +w : X.Here = X.Here{f, q, end, vs, vt, m}
      +a = F.Fix.a(f)
      +ds = Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, j, Me.Word.of(x), F.Fix.me(f)))
      +gs = X.env.regs(w, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], vals, bs, env)
      L.goes.step(r, F.Fix.c(f), F.Fix.t(f), X.At(w, vals, Con{Sx.Ins.store{p, i2, True{}}, code}, 1n+u), bs, X.At(w, vals, code, u), ds,
        Sp.store.word(p, i2, b, j, Me.Word.of(x), d, X.At(w, vals, code, u), F.Fix.c(f), bs, a, F.Fix.n(f), F.Fix.k(f), {==},
          X.top(f, p, [i2, i], Sp.Spot(b, j), [Sp.Lit(x), Sp.Lit(j)], vals, gs), second(f, p, i2, [i], Sp.Spot(b, j), Sp.Lit(x), [Sp.Lit(j)], vals, gs),
          E.there.at(a, bs, b, j, d, t), E.there.own(a, bs, b, j, d, t), E.there.size(a, bs, b, j, d, t), E.there.low(a, bs, b, j, d, t)),
        next(vt)(q)(vals)(ds)(u)(put.env(q, end, f, vs, vt, m, m2, vals, bs, ds, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], env,
          E.mem.write(a, F.Fix.n(f), F.Fix.k(f), bs, m, b, j, x, d, m2, X.env.mem(w, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], vals, bs, env), t, g)))(le))

def put.go(left: Nat, +f: F.Fix, +p: U32, +i: U32, +i2: U32, +b: U32, +j: U32, +x: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +r: Nat, +vt: F.Vals(), +q: U32, +vals: F.Vals(), +bs: Mm.Buffers, +env: X.Env(X.Here{f, q, end, vs, vt, m}, [i2, i], [Sp.Lit(x), Sp.Lit(j)], vals, bs), +le: L.Le(2n+r, left),
  +ok: Yes(F.New(p, F.Fix.n0(f), [i2, i])), +okb: Yes(E.Buf.ok(4n, 0, b)), +okz: Yes(E.Const.ok(f, 0)), h: E.Writes(F.Fix.a(f), bs, b, j, x, m2),
  next: @+vt: F.Vals() -> @+b: U32 -> X.Next(X.Here{f, b, end, vs, vt, m2}, code, Nil{}, Nil{}, r)) ->
  X.Go(X.Here{f, q, end, vs, vt, m}, 2n+r, vals, Con{Tt.Place.ins(b, i, F.Fix.ids(f), p), Con{Sx.Ins.store{p, i2, True{}}, code}}, left, bs):
  match h:
    case (+d, (+t, g)):
      +w : X.Here = X.Here{f, q, end, vs, vt, m}
      X.place(w, Con{Sx.Ins.store{p, i2, True{}}, code}, [i2, i], [Sp.Lit(x), Sp.Lit(j)], 1n+r, p, i, b, j, vals, bs, left, ok, okb, okz, env, le,
        second(f, i2, i, Nil{}, Sp.Lit(x), Sp.Lit(j), Nil{}, vals, X.env.regs(w, [i2, i], [Sp.Lit(x), Sp.Lit(j)], vals, bs, env)), E.there.low(F.Fix.a(f), bs, b, j, d, t),
        u => e => l => word.go(u, f, p, i, i2, b, j, x, d, code, end, vs, m, m2, r, vt, q, Tr.Tree.set(Sx.Val, vals, p, Sp.Spot(b, j)), bs, e, l, t, g, next))

# the word j of the buffer b gets the value x: i has the value j, and i2 the value x
def put(t: Tt.Tail, +f: F.Fix, +p: U32, +i: U32, +i2: U32, +b: U32, +j: U32, +x: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers, +r: Nat, +ok: Yes(F.New(p, F.Fix.n0(f), [i2, i])),
  +okb: Yes(E.Buf.ok(4n, 0, b)), +okz: Yes(E.Const.ok(f, 0)), +h: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, next: J.Then(f, t, vs, m2, r)) ->
  From(f, Tt.Tail.con(Tt.Place.ins(b, i, F.Fix.ids(f), p), Tt.Tail.con(Sx.Ins.store{p, i2, True{}}, t)), [i2, i], [Sp.Lit(x), Sp.Lit(j)], vs, m, 2n+r):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => q => vals => bs => left => env => le => put.go(left, f, p, i, i2, b, j, x, code, end, vs, m, m2, r, vt, q, vals, bs, env, le, ok, okb, okz,
        E.writes(F.Fix.a(f), bs, m, b, j, x, m2, X.env.mem(X.Here{f, q, end, vs, vt, m}, [i2, i], [Sp.Lit(x), Sp.Lit(j)], vals, bs, env), h), next)

# Blocks
# ------

def Label(b: Sx.Block) -> U32:
  match b:
    case Sx.Block{l, _, _, _, _}:
      l

# whether the module has each block at its label
def Placed(bs: List<&2, Sx.Block>, +f: F.Fix) -> Data:
  match bs:
    case Nil{}:
      Unit
    case Con{+b, rest}:
      K.P2({Ln.Code.block(F.Fix.c(f), Label(b)) == Some{b} : Maybe<&2, Sx.Block>}, Placed(rest, f))

def placed.at(-f: F.Fix, -l: U32, t: Tt.Tail, h: {Ln.Code.block(F.Fix.c(f), Label(Tt.Tail.block(l, t))) == Some{Tt.Tail.block(l, t)} : Maybe<&2, Sx.Block>}) -> J.Block.at(f, l, t):
  match t:
    case Tt.Tail{code, g, end}:
      h

def placed.head(-f: F.Fix, -l: U32, t: Tt.Tail, -rest: List<&2, Sx.Block>, h: Placed(Con{Tt.Tail.block(l, t), rest}, f)) -> J.Block.at(f, l, t):
  match h:
    case (a, _):
      placed.at(f, l, t, a)

def placed.next(-f: F.Fix, -b: Sx.Block, -rest: List<&2, Sx.Block>, h: Placed(Con{b, rest}, f)) -> Placed(rest, f):
  match h:
    case (_, r):
      r

# the blocks after those of c
def placed.rest(c: Sh.Code, +f: F.Fix, +n: U32, +g: U32, +j: U32, +t: Tt.Tail, +rest: List<&2, Sx.Block>, h: Placed(Tt.Code.blocks(c, F.Fix.ids(f), n, g, j, t, rest), f)) -> Placed(rest, f):
  match c:
    case Sh.Code.end{}:
      h
    case Sh.Code.set{_, +e, d}:
      placed.rest(d, f, Tt.Exp.next(e, n), g, j, t, rest, h)
    case Sh.Code.put{_, +i, +e, d}:
      placed.rest(d, f, U32.inc(Tt.Exp.next(e, Tt.Exp.next(i, n))), g, j, t, rest, h)
    case Sh.Code.if{+e, +a, +b, +d}:
      +ids = F.Fix.ids(f)
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t)), Tt.Code.blocks(d, ids, nd, g, j, t, rest)}
      +r2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(l, 2), Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))), Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3)}
      placed.rest(d, f, nd, g, j, t, rest, placed.next(f, Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t)), Tt.Code.blocks(d, ids, nd, g, j, t, rest),
        placed.rest(b, f, nb, g, j, Tt.Tail.goto(l), r3, placed.next(f, Tt.Tail.block(U32.add(l, 2), Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))), Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3),
          placed.rest(a, f, na, g, j, Tt.Tail.goto(l), r2, placed.next(f, Tt.Tail.block(U32.add(l, 1), Tt.Code.body(a, ids, na, Tt.Tail.goto(l))),
            Tt.Code.blocks(a, ids, na, g, j, Tt.Tail.goto(l), r2), h))))))
    case Sh.Code.switch{+e, +cs, +d}:
      +ids = F.Fix.ids(f)
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      placed.rest(d, f, nd, g, j, t, rest, placed.next(f, Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t)), Tt.Code.blocks(d, ids, nd, g, j, t, rest),
        placed.rest(cs, f, na, l, l, t, Con{Tt.Tail.block(l, Tt.Code.body(d, ids, nd, t)), Tt.Code.blocks(d, ids, nd, g, j, t, rest)}, h)))
    case Sh.Code.case{+a, +cs}:
      +ids = F.Fix.ids(f)
      +nc = Tt.Code.next(a, n)
      placed.rest(cs, f, nc, g, U32.inc(j), t, rest, placed.rest(a, f, n, g, j, Tt.Tail.goto(g), Tt.Code.blocks(cs, ids, nc, g, U32.inc(j), t, rest),
        placed.next(f, Tt.Tail.block(U32.inc(j), Tt.Code.body(a, ids, n, Tt.Tail.goto(g))), Tt.Code.blocks(a, ids, n, g, j, Tt.Tail.goto(g),
          Tt.Code.blocks(cs, ids, nc, g, U32.inc(j), t, rest)), h)))

# Statements
# ----------

# the steps of c, then r more
def Code.cost(c: Sh.Code, +r: Nat) -> Nat:
  match c:
    case Sh.Code.end{}:
      r
    case Sh.Code.set{_, e, d}:
      X.Exp.cost(e, 1n+Code.cost(d, r))
    case Sh.Code.put{_, i, e, d}:
      X.Exp.cost(i, X.Exp.cost(e, 2n+Code.cost(d, r)))
    case Sh.Code.if{e, a, b, d}:
      +z = Code.cost(d, r)
      X.Exp.cost(e, 2n+Nat.max(Code.cost(a, 1n+z), Code.cost(b, 1n+z)))
    case Sh.Code.switch{e, cs, d}:
      X.Exp.cost(e, 1n+Code.cost(cs, Code.cost(d, r)))
    case Sh.Code.case{a, cs}:
      Nat.max(Code.cost(a, 1n+r), Code.cost(cs, r))

# whether each id is new, each constant, variable and buffer is there, and cases are in a switch only.
# is_cases: whether c is a chain of cases
def Code.ok(c: Sh.Code, is_cases: Bool, +f: F.Fix, +n: U32) -> Bool:
  match c is_cases:
    case Sh.Code.end{} _:
      True{}
    case Sh.Code.set{v, +e, d} False{}:
      X.Exp.ok(e, f, n, Nil{}) && (S.Var.ok(F.Fix.ss(f), 0, v) && Code.ok(d, False{}, f, Tt.Exp.next(e, n)))
    case Sh.Code.put{b, +i, +e, d} False{}:
      +j = Tt.Exp.next(i, n)
      +p = Tt.Exp.next(e, j)
      +a = Tt.Exp.id(i, F.Fix.ids(f), n)
      X.Exp.ok(i, f, n, Nil{}) && (X.Exp.ok(e, f, j, [a]) && (F.New(p, F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), j), a]) && (E.Buf.ok(4n, 0, b) && (E.Const.ok(f, 0) &&
        Code.ok(d, False{}, f, U32.inc(p))))))
    case Sh.Code.if{+e, +a, +b, d} False{}:
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      X.Exp.ok(e, f, n, Nil{}) && (F.New(U32.add(l, 3), F.Fix.n0(f), [Tt.Exp.id(e, F.Fix.ids(f), n)]) && (E.Const.ok(f, 0) && (Code.ok(a, False{}, f, na) &&
        (Code.ok(b, False{}, f, nb) && Code.ok(d, False{}, f, Tt.Code.next(b, nb))))))
    case Sh.Code.switch{+e, +cs, d} False{}:
      +na = Tt.Cases.count(cs, U32.inc(Tt.Exp.next(e, n)))
      X.Exp.ok(e, f, n, Nil{}) && (Code.ok(cs, True{}, f, na) && Code.ok(d, False{}, f, Tt.Code.next(cs, na)))
    case Sh.Code.case{+a, cs} True{}:
      Code.ok(a, False{}, f, n) && Code.ok(cs, True{}, f, Tt.Code.next(a, n))
    case _ _:
      False{}

def St.vs(s: Me.St) -> List<&2, U32>:
  match s:
    case Me.St{vs, _}:
      vs

def St.bs(s: Me.St) -> Mm.Buffers:
  match s:
    case Me.St{_, bs}:
      bs

# where the case with the number k is, when the first one has the number i and its label comes after j; g: where they go on
def To(cs: Sh.Code, i: U32, k: U32, g: U32, j: U32) -> U32:
  Ln.Case.find(Tt.Cases.list(cs, i, j), Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(k)), g)

# what the lane does from c on: a chain of cases starts with a jump
def Runs(is_cases: Bool, +c: Sh.Code, +f: F.Fix, +n: U32, +i: U32, +k: U32, +g: U32, +j: U32, +t: Tt.Tail, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  match is_cases:
    case False{}:
      J.Then(f, Tt.Code.body(c, F.Fix.ids(f), n, t), vs, m, r)
    case True{}:
      J.Jump(f, To(c, i, k, g, j), vs, m, r)

def Done(is_cases: Bool, +f: F.Fix, +g: U32, +t: Tt.Tail, +s: Me.St, +r: Nat) -> Type:
  match is_cases:
    case False{}:
      J.Then(f, t, St.vs(s), St.bs(s), r)
    case True{}:
      J.Jump(f, g, St.vs(s), St.bs(s), r)

# from what code that gives something had
def ran(-G: Type, m: Maybe<&2, Me.St>, -g: List<&2, U32> -> Mm.Buffers -> Maybe<&2, Me.St>, -s: Me.St, h: {Me.St.then(m, g) == Some{s} : Maybe<&2, Me.St>},
  k: @+vs: List<&2, U32> -> @+bs: Mm.Buffers -> @+p: {m == Some{Me.St{vs, bs}} : Maybe<&2, Me.St>} -> @+q: {g(vs)(bs) == Some{s} : Maybe<&2, Me.St>} -> G) -> G:
  match m:
    case None{}:
      T.none.some(G, Me.St, s, h)
    case Some{Me.St{+vs, +bs}}:
      k(vs)(bs)({==})(h)

def max.l(+a: Nat, +b: Nat) -> L.Le(a, Nat.max(a, b)):
  match a b:
    case 0n _:
      K.le.of_zero(b)
    case 1n+p 0n:
      K.le.refl(1n+p)
    case 1n+p 1n+q:
      max.l(p, q)

def max.r(+a: Nat, +b: Nat) -> L.Le(b, Nat.max(a, b)):
  match a b:
    case 0n _:
      K.le.refl(b)
    case 1n+p 0n:
      {==}
    case 1n+p 1n+q:
      max.r(p, q)

# one of two jumps
def either(b: Bool, -N: Type, +f: F.Fix, +yes: U32, +no: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r1: Nat, +r2: Nat, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -s: Me.St,
  h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @z: N -> J.Jump(f, yes, vs, m, r1),
  y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @z: N -> J.Jump(f, no, vs, m, r2), z: N) -> J.Jump(f, Bool.pick(U32, b, yes, no), vs, m, Nat.max(r1, r2)):
  match b:
    case True{}:
      J.jump.le(f, yes, vs, m, r1, Nat.max(r1, r2), max.l(r1, r2), x(h)(z))
    case False{}:
      J.jump.le(f, no, vs, m, r2, Nat.max(r1, r2), max.r(r1, r2), y(h)(z))

def case.find.pick(cs: List<&2, Sx.Case>, b: Bool, +to: U32, +w: Word(Nu.n64()), +d: U32) ->
  {Ln.Case.find.go(cs, b, to, w, d) == Bool.pick(U32, b, to, Ln.Case.find(cs, w, d)) : U32}:
  match cs b:
    case Nil{} True{}: {==}
    case Con{_, _} True{}: {==}
    case Nil{} False{}: {==}
    case Con{Sx.Case{_, _}, _} False{}: {==}

def to.case(-a: Sh.Code, +cs: Sh.Code, i: U32, +k: U32, +g: U32, +j: U32) -> {To(Sh.Code.case{a, cs}, i, k, g, j) == Bool.pick(U32, U32.is_eq(i, k), U32.inc(j), To(cs, U32.inc(i), k, g, U32.inc(j))) : U32}:
  match i:
    case U32{+w}:
      +p = I.Int.is_eq(Nu.n64(), Sd.Word.pad(Nu.n32(), Nu.n32(), w), Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(k)))
      Equal.trans(U32,
        Ln.Case.find.go(Tt.Cases.list(cs, U32.inc(U32{w}), U32.inc(j)), p, U32.inc(j), Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(k)), g),
        Bool.pick(U32, p, U32.inc(j), To(cs, U32.inc(U32{w}), k, g, U32.inc(j))),
        Bool.pick(U32, U32.is_eq(U32{w}, k), U32.inc(j), To(cs, U32.inc(U32{w}), k, g, U32.inc(j))),
        case.find.pick(Tt.Cases.list(cs, U32.inc(U32{w}), U32.inc(j)), p, U32.inc(j), Sd.Word.pad(32n, 32n, Me.Word.of(k)), g),
        Equal.cong(Bool, U32, b => Bool.pick(U32, b, U32.inc(j), To(cs, U32.inc(U32{w}), k, g, U32.inc(j))),
          p, U32.is_eq(U32{w}, k), S.case.is(U32{w}, k)))

def St.is(-f: F.Fix, -t: Tt.Tail, -r: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}, next: J.Then(f, t, St.vs(s), St.bs(s), r)) -> J.Then(f, t, vs, m, r):
  %Equal.sym(Me.St, Me.St{vs, m}, s, T.some.inj(Me.St, Me.St{vs, m}, s, h)) : J.Then(f, t, St.vs(_), St.bs(_), r)
  next

def St.at(-f: F.Fix, -g: U32, -r: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}, next: J.Jump(f, g, St.vs(s), St.bs(s), r)) -> J.Jump(f, g, vs, m, r):
  %Equal.sym(Me.St, Me.St{vs, m}, s, T.some.inj(Me.St, Me.St{vs, m}, s, h)) : J.Jump(f, g, St.vs(_), St.bs(_), r)
  next

def cond(+f: F.Fix, +x: U32, +yes: U32, +no: U32, +g: Sx.Merge, +b: Bool, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, next: J.Jump(f, Bool.pick(U32, b, yes, no), vs, m, r)) ->
  From(f, Tt.Tail{Nil{}, g, Sx.Term.cond{x, yes, no}}, [x], [Sx.Val.bool{b}], vs, m, 1n+r):
  vt => q => vals => bs => left => env => le => J.cond.go(left, f, x, yes, no, b, vs, m, r, vt, q, vals, bs, env, le, next)

def switch(+f: F.Fix, +x: U32, +d: U32, +cs: List<&2, Sx.Case>, +g: Sx.Merge, +k: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat,
  next: J.Jump(f, Ln.Case.find(cs, Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(k)), d), vs, m, r)) -> From(f, Tt.Tail{Nil{}, g, Sx.Term.switch{x, d, cs}}, [x], [Sp.Lit(k)], vs, m, 1n+r):
  vt => q => vals => bs => left => env => le => J.switch.go(left, f, x, d, cs, k, vs, m, r, vt, q, vals, bs, env, le, next)

# whether the word x is not 0, and a jump by that
def test(+f: F.Fix, +i: U32, +n: U32, +yes: U32, +no: U32, +g: Sx.Merge, +x: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +ok: Yes(F.New(n, F.Fix.n0(f), [i])), +okz: Yes(E.Const.ok(f, 0)),
  next: J.Jump(f, Bool.pick(U32, U32.is_ne(x, 0), yes, no), vs, m, r)) ->
  From(f, Tt.Tail{[Tt.Test.ins(i, F.Fix.ids(f), n)], g, Sx.Term.cond{n, yes, no}}, [i], [Sp.Lit(x)], vs, m, 2n+r):
  vt => q => X.test(X.Here{f, q, Sx.Term.cond{n, yes, no}, vs, vt, m}, Nil{}, Nil{}, Nil{}, 1n+r, n, i, x, ok, okz, cond(f, n, yes, no, g, U32.is_ne(x, 0), vs, m, r, next)(vt)(q))

def Eval(e: Sh.Exp, f: F.Fix, +vs: List<&2, U32>, +m: Mm.Buffers) -> Maybe<&2, U32>:
  Me.Exp.eval(e, F.Fix.lane(f), vs, m)

# LAW: the blocks of c do what c means, in as many steps as its cost
def code(c: Sh.Code, is_cases: Bool, +f: F.Fix, +n: U32, +i: U32, +k: U32, +g: U32, +j: U32, +t: Tt.Tail, +rest: List<&2, Sx.Block>, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +r: Nat,
  +vo: Yes(Vars.ok(f)), +ok: Yes(Code.ok(c, is_cases, f, n)), h: {Me.Code.run(c, F.Fix.lane(f), k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +bs: Placed(Tt.Code.blocks(c, F.Fix.ids(f), n, g, j, t, rest), f), next: Done(is_cases, f, g, t, s, r)) -> Runs(is_cases, c, f, n, i, k, g, j, t, vs, m, Code.cost(c, r)):
  match c is_cases:
    case Sh.Code.end{} False{}:
      St.is(f, t, r, vs, m, s, h, next)
    case Sh.Code.end{} True{}:
      St.at(f, g, r, vs, m, s, h, next)
    case Sh.Code.set{+v, +e, +d} False{}:
      +n2 = Tt.Exp.next(e, n)
      +a = Tt.Exp.id(e, F.Fix.ids(f), n)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = S.Var.ok(F.Fix.ss(f), 0, v)
      +c3 = Code.ok(d, False{}, f, n2)
      +k2 = Al.and.r(c1, c2 && c3, ok)
      X.given(U32, Me.St, J.Then(f, Tt.Code.body(Sh.Code.set{v, e, d}, F.Fix.ids(f), n, t), vs, m, Code.cost(Sh.Code.set{v, e, d}, r)), Eval(e, f, vs, m),
        x => Me.Code.run(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        x => p => q => exp(e, f, n, Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), v), a, False{}}, Tt.Code.body(d, F.Fix.ids(f), n2, t)), Nil{}, Nil{}, vs, m, 1n+Code.cost(d, r), x,
          Al.and.l(c1, c2 && c3, ok), p, set(Tt.Code.body(d, F.Fix.ids(f), n2, t), f, a, v, vs, m, Code.cost(d, r), x, vo, Al.and.l(c2, c3, k2),
            code(d, False{}, f, n2, i, k, g, j, t, rest, Me.With(U32, vs, v, 0, x), m, s, r, vo, Al.and.r(c2, c3, k2), q, bs, next))))
    case Sh.Code.put{+b, +y, +e, +d} False{}:
      +ids = F.Fix.ids(f)
      +n2 = Tt.Exp.next(y, n)
      +p0 = Tt.Exp.next(e, n2)
      +a = Tt.Exp.id(y, ids, n)
      +a2 = Tt.Exp.id(e, ids, n2)
      +c1 = X.Exp.ok(y, f, n, Nil{})
      +c2 = X.Exp.ok(e, f, n2, [a])
      +c3 = F.New(p0, F.Fix.n0(f), [a2, a])
      +c4 = E.Buf.ok(4n, 0, b)
      +c5 = E.Const.ok(f, 0)
      +c6 = Code.ok(d, False{}, f, U32.inc(p0))
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = Al.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = Al.and.r(c4, c5 && c6, k4)
      +after = Tt.Code.body(d, ids, U32.inc(p0), t)
      +tail = Tt.Tail.con(Tt.Place.ins(b, a, ids, p0), Tt.Tail.con(Sx.Ins.store{p0, a2, True{}}, after))
      X.given(U32, Me.St, J.Then(f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Code.cost(Sh.Code.put{b, y, e, d}, r)), Eval(y, f, vs, m),
        +v => Maybe.bind(&2, U32, Me.St, Eval(e, f, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z))), s, h,
        v => p => q => X.given(U32, Me.St, J.Then(f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Code.cost(Sh.Code.put{b, y, e, d}, r)), Eval(e, f, vs, m),
          x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, J.Then(f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, Code.cost(Sh.Code.put{b, y, e, d}, r)), Me.Write(m, b, v, x),
            z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z), s, q2,
            z => p3 => q3 => exp(y, f, n, Tt.Tail.exp(e, ids, n2, tail), Nil{}, Nil{}, vs, m, X.Exp.cost(e, 2n+Code.cost(d, r)), v, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
              exp(e, f, n2, tail, [a], [Sp.Lit(v)], vs, m, 2n+Code.cost(d, r), x, Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2), p2,
                put(after, f, p0, a, a2, b, v, x, vs, m, z, Code.cost(d, r), Al.and.l(c3, c4 && (c5 && c6), k3), Al.and.l(c4, c5 && c6, k4), Al.and.l(c5, c6, k5), p3,
                  code(d, False{}, f, U32.inc(p0), i, k, g, j, t, rest, vs, z, s, r, vo, Al.and.r(c5, c6, k5), q3, bs, next)))))))
    case Sh.Code.if{+e, +a, +b, +d} False{}:
      +ids = F.Fix.ids(f)
      +w = Tt.Exp.id(e, ids, n)
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +z = Code.cost(d, r)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = F.New(U32.add(l, 3), F.Fix.n0(f), [w])
      +c3 = E.Const.ok(f, 0)
      +c4 = Code.ok(a, False{}, f, na)
      +c5 = Code.ok(b, False{}, f, nb)
      +c6 = Code.ok(d, False{}, f, nd)
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = Al.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = Al.and.r(c4, c5 && c6, k4)
      +ta = Tt.Code.body(a, ids, na, Tt.Tail.goto(l))
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(l))
      +td = Tt.Code.body(d, ids, nd, t)
      +r4 = Tt.Code.blocks(d, ids, nd, g, j, t, rest)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, td), r4}
      +r2 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(l, 2), tb), Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3)}
      +ba = placed.next(f, Tt.Tail.block(U32.add(l, 1), ta), Tt.Code.blocks(a, ids, na, g, j, Tt.Tail.goto(l), r2), bs)
      +b2 = placed.rest(a, f, na, g, j, Tt.Tail.goto(l), r2, ba)
      +bb = placed.next(f, Tt.Tail.block(U32.add(l, 2), tb), Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3), b2)
      +b3 = placed.rest(b, f, nb, g, j, Tt.Tail.goto(l), r3, bb)
      X.given(U32, Me.St, J.Then(f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, Code.cost(Sh.Code.if{e, a, b, d}, r)), Eval(e, f, vs, m),
        x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)),
          ws => cs => Me.Code.run(d, F.Fix.lane(f), k, i, ws, cs)), s, h,
        x => p => q => ran(J.Then(f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, Code.cost(Sh.Code.if{e, a, b, d}, r)),
          Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)),
          ws => cs => Me.Code.run(d, F.Fix.lane(f), k, i, ws, cs), s, q,
          ws => cs => p2 => q2 => exp(e, f, n, Tt.Tail{[Tt.Test.ins(w, ids, U32.add(l, 3))], Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}, Nil{}, Nil{}, vs, m,
            2n+Nat.max(Code.cost(a, 1n+z), Code.cost(b, 1n+z)), x, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
            test(f, w, U32.add(l, 3), U32.add(l, 1), U32.add(l, 2), Sx.Merge.selection{l}, x, vs, m, Nat.max(Code.cost(a, 1n+z), Code.cost(b, 1n+z)), Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2),
              Al.and.l(c3, c4 && (c5 && c6), k3),
              either(U32.is_ne(x, 0), J.Jump(f, l, ws, cs, z), f, U32.add(l, 1), U32.add(l, 2), vs, m, Code.cost(a, 1n+z), Code.cost(b, 1n+z), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m),
                Me.Code.run(b, F.Fix.lane(f), k, i, vs, m), Me.St{ws, cs}, p2,
                p3 => y => J.jump(f, U32.add(l, 1), ta, vs, m, Code.cost(a, 1n+z), placed.head(f, U32.add(l, 1), ta, Tt.Code.blocks(a, ids, na, g, j, Tt.Tail.goto(l), r2), bs),
                  code(a, False{}, f, na, i, k, g, j, Tt.Tail.goto(l), r2, vs, m, Me.St{ws, cs}, 1n+z, vo, Al.and.l(c4, c5 && c6, k4), p3, ba, J.goto(f, l, ws, cs, z, y))),
                p3 => y => J.jump(f, U32.add(l, 2), tb, vs, m, Code.cost(b, 1n+z), placed.head(f, U32.add(l, 2), tb, Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3), b2),
                  code(b, False{}, f, nb, i, k, g, j, Tt.Tail.goto(l), r3, vs, m, Me.St{ws, cs}, 1n+z, vo, Al.and.l(c5, c6, k5), p3, bb, J.goto(f, l, ws, cs, z, y))),
                J.jump(f, l, td, ws, cs, z, placed.head(f, l, td, r4, b3),
                  code(d, False{}, f, nd, i, k, g, j, t, rest, ws, cs, s, r, vo, Al.and.r(c5, c6, k5), q2, placed.next(f, Tt.Tail.block(l, td), r4, b3), next)))))))
    case Sh.Code.switch{+e, +cs, +d} False{}:
      +ids = F.Fix.ids(f)
      +w = Tt.Exp.id(e, ids, n)
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +z = Code.cost(d, r)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = Code.ok(cs, True{}, f, na)
      +c3 = Code.ok(d, False{}, f, nd)
      +k2 = Al.and.r(c1, c2 && c3, ok)
      +td = Tt.Code.body(d, ids, nd, t)
      +r4 = Tt.Code.blocks(d, ids, nd, g, j, t, rest)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, td), r4}
      +b3 = placed.rest(cs, f, na, l, l, t, r3, bs)
      X.given(U32, Me.St, J.Then(f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, Code.cost(Sh.Code.switch{e, cs, d}, r)), Eval(e, f, vs, m),
        x => Me.St.then(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => ds => Me.Code.run(d, F.Fix.lane(f), k, i, ws, ds)), s, h,
        x => p => q => ran(J.Then(f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, Code.cost(Sh.Code.switch{e, cs, d}, r)),
          Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => ds => Me.Code.run(d, F.Fix.lane(f), k, i, ws, ds), s, q,
          ws => ds => p2 => q2 => exp(e, f, n, Tt.Tail{Nil{}, Sx.Merge.selection{l}, Sx.Term.switch{w, l, Tt.Cases.list(cs, 0, l)}}, Nil{}, Nil{}, vs, m, 1n+Code.cost(cs, z), x,
            Al.and.l(c1, c2 && c3, ok), p,
            switch(f, w, l, Tt.Cases.list(cs, 0, l), Sx.Merge.selection{l}, x, vs, m, Code.cost(cs, z),
              code(cs, True{}, f, na, 0, x, l, l, t, r3, vs, m, Me.St{ws, ds}, z, vo, Al.and.l(c2, c3, k2), p2, bs,
                J.jump(f, l, td, ws, ds, z, placed.head(f, l, td, r4, b3),
                  code(d, False{}, f, nd, i, k, g, j, t, rest, ws, ds, s, r, vo, Al.and.r(c2, c3, k2), q2, placed.next(f, Tt.Tail.block(l, td), r4, b3), next)))))))
    case Sh.Code.case{+a, +cs} True{}:
      +ids = F.Fix.ids(f)
      +nc = Tt.Code.next(a, n)
      +c1 = Code.ok(a, False{}, f, n)
      +c2 = Code.ok(cs, True{}, f, nc)
      +ta = Tt.Code.body(a, ids, n, Tt.Tail.goto(g))
      +r2 = Tt.Code.blocks(cs, ids, nc, g, U32.inc(j), t, rest)
      +ba = placed.next(f, Tt.Tail.block(U32.inc(j), ta), Tt.Code.blocks(a, ids, n, g, j, Tt.Tail.goto(g), r2), bs)
      %Equal.sym(U32, To(Sh.Code.case{a, cs}, i, k, g, j), Bool.pick(U32, U32.is_eq(i, k), U32.inc(j), To(cs, U32.inc(i), k, g, U32.inc(j))), to.case(a, cs, i, k, g, j)) :
        J.Jump(f, _, vs, m, Nat.max(Code.cost(a, 1n+r), Code.cost(cs, r)))
      either(U32.is_eq(i, k), J.Jump(f, g, St.vs(s), St.bs(s), r), f, U32.inc(j), To(cs, U32.inc(i), k, g, U32.inc(j)), vs, m, Code.cost(a, 1n+r), Code.cost(cs, r),
        Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(cs, F.Fix.lane(f), k, U32.inc(i), vs, m), s, h,
        p => y => J.jump(f, U32.inc(j), ta, vs, m, Code.cost(a, 1n+r), placed.head(f, U32.inc(j), ta, Tt.Code.blocks(a, ids, n, g, j, Tt.Tail.goto(g), r2), bs),
          code(a, False{}, f, n, i, k, g, j, Tt.Tail.goto(g), r2, vs, m, s, 1n+r, vo, Al.and.l(c1, c2, ok), p, ba, J.goto(f, g, St.vs(s), St.bs(s), r, y))),
        p => y => code(cs, True{}, f, nc, U32.inc(i), k, g, U32.inc(j), t, rest, vs, m, s, r, vo, Al.and.r(c1, c2, ok), p, placed.rest(a, f, n, g, j, Tt.Tail.goto(g), r2, ba), y), next)
    case Sh.Code.set{+v, +e, +d} True{}:
      T.clash(Runs(True{}, Sh.Code.set{v, e, d}, f, n, i, k, g, j, t, vs, m, Code.cost(Sh.Code.set{v, e, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.put{+v, +y, +e, +d} True{}:
      T.clash(Runs(True{}, Sh.Code.put{v, y, e, d}, f, n, i, k, g, j, t, vs, m, Code.cost(Sh.Code.put{v, y, e, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.if{+e, +a, +b, +d} True{}:
      T.clash(Runs(True{}, Sh.Code.if{e, a, b, d}, f, n, i, k, g, j, t, vs, m, Code.cost(Sh.Code.if{e, a, b, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.switch{+e, +cs, +d} True{}:
      T.clash(Runs(True{}, Sh.Code.switch{e, cs, d}, f, n, i, k, g, j, t, vs, m, Code.cost(Sh.Code.switch{e, cs, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.case{+a, +cs} False{}:
      T.clash(Runs(False{}, Sh.Code.case{a, cs}, f, n, i, k, g, j, t, vs, m, Code.cost(Sh.Code.case{a, cs}, r)), Equal.sym(Bool, False{}, True{}, ok))
