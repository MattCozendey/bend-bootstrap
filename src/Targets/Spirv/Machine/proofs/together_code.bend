import Base
import ../../../../Shared/shared.bend as Sd
import ../../../../Shared/num/int.bend as I
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/shared/syntax.bend as Sx
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/shared/proofs/tree.bend as Tp
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/lane.bend as Ln
import ../../Model/shared/proofs/alone.bend as Al
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/tree.bend as Tt
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/lane.bend as L
import ../../Shader/proofs/steps.bend as Sp
import ../../Shader/proofs/facts.bend as F
import ../../Shader/proofs/env.bend as E
import ../../Shader/proofs/slots.bend as S
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/jump.bend as J
import ../../../../Shared/proofs/nums.bend as Nu
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/spot.bend as Spo
import ./together.bend as T
import ./together_step.bend as Ste
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_jump.bend as Jt

# What a piece of code touches
# ============================
#
# As ../../Shader/proofs/code.bend, and no step touches a word that is not in ts, when ts has all that Code.touches of ./together.bend says.

def subs.after(m: Maybe<&2, Me.St>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -ws: List<&2, U32>, -cs: Mm.Buffers, +ts: T.Touches(), h: Xt.Subs(T.After(m, f), ts),
  e: {m == Some{Me.St{ws, cs}} : Maybe<&2, Me.St>}) -> Xt.Subs(f(ws)(cs), ts):
  %e : Xt.Subs(T.After(_, f), ts)
  h

def subs.write(m: Maybe<&2, Mm.Buffers>, -vs: List<&2, U32>, -f: List<&2, U32> -> Mm.Buffers -> T.Touches(), -z: Mm.Buffers, +ts: T.Touches(),
  h: Xt.Subs(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, m), f), ts), e: {m == Some{z} : Maybe<&2, Mm.Buffers>}) -> Xt.Subs(f(vs)(z), ts):
  %e : Xt.Subs(T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, _), f), ts)
  h

def whole.var(+l: Ln.Lane, +c: Ln.Code, +p: U32, +s: U32, +u: Sx.Ty, -v: Maybe<&2, Sx.Val>, h: Sp.Holds(l, c, p, Sp.Var(s, u))) -> Ste.Whole(Ln.Lane.pointer(l, c, p), v):
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Sp.Var(s, u)}, h) : Ste.Whole(Maybe.bind(&2, Sx.Val, Ln.Pointer, _, y => Ln.Val.pointer(y)), v)
  Unit{}

def whole.word(+l: Ln.Lane, +c: Ln.Code, +p: U32, +x: U32, +b: U32, +j: U32, +w: Word(Nu.n32()), h: Sp.Holds(l, c, p, Sp.Spot(b, j)), g: Sp.Holds(l, c, x, Sx.Val.w32{w})) ->
  Ste.Whole(Ln.Lane.pointer(l, c, p), Ln.Lane.val(l, c, x)):
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, p), Some{Sp.Spot(b, j)}, h) : Ste.Whole(Maybe.bind(&2, Sx.Val, Ln.Pointer, _, y => Ln.Val.pointer(y)), Ln.Lane.val(l, c, x))
  %Equal.sym(Maybe<&2, Sx.Val>, Ln.Lane.val(l, c, x), Some{Sx.Val.w32{w}}, g) : Ste.Whole(Some{Ln.Pointer{Sx.Place.buffer{b, Spo.Four(j)}, Tt.Ty.word()}}, _)
  Unit{}

# As in code.bend
# ---------------

# from the start of the tail t on, when the temporaries ks have the values xs
def From(+ts: T.Touches(), +f: F.Fix, +t: Tt.Tail, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  @+vt: F.Vals() -> @+b: U32 -> Xt.Next(ts, X.Here{f, b, Tt.Tail.end(t), vs, vt, m}, Tt.Tail.code(t), ks, xs, r)

def exp(+ts: T.Touches(), e: Sh.Exp, +f: F.Fix, +n: U32, t: Tt.Tail, +ks: List<&2, U32>, +xs: List<&2, Sx.Val>, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +ok: C.Yes(X.Exp.ok(e, f, n, ks)),
  h: {Me.Exp.eval(e, F.Fix.lane(f), vs, m) == Some{x} : Maybe<&2, U32>}, +tc: Xt.Subs(T.Exp.touches(e, F.Fix.lane(f), vs, m), ts), next: From(ts, f, t, Con{Tt.Exp.id(e, F.Fix.ids(f), n), ks}, Con{Sp.Lit(x), xs}, vs, m, r)) ->
  From(ts, f, Tt.Tail.exp(e, F.Fix.ids(f), n, t), ks, xs, vs, m, X.Exp.cost(e, r)):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => b => Xt.exp(ts, e, X.Here{f, b, end, vs, vt, m}, code, n, ks, xs, r, x, ok, h, tc, next(vt)(b))

# A new value for a variable
# --------------------------

def set.go(+ts: T.Touches(), left: Nat, +f: F.Fix, +i: U32, +j: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +vt: F.Vals(), +b: U32,
  +vals: F.Vals(), +bs: Mm.Buffers, +env: X.Env(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs), +le: L.Le(1n+r, left), +ok: C.Yes(C.Vars.ok(f)),
  +s: U32, +a: F.Has(f, vals, Sh.Ids.var(F.Fix.ids(f), j), Sp.Var(s, Tt.Ty.word())), +old: U32, +o: E.Slot(vt, s, old), +g: E.Slots(F.Fix.ss(f), ws, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x))),
  +q: C.Yes(S.In(s, F.Fix.ss(f))), next: @+vt: F.Vals() -> @+b: U32 -> Xt.Next(ts, X.Here{f, b, end, ws, vt, m}, code, Nil{}, Nil{}, r)) ->
  Xt.Go(ts, X.Here{f, b, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, left, bs):
  match left:
    case 0n:
      Tp.clash(Xt.Go(ts, X.Here{f, b, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      +w : X.Here = X.Here{f, b, end, vs, vt, m}
      +w2 : X.Here = X.Here{f, b, end, ws, Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x)), m}
      Xt.goes.step(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), X.At(w, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, 1n+p), bs, X.At(w2, vals, code, p), bs,
        ({==}, (Xt.near.var(X.At(w, vals, code, p), F.Fix.c(f), Sh.Ids.var(F.Fix.ids(f), j), s, Tt.Ty.word(), True{}, False{}, ts, bs, a),
          whole.var(X.At(w, vals, code, p), F.Fix.c(f), Sh.Ids.var(F.Fix.ids(f), j), s, Tt.Ty.word(), Ln.Lane.val(X.At(w, vals, code, p), F.Fix.c(f), i), a))),
        Sp.store.var(Sh.Ids.var(F.Fix.ids(f), j), i, s, Tt.Ty.word(), Sp.Lit(old), Sp.Lit(x), X.At(w, vals, code, p), F.Fix.c(f), bs, a,
          X.top(f, i, Nil{}, Sp.Lit(x), Nil{}, vals, X.env.regs(w, [i], [Sp.Lit(x)], vals, bs, env)), o),
        next(Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(x)))(b)(vals)(bs)(p)(C.set.env(b, end, f, i, vs, ws, vt, m, Sp.Lit(x), s, vals, bs, Sp.Lit(x), env, g,
          S.apart.in(F.Fix.ss(f), 12, s, Al.and.r(S.Distinct(F.Fix.ss(f)), S.Apart(12, F.Fix.ss(f)), ok), q)))(le))

def set.put(+ts: T.Touches(), left: Nat, +f: F.Fix, +i: U32, +j: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +ws: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +vt: F.Vals(), +b: U32,
  +vals: F.Vals(), +bs: Mm.Buffers, +env: X.Env(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs), +le: L.Le(1n+r, left), +ok: C.Yes(C.Vars.ok(f)),
  h: S.Put(f, vals, vt, F.Fix.ss(f), ws, j, x), next: @+vt: F.Vals() -> @+b: U32 -> Xt.Next(ts, X.Here{f, b, end, ws, vt, m}, code, Nil{}, Nil{}, r)) ->
  Xt.Go(ts, X.Here{f, b, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, code}, left, bs):
  match h:
    case (+s, ((a, (+old, o)), (g, q))):
      set.go(ts, left, f, i, j, code, end, vs, ws, m, r, x, vt, b, vals, bs, env, le, ok, s, a, old, o, g, q, next)

# the variable j gets the value x of the temporary i
def set(+ts: T.Touches(), t: Tt.Tail, +f: F.Fix, +i: U32, +j: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +ok: C.Yes(C.Vars.ok(f)), +o: C.Yes(S.Var.ok(F.Fix.ss(f), 0, j)),
  next: Jt.Then(ts, f, t, Me.With(U32, vs, j, 0, x), m, r)) -> From(ts, f, Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), j), i, False{}}, t), [i], [Sp.Lit(x)], vs, m, 1n+r):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => b => vals => bs => left => env => le => set.put(ts, left, f, i, j, code, end, vs, Me.With(U32, vs, j, 0, x), m, r, x, vt, b, vals, bs, env, le, ok,
        S.put(f, vals, vs, vt, j, x, X.env.globals(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs, env),
          X.seen.slots(f, vs, vt, X.env.seen(X.Here{f, b, end, vs, vt, m}, [i], [Sp.Lit(x)], vals, bs, env)), o, Al.and.l(S.Distinct(F.Fix.ss(f)), S.Apart(12, F.Fix.ss(f)), ok)), next)

# A new word in a buffer
# ----------------------

def word.go(+ts: T.Touches(), left: Nat, +f: F.Fix, +p: U32, +i: U32, +i2: U32, +b: U32, +j: U32, +x: U32, +d: Mm.Buffer, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +r: Nat, +vt: F.Vals(), +q: U32, +vals: F.Vals(), +bs: Mm.Buffers,
  +env: X.Env(X.Here{f, q, end, vs, vt, m}, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], vals, bs), +le: L.Le(1n+r, left), +t: E.There(F.Fix.a(f), bs, b, j, d),
  g: {Mm.Buffers.with(Mm.Buffers.settle(bs), b, Mm.Buffer.with_word(Mm.Buffer.settle(d), j, Me.Word.of(x))) == m2 : Mm.Buffers},
  +gi: Ste.In(T.Touch{True{}, b, j}, ts), next: @+vt: F.Vals() -> @+b: U32 -> Xt.Next(ts, X.Here{f, b, end, vs, vt, m2}, code, Nil{}, Nil{}, r)) ->
  Xt.Go(ts, X.Here{f, q, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{p, i2, True{}}, code}, left, bs):
  match left:
    case 0n:
      Tp.clash(Xt.Go(ts, X.Here{f, q, end, vs, vt, m}, 1n+r, vals, Con{Sx.Ins.store{p, i2, True{}}, code}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++u:
      +w : X.Here = X.Here{f, q, end, vs, vt, m}
      +a = F.Fix.a(f)
      +ds = Mm.Buffers.with(bs, b, Al.Buffer.written_by(d, j, Me.Word.of(x), F.Fix.me(f)))
      +gs = X.env.regs(w, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], vals, bs, env)
      Xt.goes.step(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), X.At(w, vals, Con{Sx.Ins.store{p, i2, True{}}, code}, 1n+u), bs, X.At(w, vals, code, u), ds,
        ({==}, (Xt.near.word(X.At(w, vals, code, u), F.Fix.c(f), p, True{}, b, j, ts, a, bs, d, X.top(f, p, [i2, i], Sp.Spot(b, j), [Sp.Lit(x), Sp.Lit(j)], vals, gs), t, gi),
          whole.word(X.At(w, vals, code, u), F.Fix.c(f), p, i2, b, j, Me.Word.of(x), X.top(f, p, [i2, i], Sp.Spot(b, j), [Sp.Lit(x), Sp.Lit(j)], vals, gs), C.second(f, p, i2, [i], Sp.Spot(b, j), Sp.Lit(x), [Sp.Lit(j)], vals, gs)))),
        Sp.store.word(p, i2, b, j, Me.Word.of(x), d, X.At(w, vals, code, u), F.Fix.c(f), bs, a, F.Fix.n(f), F.Fix.k(f), {==},
          X.top(f, p, [i2, i], Sp.Spot(b, j), [Sp.Lit(x), Sp.Lit(j)], vals, gs), C.second(f, p, i2, [i], Sp.Spot(b, j), Sp.Lit(x), [Sp.Lit(j)], vals, gs),
          E.there.at(a, bs, b, j, d, t), E.there.own(a, bs, b, j, d, t), E.there.size(a, bs, b, j, d, t), E.there.low(a, bs, b, j, d, t)),
        next(vt)(q)(vals)(ds)(u)(C.put.env(q, end, f, vs, vt, m, m2, vals, bs, ds, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], env,
          E.mem.write(a, F.Fix.n(f), F.Fix.k(f), bs, m, b, j, x, d, m2, X.env.mem(w, [p, i2, i], [Sp.Spot(b, j), Sp.Lit(x), Sp.Lit(j)], vals, bs, env), t, g)))(le))

def put.go(+ts: T.Touches(), left: Nat, +f: F.Fix, +p: U32, +i: U32, +i2: U32, +b: U32, +j: U32, +x: U32, +code: List<&2, Sx.Ins>, +end: Sx.Term, +vs: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers,
  +r: Nat, +vt: F.Vals(), +q: U32, +vals: F.Vals(), +bs: Mm.Buffers, +env: X.Env(X.Here{f, q, end, vs, vt, m}, [i2, i], [Sp.Lit(x), Sp.Lit(j)], vals, bs), +le: L.Le(2n+r, left),
  +ok: C.Yes(F.New(p, F.Fix.n0(f), [i2, i])), +okb: C.Yes(E.Buf.ok(4n, 0, b)), +okz: C.Yes(E.Const.ok(f, 0)), h: E.Writes(F.Fix.a(f), bs, b, j, x, m2),
  +gi: Ste.In(T.Touch{True{}, b, j}, ts), next: @+vt: F.Vals() -> @+b: U32 -> Xt.Next(ts, X.Here{f, b, end, vs, vt, m2}, code, Nil{}, Nil{}, r)) ->
  Xt.Go(ts, X.Here{f, q, end, vs, vt, m}, 2n+r, vals, Con{Tt.Place.ins(b, i, F.Fix.ids(f), p), Con{Sx.Ins.store{p, i2, True{}}, code}}, left, bs):
  match h:
    case (+d, (+t, g)):
      +w : X.Here = X.Here{f, q, end, vs, vt, m}
      Xt.place(ts, w, Con{Sx.Ins.store{p, i2, True{}}, code}, [i2, i], [Sp.Lit(x), Sp.Lit(j)], 1n+r, p, i, b, j, vals, bs, left, ok, okb, okz, env, le,
        C.second(f, i2, i, Nil{}, Sp.Lit(x), Sp.Lit(j), Nil{}, vals, X.env.regs(w, [i2, i], [Sp.Lit(x), Sp.Lit(j)], vals, bs, env)), E.there.low(F.Fix.a(f), bs, b, j, d, t),
        u => e => l => word.go(ts, u, f, p, i, i2, b, j, x, d, code, end, vs, m, m2, r, vt, q, Tr.Tree.set(Sx.Val, vals, p, Sp.Spot(b, j)), bs, e, l, t, g, gi, next))

# the word j of the buffer b gets the value x: i has the value j, and i2 the value x
def put(+ts: T.Touches(), t: Tt.Tail, +f: F.Fix, +p: U32, +i: U32, +i2: U32, +b: U32, +j: U32, +x: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +m2: Mm.Buffers, +r: Nat, +ok: C.Yes(F.New(p, F.Fix.n0(f), [i2, i])),
  +okb: C.Yes(E.Buf.ok(4n, 0, b)), +okz: C.Yes(E.Const.ok(f, 0)), +h: {Me.Write(m, b, j, x) == Some{m2} : Maybe<&2, Mm.Buffers>}, +gi: Ste.In(T.Touch{True{}, b, j}, ts), next: Jt.Then(ts, f, t, vs, m2, r)) ->
  From(ts, f, Tt.Tail.con(Tt.Place.ins(b, i, F.Fix.ids(f), p), Tt.Tail.con(Sx.Ins.store{p, i2, True{}}, t)), [i2, i], [Sp.Lit(x), Sp.Lit(j)], vs, m, 2n+r):
  match t:
    case Tt.Tail{+code, +g, +end}:
      vt => q => vals => bs => left => env => le => put.go(ts, left, f, p, i, i2, b, j, x, code, end, vs, m, m2, r, vt, q, vals, bs, env, le, ok, okb, okz,
        E.writes(F.Fix.a(f), bs, m, b, j, x, m2, X.env.mem(X.Here{f, q, end, vs, vt, m}, [i2, i], [Sp.Lit(x), Sp.Lit(j)], vals, bs, env), h), gi, next)

# Blocks
# ------

# what the lane does from c on: a chain of cases starts with a jump
def Runs(+ts: T.Touches(), is_cases: Bool, +c: Sh.Code, +f: F.Fix, +n: U32, +i: U32, +k: U32, +g: U32, +j: U32, +t: Tt.Tail, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat) -> Type:
  match is_cases:
    case False{}:
      Jt.Then(ts, f, Tt.Code.body(c, F.Fix.ids(f), n, t), vs, m, r)
    case True{}:
      Jt.Jump(ts, f, C.To(c, i, k, g, j), vs, m, r)

def Done(+ts: T.Touches(), is_cases: Bool, +f: F.Fix, +g: U32, +t: Tt.Tail, +s: Me.St, +r: Nat) -> Type:
  match is_cases:
    case False{}:
      Jt.Then(ts, f, t, C.St.vs(s), C.St.bs(s), r)
    case True{}:
      Jt.Jump(ts, f, g, C.St.vs(s), C.St.bs(s), r)

# one of two jumps
def either(+ts: T.Touches(), b: Bool, -N: Type, +f: F.Fix, +yes: U32, +no: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r1: Nat, +r2: Nat, -A: Maybe<&2, Me.St>, -B: Maybe<&2, Me.St>, -s: Me.St, -TA: T.Touches(), -TB: T.Touches(), +tc: Xt.Subs(Bool.pick(T.Touches(), b, TA, TB), ts),
  h: {Bool.pick(Maybe<&2, Me.St>, b, A, B) == Some{s} : Maybe<&2, Me.St>}, x: @+p: {A == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TA, ts) -> @z: N -> Jt.Jump(ts, f, yes, vs, m, r1),
  y: @+p: {B == Some{s} : Maybe<&2, Me.St>} -> @+g: Xt.Subs(TB, ts) -> @z: N -> Jt.Jump(ts, f, no, vs, m, r2), z: N) -> Jt.Jump(ts, f, Bool.pick(U32, b, yes, no), vs, m, Nat.max(r1, r2)):
  match b:
    case True{}:
      Jt.jump.le(ts, f, yes, vs, m, r1, Nat.max(r1, r2), C.max.l(r1, r2), x(h)(tc)(z))
    case False{}:
      Jt.jump.le(ts, f, no, vs, m, r2, Nat.max(r1, r2), C.max.r(r1, r2), y(h)(tc)(z))

def St.is(+ts: T.Touches(), -f: F.Fix, -t: Tt.Tail, -r: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}, next: Jt.Then(ts, f, t, C.St.vs(s), C.St.bs(s), r)) -> Jt.Then(ts, f, t, vs, m, r):
  %Equal.sym(Me.St, Me.St{vs, m}, s, Tp.some.inj(Me.St, Me.St{vs, m}, s, h)) : Jt.Then(ts, f, t, C.St.vs(_), C.St.bs(_), r)
  next

def St.at(+ts: T.Touches(), -f: F.Fix, -g: U32, -r: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, h: {Some{Me.St{vs, m}} == Some{s} : Maybe<&2, Me.St>}, next: Jt.Jump(ts, f, g, C.St.vs(s), C.St.bs(s), r)) -> Jt.Jump(ts, f, g, vs, m, r):
  %Equal.sym(Me.St, Me.St{vs, m}, s, Tp.some.inj(Me.St, Me.St{vs, m}, s, h)) : Jt.Jump(ts, f, g, C.St.vs(_), C.St.bs(_), r)
  next

def cond(+ts: T.Touches(), +f: F.Fix, +x: U32, +yes: U32, +no: U32, +g: Sx.Merge, +b: Bool, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, next: Jt.Jump(ts, f, Bool.pick(U32, b, yes, no), vs, m, r)) ->
  From(ts, f, Tt.Tail{Nil{}, g, Sx.Term.cond{x, yes, no}}, [x], [Sx.Val.bool{b}], vs, m, 1n+r):
  vt => q => vals => bs => left => env => le => Jt.cond.go(ts, left, f, x, yes, no, b, vs, m, r, vt, q, vals, bs, env, le, next)

def switch(+ts: T.Touches(), +f: F.Fix, +x: U32, +d: U32, +cs: List<&2, Sx.Case>, +g: Sx.Merge, +k: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat,
  next: Jt.Jump(ts, f, Ln.Case.find(cs, Sd.Word.pad(Nu.n32(), Nu.n32(), Me.Word.of(k)), d), vs, m, r)) -> From(ts, f, Tt.Tail{Nil{}, g, Sx.Term.switch{x, d, cs}}, [x], [Sp.Lit(k)], vs, m, 1n+r):
  vt => q => vals => bs => left => env => le => Jt.switch.go(ts, left, f, x, d, cs, k, vs, m, r, vt, q, vals, bs, env, le, next)

# whether the word x is not 0, and a jump by that
def test(+ts: T.Touches(), +f: F.Fix, +i: U32, +n: U32, +yes: U32, +no: U32, +g: Sx.Merge, +x: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +ok: C.Yes(F.New(n, F.Fix.n0(f), [i])), +okz: C.Yes(E.Const.ok(f, 0)),
  next: Jt.Jump(ts, f, Bool.pick(U32, U32.is_ne(x, 0), yes, no), vs, m, r)) ->
  From(ts, f, Tt.Tail{[Tt.Test.ins(i, F.Fix.ids(f), n)], g, Sx.Term.cond{n, yes, no}}, [i], [Sp.Lit(x)], vs, m, 2n+r):
  vt => q => Xt.test(ts, X.Here{f, q, Sx.Term.cond{n, yes, no}, vs, vt, m}, Nil{}, Nil{}, Nil{}, 1n+r, n, i, x, ok, okz, cond(ts, f, n, yes, no, g, U32.is_ne(x, 0), vs, m, r, next)(vt)(q))

# LAW: the blocks of c do what c means, in as many steps as its cost
def code(+ts: T.Touches(), c: Sh.Code, is_cases: Bool, +f: F.Fix, +n: U32, +i: U32, +k: U32, +g: U32, +j: U32, +t: Tt.Tail, +rest: List<&2, Sx.Block>, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +r: Nat,
  +vo: C.Yes(C.Vars.ok(f)), +ok: C.Yes(C.Code.ok(c, is_cases, f, n)), h: {Me.Code.run(c, F.Fix.lane(f), k, i, vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Code.touches(c, F.Fix.lane(f), k, i, vs, m), ts), +bs: C.Placed(Tt.Code.blocks(c, F.Fix.ids(f), n, g, j, t, rest), f), next: Done(ts, is_cases, f, g, t, s, r)) -> Runs(ts, is_cases, c, f, n, i, k, g, j, t, vs, m, C.Code.cost(c, r)):
  match c is_cases:
    case Sh.Code.end{} False{}:
      St.is(ts, f, t, r, vs, m, s, h, next)
    case Sh.Code.end{} True{}:
      St.at(ts, f, g, r, vs, m, s, h, next)
    case Sh.Code.set{+v, +e, +d} False{}:
      +n2 = Tt.Exp.next(e, n)
      +a = Tt.Exp.id(e, F.Fix.ids(f), n)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = S.Var.ok(F.Fix.ss(f), 0, v)
      +c3 = C.Code.ok(d, False{}, f, n2)
      +k2 = Al.and.r(c1, c2 && c3, ok)
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.set{v, e, d}, F.Fix.ids(f), n, t), vs, m, C.Code.cost(Sh.Code.set{v, e, d}, r)), C.Eval(e, f, vs, m),
        x => Me.Code.run(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m), s, h,
        x => p => q => exp(ts, e, f, n, Tt.Tail.con(Sx.Ins.store{Sh.Ids.var(F.Fix.ids(f), v), a, False{}}, Tt.Code.body(d, F.Fix.ids(f), n2, t)), Nil{}, Nil{}, vs, m, 1n+C.Code.cost(d, r), x,
          Al.and.l(c1, c2 && c3, ok), p, Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), x => T.Code.touches(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), set(ts, Tt.Code.body(d, F.Fix.ids(f), n2, t), f, a, v, vs, m, C.Code.cost(d, r), x, vo, Al.and.l(c2, c3, k2),
            code(ts, d, False{}, f, n2, i, k, g, j, t, rest, Me.With(U32, vs, v, 0, x), m, s, r, vo, Al.and.r(c2, c3, k2), q, Xt.subs.next(C.Eval(e, f, vs, m), x => T.Code.touches(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), x => T.Code.touches(d, F.Fix.lane(f), k, i, Me.With(U32, vs, v, 0, x), m)), ts, tc), p), bs, next))))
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
      +c6 = C.Code.ok(d, False{}, f, U32.inc(p0))
      +k2 = Al.and.r(c1, c2 && (c3 && (c4 && (c5 && c6))), ok)
      +k3 = Al.and.r(c2, c3 && (c4 && (c5 && c6)), k2)
      +k4 = Al.and.r(c3, c4 && (c5 && c6), k3)
      +k5 = Al.and.r(c4, c5 && c6, k4)
      +after = Tt.Code.body(d, ids, U32.inc(p0), t)
      +tail = Tt.Tail.con(Tt.Place.ins(b, a, ids, p0), Tt.Tail.con(Sx.Ins.store{p0, a2, True{}}, after))
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, C.Code.cost(Sh.Code.put{b, y, e, d}, r)), C.Eval(y, f, vs, m),
        +v => Maybe.bind(&2, U32, Me.St, C.Eval(e, f, vs, m), x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z))), s, h,
        v => p => q => X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, C.Code.cost(Sh.Code.put{b, y, e, d}, r)), C.Eval(e, f, vs, m),
          x => Maybe.bind(&2, Mm.Buffers, Me.St, Me.Write(m, b, v, x), z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z)), s, q,
          x => p2 => q2 => X.given(Mm.Buffers, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.put{b, y, e, d}, ids, n, t), vs, m, C.Code.cost(Sh.Code.put{b, y, e, d}, r)), Me.Write(m, b, v, x),
            z => Me.Code.run(d, F.Fix.lane(f), k, i, vs, z), s, q2,
            z => p3 => q3 => exp(ts, y, f, n, Tt.Tail.exp(e, ids, n2, tail), Nil{}, Nil{}, vs, m, X.Exp.cost(e, 2n+C.Code.cost(d, r)), v, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
              Xt.subs.l(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc),
              exp(ts, e, f, n2, tail, [a], [Sp.Lit(v)], vs, m, 2n+C.Code.cost(d, r), x, Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2), p2,
                Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc)),
                put(ts, after, f, p0, a, a2, b, v, x, vs, m, z, C.Code.cost(d, r), Al.and.l(c3, c4 && (c5 && c6), k3), Al.and.l(c4, c5 && c6, k4), Al.and.l(c5, c6, k5), p3,
                  K.p2.fst(Ste.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), ts), Xt.subs.next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc)), p)),
                  code(ts, d, False{}, f, U32.inc(p0), i, k, g, j, t, rest, vs, z, s, r, vo, Al.and.r(c5, c6, k5), q3,
                    subs.write(Me.Write(m, b, v, x), vs, ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2), z, ts, Xt.subs.next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), x, ts, K.p2.snd(Ste.In(T.Touch{True{}, b, v}, ts), Xt.Subs(T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), ts), Xt.subs.next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}, v, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))}), ts, Xt.subs.r(T.Exp.touches(y, F.Fix.lane(f), vs, m), T.Both(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(y, f, vs, m), +v => Con{T.Touch{True{}, b, v}, T.Next(C.Eval(e, f, vs, m), x => T.After(Maybe.map(&2, Mm.Buffers, Me.St, cs => Me.St{vs, cs}, Me.Write(m, b, v, x)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))})), ts, tc)), p)), p2), p3), bs, next)))))))
    case Sh.Code.if{+e, +a, +b, +d} False{}:
      +ids = F.Fix.ids(f)
      +w = Tt.Exp.id(e, ids, n)
      +l = Tt.Exp.next(e, n)
      +na = U32.add(l, 4)
      +nb = Tt.Code.next(a, na)
      +nd = Tt.Code.next(b, nb)
      +z = C.Code.cost(d, r)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = F.New(U32.add(l, 3), F.Fix.n0(f), [w])
      +c3 = E.Const.ok(f, 0)
      +c4 = C.Code.ok(a, False{}, f, na)
      +c5 = C.Code.ok(b, False{}, f, nb)
      +c6 = C.Code.ok(d, False{}, f, nd)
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
      +ba = C.placed.next(f, Tt.Tail.block(U32.add(l, 1), ta), Tt.Code.blocks(a, ids, na, g, j, Tt.Tail.goto(l), r2), bs)
      +b2 = C.placed.rest(a, f, na, g, j, Tt.Tail.goto(l), r2, ba)
      +bb = C.placed.next(f, Tt.Tail.block(U32.add(l, 2), tb), Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3), b2)
      +b3 = C.placed.rest(b, f, nb, g, j, Tt.Tail.goto(l), r3, bb)
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, C.Code.cost(Sh.Code.if{e, a, b, d}, r)), C.Eval(e, f, vs, m),
        x => Me.St.then(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)),
          ws => cs => Me.Code.run(d, F.Fix.lane(f), k, i, ws, cs)), s, h,
        x => p => q => C.ran(Jt.Then(ts, f, Tt.Code.body(Sh.Code.if{e, a, b, d}, ids, n, t), vs, m, C.Code.cost(Sh.Code.if{e, a, b, d}, r)),
          Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)),
          ws => cs => Me.Code.run(d, F.Fix.lane(f), k, i, ws, cs), s, q,
          ws => cs => p2 => q2 => exp(ts, e, f, n, Tt.Tail{[Tt.Test.ins(w, ids, U32.add(l, 3))], Sx.Merge.selection{l}, Sx.Term.cond{U32.add(l, 3), U32.add(l, 1), U32.add(l, 2)}}, Nil{}, Nil{}, vs, m,
            2n+Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z)), x, Al.and.l(c1, c2 && (c3 && (c4 && (c5 && c6))), ok), p,
            Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc),
            test(ts, f, w, U32.add(l, 3), U32.add(l, 1), U32.add(l, 2), Sx.Merge.selection{l}, x, vs, m, Nat.max(C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z)), Al.and.l(c2, c3 && (c4 && (c5 && c6)), k2),
              Al.and.l(c3, c4 && (c5 && c6), k3),
              either(ts, U32.is_ne(x, 0), Jt.Jump(ts, f, l, ws, cs, z), f, U32.add(l, 1), U32.add(l, 2), vs, m, C.Code.cost(a, 1n+z), C.Code.cost(b, 1n+z), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m),
                Me.Code.run(b, F.Fix.lane(f), k, i, vs, m), Me.St{ws, cs},
                T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m),
                Xt.subs.l(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), p2,
                p3 => tg => y => Jt.jump(ts, f, U32.add(l, 1), ta, vs, m, C.Code.cost(a, 1n+z), C.placed.head(f, U32.add(l, 1), ta, Tt.Code.blocks(a, ids, na, g, j, Tt.Tail.goto(l), r2), bs),
                  code(ts, a, False{}, f, na, i, k, g, j, Tt.Tail.goto(l), r2, vs, m, Me.St{ws, cs}, 1n+z, vo, Al.and.l(c4, c5 && c6, k4), p3, tg, ba, Jt.goto(ts, f, l, ws, cs, z, y))),
                p3 => tg => y => Jt.jump(ts, f, U32.add(l, 2), tb, vs, m, C.Code.cost(b, 1n+z), C.placed.head(f, U32.add(l, 2), tb, Tt.Code.blocks(b, ids, nb, g, j, Tt.Tail.goto(l), r3), b2),
                  code(ts, b, False{}, f, nb, i, k, g, j, Tt.Tail.goto(l), r3, vs, m, Me.St{ws, cs}, 1n+z, vo, Al.and.l(c5, c6, k5), p3, tg, bb, Jt.goto(ts, f, l, ws, cs, z, y))),
                Jt.jump(ts, f, l, td, ws, cs, z, C.placed.head(f, l, td, r4, b3),
                  code(ts, d, False{}, f, nd, i, k, g, j, t, rest, ws, cs, s, r, vo, Al.and.r(c5, c6, k5), q2,
                    subs.after(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2), ws, cs, ts, Xt.subs.r(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(b, F.Fix.lane(f), k, i, vs, m)), T.After(Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(b, F.Fix.lane(f), k, i, vs, m)), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), p2), C.placed.next(f, Tt.Tail.block(l, td), r4, b3), next)))))))
    case Sh.Code.switch{+e, +cs, +d} False{}:
      +ids = F.Fix.ids(f)
      +w = Tt.Exp.id(e, ids, n)
      +l = Tt.Exp.next(e, n)
      +na = Tt.Cases.count(cs, U32.inc(l))
      +nd = Tt.Code.next(cs, na)
      +z = C.Code.cost(d, r)
      +c1 = X.Exp.ok(e, f, n, Nil{})
      +c2 = C.Code.ok(cs, True{}, f, na)
      +c3 = C.Code.ok(d, False{}, f, nd)
      +k2 = Al.and.r(c1, c2 && c3, ok)
      +td = Tt.Code.body(d, ids, nd, t)
      +r4 = Tt.Code.blocks(d, ids, nd, g, j, t, rest)
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(l, td), r4}
      +b3 = C.placed.rest(cs, f, na, l, l, t, r3, bs)
      X.given(U32, Me.St, Jt.Then(ts, f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, C.Code.cost(Sh.Code.switch{e, cs, d}, r)), C.Eval(e, f, vs, m),
        x => Me.St.then(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => ds => Me.Code.run(d, F.Fix.lane(f), k, i, ws, ds)), s, h,
        x => p => q => C.ran(Jt.Then(ts, f, Tt.Code.body(Sh.Code.switch{e, cs, d}, ids, n, t), vs, m, C.Code.cost(Sh.Code.switch{e, cs, d}, r)),
          Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => ds => Me.Code.run(d, F.Fix.lane(f), k, i, ws, ds), s, q,
          ws => ds => p2 => q2 => exp(ts, e, f, n, Tt.Tail{Nil{}, Sx.Merge.selection{l}, Sx.Term.switch{w, l, Tt.Cases.list(cs, 0, l)}}, Nil{}, Nil{}, vs, m, 1n+C.Code.cost(cs, z), x,
            Al.and.l(c1, c2 && c3, ok), p,
            Xt.subs.l(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc),
            switch(ts, f, w, l, Tt.Cases.list(cs, 0, l), Sx.Merge.selection{l}, x, vs, m, C.Code.cost(cs, z),
              code(ts, cs, True{}, f, na, 0, x, l, l, t, r3, vs, m, Me.St{ws, ds}, z, vo, Al.and.l(c2, c3, k2), p2, Xt.subs.l(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), bs,
                Jt.jump(ts, f, l, td, ws, ds, z, C.placed.head(f, l, td, r4, b3),
                  code(ts, d, False{}, f, nd, i, k, g, j, t, rest, ws, ds, s, r, vo, Al.and.r(c2, c3, k2), q2,
                    subs.after(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2), ws, ds, ts, Xt.subs.r(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)), ts, Xt.subs.next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2))), x, ts, Xt.subs.r(T.Exp.touches(e, F.Fix.lane(f), vs, m), T.Next(C.Eval(e, f, vs, m), +x => T.Both(T.Code.touches(cs, F.Fix.lane(f), x, 0, vs, m), T.After(Me.Code.run(cs, F.Fix.lane(f), x, 0, vs, m), ws => cs2 => T.Code.touches(d, F.Fix.lane(f), k, i, ws, cs2)))), ts, tc), p)), p2), C.placed.next(f, Tt.Tail.block(l, td), r4, b3), next)))))))
    case Sh.Code.case{+a, +cs} True{}:
      +ids = F.Fix.ids(f)
      +nc = Tt.Code.next(a, n)
      +c1 = C.Code.ok(a, False{}, f, n)
      +c2 = C.Code.ok(cs, True{}, f, nc)
      +ta = Tt.Code.body(a, ids, n, Tt.Tail.goto(g))
      +r2 = Tt.Code.blocks(cs, ids, nc, g, U32.inc(j), t, rest)
      +ba = C.placed.next(f, Tt.Tail.block(U32.inc(j), ta), Tt.Code.blocks(a, ids, n, g, j, Tt.Tail.goto(g), r2), bs)
      %Equal.sym(U32, C.To(Sh.Code.case{a, cs}, i, k, g, j), Bool.pick(U32, U32.is_eq(i, k), U32.inc(j), C.To(cs, U32.inc(i), k, g, U32.inc(j))), C.to.case(a, cs, i, k, g, j)) :
        Jt.Jump(ts, f, _, vs, m, Nat.max(C.Code.cost(a, 1n+r), C.Code.cost(cs, r)))
      either(ts, U32.is_eq(i, k), Jt.Jump(ts, f, g, C.St.vs(s), C.St.bs(s), r), f, U32.inc(j), C.To(cs, U32.inc(i), k, g, U32.inc(j)), vs, m, C.Code.cost(a, 1n+r), C.Code.cost(cs, r),
        Me.Code.run(a, F.Fix.lane(f), k, i, vs, m), Me.Code.run(cs, F.Fix.lane(f), k, U32.inc(i), vs, m), s, T.Code.touches(a, F.Fix.lane(f), k, i, vs, m), T.Code.touches(cs, F.Fix.lane(f), k, U32.inc(i), vs, m), tc, h,
        p => tg => y => Jt.jump(ts, f, U32.inc(j), ta, vs, m, C.Code.cost(a, 1n+r), C.placed.head(f, U32.inc(j), ta, Tt.Code.blocks(a, ids, n, g, j, Tt.Tail.goto(g), r2), bs),
          code(ts, a, False{}, f, n, i, k, g, j, Tt.Tail.goto(g), r2, vs, m, s, 1n+r, vo, Al.and.l(c1, c2, ok), p, tg, ba, Jt.goto(ts, f, g, C.St.vs(s), C.St.bs(s), r, y))),
        p => tg => y => code(ts, cs, True{}, f, nc, U32.inc(i), k, g, U32.inc(j), t, rest, vs, m, s, r, vo, Al.and.r(c1, c2, ok), p, tg, C.placed.rest(a, f, n, g, j, Tt.Tail.goto(g), r2, ba), y), next)
    case Sh.Code.set{+v, +e, +d} True{}:
      Tp.clash(Runs(ts, True{}, Sh.Code.set{v, e, d}, f, n, i, k, g, j, t, vs, m, C.Code.cost(Sh.Code.set{v, e, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.put{+v, +y, +e, +d} True{}:
      Tp.clash(Runs(ts, True{}, Sh.Code.put{v, y, e, d}, f, n, i, k, g, j, t, vs, m, C.Code.cost(Sh.Code.put{v, y, e, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.if{+e, +a, +b, +d} True{}:
      Tp.clash(Runs(ts, True{}, Sh.Code.if{e, a, b, d}, f, n, i, k, g, j, t, vs, m, C.Code.cost(Sh.Code.if{e, a, b, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.switch{+e, +cs, +d} True{}:
      Tp.clash(Runs(ts, True{}, Sh.Code.switch{e, cs, d}, f, n, i, k, g, j, t, vs, m, C.Code.cost(Sh.Code.switch{e, cs, d}, r)), Equal.sym(Bool, False{}, True{}, ok))
    case Sh.Code.case{+a, +cs} False{}:
      Tp.clash(Runs(ts, False{}, Sh.Code.case{a, cs}, f, n, i, k, g, j, t, vs, m, C.Code.cost(Sh.Code.case{a, cs}, r)), Equal.sym(Bool, False{}, True{}, ok))
