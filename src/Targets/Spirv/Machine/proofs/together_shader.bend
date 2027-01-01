import Base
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
import ../../Shader/proofs/exp.bend as X
import ../../Shader/proofs/jump.bend as J
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/proofs/shader.bend as S
import ./together.bend as T
import ./together_order.bend as Or
import ./together_exp.bend as Xt
import ./together_jump.bend as Jt
import ./together_code.bend as Ct

# What a shader touches
# =====================
#
# As ../../Shader/proofs/loop.bend and shader.bend, and no step touches a word that is not in ts, when ts has all that the shader touches.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# all that the lane n touches, when the variables are vs at the start of the shader's code
def Touched(+a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +k: Nat, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> T.Touches():
  +x = Me.Code.run(a, n, 0, 0, vs, m)
  T.Both(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(x, ws => bs => T.Loop.touches(k, t, b, n, ws, bs)),
    T.After(Me.St.then(x, ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => bs => T.Code.touches(c, n, 0, 0, ws, bs))))

def subs.nil(b: Bool, -ts: T.Touches()) -> Xt.Subs(Bool.pick(T.Touches(), b, Nil{}, Nil{}), ts):
  match b:
    case True{}:
      Unit{}
    case False{}:
      Unit{}

# The loop, and the end
# ---------------------

def head(+ts: T.Touches(), +f: F.Fix, +t: Sh.Exp, +b: Sh.Code, +h: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +ok: Lo.Yes(Lo.Loop.ok(t, b, f, h)),
  g: {Me.Exp.eval(t, F.Fix.lane(f), vs, m) == Some{x} : Maybe<&2, U32>}, +tc: Xt.Subs(T.Exp.touches(t, F.Fix.lane(f), vs, m), ts), next: Jt.Jump(ts, f, Bool.pick(U32, U32.is_ne(x, 0), U32.add(h, 1), U32.add(h, 3)), vs, m, r)) ->
  Jt.Then(ts, f, Lo.Head(t, F.Fix.ids(f), h), vs, m, X.Exp.cost(t, 2n+r)):
  +ids = F.Fix.ids(f)
  +n = U32.add(h, 4)
  +y = Tt.Exp.next(t, n)
  +i = Tt.Exp.id(t, ids, n)
  +c1 = X.Exp.ok(t, f, n, Nil{})
  +c2 = F.New(y, F.Fix.n0(f), [i])
  +c3 = E.Const.ok(f, 0)
  +c4 = C.Code.ok(b, False{}, f, U32.inc(y))
  +k2 = Al.and.r(c1, c2 && (c3 && c4), ok)
  Ct.exp(ts, t, f, n, Tt.Tail{[Tt.Test.ins(i, ids, y)], Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}, Nil{}, Nil{}, vs, m, 2n+r, x,
    Al.and.l(c1, c2 && (c3 && c4), ok), g, tc,
    Ct.test(ts, f, i, y, U32.add(h, 1), U32.add(h, 3), Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, x, vs, m, r, Al.and.l(c2, c3 && c4, k2), Al.and.l(c3, c4, Al.and.r(c2, c3 && c4, k2)), next))

# LAW: from a jump to the loop, the lane does its turns, and goes on after it
def loop(+ts: T.Touches(), k: Nat, +f: F.Fix, +t: Sh.Exp, +b: Sh.Code, +h: U32, +rest: List<&2, Sx.Block>, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +r: Nat, +vo: Lo.Yes(C.Vars.ok(f)),
  +ok: Lo.Yes(Lo.Loop.ok(t, b, f, h)), g: {Lo.Loop.run(k, t, b, F.Fix.lane(f), vs, m) == Some{s} : Maybe<&2, Me.St>},
  +tc: Xt.Subs(T.Loop.touches(k, t, b, F.Fix.lane(f), vs, m), ts), +bs: C.Placed(Lo.Loop.blocks(t, b, F.Fix.ids(f), h, rest), f),
  next: Jt.Jump(ts, f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r)) -> Jt.Jump(ts, f, h, vs, m, Lo.Loop.cost(k, t, b, r)):
  match k:
    case 0n:
      +ids = F.Fix.ids(f)
      +n = U32.add(h, 4)
      +y = Tt.Exp.next(t, n)
      +nb = U32.inc(y)
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), rest}
      +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3)
      +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 1), tb), r2}
      +b1 = C.placed.next(f, Tt.Tail.block(h, Lo.Head(t, ids, h)), r1, bs)
      +b2 = C.placed.next(f, Tt.Tail.block(U32.add(h, 1), tb), r2, b1)
      +at = C.placed.head(f, h, Lo.Head(t, ids, h), r1, bs)
      X.given(U32, Me.St, Jt.Jump(ts, f, h, vs, m, X.Exp.cost(t, 2n+r)), Me.Exp.eval(t, F.Fix.lane(f), vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, g,
        x => p => q => Jt.jump(ts, f, h, Lo.Head(t, ids, h), vs, m, X.Exp.cost(t, 2n+r), at, head(ts, f, t, b, h, vs, m, r, x, ok, p, tc,
          Ct.either(ts, U32.is_ne(x, 0), Jt.Jump(ts, f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r), f, U32.add(h, 1), U32.add(h, 3), vs, m, 0n, r, None{}, Some{Me.St{vs, m}}, s, Nil{}, Nil{}, subs.nil(U32.is_ne(x, 0), ts), q,
            e => tg => z => Tp.none.some(Jt.Jump(ts, f, U32.add(h, 1), vs, m, 0n), Me.St, s, e), e => tg => z => Ct.St.at(ts, f, U32.add(h, 3), r, vs, m, s, e, z), next))))
    case 1n++p:
      +ids = F.Fix.ids(f)
      +n = U32.add(h, 4)
      +y = Tt.Exp.next(t, n)
      +nb = U32.inc(y)
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), rest}
      +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3)
      +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 1), tb), r2}
      +b1 = C.placed.next(f, Tt.Tail.block(h, Lo.Head(t, ids, h)), r1, bs)
      +b2 = C.placed.next(f, Tt.Tail.block(U32.add(h, 1), tb), r2, b1)
      +at = C.placed.head(f, h, Lo.Head(t, ids, h), r1, bs)
      +w = Lo.Loop.cost(p, t, b, r)
      X.given(U32, Me.St, Jt.Jump(ts, f, h, vs, m, X.Exp.cost(t, 2n+Nat.max(C.Code.cost(b, 2n+w), r))), Me.Exp.eval(t, F.Fix.lane(f), vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, F.Fix.lane(f), ws, ds)), Some{Me.St{vs, m}}), s, g,
        x => e => q => Jt.jump(ts, f, h, Lo.Head(t, ids, h), vs, m, X.Exp.cost(t, 2n+Nat.max(C.Code.cost(b, 2n+w), r)), at, head(ts, f, t, b, h, vs, m, Nat.max(C.Code.cost(b, 2n+w), r), x, ok, e, Xt.subs.l(T.Exp.touches(t, F.Fix.lane(f), vs, m), T.Next(Me.Exp.eval(t, F.Fix.lane(f), vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{})), ts, tc),
          Ct.either(ts, U32.is_ne(x, 0), Jt.Jump(ts, f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r), f, U32.add(h, 1), U32.add(h, 3), vs, m, C.Code.cost(b, 2n+w), r,
            Me.St.then(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, F.Fix.lane(f), ws, ds)), Some{Me.St{vs, m}}, s, T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{},
            Xt.subs.next(Me.Exp.eval(t, F.Fix.lane(f), vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{}), x, ts, Xt.subs.r(T.Exp.touches(t, F.Fix.lane(f), vs, m), T.Next(Me.Exp.eval(t, F.Fix.lane(f), vs, m), x => Bool.pick(T.Touches(), U32.is_ne(x, 0), T.Both(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds))), Nil{})), ts, tc), e), q,
            e2 => tg => z => C.ran(Jt.Jump(ts, f, U32.add(h, 1), vs, m, C.Code.cost(b, 2n+w)), Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(p, t, b, F.Fix.lane(f), ws, ds), s, e2,
              ws => ds => e3 => e4 => Jt.jump(ts, f, U32.add(h, 1), tb, vs, m, C.Code.cost(b, 2n+w), C.placed.head(f, U32.add(h, 1), tb, r2, b1),
                Ct.code(ts, b, False{}, f, nb, 0, 0, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3, vs, m, Me.St{ws, ds}, 2n+w, vo,
                  Al.and.r(E.Const.ok(f, 0), C.Code.ok(b, False{}, f, nb), Al.and.r(F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, ids, n)]), E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, nb),
                    Al.and.r(X.Exp.ok(t, f, n, Nil{}), F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, ids, n)]) && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, nb)), ok))), e3, Xt.subs.l(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds)), ts, tg), b2,
                  Jt.goto(ts, f, U32.add(h, 2), ws, ds, 1n+w, Jt.jump(ts, f, U32.add(h, 2), Tt.Tail.goto(h), ws, ds, 1n+w,
                    C.placed.head(f, U32.add(h, 2), Tt.Tail.goto(h), rest, C.placed.rest(b, f, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3, b2)),
                    Jt.goto(ts, f, h, ws, ds, w, loop(ts, p, f, t, b, h, rest, ws, ds, s, r, vo, ok, e4, Ct.subs.after(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds), ws, ds, ts, Xt.subs.r(T.Code.touches(b, F.Fix.lane(f), 0, 0, vs, m), T.After(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => T.Loop.touches(p, t, b, F.Fix.lane(f), ws, ds)), ts, tg), e3), bs, z))))))),
            e2 => tg => z => Ct.St.at(ts, f, U32.add(h, 3), r, vs, m, s, e2, z), next))))

# The end
# -------

def leave.go(+ts: T.Touches(), left: Nat, +w: X.Here, +vals: F.Vals(), +bs: Mm.Buffers, le: L.Le(1n, left), e: {X.Here.end(w) == Sx.Term.leave{} : Sx.Term}, g: {Mm.Buffers.settle(bs) == F.Fix.t(X.Here.f(w)) : Mm.Buffers}) ->
  Xt.Go(ts, w, 1n, vals, Nil{}, left, bs):
  match left:
    case 0n:
      Tp.clash(Xt.Go(ts, w, 1n, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      ({==}, (%Equal.sym(Sx.Term, X.Here.end(w), Sx.Term.leave{}, e) :
        L.After(Ln.Lane.finish(_, F.Lane.at(X.Here.f(w), vals, X.Here.vt(w), X.Here.b(w), Nil{}, _, p), X.C(w), bs), l => ds => L.Goes(0n, X.C(w), F.Fix.t(X.Here.f(w)), l, ds), F.Fix.t(X.Here.f(w)));
      g))

# the lane ends, and leaves the buffers m
def leave(+ts: T.Touches(), +f: F.Fix, +vs: List<&2, U32>, +m: Mm.Buffers, +h: {m == F.Fix.t(f) : Mm.Buffers}) -> Jt.Then(ts, f, Tt.Tail.leave(), vs, m, 1n):
  vt => b => vals => bs => left => env => le => leave.go(ts, left, X.Here{f, b, Sx.Term.leave{}, vs, vt, m}, vals, bs, le, {==},
    Equal.trans(Mm.Buffers, Mm.Buffers.settle(bs), m, F.Fix.t(f), Lo.mem.is(F.Fix.a(f), bs, m, X.env.mem(X.Here{f, b, Sx.Term.leave{}, vs, vt, m}, Nil{}, Nil{}, vals, bs, env)), h))

# The whole shader
# ----------------

def make(+ts: T.Touches(), n: Nat, +me: Mm.Self, +c: Ln.Code, +t: Mm.Buffers, +id: U32, +nx: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +r: Nat, +p: Nat, +bs: Mm.Buffers,
  next: Or.Goes(r, c, me, ts, t, Ln.Lane{me, S.Made.vals(n, id, nx, vals), Ln.Vars{S.Made.vt(n, nx, vt), S.Made.nx(n, nx)}, Nil{}, b, rest, end, None{}, p}, bs)) ->
  Or.Goes(Nat.add(n, r), c, me, ts, t, Ln.Lane{me, vals, Ln.Vars{vt, nx}, Nil{}, b, Tt.Vars.make(n, id, rest), end, None{}, Nat.add(n, p)}, bs):
  match n:
    case 0n:
      next
    case 1n+q:
      (({==}, Unit{}), make(ts, q, me, c, t, U32.inc(id), U32.inc(nx), Tr.Tree.set(Sx.Val, vals, id, Sp.Var(nx, Tt.Ty.word())), Tr.Tree.set(Sx.Val, vt, nx, Ln.Ty.blank(Tt.Ty.to_var())), b, rest, end, r, p, bs, next))

def clear(+ts: T.Touches(), ss: List<&2, U32>, +f: F.Fix, +id: U32, +zero: U32, +vals: F.Vals(), +vt: F.Vals(), +b: U32, +rest: List<&2, Sx.Ins>, +end: Sx.Term, +r: Nat, +p: Nat, +bs: Mm.Buffers,
  +z: F.Has(f, vals, zero, Sp.Lit(0)), h: S.Ready(ss, id, f, vals, vt), next: Or.Goes(r, F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, S.Cleared(ss, vt), b, rest, end, p), bs)) ->
  Or.Goes(Nat.add(S.Count(ss), r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, vt, b, Tt.Vars.clear(S.Count(ss), id, zero, rest), end, Nat.add(S.Count(ss), p)), bs):
  match ss h:
    case Nil{} _:
      next
    case Con{+s, +more} Tuple{+a, (+o, h2)}:
      +vt2 = Tr.Tree.set(Sx.Val, vt, s, Sp.Lit(0))
      +code = Tt.Vars.clear(S.Count(more), U32.inc(id), zero, rest)
      +left = Nat.add(S.Count(more), p)
      Xt.goes.step(Nat.add(S.Count(more), r), F.Fix.c(f), F.Fix.me(f), ts, F.Fix.t(f), F.Lane.at(f, vals, vt, b, Con{Sx.Ins.store{id, zero, False{}}, code}, end, 1n+left), bs,
        F.Lane.at(f, vals, vt2, b, code, end, left), bs,
        ({==}, (Xt.near.var(F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), id, s, Tt.Ty.word(), True{}, False{}, ts, bs, a),
          Ct.whole.var(F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), id, s, Tt.Ty.word(), Ln.Lane.val(F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), zero), a))),
        Sp.store.var(id, zero, s, Tt.Ty.word(), Ln.Ty.blank(Tt.Ty.to_var()), Sp.Lit(0), F.Lane.at(f, vals, vt, b, code, end, left), F.Fix.c(f), bs, a, z, o),
        clear(ts, more, f, U32.inc(id), zero, vals, vt2, b, rest, end, r, p, bs, z, h2, next))

# The whole shader
# ----------------

# from the first instruction of the code a on
def body(+ts: T.Touches(), +f: F.Fix, +a: Sh.Code, +t: Sh.Exp, +b: Sh.Code, +c: Sh.Code, +l: U32, +k: Nat, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +ok: S.Yes(S.Shader.ok(a, t, b, c, f, l)),
  +bs: C.Placed(S.Shader.rest(a, t, b, c, F.Fix.ids(f), l), f),
  h: {Me.St.then(Me.St.then(Me.Code.run(a, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, F.Fix.lane(f), ws, ds)), ws => ds => Me.Code.run(c, F.Fix.lane(f), 0, 0, ws, ds))
    == Some{s} : Maybe<&2, Me.St>}, +e: {C.St.bs(s) == F.Fix.t(f) : Mm.Buffers},
  +tch: Xt.Subs(Touched(a, t, b, c, k, F.Fix.lane(f), vs, m), ts)) -> Jt.Then(ts, f, S.Shader.first(a, F.Fix.ids(f), l), vs, m, S.Shader.cost(a, t, b, c, k)):
  +ids = F.Fix.ids(f)
  +n = F.Fix.lane(f)
  +na = U32.inc(l)
  +h0 = Tt.Code.next(a, na)
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h0, 4)))
  +nc = Tt.Code.next(b, nb)
  +tc = Tt.Code.body(c, ids, nc, Tt.Tail.leave())
  +r5 = Tt.Code.blocks(c, ids, nc, 0, 0, Tt.Tail.leave(), Nil{})
  +r4 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 3), tc), r5}
  +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), r4}
  +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h0, 2)))
  +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h0, 2)), r3)
  +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h0, 1), tb), r2}
  +b1 = C.placed.rest(a, f, na, 0, 0, Tt.Tail.goto(h0), Lo.Loop.blocks(t, b, ids, h0, r4), bs)
  +b3 = C.placed.rest(b, f, nb, 0, 0, Tt.Tail.goto(U32.add(h0, 2)), r3,
    C.placed.next(f, Tt.Tail.block(U32.add(h0, 1), tb), r2, C.placed.next(f, Tt.Tail.block(h0, Lo.Head(t, ids, h0)), r1, b1)))
  +b4 = C.placed.next(f, Tt.Tail.block(U32.add(h0, 2), Tt.Tail.goto(h0)), r4, b3)
  +c1 = C.Vars.ok(f)
  +c2 = C.Code.ok(a, False{}, f, na)
  +c3 = Lo.Loop.ok(t, b, f, h0)
  +c4 = C.Code.ok(c, False{}, f, nc)
  +vo = Al.and.l(c1, c2 && (c3 && c4), ok)
  +k2 = Al.and.r(c1, c2 && (c3 && c4), ok)
  +k3 = Al.and.r(c2, c3 && c4, k2)
  +zc = C.Code.cost(c, 1n)
  C.ran(Jt.Then(ts, f, S.Shader.first(a, ids, l), vs, m, S.Shader.cost(a, t, b, c, k)), Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds)),
    ws => ds => Me.Code.run(c, n, 0, 0, ws, ds), s, h,
    ws => ds => p => q => C.ran(Jt.Then(ts, f, S.Shader.first(a, ids, l), vs, m, S.Shader.cost(a, t, b, c, k)), Me.Code.run(a, n, 0, 0, vs, m), ws => ds => Lo.Loop.run(k, t, b, n, ws, ds), Me.St{ws, ds}, p,
      us => cs => p2 => q2 => Ct.code(ts, a, False{}, f, na, 0, 0, 0, 0, Tt.Tail.goto(h0), Lo.Loop.blocks(t, b, ids, h0, r4), vs, m, Me.St{us, cs}, 1n+Lo.Loop.cost(k, t, b, zc), vo,
        Al.and.l(c2, c3 && c4, k2), p2, Xt.subs.l(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds))), ts, tch), bs,
        Jt.goto(ts, f, h0, us, cs, Lo.Loop.cost(k, t, b, zc), loop(ts, k, f, t, b, h0, r4, us, cs, Me.St{ws, ds}, zc, vo, Al.and.l(c3, c4, k3), q2,
          Ct.subs.after(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs), us, cs, ts, Xt.subs.l(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds)), ts, Xt.subs.r(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds))), ts, tch)), p2), b1,
          Jt.jump(ts, f, U32.add(h0, 3), tc, ws, ds, zc, C.placed.head(f, U32.add(h0, 3), tc, r5, b4),
            Ct.code(ts, c, False{}, f, nc, 0, 0, 0, 0, Tt.Tail.leave(), Nil{}, ws, ds, s, 1n, vo, Al.and.r(c3, c4, k3), q,
              Ct.subs.after(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds), ws, ds, ts, Xt.subs.r(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds)), ts, Xt.subs.r(T.Code.touches(a, n, 0, 0, vs, m), T.Both(T.After(Me.Code.run(a, n, 0, 0, vs, m), us => cs => T.Loop.touches(k, t, b, n, us, cs)), T.After(Me.St.then(Me.Code.run(a, n, 0, 0, vs, m), ws => bs => Lo.Loop.run(k, t, b, n, ws, bs)), ws => ds => T.Code.touches(c, n, 0, 0, ws, ds))), ts, tch)), p), C.placed.next(f, Tt.Tail.block(U32.add(h0, 3), tc), r5, b4),
              leave(ts, f, C.St.vs(s), C.St.bs(s), e))))))))
