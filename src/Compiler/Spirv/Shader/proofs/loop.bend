import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Spirv/shared/shared/syntax.bend as Sx
import ../../../../Spirv/shared/shared/tree.bend as Tr
import ../../../../Spirv/shared/shared/proofs/tree.bend as T
import ../../../../Spirv/shared/memory.bend as Mm
import ../../../../Spirv/shared/lane.bend as Ln
import ../../../../Spirv/shared/proofs/alone.bend as Al
import ../impl.bend as Sh
import ./tree.bend as Tt
import ./meaning.bend as Me
import ./lane.bend as L
import ./facts.bend as F
import ./env.bend as E
import ./exp.bend as X
import ./jump.bend as J
import ./code.bend as C

# The loop of a shader, and its end
# =================================

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# what the loop gives when it ends after k turns at most: as long as t is not 0, b
def Loop.run(k: Nat, +t: Sh.Exp, +b: Sh.Code, +n: U32, +vs: List<&2, U32>, +m: Mm.Buffers) -> Maybe<&2, Me.St>:
  match k:
    case 0n:
      Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, n, vs, m), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}))
    case 1n+p:
      Maybe.bind(&2, U32, Me.St, Me.Exp.eval(t, n, vs, m), x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0),
        Me.St.then(Me.Code.run(b, n, 0, 0, vs, m), ws => ds => Loop.run(p, t, b, n, ws, ds)), Some{Me.St{vs, m}}))

def Loop.cost(k: Nat, +t: Sh.Exp, +b: Sh.Code, +r: Nat) -> Nat:
  match k:
    case 0n:
      X.Exp.cost(t, 2n+Nat.max(0n, r))
    case 1n+p:
      X.Exp.cost(t, 2n+Nat.max(C.Code.cost(b, 2n+Loop.cost(p, t, b, r)), r))

# the block that asks for another turn, but for its label
def Head(+t: Sh.Exp, +ids: Sh.Ids, +h: U32) -> Tt.Tail:
  +n = U32.add(h, 4)
  +y = Tt.Exp.next(t, n)
  Tt.Tail{Tt.Exp.ins(t, ids, n, [Tt.Test.ins(Tt.Exp.id(t, ids, n), ids, y)]), Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}

# the ids of the loop with the label h, and its blocks: rest comes after them
def Loop.ok(+t: Sh.Exp, +b: Sh.Code, +f: F.Fix, +h: U32) -> Bool:
  +n = U32.add(h, 4)
  +y = Tt.Exp.next(t, n)
  X.Exp.ok(t, f, n, Nil{}) && (F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, F.Fix.ids(f), n)]) && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, U32.inc(y))))

def Loop.blocks(+t: Sh.Exp, +b: Sh.Code, +ids: Sh.Ids, +h: U32, rest: List<&2, Sx.Block>) -> List<&2, Sx.Block>:
  +nb = U32.inc(Tt.Exp.next(t, U32.add(h, 4)))
  Con{Tt.Tail.block(h, Head(t, ids, h)), Con{Tt.Tail.block(U32.add(h, 1), Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))),
    Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), rest})}}

def head(+f: F.Fix, +t: Sh.Exp, +b: Sh.Code, +h: U32, +vs: List<&2, U32>, +m: Mm.Buffers, +r: Nat, +x: U32, +ok: Yes(Loop.ok(t, b, f, h)),
  g: {Me.Exp.eval(t, F.Fix.lane(f), vs, m) == Some{x} : Maybe<&2, U32>}, next: J.Jump(f, Bool.pick(U32, U32.is_ne(x, 0), U32.add(h, 1), U32.add(h, 3)), vs, m, r)) ->
  J.Then(f, Head(t, F.Fix.ids(f), h), vs, m, X.Exp.cost(t, 2n+r)):
  +ids = F.Fix.ids(f)
  +n = U32.add(h, 4)
  +y = Tt.Exp.next(t, n)
  +i = Tt.Exp.id(t, ids, n)
  +c1 = X.Exp.ok(t, f, n, Nil{})
  +c2 = F.New(y, F.Fix.n0(f), [i])
  +c3 = E.Const.ok(f, 0)
  +c4 = C.Code.ok(b, False{}, f, U32.inc(y))
  +k2 = Al.and.r(c1, c2 && (c3 && c4), ok)
  C.exp(t, f, n, Tt.Tail{[Tt.Test.ins(i, ids, y)], Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, Sx.Term.cond{y, U32.add(h, 1), U32.add(h, 3)}}, Nil{}, Nil{}, vs, m, 2n+r, x,
    Al.and.l(c1, c2 && (c3 && c4), ok), g,
    C.test(f, i, y, U32.add(h, 1), U32.add(h, 3), Sx.Merge.loop{U32.add(h, 3), U32.add(h, 2)}, x, vs, m, r, Al.and.l(c2, c3 && c4, k2), Al.and.l(c3, c4, Al.and.r(c2, c3 && c4, k2)), next))

# LAW: from a jump to the loop, the lane does its turns, and goes on after it
def loop(k: Nat, +f: F.Fix, +t: Sh.Exp, +b: Sh.Code, +h: U32, +rest: List<&2, Sx.Block>, +vs: List<&2, U32>, +m: Mm.Buffers, +s: Me.St, +r: Nat, +vo: Yes(C.Vars.ok(f)),
  +ok: Yes(Loop.ok(t, b, f, h)), g: {Loop.run(k, t, b, F.Fix.lane(f), vs, m) == Some{s} : Maybe<&2, Me.St>}, +bs: C.Placed(Loop.blocks(t, b, F.Fix.ids(f), h, rest), f),
  next: J.Jump(f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r)) -> J.Jump(f, h, vs, m, Loop.cost(k, t, b, r)):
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
      +b1 = C.placed.next(f, Tt.Tail.block(h, Head(t, ids, h)), r1, bs)
      +b2 = C.placed.next(f, Tt.Tail.block(U32.add(h, 1), tb), r2, b1)
      +at = C.placed.head(f, h, Head(t, ids, h), r1, bs)
      X.given(U32, Me.St, J.Jump(f, h, vs, m, X.Exp.cost(t, 2n+r)), Me.Exp.eval(t, F.Fix.lane(f), vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), None{}, Some{Me.St{vs, m}}), s, g,
        x => p => q => J.jump(f, h, Head(t, ids, h), vs, m, X.Exp.cost(t, 2n+r), at, head(f, t, b, h, vs, m, r, x, ok, p,
          C.either(U32.is_ne(x, 0), J.Jump(f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r), f, U32.add(h, 1), U32.add(h, 3), vs, m, 0n, r, None{}, Some{Me.St{vs, m}}, s, q,
            e => z => T.none.some(J.Jump(f, U32.add(h, 1), vs, m, 0n), Me.St, s, e), e => z => C.St.at(f, U32.add(h, 3), r, vs, m, s, e, z), next))))
    case 1n++p:
      +ids = F.Fix.ids(f)
      +n = U32.add(h, 4)
      +y = Tt.Exp.next(t, n)
      +nb = U32.inc(y)
      +tb = Tt.Code.body(b, ids, nb, Tt.Tail.goto(U32.add(h, 2)))
      +r3 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 2), Tt.Tail.goto(h)), rest}
      +r2 = Tt.Code.blocks(b, ids, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3)
      +r1 : List<&2, Sx.Block> = Con{Tt.Tail.block(U32.add(h, 1), tb), r2}
      +b1 = C.placed.next(f, Tt.Tail.block(h, Head(t, ids, h)), r1, bs)
      +b2 = C.placed.next(f, Tt.Tail.block(U32.add(h, 1), tb), r2, b1)
      +at = C.placed.head(f, h, Head(t, ids, h), r1, bs)
      +w = Loop.cost(p, t, b, r)
      X.given(U32, Me.St, J.Jump(f, h, vs, m, X.Exp.cost(t, 2n+Nat.max(C.Code.cost(b, 2n+w), r))), Me.Exp.eval(t, F.Fix.lane(f), vs, m),
        x => Bool.pick(Maybe<&2, Me.St>, U32.is_ne(x, 0), Me.St.then(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Loop.run(p, t, b, F.Fix.lane(f), ws, ds)), Some{Me.St{vs, m}}), s, g,
        x => e => q => J.jump(f, h, Head(t, ids, h), vs, m, X.Exp.cost(t, 2n+Nat.max(C.Code.cost(b, 2n+w), r)), at, head(f, t, b, h, vs, m, Nat.max(C.Code.cost(b, 2n+w), r), x, ok, e,
          C.either(U32.is_ne(x, 0), J.Jump(f, U32.add(h, 3), C.St.vs(s), C.St.bs(s), r), f, U32.add(h, 1), U32.add(h, 3), vs, m, C.Code.cost(b, 2n+w), r,
            Me.St.then(Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Loop.run(p, t, b, F.Fix.lane(f), ws, ds)), Some{Me.St{vs, m}}, s, q,
            e2 => z => C.ran(J.Jump(f, U32.add(h, 1), vs, m, C.Code.cost(b, 2n+w)), Me.Code.run(b, F.Fix.lane(f), 0, 0, vs, m), ws => ds => Loop.run(p, t, b, F.Fix.lane(f), ws, ds), s, e2,
              ws => ds => e3 => e4 => J.jump(f, U32.add(h, 1), tb, vs, m, C.Code.cost(b, 2n+w), C.placed.head(f, U32.add(h, 1), tb, r2, b1),
                C.code(b, False{}, f, nb, 0, 0, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3, vs, m, Me.St{ws, ds}, 2n+w, vo,
                  Al.and.r(E.Const.ok(f, 0), C.Code.ok(b, False{}, f, nb), Al.and.r(F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, ids, n)]), E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, nb),
                    Al.and.r(X.Exp.ok(t, f, n, Nil{}), F.New(y, F.Fix.n0(f), [Tt.Exp.id(t, ids, n)]) && (E.Const.ok(f, 0) && C.Code.ok(b, False{}, f, nb)), ok))), e3, b2,
                  J.goto(f, U32.add(h, 2), ws, ds, 1n+w, J.jump(f, U32.add(h, 2), Tt.Tail.goto(h), ws, ds, 1n+w,
                    C.placed.head(f, U32.add(h, 2), Tt.Tail.goto(h), rest, C.placed.rest(b, f, nb, 0, 0, Tt.Tail.goto(U32.add(h, 2)), r3, b2)),
                    J.goto(f, h, ws, ds, w, loop(p, f, t, b, h, rest, ws, ds, s, r, vo, ok, e4, bs, z))))))),
            e2 => z => C.St.at(f, U32.add(h, 3), r, vs, m, s, e2, z), next))))

# The end
# -------

def leave.go(left: Nat, +w: X.Here, +vals: F.Vals(), +bs: Mm.Buffers, le: L.Le(1n, left), e: {X.Here.end(w) == Sx.Term.leave{} : Sx.Term}, g: {Mm.Buffers.settle(bs) == F.Fix.t(X.Here.f(w)) : Mm.Buffers}) ->
  X.Go(w, 1n, vals, Nil{}, left, bs):
  match left:
    case 0n:
      T.clash(X.Go(w, 1n, vals, Nil{}, 0n, bs), Equal.sym(Bool, False{}, True{}, le))
    case 1n++p:
      %Equal.sym(Sx.Term, X.Here.end(w), Sx.Term.leave{}, e) :
        L.After(Ln.Lane.finish(_, F.Lane.at(X.Here.f(w), vals, X.Here.vt(w), X.Here.b(w), Nil{}, _, p), X.C(w), bs), l => ds => L.Goes(0n, X.C(w), F.Fix.t(X.Here.f(w)), l, ds), F.Fix.t(X.Here.f(w)))
      g

def mem.is(-a: U32, -bs: Mm.Buffers, -m: Mm.Buffers, h: E.Mem(a, bs, m)) -> {Mm.Buffers.settle(bs) == m : Mm.Buffers}:
  match h:
    case (_, s):
      s

# the lane ends, and leaves the buffers m
def leave(+f: F.Fix, +vs: List<&2, U32>, +m: Mm.Buffers, +h: {m == F.Fix.t(f) : Mm.Buffers}) -> J.Then(f, Tt.Tail.leave(), vs, m, 1n):
  vt => b => vals => bs => left => env => le => leave.go(left, X.Here{f, b, Sx.Term.leave{}, vs, vt, m}, vals, bs, le, {==},
    Equal.trans(Mm.Buffers, Mm.Buffers.settle(bs), m, F.Fix.t(f), mem.is(F.Fix.a(f), bs, m, X.env.mem(X.Here{f, b, Sx.Term.leave{}, vs, vt, m}, Nil{}, Nil{}, vals, bs, env)), h))
