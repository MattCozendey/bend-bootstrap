# Nodes that nobody uses go
# =========================
#
# A node with no users is named by no key, no call, no answer and no parent. When no side holds it, it is buried: its children lose a user, and its body can go.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./supply.bend as Su
import ./tables.bend as Tb
import ./atoms.bend as At
import ./totals.bend as To
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs
import ./rest_use.bend as Us
import ./unused.bend as Un

def Zero(-n: Nat) -> Data:
  {n == 0n : Nat}

def succ.zero(-G: Type, -a: Nat, h: Zero(1n+a)) -> G:
  K.zero.succ(G, a, Equal.sym(Nat, 1n+a, 0n, h))

def zero.l(a: Nat, -b: Nat, h: Zero(Nat.add(a, b))) -> Zero(a):
  match a:
    case 0n:
      {==}
    case 1n+a2:
      succ.zero(Zero(1n+a2), Nat.add(a2, b), h)

def zero.r(a: Nat, -b: Nat, h: Zero(Nat.add(a, b))) -> Zero(b):
  match a:
    case 0n:
      h
    case 1n+a2:
      succ.zero(Zero(b), Nat.add(a2, b), h)

def one.no(b: Bool, h: Zero(I.one_if(b))) -> Un.So(Bool.not(b)):
  match b:
    case True{}:
      succ.zero(Un.So(False{}), 0n, h)
    case False{}:
      {==}

# a value of a sum that is zero adds nothing
def zero.had(~A: Data, ~f: U32 -> A -> Nat, +t: L.Dict(A), +k: U32, +n: U32, h: Zero(I.sum(~A, ~f, t, n))) -> Zero(To.had(~A, ~f, Tr.Tree.get(~A, t, k), n)):
  zero.l(To.had(~A, ~f, Tr.Tree.get(~A, t, k), n), I.sum(~A, ~f, Tr.Tree.del(~A, t, k), n), (%To.del(~A, ~f, t, k, n) : Zero(_); h))

def key.no(m: Maybe<&2, U32>, +n: U32, h: Zero(To.had(~U32, ~I.key.uses, m, n))) -> Un.So(Bool.not(I.is_at(m, n))):
  match m:
    case Some{+k}:
      one.no(U32.is_eq(k, n), h)
    case None{}:
      {==}

def node.no(m: Maybe<&2, L.Call>, +n: U32, h: Zero(To.had(~L.Call, ~I.call.uses, m, n))) -> Un.So(Bool.not(I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), n)))):
  match m:
    case Some{+x}:
      one.no(U32.is_eq(L.Call.node(x), n), zero.l(I.one_if(U32.is_eq(L.Call.node(x), n)), I.answer.uses(L.Call.answer(x), n), h))
    case None{}:
      {==}

def ans.no(a: L.Answer, +n: U32, h: Zero(I.answer.uses(a, n))) -> Un.So(Bool.not(I.Answer.at(a, n))):
  match a:
    case L.Answer.value{+v}:
      one.no(U32.is_eq(v, n), h)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def answer.no(m: Maybe<&2, L.Call>, +n: U32, h: Zero(To.had(~L.Call, ~I.call.uses, m, n))) -> Un.So(Bool.not(I.there(L.Call, m, x => I.Answer.at(L.Call.answer(x), n)))):
  match m:
    case Some{+x}:
      ans.no(L.Call.answer(x), n, zero.r(I.one_if(U32.is_eq(L.Call.node(x), n)), I.answer.uses(L.Call.answer(x), n), h))
    case None{}:
      {==}

def nor(a: Bool, -b: Bool, h: Un.So(Bool.not(a)), g: Un.So(Bool.not(b))) -> Un.So(Bool.not(a || b)):
  match a:
    case True{}:
      h
    case False{}:
      g

def times.no(ns: L.Us(), +n: U32, +h: Zero(I.times(ns, n))) -> Un.So(Bool.not(I.has(ns, n))):
  match ns:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      nor(U32.is_eq(k, n), I.has(rest, n), one.no(U32.is_eq(k, n), zero.l(I.one_if(U32.is_eq(k, n)), I.times(rest, n), h)), times.no(rest, n, zero.r(I.one_if(U32.is_eq(k, n)), I.times(rest, n), h)))

def kid.no(m: Maybe<&2, L.Shape>, +n: U32, h: Zero(To.had(~L.Shape, ~I.shape.uses, m, n))) -> Un.So(Bool.not(I.there(L.Shape, m, x => I.has(L.Shape.kids(x), n)))):
  match m:
    case Some{x}:
      times.no(L.Shape.kids(x), n, h)
    case None{}:
      {==}

def four(-a: Bool, -b: Bool, -c: Bool, -d: Bool, ha: Un.So(a), hb: Un.So(b), hc: Un.So(c), hd: Un.So(d)) -> Un.So(a && (b && (c && d))):
  %Equal.sym(Bool, a, True{}, ha) : Un.So(_ && (b && (c && d)))
  %Equal.sym(Bool, b, True{}, hb) : Un.So(_ && (c && d))
  %Equal.sym(Bool, c, True{}, hc) : Un.So(_ && d)
  hd

# What each part of the count adds
# --------------------------------

def keys.of(l: L.Link, w: L.Who, n: U32) -> Nat:
  I.keys.uses(l, w, n)

type Parts is Data:
  Parts{l: L.Link, n: U32}

def all(+l: L.Link, +x: Nat, +n: U32) -> Nat:
  Nat.add(keys.of(l, L.Who.one{}, n), Nat.add(keys.of(l, L.Who.two{}, n), Nat.add(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(x, I.times(L.Link.loose(l), n))))))

def Nothing(-l: L.Link, -n: U32) -> Data:
  K.P2(W.Sides(v => Zero(I.sum(~U32, ~I.key.uses, L.Side.keys(L.Link.side(l, v)), n))), K.P2(Zero(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n)), Zero(I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), n))))

def nothing(+l: L.Link, +h: Re.Held, +n: U32, +z: Zero(all(l, Re.owed(h, Re.users(l, n), n), n))) -> Nothing(l, n):
  +r1 = {zero.r(keys.of(l, L.Who.one{}, n), Nat.add(keys.of(l, L.Who.two{}, n), Nat.add(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n))))), z) :
    Zero(Nat.add(keys.of(l, L.Who.two{}, n), Nat.add(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n))))))}
  +r2 = {zero.r(keys.of(l, L.Who.two{}, n), Nat.add(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n)))), r1) :
    Zero(Nat.add(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n)))))}
  +r3 = {zero.r(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n))), r2) :
    Zero(Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n))))}
  Tuple{W.Three{zero.l(keys.of(l, L.Who.one{}, n), Nat.add(keys.of(l, L.Who.two{}, n), Nat.add(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n))))), z),
      zero.l(keys.of(l, L.Who.two{}, n), Nat.add(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n)))), r1),
      zero.l(keys.of(l, L.Who.out{}, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n))), r2)},
    Tuple{zero.l(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n)), r3),
      zero.r(I.times(Re.Held.v(h), n), Re.users(l, n), zero.l(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n),
        zero.r(I.sum(~L.Shape, ~I.shape.uses, L.Link.shapes(l), n), Nat.add(Re.owed(h, Re.users(l, n), n), I.times(L.Link.loose(l), n)), r3)))}}

def free.know(q: Parts) -> Data:
  match q:
    case Parts{l, n}:
      Nothing(l, n)

def free.goal(q: Parts, y: I.Spots) -> Data:
  match q:
    case Parts{+l, +n}:
      Un.Free.at(l, n, y)

def free.each(+q: Parts, +hs: free.know(q), +y: I.Spots) -> free.goal(q, y):
  match q hs y:
    case Parts{+l, +n} Tuple{+ks, Tuple{+zs, +zc}} I.Spots{+v, +c, _, _}:
      four(Bool.not(I.s.key(l, v, c, n)), Bool.not(I.c.node(l, c, n)), Bool.not(I.c.value(l, c, n)), Bool.not(I.l.kid(l, c, n)),
        key.no(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, v)), c), n, zero.had(~U32, ~I.key.uses, L.Side.keys(L.Link.side(l, v)), c, n, Ge.side(w => Zero(I.sum(~U32, ~I.key.uses, L.Side.keys(L.Link.side(l, w)), n)), ks, v))),
        node.no(I.call(l, c), n, zero.had(~L.Call, ~I.call.uses, L.Link.calls(l), c, n, zc)), answer.no(I.call(l, c), n, zero.had(~L.Call, ~I.call.uses, L.Link.calls(l), c, n, zc)),
        kid.no(I.shape(l, c), n, zero.had(~L.Shape, ~I.shape.uses, L.Link.shapes(l), c, n, zs)))

# a node without a count is used by nothing
def free(+l: L.Link, +h: Re.Held, +n: U32, z: Zero(all(l, Re.owed(h, Re.users(l, n), n), n))) -> Un.Free(l, n):
  Ge.in(~Parts, ~free.know, ~free.goal, ~free.each, Parts{l, n}, nothing(l, h, n, z))

# the count of a node that is there
def users.is(-m: Maybe<&2, L.Shape>, y: L.Shape, -z: Maybe<&2, Nat>, -u: Nat, hy: {m == Some{y} : Maybe<&2, L.Shape>}, h: W.Node.is(m, z, u)) -> {L.Shape.users(y) == u : Nat}:
  K.p2.fst({L.Shape.users(y) == u : Nat}, {z == Some{W.Shape.size(y)} : Maybe<&2, Nat>}, (%hy : W.Node.is(_, z, u); h))
