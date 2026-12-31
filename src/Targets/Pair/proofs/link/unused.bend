# A node that nobody uses and nobody holds
# ========================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./atoms.bend as At
import ./tables.bend as Tb

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def unused(+l: L.Link, +n: U32, v: L.Who, +c: U32) -> Bool:
  Bool.not(I.s.key(l, v, c, n)) && (Bool.not(I.c.node(l, c, n)) && (Bool.not(I.c.value(l, c, n)) && Bool.not(I.l.kid(l, c, n))))

def held(l: L.Link, w: L.Who, n: U32) -> Bool:
  L.Link.holds(l, w, n)

def Free.at(+l: L.Link, +n: U32, y: I.Spots) -> Data:
  match y:
    case I.Spots{+v, +c, _, _}:
      So(unused(l, n, v, c))

def Free(-l: L.Link, -n: U32) -> Data:
  W.Spots(y => Free.at(l, n, y))

def Alone(-l: L.Link, -n: U32) -> Data:
  W.Sides(w => So(Bool.not(held(l, w, n))))

# the node goes
def buried(l: L.Link, +n: U32, +y: L.Shape) -> L.Link:
  L.Link.bury(Some{y}, l, n)

def bury.calls(l: L.Link, +n: U32, y: L.Shape) -> {L.Link.calls(L.Link.bury(Some{y}, l, n)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def bury.main(l: L.Link, +n: U32, y: L.Shape) -> {L.Link.main(L.Link.bury(Some{y}, l, n)) == L.Link.main(l) : Bool}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def bury.shapes(l: L.Link, +n: U32, y: L.Shape) -> {L.Link.shapes(L.Link.bury(Some{y}, l, n)) == Tr.Tree.del(~L.Shape, L.Link.shapes(l), n) : L.Dict(L.Shape)}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def bury.side(l: L.Link, +n: U32, y: L.Shape, v: L.Who) -> {L.Link.side(L.Link.bury(Some{y}, l, n), v) == L.Link.side(l, v) : L.Side}:
  match l y v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _} L.Who.out{}:
      {==}

def bury.node(+l: L.Link, +n: U32, +y: L.Shape, +j: U32) -> {I.l.node(buried(l, n, y), j) == Tt.pick(U32.is_eq(n, j), False{}, I.l.node(l, j)) : Bool}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(buried(l, n, y)), Tr.Tree.del(~L.Shape, L.Link.shapes(l), n), bury.shapes(l, n, y)) : {L.Dict.has(~L.Shape, _, j) == Tt.pick(U32.is_eq(n, j), False{}, I.l.node(l, j)) : Bool}
  At.has.del(~L.Shape, L.Link.shapes(l), n, j)

def kid.pick(b: Bool, -m: Maybe<&2, L.Shape>, -k: U32) -> {I.there(L.Shape, Tb.pick(L.Shape, b, None{}, m), x => I.has(L.Shape.kids(x), k)) == Tt.pick(b, False{}, I.there(L.Shape, m, x => I.has(L.Shape.kids(x), k))) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def bury.kid(+l: L.Link, +n: U32, +y: L.Shape, +j: U32, +k: U32) -> {I.l.kid(buried(l, n, y), j, k) == Tt.pick(U32.is_eq(n, j), False{}, I.l.kid(l, j, k)) : Bool}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(buried(l, n, y)), Tr.Tree.del(~L.Shape, L.Link.shapes(l), n), bury.shapes(l, n, y)) :
    {I.there(L.Shape, Tr.Tree.get(~L.Shape, _, j), x => I.has(L.Shape.kids(x), k)) == Tt.pick(U32.is_eq(n, j), False{}, I.l.kid(l, j, k)) : Bool}
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tr.Tree.del(~L.Shape, L.Link.shapes(l), n), j), Tb.pick(L.Shape, U32.is_eq(n, j), None{}, I.shape(l, j)), Tb.dict.del(~L.Shape, L.Link.shapes(l), n, j)) :
    {I.there(L.Shape, _, x => I.has(L.Shape.kids(x), k)) == Tt.pick(U32.is_eq(n, j), False{}, I.l.kid(l, j, k)) : Bool}
  kid.pick(U32.is_eq(n, j), I.shape(l, j), k)

# a node that the side does not hold has no cell there
def cell.at(m: Maybe<&2, U32>, -k: U32, h: So(Bool.not(Maybe.is_some(&2, U32, m)))) -> So(Bool.not(I.is_at(m, k))):
  match m:
    case Some{j}:
      K.ff(So(Bool.not(I.is_at(Some{j}, k))), h)
    case None{}:
      {==}

def cell.no(+l: L.Link, +v: L.Who, +n: U32, +k: U32, h: So(Bool.not(held(l, v, n)))) -> So(Bool.not(I.s.has(l, v, n, k))):
  cell.at(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, v))), n), k, h)
