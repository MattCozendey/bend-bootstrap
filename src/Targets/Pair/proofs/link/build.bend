# The pieces that a new block and a new call are made of
# ======================================================
#
# Each piece changes one thing, and here is what each question of the invariant says after it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At
import ./tables.bend as Tb
import ./edits.bend as Ed
# A new node
# ----------

def noded(+l: L.Link, +n: U32, +sh: L.Shape) -> L.Link:
  L.Link.with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, sh))

def with.shapes(l: L.Link, -t: L.Dict(L.Shape)) -> {L.Link.shapes(L.Link.with_shapes(l, t)) == t : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.main(l: L.Link, -t: L.Dict(L.Shape)) -> {L.Link.main(L.Link.with_shapes(l, t)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.calls(l: L.Link, -t: L.Dict(L.Shape)) -> {L.Link.calls(L.Link.with_shapes(l, t)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def with.side(l: L.Link, -t: L.Dict(L.Shape), v: L.Who) -> {L.Link.side(L.Link.with_shapes(l, t), v) == L.Link.side(l, v) : L.Side}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def noded.main(+l: L.Link, +n: U32, +sh: L.Shape) -> {L.Link.main(noded(l, n, sh)) == L.Link.main(l) : Bool}:
  with.main(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, sh))

def noded.calls(+l: L.Link, +n: U32, +sh: L.Shape) -> {L.Link.calls(noded(l, n, sh)) == L.Link.calls(l) : L.Dict(L.Call)}:
  with.calls(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, sh))

def noded.side(+l: L.Link, +n: U32, +sh: L.Shape, +v: L.Who) -> {L.Link.side(noded(l, n, sh), v) == L.Link.side(l, v) : L.Side}:
  with.side(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, sh), v)

def noded.get(+l: L.Link, +n: U32, +sh: L.Shape, +j: U32) -> {I.shape(noded(l, n, sh), j) == Tb.pick(L.Shape, U32.is_eq(n, j), Some{sh}, I.shape(l, j)) : Maybe<&2, L.Shape>}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(noded(l, n, sh)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, sh), with.shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, sh))) : {Tr.Tree.get(~L.Shape, _, j) == Tb.pick(L.Shape, U32.is_eq(n, j), Some{sh}, I.shape(l, j)) : Maybe<&2, L.Shape>}
  Tb.dict.add(~L.Shape, L.Link.shapes(l), n, sh, j)

def node.pick(b: Bool, -m: Maybe<&2, L.Shape>, -sh: L.Shape) -> {Maybe.is_some(&2, L.Shape, Tb.pick(L.Shape, b, Some{sh}, m)) == Tt.pick(b, True{}, Maybe.is_some(&2, L.Shape, m)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def noded.node(+l: L.Link, +n: U32, +sh: L.Shape, +j: U32) -> {I.l.node(noded(l, n, sh), j) == Tt.pick(U32.is_eq(n, j), True{}, I.l.node(l, j)) : Bool}:
  %Equal.sym(Maybe<&2, L.Shape>, I.shape(noded(l, n, sh), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{sh}, I.shape(l, j)), noded.get(l, n, sh, j)) : {Maybe.is_some(&2, L.Shape, _) == Tt.pick(U32.is_eq(n, j), True{}, I.l.node(l, j)) : Bool}
  node.pick(U32.is_eq(n, j), I.shape(l, j), sh)

def kid.pick(b: Bool, -m: Maybe<&2, L.Shape>, -sh: L.Shape, -k: U32) -> {I.there(L.Shape, Tb.pick(L.Shape, b, Some{sh}, m), x => I.has(L.Shape.kids(x), k)) == Tt.pick(b, I.has(L.Shape.kids(sh), k), I.there(L.Shape, m, x => I.has(L.Shape.kids(x), k))) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def noded.kid(+l: L.Link, +n: U32, +sh: L.Shape, +j: U32, +k: U32) -> {I.l.kid(noded(l, n, sh), j, k) == Tt.pick(U32.is_eq(n, j), I.has(L.Shape.kids(sh), k), I.l.kid(l, j, k)) : Bool}:
  %Equal.sym(Maybe<&2, L.Shape>, I.shape(noded(l, n, sh), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{sh}, I.shape(l, j)), noded.get(l, n, sh, j)) : {I.there(L.Shape, _, x => I.has(L.Shape.kids(x), k)) == Tt.pick(U32.is_eq(n, j), I.has(L.Shape.kids(sh), k), I.l.kid(l, j, k)) : Bool}
  kid.pick(U32.is_eq(n, j), I.shape(l, j), sh, k)

# A side has one more
# -------------------

def at.in(b: Bool, -m: Maybe<&2, U32>, -n: U32, -c: U32) -> {I.is_at(Tb.pick(U32, b, Some{n}, m), c) == Tt.pick(b, U32.is_eq(n, c), I.is_at(m, c)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.add(+t: L.Dict(U32), +k: U32, +n: U32, +j: U32, +c: U32) -> {I.is_at(Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k, n), j), c) == Tt.pick(U32.is_eq(k, j), U32.is_eq(n, c), I.is_at(Tr.Tree.get(~U32, t, j), c)) : Bool}:
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k, n), j), Tb.pick(U32, U32.is_eq(k, j), Some{n}, Tr.Tree.get(~U32, t, j)), Tb.dict.add(~U32, t, k, n, j)) : {I.is_at(_, c) == Tt.pick(U32.is_eq(k, j), U32.is_eq(n, c), I.is_at(Tr.Tree.get(~U32, t, j), c)) : Bool}
  at.in(U32.is_eq(k, j), Tr.Tree.get(~U32, t, j), n, c)

def key.in(s: L.Side, +k: U32, +n: U32, +j: U32, +c: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(L.Side.with_keys(s, Tr.Tree.add(~U32, L.Side.keys(s), k, n))), j), c) == Tt.pick(U32.is_eq(k, j), U32.is_eq(n, c), I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), j), c)) : Bool}:
  match s:
    case L.Side{_, +ks, _, _, _, _, _, _, _, _, _, _, _, _}:
      at.add(ks, k, n, j, c)

def key.out(s: L.Side, +k: U32, +j: U32, +c: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(L.Side.with_keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k))), j), c) == Tt.pick(U32.is_eq(k, j), False{}, I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), j), c)) : Bool}:
  match s:
    case L.Side{_, +ks, _, _, _, _, _, _, _, _, _, _, _, _}:
      At.at.del(ks, k, j, c)

def open.in(s: L.Side, +t: U32, +n: U32, +j: U32, +c: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.open(L.Side.with_open(s, Tr.Tree.add(~U32, L.Side.open(s), t, n))), j), c) == Tt.pick(U32.is_eq(t, j), U32.is_eq(n, c), I.is_at(Tr.Tree.get(~U32, L.Side.open(s), j), c)) : Bool}:
  match s:
    case L.Side{_, _, +os, _, _, _, _, _, _, _, _, _, _, _}:
      at.add(os, t, n, j, c)

def mark.pick(b: Bool, -m: Maybe<&2, Unit>) -> {Maybe.is_some(&2, Unit, Tb.pick(Unit, b, Some{Unit{}}, m)) == Tt.pick(b, True{}, Maybe.is_some(&2, Unit, m)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def mark.add(+t: L.Marks(), +c: U32, +j: U32) -> {L.Dict.has(~Unit, L.Marks.add(t, c), j) == Tt.pick(U32.is_eq(c, j), True{}, L.Dict.has(~Unit, t, j)) : Bool}:
  %Equal.sym(Maybe<&2, Unit>, Tr.Tree.get(~Unit, Tr.Tree.add(~Unit, t, c, Unit{}), j), Tb.pick(Unit, U32.is_eq(c, j), Some{Unit{}}, Tr.Tree.get(~Unit, t, j)), Tb.dict.add(~Unit, t, c, Unit{}, j)) : {Maybe.is_some(&2, Unit, _) == Tt.pick(U32.is_eq(c, j), True{}, L.Dict.has(~Unit, t, j)) : Bool}
  mark.pick(U32.is_eq(c, j), Tr.Tree.get(~Unit, t, j))

def near.in(s: L.Side, +c: U32, +j: U32) -> {L.Dict.has(~Unit, L.Side.near(L.Side.with_near(s, L.Marks.add(L.Side.near(s), c))), j) == Tt.pick(U32.is_eq(c, j), True{}, L.Dict.has(~Unit, L.Side.near(s), j)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, +ns, _, _, _, _, _, _}:
      mark.add(ns, c, j)

def work.in(s: L.Side, +c: U32, +j: U32) -> {L.Dict.has(~Unit, L.Side.work(L.Side.add_work(s, c)), j) == Tt.pick(U32.is_eq(c, j), True{}, L.Dict.has(~Unit, L.Side.work(s), j)) : Bool}:
  match s:
    case L.Side{_, _, _, +ws, _, _, _, _, _, _, _, _, _, _}:
      mark.add(ws, c, j)

# A new call
# ----------

# s: the numbers that are left
def born(l: L.Link, s: L.Supply, c: U32, x: L.Call) -> L.Link:
  match l:
    case L.Link{main, cap, slots, _, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link{main, cap, slots, s, shapes, Tr.Tree.add(~L.Call, calls, c, x), one, two, out, places, ask, asked, loose, gone}

def born.calls(l: L.Link, -s: L.Supply, -c: U32, -x: L.Call) -> {L.Link.calls(born(l, s, c, x)) == Tr.Tree.add(~L.Call, L.Link.calls(l), c, x) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def born.main(l: L.Link, -s: L.Supply, -c: U32, -x: L.Call) -> {L.Link.main(born(l, s, c, x)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def born.shapes(l: L.Link, -s: L.Supply, -c: U32, -x: L.Call) -> {L.Link.shapes(born(l, s, c, x)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def born.side(l: L.Link, -s: L.Supply, -c: U32, -x: L.Call, v: L.Who) -> {L.Link.side(born(l, s, c, x), v) == L.Link.side(l, v) : L.Side}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def born.of(+l: L.Link, -s: L.Supply, +c: U32, +x: L.Call, +k: U32, -p: L.Call -> Bool) -> {I.of(born(l, s, c, x), k, p) == Tt.pick(U32.is_eq(c, k), p(x), I.of(l, k, p)) : Bool}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(born(l, s, c, x)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), born.calls(l, s, c, x)) : {I.there(L.Call, Tr.Tree.get(~L.Call, _, k), p) == Tt.pick(U32.is_eq(c, k), p(x), I.of(l, k, p)) : Bool}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, x), k), Tb.pick(L.Call, U32.is_eq(c, k), Some{x}, I.call(l, k)), Tb.dict.add(~L.Call, L.Link.calls(l), c, x, k)) : {I.there(L.Call, _, p) == Tt.pick(U32.is_eq(c, k), p(x), I.of(l, k, p)) : Bool}
  At.there.pick(U32.is_eq(c, k), x, I.call(l, k), p)

def born.has(+l: L.Link, +s: L.Supply, +c: U32, +x: L.Call, +k: U32) -> {I.c.has(born(l, s, c, x), k) == Tt.pick(U32.is_eq(c, k), True{}, I.c.has(l, k)) : Bool}:
  %Equal.sym(Bool, I.c.has(born(l, s, c, x), k), I.of(born(l, s, c, x), k, y => True{}), At.has.get(born(l, s, c, x), k)) : {_ == Tt.pick(U32.is_eq(c, k), True{}, I.c.has(l, k)) : Bool}
  %Equal.sym(Bool, I.c.has(l, k), I.of(l, k, y => True{}), At.has.get(l, k)) : {I.of(born(l, s, c, x), k, y => True{}) == Tt.pick(U32.is_eq(c, k), True{}, _) : Bool}
  born.of(l, s, c, x, k, y => True{})

# Its parent lists it
# -------------------

def part.f(+c: U32, +x: L.Call) -> L.Call:
  L.Call.with_parts(x, L.Marks.add(L.Call.parts(x), c))

def part.add(x: L.Call, +c: U32, +i: U32) -> {L.Dict.has(~Unit, L.Call.parts(part.f(c, x)), i) == Tt.pick(U32.is_eq(c, i), True{}, L.Dict.has(~Unit, L.Call.parts(x), i)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, +parts, _}:
      mark.add(parts, c, i)

def part.side(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +v: L.Who) -> {L.Link.side(L.Link.part(l, m, c), v) == L.Link.side(l, v) : L.Side}:
  match m:
    case Some{+k}:
      Ed.edit.side.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, part.f(c, L.Link.call(l, k)), v)
    case None{}:
      {==}

def part.main(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> {L.Link.main(L.Link.part(l, m, c)) == L.Link.main(l) : Bool}:
  match m:
    case Some{+k}:
      Ed.edit.main.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, part.f(c, L.Link.call(l, k)))
    case None{}:
      {==}

def part.shapes(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> {L.Link.shapes(L.Link.part(l, m, c)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match m:
    case Some{+k}:
      Ed.edit.shapes.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, part.f(c, L.Link.call(l, k)))
    case None{}:
      {==}

def part.keep(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +k: U32, -p: L.Call -> Bool,
  e: @-a: U32 -> @-b: L.Who -> @-c2: U32 -> @-d: Maybe<&2, U32> -> @-g: Maybe<&2, U32> -> @-h: Bool -> @-i: L.Runs -> @-j: L.Answer -> @-k: L.Marks() -> @-m: L.Marks() ->
    {p(part.f(c, L.Call{a, b, c2, d, g, h, i, j, k, m})) == p(L.Call{a, b, c2, d, g, h, i, j, k, m}) : Bool}) -> {I.of(L.Link.part(l, m, c), k, p) == I.of(l, k, p) : Bool}:
  match m:
    case Some{+u}:
      Ed.edit.any(l, u, part.f(c), k, p, e)
    case None{}:
      {==}

def part.parts(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +k: U32, +i: U32) ->
  {I.c.part(L.Link.part(l, m, c), k, i) == Tt.pick(I.is_at(m, k), Tt.pick(U32.is_eq(c, i), I.c.has(l, k), I.c.part(l, k, i)), I.c.part(l, k, i)) : Bool}:
  match m:
    case Some{+u}:
      Ed.edit.add.at(I.call(l, u), l, u, z => part.f(c, z), k, x => L.Dict.has(~Unit, L.Call.parts(x), i), U32.is_eq(c, i), {==}, part.add(L.Link.call(l, u), c, i))
    case None{}:
      {==}
