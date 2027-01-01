# The lists of rows of a talk and the trees of the link
# =====================================================
#
# Both are asked by a key only. So each change is said by what a key gets after it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../role.bend as Ro
import ../../link.bend as L
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/tree.bend as Tp

def pick(-A: Data, c: Bool, x: Maybe<&2, A>, y: Maybe<&2, A>) -> Maybe<&2, A>:
  Bool.pick(Maybe<&2, A>, c, x, y)

def pick.twice(-A: Data, c: Bool, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -z: Maybe<&2, A>) -> {pick(A, c, x, pick(A, c, y, z)) == pick(A, c, x, z) : Maybe<&2, A>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def pick.swap(-A: Data, a: Bool, b: Bool, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -z: Maybe<&2, A>, no: {a == True{} : Bool} -> {b == True{} : Bool} -> Empty) ->
  {pick(A, a, x, pick(A, b, y, z)) == pick(A, b, y, pick(A, a, x, z)) : Maybe<&2, A>}:
  match a b:
    case True{} True{}:
      Empty.absurd({x == y : Maybe<&2, A>}, no({==}, {==}))
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

# two keys that are one with a third one are one
def key.one(+i: U32, +j: U32, +k: U32, +ne: {U32.is_eq(i, k) == False{} : Bool}, +a: {U32.is_eq(i, j) == True{} : Bool}, +b: {U32.is_eq(k, j) == True{} : Bool}) -> Empty:
  +e = Equal.trans(U32, i, j, k, Q.eq.of(i, j, a), Equal.sym(U32, k, j, Q.eq.of(k, j, b)))
  K.ft(Empty, Equal.trans(Bool, True{}, U32.is_eq(i, k), False{}, Equal.sym(Bool, U32.is_eq(i, k), True{}, (%Equal.sym(U32, i, k, e) : {U32.is_eq(_, k) == True{} : Bool}; Q.eq.same(k))), ne))

# Tables
# ------

def del.if(~A: Data, c: Bool, +i: U32, +x: A, +r: Ro.Table(A), +k: U32, +j: U32, +e: {U32.is_eq(i, k) == c : Bool},
  +ih: {Ro.Table.get(~A, Ro.Table.del(~A, r, k), j) == pick(A, U32.is_eq(k, j), None{}, Ro.Table.get(~A, r, j)) : Maybe<&2, A>}) ->
  {Ro.Table.get(~A, Ro.Row.unless(A, c, Ro.Row{i, x}, Ro.Table.del(~A, r, k)), j) == pick(A, U32.is_eq(k, j), None{}, Ro.Table.get(~A, Con{Ro.Row{i, x}, r}, j)) : Maybe<&2, A>}:
  match c:
    case True{}:
      +g = Ro.Table.get(~A, r, j)
      %Equal.sym(U32, i, k, Q.eq.of(i, k, e)) : {Ro.Table.get(~A, Ro.Table.del(~A, r, k), j) == pick(A, U32.is_eq(k, j), None{}, pick(A, U32.is_eq(_, j), Some{x}, g)) : Maybe<&2, A>}
      Equal.trans(Maybe<&2, A>, Ro.Table.get(~A, Ro.Table.del(~A, r, k), j), pick(A, U32.is_eq(k, j), None{}, g), pick(A, U32.is_eq(k, j), None{}, pick(A, U32.is_eq(k, j), Some{x}, g)),
        ih, Equal.sym(Maybe<&2, A>, pick(A, U32.is_eq(k, j), None{}, pick(A, U32.is_eq(k, j), Some{x}, g)), pick(A, U32.is_eq(k, j), None{}, g), pick.twice(A, U32.is_eq(k, j), None{}, Some{x}, g)))
    case False{}:
      %Equal.sym(Maybe<&2, A>, Ro.Table.get(~A, Ro.Table.del(~A, r, k), j), pick(A, U32.is_eq(k, j), None{}, Ro.Table.get(~A, r, j)), ih) :
        {pick(A, U32.is_eq(i, j), Some{x}, _) == pick(A, U32.is_eq(k, j), None{}, pick(A, U32.is_eq(i, j), Some{x}, Ro.Table.get(~A, r, j))) : Maybe<&2, A>}
      pick.swap(A, U32.is_eq(i, j), U32.is_eq(k, j), Some{x}, None{}, Ro.Table.get(~A, r, j), a => b => key.one(i, j, k, e, a, b))

def none.del(-A: Data, c: Bool) -> {None{} == pick(A, c, None{}, None{}) : Maybe<&2, A>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# what the key j has after the key k was taken out
def table.del(~A: Data, t: Ro.Table(A), +k: U32, +j: U32) -> {Ro.Table.get(~A, Ro.Table.del(~A, t, k), j) == pick(A, U32.is_eq(k, j), None{}, Ro.Table.get(~A, t, j)) : Maybe<&2, A>}:
  match t:
    case Nil{}:
      none.del(A, U32.is_eq(k, j))
    case Con{Ro.Row{+i, +x}, +r}:
      del.if(~A, U32.is_eq(i, k), i, x, r, k, j, {==}, table.del(~A, r, k, j))

def table.put(~A: Data, +t: Ro.Table(A), +k: U32, +x: A, +j: U32) -> {Ro.Table.get(~A, Ro.Table.put(~A, t, k, x), j) == pick(A, U32.is_eq(k, j), Some{x}, Ro.Table.get(~A, t, j)) : Maybe<&2, A>}:
  %Equal.sym(Maybe<&2, A>, Ro.Table.get(~A, Ro.Table.del(~A, t, k), j), pick(A, U32.is_eq(k, j), None{}, Ro.Table.get(~A, t, j)), table.del(~A, t, k, j)) :
    {pick(A, U32.is_eq(k, j), Some{x}, _) == pick(A, U32.is_eq(k, j), Some{x}, Ro.Table.get(~A, t, j)) : Maybe<&2, A>}
  pick.twice(A, U32.is_eq(k, j), Some{x}, None{}, Ro.Table.get(~A, t, j))

# Trees
# -----

def dict.if(-A: Data, c: Bool, -k: U32, -j: U32, -got: Maybe<&2, A>, -x: Maybe<&2, A>, -y: Maybe<&2, A>, +e: {U32.is_eq(k, j) == c : Bool},
  yes: {U32.is_eq(k, j) == True{} : Bool} -> {got == x : Maybe<&2, A>}, no: {U32.is_eq(k, j) == False{} : Bool} -> {got == y : Maybe<&2, A>}) -> {got == pick(A, c, x, y) : Maybe<&2, A>}:
  match c:
    case True{}:
      yes(e)
    case False{}:
      no(e)

def dict.add(~A: Data, +t: L.Dict(A), +k: U32, +x: A, +j: U32) -> {Tr.Tree.get(~A, Tr.Tree.add(~A, t, k, x), j) == pick(A, U32.is_eq(k, j), Some{x}, Tr.Tree.get(~A, t, j)) : Maybe<&2, A>}:
  dict.if(A, U32.is_eq(k, j), k, j, Tr.Tree.get(~A, Tr.Tree.add(~A, t, k, x), j), Some{x}, Tr.Tree.get(~A, t, j), {==},
    e => (%Q.eq.of(k, j, e) : {Tr.Tree.get(~A, Tr.Tree.add(~A, t, k, x), _) == Some{x} : Maybe<&2, A>}; Tp.get.same(~A, t, k, x)),
    e => Tp.get.other(~A, t, k, j, x, e))

def dict.del(~A: Data, +t: L.Dict(A), +k: U32, +j: U32) -> {Tr.Tree.get(~A, Tr.Tree.del(~A, t, k), j) == pick(A, U32.is_eq(k, j), None{}, Tr.Tree.get(~A, t, j)) : Maybe<&2, A>}:
  dict.if(A, U32.is_eq(k, j), k, j, Tr.Tree.get(~A, Tr.Tree.del(~A, t, k), j), None{}, Tr.Tree.get(~A, t, j), {==},
    e => (%Q.eq.of(k, j, e) : {Tr.Tree.get(~A, Tr.Tree.del(~A, t, k), _) == None{} : Maybe<&2, A>}; Tp.del.same(~A, t, k)),
    e => Tp.del.other(~A, t, k, j, e))

# A table and a tree say the same
# -------------------------------
#
# f: what a value of the tree means

def look(-A: Data, -B: Data, m: Maybe<&2, A>, f: A -> Maybe<&2, B>) -> Maybe<&2, B>:
  match m:
    case Some{x}:
      f(x)
    case None{}:
      None{}

def Same(~A: Data, ~B: Data, t: Ro.Table(B), d: L.Dict(A), f: A -> Maybe<&2, B>) -> Type:
  @+k: U32 -> {Ro.Table.get(~B, t, k) == look(A, B, Tr.Tree.get(~A, d, k), f) : Maybe<&2, B>}

def same.pick(-A: Data, -B: Data, c: Bool, -f: A -> Maybe<&2, B>, -x: Maybe<&2, A>, -y: Maybe<&2, A>, -u: Maybe<&2, B>, -v: Maybe<&2, B>,
  yes: {u == look(A, B, x, f) : Maybe<&2, B>}, no: {v == look(A, B, y, f) : Maybe<&2, B>}) -> {pick(B, c, u, v) == look(A, B, pick(A, c, x, y), f) : Maybe<&2, B>}:
  match c:
    case True{}:
      yes
    case False{}:
      no

def same.new(~A: Data, ~B: Data, -f: A -> Maybe<&2, B>) -> Same(~A, ~B, Nil{}, Tr.Tree.none{}, f):
  k => {==}

def same.put(~A: Data, ~B: Data, +t: Ro.Table(B), +d: L.Dict(A), -f: A -> Maybe<&2, B>, h: Same(~A, ~B, t, d, f), +k: U32, +x: A, +y: B, e: {Some{y} == f(x) : Maybe<&2, B>}) ->
  Same(~A, ~B, Ro.Table.put(~B, t, k, y), Tr.Tree.add(~A, d, k, x), f):
  +j =>
    %Equal.sym(Maybe<&2, B>, Ro.Table.get(~B, Ro.Table.put(~B, t, k, y), j), pick(B, U32.is_eq(k, j), Some{y}, Ro.Table.get(~B, t, j)), table.put(~B, t, k, y, j)) :
      {_ == look(A, B, Tr.Tree.get(~A, Tr.Tree.add(~A, d, k, x), j), f) : Maybe<&2, B>}
    %Equal.sym(Maybe<&2, A>, Tr.Tree.get(~A, Tr.Tree.add(~A, d, k, x), j), pick(A, U32.is_eq(k, j), Some{x}, Tr.Tree.get(~A, d, j)), dict.add(~A, d, k, x, j)) :
      {pick(B, U32.is_eq(k, j), Some{y}, Ro.Table.get(~B, t, j)) == look(A, B, _, f) : Maybe<&2, B>}
    same.pick(A, B, U32.is_eq(k, j), f, Some{x}, Tr.Tree.get(~A, d, j), Some{y}, Ro.Table.get(~B, t, j), e, h(j))

def same.del(~A: Data, ~B: Data, +t: Ro.Table(B), +d: L.Dict(A), -f: A -> Maybe<&2, B>, h: Same(~A, ~B, t, d, f), +k: U32) ->
  Same(~A, ~B, Ro.Table.del(~B, t, k), Tr.Tree.del(~A, d, k), f):
  +j =>
    %Equal.sym(Maybe<&2, B>, Ro.Table.get(~B, Ro.Table.del(~B, t, k), j), pick(B, U32.is_eq(k, j), None{}, Ro.Table.get(~B, t, j)), table.del(~B, t, k, j)) :
      {_ == look(A, B, Tr.Tree.get(~A, Tr.Tree.del(~A, d, k), j), f) : Maybe<&2, B>}
    %Equal.sym(Maybe<&2, A>, Tr.Tree.get(~A, Tr.Tree.del(~A, d, k), j), pick(A, U32.is_eq(k, j), None{}, Tr.Tree.get(~A, d, j)), dict.del(~A, d, k, j)) :
      {pick(B, U32.is_eq(k, j), None{}, Ro.Table.get(~B, t, j)) == look(A, B, _, f) : Maybe<&2, B>}
    same.pick(A, B, U32.is_eq(k, j), f, None{}, Tr.Tree.get(~A, d, j), None{}, Ro.Table.get(~B, t, j), {==}, h(j))

# what a value means can change for the keys that are not there
def same.as(~A: Data, ~B: Data, -t: Ro.Table(B), -d: L.Dict(A), -f: A -> Maybe<&2, B>, -g: A -> Maybe<&2, B>, h: Same(~A, ~B, t, d, f),
  e: @+k: U32 -> {look(A, B, Tr.Tree.get(~A, d, k), f) == look(A, B, Tr.Tree.get(~A, d, k), g) : Maybe<&2, B>}) -> Same(~A, ~B, t, d, g):
  +k => Equal.trans(Maybe<&2, B>, Ro.Table.get(~B, t, k), look(A, B, Tr.Tree.get(~A, d, k), f), look(A, B, Tr.Tree.get(~A, d, k), g), h(k), e(k))

# Uses with real types, so that our solver checks the templates above
def real.put(-f: U32 -> Maybe<&2, U32>, +t: Ro.Table(U32), +d: L.Dict(U32), h: Same(~U32, ~U32, t, d, f), +k: U32, +x: U32, +y: U32, e: {Some{y} == f(x) : Maybe<&2, U32>}) ->
  Same(~U32, ~U32, Ro.Table.del(~U32, Ro.Table.put(~U32, t, k, y), y), Tr.Tree.del(~U32, Tr.Tree.add(~U32, d, k, x), y), f):
  same.del(~U32, ~U32, Ro.Table.put(~U32, t, k, y), Tr.Tree.add(~U32, d, k, x), f, same.put(~U32, ~U32, t, d, f, h, k, x, y, e), y)

def real.new(-f: U32 -> Maybe<&2, U32>, -g: U32 -> Maybe<&2, U32>) -> Same(~U32, ~U32, Nil{}, Tr.Tree.none{}, g):
  same.as(~U32, ~U32, Nil{}, Tr.Tree.none{}, f, g, same.new(~U32, ~U32, f), k => {==})
