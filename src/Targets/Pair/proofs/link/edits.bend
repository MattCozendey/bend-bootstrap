# A change of another call than the one that a step is about
# ==========================================================
#
# When a call ends, its parent does not list it any longer (unpart), and its root does not list it as outside (back).

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./atoms.bend as At

# Each question of a side, and the rest of the link
# -------------------------------------------------

def edit.side.if(b: Bool, +l: L.Link, -c: U32, -y: L.Call, +v: L.Who) -> {L.Link.side(L.Link.edit.if(b, l, c, y), v) == L.Link.side(l, v) : L.Side}:
  match b:
    case True{}:
      At.put.side(l, c, y, v)
    case False{}:
      {==}

def edit.main.if(b: Bool, +l: L.Link, -c: U32, -y: L.Call) -> {L.Link.main(L.Link.edit.if(b, l, c, y)) == L.Link.main(l) : Bool}:
  match b:
    case True{}:
      At.put.main(l, c, y)
    case False{}:
      {==}

def edit.shapes.if(b: Bool, +l: L.Link, -c: U32, -y: L.Call) -> {L.Link.shapes(L.Link.edit.if(b, l, c, y)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match b:
    case True{}:
      At.put.shapes(l, c, y)
    case False{}:
      {==}

# Each question of a call
# -----------------------

def some.is(-l: L.Link, -c: U32, -x: L.Call, -f: L.Call -> L.Call, -p: L.Call -> Bool, -b: Bool, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {p(f(L.Link.call(l, c))) == Tt.pick(b, False{}, p(L.Link.call(l, c))) : Bool}) ->
  {p(f(x)) == Tt.pick(b, False{}, I.of(l, c, p)) : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, h) : {p(f(x)) == Tt.pick(b, False{}, I.there(L.Call, _, p)) : Bool}
  %h : {p(f(Maybe.default(&2, L.Call, _, L.Call.none()))) == Tt.pick(b, False{}, p(Maybe.default(&2, L.Call, _, L.Call.none()))) : Bool}
  e

def some.at(q: Bool, -l: L.Link, +c: U32, +k: U32, -p: L.Call -> Bool, -u: Bool, -b: Bool, g: {U32.is_eq(c, k) == q : Bool}, e: {u == Tt.pick(b, False{}, I.of(l, c, p)) : Bool}) ->
  {Tt.pick(q, u, I.of(l, k, p)) == Tt.pick(q, Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  match q:
    case True{}:
      %Q.eq.of(c, k, g) : {u == Tt.pick(b, False{}, I.of(l, _, p)) : Bool}
      e
    case False{}:
      {==}

def none.false(-l: L.Link, -c: U32, -p: L.Call -> Bool, h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) -> {I.of(l, c, p) == False{} : Bool}:
  %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {I.there(L.Call, _, p) == False{} : Bool}
  {==}

def pick.none(b: Bool, -a: Bool, h: {a == False{} : Bool}) -> {a == Tt.pick(b, False{}, a) : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      {==}

def none.at(q: Bool, b: Bool, -l: L.Link, +c: U32, +k: U32, -p: L.Call -> Bool, g: {U32.is_eq(c, k) == q : Bool}, h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) ->
  {I.of(l, k, p) == Tt.pick(q, Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  match q:
    case True{}:
      pick.none(b, I.of(l, k, p), (%Q.eq.of(c, k, g) : {I.of(l, _, p) == False{} : Bool}; none.false(l, c, p, h)))
    case False{}:
      {==}

def edit.del.at(m: Maybe<&2, L.Call>, +l: L.Link, +c: U32, -f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool, b: Bool, h: {I.call(l, c) == m : Maybe<&2, L.Call>},
  e: {p(f(L.Link.call(l, c))) == Tt.pick(b, False{}, p(L.Link.call(l, c))) : Bool}) ->
  {I.of(L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, c, f(Maybe.default(&2, L.Call, m, L.Call.none()))), k, p) == Tt.pick(U32.is_eq(c, k), Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  match m:
    case Some{+x}:
      Equal.trans(Bool, I.of(L.Link.put(l, c, f(x)), k, p), Tt.pick(U32.is_eq(c, k), p(f(x)), I.of(l, k, p)), Tt.pick(U32.is_eq(c, k), Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)),
        At.of.put(l, c, f(x), k, p), some.at(U32.is_eq(c, k), l, c, k, p, p(f(x)), b, {==}, some.is(l, c, x, f, p, b, h, e)))
    case None{}:
      none.at(U32.is_eq(c, k), b, l, c, k, p, {==}, h)

# a question that gets less, when b
def edit.del(+l: L.Link, +c: U32, -f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool, +b: Bool, e: {p(f(L.Link.call(l, c))) == Tt.pick(b, False{}, p(L.Link.call(l, c))) : Bool}) ->
  {I.of(L.Link.edit(l, c, f), k, p) == Tt.pick(U32.is_eq(c, k), Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  edit.del.at(I.call(l, c), l, c, f, k, p, b, {==}, e)

def pick.same(b: Bool, -a: Bool) -> {Tt.pick(b, a, a) == a : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a question that does not see the change
def edit.keep(+l: L.Link, +c: U32, -f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool, e: {p(f(L.Link.call(l, c))) == p(L.Link.call(l, c)) : Bool}) -> {I.of(L.Link.edit(l, c, f), k, p) == I.of(l, k, p) : Bool}:
  Equal.trans(Bool, I.of(L.Link.edit(l, c, f), k, p), Tt.pick(U32.is_eq(c, k), I.of(l, k, p), I.of(l, k, p)), I.of(l, k, p), edit.del(l, c, f, k, p, False{}, e), pick.same(U32.is_eq(c, k), I.of(l, k, p)))

# The parent
# ----------

def unpart.f(+c: U32, +x: L.Call) -> L.Call:
  L.Call.with_parts(x, Tr.Tree.del(~Unit, L.Call.parts(x), c))

def unpart.side(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +v: L.Who) -> {L.Link.side(L.Link.unpart(l, m, c), v) == L.Link.side(l, v) : L.Side}:
  match m:
    case Some{+k}:
      edit.side.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, unpart.f(c, L.Link.call(l, k)), v)
    case None{}:
      {==}

def unpart.del(x: L.Call, +c: U32, +i: U32) -> {L.Dict.has(~Unit, L.Call.parts(unpart.f(c, x)), i) == Tt.pick(U32.is_eq(c, i), False{}, L.Dict.has(~Unit, L.Call.parts(x), i)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, +parts, _}:
      At.has.del(~Unit, parts, c, i)

def unpart.parts(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +k: U32, +i: U32) ->
  {I.c.part(L.Link.unpart(l, m, c), k, i) == Tt.pick(I.is_at(m, k), Tt.pick(U32.is_eq(c, i), False{}, I.c.part(l, k, i)), I.c.part(l, k, i)) : Bool}:
  match m:
    case Some{+u}:
      edit.del(l, u, unpart.f(c), k, x => L.Dict.has(~Unit, L.Call.parts(x), i), U32.is_eq(c, i), unpart.del(L.Link.call(l, u), c, i))
    case None{}:
      {==}
