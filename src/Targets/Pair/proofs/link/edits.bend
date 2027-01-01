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
import ./tables.bend as Tb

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

def edit.del.at(m: Maybe<&2, L.Call>, +l: L.Link, +c: U32, f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool, b: Bool, h: {I.call(l, c) == m : Maybe<&2, L.Call>},
  e: {p(f(L.Link.call(l, c))) == Tt.pick(b, False{}, p(L.Link.call(l, c))) : Bool}) ->
  {I.of(L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, c, f(Maybe.default(&2, L.Call, m, L.Call.none()))), k, p) == Tt.pick(U32.is_eq(c, k), Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  match m:
    case Some{+x}:
      Equal.trans(Bool, I.of(L.Link.put(l, c, f(x)), k, p), Tt.pick(U32.is_eq(c, k), p(f(x)), I.of(l, k, p)), Tt.pick(U32.is_eq(c, k), Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)),
        At.of.put(l, c, f(x), k, p), some.at(U32.is_eq(c, k), l, c, k, p, p(f(x)), b, {==}, some.is(l, c, x, f, p, b, h, e)))
    case None{}:
      none.at(U32.is_eq(c, k), b, l, c, k, p, {==}, h)

# a question that gets less, when b
def edit.del(+l: L.Link, +c: U32, f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool, +b: Bool, e: {p(f(L.Link.call(l, c))) == Tt.pick(b, False{}, p(L.Link.call(l, c))) : Bool}) ->
  {I.of(L.Link.edit(l, c, f), k, p) == Tt.pick(U32.is_eq(c, k), Tt.pick(b, False{}, I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  edit.del.at(I.call(l, c), l, c, f, k, p, b, {==}, e)

def pick.same(b: Bool, -a: Bool) -> {Tt.pick(b, a, a) == a : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a question that does not see the change
def edit.keep(+l: L.Link, +c: U32, f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool, e: {p(f(L.Link.call(l, c))) == p(L.Link.call(l, c)) : Bool}) -> {I.of(L.Link.edit(l, c, f), k, p) == I.of(l, k, p) : Bool}:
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

# Any other question
# ------------------

def edit.any(+l: L.Link, +c: U32, f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool,
  e: @-a: U32 -> @-b: L.Who -> @-c: U32 -> @-d: Maybe<&2, U32> -> @-g: Maybe<&2, U32> -> @-h: Bool -> @-i: L.Runs -> @-j: L.Answer -> @-k: L.Marks() -> @-m: L.Marks() ->
    {p(f(L.Call{a, b, c, d, g, h, i, j, k, m})) == p(L.Call{a, b, c, d, g, h, i, j, k, m}) : Bool}) -> {I.of(L.Link.edit(l, c, f), k, p) == I.of(l, k, p) : Bool}:
  edit.keep(l, c, f, k, p, At.any.call(Bool, L.Link.call(l, c), f, p, e))

def unpart.main(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> {L.Link.main(L.Link.unpart(l, m, c)) == L.Link.main(l) : Bool}:
  match m:
    case Some{+k}:
      edit.main.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, unpart.f(c, L.Link.call(l, k)))
    case None{}:
      {==}

def unpart.shapes(+l: L.Link, m: Maybe<&2, U32>, +c: U32) -> {L.Link.shapes(L.Link.unpart(l, m, c)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match m:
    case Some{+k}:
      edit.shapes.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, unpart.f(c, L.Link.call(l, k)))
    case None{}:
      {==}

def unpart.keep(+l: L.Link, m: Maybe<&2, U32>, +c: U32, +k: U32, -p: L.Call -> Bool,
  e: @-a: U32 -> @-b: L.Who -> @-c2: U32 -> @-d: Maybe<&2, U32> -> @-g: Maybe<&2, U32> -> @-h: Bool -> @-i: L.Runs -> @-j: L.Answer -> @-k: L.Marks() -> @-m: L.Marks() ->
    {p(unpart.f(c, L.Call{a, b, c2, d, g, h, i, j, k, m})) == p(L.Call{a, b, c2, d, g, h, i, j, k, m}) : Bool}) -> {I.of(L.Link.unpart(l, m, c), k, p) == I.of(l, k, p) : Bool}:
  match m:
    case Some{+u}:
      edit.any(l, u, unpart.f(c), k, p, e)
    case None{}:
      {==}

# A call goes to the outside
# --------------------------

def some.pick(b: Bool, -m: Maybe<&2, Unit>) -> {Maybe.is_some(&2, Unit, Tb.pick(Unit, b, Some{Unit{}}, m)) == Tt.pick(b, True{}, Maybe.is_some(&2, Unit, m)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def sent.f(+c: U32, +x: L.Call) -> L.Call:
  L.Call.with_away(x, L.Marks.add(L.Call.away(x), c))

def sent.add(x: L.Call, +c: U32, +i: U32) -> {L.Dict.has(~Unit, L.Call.away(sent.f(c, x)), i) == Tt.pick(U32.is_eq(c, i), True{}, L.Dict.has(~Unit, L.Call.away(x), i)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, +away}:
      %Equal.sym(Maybe<&2, Unit>, Tr.Tree.get(~Unit, Tr.Tree.add(~Unit, away, c, Unit{}), i), Tb.pick(Unit, U32.is_eq(c, i), Some{Unit{}}, Tr.Tree.get(~Unit, away, i)), Tb.dict.add(~Unit, away, c, Unit{}, i)) : {Maybe.is_some(&2, Unit, _) == Tt.pick(U32.is_eq(c, i), True{}, L.Dict.has(~Unit, away, i)) : Bool}
      some.pick(U32.is_eq(c, i), Tr.Tree.get(~Unit, away, i))

def sent.side(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32, +v: L.Who) -> {L.Link.side(L.Link.away(l, w, m, c), v) == L.Link.side(l, v) : L.Side}:
  match w m:
    case L.Who.out{} Some{+k}:
      edit.side.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, sent.f(c, L.Link.call(l, k)), v)
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def sent.main(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32) -> {L.Link.main(L.Link.away(l, w, m, c)) == L.Link.main(l) : Bool}:
  match w m:
    case L.Who.out{} Some{+k}:
      edit.main.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, sent.f(c, L.Link.call(l, k)))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def sent.shapes(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32) -> {L.Link.shapes(L.Link.away(l, w, m, c)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match w m:
    case L.Who.out{} Some{+k}:
      edit.shapes.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, sent.f(c, L.Link.call(l, k)))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def sent.keep(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32, +k: U32, -p: L.Call -> Bool,
  e: @-a: U32 -> @-b: L.Who -> @-c2: U32 -> @-d: Maybe<&2, U32> -> @-g: Maybe<&2, U32> -> @-h: Bool -> @-i: L.Runs -> @-j: L.Answer -> @-k: L.Marks() -> @-m: L.Marks() ->
    {p(sent.f(c, L.Call{a, b, c2, d, g, h, i, j, k, m})) == p(L.Call{a, b, c2, d, g, h, i, j, k, m}) : Bool}) -> {I.of(L.Link.away(l, w, m, c), k, p) == I.of(l, k, p) : Bool}:
  match w m:
    case L.Who.out{} Some{+u}:
      edit.any(l, u, sent.f(c), k, p, e)
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def add.some(b: Bool, +l: L.Link, +c: U32, +k: U32, +x: L.Call, +y: L.Call, -p: L.Call -> Bool, +z: Bool, +ek: {U32.is_eq(c, k) == b : Bool}, +h: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, e: {p(y) == Tt.pick(z, True{}, p(x)) : Bool}) ->
  {Tt.pick(b, p(y), I.of(l, k, p)) == Tt.pick(b, Tt.pick(z, I.c.has(l, k), I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %Q.eq.of(c, k, ek) : {p(y) == Tt.pick(z, I.c.has(l, _), I.of(l, _, p)) : Bool}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{x}, h) : {p(y) == Tt.pick(z, Maybe.is_some(&2, L.Call, _), I.there(L.Call, _, p)) : Bool}
      e

def add.none.pick(z: Bool) -> {False{} == Tt.pick(z, False{}, False{}) : Bool}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

def add.none(b: Bool, +l: L.Link, +c: U32, +k: U32, -p: L.Call -> Bool, +z: Bool, +ek: {U32.is_eq(c, k) == b : Bool}, +h: {I.call(l, c) == None{} : Maybe<&2, L.Call>}) -> {I.of(l, k, p) == Tt.pick(b, Tt.pick(z, I.c.has(l, k), I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      %Q.eq.of(c, k, ek) : {I.of(l, _, p) == Tt.pick(z, I.c.has(l, _), I.of(l, _, p)) : Bool}
      %Equal.sym(Maybe<&2, L.Call>, I.call(l, c), None{}, h) : {I.there(L.Call, _, p) == Tt.pick(z, Maybe.is_some(&2, L.Call, _), I.there(L.Call, _, p)) : Bool}
      add.none.pick(z)

def edit.add.at(m: Maybe<&2, L.Call>, +l: L.Link, +c: U32, f: L.Call -> L.Call, +k: U32, -p: L.Call -> Bool, +z: Bool, +h: {I.call(l, c) == m : Maybe<&2, L.Call>}, e: {p(f(L.Link.call(l, c))) == Tt.pick(z, True{}, p(L.Link.call(l, c))) : Bool}) ->
  {I.of(L.Link.edit.if(Maybe.is_some(&2, L.Call, m), l, c, f(Maybe.default(&2, L.Call, m, L.Call.none()))), k, p) == Tt.pick(U32.is_eq(c, k), Tt.pick(z, I.c.has(l, k), I.of(l, k, p)), I.of(l, k, p)) : Bool}:
  match m:
    case Some{+x}:
      +y = {f(x) : L.Call}
      Equal.trans(Bool, I.of(L.Link.put(l, c, y), k, p), Tt.pick(U32.is_eq(c, k), p(y), I.of(l, k, p)), Tt.pick(U32.is_eq(c, k), Tt.pick(z, I.c.has(l, k), I.of(l, k, p)), I.of(l, k, p)), At.of.put(l, c, y, k, p),
        add.some(U32.is_eq(c, k), l, c, k, x, y, p, z, {==}, h, (%h : {p(f(Maybe.default(&2, L.Call, _, L.Call.none()))) == Tt.pick(z, True{}, p(Maybe.default(&2, L.Call, _, L.Call.none()))) : Bool}; e)))
    case None{}:
      add.none(U32.is_eq(c, k), l, c, k, p, z, {==}, h)

def sent.away(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32, +k: U32, +i: U32) ->
  {I.c.away(L.Link.away(l, w, m, c), k, i) == Tt.pick(L.Who.is_same(w, L.Who.out{}) && I.is_at(m, k), Tt.pick(U32.is_eq(c, i), I.c.has(l, k), I.c.away(l, k, i)), I.c.away(l, k, i)) : Bool}:
  match w m:
    case L.Who.out{} Some{+u}:
      edit.add.at(I.call(l, u), l, u, z => sent.f(c, z), k, x => L.Dict.has(~Unit, L.Call.away(x), i), U32.is_eq(c, i), {==}, sent.add(L.Link.call(l, u), c, i))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

# The root
# --------

def back.f(+c: U32, +x: L.Call) -> L.Call:
  L.Call.with_away(x, Tr.Tree.del(~Unit, L.Call.away(x), c))

def back.del(x: L.Call, +c: U32, +i: U32) -> {L.Dict.has(~Unit, L.Call.away(back.f(c, x)), i) == Tt.pick(U32.is_eq(c, i), False{}, L.Dict.has(~Unit, L.Call.away(x), i)) : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, +away}:
      At.has.del(~Unit, away, c, i)

def back.side(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32, +v: L.Who) -> {L.Link.side(L.Link.back(l, w, m, c), v) == L.Link.side(l, v) : L.Side}:
  match w m:
    case L.Who.out{} Some{+k}:
      edit.side.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, back.f(c, L.Link.call(l, k)), v)
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def back.main(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32) -> {L.Link.main(L.Link.back(l, w, m, c)) == L.Link.main(l) : Bool}:
  match w m:
    case L.Who.out{} Some{+k}:
      edit.main.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, back.f(c, L.Link.call(l, k)))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def back.shapes(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32) -> {L.Link.shapes(L.Link.back(l, w, m, c)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match w m:
    case L.Who.out{} Some{+k}:
      edit.shapes.if(L.Dict.has(~L.Call, L.Link.calls(l), k), l, k, back.f(c, L.Link.call(l, k)))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def back.keep(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32, +k: U32, -p: L.Call -> Bool,
  e: @-a: U32 -> @-b: L.Who -> @-c2: U32 -> @-d: Maybe<&2, U32> -> @-g: Maybe<&2, U32> -> @-h: Bool -> @-i: L.Runs -> @-j: L.Answer -> @-k: L.Marks() -> @-m: L.Marks() ->
    {p(back.f(c, L.Call{a, b, c2, d, g, h, i, j, k, m})) == p(L.Call{a, b, c2, d, g, h, i, j, k, m}) : Bool}) -> {I.of(L.Link.back(l, w, m, c), k, p) == I.of(l, k, p) : Bool}:
  match w m:
    case L.Who.out{} Some{+u}:
      edit.any(l, u, back.f(c), k, p, e)
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

def back.away(+l: L.Link, w: L.Who, m: Maybe<&2, U32>, +c: U32, +k: U32, +i: U32) ->
  {I.c.away(L.Link.back(l, w, m, c), k, i) == Tt.pick(L.Who.is_same(w, L.Who.out{}) && I.is_at(m, k), Tt.pick(U32.is_eq(c, i), False{}, I.c.away(l, k, i)), I.c.away(l, k, i)) : Bool}:
  match w m:
    case L.Who.out{} Some{+u}:
      edit.del(l, u, back.f(c), k, x => L.Dict.has(~Unit, L.Call.away(x), i), U32.is_eq(c, i), back.del(L.Link.call(l, u), c, i))
    case L.Who.out{} None{}:
      {==}
    case L.Who.one{} _:
      {==}
    case L.Who.two{} _:
      {==}

# A call that lists nothing any longer
# ------------------------------------

def bare.f(x: L.Call) -> L.Call:
  L.Call.with_parts(x, Tr.Tree.none{})

def bare(l: L.Link, c: U32) -> L.Link:
  L.Link.edit(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}))

def bare.side(+l: L.Link, +c: U32, +v: L.Who) -> {L.Link.side(bare(l, c), v) == L.Link.side(l, v) : L.Side}:
  edit.side.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, bare.f(L.Link.call(l, c)), v)

def bare.main(+l: L.Link, +c: U32) -> {L.Link.main(bare(l, c)) == L.Link.main(l) : Bool}:
  edit.main.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, bare.f(L.Link.call(l, c)))

def bare.shapes(+l: L.Link, +c: U32) -> {L.Link.shapes(bare(l, c)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  edit.shapes.if(L.Dict.has(~L.Call, L.Link.calls(l), c), l, c, bare.f(L.Link.call(l, c)))

def bare.keep(+l: L.Link, +c: U32, +k: U32, -p: L.Call -> Bool,
  e: @-a: U32 -> @-b: L.Who -> @-c2: U32 -> @-d: Maybe<&2, U32> -> @-g: Maybe<&2, U32> -> @-h: Bool -> @-i: L.Runs -> @-j: L.Answer -> @-k: L.Marks() -> @-m: L.Marks() ->
    {p(bare.f(L.Call{a, b, c2, d, g, h, i, j, k, m})) == p(L.Call{a, b, c2, d, g, h, i, j, k, m}) : Bool}) -> {I.of(bare(l, c), k, p) == I.of(l, k, p) : Bool}:
  edit.any(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}), k, p, e)

def bare.none(x: L.Call, -i: U32) -> {L.Dict.has(~Unit, L.Call.parts(bare.f(x)), i) == False{} : Bool}:
  match x:
    case L.Call{_, _, _, _, _, _, _, _, _, _}:
      {==}

def bare.part(+l: L.Link, +c: U32, +k: U32, +i: U32) -> {I.c.part(bare(l, c), k, i) == Tt.pick(U32.is_eq(c, k), False{}, I.c.part(l, k, i)) : Bool}:
  edit.del(l, c, y => L.Call.with_parts(y, Tr.Tree.none{}), k, x => L.Dict.has(~Unit, L.Call.parts(x), i), True{}, bare.none(L.Link.call(l, c), i))

# A call that is taken out
# ------------------------

def out(l: L.Link, +c: U32, +x: L.Call) -> L.Link:
  L.Link.tidy.if(True{}, l, c, x)

def lose.calls(a: L.Answer, l: L.Link) -> {L.Link.calls(L.Answer.lose(a, l)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match a l:
    case L.Answer.value{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case L.Answer.none{} _:
      {==}
    case L.Answer.local{} _:
      {==}

def lose.side(a: L.Answer, l: L.Link, v: L.Who) -> {L.Link.side(L.Answer.lose(a, l), v) == L.Link.side(l, v) : L.Side}:
  match a l v:
    case L.Answer.value{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Answer.value{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Answer.value{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}
    case L.Answer.none{} _ _:
      {==}
    case L.Answer.local{} _ _:
      {==}

def lose.main(a: L.Answer, l: L.Link) -> {L.Link.main(L.Answer.lose(a, l)) == L.Link.main(l) : Bool}:
  match a l:
    case L.Answer.value{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case L.Answer.none{} _:
      {==}
    case L.Answer.local{} _:
      {==}

def lose.shapes(a: L.Answer, l: L.Link) -> {L.Link.shapes(L.Answer.lose(a, l)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match a l:
    case L.Answer.value{_} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case L.Answer.none{} _:
      {==}
    case L.Answer.local{} _:
      {==}

# without the call, before what it used is lost
def less(l: L.Link, +c: U32, n: U32) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone}:
      L.Link.lose(L.Link{main, cap, slots, L.Supply.give(names, c), shapes, Tr.Tree.del(~L.Call, calls, c), one, two, out, places, ask, asked, loose, gone}, n)

def out.is(l: L.Link, +c: U32, +x: L.Call) -> {out(l, c, x) == L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x))) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def less.calls(l: L.Link, +c: U32, -n: U32) -> {L.Link.calls(less(l, c, n)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def less.side(l: L.Link, +c: U32, -n: U32, v: L.Who) -> {L.Link.side(less(l, c, n), v) == L.Link.side(l, v) : L.Side}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def less.main(l: L.Link, +c: U32, -n: U32) -> {L.Link.main(less(l, c, n)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def less.shapes(l: L.Link, +c: U32, -n: U32) -> {L.Link.shapes(less(l, c, n)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def out.calls(+l: L.Link, +c: U32, +x: L.Call) -> {L.Link.calls(out(l, c, x)) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : L.Dict(L.Call)}:
  %Equal.sym(L.Link, out(l, c, x), L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x))), out.is(l, c, x)) : {L.Link.calls(_) == Tr.Tree.del(~L.Call, L.Link.calls(l), c) : L.Dict(L.Call)}
  Equal.trans(L.Dict(L.Call), L.Link.calls(L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x)))), L.Link.calls(less(l, c, L.Call.node(x))), Tr.Tree.del(~L.Call, L.Link.calls(l), c),
    lose.calls(L.Call.answer(x), less(l, c, L.Call.node(x))), less.calls(l, c, L.Call.node(x)))

def out.side(+l: L.Link, +c: U32, +x: L.Call, +v: L.Who) -> {L.Link.side(out(l, c, x), v) == L.Link.side(l, v) : L.Side}:
  %Equal.sym(L.Link, out(l, c, x), L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x))), out.is(l, c, x)) : {L.Link.side(_, v) == L.Link.side(l, v) : L.Side}
  Equal.trans(L.Side, L.Link.side(L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x))), v), L.Link.side(less(l, c, L.Call.node(x)), v), L.Link.side(l, v),
    lose.side(L.Call.answer(x), less(l, c, L.Call.node(x)), v), less.side(l, c, L.Call.node(x), v))

def out.main(+l: L.Link, +c: U32, +x: L.Call) -> {L.Link.main(out(l, c, x)) == L.Link.main(l) : Bool}:
  %Equal.sym(L.Link, out(l, c, x), L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x))), out.is(l, c, x)) : {L.Link.main(_) == L.Link.main(l) : Bool}
  Equal.trans(Bool, L.Link.main(L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x)))), L.Link.main(less(l, c, L.Call.node(x))), L.Link.main(l),
    lose.main(L.Call.answer(x), less(l, c, L.Call.node(x))), less.main(l, c, L.Call.node(x)))

def out.shapes(+l: L.Link, +c: U32, +x: L.Call) -> {L.Link.shapes(out(l, c, x)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  %Equal.sym(L.Link, out(l, c, x), L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x))), out.is(l, c, x)) : {L.Link.shapes(_) == L.Link.shapes(l) : L.Dict(L.Shape)}
  Equal.trans(L.Dict(L.Shape), L.Link.shapes(L.Answer.lose(L.Call.answer(x), less(l, c, L.Call.node(x)))), L.Link.shapes(less(l, c, L.Call.node(x))), L.Link.shapes(l),
    lose.shapes(L.Call.answer(x), less(l, c, L.Call.node(x))), less.shapes(l, c, L.Call.node(x)))

def there.none(b: Bool, -m: Maybe<&2, L.Call>, -p: L.Call -> Bool) -> {I.there(L.Call, Tb.pick(L.Call, b, None{}, m), p) == Tt.pick(b, False{}, I.there(L.Call, m, p)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def out.of(+l: L.Link, +c: U32, +x: L.Call, +k: U32, -p: L.Call -> Bool) -> {I.of(out(l, c, x), k, p) == Tt.pick(U32.is_eq(c, k), False{}, I.of(l, k, p)) : Bool}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(out(l, c, x)), Tr.Tree.del(~L.Call, L.Link.calls(l), c), out.calls(l, c, x)) :
    {I.there(L.Call, Tr.Tree.get(~L.Call, _, k), p) == Tt.pick(U32.is_eq(c, k), False{}, I.of(l, k, p)) : Bool}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, L.Link.calls(l), c), k), Tb.pick(L.Call, U32.is_eq(c, k), None{}, I.call(l, k)), Tb.dict.del(~L.Call, L.Link.calls(l), c, k)) :
    {I.there(L.Call, _, p) == Tt.pick(U32.is_eq(c, k), False{}, I.of(l, k, p)) : Bool}
  there.none(U32.is_eq(c, k), I.call(l, k), p)

def out.has(+l: L.Link, +c: U32, +x: L.Call, +k: U32) -> {I.c.has(out(l, c, x), k) == Tt.pick(U32.is_eq(c, k), False{}, I.c.has(l, k)) : Bool}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(out(l, c, x)), Tr.Tree.del(~L.Call, L.Link.calls(l), c), out.calls(l, c, x)) :
    {L.Dict.has(~L.Call, _, k) == Tt.pick(U32.is_eq(c, k), False{}, I.c.has(l, k)) : Bool}
  At.has.del(~L.Call, L.Link.calls(l), c, k)

# Lists of what may be wrong for a while
# --------------------------------------

def nil.no(xs: L.Us(), -j: U32) -> {Tt.so(Bool.not(L.Us.are(xs)), Bool.not(I.has(xs, j))) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, _}:
      {==}

def freed.no(m: Maybe<&2, U32>) -> {I.there(U32, m, (+r) => False{}) == False{} : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def freed.none.at(m: Maybe<&2, L.Call>) -> {I.there(L.Call, m, y => I.there(U32, L.Call.root(y), (+r) => False{})) == False{} : Bool}:
  match m:
    case Some{y}:
      freed.no(L.Call.root(y))
    case None{}:
      {==}

def freed.none(+l: L.Link, +c: U32) -> {I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => False{})) == False{} : Bool}:
  freed.none.at(I.call(l, c))

def freed.root(m: Maybe<&2, U32>, +e: U32) -> {Tt.so(I.there(U32, m, (+r) => U32.is_eq(e, r) || False{}), I.is_at(m, e)) == True{} : Bool}:
  match m:
    case Some{+r}:
      %At.or.false(U32.is_eq(e, r)) : {Tt.so(_, U32.is_eq(r, e)) == True{} : Bool}
      At.eq.sym(e, r)
    case None{}:
      {==}

def freed.one.at(m: Maybe<&2, L.Call>, +e: U32) ->
  {Tt.so(I.there(L.Call, m, y => I.there(U32, L.Call.root(y), (+r) => U32.is_eq(e, r) || False{})), I.there(L.Call, m, y => I.is_at(L.Call.root(y), e))) == True{} : Bool}:
  match m:
    case Some{y}:
      freed.root(L.Call.root(y), e)
    case None{}:
      {==}

# a call of the only root that is freed
def freed.one(+l: L.Link, +c: U32, +e: U32) -> {Tt.so(I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => U32.is_eq(e, r) || False{})), I.c.root(l, c, e)) == True{} : Bool}:
  freed.one.at(I.call(l, c), e)

def both.so(a: Bool, b: Bool, h: {Tt.so(a, b) == True{} : Bool}, g: {Tt.so(b, a) == True{} : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.sym(Bool, False{}, True{}, h)
    case False{} True{}:
      g

def freed.at.root(m: Maybe<&2, U32>, +e: U32) -> {I.there(U32, m, (+r) => U32.is_eq(e, r) || False{}) == I.is_at(m, e) : Bool}:
  match m:
    case Some{+r}:
      %At.or.false(U32.is_eq(e, r)) : {_ == U32.is_eq(r, e) : Bool}
      both.so(U32.is_eq(e, r), U32.is_eq(r, e), At.eq.sym(e, r), At.eq.sym(r, e))
    case None{}:
      {==}

def freed.is.at(m: Maybe<&2, L.Call>, +e: U32) -> {I.there(L.Call, m, y => I.there(U32, L.Call.root(y), (+r) => U32.is_eq(e, r) || False{})) == I.there(L.Call, m, y => I.is_at(L.Call.root(y), e)) : Bool}:
  match m:
    case Some{y}:
      freed.at.root(L.Call.root(y), e)
    case None{}:
      {==}

def freed.is(+l: L.Link, +c: U32, +e: U32) -> {I.of(l, c, y => I.there(U32, L.Call.root(y), (+r) => U32.is_eq(e, r) || False{})) == I.c.root(l, c, e) : Bool}:
  freed.is.at(I.call(l, c), e)
