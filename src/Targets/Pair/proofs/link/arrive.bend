# Small steps of what a side says
# ===============================
#
# A block comes, a key gets a block or loses it, a call comes and goes to somebody, and the user says a word: what each question of the clauses has after it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../partner.bend as Pa
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./tables.bend as Tb
import ./atoms.bend as At

# The block n1 with the shape sh and the item it
# ----------------------------------------------

def entered(+l: L.Link, +n1: U32, +sh: L.Shape) -> L.Link:
  L.Link.with_shapes(l, Tr.Tree.add(~L.Shape, L.Link.shapes(l), n1, sh))

def items(+d: I.Items(), +n1: U32, +it: Bo.Item) -> I.Items():
  Tr.Tree.add(~Bo.Item, d, n1, it)

def enter.calls(l: L.Link, +n1: U32, +sh: L.Shape) -> {L.Link.calls(entered(l, n1, sh)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def enter.main(l: L.Link, +n1: U32, +sh: L.Shape) -> {L.Link.main(entered(l, n1, sh)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def enter.shapes(l: L.Link, +n1: U32, +sh: L.Shape) -> {L.Link.shapes(entered(l, n1, sh)) == Tr.Tree.add(~L.Shape, L.Link.shapes(l), n1, sh) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def enter.side(l: L.Link, +n1: U32, +sh: L.Shape, v: L.Who) -> {L.Link.side(entered(l, n1, sh), v) == L.Link.side(l, v) : L.Side}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def enter.shape(+l: L.Link, +n1: U32, +sh: L.Shape, +j: U32) -> {I.shape(entered(l, n1, sh), j) == Tb.pick(L.Shape, U32.is_eq(n1, j), Some{sh}, I.shape(l, j)) : Maybe<&2, L.Shape>}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(entered(l, n1, sh)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n1, sh), enter.shapes(l, n1, sh)) : {Tr.Tree.get(~L.Shape, _, j) == Tb.pick(L.Shape, U32.is_eq(n1, j), Some{sh}, I.shape(l, j)) : Maybe<&2, L.Shape>}
  Tb.dict.add(~L.Shape, L.Link.shapes(l), n1, sh, j)

def enter.node(+l: L.Link, +n1: U32, +sh: L.Shape, +j: U32) -> {I.l.node(entered(l, n1, sh), j) == Tt.pick(U32.is_eq(n1, j), True{}, I.l.node(l, j)) : Bool}:
  %Equal.sym(Maybe<&2, L.Shape>, I.shape(entered(l, n1, sh), j), Tb.pick(L.Shape, U32.is_eq(n1, j), Some{sh}, I.shape(l, j)), enter.shape(l, n1, sh, j)) : {Maybe.is_some(&2, L.Shape, _) == Tt.pick(U32.is_eq(n1, j), True{}, I.l.node(l, j)) : Bool}
  At.has.pick(L.Shape, U32.is_eq(n1, j), Some{sh}, I.shape(l, j), True{}, {==})

def there.pick(-A: Data, b: Bool, -y: A, -m: Maybe<&2, A>, -p: A -> Bool) -> {I.there(A, Tb.pick(A, b, Some{y}, m), p) == Tt.pick(b, p(y), I.there(A, m, p)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def enter.kid(+l: L.Link, +n1: U32, +sh: L.Shape, +j: U32, +k: U32) -> {I.l.kid(entered(l, n1, sh), j, k) == Tt.pick(U32.is_eq(n1, j), I.has(L.Shape.kids(sh), k), I.l.kid(l, j, k)) : Bool}:
  %Equal.sym(Maybe<&2, L.Shape>, I.shape(entered(l, n1, sh), j), Tb.pick(L.Shape, U32.is_eq(n1, j), Some{sh}, I.shape(l, j)), enter.shape(l, n1, sh, j)) : {I.there(L.Shape, _, x => I.has(L.Shape.kids(x), k)) == Tt.pick(U32.is_eq(n1, j), I.has(L.Shape.kids(sh), k), I.l.kid(l, j, k)) : Bool}
  there.pick(L.Shape, U32.is_eq(n1, j), sh, I.shape(l, j), x => I.has(L.Shape.kids(x), k))

def item.at(+d: I.Items(), +n1: U32, +it: Bo.Item, +j: U32) -> {I.item(items(d, n1, it), j) == Tb.pick(Bo.Item, U32.is_eq(n1, j), Some{it}, I.item(d, j)) : Maybe<&2, Bo.Item>}:
  Tb.dict.add(~Bo.Item, d, n1, it, j)

def items.item(+d: I.Items(), +n1: U32, +it: Bo.Item, +j: U32) -> {I.d.item(items(d, n1, it), j) == Tt.pick(U32.is_eq(n1, j), True{}, I.d.item(d, j)) : Bool}:
  %Equal.sym(Maybe<&2, Bo.Item>, I.item(items(d, n1, it), j), Tb.pick(Bo.Item, U32.is_eq(n1, j), Some{it}, I.item(d, j)), item.at(d, n1, it, j)) : {Maybe.is_some(&2, Bo.Item, _) == Tt.pick(U32.is_eq(n1, j), True{}, I.d.item(d, j)) : Bool}
  At.has.pick(Bo.Item, U32.is_eq(n1, j), Some{it}, I.item(d, j), True{}, {==})

# whether it is a value, and whether it is an offer
def is.val(it: Bo.Item) -> Bool:
  Maybe.is_some(&2, Fl.Val, Ro.Item.value(Some{it}))

def is.call(it: Bo.Item) -> Bool:
  Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(Some{it}))

def val.pick(b: Bool, -it: Bo.Item, -m: Maybe<&2, Bo.Item>) -> {Maybe.is_some(&2, Fl.Val, Ro.Item.value(Tb.pick(Bo.Item, b, Some{it}, m))) == Tt.pick(b, is.val(it), Maybe.is_some(&2, Fl.Val, Ro.Item.value(m))) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def call.pick(b: Bool, -it: Bo.Item, -m: Maybe<&2, Bo.Item>) -> {Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(Tb.pick(Bo.Item, b, Some{it}, m))) == Tt.pick(b, is.call(it), Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(m))) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def items.value(+d: I.Items(), +n1: U32, +it: Bo.Item, +j: U32) -> {I.d.value(items(d, n1, it), j) == Tt.pick(U32.is_eq(n1, j), is.val(it), I.d.value(d, j)) : Bool}:
  %Equal.sym(Maybe<&2, Bo.Item>, I.item(items(d, n1, it), j), Tb.pick(Bo.Item, U32.is_eq(n1, j), Some{it}, I.item(d, j)), item.at(d, n1, it, j)) : {Maybe.is_some(&2, Fl.Val, Ro.Item.value(_)) == Tt.pick(U32.is_eq(n1, j), is.val(it), I.d.value(d, j)) : Bool}
  val.pick(U32.is_eq(n1, j), it, I.item(d, j))

def items.call(+d: I.Items(), +n1: U32, +it: Bo.Item, +j: U32) -> {Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(items(d, n1, it), j))) == Tt.pick(U32.is_eq(n1, j), is.call(it), Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, j)))) : Bool}:
  %Equal.sym(Maybe<&2, Bo.Item>, I.item(items(d, n1, it), j), Tb.pick(Bo.Item, U32.is_eq(n1, j), Some{it}, I.item(d, j)), item.at(d, n1, it, j)) : {Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(_)) == Tt.pick(U32.is_eq(n1, j), is.call(it), Maybe.is_some(&2, Pa.Offer, Ro.Item.offer(I.item(d, j)))) : Bool}
  call.pick(U32.is_eq(n1, j), it, I.item(d, j))

def eq.flip.if(a: Bool, b: Bool, +n: U32, +k: U32, ea: {U32.is_eq(n, k) == a : Bool}, eb: {U32.is_eq(k, n) == b : Bool}) -> {a == b : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case False{} False{}:
      {==}
    case True{} False{}:
      Equal.trans(Bool, True{}, U32.is_eq(k, n), False{}, Equal.sym(Bool, U32.is_eq(k, n), True{}, (%Equal.sym(U32, n, k, Q.eq.of(n, k, ea)) : {U32.is_eq(k, _) == True{} : Bool}; Q.eq.same(k))), eb)
    case False{} True{}:
      Equal.trans(Bool, False{}, U32.is_eq(n, k), True{}, Equal.sym(Bool, U32.is_eq(n, k), False{}, ea), (%Equal.sym(U32, k, n, Q.eq.of(k, n, eb)) : {U32.is_eq(n, _) == True{} : Bool}; Q.eq.same(n)))

def eq.flip(+n: U32, +k: U32) -> {U32.is_eq(n, k) == U32.is_eq(k, n) : Bool}:
  eq.flip.if(U32.is_eq(n, k), U32.is_eq(k, n), n, k, {==}, {==})

def offer.there(m: Maybe<&2, L.Call>, +d: I.Items(), +n1: U32, +it: Bo.Item) -> {I.there(L.Call, m, x => Maybe.is_some(&2, Pa.Offer, I.offer(items(d, n1, it), x))) == Tt.pick(I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), n1)), is.call(it), I.there(L.Call, m, x => Maybe.is_some(&2, Pa.Offer, I.offer(d, x)))) : Bool}:
  match m:
    case Some{+x}:
      %eq.flip(n1, L.Call.node(x)) : {Maybe.is_some(&2, Pa.Offer, I.offer(items(d, n1, it), x)) == Tt.pick(_, is.call(it), Maybe.is_some(&2, Pa.Offer, I.offer(d, x))) : Bool}
      items.call(d, n1, it, L.Call.node(x))
    case None{}:
      {==}

def enter.offer(+l: L.Link, +d: I.Items(), +n1: U32, +sh: L.Shape, +it: Bo.Item, +c: U32) -> {I.d.offer(entered(l, n1, sh), items(d, n1, it), c) == Tt.pick(I.c.node(l, c, n1), is.call(it), I.d.offer(l, d, c)) : Bool}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(entered(l, n1, sh)), L.Link.calls(l), enter.calls(l, n1, sh)) : {I.there(L.Call, Tr.Tree.get(~L.Call, _, c), x => Maybe.is_some(&2, Pa.Offer, I.offer(items(d, n1, it), x))) == Tt.pick(I.c.node(l, c, n1), is.call(it), I.d.offer(l, d, c)) : Bool}
  offer.there(I.call(l, c), d, n1, it)

def says.at(a: L.Answer, +d: I.Items(), +n1: U32, +it: Bo.Item) -> {I.Answer.says(a, items(d, n1, it)) == Tt.pick(I.Answer.at(a, n1), is.val(it), I.Answer.says(a, d)) : Bool}:
  match a:
    case L.Answer.value{+v}:
      %eq.flip(n1, v) : {I.d.value(items(d, n1, it), v) == Tt.pick(_, is.val(it), I.d.value(d, v)) : Bool}
      items.value(d, n1, it, v)
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

def answer.there(m: Maybe<&2, L.Call>, +d: I.Items(), +n1: U32, +it: Bo.Item) -> {I.there(L.Call, m, x => I.Answer.says(L.Call.answer(x), items(d, n1, it))) == Tt.pick(I.there(L.Call, m, x => I.Answer.at(L.Call.answer(x), n1)), is.val(it), I.there(L.Call, m, x => I.Answer.says(L.Call.answer(x), d))) : Bool}:
  match m:
    case Some{+x}:
      says.at(L.Call.answer(x), d, n1, it)
    case None{}:
      {==}

def enter.answer(+l: L.Link, +d: I.Items(), +n1: U32, +sh: L.Shape, +it: Bo.Item, +c: U32) -> {I.d.answer(entered(l, n1, sh), items(d, n1, it), c) == Tt.pick(I.c.value(l, c, n1), is.val(it), I.d.answer(l, d, c)) : Bool}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(entered(l, n1, sh)), L.Link.calls(l), enter.calls(l, n1, sh)) : {I.there(L.Call, Tr.Tree.get(~L.Call, _, c), x => I.Answer.says(L.Call.answer(x), items(d, n1, it))) == Tt.pick(I.c.value(l, c, n1), is.val(it), I.d.answer(l, d, c)) : Bool}
  answer.there(I.call(l, c), d, n1, it)

# A key
# -----

def at.add(+t: L.Dict(U32), +k1: U32, +n1: U32, +k: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k1, n1), k), j) == Tt.pick(U32.is_eq(k1, k), U32.is_eq(n1, j), I.is_at(Tr.Tree.get(~U32, t, k), j)) : Bool}:
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, Tr.Tree.add(~U32, t, k1, n1), k), Tb.pick(U32, U32.is_eq(k1, k), Some{n1}, Tr.Tree.get(~U32, t, k)), Tb.dict.add(~U32, t, k1, n1, k)) : {I.is_at(_, j) == Tt.pick(U32.is_eq(k1, k), U32.is_eq(n1, j), I.is_at(Tr.Tree.get(~U32, t, k), j)) : Bool}
  there.pick(U32, U32.is_eq(k1, k), n1, Tr.Tree.get(~U32, t, k), n => U32.is_eq(n, j))

def key.at(s: L.Side, +k1: U32, +n1: U32, +k: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(L.Side.with_keys(s, Tr.Tree.add(~U32, L.Side.keys(s), k1, n1))), k), j) == Tt.pick(U32.is_eq(k1, k), U32.is_eq(n1, j), I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), k), j)) : Bool}:
  match s:
    case L.Side{_, +keys, _, _, _, _, _, _, _, _, _, _, _, _}:
      at.add(keys, k1, n1, k, j)

def unkey.at(s: L.Side, +k1: U32, +k: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.keys(L.Side.with_keys(s, Tr.Tree.del(~U32, L.Side.keys(s), k1))), k), j) == Tt.pick(U32.is_eq(k1, k), False{}, I.is_at(Tr.Tree.get(~U32, L.Side.keys(s), k), j)) : Bool}:
  match s:
    case L.Side{_, +keys, _, _, _, _, _, _, _, _, _, _, _, _}:
      At.at.del(keys, k1, k, j)

# A call
# ------

def open.at(s: L.Side, +t: U32, +e: U32, +k: U32, +j: U32) -> {I.is_at(Tr.Tree.get(~U32, L.Side.open(L.Side.with_open(s, Tr.Tree.add(~U32, L.Side.open(s), t, e))), k), j) == Tt.pick(U32.is_eq(t, k), U32.is_eq(e, j), I.is_at(Tr.Tree.get(~U32, L.Side.open(s), k), j)) : Bool}:
  match s:
    case L.Side{_, _, +open, _, _, _, _, _, _, _, _, _, _, _}:
      at.add(open, t, e, k, j)

def marks.at(+t: L.Marks(), +e: U32, +j: U32) -> {L.Dict.has(~Unit, L.Marks.add(t, e), j) == Tt.pick(U32.is_eq(e, j), True{}, L.Dict.has(~Unit, t, j)) : Bool}:
  %Equal.sym(Maybe<&2, Unit>, Tr.Tree.get(~Unit, Tr.Tree.add(~Unit, t, e, Unit{}), j), Tb.pick(Unit, U32.is_eq(e, j), Some{Unit{}}, Tr.Tree.get(~Unit, t, j)), Tb.dict.add(~Unit, t, e, Unit{}, j)) : {Maybe.is_some(&2, Unit, _) == Tt.pick(U32.is_eq(e, j), True{}, L.Dict.has(~Unit, t, j)) : Bool}
  At.has.pick(Unit, U32.is_eq(e, j), Some{Unit{}}, Tr.Tree.get(~Unit, t, j), True{}, {==})

def work.at(s: L.Side, +e: U32, +j: U32) -> {L.Dict.has(~Unit, L.Side.work(L.Side.add_work(s, e)), j) == Tt.pick(U32.is_eq(e, j), True{}, L.Dict.has(~Unit, L.Side.work(s), j)) : Bool}:
  match s:
    case L.Side{_, _, _, +work, _, _, _, _, _, _, _, _, _, _}:
      marks.at(work, e, j)

def near.at(s: L.Side, +e: U32, +j: U32) -> {L.Dict.has(~Unit, L.Side.near(L.Side.with_near(s, L.Marks.add(L.Side.near(s), e))), j) == Tt.pick(U32.is_eq(e, j), True{}, L.Dict.has(~Unit, L.Side.near(s), j)) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, +near, _, _, _, _, _, _}:
      marks.at(near, e, j)

# whether a call is there after another one came
def has.put(+l: L.Link, +c: U32, +y: L.Call, +j: U32) -> {I.c.has(L.Link.put(l, c, y), j) == Tt.pick(U32.is_eq(c, j), True{}, I.c.has(l, j)) : Bool}:
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.put(l, c, y)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), At.put.calls(l, c, y)) : {Maybe.is_some(&2, L.Call, Tr.Tree.get(~L.Call, _, j)) == Tt.pick(U32.is_eq(c, j), True{}, I.c.has(l, j)) : Bool}
  %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), j), Tb.pick(L.Call, U32.is_eq(c, j), Some{y}, I.call(l, j)), Tb.dict.add(~L.Call, L.Link.calls(l), c, y, j)) : {Maybe.is_some(&2, L.Call, _) == Tt.pick(U32.is_eq(c, j), True{}, I.c.has(l, j)) : Bool}
  At.has.pick(L.Call, U32.is_eq(c, j), Some{y}, I.call(l, j), True{}, {==})

# The word of the user
# --------------------

def user.at(s: L.Side, -x: Ro.Say<L.Body>) -> {Maybe.is_some(&2, Ro.Say<L.Body>, L.Side.user(L.Side.with_user(s, Some{x}))) == True{} : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
