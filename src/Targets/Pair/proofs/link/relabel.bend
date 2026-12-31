# The same link with more in its tables
# =====================================
#
# d says what each node is, and g how deep each call is. A new node, or a new call, gets an entry there first. For the link as it is nothing changes.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./sees.bend as Se
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def On(b: Bool, P: Data) -> Data:
  match b:
    case True{}:
      P
    case False{}:
      Unit

def on(b: Bool, -P: Data, h: On(b, P), e: So(b)) -> P:
  match b:
    case True{}:
      h
    case False{}:
      K.ff(P, e)

def Items(-l: L.Link, -d: I.Items(), -d2: I.Items()) -> Data:
  Ev.Every(n => On(I.l.node(l, n), {I.item(d2, n) == I.item(d, n) : Maybe<&2, Bo.Item>}))

def Ranks(-l: L.Link, -g: I.Ranks(), -g2: I.Ranks()) -> Data:
  Ev.Every(c => On(I.c.has(l, c), {I.rank(g2, c) == I.rank(g, c) : Nat}))

def mp(a: Bool, -b: Bool, h: So(Tt.so(a, b)), e: So(a)) -> So(b):
  match a:
    case True{}:
      h
    case False{}:
      K.ff(So(b), e)

def so.map(a: Bool, -b: Bool, -c: Bool, h: So(Tt.so(a, b)), f: So(a) -> So(b) -> So(c)) -> So(Tt.so(a, c)):
  match a:
    case True{}:
      f({==})(h)
    case False{}:
      {==}

def by.same(-A: Data, -B: Data, m: Maybe<&2, A>, -f: A -> Maybe<&2, B>, -g: A -> Maybe<&2, B>, h: @+x: A -> {m == Some{x} : Maybe<&2, A>} -> {f(x) == g(x) : Maybe<&2, B>}) -> {I.by(A, B, m, f) == I.by(A, B, m, g) : Maybe<&2, B>}:
  match m:
    case Some{+x}:
      h(x)({==})
    case None{}:
      {==}

def at.self(-m: Maybe<&2, U32>, +n: U32, e: {m == Some{n} : Maybe<&2, U32>}) -> So(I.is_at(m, n)):
  %Equal.sym(Maybe<&2, U32>, m, Some{n}, e) : So(I.is_at(_, n))
  At.eq.refl(n)

# The nodes that are used are there
# ---------------------------------

def key.node(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +k: U32, +n: U32, e: {Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, v)), k) == Some{n} : Maybe<&2, U32>}) -> So(I.l.node(l, n)):
  mp(I.s.key(l, v, k, n), I.l.node(l, n), Ge.key_node(l, d, g, x, old, v, k, n, 0), at.self(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, v)), k), n, e))

def cell.node(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +v: L.Who, +k: U32, +n: U32, e: {Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, v))), k) == Some{n} : Maybe<&2, U32>}) -> So(I.l.node(l, n)):
  Se.and.l(I.l.node(l, n), I.s.has(l, v, n, k) && Tt.so(L.Who.is_same(v, L.Who.out{}), U32.is_eq(n, k)),
    mp(I.s.cell(l, v, k, n), I.l.node(l, n) && (I.s.has(l, v, n, k) && Tt.so(L.Who.is_same(v, L.Who.out{}), U32.is_eq(n, k))), Ge.cell_node(l, d, g, x, old, v, k, n, 0), at.self(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, v))), k), n, e)))

def call.node(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +y: L.Call, e: {I.call(l, c) == Some{y} : Maybe<&2, L.Call>}) -> So(I.l.node(l, L.Call.node(y))):
  mp(I.c.node(l, c, L.Call.node(y)), I.l.node(l, L.Call.node(y)), Ge.call_node(l, d, g, x, old, L.Who.one{}, c, L.Call.node(y), 0),
    (%Equal.sym(Bool, I.c.node(l, c, L.Call.node(y)), U32.is_eq(L.Call.node(y), L.Call.node(y)), At.of.at(l, c, y, z => U32.is_eq(L.Call.node(z), L.Call.node(y)), e)) : So(_); At.eq.refl(L.Call.node(y))))

def value.node(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +y: L.Call, +n: U32, e: {I.call(l, c) == Some{y} : Maybe<&2, L.Call>}, ea: {L.Call.answer(y) == L.Answer.value{n} : L.Answer}) -> So(I.l.node(l, n)):
  mp(I.c.value(l, c, n), I.l.node(l, n), Ge.answer_node(l, d, g, x, old, L.Who.one{}, c, n, 0),
    (%Equal.sym(Bool, I.c.value(l, c, n), I.Answer.at(L.Call.answer(y), n), At.of.at(l, c, y, z => I.Answer.at(L.Call.answer(z), n), e)) : So(_); %Equal.sym(L.Answer, L.Call.answer(y), L.Answer.value{n}, ea) : So(I.Answer.at(_, n)); At.eq.refl(n)))

# What the tables say of them
# ---------------------------

def item(+l: L.Link, -d: I.Items(), -d2: I.Items(), kd: Items(l, d, d2), +n: U32, e: So(I.l.node(l, n))) -> {I.item(d2, n) == I.item(d, n) : Maybe<&2, Bo.Item>}:
  on(I.l.node(l, n), {I.item(d2, n) == I.item(d, n) : Maybe<&2, Bo.Item>}, Ev.out(j => On(I.l.node(l, j), {I.item(d2, j) == I.item(d, j) : Maybe<&2, Bo.Item>}), kd, n), e)

def offer(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Items(l, d, d2), +c: U32, +y: L.Call, e: {I.call(l, c) == Some{y} : Maybe<&2, L.Call>}) -> {I.offer(d2, y) == I.offer(d, y) : Maybe<&2, Pa.Offer>}:
  Equal.cong(Maybe<&2, Bo.Item>, Maybe<&2, Pa.Offer>, z => Ro.Item.offer(z), I.item(d2, L.Call.node(y)), I.item(d, L.Call.node(y)), item(l, d, d2, kd, L.Call.node(y), call.node(l, d, g, x, old, c, y, e)))

def says.at(a: L.Answer, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Items(l, d, d2), +c: U32, +y: L.Call, +e: {I.call(l, c) == Some{y} : Maybe<&2, L.Call>}, +ea: {L.Call.answer(y) == a : L.Answer}) -> {I.Answer.says(a, d2) == I.Answer.says(a, d) : Bool}:
  match a:
    case L.Answer.value{+n}:
      Equal.cong(Maybe<&2, Bo.Item>, Bool, z => Maybe.is_some(&2, Fl.Val, Ro.Item.value(z)), I.item(d2, n), I.item(d, n), item(l, d, d2, kd, n, value.node(l, d, g, x, old, c, y, n, e, ea)))
    case L.Answer.none{}:
      {==}
    case L.Answer.local{}:
      {==}

# The clauses
# -----------

def offers(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Items(l, d, d2), +c: U32, +e: {I.call(l, c) == m : Maybe<&2, L.Call>}) -> {I.there(L.Call, m, y => Maybe.is_some(&2, Pa.Offer, I.offer(d2, y))) == I.there(L.Call, m, y => Maybe.is_some(&2, Pa.Offer, I.offer(d, y))) : Bool}:
  match m:
    case Some{+y}:
      Equal.cong(Maybe<&2, Pa.Offer>, Bool, z => Maybe.is_some(&2, Pa.Offer, z), I.offer(d2, y), I.offer(d, y), offer(l, d, g, x, old, d2, kd, c, y, e))
    case None{}:
      {==}

def answers(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +d2: I.Items(), +kd: Items(l, d, d2), +c: U32, +e: {I.call(l, c) == m : Maybe<&2, L.Call>}) -> {I.there(L.Call, m, y => I.Answer.says(L.Call.answer(y), d2)) == I.there(L.Call, m, y => I.Answer.says(L.Call.answer(y), d)) : Bool}:
  match m:
    case Some{+y}:
      says.at(L.Call.answer(y), l, d, g, x, old, d2, kd, c, y, e, {==})
    case None{}:
      {==}

def offer.is(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +kd: Items(l, d, d2), +kg: Ranks(l, g, g2), +c: U32, +k: U32, h: So(Tt.so(I.c.has(l, c), I.d.offer(l, d, c)))) -> So(Tt.so(I.c.has(l, c), I.d.offer(l, d2, c))):
  %Equal.sym(Bool, I.d.offer(l, d2, c), I.d.offer(l, d, c), offers(I.call(l, c), l, d, g, x, old, d2, kd, c, {==})) : So(Tt.so(I.c.has(l, c), _))
  h

def value.is(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +kd: Items(l, d, d2), +kg: Ranks(l, g, g2), +c: U32, +k: U32, h: So(Tt.so(I.c.has(l, c), I.d.answer(l, d, c)))) -> So(Tt.so(I.c.has(l, c), I.d.answer(l, d2, c))):
  %Equal.sym(Bool, I.d.answer(l, d2, c), I.d.answer(l, d, c), answers(I.call(l, c), l, d, g, x, old, d2, kd, c, {==})) : So(Tt.so(I.c.has(l, c), _))
  h

def item.is(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +kd: Items(l, d, d2), +kg: Ranks(l, g, g2), +c: U32, +k: U32, h: So(Tt.so(I.l.node(l, c), I.d.item(d, c)))) -> So(Tt.so(I.l.node(l, c), I.d.item(d2, c))):
  so.map(I.l.node(l, c), I.d.item(d, c), I.d.item(d2, c), h, n => i => (%Equal.sym(Maybe<&2, Bo.Item>, I.item(d2, c), I.item(d, c), item(l, d, d2, kd, c, n)) : So(Maybe.is_some(&2, Bo.Item, _)); i))

def and.keep(a: Bool, -b: Bool, -c: Bool, h: So(a && b), f: So(a) -> So(b) -> So(c)) -> So(a && c):
  match a:
    case True{}:
      f({==})(h)
    case False{}:
      K.ff(So(False{}), h)

def kids.is(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +kd: Items(l, d, d2), +kg: Ranks(l, g, g2), +c: U32, +k: U32, h: So(Tt.so(I.l.kid(l, c, k), I.l.node(l, k) && I.d.value(d, k)))) -> So(Tt.so(I.l.kid(l, c, k), I.l.node(l, k) && I.d.value(d2, k))):
  so.map(I.l.kid(l, c, k), I.l.node(l, k) && I.d.value(d, k), I.l.node(l, k) && I.d.value(d2, k), h, _ => i => and.keep(I.l.node(l, k), I.d.value(d, k), I.d.value(d2, k), i, n => j => (%Equal.sym(Maybe<&2, Bo.Item>, I.item(d2, k), I.item(d, k), item(l, d, d2, kd, k, n)) : So(Maybe.is_some(&2, Fl.Val, Ro.Item.value(_))); j)))

def has.of(m: Maybe<&2, L.Call>, -p: L.Call -> Bool, h: So(I.there(L.Call, m, p))) -> So(Maybe.is_some(&2, L.Call, m)):
  match m:
    case Some{_}:
      {==}
    case None{}:
      h

def from(m: Maybe<&2, L.Call>) -> L.Who:
  match m:
    case Some{y}:
      L.Call.from(y)
    case None{}:
      L.Who.one{}

def or.there(m: Maybe<&2, L.Call>, -p: L.Call -> Bool, -q: L.Call -> Bool) -> {I.there(L.Call, m, y => p(y) || q(y)) == I.there(L.Call, m, p) || I.there(L.Call, m, q) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def and.three(a: Bool, b: Bool, c: Bool, h: So(a && b), e: So(c)) -> So(a && (b && c)):
  match a b c:
    case True{} True{} True{}:
      {==}
    case True{} True{} False{}:
      e
    case True{} False{} _:
      h
    case False{} _ _:
      h

def with.up(m: Maybe<&2, L.Call>, +l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +k: U32, +e: {I.call(l, c) == m : Maybe<&2, L.Call>}, h: So(I.there(L.Call, m, y => L.Call.is_open(y)) && I.there(L.Call, m, y => I.is_at(L.Call.under(y), k)))) -> So(I.of(l, k, y => L.Runs.is_at(L.Call.runs(y), from(m)) || L.Runs.is_stop(L.Call.runs(y), from(m)))):
  match m:
    case Some{+y}:
      %Equal.sym(Bool, I.of(l, k, z => L.Runs.is_at(L.Call.runs(z), L.Call.from(y)) || L.Runs.is_stop(L.Call.runs(z), L.Call.from(y))), I.c.at(l, k, L.Call.from(y)) || I.c.stop(l, k, L.Call.from(y)), or.there(I.call(l, k), z => L.Runs.is_at(L.Call.runs(z), L.Call.from(y)), z => L.Runs.is_stop(L.Call.runs(z), L.Call.from(y)))) : So(_)
      mp(I.c.open(l, c) && (I.c.under(l, c, k) && I.c.from(l, c, L.Call.from(y))), I.c.at(l, k, L.Call.from(y)) || I.c.stop(l, k, L.Call.from(y)), Ge.under(l, d, g, x, old, L.Call.from(y), c, k, 0),
        (%Equal.sym(Maybe<&2, L.Call>, I.call(l, c), Some{y}, e) : So(I.there(L.Call, _, z => L.Call.is_open(z)) && (I.there(L.Call, _, z => I.is_at(L.Call.under(z), k)) && I.there(L.Call, _, z => L.Who.is_same(L.Call.from(z), L.Call.from(y)))));
          and.three(L.Call.is_open(y), I.is_at(L.Call.under(y), k), L.Who.is_same(L.Call.from(y), L.Call.from(y)), h, At.who.refl(L.Call.from(y)))))
    case None{}:
      K.ff(So(I.of(l, k, y => L.Runs.is_at(L.Call.runs(y), from(None{})) || L.Runs.is_stop(L.Call.runs(y), from(None{})))), h)

def less.is(+l: L.Link, +g: I.Ranks(), +g2: I.Ranks(), +kg: Ranks(l, g, g2), +c: U32, +k: U32, h: K.P2(So(I.c.has(l, c)), So(I.c.has(l, k))), i: So(I.g.less(g, k, c))) -> So(I.g.less(g2, k, c)):
  match h:
    case Tuple{a, b}:
      %Equal.sym(Nat, I.rank(g2, k), I.rank(g, k), on(I.c.has(l, k), {I.rank(g2, k) == I.rank(g, k) : Nat}, Ev.out(j => On(I.c.has(l, j), {I.rank(g2, j) == I.rank(g, j) : Nat}), kg, k), b)) : So(Nat.is_lt(_, I.rank(g2, c)))
      %Equal.sym(Nat, I.rank(g2, c), I.rank(g, c), on(I.c.has(l, c), {I.rank(g2, c) == I.rank(g, c) : Nat}, Ev.out(j => On(I.c.has(l, j), {I.rank(g2, j) == I.rank(g, j) : Nat}), kg, c), a)) : So(Nat.is_lt(I.rank(g, k), _))
      i

# a parent is with the one who offered the part, so it is there
def up.there(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +c: U32, +k: U32, +h: So(I.c.open(l, c) && I.c.under(l, c, k))) -> K.P2(So(I.c.has(l, c)), So(I.c.has(l, k))):
  Tuple{has.of(I.call(l, c), y => L.Call.is_open(y), Se.and.l(I.c.open(l, c), I.c.under(l, c, k), h)),
    has.of(I.call(l, k), y => L.Runs.is_at(L.Call.runs(y), from(I.call(l, c))) || L.Runs.is_stop(L.Call.runs(y), from(I.call(l, c))), with.up(I.call(l, c), l, d, g, x, old, c, k, {==}, h))}

def rank.is(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +kd: Items(l, d, d2), +kg: Ranks(l, g, g2), +c: U32, +k: U32, h: So(Tt.so(I.c.open(l, c) && I.c.under(l, c, k), I.g.less(g, k, c)))) -> So(Tt.so(I.c.open(l, c) && I.c.under(l, c, k), I.g.less(g2, k, c))):
  so.map(I.c.open(l, c) && I.c.under(l, c, k), I.g.less(g, k, c), I.g.less(g2, k, c), h, n => i => less.is(l, g, g2, kg, c, k, up.there(l, d, g, x, old, c, k, n), i))

# LAW: the clauses stay
type All is Data:
  All{l: L.Link, d: I.Items(), d2: I.Items(), g: I.Ranks(), g2: I.Ranks(), x: I.X}

def all.know(q: All) -> Data:
  match q:
    case All{+l, +d, +d2, +g, +g2, +x}:
      K.P2(W.Spots(y => I.Local(l, d, g, x, y)), K.P2(Items(l, d, d2), Ranks(l, g, g2)))

def all.goal(q: All, y: I.Spots) -> Data:
  match q:
    case All{+l, _, +d2, _, +g2, +x}:
      I.Local(l, d2, g2, x, y)

def local(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +kd: Items(l, d, d2), +kg: Ranks(l, g, g2), +c: U32, +k: U32, +v: L.Who, +r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r})) -> I.Local(l, d2, g2, x, I.Spots{v, c, k, r}):
  match h:
    case Tuple{+h0, Tuple{+h1, Tuple{+h2, Tuple{+h3, Tuple{+h4, Tuple{+h5, Tuple{+h6, Tuple{+h7, Tuple{+h8, Tuple{+h9, Tuple{+h10, Tuple{+h11, Tuple{+h12, Tuple{+h13, Tuple{+h14, Tuple{+h15, Tuple{+h16, Tuple{+h17, Tuple{+h18, Tuple{+h19, Tuple{+h20, Tuple{+h21, Tuple{+h22, Tuple{+h23, Tuple{+h24, Tuple{+h25, Tuple{+h26, Tuple{+h27, Tuple{+h28, Tuple{+h29, Tuple{+h30, Tuple{+h31, Tuple{+h32, Tuple{+h33, Tuple{+h34, Tuple{+h35, Tuple{+h36, Tuple{+h37, Tuple{+h38, Tuple{+h39, Tuple{+h40, Tuple{+h41, Tuple{+h42, Tuple{+h43, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Tuple{h0, Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, Tuple{h5, Tuple{h6, Tuple{h7, Tuple{h8, Tuple{h9, Tuple{h10, Tuple{h11, Tuple{rank.is(l, d, d2, g, g2, x, old, kd, kg, c, k, h12), Tuple{h13, Tuple{h14, Tuple{h15, Tuple{h16, Tuple{h17, Tuple{h18, Tuple{h19, Tuple{h20, Tuple{h21, Tuple{h22, Tuple{h23, Tuple{h24, Tuple{h25, Tuple{h26, Tuple{h27, Tuple{h28, Tuple{h29, Tuple{h30, Tuple{h31, Tuple{h32, Tuple{h33, Tuple{offer.is(l, d, d2, g, g2, x, old, kd, kg, c, k, h34), Tuple{value.is(l, d, d2, g, g2, x, old, kd, kg, c, k, h35), Tuple{item.is(l, d, d2, g, g2, x, old, kd, kg, c, k, h36), Tuple{kids.is(l, d, d2, g, g2, x, old, kd, kg, c, k, h37), Tuple{h38, Tuple{h39, Tuple{h40, Tuple{h41, Tuple{h42, Tuple{h43, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

def all.each(+q: All, +h: all.know(q), +y: I.Spots) -> all.goal(q, y):
  match q h y:
    case All{+l, +d, +d2, +g, +g2, +x} Tuple{+old, Tuple{+kd, +kg}} I.Spots{+v, +c, +k, +r}:
      local(l, d, d2, g, g2, x, old, kd, kg, c, k, v, r, Ge.spot(y => I.Local(l, d, g, x, y), old, v, c, k, r))

def spots(+l: L.Link, +d: I.Items(), +d2: I.Items(), +g: I.Ranks(), +g2: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y)), +kd: Items(l, d, d2), +kg: Ranks(l, g, g2)) -> W.Spots(y => I.Local(l, d2, g2, x, y)):
  Ge.in(~All, ~all.know, ~all.goal, ~all.each, All{l, d, d2, g, g2, x}, Tuple{old, Tuple{kd, kg}})
