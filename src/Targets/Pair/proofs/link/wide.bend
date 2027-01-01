# More items
# ==========
#
# When a block comes, d gets an item for its node. The items of the nodes that are there stay. So the tables of all talks and the tokens stay.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../partner.bend as Pa
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./traces.bend as Tc
import ./talks.bend as Ta
import ./tokens.bend as Tk

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# d: the items before. e: the items after
def Wide.at(b: Bool, -d: I.Items(), -e: I.Items(), -k: U32) -> Data:
  match b:
    case True{}:
      {I.item(e, k) == I.item(d, k) : Maybe<&2, Bo.Item>}
    case False{}:
      Unit

def Wide(-l: L.Link, -d: I.Items(), -e: I.Items()) -> Data:
  Ev.Every(k => Wide.at(I.l.node(l, k), d, e, k))

def wide.if(b: Bool, -d: I.Items(), -e: I.Items(), -k: U32, h: So(b), w: Wide.at(b, d, e, k)) -> {I.item(e, k) == I.item(d, k) : Maybe<&2, Bo.Item>}:
  match b:
    case True{}:
      w
    case False{}:
      K.ff({I.item(e, k) == I.item(d, k) : Maybe<&2, Bo.Item>}, h)

def wide.get(+l: L.Link, -d: I.Items(), -e: I.Items(), w: Wide(l, d, e), +k: U32, h: So(I.l.node(l, k))) -> {I.item(e, k) == I.item(d, k) : Maybe<&2, Bo.Item>}:
  wide.if(I.l.node(l, k), d, e, k, h, Ev.out(j => Wide.at(I.l.node(l, j), d, e, j), w, k))

# The tables
# ----------

def Spots(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -x: I.X) -> Data:
  W.Spots(y => I.Local(l, d, g, x, y))

# a table of numbers of nodes
def nums(m: Maybe<&2, U32>, -d: I.Items(), -e: I.Items(), h: @+n: U32 -> So(I.is_at(m, n)) -> {I.item(e, n) == I.item(d, n) : Maybe<&2, Bo.Item>}) ->
  {I.by(U32, Bo.Item, m, n => I.item(e, n)) == I.by(U32, Bo.Item, m, n => I.item(d, n)) : Maybe<&2, Bo.Item>}:
  match m:
    case Some{+n}:
      h(n)(At.eq.refl(n))
    case None{}:
      {==}

def got(+d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), +v: L.Who, +k: U32) -> {I.role.got(e, l, v, k) == I.role.got(d, l, v, k) : Maybe<&2, Bo.Item>}:
  nums(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, v))), k), d, e, +n => h => wide.get(l, d, e, w, n,
    K.and.l(I.l.node(l, n), I.s.has(l, v, n, k) && Tt.so(L.Who.is_same(v, L.Who.out{}), U32.is_eq(n, k)), Tt.so.get(I.s.cell(l, v, k, n), I.l.node(l, n) && (I.s.has(l, v, n, k) && Tt.so(L.Who.is_same(v, L.Who.out{}), U32.is_eq(n, k))), h, Ge.cell_node(l, d, g, x, s, v, k, n, 0)))))

def sent(+d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), +v: L.Who, +k: U32) -> {I.role.sent(e, l, v, k) == I.role.sent(d, l, v, k) : Maybe<&2, Bo.Item>}:
  nums(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, v)), k), d, e, +n => h => wide.get(l, d, e, w, n, Tt.so.get(I.s.key(l, v, k, n), I.l.node(l, n), h, Ge.key_node(l, d, g, x, s, v, k, n, 0))))

# what a call says
def call.if(-B: Data, m: Maybe<&2, L.Call>, +d: I.Items(), +e: I.Items(), f: L.Call -> Maybe<&2, Pa.Offer> -> Maybe<&2, B>, h: @+n: U32 -> So(I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), n))) -> {I.item(e, n) == I.item(d, n) : Maybe<&2, Bo.Item>}) ->
  {I.by(L.Call, B, m, (+x) => f(x)(I.offer(e, x))) == I.by(L.Call, B, m, (+x) => f(x)(I.offer(d, x))) : Maybe<&2, B>}:
  match m:
    case Some{+x}:
      Equal.cong(Maybe<&2, Bo.Item>, Maybe<&2, B>, z => f(x)(Ro.Item.offer(z)), I.item(e, L.Call.node(x)), I.item(d, L.Call.node(x)), h(L.Call.node(x))(At.eq.refl(L.Call.node(x))))
    case None{}:
      {==}

def call(-B: Data, +d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), +c: U32, f: L.Call -> Maybe<&2, Pa.Offer> -> Maybe<&2, B>) ->
  {I.by(L.Call, B, I.call(l, c), (+y) => f(y)(I.offer(e, y))) == I.by(L.Call, B, I.call(l, c), (+y) => f(y)(I.offer(d, y))) : Maybe<&2, B>}:
  call.if(B, I.call(l, c), d, e, f, +n => h => wide.get(l, d, e, w, n, Tt.so.get(I.c.node(l, c, n), I.l.node(l, n), h, Ge.call_node(l, d, g, x, s, L.Who.one{}, c, n, 0))))

def tick(-B: Data, m: Maybe<&2, U32>, +d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), f: L.Call -> Maybe<&2, Pa.Offer> -> Maybe<&2, B>) ->
  {I.by(U32, B, m, c => I.by(L.Call, B, I.call(l, c), (+y) => f(y)(I.offer(e, y)))) == I.by(U32, B, m, c => I.by(L.Call, B, I.call(l, c), (+y) => f(y)(I.offer(d, y)))) : Maybe<&2, B>}:
  match m:
    case Some{+c}:
      call(B, d, e, l, g, x, s, w, c, f)
    case None{}:
      {==}

# LAW: a role sees nothing of it
def role4(+d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), +v: L.Who, +k: U32) -> {Ta.role4(e, l, v, k) == Ta.role4(d, l, v, k) : Ta.Four}:
  Ta.four.eq(I.role.got(e, l, v, k), I.role.got(d, l, v, k), I.role.sent(e, l, v, k), I.role.sent(d, l, v, k), I.role.open(e, l, v, k), I.role.open(d, l, v, k), I.role.work(e, l, v, k), I.role.work(d, l, v, k),
    got(d, e, l, g, x, s, w, v, k), sent(d, e, l, g, x, s, w, v, k), tick(Ro.Open, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, v)), k), d, e, l, g, x, s, w, y => o => I.opened(L.Call.under(y), o)),
    call(Pa.Offer, d, e, l, g, x, s, w, k, y => o => Bool.pick(Maybe<&2, Pa.Offer>, I.is_with(L.Call.runs(y), v), o, None{})))

# LAW: nor does the outside
def out4(+d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), +k: U32) -> {Ta.out4(e, l, k) == Ta.out4(d, l, k) : Ta.Four}:
  Ta.four.eq(I.out.got(e, l, k), I.out.got(d, l, k), I.out.sent(e, l, k), I.out.sent(d, l, k), I.out.open(e, l, k), I.out.open(d, l, k), I.out.work(e, l, k), I.out.work(d, l, k),
    sent(d, e, l, g, x, s, w, L.Who.out{}, k), got(d, e, l, g, x, s, w, L.Who.out{}, k),
    call(Ro.Open, d, e, l, g, x, s, w, k, (+y) => o => Bool.pick(Maybe<&2, Ro.Open>, I.is_with(L.Call.runs(y), L.Who.out{}), I.opened(I.ticket(l, L.Call.root(y)), o), None{})),
    tick(Pa.Offer, Tr.Tree.get(~U32, L.Side.open(L.Link.side(l, L.Who.out{})), k), d, e, l, g, x, s, w, y => o => o))

# The tokens
# ----------

def Has.is(h: Tc.Has, +n: U32) -> Bool:
  match h:
    case Tc.Has{node, _, _}:
      U32.is_eq(node, n)

def Val.is(h: Tc.Val, +n: U32) -> Bool:
  match h:
    case Tc.Val{node, _}:
      U32.is_eq(node, n)

def Val.says(h: Tc.Val, +n: U32) -> Bool:
  match h:
    case Tc.Val{_, v}:
      U32.is_eq(v, n)

def new.node(m: Maybe<&2, L.Call>, -n: U32, h: So(I.there(Tc.Has, I.by(L.Call, Tc.Has, m, Tc.Call.new), z => Has.is(z, n)))) -> So(I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), n))):
  match m:
    case Some{L.Call{_, _, _, _, _, _, L.Runs.new{_}, _, _, _}}:
      h
    case Some{L.Call{+node, _, _, _, _, _, L.Runs.at{_}, _, _, _}}:
      K.ff(So(U32.is_eq(node, n)), h)
    case Some{L.Call{+node, _, _, _, _, _, L.Runs.stop{_}, _, _, _}}:
      K.ff(So(U32.is_eq(node, n)), h)
    case Some{L.Call{+node, _, _, _, _, _, L.Runs.none{}, _, _, _}}:
      K.ff(So(U32.is_eq(node, n)), h)
    case None{}:
      h

def val.node(m: Maybe<&2, L.Call>, -n: U32, h: So(I.there(Tc.Val, I.by(L.Call, Tc.Val, m, Tc.Call.val), z => Val.is(z, n)))) -> So(I.there(L.Call, m, x => U32.is_eq(L.Call.node(x), n))):
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}}:
      h
    case Some{L.Call{+node, _, _, _, _, True{}, _, L.Answer.none{}, _, _}}:
      K.ff(So(U32.is_eq(node, n)), h)
    case Some{L.Call{+node, _, _, _, _, True{}, _, L.Answer.local{}, _, _}}:
      K.ff(So(U32.is_eq(node, n)), h)
    case Some{L.Call{+node, _, _, _, _, False{}, _, _, _, _}}:
      K.ff(So(U32.is_eq(node, n)), h)
    case None{}:
      h

def val.says(m: Maybe<&2, L.Call>, -n: U32, h: So(I.there(Tc.Val, I.by(L.Call, Tc.Val, m, Tc.Call.val), z => Val.says(z, n)))) -> So(I.there(L.Call, m, x => I.Answer.at(L.Call.answer(x), n))):
  match m:
    case Some{L.Call{_, _, _, _, _, True{}, _, L.Answer.value{_}, _, _}}:
      h
    case Some{L.Call{_, _, _, _, _, True{}, _, L.Answer.none{}, _, _}}:
      h
    case Some{L.Call{_, _, _, _, _, True{}, _, L.Answer.local{}, _, _}}:
      h
    case Some{L.Call{_, _, _, _, _, False{}, _, a, _, _}}:
      K.ff(So(I.Answer.at(a, n)), h)
    case None{}:
      h

def new.items(m: Maybe<&2, Tc.Has>, +r: Ro.Run, +d: I.Items(), +e: I.Items(), h: @+n: U32 -> So(I.there(Tc.Has, m, z => Has.is(z, n))) -> {I.item(e, n) == I.item(d, n) : Maybe<&2, Bo.Item>}, t: Tk.New(r, d, m)) -> Tk.New(r, e, m):
  match m:
    case Some{Tc.Has{+node, _, _}}:
      %Equal.sym(Maybe<&2, Bo.Item>, I.item(e, node), I.item(d, node), h(node)(At.eq.refl(node))) : Tk.Real(r, Ro.Item.offer(_))
      t
    case None{}:
      Unit{}

def val.items(m: Maybe<&2, Tc.Val>, +r: Ro.Run, +d: I.Items(), +e: I.Items(), h: @+n: U32 -> So(I.there(Tc.Val, m, z => Val.is(z, n))) -> {I.item(e, n) == I.item(d, n) : Maybe<&2, Bo.Item>}, h2: @+n: U32 -> So(I.there(Tc.Val, m, z => Val.says(z, n))) -> {I.item(e, n) == I.item(d, n) : Maybe<&2, Bo.Item>}, t: Tk.Val(r, d, m)) -> Tk.Val(r, e, m):
  match m:
    case Some{Tc.Val{+node, +v}}:
      %Equal.sym(Maybe<&2, Bo.Item>, I.item(e, node), I.item(d, node), h(node)(At.eq.refl(node))) : Tk.Gives(r, Ro.Item.offer(_), Ro.Item.value(I.item(e, v)))
      %Equal.sym(Maybe<&2, Bo.Item>, I.item(e, v), I.item(d, v), h2(v)(At.eq.refl(v))) : Tk.Gives(r, Ro.Item.offer(I.item(d, node)), Ro.Item.value(_))
      t
    case None{}:
      Unit{}

def tok(+r: Ro.Run, +d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), +c: U32, t: Tk.Tok(r, l, d, c)) -> Tk.Tok(r, l, e, c):
  match t:
    case Tuple{a, b}:
      Tuple{new.items(Tc.new(l, c), r, d, e, +n => h => wide.get(l, d, e, w, n, Tt.so.get(I.c.node(l, c, n), I.l.node(l, n), new.node(I.call(l, c), n, h), Ge.call_node(l, d, g, x, s, L.Who.one{}, c, n, 0))), a),
        val.items(Tc.val(l, c), r, d, e, +n => h => wide.get(l, d, e, w, n, Tt.so.get(I.c.node(l, c, n), I.l.node(l, n), val.node(I.call(l, c), n, h), Ge.call_node(l, d, g, x, s, L.Who.one{}, c, n, 0))),
          +n => h => wide.get(l, d, e, w, n, Tt.so.get(I.c.value(l, c, n), I.l.node(l, n), val.says(I.call(l, c), n, h), Ge.answer_node(l, d, g, x, s, L.Who.one{}, c, n, 0))), b)}

def tok.if(b: Bool, +r: Ro.Run, +d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), +c: U32, t: Tk.Tok.if(b, r, l, d, c)) -> Tk.Tok.if(b, r, l, e, c):
  match b:
    case True{}:
      Unit{}
    case False{}:
      tok(r, d, e, l, g, x, s, w, c, t)

def toks(cs: L.Us(), +xs: L.Us(), +r: Ro.Run, +d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), t: Tk.Toks(cs, xs, r, l, d)) -> Tk.Toks(cs, xs, r, l, e):
  match cs t:
    case Nil{} _:
      Unit{}
    case Con{+c, +rest} Tuple{a, b}:
      Tuple{tok.if(I.has(xs, c), r, d, e, l, g, x, s, w, c, a), toks(rest, Con{c, xs}, r, d, e, l, g, x, s, w, b)}

# LAW: the tokens stay
def tokens(+r: Ro.Run, +d: I.Items(), +e: I.Items(), +l: L.Link, +g: I.Ranks(), +x: I.X, +s: Spots(l, d, g, x), +w: Wide(l, d, e), t: Tk.Tokens(r, l, d)) -> Tk.Tokens(r, l, e):
  match t:
    case Tuple{+cs, Tuple{+a, b}}:
      Tuple{cs, Tuple{a, toks(cs, Nil{}, r, d, e, l, g, x, s, w, b)}}
