# The children of a block that a role says
# ========================================
#
# The keys of the children name nodes, and these have the values that the talk of the role has. And the next number of the heap is no node.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./blocks.bend as Bl
import ./block_link.bend as Bk
import ./talks.bend as Ta
import ./wide.bend as Wi

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def node.of(+l: L.Link, +h: Re.Held, -p: Nat, -o: Nat, +n: U32, f: Rs.Rest(l, h, p, o)) -> Re.Node.of(Re.seen(l), I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), n), h, n):
  match f:
    case Tuple{Tuple{_, Tuple{b, _}}, _}:
      Ev.out(k => Re.Node.of(Re.seen(l), I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), k), h, k), b, n)

def no.shape(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, -u: Nat, h: W.Node.is(m, z, u), e: {z == None{} : Maybe<&2, Nat>}) -> {m == None{} : Maybe<&2, L.Shape>}:
  match m h:
    case Some{+y} Tuple{_, a}:
      K.none.some(Nat, {Some{y} == None{} : Maybe<&2, L.Shape>}, W.Shape.size(y), Equal.trans(Maybe<&2, Nat>, None{}, z, Some{W.Shape.size(y)}, Equal.sym(Maybe<&2, Nat>, z, None{}, e), a))
    case None{} _:
      {==}

def shape.is(l: L.Link, -n: U32) -> {Re.shape(Re.seen(l), n) == I.shape(l, n) : Maybe<&2, L.Shape>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# LAW: no node has the number
def shape.none(+l: L.Link, +h: Re.Held, +n: U32, a: Re.Node.of(Re.seen(l), I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), n), h, n), e: {Tr.Tree.get(~Nat, Re.Held.h(h), n) == None{} : Maybe<&2, Nat>}) -> {I.shape(l, n) == None{} : Maybe<&2, L.Shape>}:
  match a:
    case Tuple{x, _}:
      %shape.is(l, n) : {_ == None{} : Maybe<&2, L.Shape>}
      no.shape(Re.shape(Re.seen(l), n), Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(Re.seen(l), Re.owed(h, I.sum(~L.Call, ~I.call.uses, L.Link.calls(l), n), n), n), x, e)

# The values
# ----------

def got.at(+l: L.Link, +w: L.Who, +d: I.Items(), +u: Ro.Talk, h: Ta.Talks(l, d, w, u), +k: U32) -> {Ro.Table.get(~Bo.Item, W.sent(u), k) == I.role.sent(d, l, w, k) : Maybe<&2, Bo.Item>}:
  match h:
    case Tuple{+a, _}:
      Equal.cong(Ta.Four, Maybe<&2, Bo.Item>, z => Ta.Four.sent(z), Ta.talk4(u, k), Ta.role4(d, l, w, k), Ev.out(j => {Ta.talk4(u, j) == Ta.role4(d, l, w, j) : Ta.Four}, a, k))

def value.some(-m: Maybe<&2, Bo.Item>, -v: Fl.Val, e: {Ro.Item.value(m) == Some{v} : Maybe<&2, Fl.Val>}) -> So(Maybe.is_some(&2, Fl.Val, Ro.Item.value(m))):
  %Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(m), Some{v}, e) : So(Maybe.is_some(&2, Fl.Val, _))
  {==}

def both(a: Bool, -b: Bool, h: So(a), g: So(b)) -> So(a && b):
  match a:
    case True{}:
      g
    case False{}:
      h

def Kid(-l: L.Link, -d: I.Items(), +n: U32, -v: Fl.Val) -> Data:
  K.P2({Ro.Item.value(I.item(d, n)) == Some{v} : Maybe<&2, Fl.Val>}, So(I.l.node(l, n) && I.d.value(d, n)))

def kid.if(m: Maybe<&2, U32>, +l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +s: Wi.Spots(l, d, g, x), +k: U32, +v: Fl.Val, +em: {Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k) == m : Maybe<&2, U32>}, +e: {Ro.Item.value(I.by(U32, Bo.Item, m, n => I.item(d, n))) == Some{v} : Maybe<&2, Fl.Val>}) -> Kid(l, d, Maybe.default(&2, U32, m, 0), v):
  match m:
    case Some{+n}:
      Tuple{e, both(I.l.node(l, n), I.d.value(d, n), Tt.so.get(I.s.key(l, w, k, n), I.l.node(l, n), (%Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), Some{n}, em) : So(I.is_at(_, n)); At.eq.refl(n)), Ge.key_node(l, d, g, x, s, w, k, n, 0)), value.some(I.item(d, n), v, e))}
    case None{}:
      K.none.some(Fl.Val, Kid(l, d, 0, v), v, e)

def kid(+l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +s: Wi.Spots(l, d, g, x), +u: Ro.Talk, ht: Ta.Talks(l, d, w, u), +k: U32, +v: Fl.Val, e: {Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(u), k)) == Some{v} : Maybe<&2, Fl.Val>}) -> Kid(l, d, Bl.cell(L.Side.keys(L.Link.side(l, w)), k), v):
  kid.if(Tr.Tree.get(~U32, L.Side.keys(L.Link.side(l, w)), k), l, w, d, g, x, s, k, v, {==}, (%got.at(l, w, d, u, ht, k) : {Ro.Item.value(_) == Some{v} : Maybe<&2, Fl.Val>}; e))

def vals.split(a: Maybe<&2, Fl.Val>, b: Maybe<&2, Bl.Vals()>, -vs: Bl.Vals(), -G: Data, h: {Maybe.bind(&2, Fl.Val, Bl.Vals(), a, v => Maybe.map(&2, Bl.Vals(), Bl.Vals(), ws => Con{v, ws}, b)) == Some{vs} : Maybe<&2, Bl.Vals()>},
  f: @+v: Fl.Val -> @+ws: Bl.Vals() -> {a == Some{v} : Maybe<&2, Fl.Val>} -> {b == Some{ws} : Maybe<&2, Bl.Vals()>} -> {Some{Con{v, ws}} == Some{vs} : Maybe<&2, Bl.Vals()>} -> G) -> G:
  match a b:
    case Some{+v} Some{+ws}:
      f(v)(ws)({==})({==})(h)
    case Some{_} None{}:
      K.none.some(Bl.Vals(), G, vs, h)
    case None{} _:
      K.none.some(Bl.Vals(), G, vs, h)

def vals.kid(+keys: L.Dict(U32), -l: L.Link, +d: I.Items(), +k: U32, +r: L.Us(), +v: Fl.Val, +ws: Bl.Vals(), a: Kid(l, d, Bl.cell(keys, k), v), b: {Bl.vals(L.Us.map(r, keys), d) == Some{ws} : Maybe<&2, Bl.Vals()>}) -> {Bl.vals(L.Us.map(Con{k, r}, keys), d) == Some{Con{v, ws}} : Maybe<&2, Bl.Vals()>}:
  match a:
    case Tuple{e, _}:
      %Equal.sym(Maybe<&2, Fl.Val>, Ro.Item.value(I.item(d, Bl.cell(keys, k))), Some{v}, e) : {Maybe.bind(&2, Fl.Val, Bl.Vals(), _, z => Maybe.map(&2, Bl.Vals(), Bl.Vals(), y => Con{z, y}, Bl.vals(L.Us.map(r, keys), d))) == Some{Con{v, ws}} : Maybe<&2, Bl.Vals()>}
      %Equal.sym(Maybe<&2, Bl.Vals()>, Bl.vals(L.Us.map(r, keys), d), Some{ws}, b) : {Maybe.map(&2, Bl.Vals(), Bl.Vals(), y => Con{v, y}, _) == Some{Con{v, ws}} : Maybe<&2, Bl.Vals()>}
      {==}

# LAW: the children have the values that the role means
def vals(ks: L.Us(), +l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +s: Wi.Spots(l, d, g, x), +u: Ro.Talk, +ht: Ta.Talks(l, d, w, u), +vs: Bl.Vals(), e: {Ro.Blocks.values(W.sent(u), ks) == Some{vs} : Maybe<&2, Bl.Vals()>}) ->
  {Bl.vals(L.Us.map(ks, L.Side.keys(L.Link.side(l, w))), d) == Some{vs} : Maybe<&2, Bl.Vals()>}:
  match ks:
    case Nil{}:
      e
    case Con{+k, +r}:
      +keys = {L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}
      vals.split(Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(u), k)), Ro.Blocks.values(W.sent(u), r), vs, {Bl.vals(L.Us.map(Con{k, r}, keys), d) == Some{vs} : Maybe<&2, Bl.Vals()>}, e,
        +v => +ws => a => b => c => Equal.trans(Maybe<&2, Bl.Vals()>, Bl.vals(L.Us.map(Con{k, r}, keys), d), Some{Con{v, ws}}, Some{vs}, vals.kid(keys, l, d, k, r, v, ws, kid(l, w, d, g, x, s, u, ht, k, v, a), vals(r, l, w, d, g, x, s, u, ht, ws, b)), c))

def has.one(b: Bool, c: Bool, +n: U32, +j: U32, -p: U32 -> Bool, e: {U32.is_eq(n, j) == b : Bool}, h: So(p(n)), g: So(Tt.so(c, p(j)))) -> So(Tt.so(b || c, p(j))):
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : So(p(_))
      h
    case False{}:
      g

type Kc is Data:
  Kc{l: L.Link, w: L.Who, d: I.Items(), g: I.Ranks(), x: I.X, u: Ro.Talk, ks: L.Us(), vs: Bl.Vals()}

def kids.know(q: Kc) -> Data:
  match q:
    case Kc{l, w, d, g, x, u, ks, vs}:
      K.P2(Wi.Spots(l, d, g, x), K.P2(Ta.Talks(l, d, w, u), {Ro.Blocks.values(W.sent(u), ks) == Some{vs} : Maybe<&2, Bl.Vals()>}))

def kids.goal(q: Kc, +j: U32) -> Data:
  match q:
    case Kc{+l, +w, d, _, _, _, ks, _}:
      {Tt.so(I.has(L.Us.map(ks, L.Side.keys(L.Link.side(l, w))), j), I.l.node(l, j) && I.d.value(d, j)) == True{} : Bool}

def kid.there(-l: L.Link, -d: I.Items(), -n: U32, -v: Fl.Val, h: Kid(l, d, n, v)) -> So(I.l.node(l, n) && I.d.value(d, n)):
  match h:
    case Tuple{_, b}:
      b

def kids.at(ks: L.Us(), +l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +s: Wi.Spots(l, d, g, x), +u: Ro.Talk, +ht: Ta.Talks(l, d, w, u), +vs: Bl.Vals(), +j: U32, e: {Ro.Blocks.values(W.sent(u), ks) == Some{vs} : Maybe<&2, Bl.Vals()>}) ->
  {Tt.so(I.has(L.Us.map(ks, L.Side.keys(L.Link.side(l, w))), j), I.l.node(l, j) && I.d.value(d, j)) == True{} : Bool}:
  match ks:
    case Nil{}:
      {==}
    case Con{+k, +r}:
      +keys = {L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}
      vals.split(Ro.Item.value(Ro.Table.get(~Bo.Item, W.sent(u), k)), Ro.Blocks.values(W.sent(u), r), vs, {Tt.so(I.has(L.Us.map(Con{k, r}, keys), j), I.l.node(l, j) && I.d.value(d, j)) == True{} : Bool}, e,
        +v => +ws => a => b => c => has.one(U32.is_eq(Bl.cell(keys, k), j), I.has(L.Us.map(r, keys), j), Bl.cell(keys, k), j, i => I.l.node(l, i) && I.d.value(d, i), {==}, kid.there(l, d, Bl.cell(keys, k), v, kid(l, w, d, g, x, s, u, ht, k, v, a)), kids.at(r, l, w, d, g, x, s, u, ht, ws, j, b)))

def kids.each(+q: Kc, +h: kids.know(q), +j: U32) -> kids.goal(q, j):
  match q h:
    case Kc{+l, +w, +d, +g, +x, +u, +ks, +vs} Tuple{+s, Tuple{+t, e}}:
      kids.at(ks, l, w, d, g, x, s, u, t, vs, j, e)

# LAW: and are there
def kids(+l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +u: Ro.Talk, +ks: L.Us(), +vs: Bl.Vals(), +h: kids.know(Kc{l, w, d, g, x, u, ks, vs})) -> Bk.Kids(l, d, L.Us.map(ks, L.Side.keys(L.Link.side(l, w)))):
  Ev.in(~Kc, ~kids.know, ~kids.goal, ~kids.each, Kc{l, w, d, g, x, u, ks, vs}, h)

# Small facts
# -----------

def flip(-A: Data, -B: Data, h: K.P2(A, B)) -> K.P2(B, A):
  match h:
    case Tuple{a, b}:
      Tuple{b, a}

def eq.of(+n: U32, +j: U32, e: {U32.is_eq(n, j) == True{} : Bool}) -> {n == j : U32}:
  Q.eq.of(n, j, e)

def eq.both(+a: U32, +b: U32, +j: U32, ea: {U32.is_eq(a, j) == True{} : Bool}, eb: {U32.is_eq(b, j) == True{} : Bool}) -> {U32.is_eq(a, b) == True{} : Bool}:
  %Equal.sym(U32, b, j, Q.eq.of(b, j, eb)) : {U32.is_eq(a, _) == True{} : Bool}
  ea
