# One user more
# =============
#
# Link.use counts a user of a node. Then something else may use it: an answer, a call, a key or a parent.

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
import ./supply.bend as Su
import ./tables.bend as Tb
import ./totals.bend as To
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs

def more(y: L.Shape) -> L.Shape:
  match y:
    case L.Shape{kids, size, users}:
      L.Shape{kids, size, 1n+users}

# what is seen after it
def used(s: Re.Seen, n: U32, y: L.Shape) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, h, i, v1, v2, v3, k}:
      Re.Seen{Tr.Tree.add(~L.Shape, a, n, more(y)), b, c, d, e, f, g, h, i, v1, v2, v3, k}

def use.link(+l: L.Link, +n: U32, +y: L.Shape) -> L.Link:
  L.Link.use.of(Some{y}, l, n)

def use.is(+l: L.Link, +n: U32, +y: L.Shape, h: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> {L.Link.use(l, n) == use.link(l, n, y) : L.Link}:
  Equal.cong(Maybe<&2, L.Shape>, L.Link, m => L.Link.use.of(m, l, n), I.shape(l, n), Some{y}, h)

def use.seen(l: L.Link, +n: U32, y: L.Shape) -> {Re.seen(L.Link.use.of(Some{y}, l, n)) == used(Re.seen(l), n, y) : Re.Seen}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def use.calls(l: L.Link, -n: U32, -y: L.Shape) -> {L.Link.calls(L.Link.use.of(Some{y}, l, n)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def use.side(l: L.Link, -n: U32, -y: L.Shape, v: L.Who) -> {L.Link.side(L.Link.use.of(Some{y}, l, n), v) == L.Link.side(l, v) : L.Side}:
  match l v:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def use.main(l: L.Link, -n: U32, -y: L.Shape) -> {L.Link.main(L.Link.use.of(Some{y}, l, n)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def use.shapes(l: L.Link, -n: U32, y: L.Shape) -> {L.Link.shapes(L.Link.use.of(Some{y}, l, n)) == Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, more(y)) : L.Dict(L.Shape)}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def use.fitted(+l: L.Link, +n: U32, +y: L.Shape, h: Rs.Fitted(l)) -> Rs.Fitted(use.link(l, n, y)):
  Rs.fitted.same(l, use.link(l, n, y), L.Link.side(l, L.Who.one{}), use.side(l, n, y, L.Who.one{}), use.side(l, n, y, L.Who.two{}), use.side(l, n, y, L.Who.out{}), h)

# The questions of a node
# -----------------------

# a question of a shape that does not see the count
def shape.keep.if(b: Bool, -t: L.Dict(L.Shape), +n: U32, +k: U32, -y: L.Shape, -p: L.Shape -> Bool, e: {U32.is_eq(n, k) == b : Bool}, h: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}, g: {p(more(y)) == p(y) : Bool}) ->
  {I.there(L.Shape, Tb.pick(L.Shape, b, Some{more(y)}, Tr.Tree.get(~L.Shape, t, k)), p) == I.there(L.Shape, Tr.Tree.get(~L.Shape, t, k), p) : Bool}:
  match b:
    case True{}:
      %Q.eq.of(n, k, e) : {p(more(y)) == I.there(L.Shape, Tr.Tree.get(~L.Shape, t, _), p) : Bool}
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, t, n), Some{y}, h) : {p(more(y)) == I.there(L.Shape, _, p) : Bool}
      g
    case False{}:
      {==}

def shape.keep(+t: L.Dict(L.Shape), +n: U32, +k: U32, +y: L.Shape, -p: L.Shape -> Bool, h: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}, g: {p(more(y)) == p(y) : Bool}) ->
  {I.there(L.Shape, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, more(y)), k), p) == I.there(L.Shape, Tr.Tree.get(~L.Shape, t, k), p) : Bool}:
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, more(y)), k), Tb.pick(L.Shape, U32.is_eq(n, k), Some{more(y)}, Tr.Tree.get(~L.Shape, t, k)), Tb.dict.add(~L.Shape, t, n, more(y), k)) :
    {I.there(L.Shape, _, p) == I.there(L.Shape, Tr.Tree.get(~L.Shape, t, k), p) : Bool}
  shape.keep.if(U32.is_eq(n, k), t, n, k, y, p, {==}, h, g)

def some.there(m: Maybe<&2, L.Shape>) -> {Maybe.is_some(&2, L.Shape, m) == I.there(L.Shape, m, x => True{}) : Bool}:
  match m:
    case Some{_}:
      {==}
    case None{}:
      {==}

def some.keep(+t: L.Dict(L.Shape), +n: U32, +k: U32, +y: L.Shape, h: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}) ->
  {Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, more(y)), k)) == Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, t, k)) : Bool}:
  %Equal.sym(Bool, Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, more(y)), k)), I.there(L.Shape, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, more(y)), k), x => True{}), some.there(Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, more(y)), k))) :
    {_ == Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, t, k)) : Bool}
  %Equal.sym(Bool, Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, t, k)), I.there(L.Shape, Tr.Tree.get(~L.Shape, t, k), x => True{}), some.there(Tr.Tree.get(~L.Shape, t, k))) :
    {I.there(L.Shape, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, more(y)), k), x => True{}) == _ : Bool}
  shape.keep(t, n, k, y, x => True{}, h, {==})

def use.node(+l: L.Link, +n: U32, +y: L.Shape, +k: U32, h: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> {I.l.node(use.link(l, n, y), k) == I.l.node(l, k) : Bool}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(use.link(l, n, y)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, more(y)), use.shapes(l, n, y)) : {Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, _, k)) == I.l.node(l, k) : Bool}
  some.keep(L.Link.shapes(l), n, k, y, h)

def kids.more(y: L.Shape) -> {L.Shape.kids(more(y)) == L.Shape.kids(y) : L.Us()}:
  match y:
    case L.Shape{_, _, _}:
      {==}

def use.kid(+l: L.Link, +n: U32, +y: L.Shape, +k: U32, +j: U32, h: {I.shape(l, n) == Some{y} : Maybe<&2, L.Shape>}) -> {I.l.kid(use.link(l, n, y), k, j) == I.l.kid(l, k, j) : Bool}:
  %Equal.sym(L.Dict(L.Shape), L.Link.shapes(use.link(l, n, y)), Tr.Tree.add(~L.Shape, L.Link.shapes(l), n, more(y)), use.shapes(l, n, y)) :
    {I.there(L.Shape, Tr.Tree.get(~L.Shape, _, k), x => I.has(L.Shape.kids(x), j)) == I.l.kid(l, k, j) : Bool}
  shape.keep(L.Link.shapes(l), n, k, y, x => I.has(L.Shape.kids(x), j), h, Equal.cong(L.Us(), Bool, z => I.has(z, j), L.Shape.kids(more(y)), L.Shape.kids(y), kids.more(y)))

# The count
# ---------

def shape.used(s: Re.Seen, +n: U32, +y: L.Shape, +k: U32) -> {Re.shape(used(s, n, y), k) == Tb.pick(L.Shape, U32.is_eq(n, k), Some{more(y)}, Re.shape(s, k)) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{+a, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tb.dict.add(~L.Shape, a, n, more(y), k)

def bodies.used(s: Re.Seen, +n: U32, +y: L.Shape, +k: U32, h: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}) -> {Re.bodies(used(s, n, y), k) == Re.bodies(s, k) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, f, g, i, j, _, _, _, _}:
      Equal.cong(Bool, Nat, b => Nat.add(I.one_if(b), Nat.add(I.times(f, k), Nat.add(I.times(L.Body.name(g), k), Nat.add(I.times(i, k), I.times(j, k))))),
        Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, a, n, more(y)), k)), Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, k)), some.keep(a, n, k, y, h))

def uses.more(y: L.Shape, +k: U32) -> {I.shape.uses(k, more(y)) == I.shape.uses(k, y) : Nat}:
  match y:
    case L.Shape{_, _, _}:
      {==}

def sum.used(+a: L.Dict(L.Shape), +n: U32, +y: L.Shape, +k: U32, h: {Tr.Tree.get(~L.Shape, a, n) == Some{y} : Maybe<&2, L.Shape>}) ->
  {I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, more(y)), k) == I.sum(~L.Shape, ~I.shape.uses, a, k) : Nat}:
  Re.cancel(I.shape.uses(k, y), I.shape.uses(k, more(y)), I.sum(~L.Shape, ~I.shape.uses, a, k), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, more(y)), k), uses.more(y, k),
    (%h : {Nat.add(I.shape.uses(k, more(y)), I.sum(~L.Shape, ~I.shape.uses, a, k)) == Nat.add(To.had(~L.Shape, ~I.shape.uses, _, k), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, more(y)), k)) : Nat};
      To.add(~L.Shape, ~I.shape.uses, a, n, more(y), k)))

def others.move(+a: Nat, +b: Nat, +d: Nat, +e: Nat, +u: Nat, +x: Nat, +z: Nat) ->
  {Nat.add(a, Nat.add(b, Nat.add(d, Nat.add(e, Nat.add(Nat.add(u, x), z))))) == Nat.add(u, Nat.add(a, Nat.add(b, Nat.add(d, Nat.add(e, Nat.add(x, z)))))) : Nat}:
  Li.eq([a, b, d, e, u, x, z], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{6n}}}}}},
    Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}}}, Unit{}, {==}, {==})

def others.used(s: Re.Seen, +n: U32, +y: L.Shape, +u: Nat, +x: Nat, +k: U32, h: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}) -> {Re.others(used(s, n, y), Nat.add(u, x), k) == Nat.add(u, Re.others(s, x, k)) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      %Equal.sym(Nat, I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, more(y)), k), I.sum(~L.Shape, ~I.shape.uses, a, k), sum.used(a, n, y, k, h)) :
        {Nat.add(I.sum(~U32, ~I.key.uses, b, k), Nat.add(I.sum(~U32, ~I.key.uses, c, k), Nat.add(I.sum(~U32, ~I.key.uses, d, k), Nat.add(_, Nat.add(Nat.add(u, x), I.times(e, k)))))) ==
          Nat.add(u, Nat.add(I.sum(~U32, ~I.key.uses, b, k), Nat.add(I.sum(~U32, ~I.key.uses, c, k), Nat.add(I.sum(~U32, ~I.key.uses, d, k), Nat.add(I.sum(~L.Shape, ~I.shape.uses, a, k), Nat.add(x, I.times(e, k))))))) : Nat}
      others.move(I.sum(~U32, ~I.key.uses, b, k), I.sum(~U32, ~I.key.uses, c, k), I.sum(~U32, ~I.key.uses, d, k), I.sum(~L.Shape, ~I.shape.uses, a, k), u, x, I.times(e, k))

def is.used(y: L.Shape, -z: Maybe<&2, Nat>, -u: Nat, h: W.Node.is(Some{y}, z, u)) -> W.Node.is(Some{more(y)}, z, 1n+u):
  match y h:
    case L.Shape{_, _, users} Tuple{a, b}:
      Tuple{Equal.cong(Nat, Nat, v => 1n+v, users, u, a), b}

def node.pick(b: Bool, -s: Re.Seen, +n: U32, +y: L.Shape, +k: U32, -z: Maybe<&2, Nat>, -u: Nat, e: {U32.is_eq(n, k) == b : Bool}, hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, h: W.Node.is(Re.shape(s, k), z, u)) ->
  W.Node.is(Tb.pick(L.Shape, b, Some{more(y)}, Re.shape(s, k)), z, Nat.add(I.one_if(b), u)):
  match b:
    case True{}:
      is.used(y, z, u, (%hy : W.Node.is(_, z, u); %Equal.sym(U32, n, k, Q.eq.of(n, k, e)) : W.Node.is(Re.shape(s, _), z, u); h))
    case False{}:
      h

# x: what the calls use. One use of n more, in the calls
def node.used(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +y: L.Shape, +k: U32, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, h0: Re.Node.of(s, x, h, k)) -> Re.Node.of(used(s, n, y), Nat.add(I.one_if(U32.is_eq(n, k)), x), h, k):
  match h0:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Nat, Nat.add(I.times(Re.Held.v(h), k), Nat.add(I.one_if(U32.is_eq(n, k)), x)), Nat.add(I.one_if(U32.is_eq(n, k)), Nat.add(I.times(Re.Held.v(h), k), x)), K.add.swap(I.one_if(U32.is_eq(n, k)), I.times(Re.Held.v(h), k), x)) : W.Node.is(Re.shape(used(s, n, y), k), Tr.Tree.get(~Nat, Re.Held.h(h), k), Re.others(used(s, n, y), _, k));
          %Equal.sym(Maybe<&2, L.Shape>, Re.shape(used(s, n, y), k), Tb.pick(L.Shape, U32.is_eq(n, k), Some{more(y)}, Re.shape(s, k)), shape.used(s, n, y, k)) :
            W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), k), Re.others(used(s, n, y), Nat.add(I.one_if(U32.is_eq(n, k)), Re.owed(h, x, k)), k));
          %Equal.sym(Nat, Re.others(used(s, n, y), Nat.add(I.one_if(U32.is_eq(n, k)), Re.owed(h, x, k)), k), Nat.add(I.one_if(U32.is_eq(n, k)), Re.others(s, Re.owed(h, x, k), k)), others.used(s, n, y, I.one_if(U32.is_eq(n, k)), Re.owed(h, x, k), k, hy)) :
            W.Node.is(Tb.pick(L.Shape, U32.is_eq(n, k), Some{more(y)}, Re.shape(s, k)), Tr.Tree.get(~Nat, Re.Held.h(h), k), _);
          node.pick(U32.is_eq(n, k), s, n, y, k, Tr.Tree.get(~Nat, Re.Held.h(h), k), Re.others(s, Re.owed(h, x, k), k), {==}, hy, a)),
        (%Equal.sym(Nat, Re.bodies(used(s, n, y), k), Re.bodies(s, k), bodies.used(s, n, y, k, hy)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), k)) : Nat}; b)}

# An answer that is a value
# -------------------------

type Use is Data:
  Use{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held, c: U32, x: L.Call, y: L.Call, n: U32, sh: L.Shape}

def use.know(q: Use) -> Data:
  match q:
    case Use{+s, +t, +h, c, +x, +y, n, sh}:
      K.P2(Ev.Every(k => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, k), h, k)), K.P2({Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>},
        K.P2({Re.weight(x) == Re.Weight{L.Call.node(x), None{}} : Re.Weight}, K.P2({Re.weight(y) == Re.Weight{L.Call.node(x), Some{n}} : Re.Weight}, {Re.shape(s, n) == Some{sh} : Maybe<&2, L.Shape>}))))

def use.goal(q: Use, +k: U32) -> Data:
  match q:
    case Use{+s, +t, +h, +c, _, +y, +n, +sh}:
      Re.Node.of(used(s, n, sh), I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, y), k), h, k)

def one.use(+a: Nat, +u: Nat, +s: Nat, +s2: Nat, h: {Nat.add(Nat.add(a, u), s) == Nat.add(Nat.add(a, 0n), s2) : Nat}) -> {s2 == Nat.add(u, s) : Nat}:
  Li.eq([a, u, s, s2], [Li.Two{Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.v{3n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}}], Li.E.v{3n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}},
    Tuple{Equal.sym(Nat, Nat.add(Nat.add(a, u), s), Nat.add(Nat.add(a, 0n), s2), h), Unit{}}, {==}, {==})

def by.weight(+x: L.Call, +w: Re.Weight, +k: U32, e: {Re.weight(x) == w : Re.Weight}) -> {I.call.uses(k, x) == Re.Weight.uses(w, k) : Nat}:
  Equal.trans(Nat, I.call.uses(k, x), Re.Weight.uses(Re.weight(x), k), Re.Weight.uses(w, k), Re.weight.uses(x, k), Equal.cong(Re.Weight, Nat, z => Re.Weight.uses(z, k), Re.weight(x), w, e))

def use.each(+q: Use, +hs: use.know(q), +k: U32) -> use.goal(q, k):
  match q hs:
    case Use{+s, +t, +h, +c, +x, +y, +n, +sh} Tuple{+old, Tuple{+hx, Tuple{+ex, Tuple{+ey, +hn}}}}:
      %Equal.sym(Nat, I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, y), k), Nat.add(I.one_if(U32.is_eq(n, k)), I.sum(~L.Call, ~I.call.uses, t, k)),
          one.use(I.one_if(U32.is_eq(L.Call.node(x), k)), I.one_if(U32.is_eq(n, k)), I.sum(~L.Call, ~I.call.uses, t, k), I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, y), k),
            (%by.weight(y, Re.Weight{L.Call.node(x), Some{n}}, k, ey) : {Nat.add(_, I.sum(~L.Call, ~I.call.uses, t, k)) == Nat.add(Nat.add(I.one_if(U32.is_eq(L.Call.node(x), k)), 0n), I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, y), k)) : Nat};
              %by.weight(x, Re.Weight{L.Call.node(x), None{}}, k, ex) : {Nat.add(I.call.uses(k, y), I.sum(~L.Call, ~I.call.uses, t, k)) == Nat.add(_, I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, y), k)) : Nat};
              Re.sum.put(~I.call.uses, t, c, x, y, k, hx)))) : Re.Node.of(used(s, n, sh), _, h, k)
      node.used(s, I.sum(~L.Call, ~I.call.uses, t, k), h, n, sh, k, hn, Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j), old, k))

def spare.used(s: Re.Seen, -n: U32, -y: L.Shape) -> {Re.spare(used(s, n, y)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def views.used(s: Re.Seen, -n: U32, -y: L.Shape, h: Re.Views(s)) -> Re.Views(used(s, n, y)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def table.used(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, +c: U32, +x: L.Call, +y: L.Call, +n: U32, +sh: L.Shape, +p: Nat, +o: Nat, +hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>},
  +ex: {Re.weight(x) == Re.Weight{L.Call.node(x), None{}} : Re.Weight}, +ey: {Re.weight(y) == Re.Weight{L.Call.node(x), Some{n}} : Re.Weight}, +hn: {Re.shape(s, n) == Some{sh} : Maybe<&2, L.Shape>},
  +hf: W.Fits.call(Some{y}), d: Re.Step(x, y, p, o, p, o), hs: Re.Table(s, t, h, p, o)) -> Re.Table(used(s, n, sh), Tr.Tree.add(~L.Call, t, c, y), h, p, o):
  match hs:
    case Tuple{+h1, Tuple{+h2, Tuple{h3, Tuple{h4, h5}}}}:
      Tuple{Ev.in(~Re.Put, ~Re.Put.fits.know, ~Re.Put.fits.goal, ~Re.Put.fits.each, Re.Put{s, t, h, c, x, y}, Tuple{h1, hf}),
        Tuple{Ev.in(~Use, ~use.know, ~use.goal, ~use.each, Use{s, t, h, c, x, y, n, sh}, Tuple{h2, Tuple{hx, Tuple{ex, Tuple{ey, hn}}}}),
          (%Equal.sym(L.Supply, Re.spare(used(s, n, sh)), Re.spare(s), spare.used(s, n, sh)) : K.P2(Re.Count(_, Tr.Tree.add(~L.Call, t, c, y), p, o), K.P2(Su.Free(~L.Call, _, Tr.Tree.add(~L.Call, t, c, y)), Re.Views(used(s, n, sh))));
            Tuple{Re.count.put(Re.spare(s), t, c, x, y, p, o, p, o, hx, d, h3), Tuple{Su.put(~L.Call, Re.spare(s), c, t, y, h4, Re.has.some(L.Call, Tr.Tree.get(~L.Call, t, c), x, hx)), views.used(s, n, sh, h5)}})}}

# the call c gets the value n
def rest.value(+l: L.Link, +h: Re.Held, +c: U32, +x: L.Call, +y: L.Call, +n: U32, +sh: L.Shape, +p: Nat, +o: Nat, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>},
  +ex: {Re.weight(x) == Re.Weight{L.Call.node(x), None{}} : Re.Weight}, +ey: {Re.weight(y) == Re.Weight{L.Call.node(x), Some{n}} : Re.Weight}, +hn: {I.shape(l, n) == Some{sh} : Maybe<&2, L.Shape>},
  +hf: W.Fits.call(Some{y}), d: Re.Step(x, y, p, o, p, o), r: Rs.Rest(l, h, p, o)) -> Rs.Rest(use.link(L.Link.put(l, c, y), n, sh), h, p, o):
  match r:
    case Tuple{t, g}:
      +m = {L.Link.put(l, c, y) : L.Link}
      Tuple{(%Equal.sym(Re.Seen, Re.seen(use.link(m, n, sh)), used(Re.seen(l), n, sh), Equal.trans(Re.Seen, Re.seen(use.link(m, n, sh)), used(Re.seen(m), n, sh), used(Re.seen(l), n, sh), use.seen(m, n, sh),
              Equal.cong(Re.Seen, Re.Seen, z => used(z, n, sh), Re.seen(m), Re.seen(l), Re.put.seen(l, c, y)))) : Re.Table(_, L.Link.calls(use.link(m, n, sh)), h, p, o);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(use.link(m, n, sh)), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), Equal.trans(L.Dict(L.Call), L.Link.calls(use.link(m, n, sh)), L.Link.calls(m), Tr.Tree.add(~L.Call, L.Link.calls(l), c, y), use.calls(m, n, sh), At.put.calls(l, c, y))) :
            Re.Table(used(Re.seen(l), n, sh), _, h, p, o);
          table.used(Re.seen(l), L.Link.calls(l), h, c, x, y, n, sh, p, o, hx, ex, ey, hn, hf, d, t)),
        use.fitted(m, n, sh, Rs.fitted.put(l, c, y, g))}
