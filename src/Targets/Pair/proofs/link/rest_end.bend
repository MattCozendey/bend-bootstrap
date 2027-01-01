# The rest of the invariant when a side ends
# ==========================================
#
# Its keys are gone at once, and what they used is lost later: it is owed (Re.Held).

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./supply.bend as Su
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs
import ./listed.bend as Ls

def empty() -> Re.Kept:
  Re.Kept{L.View{Tr.Tree.none{}, Tr.Tree.none{}, L.Supply.new()}, Tr.Tree.none{}, Nil{}}

def end.kept(s: L.Side) -> {Re.kept(L.Side.end(s)) == empty() : Re.Kept}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ended(s: Re.Seen, w: L.Who) -> Re.Seen:
  Re.at.side(s, w, empty())

def keys(s: Re.Seen, w: L.Who) -> L.Dict(U32):
  match s w:
    case Re.Seen{_, a, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      a
    case Re.Seen{_, _, a, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      a
    case Re.Seen{_, _, _, a, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      a

# only one has a word of the user that counts
def user(s: Re.Seen, w: L.Who) -> L.Us():
  match s w:
    case Re.Seen{_, _, _, _, _, a, _, _, _, _, _, _, _} L.Who.one{}:
      a
    case _ L.Who.two{}:
      Nil{}
    case _ L.Who.out{}:
      Nil{}

def total(+t: L.Dict(U32), +n: U32) -> Nat:
  I.sum(~U32, ~I.key.uses, t, n)

def shape.end(s: Re.Seen, w: L.Who, -n: U32) -> {Re.shape(ended(s, w), n) == Re.shape(s, n) : Maybe<&2, L.Shape>}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def move.one(+a: Nat, +b: Nat, +c: Nat, +e: Nat, +u: Nat, +x: Nat, +z: Nat, h: {u == a : Nat}) ->
  {Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(Nat.add(u, x), z)))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z))))) : Nat}:
  %Equal.sym(Nat, u, a, h) : {Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(Nat.add(_, x), z)))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z))))) : Nat}
  Li.eq([a, b, c, e, x, z], Nil{}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.v{4n}}, Li.E.v{5n}}}}},
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}}}, Unit{}, {==}, {==})

def move.two(+a: Nat, +b: Nat, +c: Nat, +e: Nat, +u: Nat, +x: Nat, +z: Nat, h: {u == b : Nat}) ->
  {Nat.add(a, Nat.add(c, Nat.add(e, Nat.add(Nat.add(u, x), z)))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z))))) : Nat}:
  %Equal.sym(Nat, u, b, h) : {Nat.add(a, Nat.add(c, Nat.add(e, Nat.add(Nat.add(_, x), z)))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z))))) : Nat}
  Li.eq([a, b, c, e, x, z], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{4n}}, Li.E.v{5n}}}}},
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}}}, Unit{}, {==}, {==})

def move.out(+a: Nat, +b: Nat, +c: Nat, +e: Nat, +u: Nat, +x: Nat, +z: Nat, h: {u == c : Nat}) ->
  {Nat.add(a, Nat.add(b, Nat.add(e, Nat.add(Nat.add(u, x), z)))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z))))) : Nat}:
  %Equal.sym(Nat, u, c, h) : {Nat.add(a, Nat.add(b, Nat.add(e, Nat.add(Nat.add(_, x), z)))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z))))) : Nat}
  Li.eq([a, b, c, e, x, z], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.v{4n}}, Li.E.v{5n}}}}},
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}}}}, Unit{}, {==}, {==})

def others.end(s: Re.Seen, w: L.Who, +u: Nat, +x: Nat, +n: U32, h: {u == total(keys(s, w), n) : Nat}) -> {Re.others(ended(s, w), Nat.add(u, x), n) == Re.others(s, x, n) : Nat}:
  match s w:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _} L.Who.one{}:
      move.one(total(b, n), total(c, n), total(d, n), I.sum(~L.Shape, ~I.shape.uses, a, n), u, x, I.times(e, n), h)
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _} L.Who.two{}:
      move.two(total(b, n), total(c, n), total(d, n), I.sum(~L.Shape, ~I.shape.uses, a, n), u, x, I.times(e, n), h)
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _} L.Who.out{}:
      move.out(total(b, n), total(c, n), total(d, n), I.sum(~L.Shape, ~I.shape.uses, a, n), u, x, I.times(e, n), h)

def bodies.end(s: Re.Seen, w: L.Who, +n: U32, h: {user(s, w) == Nil{} : L.Us()}) -> {Re.bodies(ended(s, w), n) == Re.bodies(s, n) : Nat}:
  match s w:
    case Re.Seen{a, _, _, _, _, f, g, i, j, _, _, _, _} L.Who.one{}:
      %Equal.sym(L.Us(), f, Nil{}, h) : {Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(L.Body.name(g), n), Nat.add(I.times(i, n), I.times(j, n)))) ==
        Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(_, n), Nat.add(I.times(L.Body.name(g), n), Nat.add(I.times(i, n), I.times(j, n))))) : Nat}
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

type End is Data:
  End{s: Re.Seen, w: L.Who, t: L.Dict(L.Call), h: I.Ranks(), v: L.Us()}

def end.know(q: End) -> Data:
  match q:
    case End{+s, +w, +t, +h, +v}:
      K.P2(Ev.Every(n => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), Re.Held{h, Nil{}}, n)), K.P2(Ev.Every(n => {I.times(v, n) == total(keys(s, w), n) : Nat}), {user(s, w) == Nil{} : L.Us()}))

def end.goal(q: End, +n: U32) -> Data:
  match q:
    case End{+s, +w, +t, +h, +v}:
      Re.Node.of(ended(s, w), I.sum(~L.Call, ~I.call.uses, t, n), Re.Held{h, v}, n)

def node.end(+s: Re.Seen, +w: L.Who, +x: Nat, +h: I.Ranks(), +v: L.Us(), +n: U32, hv: {I.times(v, n) == total(keys(s, w), n) : Nat}, hu: {user(s, w) == Nil{} : L.Us()}, h0: Re.Node.of(s, x, Re.Held{h, Nil{}}, n)) -> Re.Node.of(ended(s, w), x, Re.Held{h, v}, n):
  match h0:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(ended(s, w), n), Re.shape(s, n), shape.end(s, w, n)) : W.Node.is(_, Tr.Tree.get(~Nat, h, n), Re.others(ended(s, w), Nat.add(I.times(v, n), x), n));
          %Equal.sym(Nat, Re.others(ended(s, w), Nat.add(I.times(v, n), x), n), Re.others(s, x, n), others.end(s, w, I.times(v, n), x, n, hv)) : W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, h, n), _); a),
        (%Equal.sym(Nat, Re.bodies(ended(s, w), n), Re.bodies(s, n), bodies.end(s, w, n, hu)) : {_ == I.one_if(L.Dict.has(~Nat, h, n)) : Nat}; b)}

def end.each(+q: End, +hs: end.know(q), +n: U32) -> end.goal(q, n):
  match q hs:
    case End{+s, +w, +t, +h, +v} Tuple{+a, Tuple{+b, +c}}:
      node.end(s, w, I.sum(~L.Call, ~I.call.uses, t, n), h, v, n, Ev.out(j => {I.times(v, j) == total(keys(s, w), j) : Nat}, b, n), c, Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, j), a, n))

def spare.end(s: Re.Seen, w: L.Who) -> {Re.spare(ended(s, w)) == Re.spare(s) : L.Supply}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def views.end(s: Re.Seen, w: L.Who, h: Re.Views(s)) -> Re.Views(ended(s, w)):
  match s w h:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{} Tuple{_, b}:
      Tuple{Su.new(~U32), b}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{} Tuple{a, _}:
      Tuple{a, Su.new(~U32)}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{} h:
      h

def table.end(+s: Re.Seen, +w: L.Who, +t: L.Dict(L.Call), +h: I.Ranks(), +v: L.Us(), -p: Nat, -o: Nat, +hv: Ev.Every(n => {I.times(v, n) == total(keys(s, w), n) : Nat}), +hu: {user(s, w) == Nil{} : L.Us()}, hs: Re.Table(s, t, Re.Held{h, Nil{}}, p, o)) -> Re.Table(ended(s, w), t, Re.Held{h, v}, p, o):
  match hs:
    case Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}}:
      Tuple{h1, Tuple{Ev.in(~End, ~end.know, ~end.goal, ~end.each, End{s, w, t, h, v}, Tuple{h2, Tuple{hv, hu}}),
        Tuple{(%Equal.sym(L.Supply, Re.spare(ended(s, w)), Re.spare(s), spare.end(s, w)) : Re.Count(_, t, p, o); h3), Tuple{(%Equal.sym(L.Supply, Re.spare(ended(s, w)), Re.spare(s), spare.end(s, w)) : Su.Free(~L.Call, _, t); h4), views.end(s, w, h5)}}}}

# The link
# --------

# the nodes that the keys of a side used
def nodes(+s: L.Side) -> L.Us():
  L.Tickets.calls(Tr.Tree.keys(~U32, L.Side.keys(s)), L.Side.keys(s))

def end.seen(+l: L.Link, +w: L.Who) -> {Re.seen(L.Link.set(l, w, L.Side.end(L.Link.side(l, w)))) == ended(Re.seen(l), w) : Re.Seen}:
  Equal.trans(Re.Seen, Re.seen(L.Link.set(l, w, L.Side.end(L.Link.side(l, w)))), Re.at.side(Re.seen(l), w, Re.kept(L.Side.end(L.Link.side(l, w)))), ended(Re.seen(l), w), Re.set.at(l, w, L.Side.end(L.Link.side(l, w))),
    Equal.cong(Re.Kept, Re.Seen, z => Re.at.side(Re.seen(l), w, z), Re.kept(L.Side.end(L.Link.side(l, w))), empty(), end.kept(L.Link.side(l, w))))

def end.calls(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.calls(L.Link.set(l, w, s)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def end.keys(l: L.Link, w: L.Who) -> {keys(Re.seen(l), w) == L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

type Side is Data:
  Side{l: L.Link, w: L.Who}

def owe.know(q: Side) -> Data:
  match q:
    case Side{l, w}:
      Ks.Fit(U32, L.Side.keys(L.Link.side(l, w)))

def owe.goal(q: Side, +n: U32) -> Data:
  match q:
    case Side{+l, +w}:
      {I.times(nodes(L.Link.side(l, w)), n) == total(keys(Re.seen(l), w), n) : Nat}

def owe.each(+q: Side, +h: owe.know(q), +n: U32) -> owe.goal(q, n):
  match q:
    case Side{+l, +w}:
      %Equal.sym(L.Dict(U32), keys(Re.seen(l), w), L.Side.keys(L.Link.side(l, w)), end.keys(l, w)) : {I.times(nodes(L.Link.side(l, w)), n) == total(_, n) : Nat}
      Ls.values(L.Side.keys(L.Link.side(l, w)), n, h)

def fit.end(s: L.Side, h: W.Fits.side(s)) -> W.Fits.side(L.Side.end(s)):
  match s h:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _} Tuple{a, Tuple{b, _}}:
      Tuple{a, Tuple{b, Tuple{Unit{}, Unit{}}}}

def fit.keys(-s: L.Side, h: W.Fits.side(s)) -> Ks.Fit(U32, L.Side.keys(s)):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, _}}}:
      a

def end.rest(+l: L.Link, +w: L.Who, +h: I.Ranks(), -p: Nat, -o: Nat, hu: {user(Re.seen(l), w) == Nil{} : L.Us()}, r: Rs.Rest(l, Re.Held{h, Nil{}}, p, o)) -> Rs.Rest(L.Link.set(l, w, L.Side.end(L.Link.side(l, w))), Re.Held{h, nodes(L.Link.side(l, w))}, p, o):
  match r:
    case Tuple{t, +f}:
      +s = {L.Side.end(L.Link.side(l, w)) : L.Side}
      Tuple{(%Equal.sym(Re.Seen, Re.seen(L.Link.set(l, w, s)), ended(Re.seen(l), w), end.seen(l, w)) : Re.Table(_, L.Link.calls(L.Link.set(l, w, s)), Re.Held{h, nodes(L.Link.side(l, w))}, p, o);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.set(l, w, s)), L.Link.calls(l), end.calls(l, w, s)) : Re.Table(ended(Re.seen(l), w), _, Re.Held{h, nodes(L.Link.side(l, w))}, p, o);
          table.end(Re.seen(l), w, L.Link.calls(l), h, nodes(L.Link.side(l, w)), p, o, Ev.in(~Side, ~owe.know, ~owe.goal, ~owe.each, Side{l, w}, fit.keys(L.Link.side(l, w), Rs.fitted.at(l, w, f))), hu, t)),
        Rs.fitted.set(l, w, s, fit.end(L.Link.side(l, w), Rs.fitted.at(l, w, f)), f)}
