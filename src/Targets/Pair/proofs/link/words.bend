# The words of the user
# =====================
#
# A request and the bodies that can go are numbers in the link. When a body goes from one of these places to another, nothing else changes.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./free.bend as Fr
import ./release_run.bend as Rn
import ./wake.bend as Wa
import ./rest_word.bend as Lt
import ./alike.bend as Al
import ./look.bend as Lo
import ./supply.bend as Su0

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def places(l: L.Link) -> List<&2, L.Who>:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, x, _, _, _, _}:
      x

def words(l: L.Link, pl: List<&2, L.Who>, ak: Maybe<&2, L.Body>, as: L.Us(), gn: L.Us()) -> L.Link:
  match l:
    case L.Link{main, cap, slots, names, shapes, calls, one, two, out, _, _, _, loose, _}:
      L.Link{main, cap, slots, names, shapes, calls, one, two, out, pl, ak, as, loose, gn}

def calls.is(l: L.Link, -pl: List<&2, L.Who>, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us()) -> {L.Link.calls(words(l, pl, ak, as, gn)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shapes.is(l: L.Link, -pl: List<&2, L.Who>, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us()) -> {L.Link.shapes(words(l, pl, ak, as, gn)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def main.is(l: L.Link, -pl: List<&2, L.Who>, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us()) -> {L.Link.main(words(l, pl, ak, as, gn)) == L.Link.main(l) : Bool}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def side.is(l: L.Link, -pl: List<&2, L.Who>, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us(), w: L.Who) -> {L.Link.side(words(l, pl, ak, as, gn), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

# LAW: it shows the same
def same(+l: L.Link, +pl: List<&2, L.Who>, +ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us()) -> Lt.Same(l, words(l, pl, ak, as, gn)):
  Tuple{calls.is(l, pl, ak, as, gn), W.Three{Equal.cong(L.Side, Lt.Shown, z => Lt.shown(z), L.Link.side(words(l, pl, ak, as, gn), L.Who.one{}), L.Link.side(l, L.Who.one{}), side.is(l, pl, ak, as, gn, L.Who.one{})), Equal.cong(L.Side, Lt.Shown, z => Lt.shown(z), L.Link.side(words(l, pl, ak, as, gn), L.Who.two{}), L.Link.side(l, L.Who.two{}), side.is(l, pl, ak, as, gn, L.Who.two{})),
    Equal.cong(L.Side, Lt.Shown, z => Lt.shown(z), L.Link.side(words(l, pl, ak, as, gn), L.Who.out{}), L.Link.side(l, L.Who.out{}), side.is(l, pl, ak, as, gn, L.Who.out{}))}}

def alike(+l: L.Link, +pl: List<&2, L.Who>, +ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us()) -> Lo.Alike(l, words(l, pl, ak, as, gn)):
  Tuple{main.is(l, pl, ak, as, gn), Tuple{calls.is(l, pl, ak, as, gn), Tuple{W.Three{Equal.cong(L.Side, L.Side, z => Lo.bare(z), L.Link.side(words(l, pl, ak, as, gn), L.Who.one{}), L.Link.side(l, L.Who.one{}), side.is(l, pl, ak, as, gn, L.Who.one{})), Equal.cong(L.Side, L.Side, z => Lo.bare(z), L.Link.side(words(l, pl, ak, as, gn), L.Who.two{}), L.Link.side(l, L.Who.two{}), side.is(l, pl, ak, as, gn, L.Who.two{})),
      Equal.cong(L.Side, L.Side, z => Lo.bare(z), L.Link.side(words(l, pl, ak, as, gn), L.Who.out{}), L.Link.side(l, L.Who.out{}), side.is(l, pl, ak, as, gn, L.Who.out{}))}, Tuple{Rn.nodes.eq(l, words(l, pl, ak, as, gn), shapes.is(l, pl, ak, as, gn)), Rn.kids.eq(l, words(l, pl, ak, as, gn), shapes.is(l, pl, ak, as, gn))}}}}

# The numbers of the bodies
# -------------------------

def at(+ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us(), +n: U32) -> Nat:
  Nat.add(I.times(L.Body.name(ak), n), Nat.add(I.times(as, n), I.times(gn, n)))

# each body is somewhere
def Moved(-l: L.Link, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us()) -> Data:
  Ev.Every(n => {at(ak, as, gn, n) == at(L.Link.ask(l), I.asked(l), L.Link.gone(l), n) : Nat})

def said(s: Re.Seen, ak: Maybe<&2, L.Body>, as: L.Us(), gn: L.Us()) -> Re.Seen:
  match s:
    case Re.Seen{a, k1, k2, k3, lo, f, _, _, _, v1, v2, v3, nm}:
      Re.Seen{a, k1, k2, k3, lo, f, ak, as, gn, v1, v2, v3, nm}

def seen.is(l: L.Link, -pl: List<&2, L.Who>, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us()) -> {Re.seen(words(l, pl, ak, as, gn)) == said(Re.seen(l), ak, as, gn) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def was(s: Re.Seen, +n: U32) -> Nat:
  match s:
    case Re.Seen{_, _, _, _, _, _, ak, as, gn, _, _, _, _}:
      at(ak, as, gn, n)

def said.bodies(s: Re.Seen, +ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us(), +n: U32, h: {at(ak, as, gn, n) == was(s, n) : Nat}) -> {Re.bodies(said(s, ak, as, gn), n) == Re.bodies(s, n) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, +f, +ak0, +as0, +gn0, _, _, _, _}:
      Equal.cong(Nat, Nat, z => Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(f, n), z)), at(ak, as, gn, n), at(ak0, as0, gn0, n), h)

def said.shape(s: Re.Seen, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us(), -n: U32) -> {Re.shape(said(s, ak, as, gn), n) == Re.shape(s, n) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.others(s: Re.Seen, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us(), -x: Nat, -n: U32) -> {Re.others(said(s, ak, as, gn), x, n) == Re.others(s, x, n) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

type Node is Data:
  Node{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held, ak: Maybe<&2, L.Body>, as: L.Us(), gn: L.Us()}

def node.know(q: Node) -> Data:
  match q:
    case Node{s, t, +h, ak, as, gn}:
      K.P2(Ev.Every(n => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n)), Ev.Every(n => {at(ak, as, gn, n) == was(s, n) : Nat}))

def node.goal(q: Node, +n: U32) -> Data:
  match q:
    case Node{s, t, +h, ak, as, gn}:
      Re.Node.of(said(s, ak, as, gn), I.sum(~L.Call, ~I.call.uses, t, n), h, n)

def node.said(+s: Re.Seen, +x: Nat, +h: Re.Held, +ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us(), +n: U32, w: {at(ak, as, gn, n) == was(s, n) : Nat}, o: Re.Node.of(s, x, h, n)) -> Re.Node.of(said(s, ak, as, gn), x, h, n):
  match o:
    case Tuple{p, e}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(said(s, ak, as, gn), n), Re.shape(s, n), said.shape(s, ak, as, gn, n)) : W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(said(s, ak, as, gn), Re.owed(h, x, n), n));
          %Equal.sym(Nat, Re.others(said(s, ak, as, gn), Re.owed(h, x, n), n), Re.others(s, Re.owed(h, x, n), n), said.others(s, ak, as, gn, Re.owed(h, x, n), n)) : W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), _); p),
        Equal.trans(Nat, Re.bodies(said(s, ak, as, gn), n), Re.bodies(s, n), I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)), said.bodies(s, ak, as, gn, n, w), e)}

def node.each(+q: Node, +k: node.know(q), +n: U32) -> node.goal(q, n):
  match q k:
    case Node{+s, +t, +h, +ak, +as, +gn} Tuple{+o, +w}:
      node.said(s, I.sum(~L.Call, ~I.call.uses, t, n), h, ak, as, gn, n, Ev.out(j => {at(ak, as, gn, j) == was(s, j) : Nat}, w, n), Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j), o, n))

def said.spare(s: Re.Seen, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us()) -> {Re.spare(said(s, ak, as, gn)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.views(s: Re.Seen, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us(), h: Re.Views(s)) -> Re.Views(said(s, ak, as, gn)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def table.said(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, +ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us(), +w: Ev.Every(n => {at(ak, as, gn, n) == was(s, n) : Nat}), x: Re.Table(s, t, h, p, o)) -> Re.Table(said(s, ak, as, gn), t, h, p, o):
  match x:
    case Tuple{a, Tuple{+b, Tuple{c, Tuple{e, v}}}}:
      Tuple{a, Tuple{Ev.in(~Node, ~node.know, ~node.goal, ~node.each, Node{s, t, h, ak, as, gn}, Tuple{b, w}), Tuple{(%Equal.sym(L.Supply, Re.spare(said(s, ak, as, gn)), Re.spare(s), said.spare(s, ak, as, gn)) : Re.Count(_, t, p, o); c),
        Tuple{(%Equal.sym(L.Supply, Re.spare(said(s, ak, as, gn)), Re.spare(s), said.spare(s, ak, as, gn)) : Su0.Free(~L.Call, _, t); e), said.views(s, ak, as, gn, v)}}}}

def fitted(l: L.Link, -pl: List<&2, L.Who>, -ak: Maybe<&2, L.Body>, -as: L.Us(), -gn: L.Us(), h: Rs.Fitted(l)) -> Rs.Fitted(words(l, pl, ak, as, gn)):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} W.Three{x, y, z}:
      W.Three{x, y, z}

def rest(+l: L.Link, +pl: List<&2, L.Who>, +ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us(), +h: Re.Held, -p: Nat, -o: Nat, +w: Moved(l, ak, as, gn), x: Rs.Rest(l, h, p, o)) -> Rs.Rest(words(l, pl, ak, as, gn), h, p, o):
  match x:
    case Tuple{t, f}:
      Tuple{(%Equal.sym(L.Dict(L.Call), L.Link.calls(words(l, pl, ak, as, gn)), L.Link.calls(l), calls.is(l, pl, ak, as, gn)) : Re.Table(Re.seen(words(l, pl, ak, as, gn)), _, h, p, o); %Equal.sym(Re.Seen, Re.seen(words(l, pl, ak, as, gn)), said(Re.seen(l), ak, as, gn), seen.is(l, pl, ak, as, gn)) : Re.Table(_, L.Link.calls(l), h, p, o);
          table.said(Re.seen(l), L.Link.calls(l), h, p, o, ak, as, gn, w, t)), fitted(l, pl, ak, as, gn, f)}

# LAW: the link is as before
def fine(+l: L.Link, +pl: List<&2, L.Who>, +ak: Maybe<&2, L.Body>, +as: L.Us(), +gn: L.Us(), +d: I.Items(), +g: I.Ranks(), +h: Re.Held, +w: Moved(l, ak, as, gn), +fl: St.Fine(l, Wa.plain(d, g, h), Nil{}, 0n, 0n)) -> St.Fine(words(l, pl, ak, as, gn), Wa.plain(d, g, h), Nil{}, 0n, 0n):
  Tuple{Al.alike(l, d, g, words(l, pl, ak, as, gn), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}, Fr.fine.spots(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl), alike(l, pl, ak, as, gn)), rest(l, pl, ak, as, gn, h, 0n, 0n, w, Fr.fine.rest(l, Wa.plain(d, g, h), Nil{}, 0n, 0n, fl))}

# The request is said
# -------------------

def ask.is(l: L.Link) -> {L.Link.ask_said(l) == words(l, places(l), None{}, L.Body.name(L.Link.ask(l)), L.Link.gone(l)) : L.Link}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

type Lnk is Data:
  Lnk{l: L.Link}

def ask.know(q: Lnk) -> Data:
  match q:
    case Lnk{l}:
      {I.asked(l) == Nil{} : L.Us()}

def ask.goal(q: Lnk, +n: U32) -> Data:
  match q:
    case Lnk{+l}:
      {at(None{}, L.Body.name(L.Link.ask(l)), L.Link.gone(l), n) == at(L.Link.ask(l), I.asked(l), L.Link.gone(l), n) : Nat}

def ask.each(+q: Lnk, +h: ask.know(q), +n: U32) -> ask.goal(q, n):
  match q:
    case Lnk{+l}:
      %Equal.sym(L.Us(), I.asked(l), Nil{}, h) : {at(None{}, L.Body.name(L.Link.ask(l)), L.Link.gone(l), n) == at(L.Link.ask(l), _, L.Link.gone(l), n) : Nat}
      {==}

def ask.moved(+l: L.Link, +h: {I.asked(l) == Nil{} : L.Us()}) -> Moved(l, None{}, L.Body.name(L.Link.ask(l)), L.Link.gone(l)):
  Ev.in(~Lnk, ~ask.know, ~ask.goal, ~ask.each, Lnk{l}, h)
