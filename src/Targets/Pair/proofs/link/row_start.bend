# The row of a side begins
# ========================
#
# Written by mkstart.py. All that waits in the queues goes into the row, and a word of the user goes out at once. Its body is gone with that.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/taut.bend as Tt
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./supply.bend as Su
import ./atoms.bend as At
import ./look.bend as Lo
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./release_rest.bend as Rr
import ./release_run.bend as Rn
import ./stops.bend as St
import ./alike.bend as Al
import ./unheard.bend as Un
import ./to_over.bend as To
import ./talks.bend as Ta
import ./talk_steps.bend as Ts
import ./free.bend as Fr
import ./blocks.bend as Bl
import ./rows.bend as R

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# the queue, the first one first
def order(q: L.Queue) -> L.Us():
  match q:
    case L.Queue{todo, late}:
      List.append(&2, U32, todo, List.reverse(&2, U32, late))

def or.no(b: Bool) -> {b || False{} == b : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def swap(a: Bool, b: Bool, -c: Bool) -> {a || (b || c) == (b || a) || c : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def so.same(b: Bool) -> {Tt.so(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def same.same(b: Bool) -> {Tt.same(b, b) == True{} : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def has.go(xs: L.Us(), +acc: L.Us(), +j: U32) -> {I.has(List.reverse.go(&2, U32, xs, acc), j) == (I.has(xs, j) || I.has(acc, j)) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +r}:
      %Equal.sym(Bool, I.has(List.reverse.go(&2, U32, r, Con{x, acc}), j), I.has(r, j) || (U32.is_eq(x, j) || I.has(acc, j)), has.go(r, Con{x, acc}, j)) : {_ == (U32.is_eq(x, j) || I.has(r, j)) || I.has(acc, j) : Bool}
      swap(I.has(r, j), U32.is_eq(x, j), I.has(acc, j))

def order.has(q: L.Queue, +j: U32) -> {I.has(order(q), j) == I.in_queue(q, j) : Bool}:
  match q:
    case L.Queue{+todo, +late}:
      %Equal.sym(Bool, I.has(List.append(&2, U32, todo, List.reverse(&2, U32, late)), j), I.has(todo, j) || I.has(List.reverse(&2, U32, late), j), At.in.append(todo, List.reverse(&2, U32, late), j)) : {_ == I.has(todo, j) || I.has(late, j) : Bool}
      %Equal.sym(Bool, I.has(List.reverse(&2, U32, late), j), I.has(late, j) || False{}, has.go(late, Nil{}, j)) : {I.has(todo, j) || _ == I.has(todo, j) || I.has(late, j) : Bool}
      %Equal.sym(Bool, I.has(late, j) || False{}, I.has(late, j), or.no(I.has(late, j))) : {I.has(todo, j) || _ == I.has(todo, j) || I.has(late, j) : Bool}
      {==}

# all that waits for w
def row0(+l: L.Link, +w: L.Who) -> I.Row:
  I.Row{w, order(I.answers(L.Side.news(L.Link.side(l, w)))), order(I.submits(L.Side.news(L.Link.side(l, w)))), order(I.cancels(L.Side.news(L.Link.side(l, w)))), L.Side.first(L.Link.side(l, w))}

def Said(-l: L.Link, +w: L.Who) -> Data:
  W.Unless(L.Who.is_same(w, L.Who.one{}), {L.Side.user(L.Link.side(l, w)) == None{} : Maybe<&2, Ro.Say<L.Body>>})

# the link when the row begins
def started(+l: L.Link, +w: L.Who) -> L.Link:
  L.Link.gone_too(Un.unheard.s1(l, w), I.user.body(L.Side.user(L.Link.side(l, w))))

# The queues
# ----------

type Two is Data:
  Two{l: L.Link, w: L.Who}

def none.know(q: Two) -> Data:
  Unit

def answers.goal(q: Two, j: U32) -> Data:
  match q:
    case Two{+l, +w}:
      {Tt.so(I.s.answers(l, w, j), I.has(order(I.answers(L.Side.news(L.Link.side(l, w)))), j)) == True{} : Bool}

def answers.each(+q: Two, +h: none.know(q), +j: U32) -> answers.goal(q, j):
  match q:
    case Two{+l, +w}:
      %Equal.sym(Bool, I.has(order(I.answers(L.Side.news(L.Link.side(l, w)))), j), I.in_queue(I.answers(L.Side.news(L.Link.side(l, w))), j), order.has(I.answers(L.Side.news(L.Link.side(l, w))), j)) : {Tt.so(I.s.answers(l, w, j), _) == True{} : Bool}
      so.same(I.s.answers(l, w, j))

def submits.goal(q: Two, j: U32) -> Data:
  match q:
    case Two{+l, +w}:
      {Tt.so(I.s.submits(l, w, j), I.has(order(I.submits(L.Side.news(L.Link.side(l, w)))), j)) == True{} : Bool}

def submits.each(+q: Two, +h: none.know(q), +j: U32) -> submits.goal(q, j):
  match q:
    case Two{+l, +w}:
      %Equal.sym(Bool, I.has(order(I.submits(L.Side.news(L.Link.side(l, w)))), j), I.in_queue(I.submits(L.Side.news(L.Link.side(l, w))), j), order.has(I.submits(L.Side.news(L.Link.side(l, w))), j)) : {Tt.so(I.s.submits(l, w, j), _) == True{} : Bool}
      so.same(I.s.submits(l, w, j))

def cancels.goal(q: Two, j: U32) -> Data:
  match q:
    case Two{+l, +w}:
      {Tt.so(I.s.cancels(l, w, j), I.has(order(I.cancels(L.Side.news(L.Link.side(l, w)))), j)) == True{} : Bool}

def cancels.each(+q: Two, +h: none.know(q), +j: U32) -> cancels.goal(q, j):
  match q:
    case Two{+l, +w}:
      %Equal.sym(Bool, I.has(order(I.cancels(L.Side.news(L.Link.side(l, w)))), j), I.in_queue(I.cancels(L.Side.news(L.Link.side(l, w))), j), order.has(I.cancels(L.Side.news(L.Link.side(l, w))), j)) : {Tt.so(I.s.cancels(l, w, j), _) == True{} : Bool}
      so.same(I.s.cancels(l, w, j))

def first.goal(q: Two, j: U32) -> Data:
  match q:
    case Two{+l, +w}:
      {Tt.same(I.s.first(l, w, j), I.has(L.Side.first(L.Link.side(l, w)), j)) == True{} : Bool}

def first.each(+q: Two, +h: none.know(q), +j: U32) -> first.goal(q, j):
  match q:
    case Two{+l, +w}:
      same.same(I.s.first(l, w, j))

def spots(+l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}, y))) -> W.Spots(y => I.Local(Un.unheard.s1(l, w), d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, Some{row0(l, w)}}}, y)):
  Un.unheard(l, d, g, w, order(I.answers(L.Side.news(L.Link.side(l, w)))), order(I.submits(L.Side.news(L.Link.side(l, w)))), order(I.cancels(L.Side.news(L.Link.side(l, w)))), L.Side.first(L.Link.side(l, w)), Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, old,
    Ev.in(~Two, ~none.know, ~answers.goal, ~answers.each, Two{l, w}, Unit{}), Ev.in(~Two, ~none.know, ~submits.goal, ~submits.each, Two{l, w}, Unit{}), Ev.in(~Two, ~none.know, ~cancels.goal, ~cancels.each, Two{l, w}, Unit{}), Ev.in(~Two, ~none.know, ~first.goal, ~first.each, Two{l, w}, Unit{}))

# The word goes
# -------------

def gone.hush(l: L.Link, -ns: L.Us()) -> {Rn.hush(L.Link.gone_too(l, ns)) == Rn.hush(l) : Rn.Hush}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def gone.shapes(l: L.Link, -ns: L.Us()) -> {L.Link.shapes(L.Link.gone_too(l, ns)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def spots.gone(+l: L.Link, +ns: L.Us(), +d: I.Items(), +g: I.Ranks(), +row: I.Row, +ov: Maybe<&2, L.Who>, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, I.Due{None{}, Some{row}}}, y))) -> W.Spots(y => I.Local(L.Link.gone_too(l, ns), d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, I.Due{None{}, Some{row}}}, y)):
  +m = {L.Link.gone_too(l, ns) : L.Link}
  +e = {gone.shapes(l, ns) : {L.Link.shapes(m) == L.Link.shapes(l) : L.Dict(L.Shape)}}
  Al.alike(l, d, g, m, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, I.Due{None{}, Some{row}}, old, Rn.alike(l, m, gone.hush(l, ns), Rn.nodes.eq(l, m, e), Rn.kids.eq(l, m, e)))

# the counts of the bodies
type Node is Data:
  Node{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held}

# the word is said
def said(s: Re.Seen) -> Re.Seen:
  match s:
    case Re.Seen{+a, +k1, +k2, +k3, +lo, +f, +ak, +as, +gn, +v1, +v2, +v3, +nm}:
      Re.Seen{a, k1, k2, k3, lo, Nil{}, ak, as, List.append(&2, U32, f, gn), v1, v2, v3, nm}

def node.know(q: Node) -> Data:
  match q:
    case Node{s, t, +h}:
      Ev.Every(n => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n))

def node.goal(q: Node, +n: U32) -> Data:
  match q:
    case Node{s, t, +h}:
      Re.Node.of(said(s), I.sum(~L.Call, ~I.call.uses, t, n), h, n)

def said.bodies(s: Re.Seen, +n: U32) -> {Re.bodies(said(s), n) == Re.bodies(s, n) : Nat}:
  match s:
    case Re.Seen{+a, +k1, +k2, +k3, +lo, +f, +ak, +as, +gn, +v1, +v2, +v3, +nm}:
      %Equal.sym(Nat, I.times(List.append(&2, U32, f, gn), n), Nat.add(I.times(f, n), I.times(gn, n)), Rr.times.append(f, gn, n)) :
        {Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(L.Body.name(ak), n), Nat.add(I.times(as, n), _))) ==
          Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(ak), n), Nat.add(I.times(as, n), I.times(gn, n))))) : Nat}
      Li.eq([I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), I.times(L.Body.name(ak), n), I.times(as, n), I.times(f, n), I.times(gn, n)], Nil{},
        Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{4n}}}}}, Unit{}, {==}, {==})

def said.shape(s: Re.Seen, -n: U32) -> {Re.shape(said(s), n) == Re.shape(s, n) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.others(s: Re.Seen, -x: Nat, -n: U32) -> {Re.others(said(s), x, n) == Re.others(s, x, n) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def node.said(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, o: Re.Node.of(s, x, h, n)) -> Re.Node.of(said(s), x, h, n):
  match o:
    case Tuple{p, e}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(said(s), n), Re.shape(s, n), said.shape(s, n)) : W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(said(s), Re.owed(h, x, n), n));
          %Equal.sym(Nat, Re.others(said(s), Re.owed(h, x, n), n), Re.others(s, Re.owed(h, x, n), n), said.others(s, Re.owed(h, x, n), n)) : W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), _); p),
        Equal.trans(Nat, Re.bodies(said(s), n), Re.bodies(s, n), I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)), said.bodies(s, n), e)}

def node.each(+q: Node, +o: node.know(q), +n: U32) -> node.goal(q, n):
  match q:
    case Node{+s, +t, +h}:
      node.said(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n, Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j), o, n))

def said.spare(s: Re.Seen) -> {Re.spare(said(s)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def said.views(s: Re.Seen, h: Re.Views(s)) -> Re.Views(said(s)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def table.said(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, x: Re.Table(s, t, h, p, o)) -> Re.Table(said(s), t, h, p, o):
  match x:
    case Tuple{a, Tuple{+b, Tuple{c, Tuple{e, v}}}}:
      Tuple{a, Tuple{Ev.in(~Node, ~node.know, ~node.goal, ~node.each, Node{s, t, h}, b), Tuple{(%Equal.sym(L.Supply, Re.spare(said(s)), Re.spare(s), said.spare(s)) : Re.Count(_, t, p, o); c),
        Tuple{(%Equal.sym(L.Supply, Re.spare(said(s)), Re.spare(s), said.spare(s)) : Su.Free(~L.Call, _, t); e), said.views(s, v)}}}}

def fit.unheard(s: L.Side, h: W.Fits.side(s)) -> W.Fits.side(L.Side.unheard(s)):
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def fitted.gone(l: L.Link, -ns: L.Us(), h: Rs.Fitted(l)) -> Rs.Fitted(L.Link.gone_too(l, ns)):
  match l h:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} W.Three{x, y, z}:
      W.Three{x, y, z}

# the link that is seen
def seen.one(l: L.Link) -> {Re.seen(started(l, L.Who.one{})) == said(Re.seen(l)) : Re.Seen}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, L.Side{+view, +keys, +open, +work, +count, +wait, +awaits, +near, +drops, +user, +first, +news, +runs, +is_dead}, +two, +out, +places, +ask, +asked, +loose, +gone}:
      {==}

def seen.two(l: L.Link, h: Said(l, L.Who.two{})) -> {Re.seen(started(l, L.Who.two{})) == Re.seen(l) : Re.Seen}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, L.Side{+view, +keys, +open, +work, +count, +wait, +awaits, +near, +drops, +user, +first, +news, +runs, +is_dead}, +out, +places, +ask, +asked, +loose, +gone}:
      %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, user, None{}, h) : {Re.seen(L.Link.gone_too(Un.unheard.s1(L.Link{main, cap, slots, names, shapes, calls, one, L.Side{view, keys, open, work, count, wait, awaits, near, drops, user, first, news, runs, is_dead}, out, places, ask, asked, loose, gone}, L.Who.two{}), I.user.body(_))) == Re.seen(L.Link{main, cap, slots, names, shapes, calls, one, L.Side{view, keys, open, work, count, wait, awaits, near, drops, user, first, news, runs, is_dead}, out, places, ask, asked, loose, gone}) : Re.Seen}
      {==}

def seen.out(l: L.Link, h: Said(l, L.Who.out{})) -> {Re.seen(started(l, L.Who.out{})) == Re.seen(l) : Re.Seen}:
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, L.Side{+view, +keys, +open, +work, +count, +wait, +awaits, +near, +drops, +user, +first, +news, +runs, +is_dead}, +places, +ask, +asked, +loose, +gone}:
      %Equal.sym(Maybe<&2, Ro.Say<L.Body>>, user, None{}, h) : {Re.seen(L.Link.gone_too(Un.unheard.s1(L.Link{main, cap, slots, names, shapes, calls, one, two, L.Side{view, keys, open, work, count, wait, awaits, near, drops, user, first, news, runs, is_dead}, places, ask, asked, loose, gone}, L.Who.out{}), I.user.body(_))) == Re.seen(L.Link{main, cap, slots, names, shapes, calls, one, two, L.Side{view, keys, open, work, count, wait, awaits, near, drops, user, first, news, runs, is_dead}, places, ask, asked, loose, gone}) : Re.Seen}
      {==}

def calls.is(+l: L.Link, +w: L.Who) -> {L.Link.calls(started(l, w)) == L.Link.calls(l) : L.Dict(L.Call)}:
  Equal.trans(L.Dict(L.Call), L.Link.calls(started(l, w)), L.Link.calls(Un.unheard.s1(l, w)), L.Link.calls(l), Rn.calls.eq(Un.unheard.s1(l, w), started(l, w), gone.hush(Un.unheard.s1(l, w), I.user.body(L.Side.user(L.Link.side(l, w))))), At.set.calls(l, w, L.Side.unheard(L.Link.side(l, w))))

def table.is(w: L.Who, +l: L.Link, +h: Re.Held, -p: Nat, -o: Nat, hu: Said(l, w), x: Re.Table(Re.seen(l), L.Link.calls(l), h, p, o)) -> Re.Table(Re.seen(started(l, w)), L.Link.calls(l), h, p, o):
  match w:
    case L.Who.one{}:
      %Equal.sym(Re.Seen, Re.seen(started(l, L.Who.one{})), said(Re.seen(l)), seen.one(l)) : Re.Table(_, L.Link.calls(l), h, p, o)
      table.said(Re.seen(l), L.Link.calls(l), h, p, o, x)
    case L.Who.two{}:
      %Equal.sym(Re.Seen, Re.seen(started(l, L.Who.two{})), Re.seen(l), seen.two(l, hu)) : Re.Table(_, L.Link.calls(l), h, p, o)
      x
    case L.Who.out{}:
      %Equal.sym(Re.Seen, Re.seen(started(l, L.Who.out{})), Re.seen(l), seen.out(l, hu)) : Re.Table(_, L.Link.calls(l), h, p, o)
      x

def rest(+l: L.Link, +w: L.Who, +h: Re.Held, -p: Nat, -o: Nat, hu: Said(l, w), x: Rs.Rest(l, h, p, o)) -> Rs.Rest(started(l, w), h, p, o):
  match x:
    case Tuple{t, +f}:
      Tuple{(%Equal.sym(L.Dict(L.Call), L.Link.calls(started(l, w)), L.Link.calls(l), calls.is(l, w)) : Re.Table(Re.seen(started(l, w)), _, h, p, o); table.is(w, l, h, p, o, hu, t)),
        fitted.gone(Un.unheard.s1(l, w), I.user.body(L.Side.user(L.Link.side(l, w))), Rs.fitted.set(l, w, L.Side.unheard(L.Link.side(l, w)), fit.unheard(L.Link.side(l, w), Rs.fitted.at(l, w, f)), f))}

def of.side(s: L.Side) -> Tc.CalmSide:
  R.less(Tc.calm.side(s))

def bare.less(s: L.Side) -> {of.side(Lo.bare(s)) == R.less(Tc.calm.side(s)) : Tc.CalmSide}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# what the others see of a link, read from all that is not hushed
def of.hush(h: Rn.Hush, w: L.Who) -> Tc.Calm:
  match h w:
    case Rn.Hush{main, cap, slots, _, _, _, two, out, places, ask, asked} L.Who.one{}:
      Tc.Calm{main, cap, slots, Tr.Tree.none{}, R.nothing(), of.side(two), of.side(out), places, ask, asked, Nil{}}
    case Rn.Hush{main, cap, slots, _, _, one, _, out, places, ask, asked} L.Who.two{}:
      Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(one), R.nothing(), of.side(out), places, ask, asked, Nil{}}
    case Rn.Hush{main, cap, slots, _, _, one, two, _, places, ask, asked} L.Who.out{}:
      Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(one), of.side(two), R.nothing(), places, ask, asked, Nil{}}

def hush.aside(l: L.Link, w: L.Who) -> {of.hush(Rn.hush(l), w) == R.aside(Tc.calm(l), w) : Tc.Calm}:
  match l w:
    case L.Link{+main, +cap, +slots, _, _, _, +one, +two, +out, +places, +ask, +asked, _, _} L.Who.one{}:
      %bare.less(two) : {Tc.Calm{main, cap, slots, Tr.Tree.none{}, R.nothing(), of.side(Lo.bare(two)), of.side(Lo.bare(out)), places, ask, asked, Nil{}} == Tc.Calm{main, cap, slots, Tr.Tree.none{}, R.nothing(), _, R.less(Tc.calm.side(out)), places, ask, asked, Nil{}} : Tc.Calm}
      %bare.less(out) : {Tc.Calm{main, cap, slots, Tr.Tree.none{}, R.nothing(), of.side(Lo.bare(two)), of.side(Lo.bare(out)), places, ask, asked, Nil{}} == Tc.Calm{main, cap, slots, Tr.Tree.none{}, R.nothing(), of.side(Lo.bare(two)), _, places, ask, asked, Nil{}} : Tc.Calm}
      {==}
    case L.Link{+main, +cap, +slots, _, _, _, +one, +two, +out, +places, +ask, +asked, _, _} L.Who.two{}:
      %bare.less(one) : {Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(Lo.bare(one)), R.nothing(), of.side(Lo.bare(out)), places, ask, asked, Nil{}} == Tc.Calm{main, cap, slots, Tr.Tree.none{}, _, R.nothing(), R.less(Tc.calm.side(out)), places, ask, asked, Nil{}} : Tc.Calm}
      %bare.less(out) : {Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(Lo.bare(one)), R.nothing(), of.side(Lo.bare(out)), places, ask, asked, Nil{}} == Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(Lo.bare(one)), R.nothing(), _, places, ask, asked, Nil{}} : Tc.Calm}
      {==}
    case L.Link{+main, +cap, +slots, _, _, _, +one, +two, +out, +places, +ask, +asked, _, _} L.Who.out{}:
      %bare.less(one) : {Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(Lo.bare(one)), of.side(Lo.bare(two)), R.nothing(), places, ask, asked, Nil{}} == Tc.Calm{main, cap, slots, Tr.Tree.none{}, _, R.less(Tc.calm.side(two)), R.nothing(), places, ask, asked, Nil{}} : Tc.Calm}
      %bare.less(two) : {Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(Lo.bare(one)), of.side(Lo.bare(two)), R.nothing(), places, ask, asked, Nil{}} == Tc.Calm{main, cap, slots, Tr.Tree.none{}, of.side(Lo.bare(one)), _, R.nothing(), places, ask, asked, Nil{}} : Tc.Calm}
      {==}

# All of it
# ---------

# between two steps
def base(+f: R.Fix) -> St.Mid:
  St.Mid{R.Fix.d(f), R.Fix.g(f), Re.Held{R.Fix.h(f), Nil{}}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, None{}}}

def spots.over(over: Bool, +l: L.Link, +w: L.Who, +d: I.Items(), +g: I.Ranks(), +row: I.Row, +old: W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, None{}, I.Due{None{}, Some{row}}}, y))) -> W.Spots(y => I.Local(l, d, g, I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, R.turn(over, w), I.Due{None{}, Some{row}}}, y)):
  match over:
    case True{}:
      To.to_over(l, d, g, w, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, I.Due{None{}, Some{row}}, old)
    case False{}:
      old

def aside.hush(+l: L.Link, +m: L.Link, +w: L.Who, e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> {R.aside(Tc.calm(m), w) == R.aside(Tc.calm(l), w) : Tc.Calm}:
  %hush.aside(m, w) : {_ == R.aside(Tc.calm(l), w) : Tc.Calm}
  %hush.aside(l, w) : {of.hush(Rn.hush(m), w) == _ : Tc.Calm}
  Equal.cong(Rn.Hush, Tc.Calm, z => of.hush(z, w), Rn.hush(m), Rn.hush(l), e)

def side.gone(l: L.Link, -ns: L.Us(), w: L.Who) -> {L.Link.side(L.Link.gone_too(l, ns), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def side.set(l: L.Link, w: L.Who, -s: L.Side) -> {L.Link.side(L.Link.set(l, w, s), w) == s : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def started.side(+l: L.Link, +w: L.Who) -> {L.Link.side(started(l, w), w) == L.Side.unheard(L.Link.side(l, w)) : L.Side}:
  Equal.trans(L.Side, L.Link.side(started(l, w), w), L.Link.side(Un.unheard.s1(l, w), w), L.Side.unheard(L.Link.side(l, w)), side.gone(Un.unheard.s1(l, w), I.user.body(L.Side.user(L.Link.side(l, w))), w), side.set(l, w, L.Side.unheard(L.Link.side(l, w))))

def idle.unheard(s: L.Side) -> {L.Side.is_idle(L.Side.unheard(s)) == L.Side.is_idle(s) : Bool}:
  match s:
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, False{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, False{}, True{}}:
      {==}
    case L.Side{_, _, _, _, _, _, _, _, _, _, _, _, True{}, _}:
      {==}

def awake(+l: L.Link, +w: L.Who, h: R.Awake(l, w)) -> R.Awake(started(l, w), w):
  %Equal.sym(L.Side, L.Link.side(started(l, w), w), L.Side.unheard(L.Link.side(l, w)), started.side(l, w)) : {L.Side.is_idle(_) == True{} : Bool}
  %Equal.sym(Bool, L.Side.is_idle(L.Side.unheard(L.Link.side(l, w))), L.Side.is_idle(L.Link.side(l, w)), idle.unheard(L.Link.side(l, w))) : {_ == True{} : Bool}
  h

def quiet.hush(+l: L.Link, +m: L.Link, +w: L.Who, +e: {Rn.hush(m) == Rn.hush(l) : Rn.Hush}) -> R.Quiet(l, m, w):
  Tuple{aside.hush(l, m, w, e), R.older.calls(l, m, Rn.calls.eq(l, m, e))}

def shapes.bones(+l: L.Link, +w: L.Who) -> {Tc.bones(L.Link.shapes(started(l, w))) == Tc.bones(L.Link.shapes(l)) : L.Dict(L.Shape)}:
  Equal.cong(L.Dict(L.Shape), L.Dict(L.Shape), z => Tc.bones(z), L.Link.shapes(started(l, w)), L.Link.shapes(l), Equal.trans(L.Dict(L.Shape), L.Link.shapes(started(l, w)), L.Link.shapes(Un.unheard.s1(l, w)), L.Link.shapes(l),
    gone.shapes(Un.unheard.s1(l, w), I.user.body(L.Side.user(L.Link.side(l, w)))), At.set.shapes(l, w, L.Side.unheard(L.Link.side(l, w)))))

# LAW: the link when the row begins
def keeps(+f: R.Fix, +l: L.Link, +over: Bool, +fl: St.Fine(l, base(f), Nil{}, 0n, 0n), hb: Bl.Blocks(l, R.mean(f)), ha: R.Awake(l, R.Fix.w(f)), hu: Said(l, R.Fix.w(f)), +e0: {R.Fix.l0(f) == l : L.Link}) -> R.Keeps(f, started(l, R.Fix.w(f)), over, row0(l, R.Fix.w(f))):
  +w = {R.Fix.w(f) : L.Who}
  +d = {R.Fix.d(f) : I.Items()}
  +m1 = {Un.unheard.s1(l, w) : L.Link}
  +m = {started(l, w) : L.Link}
  +e = {gone.hush(m1, I.user.body(L.Side.user(L.Link.side(l, w)))) : {Rn.hush(m) == Rn.hush(m1) : Rn.Hush}}
  Tuple{Tuple{spots.over(over, m, w, d, R.Fix.g(f), row0(l, w), spots.gone(m1, I.user.body(L.Side.user(L.Link.side(l, w))), d, R.Fix.g(f), row0(l, w), None{}, spots(l, w, d, R.Fix.g(f), Fr.fine.spots(l, base(f), Nil{}, 0n, 0n, fl)))),
      rest(l, w, Re.Held{R.Fix.h(f), Nil{}}, 0n, 0n, hu, Fr.fine.rest(l, base(f), Nil{}, 0n, 0n, fl))},
    (%Equal.sym(L.Link, R.Fix.l0(f), l, e0) : K.P2(Ta.Others(d, _, m, w), K.P2(Bl.Blocks(m, R.mean(f)), K.P2(R.Quiet(_, m, w), R.Awake(m, w))));
      Tuple{Ts.others.then(d, l, m1, m, w, Ts.others.set(d, l, w, L.Side.unheard(L.Link.side(l, w))), Ts.others.hush(d, m1, m, w, e)), Tuple{Bl.fewer(l, m, R.mean(f), R.fewer.bones(l, m, shapes.bones(l, w)), hb),
        Tuple{R.quiet.then(l, m1, m, w, R.quiet.set(l, w, L.Side.unheard(L.Link.side(l, w))), quiet.hush(m1, m, w, e)), awake(l, w, ha)}}})}

# Only main hears the user
# ------------------------

def user.none(m: Maybe<&2, Ro.Say<L.Body>>, b: Bool, h: So(Tt.so(Maybe.is_some(&2, Ro.Say<L.Body>, m) || b, False{}))) -> {m == None{} : Maybe<&2, Ro.Say<L.Body>>}:
  match m:
    case None{}:
      {==}
    case Some{+x}:
      K.ff({Some{x} == None{} : Maybe<&2, Ro.Say<L.Body>>}, h)

def and.no(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def heard.main(+l: L.Link, w: L.Who, +d: I.Items(), +g: I.Ranks(), +x: I.X, +old: W.Spots(y => I.Local(l, d, g, x, y))) -> Said(l, w):
  match w:
    case L.Who.one{}:
      Unit{}
    case L.Who.two{}:
      user.none(L.Side.user(L.Link.side(l, L.Who.two{})), I.s.waits_user(l, L.Who.two{}) && Bool.not(I.s.runs(l, L.Who.two{})), (%and.no(L.Link.main(l)) : So(Tt.so(I.s.word(l, L.Who.two{}) || (I.s.waits_user(l, L.Who.two{}) && Bool.not(I.s.runs(l, L.Who.two{}))), _)); Ge.word(l, d, g, x, old, L.Who.two{}, 0, 0, 0)))
    case L.Who.out{}:
      user.none(L.Side.user(L.Link.side(l, L.Who.out{})), I.s.waits_user(l, L.Who.out{}) && Bool.not(I.s.runs(l, L.Who.out{})), (%and.no(L.Link.main(l)) : So(Tt.so(I.s.word(l, L.Who.out{}) || (I.s.waits_user(l, L.Who.out{}) && Bool.not(I.s.runs(l, L.Who.out{}))), _)); Ge.word(l, d, g, x, old, L.Who.out{}, 0, 0, 0)))
