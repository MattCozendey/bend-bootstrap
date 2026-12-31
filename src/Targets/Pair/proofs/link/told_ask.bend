# The request that main says comes into the link
# ==============================================
#
# Its body was in the heap before. No node has it, and the link has no other request.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./tables.bend as Tb
import ./supply.bend as Su
import ./look.bend as Lo
import ./alike.bend as Al
import ./traces.bend as Tc
import ./release_run.bend as Rn
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./talk_steps.bend as Ts
import ./talks.bend as Ta
import ./rows.bend as R
import ./line.bend as Ln
import ./told_law.bend as Tl
import ./told_state.bend as S
import ./told_kids.bend as Kd
import ./told_heap.bend as Hp

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def with(l: L.Link, n0: U32, sz: Nat) -> L.Link:
  L.Link.with_ask(l, Some{L.Body{n0, sz}})

# What it does not change
# -----------------------

def calls.is(l: L.Link, -n0: U32, -sz: Nat) -> {L.Link.calls(with(l, n0, sz)) == L.Link.calls(l) : L.Dict(L.Call)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def shapes.is(l: L.Link, -n0: U32, -sz: Nat) -> {L.Link.shapes(with(l, n0, sz)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def side.is(l: L.Link, -n0: U32, -sz: Nat, w: L.Who) -> {L.Link.side(with(l, n0, sz), w) == L.Link.side(l, w) : L.Side}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def aside.is(l: L.Link, -n0: U32, -sz: Nat, +w: L.Who) -> {Tl.aside(with(l, n0, sz), w) == Tl.aside(l, w) : Tl.Aside}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def ask.is(l: L.Link, -n0: U32, -sz: Nat) -> {L.Link.ask(with(l, n0, sz)) == Some{L.Body{n0, sz}} : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def alike(l: L.Link, +n0: U32, +sz: Nat) -> Lo.Alike(l, with(l, n0, sz)):
  match l:
    case L.Link{+main, +cap, +slots, +names, +shapes, +calls, +one, +two, +out, +places, +ask, +asked, +loose, +gone}:
      +a = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, ask, asked, loose, gone} : L.Link}
      +b = {L.Link{main, cap, slots, names, shapes, calls, one, two, out, places, Some{L.Body{n0, sz}}, asked, loose, gone} : L.Link}
      Tuple{{==}, Tuple{{==}, Tuple{W.Three{{==}, {==}, {==}}, Tuple{Rn.nodes.eq(a, b, {==}), Rn.kids.eq(a, b, {==})}}}}

# The bodies
# ----------

def asks(s: Re.Seen, q: Maybe<&2, L.Body>) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, _, h, i, j, k, m, n}:
      Re.Seen{a, b, c, d, e, f, q, h, i, j, k, m, n}

def asked(s: Re.Seen) -> Maybe<&2, L.Body>:
  match s:
    case Re.Seen{_, _, _, _, _, _, g, _, _, _, _, _, _}:
      g

def seen.is(l: L.Link, -n0: U32, -sz: Nat) -> {Re.seen(with(l, n0, sz)) == asks(Re.seen(l), Some{L.Body{n0, sz}}) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def seen.ask(l: L.Link) -> {asked(Re.seen(l)) == L.Link.ask(l) : Maybe<&2, L.Body>}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def is_next(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+_:
      Unit

def zero.l(a: Nat, -b: Nat, h: {Nat.add(a, b) == 0n : Nat}) -> K.P2({a == 0n : Nat}, {b == 0n : Nat}):
  match a:
    case 0n:
      Tuple{{==}, h}
    case 1n+p:
      Empty.absurd(K.P2({1n+p == 0n : Nat}, {b == 0n : Nat}), (%h : is_next(_); Unit{} : Empty))

def one.more(+a: Nat, +b: Nat, +r: Nat, h: {Nat.add(a, Nat.add(b, r)) == 0n : Nat}) -> {Nat.add(a, Nat.add(b, 1n+r)) == 1n : Nat}:
  +x = {zero.l(a, Nat.add(b, r), h) : K.P2({a == 0n : Nat}, {Nat.add(b, r) == 0n : Nat})}
  +y = {zero.l(b, r, K.p2.snd({a == 0n : Nat}, {Nat.add(b, r) == 0n : Nat}, x)) : K.P2({b == 0n : Nat}, {r == 0n : Nat})}
  %Equal.sym(Nat, a, 0n, K.p2.fst({a == 0n : Nat}, {Nat.add(b, r) == 0n : Nat}, x)) : {Nat.add(_, Nat.add(b, 1n+r)) == 1n : Nat}
  %Equal.sym(Nat, b, 0n, K.p2.fst({b == 0n : Nat}, {r == 0n : Nat}, y)) : {Nat.add(0n, Nat.add(_, 1n+r)) == 1n : Nat}
  %Equal.sym(Nat, r, 0n, K.p2.snd({b == 0n : Nat}, {r == 0n : Nat}, y)) : {1n+_ == 1n : Nat}
  {==}

def size.any(x: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, -u: Nat, h: W.Node.is(x, None{}, u)) -> W.Node.is(x, z, u):
  match x:
    case Some{+y}:
      K.none.some(Nat, W.Node.is(Some{y}, z, u), W.Shape.size(y), K.p2.snd({L.Shape.users(y) == u : Nat}, {None{} == Some{W.Shape.size(y)} : Maybe<&2, Nat>}, h))
    case None{}:
      h

type Nd is Data:
  Nd{s: Re.Seen, t: L.Dict(L.Call), h: I.Ranks(), n0: U32, sz: Nat}

def node.know(q: Nd) -> Data:
  match q:
    case Nd{s, t, +h, n0, _}:
      K.P2(Ev.Every(n => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), Re.Held{h, Nil{}}, n)), K.P2({asked(s) == None{} : Maybe<&2, L.Body>}, {Tr.Tree.get(~Nat, h, n0) == None{} : Maybe<&2, Nat>}))

def node.goal(q: Nd, +n: U32) -> Data:
  match q:
    case Nd{+s, +t, +h, +n0, +sz}:
      Re.Node.of(asks(s, Some{L.Body{n0, sz}}), I.sum(~L.Call, ~I.call.uses, t, n), Re.Held{Tr.Tree.add(~Nat, h, n0, sz), Nil{}}, n)

def Node.at(+s: Re.Seen, +x: Nat, +z: Maybe<&2, Nat>, +n: U32) -> Data:
  K.P2(W.Node.is(Re.shape(s, n), z, Re.others(s, x, n)), {Re.bodies(s, n) == I.one_if(Maybe.is_some(&2, Nat, z)) : Nat})

def node.no(+a: L.Dict(L.Shape), +b1: L.Dict(U32), +c: L.Dict(U32), +d: L.Dict(U32), +e: L.Us(), +f: L.Us(), +h1: L.Us(), +i: L.Us(), +j: L.View, +k: L.View, +m: L.View, +nm: L.Supply, +x: Nat, +h: I.Ranks(), +n0: U32, +sz: Nat, +n: U32, +eb: {U32.is_eq(n0, n) == False{} : Bool}, o: Node.at(Re.Seen{a, b1, c, d, e, f, None{}, h1, i, j, k, m, nm}, x, Tr.Tree.get(~Nat, h, n), n)) -> Node.at(Re.Seen{a, b1, c, d, e, f, Some{L.Body{n0, sz}}, h1, i, j, k, m, nm}, x, Tr.Tree.get(~Nat, h, n), n):
  match o:
    case Tuple{p, q}:
      Tuple{p, (%Equal.sym(Bool, U32.is_eq(n0, n), False{}, eb) : {Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(f, n), Nat.add(Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n), Nat.add(I.times(h1, n), I.times(i, n))))) == I.one_if(Maybe.is_some(&2, Nat, Tr.Tree.get(~Nat, h, n))) : Nat}; q)}

def node.go(b: Bool, +a: L.Dict(L.Shape), +b1: L.Dict(U32), +c: L.Dict(U32), +d: L.Dict(U32), +e: L.Us(), +f: L.Us(), +h1: L.Us(), +i: L.Us(), +j: L.View, +k: L.View, +m: L.View, +nm: L.Supply, +x: Nat, +h: I.Ranks(), +n0: U32, +sz: Nat, +n: U32, +eb: {U32.is_eq(n0, n) == b : Bool}, hh: {Tr.Tree.get(~Nat, h, n0) == None{} : Maybe<&2, Nat>},
  o: Node.at(Re.Seen{a, b1, c, d, e, f, None{}, h1, i, j, k, m, nm}, x, Tr.Tree.get(~Nat, h, n), n)) -> Node.at(Re.Seen{a, b1, c, d, e, f, Some{L.Body{n0, sz}}, h1, i, j, k, m, nm}, x, Tb.pick(Nat, b, Some{sz}, Tr.Tree.get(~Nat, h, n)), n):
  match b:
    case True{}:
      +e0 = {(%Kd.eq.of(n0, n, eb) : {Tr.Tree.get(~Nat, h, _) == None{} : Maybe<&2, Nat>}; hh) : {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}}
      +u = {Re.others(Re.Seen{a, b1, c, d, e, f, None{}, h1, i, j, k, m, nm}, x, n) : Nat}
      +o1 = {(%e0 : Node.at(Re.Seen{a, b1, c, d, e, f, None{}, h1, i, j, k, m, nm}, x, _, n); o) : Node.at(Re.Seen{a, b1, c, d, e, f, None{}, h1, i, j, k, m, nm}, x, None{}, n)}
      Tuple{size.any(Tr.Tree.get(~L.Shape, a, n), Some{sz}, u, K.p2.fst(W.Node.is(Tr.Tree.get(~L.Shape, a, n), None{}, u), {Re.bodies(Re.Seen{a, b1, c, d, e, f, None{}, h1, i, j, k, m, nm}, n) == 0n : Nat}, o1)),
        (%Equal.sym(Bool, U32.is_eq(n0, n), True{}, eb) : {Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), Nat.add(I.times(f, n), Nat.add(Nat.add(Bool.pick(Nat, _, 1n, 0n), 0n), Nat.add(I.times(h1, n), I.times(i, n))))) == 1n : Nat};
          one.more(I.one_if(Maybe.is_some(&2, L.Shape, Tr.Tree.get(~L.Shape, a, n))), I.times(f, n), Nat.add(I.times(h1, n), I.times(i, n)), K.p2.snd(W.Node.is(Tr.Tree.get(~L.Shape, a, n), None{}, u), {Re.bodies(Re.Seen{a, b1, c, d, e, f, None{}, h1, i, j, k, m, nm}, n) == 0n : Nat}, o1)))}
    case False{}:
      node.no(a, b1, c, d, e, f, h1, i, j, k, m, nm, x, h, n0, sz, n, eb, o)

def node.if(b: Bool, s: Re.Seen, +x: Nat, +h: I.Ranks(), +n0: U32, +sz: Nat, +n: U32, +eb: {U32.is_eq(n0, n) == b : Bool}, hg: {asked(s) == None{} : Maybe<&2, L.Body>}, hh: {Tr.Tree.get(~Nat, h, n0) == None{} : Maybe<&2, Nat>}, o: Node.at(s, x, Tr.Tree.get(~Nat, h, n), n)) ->
  Node.at(asks(s, Some{L.Body{n0, sz}}), x, Tb.pick(Nat, b, Some{sz}, Tr.Tree.get(~Nat, h, n)), n):
  match s:
    case Re.Seen{+a, +b1, +c, +d, +e, +f, +g, +h1, +i, +j, +k, +m, +nm}:
      node.go(b, a, b1, c, d, e, f, h1, i, j, k, m, nm, x, h, n0, sz, n, eb, hh, (%hg : Node.at(Re.Seen{a, b1, c, d, e, f, _, h1, i, j, k, m, nm}, x, Tr.Tree.get(~Nat, h, n), n); o))

def node.each(+q: Nd, +hs: node.know(q), +n: U32) -> node.goal(q, n):
  match q hs:
    case Nd{+s, +t, +h, +n0, +sz} Tuple{+o, Tuple{+hg, +hh}}:
      +x = {I.sum(~L.Call, ~I.call.uses, t, n) : Nat}
      %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n0, sz), n), Tb.pick(Nat, U32.is_eq(n0, n), Some{sz}, Tr.Tree.get(~Nat, h, n)), Tb.dict.add(~Nat, h, n0, sz, n)) : Node.at(asks(s, Some{L.Body{n0, sz}}), x, _, n)
      node.if(U32.is_eq(n0, n), s, x, h, n0, sz, n, {==}, hg, hh, Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, Nil{}}, j), o, n))

def spare.is(s: Re.Seen, -q: Maybe<&2, L.Body>) -> {Re.spare(asks(s, q)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def views.is(s: Re.Seen, -q: Maybe<&2, L.Body>, h: Re.Views(s)) -> Re.Views(asks(s, q)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def table(+s: Re.Seen, +t: L.Dict(L.Call), +h: I.Ranks(), +n0: U32, +sz: Nat, +hg: {asked(s) == None{} : Maybe<&2, L.Body>}, +hh: {Tr.Tree.get(~Nat, h, n0) == None{} : Maybe<&2, Nat>}, r: Re.Table(s, t, Re.Held{h, Nil{}}, 0n, 0n)) -> Re.Table(asks(s, Some{L.Body{n0, sz}}), t, Re.Held{Tr.Tree.add(~Nat, h, n0, sz), Nil{}}, 0n, 0n):
  match r:
    case Tuple{a, Tuple{+b, Tuple{c, Tuple{d, e}}}}:
      +z = {asks(s, Some{L.Body{n0, sz}}) : Re.Seen}
      Tuple{a, Tuple{Ev.in(~Nd, ~node.know, ~node.goal, ~node.each, Nd{s, t, h, n0, sz}, Tuple{b, Tuple{hg, hh}}),
        (%Equal.sym(L.Supply, Re.spare(z), Re.spare(s), spare.is(s, Some{L.Body{n0, sz}})) : K.P2(Re.Count(_, t, 0n, 0n), K.P2(Su.Free(~L.Call, _, t), Re.Views(z))); Tuple{c, Tuple{d, views.is(s, Some{L.Body{n0, sz}}, e)}})}}

# LAW: the counts are right with the request
def rest(+l: L.Link, +h: I.Ranks(), +n0: U32, +sz: Nat, +hg: {L.Link.ask(l) == None{} : Maybe<&2, L.Body>}, +hh: {Tr.Tree.get(~Nat, h, n0) == None{} : Maybe<&2, Nat>}, r: Rs.Rest(l, Re.Held{h, Nil{}}, 0n, 0n)) -> Rs.Rest(with(l, n0, sz), Re.Held{Tr.Tree.add(~Nat, h, n0, sz), Nil{}}, 0n, 0n):
  match r:
    case Tuple{t, +g}:
      +m = {with(l, n0, sz) : L.Link}
      Tuple{(%Equal.sym(Re.Seen, Re.seen(m), asks(Re.seen(l), Some{L.Body{n0, sz}}), seen.is(l, n0, sz)) : Re.Table(_, L.Link.calls(m), Re.Held{Tr.Tree.add(~Nat, h, n0, sz), Nil{}}, 0n, 0n);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), calls.is(l, n0, sz)) : Re.Table(asks(Re.seen(l), Some{L.Body{n0, sz}}), _, Re.Held{Tr.Tree.add(~Nat, h, n0, sz), Nil{}}, 0n, 0n);
          table(Re.seen(l), L.Link.calls(l), h, n0, sz, Equal.trans(Maybe<&2, L.Body>, asked(Re.seen(l)), L.Link.ask(l), None{}, seen.ask(l), hg), hh, t)),
        Rs.fitted.same(l, m, L.Link.side(l, L.Who.one{}), side.is(l, n0, sz, L.Who.one{}), side.is(l, n0, sz, L.Who.two{}), side.is(l, n0, sz, L.Who.out{}), g)}

# The heap holds what the link says
# ---------------------------------

type Hd is Data:
  Hd{h: I.Ranks(), b: L.Dict(T.Bytes()), n0: U32, sz: Nat}

def due.know(q: Hd) -> Data:
  match q:
    case Hd{h, b, n0, sz}:
      Ev.Every(n => Hp.Due.at(Some{L.Body{n0, sz}}, h, b, n))

def due.goal(q: Hd, +n: U32) -> Data:
  match q:
    case Hd{h, b, n0, sz}:
      {Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n0, sz), n) == Hp.weigh(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}

def due.each(+q: Hd, +hs: due.know(q), +n: U32) -> due.goal(q, n):
  match q:
    case Hd{+h, +b, +n0, +sz}:
      Equal.trans(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n0, sz), n), Tb.pick(Nat, U32.is_eq(n0, n), Some{sz}, Tr.Tree.get(~Nat, h, n)), Hp.weigh(Tr.Tree.get(~T.Bytes(), b, n)), Tb.dict.add(~Nat, h, n0, sz, n), Ev.out(j => Hp.Due.at(Some{L.Body{n0, sz}}, h, b, j), hs, n))

def heap(+h: I.Ranks(), +b: L.Dict(T.Bytes()), +n0: U32, +sz: Nat, +hs: Ev.Every(n => Hp.Due.at(Some{L.Body{n0, sz}}, h, b, n))) -> Ev.Every(n => {Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n0, sz), n) == Hp.weigh(Tr.Tree.get(~T.Bytes(), b, n)) : Maybe<&2, Nat>}):
  Ev.in(~Hd, ~due.know, ~due.goal, ~due.each, Hd{h, b, n0, sz}, hs)

# The talks
# ---------

type Tq is Data:
  Tq{l: L.Link, n0: U32, sz: Nat, d: I.Items(), w: L.Who, v: Ro.Talk}

def seen.same(+l: L.Link, +n0: U32, +sz: Nat, +w: L.Who) -> {Ts.seen(L.Link.side(with(l, n0, sz), w)) == Ts.seen(L.Link.side(l, w)) : Ts.Seen}:
  Equal.cong(L.Side, Ts.Seen, z => Ts.seen(z), L.Link.side(with(l, n0, sz), w), L.Link.side(l, w), side.is(l, n0, sz, w))

def tq.know(q: Tq) -> Data:
  Unit

def tq.goal(q: Tq, +k: U32) -> Data:
  match q:
    case Tq{_, _, _, _, _, +v}:
      {Ta.talk4(v, k) == Ta.talk4(v, k) : Ta.Four}

def tq.each(+q: Tq, +h: Unit, +k: U32) -> tq.goal(q, k):
  match q:
    case Tq{_, _, _, _, _, +v}:
      {==}

def see(+l: L.Link, +n0: U32, +sz: Nat, +w: L.Who, +v: L.Who) -> W.Unless(L.Who.is_same(w, v), {Ts.seen(L.Link.side(with(l, n0, sz), v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}):
  S.unless(L.Who.is_same(w, v), {Ts.seen(L.Link.side(with(l, n0, sz), v)) == Ts.seen(L.Link.side(l, v)) : Ts.Seen}, seen.same(l, n0, sz, v))

def talks(+l: L.Link, +n0: U32, +sz: Nat, +d: I.Items(), +w: L.Who, +v: Ro.Talk, h: Ta.Talks(l, d, w, v)) -> Ta.Talks(with(l, n0, sz), d, w, v):
  Ln.talks.same(l, with(l, n0, sz), d, w, v, v, h, Ev.in(~Tq, ~tq.know, ~tq.goal, ~tq.each, Tq{l, n0, sz, d, w, v}, Unit{}), o => o, calls.is(l, n0, sz), seen.same(l, n0, sz, w))

# LAW: the others see nothing of it
def beside(+l: L.Link, +n0: U32, +sz: Nat, +d: I.Items(), +w: L.Who, +b: L.Dict(T.Bytes())) -> Tl.Beside.of(w, d, l, b, d, with(l, n0, sz), b):
  +m = {with(l, n0, sz) : L.Link}
  +ec = {calls.is(l, n0, sz) : {L.Link.calls(m) == L.Link.calls(l) : L.Dict(L.Call)}}
  Tuple{aside.is(l, n0, sz, w), Tuple{Ts.others.same(d, l, m, w, ec, W.Three{see(l, n0, sz, w, L.Who.one{}), see(l, n0, sz, w, L.Who.two{}), see(l, n0, sz, w, L.Who.out{})}), Tuple{S.older.few(l, m, w, R.older.calls(l, m, ec)), S.fewer.self(b)}}}
