# What is owed is lost
# ====================
#
# Link.lose_all moves the nodes that are owed (Re.Held) into the list of the losses.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./look.bend as Lo
import ./alike.bend as Al
import ./release_run.bend as Rn

def held(+q: St.Mid, h: Re.Held) -> St.Mid:
  St.Mid{St.Mid.d(q), St.Mid.g(q), h, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q)}

def more(s: Re.Seen, n: U32) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, i, j, v1, v2, v3, k}:
      Re.Seen{a, b, c, d, Con{n, e}, f, g, i, j, v1, v2, v3, k}

def lose.seen(l: L.Link, -n: U32) -> {Re.seen(L.Link.lose(l, n)) == more(Re.seen(l), n) : Re.Seen}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def lose.hush(l: L.Link, -n: U32) -> {Rn.hush(L.Link.lose(l, n)) == Rn.hush(l) : Rn.Hush}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def lose.shapes(l: L.Link, -n: U32) -> {L.Link.shapes(L.Link.lose(l, n)) == L.Link.shapes(l) : L.Dict(L.Shape)}:
  match l:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def move(+a: Nat, +b: Nat, +c: Nat, +e: Nat, +u: Nat, +r: Nat, +x: Nat, +z: Nat) ->
  {Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(Nat.add(r, x), Nat.add(u, z)))))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(Nat.add(Nat.add(u, r), x), z))))) : Nat}:
  Li.eq([a, b, c, e, u, r, x, z], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.a{Li.E.v{5n}, Li.E.v{6n}}, Li.E.a{Li.E.v{4n}, Li.E.v{7n}}}}}}},
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{6n}}, Li.E.v{7n}}}}}}, Unit{}, {==}, {==})

def others.more(s: Re.Seen, +n: U32, +r: L.Us(), +x: Nat, +j: U32) -> {Re.others(more(s, n), Nat.add(I.times(r, j), x), j) == Re.others(s, Nat.add(I.times(Con{n, r}, j), x), j) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      move(I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), I.one_if(U32.is_eq(n, j)), I.times(r, j), x, I.times(e, j))

def shape.more(s: Re.Seen, -n: U32, -j: U32) -> {Re.shape(more(s, n), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def bodies.more(s: Re.Seen, -n: U32, +j: U32) -> {Re.bodies(more(s, n), j) == Re.bodies(s, j) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

type Owe is Data:
  Owe{s: Re.Seen, t: L.Dict(L.Call), h: I.Ranks(), n: U32, r: L.Us()}

def owe.know(q: Owe) -> Data:
  match q:
    case Owe{+s, +t, +h, +n, +r}:
      Rn.Nodes(s, t, Re.Held{h, Con{n, r}})

def owe.goal(q: Owe, +j: U32) -> Data:
  match q:
    case Owe{+s, +t, +h, +n, +r}:
      Re.Node.of(more(s, n), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, r}, j)

def node.more(+s: Re.Seen, +x: Nat, +h: I.Ranks(), +n: U32, +r: L.Us(), +j: U32, h0: Re.Node.of(s, x, Re.Held{h, Con{n, r}}, j)) -> Re.Node.of(more(s, n), x, Re.Held{h, r}, j):
  match h0:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(more(s, n), j), Re.shape(s, j), shape.more(s, n, j)) : W.Node.is(_, Tr.Tree.get(~Nat, h, j), Re.others(more(s, n), Nat.add(I.times(r, j), x), j));
          %Equal.sym(Nat, Re.others(more(s, n), Nat.add(I.times(r, j), x), j), Re.others(s, Nat.add(I.times(Con{n, r}, j), x), j), others.more(s, n, r, x, j)) : W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, h, j), _); a),
        (%Equal.sym(Nat, Re.bodies(more(s, n), j), Re.bodies(s, j), bodies.more(s, n, j)) : {_ == I.one_if(L.Dict.has(~Nat, h, j)) : Nat}; b)}

def owe.each(+q: Owe, +hs: owe.know(q), +j: U32) -> owe.goal(q, j):
  match q:
    case Owe{+s, +t, +h, +n, +r}:
      node.more(s, I.sum(~L.Call, ~I.call.uses, t, j), h, n, r, j, Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, Con{n, r}}, i), hs, j))

def more.spare(s: Re.Seen, -n: U32) -> {Re.spare(more(s, n)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def more.views(s: Re.Seen, -n: U32, h: Re.Views(s)) -> Re.Views(more(s, n)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def table.more(+s: Re.Seen, +t: L.Dict(L.Call), +h: I.Ranks(), +n: U32, +r: L.Us(), -p: Nat, -o: Nat, hs: Re.Table(s, t, Re.Held{h, Con{n, r}}, p, o)) -> Re.Table(more(s, n), t, Re.Held{h, r}, p, o):
  match hs:
    case Tuple{h1, Tuple{h2, Tuple{h3, Tuple{h4, h5}}}}:
      Tuple{h1, Tuple{Ev.in(~Owe, ~owe.know, ~owe.goal, ~owe.each, Owe{s, t, h, n, r}, h2), Tuple{(%Equal.sym(L.Supply, Re.spare(more(s, n)), Re.spare(s), more.spare(s, n)) : Re.Count(_, t, p, o); h3),
        Tuple{(%Equal.sym(L.Supply, Re.spare(more(s, n)), Re.spare(s), more.spare(s, n)) : Su.Free(~L.Call, _, t); h4), more.views(s, n, h5)}}}}

# no: nothing is owed any longer
def Lost(+l: L.Link, +m: L.Link, +q: St.Mid, +h: I.Ranks(), +cs: L.Us(), -p: Nat, -o: Nat) -> Data:
  K.P2(St.Fine(m, held(q, Re.Held{h, Nil{}}), cs, p, o), K.P2({Rn.hush(m) == Rn.hush(l) : Rn.Hush}, Rn.Fewer(l, m)))

def lost.then(+l: L.Link, +a: L.Link, +m: L.Link, +q: St.Mid, +h: I.Ranks(), +cs: L.Us(), -p: Nat, -o: Nat, e: {Rn.hush(a) == Rn.hush(l) : Rn.Hush}, +t: Rn.Fewer(l, a), g: Lost(a, m, q, h, cs, p, o)) -> Lost(l, m, q, h, cs, p, o):
  match g:
    case Tuple{f, Tuple{d, +u}}:
      Tuple{f, Tuple{Equal.trans(Rn.Hush, Rn.hush(m), Rn.hush(a), Rn.hush(l), d, e), Rn.fewer.then(l, a, m, t, u)}}

def lose.one(+l: L.Link, +n: U32, +r: L.Us(), +q: St.Mid, +h: I.Ranks(), +cs: L.Us(), -p: Nat, -o: Nat, f: St.Fine(l, held(q, Re.Held{h, Con{n, r}}), cs, p, o)) -> St.Fine(L.Link.lose(l, n), held(q, Re.Held{h, r}), cs, p, o):
  match f:
    case Tuple{+old, Tuple{t, g}}:
      +m = {L.Link.lose(l, n) : L.Link}
      +e = {lose.hush(l, n) : {Rn.hush(m) == Rn.hush(l) : Rn.Hush}}
      Tuple{Al.alike(l, St.Mid.d(q), St.Mid.g(q), m, cs, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, Rn.alike(l, m, e, Rn.nodes.eq(l, m, lose.shapes(l, n)), Rn.kids.eq(l, m, lose.shapes(l, n)))),
        Tuple{(%Equal.sym(Re.Seen, Re.seen(m), more(Re.seen(l), n), lose.seen(l, n)) : Re.Table(_, L.Link.calls(m), Re.Held{h, r}, p, o);
          %Equal.sym(L.Dict(L.Call), L.Link.calls(m), L.Link.calls(l), Rn.calls.eq(l, m, e)) : Re.Table(more(Re.seen(l), n), _, Re.Held{h, r}, p, o); table.more(Re.seen(l), L.Link.calls(l), h, n, r, p, o, t)), Rn.fitted(l, m, e, g)}}

def lose.all(ns: L.Us(), +l: L.Link, +q: St.Mid, +h: I.Ranks(), +cs: L.Us(), -p: Nat, -o: Nat, f: St.Fine(l, held(q, Re.Held{h, ns}), cs, p, o)) -> Lost(l, L.Link.lose_all(ns, l), q, h, cs, p, o):
  match ns:
    case Nil{}:
      Tuple{f, Tuple{{==}, Rn.fewer.eq(l, l, {==})}}
    case Con{+n, +r}:
      lost.then(l, L.Link.lose(l, n), L.Link.lose_all(r, L.Link.lose(l, n)), q, h, cs, p, o, lose.hush(l, n), Rn.fewer.eq(l, L.Link.lose(l, n), lose.shapes(l, n)), lose.all(r, L.Link.lose(l, n), q, h, cs, p, o, lose.one(l, n, r, q, h, cs, p, o, f)))
