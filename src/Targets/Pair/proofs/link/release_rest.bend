# The counts after a node is buried, or a loss is counted
# =======================================================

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
import ./atoms.bend as At
import ./totals.bend as To
import ./rest.bend as Re
import ./rest_out.bend as Ro
import ./rest_steps.bend as Rs
import ./rest_use.bend as Us
import ./unused.bend as Un

# Buried
# ------

def dug(s: Re.Seen, +n: U32, y: L.Shape) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, h, i, v1, v2, v3, k}:
      Re.Seen{Tr.Tree.del(~L.Shape, a, n), b, c, d, List.append(&2, U32, L.Shape.kids(y), e), f, g, h, Con{n, i}, v1, v2, v3, k}

def bury.seen(l: L.Link, +n: U32, y: L.Shape) -> {Re.seen(L.Link.bury(Some{y}, l, n)) == dug(Re.seen(l), n, y) : Re.Seen}:
  match l y:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Shape{_, _, _}:
      {==}

def shape.dug(s: Re.Seen, +n: U32, -y: L.Shape, +j: U32) -> {Re.shape(dug(s, n, y), j) == Tb.pick(L.Shape, U32.is_eq(n, j), None{}, Re.shape(s, j)) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{+a, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tb.dict.del(~L.Shape, a, n, j)

def times.append(xs: L.Us(), +ys: L.Us(), +j: U32) -> {I.times(List.append(&2, U32, xs, ys), j) == Nat.add(I.times(xs, j), I.times(ys, j)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      Equal.trans(Nat, Nat.add(I.one_if(U32.is_eq(x, j)), I.times(List.append(&2, U32, rest, ys), j)), Nat.add(I.one_if(U32.is_eq(x, j)), Nat.add(I.times(rest, j), I.times(ys, j))), Nat.add(Nat.add(I.one_if(U32.is_eq(x, j)), I.times(rest, j)), I.times(ys, j)),
        Equal.cong(Nat, Nat, z => Nat.add(I.one_if(U32.is_eq(x, j)), z), I.times(List.append(&2, U32, rest, ys), j), Nat.add(I.times(rest, j), I.times(ys, j)), times.append(rest, ys, j)),
        Equal.sym(Nat, Nat.add(Nat.add(I.one_if(U32.is_eq(x, j)), I.times(rest, j)), I.times(ys, j)), Nat.add(I.one_if(U32.is_eq(x, j)), Nat.add(I.times(rest, j), I.times(ys, j))), K.add.assoc(I.one_if(U32.is_eq(x, j)), I.times(rest, j), I.times(ys, j))))

def move.kids(+a: Nat, +b: Nat, +c: Nat, +s: Nat, +s2: Nat, +y: Nat, +x: Nat, +e: Nat, +e2: Nat, hs: {s == Nat.add(y, s2) : Nat}, he: {e2 == Nat.add(y, e) : Nat}) ->
  {Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(s2, Nat.add(x, e2))))) == Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(s, Nat.add(x, e))))) : Nat}:
  Li.eq([a, b, c, s, s2, y, x, e, e2], [Li.Two{Li.E.a{Li.E.v{5n}, Li.E.v{4n}}, Li.E.v{3n}}, Li.Two{Li.E.v{8n}, Li.E.a{Li.E.v{5n}, Li.E.v{7n}}}],
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{6n}, Li.E.v{8n}}}}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{6n}, Li.E.v{7n}}}}}},
    Tuple{Equal.sym(Nat, s, Nat.add(y, s2), hs), Tuple{he, Unit{}}}, {==}, {==})

def others.dug(s: Re.Seen, +n: U32, +y: L.Shape, +x: Nat, +j: U32, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}) -> {Re.others(dug(s, n, y), x, j) == Re.others(s, x, j) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      move.kids(I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.del(~L.Shape, a, n), j),
        I.shape.uses(j, y), x, I.times(e, j), I.times(List.append(&2, U32, L.Shape.kids(y), e), j),
        (%hy : {I.sum(~L.Shape, ~I.shape.uses, a, j) == Nat.add(To.had(~L.Shape, ~I.shape.uses, _, j), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.del(~L.Shape, a, n), j)) : Nat}; To.del(~L.Shape, ~I.shape.uses, a, n, j)),
        times.append(L.Shape.kids(y), e, j))

def body.move(b: Bool, -t: L.Dict(L.Shape), +n: U32, +j: U32, -y: L.Shape, +f: Nat, +g: Nat, +h: Nat, +i: Nat, e: {U32.is_eq(n, j) == b : Bool}, hy: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}) ->
  {Nat.add(I.one_if(Tt.pick(b, False{}, L.Dict.has(~L.Shape, t, j))), Nat.add(f, Nat.add(g, Nat.add(h, Nat.add(I.one_if(b), i))))) == Nat.add(I.one_if(L.Dict.has(~L.Shape, t, j)), Nat.add(f, Nat.add(g, Nat.add(h, i)))) : Nat}:
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : {Nat.add(0n, Nat.add(f, Nat.add(g, Nat.add(h, Nat.add(1n, i))))) == Nat.add(I.one_if(L.Dict.has(~L.Shape, t, _)), Nat.add(f, Nat.add(g, Nat.add(h, i)))) : Nat}
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, t, n), Some{y}, hy) : {Nat.add(0n, Nat.add(f, Nat.add(g, Nat.add(h, Nat.add(1n, i))))) == Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, _)), Nat.add(f, Nat.add(g, Nat.add(h, i)))) : Nat}
      Li.eq([f, g, h, i], Nil{}, Li.E.a{Li.E.k{0n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.k{1n}, Li.E.v{3n}}}}}}, Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Unit{}, {==}, {==})
    case False{}:
      {==}

def bodies.dug(s: Re.Seen, +n: U32, +y: L.Shape, +j: U32, hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}) -> {Re.bodies(dug(s, n, y), j) == Re.bodies(s, j) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, +f, +g, +h, +i, _, _, _, _}:
      %Equal.sym(Bool, L.Dict.has(~L.Shape, Tr.Tree.del(~L.Shape, a, n), j), Tt.pick(U32.is_eq(n, j), False{}, L.Dict.has(~L.Shape, a, j)), At.has.del(~L.Shape, a, n, j)) :
        {Nat.add(I.one_if(_), Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(h, j), Nat.add(I.one_if(U32.is_eq(n, j)), I.times(i, j)))))) ==
          Nat.add(I.one_if(L.Dict.has(~L.Shape, a, j)), Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(h, j), I.times(i, j))))) : Nat}
      body.move(U32.is_eq(n, j), a, n, j, y, I.times(f, j), I.times(L.Body.name(g), j), I.times(h, j), I.times(i, j), {==}, hy)

def zero.at(y: L.Shape, -z: Maybe<&2, Nat>, -u: Nat, hu: {L.Shape.users(y) == 0n : Nat}, h: W.Node.is(Some{y}, z, u)) -> {u == 0n : Nat}:
  Equal.trans(Nat, u, L.Shape.users(y), 0n, Equal.sym(Nat, L.Shape.users(y), u, K.p2.fst({L.Shape.users(y) == u : Nat}, {z == Some{W.Shape.size(y)} : Maybe<&2, Nat>}, h)), hu)

def is.none(b: Bool, -s: Re.Seen, +n: U32, +y: L.Shape, +j: U32, -z: Maybe<&2, Nat>, -u: Nat, e: {U32.is_eq(n, j) == b : Bool}, hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, hu: {L.Shape.users(y) == 0n : Nat}, h: W.Node.is(Re.shape(s, j), z, u)) -> W.Node.is(Tb.pick(L.Shape, b, None{}, Re.shape(s, j)), z, u):
  match b:
    case True{}:
      zero.at(y, z, u, hu, (%hy : W.Node.is(_, z, u); %Equal.sym(U32, n, j, Q.eq.of(n, j, e)) : W.Node.is(Re.shape(s, _), z, u); h))
    case False{}:
      h

def node.dug(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +y: L.Shape, +j: U32, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, hu: {L.Shape.users(y) == 0n : Nat}, h0: Re.Node.of(s, x, h, j)) -> Re.Node.of(dug(s, n, y), x, h, j):
  match h0:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(dug(s, n, y), j), Tb.pick(L.Shape, U32.is_eq(n, j), None{}, Re.shape(s, j)), shape.dug(s, n, y, j)) :
            W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(dug(s, n, y), Re.owed(h, x, j), j));
          %Equal.sym(Nat, Re.others(dug(s, n, y), Re.owed(h, x, j), j), Re.others(s, Re.owed(h, x, j), j), others.dug(s, n, y, Re.owed(h, x, j), j, hy)) :
            W.Node.is(Tb.pick(L.Shape, U32.is_eq(n, j), None{}, Re.shape(s, j)), Tr.Tree.get(~Nat, Re.Held.h(h), j), _);
          is.none(U32.is_eq(n, j), s, n, y, j, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), {==}, hy, hu, a)),
        (%Equal.sym(Nat, Re.bodies(dug(s, n, y), j), Re.bodies(s, j), bodies.dug(s, n, y, j, hy)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}

# A loss is counted
# -----------------

def fewer(y: L.Shape) -> L.Shape:
  match y:
    case L.Shape{kids, size, users}:
      L.Shape{kids, size, Nat.sub(users, 1n)}

# r: what is still loose
def told(s: Re.Seen, n: U32, y: L.Shape, r: L.Us()) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, _, f, g, h, i, v1, v2, v3, k}:
      Re.Seen{Tr.Tree.add(~L.Shape, a, n, fewer(y)), b, c, d, r, f, g, h, i, v1, v2, v3, k}

def dropped(s: Re.Seen, r: L.Us()) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, _, f, g, h, i, v1, v2, v3, k}:
      Re.Seen{a, b, c, d, r, f, g, h, i, v1, v2, v3, k}

def loose(s: Re.Seen) -> L.Us():
  match s:
    case Re.Seen{_, _, _, _, e, _, _, _, _, _, _, _, _}:
      e

def one.out(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +x: Nat, +u: Nat, +e: Nat) -> {Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(d, Nat.add(x, Nat.add(u, e)))))) == Nat.add(u, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(d, Nat.add(x, e)))))) : Nat}:
  Li.eq([a, b, c, d, x, u, e], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}}},
    Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{6n}}}}}}}, Unit{}, {==}, {==})

def others.dropped(s: Re.Seen, +n: U32, +r: L.Us(), +x: Nat, +j: U32, hl: {loose(s) == Con{n, r} : L.Us()}) -> {Re.others(s, x, j) == Nat.add(I.one_if(U32.is_eq(n, j)), Re.others(dropped(s, r), x, j)) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      %Equal.sym(L.Us(), e, Con{n, r}, hl) :
        {Nat.add(I.sum(~U32, ~I.key.uses, b, j), Nat.add(I.sum(~U32, ~I.key.uses, c, j), Nat.add(I.sum(~U32, ~I.key.uses, d, j), Nat.add(I.sum(~L.Shape, ~I.shape.uses, a, j), Nat.add(x, I.times(_, j)))))) ==
          Nat.add(I.one_if(U32.is_eq(n, j)), Nat.add(I.sum(~U32, ~I.key.uses, b, j), Nat.add(I.sum(~U32, ~I.key.uses, c, j), Nat.add(I.sum(~U32, ~I.key.uses, d, j), Nat.add(I.sum(~L.Shape, ~I.shape.uses, a, j), Nat.add(x, I.times(r, j))))))) : Nat}
      one.out(I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), x, I.one_if(U32.is_eq(n, j)), I.times(r, j))

def uses.fewer(y: L.Shape, +k: U32) -> {I.shape.uses(k, fewer(y)) == I.shape.uses(k, y) : Nat}:
  match y:
    case L.Shape{_, _, _}:
      {==}

def sum.fewer(+a: L.Dict(L.Shape), +n: U32, +y: L.Shape, +k: U32, h: {Tr.Tree.get(~L.Shape, a, n) == Some{y} : Maybe<&2, L.Shape>}) ->
  {I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, fewer(y)), k) == I.sum(~L.Shape, ~I.shape.uses, a, k) : Nat}:
  Re.cancel(I.shape.uses(k, y), I.shape.uses(k, fewer(y)), I.sum(~L.Shape, ~I.shape.uses, a, k), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, fewer(y)), k), uses.fewer(y, k),
    (%h : {Nat.add(I.shape.uses(k, fewer(y)), I.sum(~L.Shape, ~I.shape.uses, a, k)) == Nat.add(To.had(~L.Shape, ~I.shape.uses, _, k), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, fewer(y)), k)) : Nat};
      To.add(~L.Shape, ~I.shape.uses, a, n, fewer(y), k)))

def others.told(s: Re.Seen, +n: U32, +y: L.Shape, +r: L.Us(), +x: Nat, +j: U32, hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}) -> {Re.others(told(s, n, y, r), x, j) == Re.others(dropped(s, r), x, j) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, _, _, _, _, _, _, _, _, _}:
      %Equal.sym(Nat, I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, fewer(y)), j), I.sum(~L.Shape, ~I.shape.uses, a, j), sum.fewer(a, n, y, j, hy)) :
        {Nat.add(I.sum(~U32, ~I.key.uses, b, j), Nat.add(I.sum(~U32, ~I.key.uses, c, j), Nat.add(I.sum(~U32, ~I.key.uses, d, j), Nat.add(_, Nat.add(x, I.times(r, j)))))) ==
          Nat.add(I.sum(~U32, ~I.key.uses, b, j), Nat.add(I.sum(~U32, ~I.key.uses, c, j), Nat.add(I.sum(~U32, ~I.key.uses, d, j), Nat.add(I.sum(~L.Shape, ~I.shape.uses, a, j), Nat.add(x, I.times(r, j)))))) : Nat}
      {==}

def shape.told(s: Re.Seen, +n: U32, +y: L.Shape, -r: L.Us(), +j: U32) -> {Re.shape(told(s, n, y, r), j) == Tb.pick(L.Shape, U32.is_eq(n, j), Some{fewer(y)}, Re.shape(s, j)) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{+a, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tb.dict.add(~L.Shape, a, n, fewer(y), j)

def some.if(b: Bool, -t: L.Dict(L.Shape), +n: U32, +j: U32, -y: L.Shape, -z: L.Shape, e: {U32.is_eq(n, j) == b : Bool}, hy: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}) ->
  {Maybe.is_some(&2, L.Shape, Tb.pick(L.Shape, b, Some{z}, Tr.Tree.get(~L.Shape, t, j))) == L.Dict.has(~L.Shape, t, j) : Bool}:
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : {True{} == L.Dict.has(~L.Shape, t, _) : Bool}
      %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, t, n), Some{y}, hy) : {True{} == Maybe.is_some(&2, L.Shape, _) : Bool}
      {==}
    case False{}:
      {==}

# a shape in the place of one is no new node
def some.add(+t: L.Dict(L.Shape), +n: U32, +j: U32, -y: L.Shape, +z: L.Shape, hy: {Tr.Tree.get(~L.Shape, t, n) == Some{y} : Maybe<&2, L.Shape>}) -> {L.Dict.has(~L.Shape, Tr.Tree.add(~L.Shape, t, n, z), j) == L.Dict.has(~L.Shape, t, j) : Bool}:
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, z), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{z}, Tr.Tree.get(~L.Shape, t, j)), Tb.dict.add(~L.Shape, t, n, z, j)) : {Maybe.is_some(&2, L.Shape, _) == L.Dict.has(~L.Shape, t, j) : Bool}
  some.if(U32.is_eq(n, j), t, n, j, y, z, {==}, hy)

def bodies.told(s: Re.Seen, +n: U32, +y: L.Shape, -r: L.Us(), +j: U32, hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}) -> {Re.bodies(told(s, n, y, r), j) == Re.bodies(s, j) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, f, g, h, i, _, _, _, _}:
      Equal.cong(Bool, Nat, b => Nat.add(I.one_if(b), Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(h, j), I.times(i, j))))),
        L.Dict.has(~L.Shape, Tr.Tree.add(~L.Shape, a, n, fewer(y)), j), L.Dict.has(~L.Shape, a, j), some.add(a, n, j, y, fewer(y), hy))

def less.one(u: Nat, -w: Nat, h: {u == 1n+w : Nat}) -> {Nat.sub(u, 1n) == w : Nat}:
  match u:
    case 0n:
      K.zero.succ({0n == w : Nat}, w, h)
    case 1n++v:
      Equal.trans(Nat, Nat.sub(v, 0n), v, w, K.sub.zero(v), K.succ.inj(v, w, h))

def is.fewer(y: L.Shape, -z: Maybe<&2, Nat>, -u: Nat, h: W.Node.is(Some{y}, z, 1n+u)) -> W.Node.is(Some{fewer(y)}, z, u):
  match y h:
    case L.Shape{_, _, users} Tuple{a, b}:
      Tuple{less.one(users, u, a), b}

def is.told(b: Bool, -s: Re.Seen, +n: U32, +y: L.Shape, +j: U32, -z: Maybe<&2, Nat>, -u: Nat, e: {U32.is_eq(n, j) == b : Bool}, hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, h: W.Node.is(Re.shape(s, j), z, Nat.add(I.one_if(b), u))) ->
  W.Node.is(Tb.pick(L.Shape, b, Some{fewer(y)}, Re.shape(s, j)), z, u):
  match b:
    case True{}:
      is.fewer(y, z, u, (%hy : W.Node.is(_, z, 1n+u); %Equal.sym(U32, n, j, Q.eq.of(n, j, e)) : W.Node.is(Re.shape(s, _), z, 1n+u); h))
    case False{}:
      h

def node.told(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +y: L.Shape, +r: L.Us(), +j: U32, +hl: {loose(s) == Con{n, r} : L.Us()}, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, h0: Re.Node.of(s, x, h, j)) -> Re.Node.of(told(s, n, y, r), x, h, j):
  match h0:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(told(s, n, y, r), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{fewer(y)}, Re.shape(s, j)), shape.told(s, n, y, r, j)) :
            W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(told(s, n, y, r), Re.owed(h, x, j), j));
          %Equal.sym(Nat, Re.others(told(s, n, y, r), Re.owed(h, x, j), j), Re.others(dropped(s, r), Re.owed(h, x, j), j), others.told(s, n, y, r, Re.owed(h, x, j), j, hy)) :
            W.Node.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{fewer(y)}, Re.shape(s, j)), Tr.Tree.get(~Nat, Re.Held.h(h), j), _);
          is.told(U32.is_eq(n, j), s, n, y, j, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(dropped(s, r), Re.owed(h, x, j), j), {==}, hy,
            (%others.dropped(s, n, r, Re.owed(h, x, j), j, hl) : W.Node.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), _); a))),
        (%Equal.sym(Nat, Re.bodies(told(s, n, y, r), j), Re.bodies(s, j), bodies.told(s, n, y, r, j, hy)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}
