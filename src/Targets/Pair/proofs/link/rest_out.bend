# The rest of the invariant after a call is taken out
# ===================================================
#
# Its number is free again, and its node and that of its answer are lost once.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./tables.bend as Tb
import ./edits.bend as Ed
import ./rest.bend as Re

def lost(w: Re.Weight, ns: L.Us()) -> L.Us():
  match w:
    case Re.Weight{n, Some{v}}:
      Con{v, Con{n, ns}}
    case Re.Weight{n, None{}}:
      Con{n, ns}

def after(s: Re.Seen, c: U32, w: Re.Weight) -> Re.Seen:
  match s:
    case Re.Seen{a, b, d, e, loose, f, g, h, i, v1, v2, v3, n}:
      Re.Seen{a, b, d, e, lost(w, loose), f, g, h, i, v1, v2, v3, L.Supply.give(n, c)}

def out.seen(l: L.Link, +c: U32, x: L.Call) -> {Re.seen(L.Link.tidy.if(True{}, l, c, x)) == after(Re.seen(l), c, Re.weight(x)) : Re.Seen}:
  match l x:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Call{_, _, _, _, _, _, _, L.Answer.value{_}, _, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Call{_, _, _, _, _, _, _, L.Answer.none{}, _, _}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Call{_, _, _, _, _, _, _, L.Answer.local{}, _, _}:
      {==}

# what the call used is lost now, so the sum is the same
def times.lost(w: Re.Weight, +ns: L.Us(), +n: U32) -> {I.times(lost(w, ns), n) == Nat.add(Re.Weight.uses(w, n), I.times(ns, n)) : Nat}:
  match w:
    case Re.Weight{+k, Some{+v}}:
      Li.eq([I.one_if(U32.is_eq(v, n)), I.one_if(U32.is_eq(k, n)), I.times(ns, n)], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.v{2n}}, Unit{}, {==}, {==})
    case Re.Weight{+k, None{}}:
      Li.eq([I.one_if(U32.is_eq(k, n)), I.times(ns, n)], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.v{1n}}, Unit{}, {==}, {==})

def others.move(+a: Nat, +b: Nat, +d: Nat, +e: Nat, +u: Nat, +y: Nat, +z: Nat) ->
  {Nat.add(a, Nat.add(b, Nat.add(d, Nat.add(e, Nat.add(y, Nat.add(u, z)))))) == Nat.add(a, Nat.add(b, Nat.add(d, Nat.add(e, Nat.add(Nat.add(u, y), z))))) : Nat}:
  Li.eq([a, b, d, e, u, y, z], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{4n}, Li.E.v{6n}}}}}}},
    Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.a{Li.E.v{4n}, Li.E.v{5n}}, Li.E.v{6n}}}}}}, Unit{}, {==}, {==})

def others.lost(s: Re.Seen, +c: U32, +w: Re.Weight, +y: Nat, +n: U32) -> {Re.others(after(s, c, w), y, n) == Re.others(s, Nat.add(Re.Weight.uses(w, n), y), n) : Nat}:
  match s:
    case Re.Seen{+a, +b, +d, +e, +ns, _, _, _, _, _, _, _, _}:
      %Equal.sym(Nat, I.times(lost(w, ns), n), Nat.add(Re.Weight.uses(w, n), I.times(ns, n)), times.lost(w, ns, n)) :
        {Nat.add(I.sum(~U32, ~I.key.uses, b, n), Nat.add(I.sum(~U32, ~I.key.uses, d, n), Nat.add(I.sum(~U32, ~I.key.uses, e, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, a, n), Nat.add(y, _))))) ==
          Nat.add(I.sum(~U32, ~I.key.uses, b, n), Nat.add(I.sum(~U32, ~I.key.uses, d, n), Nat.add(I.sum(~U32, ~I.key.uses, e, n), Nat.add(I.sum(~L.Shape, ~I.shape.uses, a, n), Nat.add(Nat.add(Re.Weight.uses(w, n), y), I.times(ns, n)))))) : Nat}
      others.move(I.sum(~U32, ~I.key.uses, b, n), I.sum(~U32, ~I.key.uses, d, n), I.sum(~U32, ~I.key.uses, e, n), I.sum(~L.Shape, ~I.shape.uses, a, n), Re.Weight.uses(w, n), y, I.times(ns, n))

def shape.after(s: Re.Seen, -c: U32, -w: Re.Weight, +n: U32) -> {Re.shape(after(s, c, w), n) == Re.shape(s, n) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def bodies.after(s: Re.Seen, -c: U32, -w: Re.Weight, +n: U32) -> {Re.bodies(after(s, c, w), n) == Re.bodies(s, n) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def node.after(+s: Re.Seen, +c: U32, +w: Re.Weight, +y: Nat, -x: Nat, +h: Re.Held, +n: U32, e: {x == Nat.add(Re.Weight.uses(w, n), y) : Nat}, h0: Re.Node.of(s, x, h, n)) -> Re.Node.of(after(s, c, w), y, h, n):
  %Equal.sym(Maybe<&2, L.Shape>, Re.shape(after(s, c, w), n), Re.shape(s, n), shape.after(s, c, w, n)) : K.P2(W.Node.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(after(s, c, w), Re.owed(h, y, n), n)), {Re.bodies(after(s, c, w), n) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)) : Nat})
  %Equal.sym(Nat, Re.bodies(after(s, c, w), n), Re.bodies(s, n), bodies.after(s, c, w, n)) : K.P2(W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(after(s, c, w), Re.owed(h, y, n), n)), {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)) : Nat})
  %Equal.sym(Nat, Re.others(after(s, c, w), Re.owed(h, y, n), n), Re.others(s, Nat.add(Re.Weight.uses(w, n), Re.owed(h, y, n)), n), others.lost(s, c, w, Re.owed(h, y, n), n)) : K.P2(W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), _), {Re.bodies(s, n) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)) : Nat})
  %Equal.sym(Nat, Nat.add(Re.Weight.uses(w, n), Re.owed(h, y, n)), Re.owed(h, Nat.add(Re.Weight.uses(w, n), y), n), K.add.swap(I.times(Re.Held.v(h), n), Re.Weight.uses(w, n), y)) : K.P2(W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(s, _, n)), {Re.bodies(s, n) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)) : Nat})
  %e : K.P2(W.Node.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(s, Re.owed(h, _, n), n)), {Re.bodies(s, n) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)) : Nat})
  h0

# The table
# ---------

type Out is Data:
  Out{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held, c: U32, x: L.Call}

def Out.fits.know(q: Out) -> Data:
  match q:
    case Out{_, t, _, _, _}:
      Ev.Every(k => W.Fits.call(Tr.Tree.get(~L.Call, t, k)))

def Out.fits.goal(q: Out, k: U32) -> Data:
  match q:
    case Out{_, t, _, c, _}:
      W.Fits.call(Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, t, c), k))

def Out.fits.each(+q: Out, +hs: Out.fits.know(q), +k: U32) -> Out.fits.goal(q, k):
  match q:
    case Out{_, +t, _, +c, _}:
      %Equal.sym(Maybe<&2, L.Call>, Tr.Tree.get(~L.Call, Tr.Tree.del(~L.Call, t, c), k), Tb.pick(L.Call, U32.is_eq(c, k), None{}, Tr.Tree.get(~L.Call, t, k)), Tb.dict.del(~L.Call, t, c, k)) : W.Fits.call(_)
      Re.fits.pick(U32.is_eq(c, k), None{}, Tr.Tree.get(~L.Call, t, k), Unit{}, Ev.out(j => W.Fits.call(Tr.Tree.get(~L.Call, t, j)), hs, k))

def Out.node.know(q: Out) -> Data:
  match q:
    case Out{+s, +t, +h, c, +x}:
      K.P2(Ev.Every(n => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, n), h, n)), {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>})

def Out.node.goal(q: Out, +n: U32) -> Data:
  match q:
    case Out{+s, +t, +h, +c, +x}:
      Re.Node.of(after(s, c, Re.weight(x)), I.sum(~L.Call, ~I.call.uses, Tr.Tree.del(~L.Call, t, c), n), h, n)

def uses.del(+t: L.Dict(L.Call), +c: U32, +x: L.Call, +n: U32, hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>}) ->
  {I.sum(~L.Call, ~I.call.uses, t, n) == Nat.add(Re.Weight.uses(Re.weight(x), n), I.sum(~L.Call, ~I.call.uses, Tr.Tree.del(~L.Call, t, c), n)) : Nat}:
  %Re.weight.uses(x, n) : {I.sum(~L.Call, ~I.call.uses, t, n) == Nat.add(_, I.sum(~L.Call, ~I.call.uses, Tr.Tree.del(~L.Call, t, c), n)) : Nat}
  Re.sum.del(~I.call.uses, t, c, x, n, hx)

def Out.node.each(+q: Out, +hs: Out.node.know(q), +n: U32) -> Out.node.goal(q, n):
  match q hs:
    case Out{+s, +t, +h, +c, +x} Tuple{+old, +hx}:
      node.after(s, c, Re.weight(x), I.sum(~L.Call, ~I.call.uses, Tr.Tree.del(~L.Call, t, c), n), I.sum(~L.Call, ~I.call.uses, t, n), h, n, uses.del(t, c, x, n, hx),
        Ev.out(j => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j), old, n))

def names.give(n: L.Supply, +c: U32, +a: Nat, +b: Nat, e: {a == 1n+b : Nat}, h: W.Names.is(n, a)) -> W.Names.is(L.Supply.give(n, c), b):
  match n:
    case L.Supply{+top, +ns}:
      Li.eq([a, b, List.length(&2, U32, ns), U32.to_nat(top)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{1n}}, Li.E.v{0n}}],
        Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.k{1n}, Li.E.v{2n}}}, Li.E.v{3n}, Tuple{h, Tuple{Equal.sym(Nat, a, 1n+b, e), Unit{}}}, {==}, {==})

# a call that is not open is a part of nothing
def closed.part(x: L.Call, h: {L.Call.is_open(x) == False{} : Bool}) -> {W.call.is_part(0, x) == 0n : Nat}:
  %Equal.sym(Bool, L.Call.is_open(x), False{}, h) : {I.one_if(_ && Maybe.is_some(&2, U32, L.Call.under(x))) == 0n : Nat}
  {==}

def count.out(+p: Nat, +q: Nat, +p2: Nat, +q2: Nat, +px: Nat, +qx: Nat, +s: Nat, +o: Nat, a: {p == Nat.add(px, p2) : Nat}, b: {q == Nat.add(qx, q2) : Nat}, z: {qx == 0n : Nat}, h: Li.Le(Nat.add(p, s), Nat.add(q, o))) -> Li.Le(Nat.add(p2, s), Nat.add(q2, o)):
  Li.le([p, q, p2, q2, px, qx, s, o],
    [Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{2n}}, Li.E.v{0n}}, Li.Two{Li.E.v{1n}, Li.E.a{Li.E.v{5n}, Li.E.v{3n}}}, Li.Two{Li.E.v{5n}, Li.E.k{0n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{6n}}, Li.E.a{Li.E.v{1n}, Li.E.v{7n}}}],
    Li.E.a{Li.E.v{2n}, Li.E.v{6n}}, Li.E.a{Li.E.v{3n}, Li.E.v{7n}},
    Tuple{Re.le.eq(Nat.add(px, p2), p, Equal.sym(Nat, p, Nat.add(px, p2), a)), Tuple{Re.le.eq(q, Nat.add(qx, q2), b), Tuple{Re.le.eq(qx, 0n, z), Tuple{h, Unit{}}}}}, {==})

def spare.after(s: Re.Seen, -c: U32, -w: Re.Weight) -> {Re.spare(after(s, c, w)) == L.Supply.give(Re.spare(s), c) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def views.after(s: Re.Seen, -c: U32, -w: Re.Weight, h: Re.Views(s)) -> Re.Views(after(s, c, w)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def table.out(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, +c: U32, +x: L.Call, +p: Nat, +o: Nat, +hx: {Tr.Tree.get(~L.Call, t, c) == Some{x} : Maybe<&2, L.Call>}, no: {L.Call.is_open(x) == False{} : Bool},
  hs: Re.Table(s, t, h, p, o)) -> Re.Table(after(s, c, Re.weight(x)), Tr.Tree.del(~L.Call, t, c), h, p, o):
  match hs:
    case Tuple{+h1, Tuple{+h2, Tuple{Tuple{ha, hb}, Tuple{h4, h5}}}}:
      Tuple{Ev.in(~Out, ~Out.fits.know, ~Out.fits.goal, ~Out.fits.each, Out{s, t, h, c, x}, h1),
        Tuple{Ev.in(~Out, ~Out.node.know, ~Out.node.goal, ~Out.node.each, Out{s, t, h, c, x}, Tuple{h2, hx}),
          Tuple{(%Equal.sym(L.Supply, Re.spare(after(s, c, Re.weight(x))), L.Supply.give(Re.spare(s), c), spare.after(s, c, Re.weight(x))) : Re.Count(_, Tr.Tree.del(~L.Call, t, c), p, o);
              Tuple{names.give(Re.spare(s), c, Re.all(t), Re.all(Tr.Tree.del(~L.Call, t, c)), Re.sum.del(~W.one(~L.Call), t, c, x, 0, hx), ha),
                count.out(Re.parts(t), Re.parted(t), Re.parts(Tr.Tree.del(~L.Call, t, c)), Re.parted(Tr.Tree.del(~L.Call, t, c)), W.call.parts(0, x), W.call.is_part(0, x), p, o,
                  Re.sum.del(~W.call.parts, t, c, x, 0, hx), Re.sum.del(~W.call.is_part, t, c, x, 0, hx), closed.part(x, no), hb)}),
            Tuple{(%Equal.sym(L.Supply, Re.spare(after(s, c, Re.weight(x))), L.Supply.give(Re.spare(s), c), spare.after(s, c, Re.weight(x))) : Su.Free(~L.Call, _, Tr.Tree.del(~L.Call, t, c));
                Su.give(~L.Call, Re.spare(s), c, t, h4, Re.has.some(L.Call, Tr.Tree.get(~L.Call, t, c), x, hx))),
              views.after(s, c, Re.weight(x), h5)}}}}

# the same for the link
def Link.table(+l: L.Link, +h: Re.Held, -p: Nat, -o: Nat) -> Data:
  Re.Table(Re.seen(l), L.Link.calls(l), h, p, o)

def out.rest(+l: L.Link, +h: Re.Held, +c: U32, +x: L.Call, +p: Nat, +o: Nat, +hx: {I.call(l, c) == Some{x} : Maybe<&2, L.Call>}, no: {L.Call.is_open(x) == False{} : Bool}, hs: Link.table(l, h, p, o)) ->
  Link.table(L.Link.tidy.if(True{}, l, c, x), h, p, o):
  %Equal.sym(Re.Seen, Re.seen(L.Link.tidy.if(True{}, l, c, x)), after(Re.seen(l), c, Re.weight(x)), out.seen(l, c, x)) : Re.Table(_, L.Link.calls(L.Link.tidy.if(True{}, l, c, x)), h, p, o)
  %Equal.sym(L.Dict(L.Call), L.Link.calls(L.Link.tidy.if(True{}, l, c, x)), Tr.Tree.del(~L.Call, L.Link.calls(l), c), Ed.out.calls(l, c, x)) : Re.Table(after(Re.seen(l), c, Re.weight(x)), _, h, p, o)
  table.out(Re.seen(l), L.Link.calls(l), h, c, x, p, o, hx, no, hs)
