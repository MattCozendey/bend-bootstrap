# The users of the nodes while a block comes
# ==========================================
#
# Written by mkowing.py. A block uses its children, and its key uses it. The link counts these users one by one, so for a while a node has users that are not counted yet (cs), or one that was counted and is gone (vs).

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/lin.bend as Li
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./atoms.bend as At
import ./tables.bend as Tb
import ./rest.bend as Re
import ./lose.bend as Los
import ./release.bend as Rl2
import ./rest_use.bend as Us
import ./totals.bend as To2
def So(b: Bool) -> Data:
  {b == True{} : Bool}

def Own.is(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, -u: Nat, -c: Nat, -v: Nat) -> Data:
  match m:
    case Some{+y}:
      K.P2({Nat.add(L.Shape.users(y), c) == Nat.add(u, v) : Nat}, {z == Some{W.Shape.size(y)} : Maybe<&2, Nat>})
    case None{}:
      {c == Nat.add(u, v) : Nat}

def Own(-s: Re.Seen, -x: Nat, +h: Re.Held, +cs: L.Us(), +vs: L.Us(), +j: U32) -> Data:
  K.P2(Own.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), I.times(cs, j), I.times(vs, j)), {Re.bodies(s, j) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat})

# Nothing is open
# ---------------

def none.of(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, +u: Nat, h: W.Node.is(m, z, u)) -> Own.is(m, z, u, 0n, 0n):
  match m h:
    case Some{+y} Tuple{a, b}:
      Tuple{Li.eq([L.Shape.users(y), u], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}, Tuple{a, Unit{}}, {==}, {==}), b}
    case None{} a:
      Li.eq([u], [Li.Two{Li.E.k{0n}, Li.E.v{0n}}], Li.E.k{0n}, Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Tuple{Equal.sym(Nat, u, 0n, a), Unit{}}, {==}, {==})

def none.to(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, +u: Nat, h: Own.is(m, z, u, 0n, 0n)) -> W.Node.is(m, z, u):
  match m h:
    case Some{+y} Tuple{a, b}:
      Tuple{Li.eq([L.Shape.users(y), u], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}], Li.E.v{0n}, Li.E.v{1n}, Tuple{a, Unit{}}, {==}, {==}), b}
    case None{} a:
      Li.eq([u], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.k{0n}}], Li.E.v{0n}, Li.E.k{0n}, Tuple{Equal.sym(Nat, 0n, Nat.add(u, 0n), a), Unit{}}, {==}, {==})

def open(+s: Re.Seen, +x: Nat, +h: Re.Held, +j: U32, o: Re.Node.of(s, x, h, j)) -> Own(s, x, h, Nil{}, Nil{}, j):
  match o:
    case Tuple{a, b}:
      Tuple{none.of(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), a), b}

def shut(+s: Re.Seen, +x: Nat, +h: Re.Held, +j: U32, o: Own(s, x, h, Nil{}, Nil{}, j)) -> Re.Node.of(s, x, h, j):
  match o:
    case Tuple{a, b}:
      Tuple{none.to(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), a), b}

# A new node
# ----------

# n: its number, ks: its children
def grown(s: Re.Seen, +n: U32, y: L.Shape) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, i, k, v1, v2, v3, m}:
      Re.Seen{Tr.Tree.add(~L.Shape, a, n, y), b, c, d, e, f, g, i, k, v1, v2, v3, m}

def grown.shape(s: Re.Seen, +n: U32, +y: L.Shape, +j: U32) -> {Re.shape(grown(s, n, y), j) == Tb.pick(L.Shape, U32.is_eq(n, j), Some{y}, Re.shape(s, j)) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{+a, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tb.dict.add(~L.Shape, a, n, y, j)

def grown.sum(+a: L.Dict(L.Shape), +n: U32, +ks: L.Us(), +size: Nat, +j: U32, hn: {Tr.Tree.get(~L.Shape, a, n) == None{} : Maybe<&2, L.Shape>}) -> {Nat.add(I.times(ks, j), I.sum(~L.Shape, ~I.shape.uses, a, j)) == I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, L.Shape{ks, size, 0n}), j) : Nat}:
  %hn : {Nat.add(I.times(ks, j), I.sum(~L.Shape, ~I.shape.uses, a, j)) == Nat.add(To2.had(~L.Shape, ~I.shape.uses, _, j), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, L.Shape{ks, size, 0n}), j)) : Nat}
  To2.add(~L.Shape, ~I.shape.uses, a, n, L.Shape{ks, size, 0n}, j)

def grown.others(s: Re.Seen, +n: U32, +ks: L.Us(), +size: Nat, +x: Nat, +j: U32, hn: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}) -> {Re.others(grown(s, n, L.Shape{ks, size, 0n}), x, j) == Nat.add(I.times(ks, j), Re.others(s, x, j)) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      Li.eq([I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, L.Shape{ks, size, 0n}), j), I.times(ks, j), I.sum(~L.Shape, ~I.shape.uses, a, j), I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), x, I.times(e, j)], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}], Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{6n}, Li.E.v{7n}}}}}}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{6n}, Li.E.v{7n}}}}}}}, Tuple{Equal.sym(Nat, Nat.add(I.times(ks, j), I.sum(~L.Shape, ~I.shape.uses, a, j)), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, L.Shape{ks, size, 0n}), j), grown.sum(a, n, ks, size, j, hn)), Unit{}}, {==}, {==})

def one.pick(b: Bool, +o: Bool, +r: Nat, e: So(Tt.so(b, Bool.not(o)))) -> {Nat.add(I.one_if(Tt.pick(b, True{}, o)), r) == Nat.add(I.one_if(b), Nat.add(I.one_if(o), r)) : Nat}:
  match b o:
    case True{} True{}:
      K.ff({Nat.add(1n, r) == Nat.add(1n, Nat.add(1n, r)) : Nat}, e)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def one.if(b: Bool, +o: Bool, e: So(Tt.so(b, Bool.not(o)))) -> {I.one_if(Tt.pick(b, True{}, o)) == Nat.add(I.one_if(b), I.one_if(o)) : Nat}:
  match b o:
    case True{} True{}:
      K.ff({1n == 2n : Nat}, e)
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def has.add(~A: Data, +t: L.Dict(A), +n: U32, +y: A, +j: U32) -> {L.Dict.has(~A, Tr.Tree.add(~A, t, n, y), j) == Tt.pick(U32.is_eq(n, j), True{}, L.Dict.has(~A, t, j)) : Bool}:
  %Equal.sym(Maybe<&2, A>, Tr.Tree.get(~A, Tr.Tree.add(~A, t, n, y), j), Tb.pick(A, U32.is_eq(n, j), Some{y}, Tr.Tree.get(~A, t, j)), Tb.dict.add(~A, t, n, y, j)) : {Maybe.is_some(&2, A, _) == Tt.pick(U32.is_eq(n, j), True{}, L.Dict.has(~A, t, j)) : Bool}
  At.has.pick(A, U32.is_eq(n, j), Some{y}, Tr.Tree.get(~A, t, j), True{}, {==})

def no.when(b: Bool, -A: Data, +n: U32, +j: U32, -f: U32 -> Maybe<&2, A>, e: {U32.is_eq(n, j) == b : Bool}, h: {f(n) == None{} : Maybe<&2, A>}) -> So(Tt.so(b, Bool.not(Maybe.is_some(&2, A, f(j))))):
  match b:
    case True{}:
      %Q.eq.of(n, j, e) : So(Bool.not(Maybe.is_some(&2, A, f(_))))
      %Equal.sym(Maybe<&2, A>, f(n), None{}, h) : So(Bool.not(Maybe.is_some(&2, A, _)))
      {==}
    case False{}:
      {==}

def grown.bodies(s: Re.Seen, +n: U32, +y: L.Shape, +j: U32, hn: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}) -> {Re.bodies(grown(s, n, y), j) == Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(s, j)) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, +f, +g, +i, +k, _, _, _, _}:
      %Equal.sym(Bool, L.Dict.has(~L.Shape, Tr.Tree.add(~L.Shape, a, n, y), j), Tt.pick(U32.is_eq(n, j), True{}, L.Dict.has(~L.Shape, a, j)), has.add(~L.Shape, a, n, y, j)) :
        {Nat.add(I.one_if(_), Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(i, j), I.times(k, j))))) == Nat.add(I.one_if(U32.is_eq(n, j)), Nat.add(I.one_if(L.Dict.has(~L.Shape, a, j)), Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(i, j), I.times(k, j)))))) : Nat}
      one.pick(U32.is_eq(n, j), L.Dict.has(~L.Shape, a, j), Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(i, j), I.times(k, j)))), no.when(U32.is_eq(n, j), L.Shape, n, j, z => Tr.Tree.get(~L.Shape, a, z), {==}, hn))

def new.zero(+u: Nat, +t: Nat, h: {u == 0n : Nat}) -> {Nat.add(0n, t) == Nat.add(Nat.add(t, u), 0n) : Nat}:
  Li.eq([u, t], [Li.Two{Li.E.k{0n}, Li.E.v{0n}}], Li.E.a{Li.E.k{0n}, Li.E.v{1n}}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{0n}}, Tuple{Equal.sym(Nat, u, 0n, h), Unit{}}, {==}, {==})

def more.is(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, +u: Nat, +t: Nat, h: W.Node.is(m, z, u)) -> Own.is(m, z, Nat.add(t, u), t, 0n):
  match m h:
    case Some{+y} Tuple{a, b}:
      Tuple{Li.eq([L.Shape.users(y), u, t], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}], Li.E.a{Li.E.v{0n}, Li.E.v{2n}}, Li.E.a{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.k{0n}}, Tuple{a, Unit{}}, {==}, {==}), b}
    case None{} a:
      Li.eq([u, t], [Li.Two{Li.E.k{0n}, Li.E.v{0n}}], Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.v{1n}, Li.E.v{0n}}, Li.E.k{0n}}, Tuple{Equal.sym(Nat, u, 0n, a), Unit{}}, {==}, {==})

def grown.is(b: Bool, +s: Re.Seen, +n: U32, +ks: L.Us(), +size: Nat, +j: U32, -z: Maybe<&2, Nat>, +u: Nat, +t: Nat, e: {U32.is_eq(n, j) == b : Bool}, +hn: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, h: W.Node.is(Re.shape(s, j), z, u)) ->
  Own.is(Tb.pick(L.Shape, b, Some{L.Shape{ks, size, 0n}}, Re.shape(s, j)), Tb.pick(Nat, b, Some{size}, z), Nat.add(t, u), t, 0n):
  match b:
    case True{}:
      Tuple{new.zero(u, t, (%hn : W.Node.is(_, z, u); %Equal.sym(U32, n, j, Q.eq.of(n, j, e)) : W.Node.is(Re.shape(s, _), z, u); h)), {==}}
    case False{}:
      more.is(Re.shape(s, j), z, u, t, h)

# h2: the sizes with the new one
def node.grown(+s: Re.Seen, +x: Nat, +h: I.Ranks(), +v: L.Us(), +n: U32, +ks: L.Us(), +size: Nat, +j: U32, +hn: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, o: Re.Node.of(s, x, Re.Held{h, v}, j)) ->
  Own(grown(s, n, L.Shape{ks, size, 0n}), x, Re.Held{Tr.Tree.add(~Nat, h, n, size), v}, ks, Nil{}, j):
  match o:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(grown(s, n, L.Shape{ks, size, 0n}), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{L.Shape{ks, size, 0n}}, Re.shape(s, j)), grown.shape(s, n, L.Shape{ks, size, 0n}, j)) :
            Own.is(_, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, size), j), Re.others(grown(s, n, L.Shape{ks, size, 0n}), Nat.add(I.times(v, j), x), j), I.times(ks, j), 0n);
          %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, size), j), Tb.pick(Nat, U32.is_eq(n, j), Some{size}, Tr.Tree.get(~Nat, h, j)), Tb.dict.add(~Nat, h, n, size, j)) :
            Own.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{L.Shape{ks, size, 0n}}, Re.shape(s, j)), _, Re.others(grown(s, n, L.Shape{ks, size, 0n}), Nat.add(I.times(v, j), x), j), I.times(ks, j), 0n);
          %Equal.sym(Nat, Re.others(grown(s, n, L.Shape{ks, size, 0n}), Nat.add(I.times(v, j), x), j), Nat.add(I.times(ks, j), Re.others(s, Nat.add(I.times(v, j), x), j)), grown.others(s, n, ks, size, Nat.add(I.times(v, j), x), j, hn)) :
            Own.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{L.Shape{ks, size, 0n}}, Re.shape(s, j)), Tb.pick(Nat, U32.is_eq(n, j), Some{size}, Tr.Tree.get(~Nat, h, j)), _, I.times(ks, j), 0n);
          grown.is(U32.is_eq(n, j), s, n, ks, size, j, Tr.Tree.get(~Nat, h, j), Re.others(s, Nat.add(I.times(v, j), x), j), I.times(ks, j), {==}, hn, a)),
        (%Equal.sym(Nat, Re.bodies(grown(s, n, L.Shape{ks, size, 0n}), j), Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(s, j)), grown.bodies(s, n, L.Shape{ks, size, 0n}, j, hn)) : {_ == I.one_if(L.Dict.has(~Nat, Tr.Tree.add(~Nat, h, n, size), j)) : Nat};
          %Equal.sym(Bool, L.Dict.has(~Nat, Tr.Tree.add(~Nat, h, n, size), j), Tt.pick(U32.is_eq(n, j), True{}, L.Dict.has(~Nat, h, j)), has.add(~Nat, h, n, size, j)) : {Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(s, j)) == I.one_if(_) : Nat};
          %Equal.sym(Nat, Re.bodies(s, j), I.one_if(L.Dict.has(~Nat, h, j)), b) : {Nat.add(I.one_if(U32.is_eq(n, j)), _) == I.one_if(Tt.pick(U32.is_eq(n, j), True{}, L.Dict.has(~Nat, h, j))) : Nat};
          Equal.sym(Nat, I.one_if(Tt.pick(U32.is_eq(n, j), True{}, L.Dict.has(~Nat, h, j))), Nat.add(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~Nat, h, j))), one.if(U32.is_eq(n, j), L.Dict.has(~Nat, h, j), no.when(U32.is_eq(n, j), Nat, n, j, z => Tr.Tree.get(~Nat, h, z), {==}, hh))))}

# A number that is no body is no node
def body.no(m: Maybe<&2, L.Shape>, +r: Nat, h: {Nat.add(I.one_if(Maybe.is_some(&2, L.Shape, m)), r) == 0n : Nat}) -> {m == None{} : Maybe<&2, L.Shape>}:
  match m:
    case Some{+y}:
      Rl2.succ.zero({Some{y} == None{} : Maybe<&2, L.Shape>}, r, h)
    case None{}:
      {==}

def fresh.at(s: Re.Seen, +n: U32, h: {Re.bodies(s, n) == 0n : Nat}) -> {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{+a, _, _, _, _, +f, +g, +i, +k, _, _, _, _}:
      body.no(Tr.Tree.get(~L.Shape, a, n), Nat.add(I.times(f, n), Nat.add(I.times(L.Body.name(g), n), Nat.add(I.times(i, n), I.times(k, n)))), h)

def fresh(+s: Re.Seen, -x: Nat, +h: Re.Held, +n: U32, hh: {Tr.Tree.get(~Nat, Re.Held.h(h), n) == None{} : Maybe<&2, Nat>}, o: Re.Node.of(s, x, h, n)) -> {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}:
  match o:
    case Tuple{_, b}:
      fresh.at(s, n, (%hh : {Re.bodies(s, n) == I.one_if(Maybe.is_some(&2, Nat, _)) : Nat}; b))

# A key
# -----

def olds(m: Maybe<&2, U32>) -> L.Us():
  match m:
    case Some{o}:
      [o]
    case None{}:
      Nil{}

def olds.had(m: Maybe<&2, U32>, +j: U32) -> {To2.had(~U32, ~I.key.uses, m, j) == I.times(olds(m), j) : Nat}:
  match m:
    case Some{+o}:
      Equal.sym(Nat, Nat.add(I.one_if(U32.is_eq(o, j)), 0n), I.one_if(U32.is_eq(o, j)), K.add.zero(I.one_if(U32.is_eq(o, j))))
    case None{}:
      {==}

def key.sum(+t: L.Dict(U32), +k: U32, +n: U32, +j: U32) -> {Nat.add(I.one_if(U32.is_eq(n, j)), I.sum(~U32, ~I.key.uses, t, j)) == Nat.add(I.times(olds(Tr.Tree.get(~U32, t, k)), j), I.sum(~U32, ~I.key.uses, Tr.Tree.add(~U32, t, k, n), j)) : Nat}:
  %olds.had(Tr.Tree.get(~U32, t, k), j) : {Nat.add(I.one_if(U32.is_eq(n, j)), I.sum(~U32, ~I.key.uses, t, j)) == Nat.add(_, I.sum(~U32, ~I.key.uses, Tr.Tree.add(~U32, t, k, n), j)) : Nat}
  To2.add(~U32, ~I.key.uses, t, k, n, j)

def unkey.sum(+t: L.Dict(U32), +k: U32, +j: U32) -> {I.sum(~U32, ~I.key.uses, t, j) == Nat.add(I.times(olds(Tr.Tree.get(~U32, t, k)), j), I.sum(~U32, ~I.key.uses, Tr.Tree.del(~U32, t, k), j)) : Nat}:
  %olds.had(Tr.Tree.get(~U32, t, k), j) : {I.sum(~U32, ~I.key.uses, t, j) == Nat.add(_, I.sum(~U32, ~I.key.uses, Tr.Tree.del(~U32, t, k), j)) : Nat}
  To2.del(~U32, ~I.key.uses, t, k, j)

def keys(s: Re.Seen, w: L.Who) -> L.Dict(U32):
  match s w:
    case Re.Seen{_, b, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      b
    case Re.Seen{_, _, b, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      b
    case Re.Seen{_, _, _, b, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      b

def keyed(s: Re.Seen, w: L.Who, t: L.Dict(U32)) -> Re.Seen:
  match s w:
    case Re.Seen{a, _, c, d, e, f, g, i, k, v1, v2, v3, m} L.Who.one{}:
      Re.Seen{a, t, c, d, e, f, g, i, k, v1, v2, v3, m}
    case Re.Seen{a, b, _, d, e, f, g, i, k, v1, v2, v3, m} L.Who.two{}:
      Re.Seen{a, b, t, d, e, f, g, i, k, v1, v2, v3, m}
    case Re.Seen{a, b, c, _, e, f, g, i, k, v1, v2, v3, m} L.Who.out{}:
      Re.Seen{a, b, c, t, e, f, g, i, k, v1, v2, v3, m}

# another table of keys changes the sum by as much as the table changes
def keyed.others(s: Re.Seen, w: L.Who, +t: L.Dict(U32), +x: Nat, +p: Nat, +q: Nat, +j: U32, h: {Nat.add(p, I.sum(~U32, ~I.key.uses, keys(s, w), j)) == Nat.add(q, I.sum(~U32, ~I.key.uses, t, j)) : Nat}) -> {Nat.add(p, Re.others(s, x, j)) == Nat.add(q, Re.others(keyed(s, w, t), x, j)) : Nat}:
  match s w:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _} L.Who.one{}:
      Li.eq([p, I.sum(~U32, ~I.key.uses, b, j), q, I.sum(~U32, ~I.key.uses, t, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), x, I.times(e, j)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{7n}, Li.E.v{8n}}}}}}}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{7n}, Li.E.v{8n}}}}}}}, Tuple{h, Unit{}}, {==}, {==})
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _} L.Who.two{}:
      Li.eq([p, I.sum(~U32, ~I.key.uses, c, j), q, I.sum(~U32, ~I.key.uses, t, j), I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), x, I.times(e, j)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{7n}, Li.E.v{8n}}}}}}}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{7n}, Li.E.v{8n}}}}}}}, Tuple{h, Unit{}}, {==}, {==})
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _} L.Who.out{}:
      Li.eq([p, I.sum(~U32, ~I.key.uses, d, j), q, I.sum(~U32, ~I.key.uses, t, j), I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~L.Shape, ~I.shape.uses, a, j), x, I.times(e, j)], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{7n}, Li.E.v{8n}}}}}}}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{7n}, Li.E.v{8n}}}}}}}, Tuple{h, Unit{}}, {==}, {==})

def keyed.shape(s: Re.Seen, w: L.Who, -t: L.Dict(U32), -j: U32) -> {Re.shape(keyed(s, w, t), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.bodies(s: Re.Seen, w: L.Who, -t: L.Dict(U32), -j: U32) -> {Re.bodies(keyed(s, w, t), j) == Re.bodies(s, j) : Nat}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.spare(s: Re.Seen, w: L.Who, -t: L.Dict(U32)) -> {Re.spare(keyed(s, w, t)) == Re.spare(s) : L.Supply}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.views(s: Re.Seen, w: L.Who, -t: L.Dict(U32), h: Re.Views(s)) -> Re.Views(keyed(s, w, t)):
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      h
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

def key.is(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, +u: Nat, +u2: Nat, +c: Nat, +e: Nat, +v: Nat, +h: {Nat.add(e, u) == Nat.add(v, u2) : Nat}, o: Own.is(m, z, u, c, 0n)) -> Own.is(m, z, u2, Nat.add(e, c), v):
  match m o:
    case Some{+y} Tuple{a, b}:
      Tuple{Li.eq([L.Shape.users(y), c, u, e, v, u2], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.k{0n}}}, Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{2n}}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}], Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{3n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{5n}, Li.E.v{4n}}, Tuple{a, Tuple{h, Unit{}}}, {==}, {==}), b}
    case None{} a:
      Li.eq([c, u, e, v, u2], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.k{0n}}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}], Li.E.a{Li.E.v{2n}, Li.E.v{0n}}, Li.E.a{Li.E.v{4n}, Li.E.v{3n}}, Tuple{a, Tuple{h, Unit{}}}, {==}, {==})

def zero.is(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, -u: Nat, +c: Nat, -v: Nat, o: Own.is(m, z, u, Nat.add(0n, c), v)) -> Own.is(m, z, u, c, v):
  o

def node.keyed(+s: Re.Seen, +w: L.Who, +k: U32, +n: U32, +x: Nat, +h: Re.Held, +cs: L.Us(), +j: U32, o: Own(s, x, h, cs, Nil{}, j)) -> Own(keyed(s, w, Tr.Tree.add(~U32, keys(s, w), k, n)), x, h, Con{n, cs}, olds(Tr.Tree.get(~U32, keys(s, w), k)), j):
  match o:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(keyed(s, w, Tr.Tree.add(~U32, keys(s, w), k, n)), j), Re.shape(s, j), keyed.shape(s, w, Tr.Tree.add(~U32, keys(s, w), k, n), j)) : Own.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(keyed(s, w, Tr.Tree.add(~U32, keys(s, w), k, n)), Re.owed(h, x, j), j), I.times(Con{n, cs}, j), I.times(olds(Tr.Tree.get(~U32, keys(s, w), k)), j));
          key.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), Re.others(keyed(s, w, Tr.Tree.add(~U32, keys(s, w), k, n)), Re.owed(h, x, j), j), I.times(cs, j), I.one_if(U32.is_eq(n, j)), I.times(olds(Tr.Tree.get(~U32, keys(s, w), k)), j), keyed.others(s, w, Tr.Tree.add(~U32, keys(s, w), k, n), Re.owed(h, x, j), I.one_if(U32.is_eq(n, j)), I.times(olds(Tr.Tree.get(~U32, keys(s, w), k)), j), j, key.sum(keys(s, w), k, n, j)), a)),
        (%Equal.sym(Nat, Re.bodies(keyed(s, w, Tr.Tree.add(~U32, keys(s, w), k, n)), j), Re.bodies(s, j), keyed.bodies(s, w, Tr.Tree.add(~U32, keys(s, w), k, n), j)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}

def node.unkeyed(+s: Re.Seen, +w: L.Who, +k: U32, +x: Nat, +h: Re.Held, +j: U32, o: Own(s, x, h, Nil{}, Nil{}, j)) -> Own(keyed(s, w, Tr.Tree.del(~U32, keys(s, w), k)), x, h, Nil{}, olds(Tr.Tree.get(~U32, keys(s, w), k)), j):
  match o:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(keyed(s, w, Tr.Tree.del(~U32, keys(s, w), k)), j), Re.shape(s, j), keyed.shape(s, w, Tr.Tree.del(~U32, keys(s, w), k), j)) : Own.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(keyed(s, w, Tr.Tree.del(~U32, keys(s, w), k)), Re.owed(h, x, j), j), 0n, I.times(olds(Tr.Tree.get(~U32, keys(s, w), k)), j));
          key.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), Re.others(keyed(s, w, Tr.Tree.del(~U32, keys(s, w), k)), Re.owed(h, x, j), j), 0n, 0n, I.times(olds(Tr.Tree.get(~U32, keys(s, w), k)), j), keyed.others(s, w, Tr.Tree.del(~U32, keys(s, w), k), Re.owed(h, x, j), 0n, I.times(olds(Tr.Tree.get(~U32, keys(s, w), k)), j), j, unkey.sum(keys(s, w), k, j)), a)),
        (%Equal.sym(Nat, Re.bodies(keyed(s, w, Tr.Tree.del(~U32, keys(s, w), k)), j), Re.bodies(s, j), keyed.bodies(s, w, Tr.Tree.del(~U32, keys(s, w), k), j)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}

# A user is counted
# -----------------

def used.one(y: L.Shape, -z: Maybe<&2, Nat>, +u: Nat, +c: Nat, +v: Nat, h: Own.is(Some{y}, z, u, 1n+c, v)) -> Own.is(Some{Us.more(y)}, z, u, c, v):
  match y h:
    case L.Shape{_, _, +us} Tuple{a, b}:
      Tuple{Li.eq([us, c, u, v], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.k{1n}, Li.E.v{1n}}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}], Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}, Tuple{a, Unit{}}, {==}, {==}), b}

def used.is(b: Bool, -s: Re.Seen, +n: U32, +y: L.Shape, +j: U32, -z: Maybe<&2, Nat>, +u: Nat, +c: Nat, +v: Nat, e: {U32.is_eq(n, j) == b : Bool}, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, h: Own.is(Re.shape(s, j), z, u, Nat.add(I.one_if(b), c), v)) -> Own.is(Tb.pick(L.Shape, b, Some{Us.more(y)}, Re.shape(s, j)), z, u, c, v):
  match b:
    case True{}:
      used.one(y, z, u, c, v, (%hy : Own.is(_, z, u, 1n+c, v); %Equal.sym(U32, n, j, Q.eq.of(n, j, e)) : Own.is(Re.shape(s, _), z, u, 1n+c, v); h))
    case False{}:
      h

def node.used(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +y: L.Shape, +r: L.Us(), +vs: L.Us(), +j: U32, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, o: Own(s, x, h, Con{n, r}, vs, j)) -> Own(Us.used(s, n, y), x, h, r, vs, j):
  match o:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(Us.used(s, n, y), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{Us.more(y)}, Re.shape(s, j)), Us.shape.used(s, n, y, j)) : Own.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(Us.used(s, n, y), Re.owed(h, x, j), j), I.times(r, j), I.times(vs, j));
          %Equal.sym(Nat, Re.others(Us.used(s, n, y), Re.owed(h, x, j), j), Re.others(s, Re.owed(h, x, j), j), Us.others.used(s, n, y, 0n, Re.owed(h, x, j), j, hy)) : Own.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{Us.more(y)}, Re.shape(s, j)), Tr.Tree.get(~Nat, Re.Held.h(h), j), _, I.times(r, j), I.times(vs, j));
          used.is(U32.is_eq(n, j), s, n, y, j, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), I.times(r, j), I.times(vs, j), {==}, hy, a)),
        (%Equal.sym(Nat, Re.bodies(Us.used(s, n, y), j), Re.bodies(s, j), Us.bodies.used(s, n, y, j, hy)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}

# A user is lost
# --------------

def lost.is(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, +u: Nat, +u2: Nat, +c: Nat, +e: Nat, +v: Nat, h: {u2 == Nat.add(e, u) : Nat}, o: Own.is(m, z, u, c, Nat.add(e, v))) -> Own.is(m, z, u2, c, v):
  match m o:
    case Some{+y} Tuple{a, b}:
      Tuple{Li.eq([L.Shape.users(y), c, u, e, v, u2], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.v{4n}}}}, Li.Two{Li.E.a{Li.E.v{3n}, Li.E.v{2n}}, Li.E.v{5n}}], Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.a{Li.E.v{5n}, Li.E.v{4n}}, Tuple{a, Tuple{Equal.sym(Nat, u2, Nat.add(e, u), h), Unit{}}}, {==}, {==}), b}
    case None{} a:
      Li.eq([c, u, e, v, u2], [Li.Two{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.Two{Li.E.a{Li.E.v{2n}, Li.E.v{1n}}, Li.E.v{4n}}], Li.E.v{0n}, Li.E.a{Li.E.v{4n}, Li.E.v{3n}}, Tuple{a, Tuple{Equal.sym(Nat, u2, Nat.add(e, u), h), Unit{}}}, {==}, {==})

def lost.others(s: Re.Seen, +n: U32, +x: Nat, +j: U32) -> {Re.others(Los.more(s, n), x, j) == Nat.add(I.one_if(U32.is_eq(n, j)), Re.others(s, x, j)) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      Li.eq([I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), x, I.one_if(U32.is_eq(n, j)), I.times(e, j)], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}}}, Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{4n}, Li.E.v{6n}}}}}}}, Unit{}, {==}, {==})

def node.lost(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +cs: L.Us(), +vs: L.Us(), +j: U32, o: Own(s, x, h, cs, Con{n, vs}, j)) -> Own(Los.more(s, n), x, h, cs, vs, j):
  match o:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(Los.more(s, n), j), Re.shape(s, j), Los.shape.more(s, n, j)) : Own.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(Los.more(s, n), Re.owed(h, x, j), j), I.times(cs, j), I.times(vs, j));
          lost.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), Re.others(Los.more(s, n), Re.owed(h, x, j), j), I.times(cs, j), I.one_if(U32.is_eq(n, j)), I.times(vs, j), lost.others(s, n, Re.owed(h, x, j), j), a)),
        (%Equal.sym(Nat, Re.bodies(Los.more(s, n), j), Re.bodies(s, j), Los.bodies.more(s, n, j)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}
