# Users that are still to be counted
# ==================================
#
# A new block comes before its users are counted: its children have one user more, and so has it. ds: the nodes whose next user is not counted yet. With none left the count is right again.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./supply.bend as Su
import ./tables.bend as Tb
import ./totals.bend as To
import ./atoms.bend as At
import ./rest.bend as Re
import ./rest_use.bend as Us
import ./release_run.bend as Rn

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# d: so many users of the node are not counted
def Lag.is(x: Maybe<&2, L.Shape>, -size: Maybe<&2, Nat>, -uses: Nat, -d: Nat) -> Data:
  match x:
    case Some{+y}:
      K.P2({Nat.add(d, L.Shape.users(y)) == uses : Nat}, {size == Some{W.Shape.size(y)} : Maybe<&2, Nat>})
    case None{}:
      K.P2({uses == 0n : Nat}, {d == 0n : Nat})

def Lag.of(-s: Re.Seen, -x: Nat, +h: Re.Held, +ds: L.Us(), +n: U32) -> Data:
  K.P2(Lag.is(Re.shape(s, n), Tr.Tree.get(~Nat, Re.Held.h(h), n), Re.others(s, Re.owed(h, x, n), n), I.times(ds, n)), {Re.bodies(s, n) == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), n)) : Nat})

def Lags(+s: Re.Seen, -t: L.Dict(L.Call), +h: Re.Held, +ds: L.Us()) -> Data:
  Ev.Every(j => Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, ds, j))

# all that Re.Table says, with such users
def Behind(+s: Re.Seen, -t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, +ds: L.Us()) -> Data:
  K.P2(Ev.Every(c => W.Fits.call(Tr.Tree.get(~L.Call, t, c))), K.P2(Lags(s, t, h, ds), K.P2(Re.Count(Re.spare(s), t, p, o), K.P2(Su.Free(~L.Call, Re.spare(s), t), Re.Views(s)))))

# No user is left
# ---------------

type Dig is Data:
  Dig{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held}

def none.know(q: Dig) -> Data:
  match q:
    case Dig{+s, +t, +h}:
      Lags(s, t, h, Nil{})

def none.goal(q: Dig, +j: U32) -> Data:
  match q:
    case Dig{+s, +t, +h}:
      Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j)

def none.is(x: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, -u: Nat, h: Lag.is(x, z, u, 0n)) -> W.Node.is(x, z, u):
  match x h:
    case Some{+y} g:
      g
    case None{} Tuple{a, _}:
      a

def none.of(+s: Re.Seen, -x: Nat, +h: Re.Held, +j: U32, h0: Lag.of(s, x, h, Nil{}, j)) -> Re.Node.of(s, x, h, j):
  match h0:
    case Tuple{a, b}:
      Tuple{none.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), a), b}

def none.each(+q: Dig, +hs: none.know(q), +j: U32) -> none.goal(q, j):
  match q:
    case Dig{+s, +t, +h}:
      none.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j, Ev.out(i => Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, Nil{}, i), hs, j))

# LAW: all users are counted
def done(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, b: Behind(s, t, h, p, o, Nil{})) -> Re.Table(s, t, h, p, o):
  match b:
    case Tuple{a, Tuple{+n, r}}:
      Tuple{a, Tuple{Ev.in(~Dig, ~none.know, ~none.goal, ~none.each, Dig{s, t, h}, n), r}}

def some.goal(q: Dig, +j: U32) -> Data:
  match q:
    case Dig{+s, +t, +h}:
      Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, Nil{}, j)

def some.know(q: Dig) -> Data:
  match q:
    case Dig{+s, +t, +h}:
      Rn.Nodes(s, t, h)

def some.is(x: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, -u: Nat, h: W.Node.is(x, z, u)) -> Lag.is(x, z, u, 0n):
  match x h:
    case Some{+y} g:
      g
    case None{} g:
      Tuple{g, {==}}

def some.of(+s: Re.Seen, -x: Nat, +h: Re.Held, +j: U32, h0: Re.Node.of(s, x, h, j)) -> Lag.of(s, x, h, Nil{}, j):
  match h0:
    case Tuple{a, b}:
      Tuple{some.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), a), b}

def some.each(+q: Dig, +hs: some.know(q), +j: U32) -> some.goal(q, j):
  match q:
    case Dig{+s, +t, +h}:
      some.of(s, I.sum(~L.Call, ~I.call.uses, t, j), h, j, Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, i), hs, j))

def start(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, b: Re.Table(s, t, h, p, o)) -> Behind(s, t, h, p, o, Nil{}):
  match b:
    case Tuple{a, Tuple{+n, r}}:
      Tuple{a, Tuple{Ev.in(~Dig, ~some.know, ~some.goal, ~some.each, Dig{s, t, h}, n), r}}

# the calls and the free numbers stay
def with(+s: Re.Seen, +s2: Re.Seen, -t: L.Dict(L.Call), +h: Re.Held, +h2: Re.Held, -p: Nat, -o: Nat, +ds: L.Us(), +ds2: L.Us(), +es: {Re.spare(s2) == Re.spare(s) : L.Supply}, vs: Re.Views(s) -> Re.Views(s2), n: Lags(s, t, h, ds) -> Lags(s2, t, h2, ds2), r: Behind(s, t, h, p, o, ds)) -> Behind(s2, t, h2, p, o, ds2):
  match r:
    case Tuple{a, Tuple{b, Tuple{c, Tuple{d, e}}}}:
      Tuple{a, Tuple{n(b), (%Equal.sym(L.Supply, Re.spare(s2), Re.spare(s), es) : K.P2(Re.Count(_, t, p, o), K.P2(Su.Free(~L.Call, _, t), Re.Views(s2))); Tuple{c, Tuple{d, vs(e)}})}}

# what a call owes adds to what uses the node
def others.add(s: Re.Seen, +u: Nat, +x: Nat, +j: U32) -> {Re.others(s, Nat.add(u, x), j) == Nat.add(u, Re.others(s, x, j)) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      Us.others.move(I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.sum(~L.Shape, ~I.shape.uses, a, j), u, x, I.times(e, j))

# A block comes
# -------------

def came(s: Re.Seen, n: U32, y: L.Shape) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, h, i, v1, v2, v3, k}:
      Re.Seen{Tr.Tree.add(~L.Shape, a, n, y), b, c, d, e, f, g, h, i, v1, v2, v3, k}

def came.shape(s: Re.Seen, +n: U32, +y: L.Shape, +j: U32) -> {Re.shape(came(s, n, y), j) == Tb.pick(L.Shape, U32.is_eq(n, j), Some{y}, Re.shape(s, j)) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{+a, _, _, _, _, _, _, _, _, _, _, _, _}:
      Tb.dict.add(~L.Shape, a, n, y, j)

def come(+a: Nat, +b: Nat, +c: Nat, +u: Nat, +e: Nat, +e2: Nat, +x: Nat, +z: Nat, h: {Nat.add(u, e) == e2 : Nat}) -> {Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e2, Nat.add(x, z))))) == Nat.add(u, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z)))))) : Nat}:
  %h : {Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(_, Nat.add(x, z))))) == Nat.add(u, Nat.add(a, Nat.add(b, Nat.add(c, Nat.add(e, Nat.add(x, z)))))) : Nat}
  Li.eq([a, b, c, u, e, x, z], Nil{}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.a{Li.E.v{3n}, Li.E.v{4n}}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}},
    Li.E.a{Li.E.v{3n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}}}}}, Unit{}, {==}, {==})

def came.others(s: Re.Seen, +n: U32, +y: L.Shape, +x: Nat, +j: U32, h: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}) -> {Re.others(came(s, n, y), x, j) == Nat.add(I.shape.uses(j, y), Re.others(s, x, j)) : Nat}:
  match s:
    case Re.Seen{+a, +b, +c, +d, +e, _, _, _, _, _, _, _, _}:
      come(I.sum(~U32, ~I.key.uses, b, j), I.sum(~U32, ~I.key.uses, c, j), I.sum(~U32, ~I.key.uses, d, j), I.shape.uses(j, y), I.sum(~L.Shape, ~I.shape.uses, a, j), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, y), j), x, I.times(e, j),
        (%h : {Nat.add(I.shape.uses(j, y), I.sum(~L.Shape, ~I.shape.uses, a, j)) == Nat.add(To.had(~L.Shape, ~I.shape.uses, _, j), I.sum(~L.Shape, ~I.shape.uses, Tr.Tree.add(~L.Shape, a, n, y), j)) : Nat}; To.add(~L.Shape, ~I.shape.uses, a, n, y, j)))

# a key that was not there
def one.pick(b: Bool, -A: Data, m: Maybe<&2, A>, -x: A, hm: {b == True{} : Bool} -> {m == None{} : Maybe<&2, A>}) -> {I.one_if(Maybe.is_some(&2, A, Tb.pick(A, b, Some{x}, m))) == Nat.add(I.one_if(b), I.one_if(Maybe.is_some(&2, A, m))) : Nat}:
  match b:
    case True{}:
      %Equal.sym(Maybe<&2, A>, m, None{}, hm({==})) : {1n == 1n+I.one_if(Maybe.is_some(&2, A, _)) : Nat}
      {==}
    case False{}:
      {==}

def at.key(-A: Data, -t: L.Dict(A), -g: L.Dict(A) -> U32 -> Maybe<&2, A>, +n: U32, +j: U32, h: {g(t)(n) == None{} : Maybe<&2, A>}, e: {U32.is_eq(n, j) == True{} : Bool}) -> {g(t)(j) == None{} : Maybe<&2, A>}:
  %Q.eq.of(n, j, e) : {g(t)(_) == None{} : Maybe<&2, A>}
  h

def one.shape(+t: L.Dict(L.Shape), +n: U32, +x: L.Shape, +j: U32, +h: {Tr.Tree.get(~L.Shape, t, n) == None{} : Maybe<&2, L.Shape>}) -> {I.one_if(L.Dict.has(~L.Shape, Tr.Tree.add(~L.Shape, t, n, x), j)) == Nat.add(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~L.Shape, t, j))) : Nat}:
  %Equal.sym(Maybe<&2, L.Shape>, Tr.Tree.get(~L.Shape, Tr.Tree.add(~L.Shape, t, n, x), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{x}, Tr.Tree.get(~L.Shape, t, j)), Tb.dict.add(~L.Shape, t, n, x, j)) : {I.one_if(Maybe.is_some(&2, L.Shape, _)) == Nat.add(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~L.Shape, t, j))) : Nat}
  one.pick(U32.is_eq(n, j), L.Shape, Tr.Tree.get(~L.Shape, t, j), x, e => at.key(L.Shape, t, z => k => Tr.Tree.get(~L.Shape, z, k), n, j, h, e))

def one.size(+t: I.Ranks(), +n: U32, +x: Nat, +j: U32, +h: {Tr.Tree.get(~Nat, t, n) == None{} : Maybe<&2, Nat>}) -> {I.one_if(L.Dict.has(~Nat, Tr.Tree.add(~Nat, t, n, x), j)) == Nat.add(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~Nat, t, j))) : Nat}:
  %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, t, n, x), j), Tb.pick(Nat, U32.is_eq(n, j), Some{x}, Tr.Tree.get(~Nat, t, j)), Tb.dict.add(~Nat, t, n, x, j)) : {I.one_if(Maybe.is_some(&2, Nat, _)) == Nat.add(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~Nat, t, j))) : Nat}
  one.pick(U32.is_eq(n, j), Nat, Tr.Tree.get(~Nat, t, j), x, e => at.key(Nat, t, z => k => Tr.Tree.get(~Nat, z, k), n, j, h, e))

def came.bodies(s: Re.Seen, +n: U32, +y: L.Shape, +j: U32, +h: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}) -> {Re.bodies(came(s, n, y), j) == Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(s, j)) : Nat}:
  match s:
    case Re.Seen{+a, _, _, _, _, +f, +g, +i, +k, _, _, _, _}:
      +r = {Nat.add(I.times(f, j), Nat.add(I.times(L.Body.name(g), j), Nat.add(I.times(i, j), I.times(k, j)))) : Nat}
      %Equal.sym(Nat, I.one_if(L.Dict.has(~L.Shape, Tr.Tree.add(~L.Shape, a, n, y), j)), Nat.add(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~L.Shape, a, j))), one.shape(a, n, y, j, h)) : {Nat.add(_, r) == Nat.add(I.one_if(U32.is_eq(n, j)), Nat.add(I.one_if(L.Dict.has(~L.Shape, a, j)), r)) : Nat}
      K.add.assoc(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~L.Shape, a, j)), r)

def times.none.if(b: Bool, -rest: L.Us(), -n: U32, h: {b || I.has(rest, n) == False{} : Bool}, more: {I.has(rest, n) == False{} : Bool} -> {I.times(rest, n) == 0n : Nat}) -> {Nat.add(I.one_if(b), I.times(rest, n)) == 0n : Nat}:
  match b:
    case True{}:
      K.ft({1n+I.times(rest, n) == 0n : Nat}, h)
    case False{}:
      more(h)

# what is no node is no child
def no.kid(a: Bool, -b: Bool, h: So(Tt.so(a, b)), e: {b == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      Equal.trans(Bool, True{}, b, False{}, Equal.sym(Bool, b, True{}, h), e)
    case False{}:
      {==}

def times.none(ns: L.Us(), +n: U32, h: {I.has(ns, n) == False{} : Bool}) -> {I.times(ns, n) == 0n : Nat}:
  match ns:
    case Nil{}:
      {==}
    case Con{+k, +rest}:
      times.none.if(U32.is_eq(k, n), rest, n, h, e => times.none(rest, n, e))

def came.none(+t: Nat, +u: Nat, +ht: {t == 0n : Nat}, hu: {u == 0n : Nat}) -> Lag.is(None{}, None{}, Nat.add(t, u), t):
  Tuple{(%Equal.sym(Nat, u, 0n, hu) : {Nat.add(t, _) == 0n : Nat}; %Equal.sym(Nat, t, 0n, ht) : {Nat.add(_, 0n) == 0n : Nat}; {==}), ht}

def came.is(b: Bool, m: Maybe<&2, L.Shape>, +y: L.Shape, -z: Maybe<&2, Nat>, +u: Nat, +t: Nat, hy: {L.Shape.users(y) == 0n : Nat}, hm: {b == True{} : Bool} -> {m == None{} : Maybe<&2, L.Shape>}, ht: {Maybe.is_some(&2, L.Shape, m) == False{} : Bool} -> {t == 0n : Nat}, h: W.Node.is(m, z, u)) ->
  Lag.is(Tb.pick(L.Shape, b, Some{y}, m), Tb.pick(Nat, b, Some{W.Shape.size(y)}, z), Nat.add(t, u), t):
  match b m h:
    case True{} None{} hu:
      Tuple{(%Equal.sym(Nat, L.Shape.users(y), 0n, hy) : {Nat.add(t, _) == Nat.add(t, u) : Nat}; %Equal.sym(Nat, u, 0n, hu) : {Nat.add(t, 0n) == Nat.add(t, _) : Nat}; {==}), {==}}
    case True{} Some{+x} _:
      K.none.some(L.Shape, Lag.is(Some{y}, Some{W.Shape.size(y)}, Nat.add(t, u), t), x, Equal.sym(Maybe<&2, L.Shape>, Some{x}, None{}, hm({==})))
    case False{} Some{+x} Tuple{a, c}:
      Tuple{Equal.cong(Nat, Nat, w => Nat.add(t, w), L.Shape.users(x), u, a), c}
    case False{} None{} hu:
      came.none(t, u, ht({==}), hu)

def came.node(+s: Re.Seen, +x: Nat, +h: I.Ranks(), +v: L.Us(), +n: U32, +y: L.Shape, +j: U32, +hs: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, hy: {L.Shape.users(y) == 0n : Nat}, +hk: So(Tt.so(I.has(L.Shape.kids(y), j), Maybe.is_some(&2, L.Shape, Re.shape(s, j)))), h0: Re.Node.of(s, x, Re.Held{h, v}, j)) ->
  Lag.of(came(s, n, y), x, Re.Held{Tr.Tree.add(~Nat, h, n, W.Shape.size(y)), v}, L.Shape.kids(y), j):
  match h0:
    case Tuple{a, b}:
      +u = {Re.owed(Re.Held{h, v}, x, j) : Nat}
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(came(s, n, y), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{y}, Re.shape(s, j)), came.shape(s, n, y, j)) : Lag.is(_, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, W.Shape.size(y)), j), Re.others(came(s, n, y), u, j), I.times(L.Shape.kids(y), j));
          %Equal.sym(Maybe<&2, Nat>, Tr.Tree.get(~Nat, Tr.Tree.add(~Nat, h, n, W.Shape.size(y)), j), Tb.pick(Nat, U32.is_eq(n, j), Some{W.Shape.size(y)}, Tr.Tree.get(~Nat, h, j)), Tb.dict.add(~Nat, h, n, W.Shape.size(y), j)) : Lag.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{y}, Re.shape(s, j)), _, Re.others(came(s, n, y), u, j), I.times(L.Shape.kids(y), j));
          %Equal.sym(Nat, Re.others(came(s, n, y), u, j), Nat.add(I.shape.uses(j, y), Re.others(s, u, j)), came.others(s, n, y, u, j, hs)) : Lag.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{y}, Re.shape(s, j)), Tb.pick(Nat, U32.is_eq(n, j), Some{W.Shape.size(y)}, Tr.Tree.get(~Nat, h, j)), _, I.times(L.Shape.kids(y), j));
          came.is(U32.is_eq(n, j), Re.shape(s, j), y, Tr.Tree.get(~Nat, h, j), Re.others(s, u, j), I.times(L.Shape.kids(y), j), hy, e => (%Q.eq.of(n, j, e) : {Re.shape(s, _) == None{} : Maybe<&2, L.Shape>}; hs), e => times.none(L.Shape.kids(y), j, no.kid(I.has(L.Shape.kids(y), j), Maybe.is_some(&2, L.Shape, Re.shape(s, j)), hk, e)), a)),
        (%Equal.sym(Nat, Re.bodies(came(s, n, y), j), Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(s, j)), came.bodies(s, n, y, j, hs)) : {_ == I.one_if(L.Dict.has(~Nat, Tr.Tree.add(~Nat, h, n, W.Shape.size(y)), j)) : Nat};
          %Equal.sym(Nat, I.one_if(L.Dict.has(~Nat, Tr.Tree.add(~Nat, h, n, W.Shape.size(y)), j)), Nat.add(I.one_if(U32.is_eq(n, j)), I.one_if(L.Dict.has(~Nat, h, j))), one.size(h, n, W.Shape.size(y), j, hh)) : {Nat.add(I.one_if(U32.is_eq(n, j)), Re.bodies(s, j)) == _ : Nat};
          Equal.cong(Nat, Nat, w => Nat.add(I.one_if(U32.is_eq(n, j)), w), Re.bodies(s, j), I.one_if(L.Dict.has(~Nat, h, j)), b))}

type Come is Data:
  Come{s: Re.Seen, t: L.Dict(L.Call), h: I.Ranks(), v: L.Us(), n: U32, y: L.Shape}

def Kids(-s: Re.Seen, -y: L.Shape) -> Data:
  Ev.Every(j => So(Tt.so(I.has(L.Shape.kids(y), j), Maybe.is_some(&2, L.Shape, Re.shape(s, j)))))

def come.know(q: Come) -> Data:
  match q:
    case Come{+s, +t, +h, +v, +n, +y}:
      K.P2(Rn.Nodes(s, t, Re.Held{h, v}), K.P2({Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, K.P2({Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, K.P2({L.Shape.users(y) == 0n : Nat}, Kids(s, y)))))

def come.goal(q: Come, +j: U32) -> Data:
  match q:
    case Come{+s, +t, +h, +v, +n, +y}:
      Lag.of(came(s, n, y), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{Tr.Tree.add(~Nat, h, n, W.Shape.size(y)), v}, L.Shape.kids(y), j)

def come.each(+q: Come, +hs: come.know(q), +j: U32) -> come.goal(q, j):
  match q hs:
    case Come{+s, +t, +h, +v, +n, +y} Tuple{+a, Tuple{+b, Tuple{+c, Tuple{+d, +e}}}}:
      came.node(s, I.sum(~L.Call, ~I.call.uses, t, j), h, v, n, y, j, b, c, d, Ev.out(i => So(Tt.so(I.has(L.Shape.kids(y), i), Maybe.is_some(&2, L.Shape, Re.shape(s, i)))), e, j), Ev.out(i => Re.Node.of(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, v}, i), a, j))

def came.spare(s: Re.Seen, -n: U32, -y: L.Shape) -> {Re.spare(came(s, n, y)) == Re.spare(s) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def came.views(s: Re.Seen, -n: U32, -y: L.Shape, h: Re.Views(s)) -> Re.Views(came(s, n, y)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

# LAW: the block n came, and its children are still to be counted
def block(+s: Re.Seen, +t: L.Dict(L.Call), +h: I.Ranks(), +v: L.Us(), -p: Nat, -o: Nat, +n: U32, +y: L.Shape, +hs: {Re.shape(s, n) == None{} : Maybe<&2, L.Shape>}, +hh: {Tr.Tree.get(~Nat, h, n) == None{} : Maybe<&2, Nat>}, +hy: {L.Shape.users(y) == 0n : Nat}, +hk: Kids(s, y), r: Re.Table(s, t, Re.Held{h, v}, p, o)) ->
  Behind(came(s, n, y), t, Re.Held{Tr.Tree.add(~Nat, h, n, W.Shape.size(y)), v}, p, o, L.Shape.kids(y)):
  match r:
    case Tuple{a, Tuple{+b, Tuple{c, Tuple{d, e}}}}:
      Tuple{a, Tuple{Ev.in(~Come, ~come.know, ~come.goal, ~come.each, Come{s, t, h, v, n, y}, Tuple{b, Tuple{hs, Tuple{hh, Tuple{hy, hk}}}}),
        (%Equal.sym(L.Supply, Re.spare(came(s, n, y)), Re.spare(s), came.spare(s, n, y)) : K.P2(Re.Count(_, t, p, o), K.P2(Su.Free(~L.Call, _, t), Re.Views(came(s, n, y)))); Tuple{c, Tuple{d, came.views(s, n, y, e)}})}}

# One user is counted
# -------------------

def use.more(y: L.Shape, -z: Maybe<&2, Nat>, -u: Nat, +d: Nat, h: Lag.is(Some{y}, z, u, 1n+d)) -> Lag.is(Some{Us.more(y)}, z, u, d):
  match y h:
    case L.Shape{_, _, +users} Tuple{a, b}:
      Tuple{Equal.trans(Nat, Nat.add(d, 1n+users), 1n+Nat.add(d, users), u, K.add.succ(d, users), a), b}

def use.is(b: Bool, m: Maybe<&2, L.Shape>, +y: L.Shape, -z: Maybe<&2, Nat>, -u: Nat, +d: Nat, hm: {b == True{} : Bool} -> {m == Some{y} : Maybe<&2, L.Shape>}, h: Lag.is(m, z, u, Nat.add(I.one_if(b), d))) -> Lag.is(Tb.pick(L.Shape, b, Some{Us.more(y)}, m), z, u, d):
  match b:
    case True{}:
      use.more(y, z, u, d, (%hm({==}) : Lag.is(_, z, u, 1n+d); h))
    case False{}:
      h

def use.node(+s: Re.Seen, +x: Nat, +h: Re.Held, +n: U32, +y: L.Shape, +ds: L.Us(), +j: U32, +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, h0: Lag.of(s, x, h, Con{n, ds}, j)) -> Lag.of(Us.used(s, n, y), x, h, ds, j):
  match h0:
    case Tuple{a, b}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(Us.used(s, n, y), j), Tb.pick(L.Shape, U32.is_eq(n, j), Some{Us.more(y)}, Re.shape(s, j)), Us.shape.used(s, n, y, j)) : Lag.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(Us.used(s, n, y), Re.owed(h, x, j), j), I.times(ds, j));
          %Equal.sym(Nat, Re.others(Us.used(s, n, y), Re.owed(h, x, j), j), Re.others(s, Re.owed(h, x, j), j), Us.others.used(s, n, y, 0n, Re.owed(h, x, j), j, hy)) : Lag.is(Tb.pick(L.Shape, U32.is_eq(n, j), Some{Us.more(y)}, Re.shape(s, j)), Tr.Tree.get(~Nat, Re.Held.h(h), j), _, I.times(ds, j));
          use.is(U32.is_eq(n, j), Re.shape(s, j), y, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), I.times(ds, j), e => (%Q.eq.of(n, j, e) : {Re.shape(s, _) == Some{y} : Maybe<&2, L.Shape>}; hy), a)),
        (%Equal.sym(Nat, Re.bodies(Us.used(s, n, y), j), Re.bodies(s, j), Us.bodies.used(s, n, y, j, hy)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; b)}

type Use is Data:
  Use{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held, n: U32, y: L.Shape, ds: L.Us()}

def use.know(q: Use) -> Data:
  match q:
    case Use{+s, +t, +h, +n, +y, +ds}:
      K.P2(Lags(s, t, h, Con{n, ds}), {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>})

def use.goal(q: Use, +j: U32) -> Data:
  match q:
    case Use{+s, +t, +h, +n, +y, +ds}:
      Lag.of(Us.used(s, n, y), I.sum(~L.Call, ~I.call.uses, t, j), h, ds, j)

def use.each(+q: Use, +hs: use.know(q), +j: U32) -> use.goal(q, j):
  match q hs:
    case Use{+s, +t, +h, +n, +y, +ds} Tuple{+a, +b}:
      use.node(s, I.sum(~L.Call, ~I.call.uses, t, j), h, n, y, ds, j, b, Ev.out(i => Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, Con{n, ds}, i), a, j))

# LAW: the next user of n is counted
def use(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, -p: Nat, -o: Nat, +n: U32, +y: L.Shape, +ds: L.Us(), +hy: {Re.shape(s, n) == Some{y} : Maybe<&2, L.Shape>}, r: Behind(s, t, h, p, o, Con{n, ds})) -> Behind(Us.used(s, n, y), t, h, p, o, ds):
  match r:
    case Tuple{a, Tuple{+b, Tuple{c, Tuple{d, e}}}}:
      Tuple{a, Tuple{Ev.in(~Use, ~use.know, ~use.goal, ~use.each, Use{s, t, h, n, y, ds}, Tuple{b, hy}),
        (%Equal.sym(L.Supply, Re.spare(Us.used(s, n, y)), Re.spare(s), Us.spare.used(s, n, y)) : K.P2(Re.Count(_, t, p, o), K.P2(Su.Free(~L.Call, _, t), Re.Views(Us.used(s, n, y)))); Tuple{c, Tuple{d, Us.views.used(s, n, y, e)}})}}
