# A key changes, or a call comes: the users that are still to be counted
# ======================================================================
#
# The block that a key had before is owed until Link.lose says so. The new block of the key, and the block of a new call, have a user that is still to be counted.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../../../Shared/proofs/taut.bend as Tt
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./keys.bend as Ks
import ./supply.bend as Su
import ./tables.bend as Tb
import ./totals.bend as To
import ./atoms.bend as At
import ./rest.bend as Re
import ./lag.bend as La

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The keys of a side
# ------------------

def keys.of(s: Re.Seen, w: L.Who) -> L.Dict(U32):
  match s w:
    case Re.Seen{_, b, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      b
    case Re.Seen{_, _, c, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      c
    case Re.Seen{_, _, _, d, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      d

def keyed(s: Re.Seen, w: L.Who, ks: L.Dict(U32)) -> Re.Seen:
  match s w:
    case Re.Seen{a, _, c, d, e, f, g, h, i, v1, v2, v3, k} L.Who.one{}:
      Re.Seen{a, ks, c, d, e, f, g, h, i, v1, v2, v3, k}
    case Re.Seen{a, b, _, d, e, f, g, h, i, v1, v2, v3, k} L.Who.two{}:
      Re.Seen{a, b, ks, d, e, f, g, h, i, v1, v2, v3, k}
    case Re.Seen{a, b, c, _, e, f, g, h, i, v1, v2, v3, k} L.Who.out{}:
      Re.Seen{a, b, c, ks, e, f, g, h, i, v1, v2, v3, k}

def keys.is(l: L.Link, w: L.Who) -> {keys.of(Re.seen(l), w) == L.Side.keys(L.Link.side(l, w)) : L.Dict(U32)}:
  match l w:
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.seen(l: L.Link, w: L.Who, -ks: L.Dict(U32)) -> {Re.seen(L.Link.set(l, w, L.Side.with_keys(L.Link.side(l, w), ks))) == keyed(Re.seen(l), w, ks) : Re.Seen}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def move.one(+k1: Nat, +k2: Nat, +k3: Nat, +r: Nat, +a: Nat, +b: Nat, +n: Nat, e: {Nat.add(a, k1) == Nat.add(b, n) : Nat}) -> {Nat.add(a, Nat.add(k1, Nat.add(k2, Nat.add(k3, r)))) == Nat.add(b, Nat.add(n, Nat.add(k2, Nat.add(k3, r)))) : Nat}:
  Li.eq([k1, k2, k3, r, a, b, n], [Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{0n}}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}], Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}},
    Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Tuple{e, Unit{}}, {==}, {==})

def move.two(+k1: Nat, +k2: Nat, +k3: Nat, +r: Nat, +a: Nat, +b: Nat, +n: Nat, e: {Nat.add(a, k2) == Nat.add(b, n) : Nat}) -> {Nat.add(a, Nat.add(k1, Nat.add(k2, Nat.add(k3, r)))) == Nat.add(b, Nat.add(k1, Nat.add(n, Nat.add(k3, r)))) : Nat}:
  Li.eq([k1, k2, k3, r, a, b, n], [Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{1n}}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}], Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}},
    Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{6n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}}, Tuple{e, Unit{}}, {==}, {==})

def move.out(+k1: Nat, +k2: Nat, +k3: Nat, +r: Nat, +a: Nat, +b: Nat, +n: Nat, e: {Nat.add(a, k3) == Nat.add(b, n) : Nat}) -> {Nat.add(a, Nat.add(k1, Nat.add(k2, Nat.add(k3, r)))) == Nat.add(b, Nat.add(k1, Nat.add(k2, Nat.add(n, r)))) : Nat}:
  Li.eq([k1, k2, k3, r, a, b, n], [Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{2n}}, Li.E.a{Li.E.v{5n}, Li.E.v{6n}}}], Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}},
    Li.E.a{Li.E.v{5n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{6n}, Li.E.v{3n}}}}}, Tuple{e, Unit{}}, {==}, {==})

def uses(ks: L.Dict(U32), +j: U32) -> Nat:
  I.sum(~U32, ~I.key.uses, ks, j)

def keyed.others(s: Re.Seen, w: L.Who, +ks: L.Dict(U32), +a: Nat, +b: Nat, +x: Nat, +j: U32, e: {Nat.add(a, uses(keys.of(s, w), j)) == Nat.add(b, uses(ks, j)) : Nat}) -> {Nat.add(a, Re.others(s, x, j)) == Nat.add(b, Re.others(keyed(s, w, ks), x, j)) : Nat}:
  match s w:
    case Re.Seen{+t, +k1, +k2, +k3, +z, _, _, _, _, _, _, _, _} L.Who.one{}:
      move.one(uses(k1, j), uses(k2, j), uses(k3, j), Nat.add(I.sum(~L.Shape, ~I.shape.uses, t, j), Nat.add(x, I.times(z, j))), a, b, uses(ks, j), e)
    case Re.Seen{+t, +k1, +k2, +k3, +z, _, _, _, _, _, _, _, _} L.Who.two{}:
      move.two(uses(k1, j), uses(k2, j), uses(k3, j), Nat.add(I.sum(~L.Shape, ~I.shape.uses, t, j), Nat.add(x, I.times(z, j))), a, b, uses(ks, j), e)
    case Re.Seen{+t, +k1, +k2, +k3, +z, _, _, _, _, _, _, _, _} L.Who.out{}:
      move.out(uses(k1, j), uses(k2, j), uses(k3, j), Nat.add(I.sum(~L.Shape, ~I.shape.uses, t, j), Nat.add(x, I.times(z, j))), a, b, uses(ks, j), e)

def keyed.shape(s: Re.Seen, w: L.Who, -ks: L.Dict(U32), -j: U32) -> {Re.shape(keyed(s, w, ks), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.bodies(s: Re.Seen, w: L.Who, -ks: L.Dict(U32), +j: U32) -> {Re.bodies(keyed(s, w, ks), j) == Re.bodies(s, j) : Nat}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.spare(s: Re.Seen, w: L.Who, -ks: L.Dict(U32)) -> {Re.spare(keyed(s, w, ks)) == Re.spare(s) : L.Supply}:
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def keyed.views(s: Re.Seen, w: L.Who, -ks: L.Dict(U32), h: Re.Views(s)) -> Re.Views(keyed(s, w, ks)):
  match s w:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.one{}:
      h
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      h
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      h

# the block that the key had
def owe(m: Maybe<&2, U32>, v: L.Us()) -> L.Us():
  match m:
    case Some{k}:
      Con{k, v}
    case None{}:
      v

def owe.times(m: Maybe<&2, U32>, +v: L.Us(), +j: U32) -> {I.times(owe(m, v), j) == Nat.add(To.had(~U32, ~I.key.uses, m, j), I.times(v, j)) : Nat}:
  match m:
    case Some{+k}:
      {==}
    case None{}:
      {==}

# a more users are still to be counted
def more.none(-u: Nat, -d: Nat, +a: Nat, +ha: {a == 0n : Nat}, e: {u == 0n : Nat}, f: {d == 0n : Nat}) -> La.Lag.is(None{}, None{}, Nat.add(a, u), Nat.add(a, d)):
  Tuple{(%Equal.sym(Nat, a, 0n, ha) : {Nat.add(_, u) == 0n : Nat}; e), (%Equal.sym(Nat, a, 0n, ha) : {Nat.add(_, d) == 0n : Nat}; f)}

def more.is(m: Maybe<&2, L.Shape>, -z: Maybe<&2, Nat>, -u: Nat, +d: Nat, +a: Nat, ha: {Maybe.is_some(&2, L.Shape, m) == False{} : Bool} -> {a == 0n : Nat}, h: La.Lag.is(m, z, u, d)) -> La.Lag.is(m, z, Nat.add(a, u), Nat.add(a, d)):
  match m h:
    case Some{+y} Tuple{e, c}:
      Tuple{Equal.trans(Nat, Nat.add(Nat.add(a, d), L.Shape.users(y)), Nat.add(a, Nat.add(d, L.Shape.users(y))), Nat.add(a, u), K.add.assoc(a, d, L.Shape.users(y)), Equal.cong(Nat, Nat, w => Nat.add(a, w), Nat.add(d, L.Shape.users(y)), u, e)), c}
    case None{} Tuple{e, f}:
      more.none(u, d, a, ha({==}), e, f)

def change(+s: Re.Seen, +w: L.Who, +ks: L.Dict(U32), +a: Nat, +b: Nat, +v: L.Us(), +v2: L.Us(), +x: Nat, +j: U32, +ev: {I.times(v2, j) == Nat.add(b, I.times(v, j)) : Nat}, e: {Nat.add(a, uses(keys.of(s, w), j)) == Nat.add(b, uses(ks, j)) : Nat}) ->
  {Re.others(keyed(s, w, ks), Nat.add(I.times(v2, j), x), j) == Nat.add(a, Re.others(s, Nat.add(I.times(v, j), x), j)) : Nat}:
  %Equal.sym(Nat, I.times(v2, j), Nat.add(b, I.times(v, j)), ev) : {Re.others(keyed(s, w, ks), Nat.add(_, x), j) == Nat.add(a, Re.others(s, Nat.add(I.times(v, j), x), j)) : Nat}
  %Equal.sym(Nat, Nat.add(Nat.add(b, I.times(v, j)), x), Nat.add(b, Nat.add(I.times(v, j), x)), K.add.assoc(b, I.times(v, j), x)) : {Re.others(keyed(s, w, ks), _, j) == Nat.add(a, Re.others(s, Nat.add(I.times(v, j), x), j)) : Nat}
  Equal.trans(Nat, Re.others(keyed(s, w, ks), Nat.add(b, Nat.add(I.times(v, j), x)), j), Nat.add(b, Re.others(keyed(s, w, ks), Nat.add(I.times(v, j), x), j)), Nat.add(a, Re.others(s, Nat.add(I.times(v, j), x), j)), La.others.add(keyed(s, w, ks), b, Nat.add(I.times(v, j), x), j),
    Equal.sym(Nat, Nat.add(a, Re.others(s, Nat.add(I.times(v, j), x), j)), Nat.add(b, Re.others(keyed(s, w, ks), Nat.add(I.times(v, j), x), j)), keyed.others(s, w, ks, a, b, Nat.add(I.times(v, j), x), j, e)))

def keyed.node(+s: Re.Seen, +w: L.Who, +ks: L.Dict(U32), +a: Nat, +b: Nat, +h: I.Ranks(), +v: L.Us(), +v2: L.Us(), +ds: L.Us(), +ds2: L.Us(), +x: Nat, +j: U32, +ev: {I.times(v2, j) == Nat.add(b, I.times(v, j)) : Nat}, +ed: {I.times(ds2, j) == Nat.add(a, I.times(ds, j)) : Nat}, e: {Nat.add(a, uses(keys.of(s, w), j)) == Nat.add(b, uses(ks, j)) : Nat},
  ha: {Maybe.is_some(&2, L.Shape, Re.shape(s, j)) == False{} : Bool} -> {a == 0n : Nat}, h0: La.Lag.of(s, x, Re.Held{h, v}, ds, j)) -> La.Lag.of(keyed(s, w, ks), x, Re.Held{h, v2}, ds2, j):
  match h0:
    case Tuple{p, q}:
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(keyed(s, w, ks), j), Re.shape(s, j), keyed.shape(s, w, ks, j)) : La.Lag.is(_, Tr.Tree.get(~Nat, h, j), Re.others(keyed(s, w, ks), Nat.add(I.times(v2, j), x), j), I.times(ds2, j));
          %Equal.sym(Nat, Re.others(keyed(s, w, ks), Nat.add(I.times(v2, j), x), j), Nat.add(a, Re.others(s, Nat.add(I.times(v, j), x), j)), change(s, w, ks, a, b, v, v2, x, j, ev, e)) : La.Lag.is(Re.shape(s, j), Tr.Tree.get(~Nat, h, j), _, I.times(ds2, j));
          %Equal.sym(Nat, I.times(ds2, j), Nat.add(a, I.times(ds, j)), ed) : La.Lag.is(Re.shape(s, j), Tr.Tree.get(~Nat, h, j), Nat.add(a, Re.others(s, Nat.add(I.times(v, j), x), j)), _);
          more.is(Re.shape(s, j), Tr.Tree.get(~Nat, h, j), Re.others(s, Nat.add(I.times(v, j), x), j), I.times(ds, j), a, ha, p)),
        (%Equal.sym(Nat, Re.bodies(keyed(s, w, ks), j), Re.bodies(s, j), keyed.bodies(s, w, ks, j)) : {_ == I.one_if(L.Dict.has(~Nat, h, j)) : Nat}; q)}

type Kq is Data:
  Kq{s: Re.Seen, t: L.Dict(L.Call), h: I.Ranks(), v: L.Us(), w: L.Who, k: U32, n: U32, ds: L.Us()}

def old(+s: Re.Seen, +w: L.Who, +k: U32) -> Maybe<&2, U32>:
  Tr.Tree.get(~U32, keys.of(s, w), k)

def key.know(q: Kq) -> Data:
  match q:
    case Kq{+s, +t, +h, +v, w, k, +n, +ds}:
      K.P2(La.Lags(s, t, Re.Held{h, v}, ds), So(Maybe.is_some(&2, L.Shape, Re.shape(s, n))))

def key.goal(q: Kq, +j: U32) -> Data:
  match q:
    case Kq{+s, +t, +h, +v, +w, +k, +n, +ds}:
      La.Lag.of(keyed(s, w, Tr.Tree.add(~U32, keys.of(s, w), k, n)), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, owe(old(s, w, k), v)}, Con{n, ds}, j)

def is.node(b: Bool, +s: Re.Seen, +n: U32, +j: U32, eb: {U32.is_eq(n, j) == b : Bool}, hn: So(Maybe.is_some(&2, L.Shape, Re.shape(s, n))), e: {Maybe.is_some(&2, L.Shape, Re.shape(s, j)) == False{} : Bool}) -> {I.one_if(b) == 0n : Nat}:
  match b:
    case True{}:
      K.ft({1n == 0n : Nat}, Equal.trans(Bool, True{}, Maybe.is_some(&2, L.Shape, Re.shape(s, j)), False{}, Equal.sym(Bool, Maybe.is_some(&2, L.Shape, Re.shape(s, j)), True{}, (%Q.eq.of(n, j, eb) : So(Maybe.is_some(&2, L.Shape, Re.shape(s, _))); hn)), e))
    case False{}:
      {==}

def key.each(+q: Kq, +hs: key.know(q), +j: U32) -> key.goal(q, j):
  match q hs:
    case Kq{+s, +t, +h, +v, +w, +k, +n, +ds} Tuple{+a, +hn}:
      keyed.node(s, w, Tr.Tree.add(~U32, keys.of(s, w), k, n), I.one_if(U32.is_eq(n, j)), To.had(~U32, ~I.key.uses, old(s, w, k), j), h, v, owe(old(s, w, k), v), ds, Con{n, ds}, I.sum(~L.Call, ~I.call.uses, t, j), j, owe.times(old(s, w, k), v, j), {==},
        To.add(~U32, ~I.key.uses, keys.of(s, w), k, n, j), e => is.node(U32.is_eq(n, j), s, n, j, {==}, hn, e), Ev.out(i => La.Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, v}, ds, i), a, j))

def unkey.know(q: Kq) -> Data:
  match q:
    case Kq{+s, +t, +h, +v, _, _, _, +ds}:
      La.Lags(s, t, Re.Held{h, v}, ds)

def unkey.goal(q: Kq, +j: U32) -> Data:
  match q:
    case Kq{+s, +t, +h, +v, +w, +k, _, +ds}:
      La.Lag.of(keyed(s, w, Tr.Tree.del(~U32, keys.of(s, w), k)), I.sum(~L.Call, ~I.call.uses, t, j), Re.Held{h, owe(old(s, w, k), v)}, ds, j)

def unkey.each(+q: Kq, +hs: unkey.know(q), +j: U32) -> unkey.goal(q, j):
  match q:
    case Kq{+s, +t, +h, +v, +w, +k, _, +ds}:
      keyed.node(s, w, Tr.Tree.del(~U32, keys.of(s, w), k), 0n, To.had(~U32, ~I.key.uses, old(s, w, k), j), h, v, owe(old(s, w, k), v), ds, ds, I.sum(~L.Call, ~I.call.uses, t, j), j, owe.times(old(s, w, k), v, j), {==},
        To.del(~U32, ~I.key.uses, keys.of(s, w), k, j), e => {==}, Ev.out(i => La.Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, i), Re.Held{h, v}, ds, i), hs, j))

# LAW: the key k of w has the block n now
def key(+s: Re.Seen, +t: L.Dict(L.Call), +h: I.Ranks(), +v: L.Us(), -p: Nat, -o: Nat, +w: L.Who, +k: U32, +n: U32, +ds: L.Us(), +hn: So(Maybe.is_some(&2, L.Shape, Re.shape(s, n))), r: La.Behind(s, t, Re.Held{h, v}, p, o, ds)) ->
  La.Behind(keyed(s, w, Tr.Tree.add(~U32, keys.of(s, w), k, n)), t, Re.Held{h, owe(old(s, w, k), v)}, p, o, Con{n, ds}):
  La.with(s, keyed(s, w, Tr.Tree.add(~U32, keys.of(s, w), k, n)), t, Re.Held{h, v}, Re.Held{h, owe(old(s, w, k), v)}, p, o, ds, Con{n, ds}, keyed.spare(s, w, Tr.Tree.add(~U32, keys.of(s, w), k, n)), z => keyed.views(s, w, Tr.Tree.add(~U32, keys.of(s, w), k, n), z),
    +z => Ev.in(~Kq, ~key.know, ~key.goal, ~key.each, Kq{s, t, h, v, w, k, n, ds}, Tuple{z, hn}), r)

# LAW: the key k of w has nothing any longer
def unkey(+s: Re.Seen, +t: L.Dict(L.Call), +h: I.Ranks(), +v: L.Us(), -p: Nat, -o: Nat, +w: L.Who, +k: U32, +ds: L.Us(), r: La.Behind(s, t, Re.Held{h, v}, p, o, ds)) ->
  La.Behind(keyed(s, w, Tr.Tree.del(~U32, keys.of(s, w), k)), t, Re.Held{h, owe(old(s, w, k), v)}, p, o, ds):
  La.with(s, keyed(s, w, Tr.Tree.del(~U32, keys.of(s, w), k)), t, Re.Held{h, v}, Re.Held{h, owe(old(s, w, k), v)}, p, o, ds, ds, keyed.spare(s, w, Tr.Tree.del(~U32, keys.of(s, w), k)), z => keyed.views(s, w, Tr.Tree.del(~U32, keys.of(s, w), k), z),
    +z => Ev.in(~Kq, ~unkey.know, ~unkey.goal, ~unkey.each, Kq{s, t, h, v, w, k, 0, ds}, z), r)

# A call comes
# ------------

def new(+node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>) -> L.Call:
  L.Call{node, w1, t0, under, root, True{}, L.Runs.none{}, L.Answer.none{}, Tr.Tree.none{}, Tr.Tree.none{}}

# with one free number less
def taken(s: Re.Seen) -> Re.Seen:
  match s:
    case Re.Seen{a, b, c, d, e, f, g, h, i, v1, v2, v3, k}:
      Re.Seen{a, b, c, d, e, f, g, h, i, v1, v2, v3, L.Supply.take(k)}

def taken.shape(s: Re.Seen, -j: U32) -> {Re.shape(taken(s), j) == Re.shape(s, j) : Maybe<&2, L.Shape>}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def taken.others(s: Re.Seen, +x: Nat, +j: U32) -> {Re.others(taken(s), x, j) == Re.others(s, x, j) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def taken.bodies(s: Re.Seen, +j: U32) -> {Re.bodies(taken(s), j) == Re.bodies(s, j) : Nat}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

def taken.views(s: Re.Seen, h: Re.Views(s)) -> Re.Views(taken(s)):
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      h

def taken.spare(s: Re.Seen) -> {Re.spare(taken(s)) == L.Supply.take(Re.spare(s)) : L.Supply}:
  match s:
    case Re.Seen{_, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}

# a sum with one call more
def sum.new(~f: U32 -> L.Call -> Nat, +t: L.Dict(L.Call), +c: U32, +x: L.Call, +n: U32, h: {Tr.Tree.get(~L.Call, t, c) == None{} : Maybe<&2, L.Call>}) -> {I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, x), n) == Nat.add(f(n, x), I.sum(~L.Call, ~f, t, n)) : Nat}:
  Equal.sym(Nat, Nat.add(f(n, x), I.sum(~L.Call, ~f, t, n)), I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, x), n),
    (%h : {Nat.add(f(n, x), I.sum(~L.Call, ~f, t, n)) == Nat.add(To.had(~L.Call, ~f, _, n), I.sum(~L.Call, ~f, Tr.Tree.add(~L.Call, t, c, x), n)) : Nat}; To.add(~L.Call, ~f, t, c, x, n)))

def call.move(+o: Nat, +v: Nat, +x: Nat) -> {Nat.add(v, Nat.add(Nat.add(o, 0n), x)) == Nat.add(o, Nat.add(v, x)) : Nat}:
  Li.eq([o, v, x], Nil{}, Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.a{Li.E.v{0n}, Li.E.k{0n}}, Li.E.v{2n}}}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{1n}, Li.E.v{2n}}}, Unit{}, {==}, {==})

type Cal is Data:
  Cal{s: Re.Seen, t: L.Dict(L.Call), h: Re.Held, c: U32, node: U32, w1: L.Who, t0: U32, under: Maybe<&2, U32>, root: Maybe<&2, U32>}

def cal.know(q: Cal) -> Data:
  match q:
    case Cal{+s, +t, +h, +c, +node, _, _, _, _}:
      K.P2(La.Lags(s, t, h, Nil{}), K.P2({Tr.Tree.get(~L.Call, t, c) == None{} : Maybe<&2, L.Call>}, So(Maybe.is_some(&2, L.Shape, Re.shape(s, node)))))

def cal.goal(q: Cal, +j: U32) -> Data:
  match q:
    case Cal{+s, +t, +h, +c, +node, +w1, +t0, +under, +root}:
      La.Lag.of(taken(s), I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, new(node, w1, t0, under, root)), j), h, [node], j)

def cal.node(+s: Re.Seen, +x: Nat, +h: Re.Held, +node: U32, +j: U32, +hn: So(Maybe.is_some(&2, L.Shape, Re.shape(s, node))), h0: La.Lag.of(s, x, h, Nil{}, j)) -> La.Lag.of(taken(s), Nat.add(Nat.add(I.one_if(U32.is_eq(node, j)), 0n), x), h, [node], j):
  match h0:
    case Tuple{p, q}:
      +o = {I.one_if(U32.is_eq(node, j)) : Nat}
      Tuple{(%Equal.sym(Maybe<&2, L.Shape>, Re.shape(taken(s), j), Re.shape(s, j), taken.shape(s, j)) : La.Lag.is(_, Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(taken(s), Re.owed(h, Nat.add(Nat.add(o, 0n), x), j), j), Nat.add(o, 0n));
          %Equal.sym(Nat, Re.others(taken(s), Re.owed(h, Nat.add(Nat.add(o, 0n), x), j), j), Re.others(s, Re.owed(h, Nat.add(Nat.add(o, 0n), x), j), j), taken.others(s, Re.owed(h, Nat.add(Nat.add(o, 0n), x), j), j)) : La.Lag.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), _, Nat.add(o, 0n));
          %Equal.sym(Nat, Re.owed(h, Nat.add(Nat.add(o, 0n), x), j), Nat.add(o, Re.owed(h, x, j)), call.move(o, I.times(Re.Held.v(h), j), x)) : La.Lag.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, _, j), Nat.add(o, 0n));
          %Equal.sym(Nat, Re.others(s, Nat.add(o, Re.owed(h, x, j)), j), Nat.add(o, Re.others(s, Re.owed(h, x, j), j)), La.others.add(s, o, Re.owed(h, x, j), j)) : La.Lag.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), _, Nat.add(o, 0n));
          more.is(Re.shape(s, j), Tr.Tree.get(~Nat, Re.Held.h(h), j), Re.others(s, Re.owed(h, x, j), j), 0n, o, e => is.node(U32.is_eq(node, j), s, node, j, {==}, hn, e), p)),
        (%Equal.sym(Nat, Re.bodies(taken(s), j), Re.bodies(s, j), taken.bodies(s, j)) : {_ == I.one_if(L.Dict.has(~Nat, Re.Held.h(h), j)) : Nat}; q)}

def cal.each(+q: Cal, +hs: cal.know(q), +j: U32) -> cal.goal(q, j):
  match q hs:
    case Cal{+s, +t, +h, +c, +node, +w1, +t0, +under, +root} Tuple{+a, Tuple{+b, +hn}}:
      %Equal.sym(Nat, I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, c, new(node, w1, t0, under, root)), j), Nat.add(Nat.add(I.one_if(U32.is_eq(node, j)), 0n), I.sum(~L.Call, ~I.call.uses, t, j)), sum.new(~I.call.uses, t, c, new(node, w1, t0, under, root), j, b)) :
        La.Lag.of(taken(s), _, h, [node], j)
      cal.node(s, I.sum(~L.Call, ~I.call.uses, t, j), h, node, j, hn, Ev.out(i => La.Lag.of(s, I.sum(~L.Call, ~I.call.uses, t, i), h, Nil{}, i), a, j))

# the numbers
def inc.nat(+top: U32, h: Su.Fa(U32.is_eq(top, 4294967295))) -> {U32.to_nat(U32.inc(top)) == 1n+U32.to_nat(top) : Nat}:
  %Oi.u32.inc_eq(top) : {U32.to_nat(_) == 1n+U32.to_nat(top) : Nat}
  Oi.u32.inc_nat(top, Su.lt.max(top, h))

def names.take(s: L.Supply, +a: Nat, +b: Nat, e: {b == 1n+a : Nat}, +no: Su.Fa(L.Supply.is_full(s)), h: W.Names.is(s, a)) -> W.Names.is(L.Supply.take(s), b):
  match s:
    case L.Supply{+top, Nil{}}:
      %Equal.sym(Bool, U32.is_eq(top, 4294967295), False{}, no) : {Nat.add(b, 0n) == U32.to_nat(L.Supply.up(_, top)) : Nat}
      %Equal.sym(Nat, U32.to_nat(U32.inc(top)), 1n+U32.to_nat(top), inc.nat(top, no)) : {Nat.add(b, 0n) == _ : Nat}
      %Equal.sym(Nat, b, 1n+a, e) : {Nat.add(_, 0n) == 1n+U32.to_nat(top) : Nat}
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(a, 0n), U32.to_nat(top), h)
    case L.Supply{+top, Con{_, +rest}}:
      %Equal.sym(Nat, b, 1n+a, e) : {Nat.add(_, List.length(&2, U32, rest)) == U32.to_nat(top) : Nat}
      Equal.trans(Nat, 1n+Nat.add(a, List.length(&2, U32, rest)), Nat.add(a, 1n+List.length(&2, U32, rest)), U32.to_nat(top), Equal.sym(Nat, Nat.add(a, 1n+List.length(&2, U32, rest)), 1n+Nat.add(a, List.length(&2, U32, rest)), K.add.succ(a, List.length(&2, U32, rest))), h)

def count.new(+p: Nat, +q: Nat, +p2: Nat, +q2: Nat, +u: Nat, +s: Nat, +o: Nat, a: {p2 == p : Nat}, b: {q2 == Nat.add(u, q) : Nat}, h: Li.Le(Nat.add(p, s), Nat.add(q, o))) -> Li.Le(Nat.add(p2, Nat.add(u, s)), Nat.add(q2, o)):
  Li.le([p, q, p2, q2, u, s, o], [Li.Two{Li.E.v{2n}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.v{4n}, Li.E.v{1n}}, Li.E.v{3n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{5n}}, Li.E.a{Li.E.v{1n}, Li.E.v{6n}}}],
    Li.E.a{Li.E.v{2n}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}, Li.E.a{Li.E.v{3n}, Li.E.v{6n}}, Tuple{Re.le.eq(p2, p, a), Tuple{Re.le.eq(Nat.add(u, q), q2, Equal.sym(Nat, q2, Nat.add(u, q), b)), Tuple{h, Unit{}}}}, {==})

# LAW: the new call c. When it is a part of another one, that does not list it yet
def call(+s: Re.Seen, +t: L.Dict(L.Call), +h: Re.Held, +p: Nat, +o: Nat, +c: U32, +node: U32, +w1: L.Who, +t0: U32, +under: Maybe<&2, U32>, +root: Maybe<&2, U32>, +ec: {L.Supply.next(Re.spare(s)) == c : U32}, +hc: {Tr.Tree.get(~L.Call, t, c) == None{} : Maybe<&2, L.Call>}, +hn: So(Maybe.is_some(&2, L.Shape, Re.shape(s, node))), +no: Su.Fa(L.Supply.is_full(Re.spare(s))), r: Re.Table(s, t, h, p, o)) ->
  La.Behind(taken(s), Tr.Tree.add(~L.Call, t, c, new(node, w1, t0, under, root)), h, Nat.add(I.one_if(Maybe.is_some(&2, U32, under)), p), o, [node]):
  match r:
    case Tuple{+f, Tuple{+b, Tuple{Tuple{ha, hb}, Tuple{+d, e}}}}:
      +x = {new(node, w1, t0, under, root) : L.Call}
      Tuple{Ev.in(~Re.Put, ~Re.Put.fits.know, ~Re.Put.fits.goal, ~Re.Put.fits.each, Re.Put{s, t, h, c, x, x}, Tuple{f, Tuple{Unit{}, Unit{}}}),
        Tuple{Ev.in(~Cal, ~cal.know, ~cal.goal, ~cal.each, Cal{s, t, h, c, node, w1, t0, under, root}, Tuple{Ev.in(~La.Dig, ~La.some.know, ~La.some.goal, ~La.some.each, La.Dig{s, t, h}, b), Tuple{hc, hn}}),
          (%Equal.sym(L.Supply, Re.spare(taken(s)), L.Supply.take(Re.spare(s)), taken.spare(s)) : K.P2(Re.Count(_, Tr.Tree.add(~L.Call, t, c, x), Nat.add(I.one_if(Maybe.is_some(&2, U32, under)), p), o), K.P2(Su.Free(~L.Call, _, Tr.Tree.add(~L.Call, t, c, x)), Re.Views(taken(s))));
            Tuple{Tuple{names.take(Re.spare(s), Re.all(t), Re.all(Tr.Tree.add(~L.Call, t, c, x)), sum.new(~W.one(~L.Call), t, c, x, 0, hc), no, ha),
                count.new(Re.parts(t), Re.parted(t), Re.parts(Tr.Tree.add(~L.Call, t, c, x)), Re.parted(Tr.Tree.add(~L.Call, t, c, x)), I.one_if(Maybe.is_some(&2, U32, under)), p, o, sum.new(~W.call.parts, t, c, x, 0, hc), sum.new(~W.call.is_part, t, c, x, 0, hc), hb)},
              Tuple{(%ec : Su.Free(~L.Call, L.Supply.take(Re.spare(s)), Tr.Tree.add(~L.Call, t, _, x)); Su.take(~L.Call, Re.spare(s), t, x, d, Su.not_full(~L.Call, Re.spare(s), t, d, no))), taken.views(s, e)}})}}
