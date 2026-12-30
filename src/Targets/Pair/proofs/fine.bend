# What the session knows of each table that a run comes to
# ========================================================

import Base
import ../control.bend as C
import ../storage.bend as M
import ../Model/host.bend as H
import ../Model/proofs/host.bend as S
import ./grows.bend as G
import ../../shared/target.bend as T
import ../../shared/reach.bend as R
import ../../../Shared/tree.bend as Tr
import ../../../Shared/tree_nat.bend as Tn
import ../../../Shared/proofs/tree_nat.bend as Tp
import ../../../Shared/proofs/tree_nat_all.bend as Ta
import ../../../Shared/proofs/kit.bend as K

type Slot is Data:
  Slot{index: Nat, base: Nat, size: Nat}

type World is Data:
  World{live: H.Regions(), top: Nat}

# The private bytes of the slot s, with their end, do not touch those of another slot j
def Clear(s: Slot, j: Nat, v: H.Backing) -> Data:
  match s v:
    case Slot{i, +y, n} H.Backing{None{}, _, +z, m}:
      {Bool.or(Nat.is_lt(Nat.add(y, n), z), Bool.or(Nat.is_lt(Nat.add(z, m), y), Nat.is_eq(i, j))) == True{} : Bool}
    case _ H.Backing{Some{_}, _, _, _}:
      Unit

# The private bytes of the slot i are below the top, and clear of each other slot
def Good(w: World, i: Nat, v: H.Backing) -> Data:
  match w v:
    case World{live, top} H.Backing{None{}, _, +y, +n}:
      K.P2({Nat.is_lt(Nat.add(y, n), top) == True{} : Bool}, Ta.All(H.Backing, live, Clear(Slot{i, y, n})))
    case _ H.Backing{Some{_}, _, _, _}:
      Unit

def Table.fine(t: C.Table) -> Data:
  match t:
    case C.Table{+live, _, _, _, top}:
      Ta.All(H.Backing, live, Good(World{live, top}))

def Core.fine(-X: Data, -sized: X -> Data, c: G.Core<X>) -> Data:
  match c:
    case G.Core{M.Plan{roles, _, _, _, _, _}, M.Mail{t, _}}:
      K.P2(Ta.All(X, roles, _ => sized), Table.fine(t))

# Each machine of the plan is Sized, and the private ranges are apart and below the top
def Fine(-X: Data, -sized: X -> Data, e: G.Env(X)) -> Data:
  Core.fine(X, sized, G.Env.core(X, e))

# A drop
# ------

def clear.cut(+live: H.Regions(), +k: Nat, -s: Slot, h: Ta.All(H.Backing, live, Clear(s))) -> Ta.All(H.Backing, Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), Clear(s)):
  Ta.set.all(~H.Backing, live, Clear(s), k, None{}, Unit{}, h)

type Cut is Data:
  Cut{live: H.Regions(), top: Nat, slot: Nat}

def Cut.old(c: Cut, i: Nat, v: H.Backing) -> Data:
  match c:
    case Cut{live, top, _}:
      Good(World{live, top}, i, v)

def Cut.new(c: Cut, i: Nat, v: H.Backing) -> Data:
  match c:
    case Cut{live, top, k}:
      Good(World{Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), top}, i, v)

def cut.good(+c: Cut, -i: Nat, +v: H.Backing, h: Cut.old(c, i, v)) -> Cut.new(c, i, v):
  match c v h:
    case Cut{+live, _, +k} H.Backing{None{}, _, +y, +n} Tuple{lt, all}:
      Tuple{lt, clear.cut(live, k, Slot{i, y, n}, all)}
    case Cut{_, _, _} H.Backing{Some{_}, _, _, _} _:
      Unit{}

def cut.fine(+live: H.Regions(), +top: Nat, +k: Nat, h: Ta.All(H.Backing, live, Good(World{live, top}))) ->
  Ta.All(H.Backing, Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), Good(World{Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{}), top})):
  +cut = Tn.Tree.nat.set(~Maybe<&2, H.Backing>, ~None{}, live, k, None{})
  Ta.set.all(~H.Backing, live, Good(World{cut, top}), k, None{}, Unit{}, Ta.map.all(~H.Backing, ~Cut, ~(c => i => v => Cut.old(c, i, v)), ~(c => i => v => Cut.new(c, i, v)), ~cut.good, live, Cut{live, top, k}, h))

# An issue
# --------

# a new range of a machine
type Own is Data:
  Own{live: H.Regions(), top: Nat, slot: Nat, owner: Nat, stamp: Nat, addr: Nat, size: Nat}

def Own.table(c: Own) -> H.Regions():
  match c:
    case Own{live, _, k, o, g, a, n}:
      Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{Some{o}, g, a, n})

def Own.old(c: Own, i: Nat, v: H.Backing) -> Data:
  match c:
    case Own{live, top, _, _, _, _, _}:
      Good(World{live, top}, i, v)

def Own.new(c: Own, i: Nat, v: H.Backing) -> Data:
  match c:
    case Own{live, top, k, o, g, a, n}:
      Good(World{Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{Some{o}, g, a, n}), top}, i, v)

def own.good(+c: Own, -i: Nat, +v: H.Backing, h: Own.old(c, i, v)) -> Own.new(c, i, v):
  match c v h:
    case Own{+live, _, +k, +o, +g, +a, +l} H.Backing{None{}, _, +y, +n} Tuple{lt, all}:
      Tuple{lt, Ta.set.all(~H.Backing, live, Clear(Slot{i, y, n}), k, Some{H.Backing{Some{o}, g, a, l}}, Tuple{Unit{}, Unit{}}, all)}
    case Own{_, _, _, _, _, _, _} H.Backing{Some{_}, _, _, _} _:
      Unit{}

def own.fine(+live: H.Regions(), +top: Nat, +k: Nat, +o: Nat, +g: Nat, +a: Nat, +n: Nat, h: Ta.All(H.Backing, live, Good(World{live, top}))) ->
  Ta.All(H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{Some{o}, g, a, n}), Good(World{Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{Some{o}, g, a, n}), top})):
  +now = Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{Some{o}, g, a, n})
  Ta.set.all(~H.Backing, live, Good(World{now, top}), k, Some{H.Backing{Some{o}, g, a, n}}, Tuple{Unit{}, Unit{}},
    Ta.map.all(~H.Backing, ~Own, ~(c => i => v => Own.old(c, i, v)), ~(c => i => v => Own.new(c, i, v)), ~own.good, live, Own{live, top, k, o, g, a, n}, h))

# n new private bytes at the top
type New is Data:
  New{live: H.Regions(), top: Nat, slot: Nat, stamp: Nat, size: Nat}

def New.old(c: New, i: Nat, v: H.Backing) -> Data:
  match c:
    case New{live, top, _, _, _}:
      Good(World{live, top}, i, v)

def New.new(c: New, i: Nat, v: H.Backing) -> Data:
  match c:
    case New{live, +top, k, g, +n}:
      Good(World{Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{None{}, g, top, n}), 1n+Nat.add(top, n)}, i, v)

def New.clear(c: New, i: Nat, v: H.Backing) -> Data:
  match c:
    case New{_, top, k, _, n}:
      Clear(Slot{k, top, n}, i, v)

def or.l(+a: Bool, h: {a == True{} : Bool}, -b: Bool) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, a, True{}, h) : {Bool.or(_, b) == True{} : Bool}
  {==}

def or.r(+a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  %Equal.sym(Bool, b, True{}, h) : {Bool.or(a, _) == True{} : Bool}
  K.or.t(a)

def new.good(+c: New, -i: Nat, +v: H.Backing, h: New.old(c, i, v)) -> New.new(c, i, v):
  match c v h:
    case New{+live, +top, +k, +g, +l} H.Backing{None{}, _, +y, +n} Tuple{+lt, all}:
      Tuple{K.lt.le.lt(Nat.add(y, n), top, 1n+Nat.add(top, l), lt, K.le.succ(top, Nat.add(top, l), K.le.add(top, l))),
        Ta.set.all(~H.Backing, live, Clear(Slot{i, y, n}), k, Some{H.Backing{None{}, g, top, l}},
          Tuple{or.l(Nat.is_lt(Nat.add(y, n), top), lt, Bool.or(Nat.is_lt(Nat.add(top, l), y), Nat.is_eq(i, k))), Unit{}}, all)}
    case New{_, _, _, _, _} H.Backing{Some{_}, _, _, _} _:
      Unit{}

def new.clear(+c: New, -i: Nat, +v: H.Backing, h: New.old(c, i, v)) -> New.clear(c, i, v):
  match c v h:
    case New{_, +top, +k, _, +l} H.Backing{None{}, _, +y, +n} Tuple{+lt, _}:
      or.r(Nat.is_lt(Nat.add(top, l), y), Bool.or(Nat.is_lt(Nat.add(y, n), top), Nat.is_eq(k, i)), or.l(Nat.is_lt(Nat.add(y, n), top), lt, Nat.is_eq(k, i)))
    case New{_, _, _, _, _} H.Backing{Some{_}, _, _, _} _:
      Unit{}

def new.fine(+live: H.Regions(), +top: Nat, +k: Nat, +g: Nat, +n: Nat, +h: Ta.All(H.Backing, live, Good(World{live, top}))) ->
  Ta.All(H.Backing, Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{None{}, g, top, n}), Good(World{Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{None{}, g, top, n}), 1n+Nat.add(top, n)})):
  +now = Tn.Tree.nat.add(~H.Backing, live, k, H.Backing{None{}, g, top, n})
  Ta.set.all(~H.Backing, live, Good(World{now, 1n+Nat.add(top, n)}), k, Some{H.Backing{None{}, g, top, n}},
    Tuple{Tuple{K.lt.next(Nat.add(top, n)), Ta.set.all(~H.Backing, live, Clear(Slot{k, top, n}), k, Some{H.Backing{None{}, g, top, n}},
      Tuple{or.r(Nat.is_lt(Nat.add(top, n), top), Bool.or(Nat.is_lt(Nat.add(top, n), top), Nat.is_eq(k, k)), or.r(Nat.is_lt(Nat.add(top, n), top), Nat.is_eq(k, k), K.eq.refl(k))), Unit{}},
      Ta.map.all(~H.Backing, ~New, ~(c => i => v => New.old(c, i, v)), ~(c => i => v => New.clear(c, i, v)), ~new.clear, live, New{live, top, k, g, n}, h))}, Unit{}},
    Ta.map.all(~H.Backing, ~New, ~(c => i => v => New.old(c, i, v)), ~(c => i => v => New.new(c, i, v)), ~new.good, live, New{live, top, k, g, n}, h))

def Issued.fine(i: C.Issued) -> Data:
  match i:
    case C.Issued{t, _}:
      Table.fine(t)

def issue.fine(t: C.Table, o: Maybe<&2, Nat>, +a: Nat, +n: Nat, h: Table.fine(t)) -> Issued.fine(C.Table.issue(t, o, a, n)):
  match t o:
    case C.Table{+live, Nil{}, +next, +stamp, +top} None{}:
      new.fine(live, top, next, stamp, n, h)
    case C.Table{+live, Con{+k, _}, _, +stamp, +top} None{}:
      new.fine(live, top, k, stamp, n, h)
    case C.Table{+live, Nil{}, +next, +stamp, +top} Some{+j}:
      own.fine(live, top, next, j, stamp, a, n, h)
    case C.Table{+live, Con{+k, _}, _, +stamp, +top} Some{+j}:
      own.fine(live, top, k, j, stamp, a, n, h)

def issued.fine(-X: Data, -sized: X -> Data, p: M.Plan<X, T.Bytes()>, i: C.Issued, a: Nat, m: Tr.Tree<Maybe<&2, T.Bytes()>>, body: Maybe<&2, T.Bytes()>, hp: Core.fine(X, sized, G.Core{p, M.Mail{C.Table.new(), Tr.Tree.none{}}}), h: Issued.fine(i)) ->
  Core.fine(X, sized, G.Core.issued(X, p, i, a, m, body)):
  match p i body hp:
    case M.Plan{_, _, _, _, _, _} C.Issued{_, _} None{} Tuple{roles, _}:
      Tuple{roles, h}
    case M.Plan{_, _, _, _, _, _} C.Issued{_, _} Some{_} Tuple{roles, _}:
      Tuple{roles, h}

def put.fine(-X: Data, -sized: X -> Data, c: G.Core<X>, p: G.Put, h: Core.fine(X, sized, c)) -> Core.fine(X, sized, G.Core.put(X, c, p)):
  match c p h:
    case G.Core{M.Plan{r, a1, a2, a3, a4, a5}, M.Mail{+t, m}} G.Put{+o, +a, +n, body} Tuple{roles, ht}:
      issued.fine(X, sized, M.Plan{r, a1, a2, a3, a4, a5}, C.Table.issue(t, o, a, n), C.Table.dest(t), m, body, Tuple{roles, Unit{}}, issue.fine(t, o, a, n, ht))

def grows.fine(ps: List<&2, G.Put>, -X: Data, -sized: X -> Data, -ok: G.Put -> Data, +c: G.Core<X>, -g: G.Core<X>, hs: G.Grows(X, ps, ok, c, g), h: Core.fine(X, sized, c)) -> Core.fine(X, sized, g):
  match ps hs:
    case Nil{} eq:
      %eq : Core.fine(X, sized, _)
      h
    case Con{+p, rest} Tuple{_, more}:
      grows.fine(rest, X, sized, ok, G.Core.put(X, c, p), g, more, put.fine(X, sized, c, p, h))

# The first environment
# ---------------------

def roles.fine(~X: Data, -sized: X -> Data, +a: X, +b: Maybe<&2, X>, ha: sized(a), hb: Ta.Holds(X, b, sized)) -> Ta.All(X, M.roles(~X, a, b), _ => sized):
  Ta.set.all(~X, Tn.Tree.nat.add(~X, Tr.Tree.none{}, 0n, a), _ => sized, 1n, b, hb, Ta.set.all(~X, Tr.Tree.none{}, _ => sized, 0n, Some{a}, Tuple{ha, Unit{}}, Unit{}))

# LAW: Fine holds at the start of a pair of machines that are Sized
def pair.fine(~X: Data, -sized: X -> Data, +a: X, +b: Maybe<&2, X>, l: R.Links, p: H.Policy, ordinary: X, fuel: Nat, i: T.Bytes(), rs: List<&2, T.Bytes()>, ha: sized(a), hb: Ta.Holds(X, b, sized)) ->
  Fine(X, sized, M.pair(~X, ~T.Bytes(), a, b, l, p, ordinary, fuel, i, rs)):
  Tuple{roles.fine(~X, sized, a, b, ha, hb), Unit{}}

# LAW: and of a pair with a third machine
def nested.fine(~X: Data, -sized: X -> Data, +a: X, +b: Maybe<&2, X>, +c: Maybe<&2, X>, l: R.Links, p: H.Policy, m: R.Links, q: H.Policy, ordinary: X, fuel: Nat, i: T.Bytes(), rs: List<&2, T.Bytes()>,
  ha: sized(a), hb: Ta.Holds(X, b, sized), hc: Ta.Holds(X, c, sized)) ->
  Fine(X, sized, M.nested(~X, ~T.Bytes(), a, b, c, l, p, m, q, ordinary, fuel, i, rs)):
  Tuple{Ta.set.all(~X, M.roles(~X, a, b), _ => sized, 2n, c, hc, roles.fine(~X, sized, a, b, ha, hb)), Unit{}}
