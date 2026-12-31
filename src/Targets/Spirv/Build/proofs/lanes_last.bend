# lanes: the memory of the first lane stays the last one
# ======================================================
#
# S.Cells.last after a lane has changed its memory (lanes_pieces.bend, change). A helper stays in its spans, which are before the old space of the first lane. The first lane moves its old
# space only on, and what it shows and leaves is before the new start of it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_fresh.bend as Fr

def Bel(ps: H.Spots(), +a: Nat) -> Data:
  S.Spots.below(ps, a)

def bel.app(xs: H.Spots(), +ys: H.Spots(), +a: Nat, h: Bel(xs, a), g: Bel(ys, a)) -> Bel(Ap.app(xs, ys), a):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, bel.app(rest, ys, a, t, g))

def bel.left(xs: H.Spots(), +ys: H.Spots(), +a: Nat, h: Bel(Ap.app(xs, ys), a)) -> Bel(xs, a):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{c, t}:
      (c, bel.left(rest, ys, a, t))

def bel.right(xs: H.Spots(), +ys: H.Spots(), +a: Nat, h: Bel(Ap.app(xs, ys), a)) -> Bel(ys, a):
  match xs h:
    case Nil{} g:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{_, t}:
      bel.right(rest, ys, a, t)

def bel.up(ps: H.Spots(), +a: Nat, +b: Nat, +le: Gc.Le(a, b), h: Bel(ps, a)) -> Bel(ps, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +n}, rest} Tuple{c, t}:
      (K.le.trans(Nat.add(x, n), a, b, c, le), bel.up(rest, a, b, le, t))

def bel.one(+a: Nat, +n: Nat, +x: Nat, +k: Nat, +b: Nat, r: Gc.Le(Nat.add(n, a), Nat.add(k, x)), c: Gc.Le(Nat.add(x, k), b)) -> Gc.Le(Nat.add(a, n), b):
  L.lin([a, n, x, k, b], L.P{L.V{0n}, L.V{1n}}, L.V{4n}, [L.F{L.P{L.V{1n}, L.V{0n}}, L.P{L.V{3n}, L.V{2n}}}, L.F{L.P{L.V{2n}, L.V{3n}}, L.V{4n}}], (r, (c, Unit{})), {==})

def bel.in(qs: H.Spots(), +a: Nat, +n: Nat, +b: Nat, g: S.In(qs, a, n), h: Bel(qs, b)) -> Gc.Le(Nat.add(a, n), b):
  match qs g h:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +k}, _} Inl{Tuple{_, r}} Tuple{c, _}:
      bel.one(a, n, x, k, b, r, c)
    case Con{Gc.Spot{_, _}, rest} Inr{t} Tuple{_, u}:
      bel.in(rest, a, n, b, t, u)

def bel.cover(ps: H.Spots(), +qs: H.Spots(), +b: Nat, g: P.Cover(ps, qs), +h: Bel(qs, b)) -> Bel(ps, b):
  match ps g:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{c, t}:
      (bel.in(qs, a, n, b, c, h), bel.cover(rest, qs, b, t, h))

# The lanes behind the first one
# ------------------------------

def of.pick(b: Bool, +rest: List<&2, S.Lane>, +l: Nat, +s0: S.Space, +s: S.Space, +y: Rt.Layout, +a: Nat, e: Ap.Next(rest, l, s0, s, b), h: Bel(S.Space.spans(y, s0), a), ih: Ap.Of(rest, l, s) -> Bel(S.Space.spans(y, s), a)) -> Bel(S.Space.spans(y, s), a):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : Bel(S.Space.spans(y, _), a)
      h
    case False{}:
      ih(e)

def bel.of(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +y: Rt.Layout, +a: Nat, e: Ap.Of(ss, l, s), +h: Bel(P.Spans(ss, y), a)) -> Bel(S.Space.spans(y, s), a):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Bel(S.Space.spans(y, s), a), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      of.pick(Nat.is_eq(k, l), rest, l, s0, s, y, a, e, bel.left(S.Space.spans(y, s0), P.Spans(rest, y), a, h), f => bel.of(rest, l, s, y, a, f, bel.right(S.Space.spans(y, s0), P.Spans(rest, y), a, h)))

def put.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, +put: List<&2, S.Lane>, +y: Rt.Layout, +a: Nat, n: Bel(S.Space.spans(y, s), a), o: Bel(S.Space.spans(y, s0), a), t: Bel(P.Spans(rest, y), a), u: Bel(P.Spans(put, y), a)) ->
  Bel(P.Spans(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, put}), y), a):
  match b:
    case True{}:
      bel.app(S.Space.spans(y, s), P.Spans(rest, y), a, n, t)
    case False{}:
      bel.app(S.Space.spans(y, s0), P.Spans(put, y), a, o, u)

def bel.put(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +y: Rt.Layout, +a: Nat, +n: Bel(S.Space.spans(y, s), a), +h: Bel(P.Spans(ss, y), a)) -> Bel(P.Spans(P.Lanes.put(ss, l, s), y), a):
  match ss:
    case Nil{}:
      bel.app(S.Space.spans(y, s), Nil{}, a, n, Unit{})
    case Con{S.Lane{+k, +s0}, +rest}:
      +t = bel.right(S.Space.spans(y, s0), P.Spans(rest, y), a, h)
      put.pick(Nat.is_eq(k, l), k, l, s0, s, rest, P.Lanes.put(rest, l, s), y, a, n, bel.left(S.Space.spans(y, s0), P.Spans(rest, y), a, h), t, bel.put(rest, l, s, y, a, n, t))

def helper.go(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +rest: List<&2, S.Lane>, +l: Nat, +s: S.Space, +cs: H.Spots(), +ns: H.Spots(), +a: Nat, +q: Bel(cs, a), +r: Bel(ns, a), +n: Bel(S.Space.spans(y, s), a),
  h1: Bel(shown, a), h2: Bel(notes, a), h3: Bel(P.Spans(rest, y), a)) -> Gc.And(Bel(Ap.app(cs, shown), a), Gc.And(Bel(Ap.app(ns, notes), a), Bel(P.Spans(P.Lanes.put(rest, l, s), y), a))):
  (bel.app(cs, shown, a, q, h1), (bel.app(ns, notes, a, r, h2), bel.put(rest, l, s, y, a, n, h3)))

def of.rest(+k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, z: {k == 0n : Nat}, ne: {Nat.is_eq(0n, l) == False{} : Bool}, e: Ap.Next(rest, l, s0, s, Nat.is_eq(k, l))) -> Ap.Of(rest, l, s):
  %ne : Ap.Next(rest, l, s0, s, _)
  %z : Ap.Next(rest, l, s0, s, Nat.is_eq(_, l))
  e

# LAW: a lane that is not the first one changes its memory in its own spans
def helper(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +s2: S.Space, +cs: H.Spots(), +ns: H.Spots(), +ne: {Nat.is_eq(0n, l) == False{} : Bool}, +e: Ap.Of(ss, l, s),
  +a: P.Cover(cs, S.Space.spans(y, s)), +b: P.Cover(ns, S.Space.spans(y, s)), +c: P.Cover(S.Space.spans(y, s2), S.Space.spans(y, s)), h: S.Cells.last(y, shown, notes, ss)) -> S.Cells.last(y, Ap.app(cs, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)):
  match ss h:
    case Nil{} x:
      match x:
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} Tuple{+z, Tuple{h1, Tuple{h2, +h3}}}:
      +s0 = {S.Space{start, lim, base, old, r, lay} : S.Space}
      +o = bel.of(rest, l, s, y, old, of.rest(k, l, s0, s, rest, z, ne, e), h3)
      %Equal.sym(Nat, k, 0n, z) : S.Cells.last(y, Ap.app(cs, shown), Ap.app(ns, notes), P.Lanes.put(Con{S.Lane{_, s0}, rest}, l, s2))
      %Equal.sym(Bool, Nat.is_eq(0n, l), False{}, ne) : S.Cells.last(y, Ap.app(cs, shown), Ap.app(ns, notes), Bool.pick(List<&2, S.Lane>, _, Con{S.Lane{l, s2}, rest}, Con{S.Lane{0n, s0}, P.Lanes.put(rest, l, s2)}))
      ({==}, helper.go(y, shown, notes, rest, l, s2, cs, ns, old, bel.cover(cs, S.Space.spans(y, s), old, a, o), bel.cover(ns, S.Space.spans(y, s), old, b, o), bel.cover(S.Space.spans(y, s2), S.Space.spans(y, s), old, c, o), h1, h2, h3))

def first.of(+k: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, z: {k == 0n : Nat}, e: Ap.Next(rest, 0n, s0, s, Nat.is_eq(k, 0n))) -> {s0 == s : S.Space}:
  K.some.inj(S.Space, s0, s, (%z : Ap.Next(rest, 0n, s0, s, Nat.is_eq(_, 0n)); e))

def first.is(+y: Rt.Layout, +ps: H.Spots(), +qs: H.Spots(), +rest: List<&2, S.Lane>, s2: S.Space, h: Gc.And(Bel(ps, Ap.Space.old(s2)), Gc.And(Bel(qs, Ap.Space.old(s2)), Bel(P.Spans(rest, y), Ap.Space.old(s2))))) -> S.Cells.last(y, ps, qs, Con{S.Lane{0n, s2}, rest}):
  match s2:
    case S.Space{_, _, _, _, _, _}:
      ({==}, h)

# LAW: the first lane moves its old space on, and all that it shows and leaves is before the new start of it
def first(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +cs: H.Spots(), +ns: H.Spots(), e: Ap.Of(ss, 0n, s), le: Gc.Le(Ap.Space.old(s), Ap.Space.old(s2)),
  a: Bel(cs, Ap.Space.old(s2)), b: Bel(ns, Ap.Space.old(s2)), h: S.Cells.last(y, shown, notes, ss)) -> S.Cells.last(y, Ap.app(cs, shown), Ap.app(ns, notes), P.Lanes.put(ss, 0n, s2)):
  match ss h:
    case Nil{} x:
      match x:
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} Tuple{+z, Tuple{h1, Tuple{h2, h3}}}:
      +s0 = {S.Space{start, lim, base, old, r, lay} : S.Space}
      +o = Ap.Space.old(s2)
      +up = {(%Equal.sym(S.Space, s0, s, first.of(k, s0, s, rest, z, e)) : Gc.Le(Ap.Space.old(_), o); le) : Gc.Le(old, o)}
      %Equal.sym(Nat, k, 0n, z) : S.Cells.last(y, Ap.app(cs, shown), Ap.app(ns, notes), P.Lanes.put(Con{S.Lane{_, s0}, rest}, 0n, s2))
      first.is(y, Ap.app(cs, shown), Ap.app(ns, notes), rest, s2, (bel.app(cs, shown, o, a, bel.up(shown, old, o, up, h1)), (bel.app(ns, notes, o, b, bel.up(notes, old, o, up, h2)), bel.up(P.Spans(rest, y), old, o, up, h3))))

# What the laws of lanes_fresh.bend ask for the first lane
# --------------------------------------------------------

def below.of(ps: H.Spots(), +a: Nat, h: Bel(ps, a)) -> Fr.Below(ps, a):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +n}, rest} Tuple{c, t}:
      ((%K.add.comm(x, n) : Gc.Le(_, a); c), below.of(rest, a, t))

# LAW: all but the memory of the first lane lies before its old space
def last(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), ss: List<&2, S.Lane>, +s: S.Space, e: Ap.Of(ss, 0n, s), h: S.Cells.last(y, shown, notes, ss)) -> Fr.Last(y, shown, notes, ss, 0n, Ap.Space.old(s)):
  match ss h:
    case Nil{} x:
      match x:
    case Con{S.Lane{+k, S.Space{+start, +lim, +base, +old, +r, +lay}}, +rest} Tuple{+z, Tuple{h1, Tuple{h2, h3}}}:
      +s0 = {S.Space{start, lim, base, old, r, lay} : S.Space}
      %first.of(k, s0, s, rest, z, e) : Fr.Last(y, shown, notes, Con{S.Lane{k, s0}, rest}, 0n, Ap.Space.old(_))
      %Equal.sym(Nat, k, 0n, z) : Fr.Last(y, shown, notes, Con{S.Lane{_, s0}, rest}, 0n, old)
      (below.of(shown, old, h1), (below.of(notes, old, h2), below.of(P.Spans(rest, y), old, h3)))
