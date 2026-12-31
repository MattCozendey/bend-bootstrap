# The sum over a tree after a change
# ==================================
#
# f: what a value adds. What was at the number goes, and what comes there is added.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/path.bend as Pt
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/tree.bend as Tp
import ../../link.bend as L
import ./inv.bend as I

def MV(-A: Data) -> Data:
  Maybe<&2, A>

# what is at a number
def had(~A: Data, ~f: U32 -> A -> Nat, m: Maybe<&2, A>, +n: U32) -> Nat:
  match m:
    case Some{x}:
      f(n, x)
    case None{}:
      0n

# a part of a sum changes
def up.lo(+y: Nat, +f: Nat, +a: Nat, +b: Nat, +w: Nat, +a2: Nat, h: {Nat.add(f, a) == Nat.add(w, a2) : Nat}) -> {Nat.add(f, Nat.add(y, Nat.add(a, b))) == Nat.add(w, Nat.add(y, Nat.add(a2, b))) : Nat}:
  Li.eq([y, f, a, b, w, a2], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{2n}}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}],
    Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{5n}, Li.E.v{3n}}}}, Tuple{h, Unit{}}, {==}, {==})

def up.hi(+y: Nat, +f: Nat, +a: Nat, +b: Nat, +w: Nat, +b2: Nat, h: {Nat.add(f, b) == Nat.add(w, b2) : Nat}) -> {Nat.add(f, Nat.add(y, Nat.add(a, b))) == Nat.add(w, Nat.add(y, Nat.add(a, b2))) : Nat}:
  Li.eq([y, f, a, b, w, b2], [Li.Two{Li.E.a{Li.E.v{1n}, Li.E.v{3n}}, Li.E.a{Li.E.v{4n}, Li.E.v{5n}}}],
    Li.E.a{Li.E.v{1n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{3n}}}}, Li.E.a{Li.E.v{4n}, Li.E.a{Li.E.v{0n}, Li.E.a{Li.E.v{2n}, Li.E.v{5n}}}}, Tuple{h, Unit{}}, {==}, {==})

def node(~A: Data, ~f: U32 -> A -> Nat, x: Maybe<&2, A>, -lo: L.Dict(A), -hi: L.Dict(A), +n: U32) ->
  {I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n) == Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n))) : Nat}:
  match x:
    case Some{_}:
      {==}
    case None{}:
      {==}

# Something comes
# ---------------

def set.none(~A: Data, ~f: U32 -> A -> Nat, w: Pt.Path, +x: A, +n: U32) -> {I.sum(~A, ~f, Tp.set(MV(A), w, Tr.Tree.none{}, Some{x}, None{}), n) == f(n, x) : Nat}:
  match w:
    case Pt.Path.here{}:
      K.add.zero(f(n, x))
    case Pt.Path.lo{+r}:
      Equal.trans(Nat, Nat.add(I.sum(~A, ~f, Tp.set(MV(A), r, Tr.Tree.none{}, Some{x}, None{}), n), 0n), I.sum(~A, ~f, Tp.set(MV(A), r, Tr.Tree.none{}, Some{x}, None{}), n), f(n, x),
        K.add.zero(I.sum(~A, ~f, Tp.set(MV(A), r, Tr.Tree.none{}, Some{x}, None{}), n)), set.none(~A, ~f, r, x, n))
    case Pt.Path.hi{+r}:
      set.none(~A, ~f, r, x, n)

def set.from_none(~A: Data, ~f: U32 -> A -> Nat, +w: Pt.Path, +x: A, +n: U32) ->
  {Nat.add(f(n, x), 0n) == I.sum(~A, ~f, Tp.set(MV(A), w, Tr.Tree.none{}, Some{x}, None{}), n) : Nat}:
  Equal.trans(Nat, Nat.add(f(n, x), 0n), f(n, x), I.sum(~A, ~f, Tp.set(MV(A), w, Tr.Tree.none{}, Some{x}, None{}), n), K.add.zero(f(n, x)),
    Equal.sym(Nat, I.sum(~A, ~f, Tp.set(MV(A), w, Tr.Tree.none{}, Some{x}, None{}), n), f(n, x), set.none(~A, ~f, w, x, n)))

def look.at(-A: Data, w: Pt.Path, t: L.Dict(A)) -> Maybe<&2, A>:
  Tp.at(MV(A), w, t, None{})

def look.set(-A: Data, w: Pt.Path, t: L.Dict(A), x: A) -> L.Dict(A):
  Tp.set(MV(A), w, t, Some{x}, None{})

def set.sum(~A: Data, ~f: U32 -> A -> Nat, w: Pt.Path, t: L.Dict(A), +x: A, +n: U32) ->
  {Nat.add(f(n, x), I.sum(~A, ~f, t, n)) == Nat.add(had(~A, ~f, look.at(A, w, t), n), I.sum(~A, ~f, look.set(A, w, t, x), n)) : Nat}:
  match w t:
    case Pt.Path.here{} Tr.Tree.none{}:
      {==}
    case Pt.Path.lo{+r} Tr.Tree.none{}:
      set.from_none(~A, ~f, Pt.Path.lo{r}, x, n)
    case Pt.Path.hi{+r} Tr.Tree.none{}:
      set.from_none(~A, ~f, Pt.Path.hi{r}, x, n)
    case Pt.Path.here{} Tr.Tree.node{None{}, _, _}:
      {==}
    case Pt.Path.here{} Tr.Tree.node{Some{+y}, +lo, +hi}:
      K.add.swap(f(n, y), f(n, x), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n)))
    case Pt.Path.lo{+r} Tr.Tree.node{None{}, +lo, +hi}:
      up.lo(0n, f(n, x), I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n), had(~A, ~f, look.at(A, r, lo), n), I.sum(~A, ~f, look.set(A, r, lo, x), n), set.sum(~A, ~f, r, lo, x, n))
    case Pt.Path.lo{+r} Tr.Tree.node{Some{+y}, +lo, +hi}:
      up.lo(f(n, y), f(n, x), I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n), had(~A, ~f, look.at(A, r, lo), n), I.sum(~A, ~f, look.set(A, r, lo, x), n), set.sum(~A, ~f, r, lo, x, n))
    case Pt.Path.hi{+r} Tr.Tree.node{None{}, +lo, +hi}:
      up.hi(0n, f(n, x), I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n), had(~A, ~f, look.at(A, r, hi), n), I.sum(~A, ~f, look.set(A, r, hi, x), n), set.sum(~A, ~f, r, hi, x, n))
    case Pt.Path.hi{+r} Tr.Tree.node{Some{+y}, +lo, +hi}:
      up.hi(f(n, y), f(n, x), I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n), had(~A, ~f, look.at(A, r, hi), n), I.sum(~A, ~f, look.set(A, r, hi, x), n), set.sum(~A, ~f, r, hi, x, n))

# Something goes
# --------------

def join.sum(~A: Data, ~f: U32 -> A -> Nat, x: Maybe<&2, A>, lo: L.Dict(A), hi: L.Dict(A), +n: U32) ->
  {I.sum(~A, ~f, Tr.Tree.join(A, x, lo, hi), n) == Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n))) : Nat}:
  match x lo hi:
    case None{} Tr.Tree.none{} Tr.Tree.none{}:
      {==}
    case None{} Tr.Tree.none{} Tr.Tree.node{_, _, _}:
      {==}
    case None{} Tr.Tree.node{_, _, _} _:
      {==}
    case Some{_} _ _:
      {==}

def cut.lo(~A: Data, ~f: U32 -> A -> Nat, +x: Maybe<&2, A>, +lo: L.Dict(A), +hi: L.Dict(A), +lo2: L.Dict(A), +w: Nat, +n: U32, h: {I.sum(~A, ~f, lo, n) == Nat.add(w, I.sum(~A, ~f, lo2, n)) : Nat}) ->
  {I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n) == Nat.add(w, I.sum(~A, ~f, Tr.Tree.join(A, x, lo2, hi), n)) : Nat}:
  %Equal.sym(Nat, I.sum(~A, ~f, Tr.Tree.join(A, x, lo2, hi), n), Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo2, n), I.sum(~A, ~f, hi, n))), join.sum(~A, ~f, x, lo2, hi, n)) :
    {I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n) == Nat.add(w, _) : Nat}
  Equal.trans(Nat, I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n), Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n))),
    Nat.add(w, Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo2, n), I.sum(~A, ~f, hi, n)))), node(~A, ~f, x, lo, hi, n),
    up.lo(had(~A, ~f, x, n), 0n, I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n), w, I.sum(~A, ~f, lo2, n), h))

def cut.hi(~A: Data, ~f: U32 -> A -> Nat, +x: Maybe<&2, A>, +lo: L.Dict(A), +hi: L.Dict(A), +hi2: L.Dict(A), +w: Nat, +n: U32, h: {I.sum(~A, ~f, hi, n) == Nat.add(w, I.sum(~A, ~f, hi2, n)) : Nat}) ->
  {I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n) == Nat.add(w, I.sum(~A, ~f, Tr.Tree.join(A, x, lo, hi2), n)) : Nat}:
  %Equal.sym(Nat, I.sum(~A, ~f, Tr.Tree.join(A, x, lo, hi2), n), Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi2, n))), join.sum(~A, ~f, x, lo, hi2, n)) :
    {I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n) == Nat.add(w, _) : Nat}
  Equal.trans(Nat, I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n), Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n))),
    Nat.add(w, Nat.add(had(~A, ~f, x, n), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi2, n)))), node(~A, ~f, x, lo, hi, n),
    up.hi(had(~A, ~f, x, n), 0n, I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n), w, I.sum(~A, ~f, hi2, n), h))

def cut.here(~A: Data, ~f: U32 -> A -> Nat, +x: Maybe<&2, A>, +lo: L.Dict(A), +hi: L.Dict(A), +n: U32) ->
  {I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n) == Nat.add(had(~A, ~f, x, n), I.sum(~A, ~f, Tr.Tree.join(A, None{}, lo, hi), n)) : Nat}:
  %Equal.sym(Nat, I.sum(~A, ~f, Tr.Tree.join(A, None{}, lo, hi), n), Nat.add(I.sum(~A, ~f, lo, n), I.sum(~A, ~f, hi, n)), join.sum(~A, ~f, None{}, lo, hi, n)) :
    {I.sum(~A, ~f, Tr.Tree.node{x, lo, hi}, n) == Nat.add(had(~A, ~f, x, n), _) : Nat}
  node(~A, ~f, x, lo, hi, n)

def cut.sum(~A: Data, ~f: U32 -> A -> Nat, w: Pt.Path, t: L.Dict(A), +n: U32) -> {I.sum(~A, ~f, t, n) == Nat.add(had(~A, ~f, look.at(A, w, t), n), I.sum(~A, ~f, Tp.cut(A, w, t), n)) : Nat}:
  match w t:
    case Pt.Path.here{} Tr.Tree.none{}:
      {==}
    case Pt.Path.lo{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.hi{_} Tr.Tree.none{}:
      {==}
    case Pt.Path.here{} Tr.Tree.node{+x, +lo, +hi}:
      cut.here(~A, ~f, x, lo, hi, n)
    case Pt.Path.lo{+r} Tr.Tree.node{+x, +lo, +hi}:
      cut.lo(~A, ~f, x, lo, hi, Tp.cut(A, r, lo), had(~A, ~f, look.at(A, r, lo), n), n, cut.sum(~A, ~f, r, lo, n))
    case Pt.Path.hi{+r} Tr.Tree.node{+x, +lo, +hi}:
      cut.hi(~A, ~f, x, lo, hi, Tp.cut(A, r, hi), had(~A, ~f, look.at(A, r, hi), n), n, cut.sum(~A, ~f, r, hi, n))

# By a number
# -----------

def add(~A: Data, ~f: U32 -> A -> Nat, +t: L.Dict(A), +k: U32, +x: A, +n: U32) ->
  {Nat.add(f(n, x), I.sum(~A, ~f, t, n)) == Nat.add(had(~A, ~f, Tr.Tree.get(~A, t, k), n), I.sum(~A, ~f, Tr.Tree.add(~A, t, k, x), n)) : Nat}:
  +w = Tp.way(Nu.n33(), k)
  %Equal.sym(MV(A), Tr.Tree.at(~MV(A), ~None{}, t, k), Tp.at(MV(A), w, t, None{}), Tp.at.of(~MV(A), ~None{}, t, k)) :
    {Nat.add(f(n, x), I.sum(~A, ~f, t, n)) == Nat.add(had(~A, ~f, _, n), I.sum(~A, ~f, Tr.Tree.add(~A, t, k, x), n)) : Nat}
  %Equal.sym(L.Dict(A), Tr.Tree.set(~MV(A), ~None{}, t, k, Some{x}), Tp.set(MV(A), w, t, Some{x}, None{}), Tp.set.of(~MV(A), ~None{}, t, k, Some{x})) :
    {Nat.add(f(n, x), I.sum(~A, ~f, t, n)) == Nat.add(had(~A, ~f, Tp.at(MV(A), w, t, None{}), n), I.sum(~A, ~f, _, n)) : Nat}
  set.sum(~A, ~f, w, t, x, n)

def del(~A: Data, ~f: U32 -> A -> Nat, +t: L.Dict(A), +k: U32, +n: U32) ->
  {I.sum(~A, ~f, t, n) == Nat.add(had(~A, ~f, Tr.Tree.get(~A, t, k), n), I.sum(~A, ~f, Tr.Tree.del(~A, t, k), n)) : Nat}:
  +w = Tp.way(Nu.n33(), k)
  %Equal.sym(MV(A), Tr.Tree.at(~MV(A), ~None{}, t, k), Tp.at(MV(A), w, t, None{}), Tp.at.of(~MV(A), ~None{}, t, k)) :
    {I.sum(~A, ~f, t, n) == Nat.add(had(~A, ~f, _, n), I.sum(~A, ~f, Tr.Tree.del(~A, t, k), n)) : Nat}
  %Equal.sym(L.Dict(A), Tr.Tree.del(~A, t, k), Tp.cut(A, w, t), Tp.del.is(~A, Nu.n32(), t, k, Tp.small(k))) :
    {I.sum(~A, ~f, t, n) == Nat.add(had(~A, ~f, Tp.at(MV(A), w, t, None{}), n), I.sum(~A, ~f, _, n)) : Nat}
  cut.sum(~A, ~f, w, t, n)

# Uses with real types, so that our solver checks the templates above
def real.add(+t: L.Dict(L.Call), +k: U32, +x: L.Call, +n: U32) ->
  {Nat.add(I.call.uses(n, x), I.sum(~L.Call, ~I.call.uses, t, n)) == Nat.add(had(~L.Call, ~I.call.uses, Tr.Tree.get(~L.Call, t, k), n), I.sum(~L.Call, ~I.call.uses, Tr.Tree.add(~L.Call, t, k, x), n)) : Nat}:
  add(~L.Call, ~I.call.uses, t, k, x, n)

def real.del(+t: L.Dict(L.Call), +k: U32, +n: U32) ->
  {I.sum(~L.Call, ~I.call.uses, t, n) == Nat.add(had(~L.Call, ~I.call.uses, Tr.Tree.get(~L.Call, t, k), n), I.sum(~L.Call, ~I.call.uses, Tr.Tree.del(~L.Call, t, k), n)) : Nat}:
  del(~L.Call, ~I.call.uses, t, k, n)
