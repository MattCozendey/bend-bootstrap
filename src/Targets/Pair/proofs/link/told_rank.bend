# How deep a new call is
# ======================
#
# A call that is not there yet gets its rank, and no clause sees it.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../../Shared/proofs/tree.bend as Tp
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as Q
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./gets.bend as Ge
import ./atoms.bend as At

def So(b: Bool) -> Data:
  {b == True{} : Bool}

def raise(g: I.Ranks(), +c: U32, +r: Nat) -> I.Ranks():
  Tr.Tree.add(~Nat, g, c, r)

def other(+g: I.Ranks(), +c: U32, +r: Nat, +j: U32, h: {U32.is_eq(c, j) == False{} : Bool}) -> {I.rank(raise(g, c, r), j) == I.rank(g, j) : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, z => Maybe.default(&2, Nat, z, 0n), Tr.Tree.get(~Nat, raise(g, c, r), j), Tr.Tree.get(~Nat, g, j), Tp.get.other(~Nat, g, c, j, r, h))

def own(+g: I.Ranks(), +c: U32, +r: Nat) -> {I.rank(raise(g, c, r), c) == r : Nat}:
  Equal.cong(Maybe<&2, Nat>, Nat, z => Maybe.default(&2, Nat, z, 0n), Tr.Tree.get(~Nat, raise(g, c, r), c), Some{r}, Tp.get.same(~Nat, g, c, r))

def lt.next(n: Nat) -> So(Nat.is_lt(n, 1n+n)):
  match n:
    case 0n:
      {==}
    case 1n+p:
      lt.next(p)

# LAW: what c is a part of is less deep
def above(+g: I.Ranks(), +c: U32, +k: U32, h: {U32.is_eq(c, k) == False{} : Bool}) -> So(I.g.less(raise(g, c, 1n+I.rank(g, k)), k, c)):
  +r = {1n+I.rank(g, k) : Nat}
  %Equal.sym(Nat, I.rank(raise(g, c, r), k), I.rank(g, k), other(g, c, r, k, h)) : So(Nat.is_lt(_, I.rank(raise(g, c, r), c)))
  %Equal.sym(Nat, I.rank(raise(g, c, r), c), r, own(g, c, r)) : So(Nat.is_lt(I.rank(g, k), _))
  lt.next(I.rank(g, k))

# The clauses
# -----------

def X1(ov: Maybe<&2, L.Who>, di: I.Due) -> I.X:
  I.X{Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, Nil{}, ov, di}

# only this clause sees it
def swap(-l: L.Link, -d: I.Items(), -g: I.Ranks(), -g2: I.Ranks(), -x: I.X, -v: L.Who, -c: U32, -k: U32, -r: U32, h: I.Local(l, d, g, x, I.Spots{v, c, k, r}), n: So(I.is.rank(l, d, g2, x, v, c, k, r))) -> I.Local(l, d, g2, x, I.Spots{v, c, k, r}):
  match h:
    case Tuple{a0, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{a10, Tuple{a11, Tuple{_, Tuple{a13, Tuple{a14, Tuple{a15, Tuple{a16, Tuple{a17, Tuple{a18, Tuple{a19, Tuple{a20, Tuple{a21, Tuple{a22, Tuple{a23, Tuple{a24, Tuple{a25, Tuple{a26, Tuple{a27, Tuple{a28, Tuple{a29, Tuple{a30, Tuple{a31, Tuple{a32, Tuple{a33, Tuple{a34, Tuple{a35, Tuple{a36, Tuple{a37, Tuple{a38, Tuple{a39, Tuple{a40, Tuple{a41, Tuple{a42, Tuple{a43, _}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      Tuple{a0, Tuple{a1, Tuple{a2, Tuple{a3, Tuple{a4, Tuple{a5, Tuple{a6, Tuple{a7, Tuple{a8, Tuple{a9, Tuple{a10, Tuple{a11, Tuple{n, Tuple{a13, Tuple{a14, Tuple{a15, Tuple{a16, Tuple{a17, Tuple{a18, Tuple{a19, Tuple{a20, Tuple{a21, Tuple{a22, Tuple{a23, Tuple{a24, Tuple{a25, Tuple{a26, Tuple{a27, Tuple{a28, Tuple{a29, Tuple{a30, Tuple{a31, Tuple{a32, Tuple{a33, Tuple{a34, Tuple{a35, Tuple{a36, Tuple{a37, Tuple{a38, Tuple{a39, Tuple{a40, Tuple{a41, Tuple{a42, Tuple{a43, Unit{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}

type Up is Data:
  Up{l: L.Link, d: I.Items(), g: I.Ranks(), ov: Maybe<&2, L.Who>, di: I.Due, c: U32, r: Nat}

def know(q: Up) -> Data:
  match q:
    case Up{l, d, g, ov, di, c, _}:
      K.P2(W.Spots(y => I.Local(l, d, g, X1(ov, di), y)), {I.c.has(l, c) == False{} : Bool})

def goal(q: Up, y: I.Spots) -> Data:
  match q:
    case Up{l, d, +g, ov, di, +c, +r}:
      I.Local(l, d, raise(g, c, r), X1(ov, di), y)

def there(m: Maybe<&2, L.Call>, -p: L.Call -> Bool, h: {Maybe.is_some(&2, L.Call, m) == False{} : Bool}, g: So(I.there(L.Call, m, p))) -> So(False{}):
  match m:
    case Some{_}:
      K.ft(So(False{}), h)
    case None{}:
      g

# what is there is another one
def apart(b: Bool, -p: L.Call -> Bool, +l: L.Link, +c: U32, +j: U32, eb: {U32.is_eq(c, j) == b : Bool}, hn: {I.c.has(l, c) == False{} : Bool}, hj: So(I.of(l, j, p))) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      K.ff({True{} == False{} : Bool}, there(I.call(l, j), p, (%Q.eq.of(c, j, eb) : {I.c.has(l, _) == False{} : Bool}; hn), hj))

def apart.eq(+l: L.Link, +c: U32, +j: U32, -p: L.Call -> Bool, hn: {I.c.has(l, c) == False{} : Bool}, hj: So(I.of(l, j, p))) -> {U32.is_eq(c, j) == False{} : Bool}:
  apart(U32.is_eq(c, j), p, l, c, j, {==}, hn, hj)

def or.no(a: Bool, h: So(a || False{})) -> So(a):
  match a:
    case True{}:
      {==}
    case False{}:
      h

def rank.if(b: Bool, +l: L.Link, +g: I.Ranks(), +c: U32, +r: Nat, +e: U32, +k: U32, +hb: {(I.c.open(l, e) && I.c.under(l, e, k)) == b : Bool}, +hn: {I.c.has(l, c) == False{} : Bool}, +old: So(Tt.so(b, I.g.less(g, k, e))), +hl: So(Tt.so(b, I.c.part(l, k, e) || False{}))) -> So(Tt.so(b, I.g.less(raise(g, c, r), k, e))):
  match b:
    case False{}:
      {==}
    case True{}:
      %Equal.sym(Nat, I.rank(raise(g, c, r), k), I.rank(g, k), other(g, c, r, k, apart.eq(l, c, k, y => L.Dict.has(~Unit, L.Call.parts(y), e), hn, or.no(I.c.part(l, k, e), hl)))) : So(Nat.is_lt(_, I.rank(raise(g, c, r), e)))
      %Equal.sym(Nat, I.rank(raise(g, c, r), e), I.rank(g, e), other(g, c, r, e, apart.eq(l, c, e, y => L.Call.is_open(y), hn, K.and.l(I.c.open(l, e), I.c.under(l, e, k), hb)))) : So(Nat.is_lt(I.rank(g, k), _))
      old

def each(+q: Up, +h: know(q), +y: I.Spots) -> goal(q, y):
  match q h y:
    case Up{+l, +d, +g, +ov, +di, +c, +r} Tuple{+old, +hn} I.Spots{+v, +e, +k, +r1}:
      swap(l, d, g, raise(g, c, r), X1(ov, di), v, e, k, r1, Ge.spot(z => I.Local(l, d, g, X1(ov, di), z), old, v, e, k, r1),
        rank.if(I.c.open(l, e) && I.c.under(l, e, k), l, g, c, r, e, k, {==}, hn, Ge.rank(l, d, g, X1(ov, di), old, v, e, k, r1), Ge.listed(l, d, g, X1(ov, di), old, v, e, k, r1)))

# LAW: the rank of a call that is not there
def ranked(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +ov: Maybe<&2, L.Who>, +di: I.Due, +c: U32, +r: Nat, +hn: {I.c.has(l, c) == False{} : Bool}, +old: W.Spots(y => I.Local(l, d, g, X1(ov, di), y))) -> W.Spots(y => I.Local(l, d, raise(g, c, r), X1(ov, di), y)):
  Ge.in(~Up, ~know, ~goal, ~each, Up{l, d, g, ov, di, c, r}, Tuple{old, hn})
