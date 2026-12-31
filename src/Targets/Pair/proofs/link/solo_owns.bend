# An offer of main is a part of no call, and no ticket of role two names it
# =========================================================================
#
# From the clauses parts, parent and names of inv.bend: the premise Owns of solo_goes.bend.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/taut.bend as Tt
import ../../link.bend as L
import ./inv.bend as I
import ./every.bend as Ev
import ./keys.bend as Ks
import ./gets.bend as Ge
import ./whole.bend as W
import ./due.bend as D
import ./solo_goes.bend as Sg

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# LAW: d, g: the items and the ranks of the invariant (whole.bend)
def Owns.law(+l: L.Link, +d: I.Items(), +g: I.Ranks()) -> Type:
  W.Spots(y => I.Local(l, d, g, I.X.none(), y)) -> So(L.Link.main(l)) -> Ev.Every(c => W.Fits.call(I.call(l, c))) -> W.Fits.side(L.Link.side(l, L.Who.two{})) ->
    Ev.Every(c => Sg.Owns(L.Link.calls(l), D.open2(l), c))

# One call
# --------

def from.out(m: Maybe<&2, L.Call>) -> So(Tt.so(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.one{})), Bool.not(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.out{}))))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}}:
      {==}

def from.two(m: Maybe<&2, L.Call>) -> So(Tt.so(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.one{})), Bool.not(I.there(L.Call, m, x => L.Who.is_same(L.Call.from(x), L.Who.two{}))))):
  match m:
    case None{}:
      {==}
    case Some{L.Call{_, L.Who.one{}, _, _, _, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, L.Who.two{}, _, _, _, _, _, _, _, _}}:
      {==}
    case Some{L.Call{_, L.Who.out{}, _, _, _, _, _, _, _, _}}:
      {==}

def yes(b: Bool) -> So(Tt.so(b, True{})):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def at.some(m: Maybe<&2, U32>, +k: U32) -> So(Tt.so(I.is_at(m, k), Maybe.is_some(&2, U32, m))):
  match m:
    case None{}:
      {==}
    case Some{+n}:
      yes(U32.is_eq(n, k))

def under.is(m: Maybe<&2, L.Call>, +k: U32) -> So(Tt.so(I.there(L.Call, m, x => I.is_at(L.Call.under(x), k)), Maybe.is_some(&2, L.Call, m) && I.there(L.Call, m, x => Maybe.is_some(&2, U32, L.Call.under(x))))):
  match m:
    case None{}:
      {==}
    case Some{+x}:
      at.some(L.Call.under(x), k)

def not_part(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +c: U32, +k: U32, +m: So(L.Link.main(l)), +o: So(I.c.from(l, c, L.Who.one{}))) -> So(Bool.not(I.c.part(l, k, c))):
  Tt.by(8n, [Tt.F.so{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.v{2n}}}, Tt.F.so{Tt.F.and{Tt.F.v{3n}, Tt.F.not{Tt.F.v{4n}}}, Tt.F.same{Tt.F.v{5n}, Tt.F.not{Tt.F.and{Tt.F.v{6n}, Tt.F.v{7n}}}}}, Tt.F.so{Tt.F.v{2n}, Tt.F.and{Tt.F.v{3n}, Tt.F.v{5n}}}, Tt.F.so{Tt.F.v{7n}, Tt.F.not{Tt.F.v{4n}}}, Tt.F.v{6n}, Tt.F.v{7n}], Tt.F.not{Tt.F.v{0n}}, [I.c.part(l, k, c), I.c.open(l, c), I.c.under(l, c, k), I.c.has(l, c), I.c.from(l, c, L.Who.out{}), I.c.is_part(l, c), L.Link.main(l), I.c.from(l, c, L.Who.one{})], Tuple{Ge.parts(l, d, g, I.X.none(), h, L.Who.one{}, k, c, 0), Tuple{Ge.parent(l, d, g, I.X.none(), h, L.Who.one{}, c, 0, 0), Tuple{under.is(I.call(l, c), k), Tuple{from.out(I.call(l, c)), Tuple{m, Tuple{o, Unit{}}}}}}}, Unit{}, {==})

def not_open(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: W.Spots(y => I.Local(l, d, g, I.X.none(), y)), +c: U32, +k: U32, +o: So(I.c.from(l, c, L.Who.one{}))) -> So(Bool.not(I.s.open(l, L.Who.two{}, k, c))):
  Tt.by(5n, [Tt.F.so{Tt.F.v{0n}, Tt.F.and{Tt.F.v{1n}, Tt.F.and{Tt.F.v{2n}, Tt.F.v{3n}}}}, Tt.F.so{Tt.F.v{4n}, Tt.F.not{Tt.F.v{2n}}}, Tt.F.v{4n}], Tt.F.not{Tt.F.v{0n}}, [I.s.open(l, L.Who.two{}, k, c), I.c.open(l, c), I.c.from(l, c, L.Who.two{}), I.c.ticket(l, c, k), I.c.from(l, c, L.Who.one{})], Tuple{Ge.names(l, d, g, I.X.none(), h, L.Who.two{}, c, k, 0), Tuple{from.two(I.call(l, c)), Tuple{o, Unit{}}}}, Unit{}, {==})

# The tables
# ----------

def no(b: Bool, h: So(Bool.not(b))) -> D.No(b):
  match b:
    case True{}:
      K.ff(D.No(True{}), h)
    case False{}:
      {==}

def opt(+v: U32, m: Maybe<&2, L.Call>, h: So(Bool.not(I.there(L.Call, m, x => L.Dict.has(~Unit, L.Call.parts(x), v)))), f: W.Fits.call(m)) -> D.Opt(v, m):
  match m h f:
    case None{} _ _:
      Unit{}
    case Some{+y} h Tuple{a, _}:
      Tuple{no(L.Dict.has(~Unit, L.Call.parts(y), v), h), a}

def other(+v: U32, m: Maybe<&2, U32>, h: So(Bool.not(I.is_at(m, v)))) -> D.Other(v, m):
  match m:
    case None{}:
      Unit{}
    case Some{+k}:
      no(U32.is_eq(k, v), h)

def open.fit(-s: L.Side, h: W.Fits.side(s)) -> Ks.Fit(U32, L.Side.open(s)):
  match h:
    case Tuple{_, Tuple{a, _}}:
      a

type Ghost is Data:
  Ghost{l: L.Link, d: I.Items(), g: I.Ranks()}

type One is Data:
  One{q: Ghost, c: U32}

def know(q: Ghost) -> Data:
  match q:
    case Ghost{+l, +d, +g}:
      K.P2(W.Spots(y => I.Local(l, d, g, I.X.none(), y)), K.P2(So(L.Link.main(l)), K.P2(Ev.Every(k => W.Fits.call(I.call(l, k))), W.Fits.side(L.Link.side(l, L.Who.two{})))))

def know.one(z: One) -> Data:
  match z:
    case One{Ghost{+l, +d, +g}, +c}:
      K.P2(know(Ghost{l, d, g}), So(I.c.from(l, c, L.Who.one{})))

def tab.goal(z: One, +k: U32) -> Data:
  match z:
    case One{Ghost{+l, _, _}, +c}:
      D.Opt(c, Tr.Tree.get(~L.Call, L.Link.calls(l), k))

def tab.each(+z: One, +hs: know.one(z), +k: U32) -> tab.goal(z, k):
  match z hs:
    case One{Ghost{+l, +d, +g}, +c} Tuple{Tuple{+h, Tuple{+m, Tuple{+f, _}}}, +o}:
      opt(c, I.call(l, k), not_part(l, d, g, h, c, k, m, o), Ev.out(j => W.Fits.call(I.call(l, j)), f, k))

def open.goal(z: One, +k: U32) -> Data:
  match z:
    case One{Ghost{+l, _, _}, +c}:
      D.Other(c, Tr.Tree.get(~U32, D.open2(l), k))

def open.each(+z: One, +hs: know.one(z), +k: U32) -> open.goal(z, k):
  match z hs:
    case One{Ghost{+l, +d, +g}, +c} Tuple{Tuple{+h, _}, +o}:
      other(c, Tr.Tree.get(~U32, D.open2(l), k), not_open(l, d, g, h, c, k, o))

def last(-l: L.Link, -d: I.Items(), -g: I.Ranks(), h: know(Ghost{l, d, g})) -> W.Fits.side(L.Link.side(l, L.Who.two{})):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, s}}}:
      s

def both(+l: L.Link, +d: I.Items(), +g: I.Ranks(), +h: know(Ghost{l, d, g}), +c: U32, +o: So(I.c.from(l, c, L.Who.one{}))) -> K.P2(D.Tab(c, L.Link.calls(l)), D.Opens(c, D.open2(l))):
  Tuple{Ev.in(~One, ~know.one, ~tab.goal, ~tab.each, One{Ghost{l, d, g}, c}, Tuple{h, o}),
    Tuple{Ev.in(~One, ~know.one, ~open.goal, ~open.each, One{Ghost{l, d, g}, c}, Tuple{h, o}), open.fit(L.Link.side(l, L.Who.two{}), last(l, d, g, h))}}

def if.so(b: Bool, -P: Data, f: So(b) -> P) -> W.Unless(Bool.not(b), P):
  match b:
    case True{}:
      f({==})
    case False{}:
      Unit{}

def goal(q: Ghost, +c: U32) -> Data:
  match q:
    case Ghost{+l, _, _}:
      Sg.Owns(L.Link.calls(l), D.open2(l), c)

def each(+q: Ghost, +h: know(q), +c: U32) -> goal(q, c):
  match q:
    case Ghost{+l, +d, +g}:
      if.so(I.c.from(l, c, L.Who.one{}), K.P2(D.Tab(c, L.Link.calls(l)), D.Opens(c, D.open2(l))), o => both(l, d, g, h, c, o))

def owns(+l: L.Link, +d: I.Items(), +g: I.Ranks()) -> Owns.law(l, d, g):
  h => m => f => s => Ev.in(~Ghost, ~know, ~goal, ~each, Ghost{l, d, g}, Tuple{h, Tuple{m, Tuple{f, s}}})
