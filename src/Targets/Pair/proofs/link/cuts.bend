# The blocks of a row mean what the link says
# ==========================================
#
# Written by mkcuts.py. After Link.cut the side has the blocks: the view of the link and the table of the talk grow together.

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/order.bend as Or
import ../../../../Shared/proofs/taut.bend as Tt
import ../../../shared/target.bend as T
import ../../body.bend as Bo
import ../../role.bend as Ro
import ../../link.bend as L
import ./inv.bend as I
import ./whole.bend as W
import ./every.bend as Ev
import ./gets.bend as Ge
import ./keys.bend as Ks
import ./atoms.bend as At
import ./tables.bend as Tb
import ./opens.bend as Op
import ./supply.bend as Su
import ./traces.bend as Tc
import ./rest.bend as Re
import ./rest_steps.bend as Rs
import ./stops.bend as St
import ./view.bend as Vw
import ./take.bend as Tk
import ./free.bend as Fr
import ./evict.bend as Ec
import ./blocks.bend as Bl
import ./cut.bend as Cu

def So(b: Bool) -> Data:
  {b == True{} : Bool}

# The view with one node more
# ---------------------------

def take.cells(v: L.View, b: Bool, +n: U32, +c: U32) -> {Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), c) == Tb.pick(U32, U32.is_eq(L.View.next(v, b, n), c), Some{n}, Tr.Tree.get(~U32, L.View.cells(v), c)) : Maybe<&2, U32>}:
  match v b:
    case L.View{_, +cells, _} True{}:
      Tb.dict.add(~U32, cells, n, n, c)
    case L.View{_, +cells, +names} False{}:
      Tb.dict.add(~U32, cells, L.Supply.next(names), n, c)

def take.has(v: L.View, b: Bool, +n: U32, +c: U32) -> {Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), c) == Tb.pick(U32, U32.is_eq(n, c), Some{L.View.next(v, b, n)}, Tr.Tree.get(~U32, L.View.has(v), c)) : Maybe<&2, U32>}:
  match v b:
    case L.View{+has, _, _} True{}:
      Tb.dict.add(~U32, has, n, n, c)
    case L.View{+has, _, +names} False{}:
      Tb.dict.add(~U32, has, n, L.Supply.next(names), c)

def at.pick(b: Bool, +n: U32, m: Maybe<&2, U32>, +j: U32) -> {I.is_at(Tb.pick(U32, b, Some{n}, m), j) == Tt.pick(b, U32.is_eq(n, j), I.is_at(m, j)) : Bool}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def so.true(a: Bool) -> So(Tt.so(a, True{})):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def so.self(a: Bool) -> So(Tt.so(a, a)):
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def not.fa(a: Bool, h: Su.Fa(a)) -> So(Bool.not(a)):
  match a:
    case True{}:
      K.ft(So(False{}), h)
    case False{}:
      {==}

type Take is Data:
  Take{l: L.Link, w: L.Who, v: L.View, b: Bool, n: U32, c: U32}

def cel.know(q: Take) -> Data:
  match q:
    case Take{+l, +w, +v, _, _, _}:
      {L.Side.view(L.Link.side(l, w)) == v : L.View}

def cel.goal(q: Take, +j: U32) -> Data:
  match q:
    case Take{+l, +w, +v, +b, +n, +c}:
      {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), c), j) == Tt.pick(U32.is_eq(L.View.next(v, b, n), c), U32.is_eq(n, j), I.s.cell(l, w, c, j)) : Bool}

def cel.one(+q: Take, +e: cel.know(q), +j: U32) -> cel.goal(q, j):
  match q:
    case Take{+l, +w, +v, +b, +n, +c}:
      %Equal.sym(L.View, L.Side.view(L.Link.side(l, w)), v, e) : {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), c), j) == Tt.pick(U32.is_eq(L.View.next(v, b, n), c), U32.is_eq(n, j), I.is_at(Tr.Tree.get(~U32, L.View.cells(_), c), j)) : Bool}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), c), Tb.pick(U32, U32.is_eq(L.View.next(v, b, n), c), Some{n}, Tr.Tree.get(~U32, L.View.cells(v), c)), take.cells(v, b, n, c)) : {I.is_at(_, j) == Tt.pick(U32.is_eq(L.View.next(v, b, n), c), U32.is_eq(n, j), I.is_at(Tr.Tree.get(~U32, L.View.cells(v), c), j)) : Bool}
      at.pick(U32.is_eq(L.View.next(v, b, n), c), n, Tr.Tree.get(~U32, L.View.cells(v), c), j)

def cel.all(q: Take, +c: U32) -> Data:
  match q:
    case Take{+l, +w, +v, +b, +n, _}:
      Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.cells(L.View.take(v, b, n)), c), j) == Tt.pick(U32.is_eq(L.View.next(v, b, n), c), U32.is_eq(n, j), I.s.cell(l, w, c, j)) : Bool})

def cel.each(+q: Take, +e: cel.know(q), +c: U32) -> cel.all(q, c):
  match q:
    case Take{+l, +w, +v, +b, +n, _}:
      Ev.in(~Take, ~cel.know, ~cel.goal, ~cel.one, Take{l, w, v, b, n, c}, e)

def cel.of(+l: L.Link, +w: L.Who, +v: L.View, +b: Bool, +n: U32, +e: {L.Side.view(L.Link.side(l, w)) == v : L.View}) -> Vw.Celled(l, w, L.View.take(v, b, n), n, L.View.next(v, b, n)):
  Ev.in(~Take, ~cel.know, ~cel.all, ~cel.each, Take{l, w, v, b, n, 0}, e)

def hav.know(q: Take) -> Data:
  match q:
    case Take{+l, +w, +v, _, _, _}:
      {L.Side.view(L.Link.side(l, w)) == v : L.View}

def hav.goal(q: Take, +j: U32) -> Data:
  match q:
    case Take{+l, +w, +v, +b, +n, +c}:
      {I.is_at(Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), c), j) == Tt.pick(U32.is_eq(n, c), U32.is_eq(L.View.next(v, b, n), j), I.s.has(l, w, c, j)) : Bool}

def hav.one(+q: Take, +e: hav.know(q), +j: U32) -> hav.goal(q, j):
  match q:
    case Take{+l, +w, +v, +b, +n, +c}:
      %Equal.sym(L.View, L.Side.view(L.Link.side(l, w)), v, e) : {I.is_at(Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), c), j) == Tt.pick(U32.is_eq(n, c), U32.is_eq(L.View.next(v, b, n), j), I.is_at(Tr.Tree.get(~U32, L.View.has(_), c), j)) : Bool}
      %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), c), Tb.pick(U32, U32.is_eq(n, c), Some{L.View.next(v, b, n)}, Tr.Tree.get(~U32, L.View.has(v), c)), take.has(v, b, n, c)) : {I.is_at(_, j) == Tt.pick(U32.is_eq(n, c), U32.is_eq(L.View.next(v, b, n), j), I.is_at(Tr.Tree.get(~U32, L.View.has(v), c), j)) : Bool}
      at.pick(U32.is_eq(n, c), L.View.next(v, b, n), Tr.Tree.get(~U32, L.View.has(v), c), j)

def hav.all(q: Take, +c: U32) -> Data:
  match q:
    case Take{+l, +w, +v, +b, +n, _}:
      Ev.Every(j => {I.is_at(Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), c), j) == Tt.pick(U32.is_eq(n, c), U32.is_eq(L.View.next(v, b, n), j), I.s.has(l, w, c, j)) : Bool})

def hav.each(+q: Take, +e: hav.know(q), +c: U32) -> hav.all(q, c):
  match q:
    case Take{+l, +w, +v, +b, +n, _}:
      Ev.in(~Take, ~hav.know, ~hav.goal, ~hav.one, Take{l, w, v, b, n, c}, e)

def hav.of(+l: L.Link, +w: L.Who, +v: L.View, +b: Bool, +n: U32, +e: {L.Side.view(L.Link.side(l, w)) == v : L.View}) -> Vw.Haved(l, w, L.View.take(v, b, n), n, L.View.next(v, b, n)):
  Ev.in(~Take, ~hav.know, ~hav.all, ~hav.each, Take{l, w, v, b, n, 0}, e)

def some.pick(b: Bool, -n: U32, m: Maybe<&2, U32>) -> So(Tt.same(Maybe.is_some(&2, U32, Tb.pick(U32, b, Some{n}, m)), b || Maybe.is_some(&2, U32, m))):
  match b m:
    case True{} _:
      {==}
    case False{} Some{_}:
      {==}
    case False{} None{}:
      {==}

# what is seen now
def seen.is(+v: L.View, +b: Bool, +n: U32, +k: U32) -> So(Tt.same(Cu.seen(L.View.take(v, b, n), k), (U32.is_eq(n, k) || Cu.seen(v, k)))):
  %Equal.sym(Maybe<&2, U32>, Tr.Tree.get(~U32, L.View.has(L.View.take(v, b, n)), k), Tb.pick(U32, U32.is_eq(n, k), Some{L.View.next(v, b, n)}, Tr.Tree.get(~U32, L.View.has(v), k)), take.has(v, b, n, k)) : So(Tt.same(Maybe.is_some(&2, U32, _), U32.is_eq(n, k) || Cu.seen(v, k)))
  some.pick(U32.is_eq(n, k), L.View.next(v, b, n), Tr.Tree.get(~U32, L.View.has(v), k))

def take.fit(v: L.View, b: Bool, +n: U32, h: Ks.Fit(U32, L.View.has(v))) -> Ks.Fit(U32, L.View.has(L.View.take(v, b, n))):
  match v b:
    case L.View{+has, _, _} True{}:
      Ks.fit.add(~U32, has, n, n, h)
    case L.View{+has, _, +names} False{}:
      Ks.fit.add(~U32, has, n, L.Supply.next(names), h)

def no.max(+a: U32, +s: U32, h: So(U32.is_lt(a, s))) -> Su.Fa(U32.is_eq(a, 4294967295)):
  Q.lt.ne(a, 4294967295, Q.lt.le.trans(a, s, 4294967295, h, Or.never.le(s)))

def take.free(v: L.View, b: Bool, +n: U32, +s: U32, h: Su.Free(~U32, W.names(v), L.View.cells(v)), e: {b == False{} : Bool}, g: So(U32.is_lt(L.View.next(v, b, n), s))) -> Su.Free(~U32, W.names(L.View.take(v, b, n)), L.View.cells(L.View.take(v, b, n))):
  match v b:
    case L.View{_, _, _} True{}:
      K.ft(Su.Free(~U32, W.names(L.View.take(v, True{}, n)), L.View.cells(L.View.take(v, True{}, n))), e)
    case L.View{_, +cells, +names} False{}:
      Su.take(~U32, names, cells, n, h, no.max(L.Supply.next(names), s, g))

# Nothing is in the way
# ---------------------

def at.some(m: Maybe<&2, U32>, j: U32) -> So(Tt.so(I.is_at(m, j), Maybe.is_some(&2, U32, m))):
  match m:
    case Some{u}:
      so.true(I.is_at(Some{u}, j))
    case None{}:
      {==}

def free.next(v: L.View, +c: U32, +n: U32, h: Su.Free(~U32, W.names(v), L.View.cells(v)), ec: {L.View.next(v, False{}, n) == c : U32}) -> Su.Fa(L.Dict.has(~U32, L.View.cells(v), c)):
  match v:
    case L.View{_, +cells, +names}:
      %ec : Su.Fa(L.Dict.has(~U32, cells, _))
      Su.next(~U32, names, cells, h)

type Room is Data:
  Room{l: L.Link, w: L.Who, n: U32, k: U32, q: St.Mid, cs: L.Us()}

def room.know(r: Room) -> Data:
  match r:
    case Room{+l, +w, +n, +k, +q, +cs}:
      K.P2(St.Spots(l, q, cs), K.P2(So(Bool.not(Cu.seen(L.Side.view(L.Link.side(l, w)), n))), {(L.Who.is_same(w, L.Who.out{}) && U32.is_eq(k, n)) || Bool.not(L.Dict.has(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k)) == True{} : Bool}))

def room.goal(r: Room, +j: U32) -> Data:
  match r:
    case Room{+l, +w, +n, +k, _, _}:
      Vw.None.at(l, w, n, k, j)

def cell.move(b: Bool, +l: L.Link, +w: L.Who, +n: U32, +j: U32, e: {U32.is_eq(j, n) == b : Bool}) -> So(Tt.so(b, Tt.so(I.s.has(l, w, j, n), I.s.has(l, w, n, n)))):
  match b:
    case True{}:
      %Q.eq.of(j, n, e) : So(Tt.so(I.s.has(l, w, j, _), I.s.has(l, w, _, _)))
      so.self(I.s.has(l, w, j, j))
    case False{}:
      {==}

def key.move(b: Bool, +l: L.Link, +w: L.Who, +n: U32, +k: U32, +j: U32, e: {U32.is_eq(k, n) == b : Bool}) -> So(Tt.so(b, Tt.so(I.s.cell(l, w, k, j), I.s.cell(l, w, n, j)))):
  match b:
    case True{}:
      %Q.eq.of(k, n, e) : So(Tt.so(I.s.cell(l, w, k, j), I.s.cell(l, w, _, j)))
      so.self(I.s.cell(l, w, k, j))
    case False{}:
      {==}

def room.each(+r: Room, +hs: room.know(r), +j: U32) -> room.goal(r, j):
  match r hs:
    case Room{+l, +w, +n, +k, +q, +cs} Tuple{+old, Tuple{+hs, +hk}}:
      Tt.by(11n, [Tt.F.not{Tt.F.v{2n}}, Tt.F.or{Tt.F.and{Tt.F.v{3n}, Tt.F.v{4n}}, Tt.F.not{Tt.F.v{5n}}}, Tt.F.so{Tt.F.v{0n}, Tt.F.v{2n}}, Tt.F.so{Tt.F.v{6n}, Tt.F.v{2n}}, Tt.F.so{Tt.F.v{1n}, Tt.F.v{5n}}, Tt.F.so{Tt.F.v{4n}, Tt.F.so{Tt.F.v{1n}, Tt.F.v{7n}}}, Tt.F.so{Tt.F.v{7n}, Tt.F.and{Tt.F.v{8n}, Tt.F.and{Tt.F.v{9n}, Tt.F.so{Tt.F.v{3n}, Tt.F.v{10n}}}}}, Tt.F.so{Tt.F.v{10n}, Tt.F.so{Tt.F.v{9n}, Tt.F.v{6n}}}], Tt.F.and{Tt.F.not{Tt.F.v{0n}}, Tt.F.not{Tt.F.v{1n}}}, [I.s.has(l, w, n, j), I.s.cell(l, w, k, j), Cu.seen(L.Side.view(L.Link.side(l, w)), n), L.Who.is_same(w, L.Who.out{}), U32.is_eq(k, n), L.Dict.has(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), I.s.has(l, w, n, n), I.s.cell(l, w, n, j), I.l.node(l, j), I.s.has(l, w, j, n), U32.is_eq(j, n)], Tuple{hs, Tuple{hk, Tuple{at.some(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w))), n), j), Tuple{at.some(Tr.Tree.get(~U32, L.View.has(L.Side.view(L.Link.side(l, w))), n), n), Tuple{at.some(Tr.Tree.get(~U32, L.View.cells(L.Side.view(L.Link.side(l, w))), k), j), Tuple{key.move(U32.is_eq(k, n), l, w, n, k, j, {==}), Tuple{Ge.cell_node(l, St.Mid.d(q), St.Mid.g(q), St.Mid.x(q, cs), old, w, n, j, 0), Tuple{cell.move(U32.is_eq(j, n), l, w, n, j, {==}), Unit{}}}}}}}}}, Unit{}, {==})

# One block
# ---------

def dead.with(l: L.Link, w: L.Who, -v: L.View) -> {I.s.dead(Ec.with(l, w, v), w) == I.s.dead(l, w) : Bool}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def with.with(l: L.Link, w: L.Who, -v: L.View, -u: L.View) -> {Ec.with(Ec.with(l, w, v), w, u) == Ec.with(l, w, u) : L.Link}:
  match l w:
    case L.Link{_, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _, _} L.Who.one{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, L.Side{_, _, _, _, _, _, _, _, _, _, _, _, _, _}, _, _, _, _, _} L.Who.out{}:
      {==}

def out.next(v: L.View, +n: U32) -> {L.View.next(v, True{}, n) == n : U32}:
  match v:
    case L.View{_, _, _}:
      {==}

def key.free(b: Bool, +v: L.View, +n: U32, h: {b == False{} : Bool} -> Su.Free(~U32, W.names(v), L.View.cells(v))) -> {(b && U32.is_eq(L.View.next(v, b, n), n)) || Bool.not(L.Dict.has(~U32, L.View.cells(v), L.View.next(v, b, n))) == True{} : Bool}:
  match b:
    case True{}:
      Fr.or.left(U32.is_eq(L.View.next(v, True{}, n), n), Bool.not(L.Dict.has(~U32, L.View.cells(v), L.View.next(v, True{}, n))), (%Equal.sym(U32, L.View.next(v, True{}, n), n, out.next(v, n)) : So(U32.is_eq(_, n)); At.eq.refl(n)))
    case False{}:
      not.fa(L.Dict.has(~U32, L.View.cells(v), L.View.next(v, False{}, n)), free.next(v, L.View.next(v, False{}, n), n, h({==}), {==}))

def out.key(b: Bool, +v: L.View, +n: U32) -> So(Tt.so(b, U32.is_eq(L.View.next(v, b, n), n))):
  match b:
    case True{}:
      %Equal.sym(U32, L.View.next(v, True{}, n), n, out.next(v, n)) : So(U32.is_eq(_, n))
      At.eq.refl(n)
    case False{}:
      {==}

def slot.of(b: Bool, -c: Bool, e: {b == False{} : Bool}, h: So(b || c)) -> So(c):
  match b:
    case True{}:
      K.ft(So(c), e)
    case False{}:
      h

# the side w takes the node n. s: how many slots it has
def taken(+l: L.Link, +w: L.Who, +n: U32, +s: U32, +q: St.Mid, +cs: L.Us(), -p: Nat, -o: Nat, +hn: So(I.l.node(l, n)), +hs: So(Bool.not(Cu.seen(L.Side.view(L.Link.side(l, w)), n))), +hd: So(Bool.not(I.s.dead(l, w))),
  +hl: So(L.Who.is_same(w, L.Who.out{}) || U32.is_lt(L.View.next(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{}), n), s)), f: St.Fine(l, q, cs, p, o)) ->
  St.Fine(Ec.with(l, w, L.View.take(L.Side.view(L.Link.side(l, w)), L.Who.is_same(w, L.Who.out{}), n)), q, cs, p, o):
  match f:
    case Tuple{+old, +r}:
      +v = {L.Side.view(L.Link.side(l, w)) : L.View}
      +b = {L.Who.is_same(w, L.Who.out{}) : Bool}
      +k = {L.View.next(v, b, n) : U32}
      Tuple{Tk.take(l, St.Mid.d(q), St.Mid.g(q), w, L.View.take(v, b, n), n, k, cs, St.Mid.zs(q), St.Mid.rs(q), St.Mid.os(q), St.Mid.ps(q), St.Mid.bs(q), St.Mid.ov(q), St.Mid.di(q), old, cel.of(l, w, v, b, n, {==}), hav.of(l, w, v, b, n, {==}),
          Ev.in(~Room, ~room.know, ~room.goal, ~room.each, Room{l, w, n, k, q, cs}, Tuple{old, Tuple{hs, key.free(b, v, n, i => Ec.views.at(l, w, Ec.views.of(l, St.Mid.h(q), p, o, r), i))}}), hn, out.key(b, v, n), hd),
        Ec.rest.with(l, w, L.View.take(v, b, n), St.Mid.h(q), p, o, +i => take.free(v, b, n, s, Ec.views.at(l, w, Ec.views.of(l, St.Mid.h(q), p, o, r), i), i, slot.of(b, U32.is_lt(k, s), i, hl)), take.fit(v, b, n, Ec.fit.has(L.Link.side(l, w), Rs.fitted.at(l, w, Ec.fits.of(l, St.Mid.h(q), p, o, r)))), r)}
