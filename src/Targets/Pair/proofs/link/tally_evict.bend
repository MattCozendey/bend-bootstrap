# The cells that a side gives up have a room of their own
# =======================================================

import Base
import ../../../../Shared/tree.bend as Tr
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../role.bend as Ro
import ../../link.bend as L
import ./sizes.bend as Sz
import ./turns.bend as Tu
import ./lessens.bend as Le0
import ./tally.bend as Ta

def Le(-a: Nat, -b: Nat) -> Data:
  {Nat.is_le(a, b) == True{} : Bool}

def len(ks: L.Us()) -> Nat:
  List.length(&2, U32, ks)

# all but the blocks
type Kin is Data:
  Kin{calls: Tu.Calls(), cap: Nat, ask: Maybe<&2, L.Body>, cs: L.Us(), names: L.Supply}

def kin(+l: L.Link) -> Kin:
  Kin{L.Link.calls(l), L.Link.cap(l), L.Link.ask(l), Le0.names(L.Link.side(l, L.Who.one{})), L.Link.names(l)}

def Same(-l: L.Link, -m: L.Link) -> Data:
  {kin(m) == kin(l) : Kin}

def then(-l: L.Link, -m: L.Link, -n: L.Link, a: Same(l, m), b: Same(m, n)) -> Same(l, n):
  Equal.trans(Kin, kin(n), kin(m), kin(l), b, a)

def set(l: L.Link, w: L.Who, -s: L.Side, e: {Le0.names(s) == Le0.names(L.Link.side(l, w)) : L.Us()}) -> Same(l, L.Link.set(l, w, s)):
  match l w:
    case L.Link{_, +cap, _, +names, _, +calls, +one, _, _, _, +ask, _, _, _} L.Who.one{}:
      Equal.cong(L.Us(), Kin, cs => Kin{calls, cap, ask, cs, names}, Le0.names(s), Le0.names(one), e)
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.two{}:
      {==}
    case L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _} L.Who.out{}:
      {==}

def bury(x: Maybe<&2, L.Shape>, l: L.Link, -n: U32) -> Same(l, L.Link.bury(x, l, n)):
  match x l:
    case Some{L.Shape{_, _, _}} L.Link{_, _, _, _, _, _, _, _, _, _, _, _, _, _}:
      {==}
    case None{} _:
      {==}

def settle.if(b: Bool, +l: L.Link, +n: U32) -> Same(l, L.Link.settle.if(b, l, n)):
  match b:
    case True{}:
      {==}
    case False{}:
      bury(Tr.Tree.get(~L.Shape, L.Link.shapes(l), n), l, n)

def unheld.if(b: Bool, +l: L.Link, +n: U32) -> Same(l, L.Link.unheld.if(b, l, n)):
  match b:
    case True{}:
      {==}
    case False{}:
      settle.if(L.Link.holds(l, L.Who.one{}, n) || L.Link.holds(l, L.Who.two{}, n) || L.Link.holds(l, L.Who.out{}, n), l, n)

# The loop
# --------

# l: the link before it, cap: its room
def Given(-l: L.Link, -cap: Nat, x: L.Evicted) -> Data:
  match x:
    case L.Evicted{m, _, cells, room, _}:
      K.P2(Same(l, m), Le(Nat.add(Nat.mul(5n, len(cells)), room), cap))

def one.le(+k: Nat, +room: Nat, +cap: Nat, h: Le(5n, room), g: Le(Nat.add(Nat.mul(5n, k), room), cap)) -> Le(Nat.add(Nat.mul(5n, 1n+k), Nat.sub(room, 5n)), cap):
  +r = Nat.sub(room, 5n)
  Li.lin([k, r, cap], [Li.Hy{1n, Li.Ex.add{Li.Ex.mul{5n, Li.Ex.v{0n}}, Li.Ex.add{Li.Ex.k{5n}, Li.Ex.v{1n}}}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.mul{5n, Li.Ex.add{Li.Ex.k{1n}, Li.Ex.v{0n}}}, Li.Ex.v{1n}}, Li.Ex.v{2n}, {==},
    Tuple{(%Equal.sym(Nat, Nat.add(5n, r), room, K.le.sub(5n, room, h)) : Le(Nat.add(Nat.mul(5n, k), _), cap); g), {==}})

def add(c: Maybe<&2, U32>, b: Bool, x: L.Evicted, +w: L.Who, +n: U32, -l: L.Link, +cap: Nat, a: Given(l, cap, x), e: {Nat.is_le(5n, L.Evicted.room(x)) == b : Bool}) -> Given(l, cap, L.Evicted.add(c, b, x, w, n)):
  match c b x a:
    case None{} _ L.Evicted{_, _, _, _, _} a0:
      a0
    case Some{_} False{} L.Evicted{_, _, _, _, _} a0:
      a0
    case Some{+k} True{} L.Evicted{+m, +view, +cells, +room, +left} Tuple{a1, a2}:
      +v = {L.View.drop(view, L.Who.is_same(w, L.Who.out{}), n, k) : L.View}
      +s = {L.Side.with_view(L.Link.side(m, w), v) : L.Side}
      +m2 = {L.Link.set(m, w, s) : L.Link}
      Tuple{then(l, m2, L.Link.unheld(m2, n), then(l, m, m2, a1, set(m, w, s, Le0.view(L.Link.side(m, w), v))), unheld.if(L.Shape.is_used(Tr.Tree.get(~L.Shape, L.Link.shapes(m2), n)), m2, n)), one.le(len(cells), room, cap, e, a2)}

def all(ns: L.Us(), +w: L.Who, +x: L.Evicted, -l: L.Link, +cap: Nat, a: Given(l, cap, x)) -> Given(l, cap, L.Evicted.all(ns, w, x)):
  match ns:
    case Nil{}:
      a
    case Con{+n, +rest}:
      +b = {Nat.is_le(5n, L.Evicted.room(x)) : Bool}
      +c = {L.View.of(L.Evicted.view(x), n) : Maybe<&2, U32>}
      all(rest, w, L.Evicted.add(c, b, x, w, n), l, cap, add(c, b, x, w, n, l, cap, a, {==}))

# The row with them
# -----------------

# rev, room: the row before it
def Evicts(-l: L.Link, -rev: Ta.Puts(), -room: Nat, x: L.Line) -> Data:
  match x:
    case L.Line{m, rev2, room2, _}:
      K.P2(Same(l, m), K.P2({room2 == room : Nat}, Sigma<&2, &2, L.Us(), ks => K.P2({rev2 == L.Puts.evict(ks, rev) : Ta.Puts()}, Le(Nat.mul(5n, len(ks)), L.Link.cap(l)))>))

def lined(x: L.Evicted, +w: L.Who, +rev: Ta.Puts(), +room: Nat, -o: Bool, +l: L.Link, a: Given(l, L.Link.cap(l), x)) -> Evicts(l, rev, room, L.Evicted.line(x, w, rev, room, o)):
  match x a:
    case L.Evicted{+m, _, +cells, +left, +more} Tuple{a1, a2}:
      +s = {L.Side.with_drops(L.Link.side(m, w), more) : L.Side}
      Tuple{then(l, m, L.Link.set(m, w, s), a1, set(m, w, s, Le0.drops(L.Link.side(m, w), more))), Tuple{{==}, Tuple{cells, Tuple{{==}, K.le.trans(Nat.mul(5n, len(cells)), Nat.add(Nat.mul(5n, len(cells)), left), L.Link.cap(l), K.le.add(Nat.mul(5n, len(cells)), left), a2)}}}}

# LAW: a side gives up cells, and nothing else changes in the row
def evict(+l: L.Link, +rev: Ta.Puts(), +room: Nat, -o: Bool, +w: L.Who) -> Evicts(l, rev, room, L.Line.evict(L.Line{l, rev, room, o}, w)):
  +s = {L.Link.side(l, w) : L.Side}
  +t = {L.Side.with_drops(s, Nil{}) : L.Side}
  +m = {L.Link.set(l, w, t) : L.Link}
  +x = {L.Evicted{m, L.Side.view(s), Nil{}, L.Link.cap(l), Nil{}} : L.Evicted}
  lined(L.Evicted.all(L.Side.drops(s), w, x), w, rev, room, o, l, all(L.Side.drops(s), w, x, l, L.Link.cap(l), Tuple{set(l, w, t, Le0.drops(s, Nil{})), K.le.refl(L.Link.cap(l))}))
