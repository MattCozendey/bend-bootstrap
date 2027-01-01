# The lanes: what is outside of a lane, for its collector
# =======================================================
#
# S.Cells.fine says that no two places of the memory overlap. Here: a place that is apart from the nursery and from the old space of a lane is one that its collector leaves
# as it is (Places of ../../../../Compiler/Runtime/proofs/lane_outside.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_sim.bend as Sm
import ../../../../Compiler/Runtime/proofs/lane_regs.bend as R
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Runtime/proofs/lane_gather.bend as G
import ../../../../Compiler/Runtime/proofs/lane_outside.bend as Lo

def Spots() -> Data:
  List<&2, Gc.Spot>

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the test of S.Spot.is_apart (lanes_state.bend), word for word: that file takes long to check
def Spot.is_apart(a: Gc.Spot, b: Gc.Spot) -> Bool:
  match a b:
    case Gc.Spot{+x, +n} Gc.Spot{+y, +k}:
      Nat.is_le(Nat.add(x, n), y) || Nat.is_le(Nat.add(y, k), x)

# each place of ps has a word, starts at 4 or later at an address of 32 bits, and is apart from the nursery with its spare words, which end at room, and from the old space
def Apart(ps: Spots(), +start: Nat, +room: Nat, +old: Nat, +end: Nat) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{+a, +n}, rest}:
      Gc.And(Gc.And(Gc.Le(1n, n), Gc.And(Gc.Le(4n, a), {Nt.Nat.fits(a) == True{} : Bool})),
        Gc.And(Gc.And(Yes(Spot.is_apart(Gc.Spot{a, n}, Gc.Spot{start, Nat.sub(room, start)})), Yes(Spot.is_apart(Gc.Spot{a, n}, Gc.Spot{old, Nat.sub(end, old)}))), Apart(rest, start, room, old, end)))

def or.alt(a: Bool, +b: Bool, h: {(a || b) == True{} : Bool}) -> Gc.Alt({a == True{} : Bool}, {b == True{} : Bool}):
  match a:
    case True{}:
      Inl{{==}}
    case False{}:
      Inr{h}

# no less than what was taken from it
def sub.up(+x: Nat, +e: Nat, o: Gc.Alt(Gc.Le(x, e), Gc.Le(1n+e, x))) -> Gc.Le(e, Nat.add(x, Nat.sub(e, x))):
  match o:
    case Inl{le}:
      L.le.eq(e, Nat.add(x, Nat.sub(e, x)), Equal.sym(Nat, Nat.add(x, Nat.sub(e, x)), e, K.le.sub(x, e, le)))
    case Inr{lt}:
      K.le.trans(e, x, Nat.add(x, Nat.sub(e, x)), K.le.trans(e, 1n+e, x, L.le.up(1n, e), lt), K.le.add(x, Nat.sub(e, x)))

def side.of(+a: Nat, +n: Nat, +x: Nat, +e: Nat, o: Gc.Alt(Gc.Le(Nat.add(a, n), x), Gc.Le(Nat.add(x, Nat.sub(e, x)), a))) -> Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(e, a)):
  match o:
    case Inl{le}:
      Inl{(%K.add.comm(a, n) : Gc.Le(_, x); le)}
    case Inr{le}:
      Inr{K.le.trans(e, Nat.add(x, Nat.sub(e, x)), a, sub.up(x, e, M.le.or(x, e)), le)}

# apart from the words from x to e is before x or not before e
def side(+a: Nat, +n: Nat, +x: Nat, +e: Nat, h: Yes(Spot.is_apart(Gc.Spot{a, n}, Gc.Spot{x, Nat.sub(e, x)}))) -> Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(e, a)):
  side.of(a, n, x, e, or.alt(Nat.is_le(Nat.add(a, n), x), Nat.is_le(Nat.add(x, Nat.sub(e, x)), a), h))

def near(+a: Nat, +n: Nat, +x: Nat, +e: Nat, +e2: Nat, +le: Gc.Le(e2, e), o: Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(e, a))) -> Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(e2, a)):
  match o:
    case Inl{h}:
      Inl{h}
    case Inr{h}:
      Inr{K.le.trans(e2, e, a, le, h)}

def late(+a: Nat, +n: Nat, +x: Nat, +e: Nat, +some: Gc.Le(1n, n), f: {Nt.Nat.fits(a) == True{} : Bool}, o: Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.Le(e, a))) -> Gc.Alt(Gc.Le(Nat.add(n, a), x), Gc.And(Gc.Le(1n, n), Gc.And(Gc.Le(e, a), {Nt.Nat.fits(a) == True{} : Bool}))):
  match o:
    case Inl{h}:
      Inl{h}
    case Inr{h}:
      Inr{(some, (h, f))}

def cells(ps: Spots(), +start: Nat, +room: Nat, +old: Nat, +end: Nat, h: Apart(ps, start, room, old, end)) -> Sh.Cells(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, 0n}, +rest} Tuple{Tuple{some, _}, _}:
      K.ff(Sh.Cells(Con{Gc.Spot{a, 0n}, rest}), some)
    case Con{Gc.Spot{_, 1n+_}, +rest} Tuple{_, Tuple{_, t}}:
      cells(rest, start, room, old, end, t)

def high(ps: Spots(), +start: Nat, +room: Nat, +old: Nat, +end: Nat, h: Apart(ps, start, room, old, end)) -> Sh.High(ps):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{Tuple{_, Tuple{f, _}}, Tuple{_, t}}:
      (f, high(rest, start, room, old, end, t))

def far(ps: Spots(), +start: Nat, +room: Nat, +old: Nat, +end: Nat, +hp: Nat, +le: Gc.Le(hp, room), h: Apart(ps, start, room, old, end)) -> Sm.Spots.far(ps, start, hp, old, end):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{+some, Tuple{_, f}}, Tuple{Tuple{x, y}, t}}:
      (near(a, n, start, room, hp, le, side(a, n, start, room, x)), (late(a, n, old, end, some, f, side(a, n, old, end, y)), far(rest, start, room, old, end, hp, le, t)))

# LEMMA: such places are outside of the lane for its collector. The memory of the lane ends where that of its engine does at most: a piece can not grow
def places(+ps: Spots(), +y: Rt.Layout, +start: Nat, +lim: Nat, +old: Nat, +hp: Nat, +g: Hp.Eng, +le: Gc.Le(hp, Nat.add(Rt.Layout.spare(y), lim)), +h: Apart(ps, start, Nat.add(Rt.Layout.spare(y), lim), old, G.Most(g))) -> Lo.Places(ps, R.Places{start, lim, old}, hp, g):
  +room = Nat.add(Rt.Layout.spare(y), lim)
  (cells(ps, start, room, old, G.Most(g), h), (high(ps, start, room, old, G.Most(g), h), far(ps, start, room, old, G.Most(g), hp, le, h)))
