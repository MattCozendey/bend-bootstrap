# What the first lane has heard of the pieces stays, and where it begins
# ======================================================================
#
# Used.now and Away.now of lanes_now.bend, and Heard.now of lanes_lane.bend. They read two links of the first lane, At.used and At.away.now, and the lanes that have memory. So they stay when these links and those lanes do. They begin where no other
# lane has memory and both links are 0.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_lane.bend as L
import ./lanes_halt_text.bend as Ht
import ./lanes_pieces.bend as P

# the link i goes over from bs to cs
def Goes(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +i: U32) -> Type:
  @+x: U32 -> S.Link.is(bs, two, i, x) -> S.Link.is(cs, two, i, x)

def Lanes() -> Data:
  List<&2, S.Lane>

# LEMMA. With the mode and the two links
def used(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, k49: Goes(two, bs, cs, G.At.mode()), k80: Goes(two, bs, cs, G.At.used()), k84: Goes(two, bs, cs, G.At.away.now()), h: N.Used.now(bs, two)) -> N.Used.now(cs, two):
  match h:
    case Tuple{+m, Tuple{+u, Tuple{+a, Tuple{Tuple{+hm, Tuple{+hu, +ha}}, +o}}}}:
      (m, (u, (a, ((k49(m)(hm), (k80(u)(hu), k84(a)(ha))), o))))

# LEMMA. With the link At.less
def less(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, k57: Goes(two, bs, cs, G.At.less()), h: N.Less.now(bs, two)) -> N.Less.now(cs, two):
  match h:
    case Tuple{+n, Tuple{+l, +le}}:
      (n, (k57(n)(l), le))

# it begins with both 0
def used.none(+two: Nat, +bs: Mm.Buffers, +m: U32, +hm: S.Link.is(bs, two, G.At.mode(), m), +hu: S.Link.is(bs, two, G.At.used(), 0), +ha: S.Link.is(bs, two, G.At.away.now(), 0)) -> N.Used.now(bs, two):
  (m, (0, (0, ((hm, (hu, ha)), Inr{({==}, {==})}))))

# LEMMA. With one link and the lanes
def away(+two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ss: Lanes(), +ss2: Lanes(), k84: Goes(two, bs, cs, G.At.away.now()), l: N.Lanes.below(ss, w) -> N.Lanes.below(ss2, w), h: N.Away.now(bs, two, w, ss)) -> N.Away.now(cs, two, w, ss2):
  match h:
    case Inl{a}:
      Inl{k84(1)(a)}
    case Inr{b}:
      Inr{l(b)}

# the same lanes
def away.same(+two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +ss: Lanes(), +ss2: Lanes(), +e: {ss == ss2 : Lanes()}, k84: Goes(two, bs, cs, G.At.away.now()), h: N.Away.now(bs, two, w, ss)) -> N.Away.now(cs, two, w, ss2):
  away(two, w, bs, cs, ss, ss2, k84, x => (%e : N.Lanes.below(_, w); x), h)

# of all lanes, and of all but one that is in the dispatch
def below.pick(b: Bool, +k: Nat, +s: S.Space, +rest: Lanes(), +less: Lanes(), +w: Nat, h: N.Lanes.below(Con{S.Lane{k, s}, rest}, w), i: N.Lanes.below(rest, w) -> N.Lanes.below(less, w)) -> N.Lanes.below(Bool.pick(Lanes(), b, rest, Con{S.Lane{k, s}, less}), w):
  match b h:
    case True{} Tuple{_, r}:
      r
    case False{} Tuple{a, r}:
      (a, i(r))

def below.less(ss: Lanes(), +l: Nat, +w: Nat, h: N.Lanes.below(ss, w)) -> N.Lanes.below(P.Lanes.less(ss, l), w):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest} h:
      below.pick(Nat.is_eq(k, l), k, s, rest, P.Lanes.less(rest, l), w, h, x => below.less(rest, l, w, x))

def below.put(b: Bool, +k: Nat, +l: Nat, +s: S.Space, +rest: Lanes(), +less: Lanes(), +w: Nat, +hw: Gc.Le(1n+l, w), +e: {Nat.is_eq(k, l) == b : Bool}, h: N.Lanes.below(Bool.pick(Lanes(), b, rest, Con{S.Lane{k, s}, less}), w), i: N.Lanes.below(less, w) -> N.Lanes.below(rest, w)) -> N.Lanes.below(Con{S.Lane{k, s}, rest}, w):
  match b h:
    case True{} r:
      ((%Equal.sym(Nat, k, l, K.eq.nat(k, l, e)) : Gc.Le(1n+_, w); hw), r)
    case False{} Tuple{a, r}:
      (a, i(r))

def below.all(ss: Lanes(), +l: Nat, +w: Nat, +hw: Gc.Le(1n+l, w), h: N.Lanes.below(P.Lanes.less(ss, l), w)) -> N.Lanes.below(ss, w):
  match ss h:
    case Nil{} _:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest} h:
      below.put(Nat.is_eq(k, l), k, l, s, rest, P.Lanes.less(rest, l), w, hw, {==}, h, x => below.all(rest, l, w, hw, x))

# it begins when only the first lane has memory
def away.alone(+two: Nat, +w: Nat, +bs: Mm.Buffers, +ks: S.Cells, +hw: Gc.Le(1n, w), h: N.Alone.first(ks)) -> N.Away.now(bs, two, w, N.Cells.lanes(ks)):
  match h:
    case Tuple{+s, +e}:
      Inr{(%Equal.sym(Lanes(), N.Cells.lanes(ks), [S.Lane{0n, s}], e) : N.Lanes.below(_, w); (hw, Unit{}))}

def away.less(+two: Nat, +w: Nat, +bs: Mm.Buffers, +ss: Lanes(), +l: Nat, h: N.Away.now(bs, two, w, ss)) -> N.Away.now(bs, two, w, P.Lanes.less(ss, l)):
  away(two, w, bs, bs, ss, P.Lanes.less(ss, l), x => y => y, x => below.less(ss, l, w, x), h)

def away.all(+two: Nat, +w: Nat, +bs: Mm.Buffers, +ss: Lanes(), +l: Nat, +hw: Gc.Le(1n+l, w), h: N.Away.now(bs, two, w, P.Lanes.less(ss, l))) -> N.Away.now(bs, two, w, ss):
  away(two, w, bs, bs, P.Lanes.less(ss, l), ss, x => y => y, x => below.all(ss, l, w, hw, x), h)

# LEMMA. What the first lane has heard, for the same others and the same notes
def hears(+two: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32, k80: Goes(two, bs, cs, G.At.used()), k84: Goes(two, bs, cs, G.At.away.now()), h: Ht.Hears(bs, two, m, ks, p, k, c)) -> Ht.Hears(cs, two, m, ks, p, k, c):
  match ks h:
    case S.Cells{_, _, _, _} Tuple{+us, Tuple{+u, Tuple{+a, Tuple{+hu, Tuple{+ha, +r}}}}}:
      (us, (u, (a, (k80(u)(hu), (k84(a)(ha), r)))))

def heard.same(l: Nat, +two: Nat, +w: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +m: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32, k80: Goes(two, bs, cs, G.At.used()), k84: Goes(two, bs, cs, G.At.away.now()), j84: Goes(two, bs, cs, G.At.away.now()), h: L.Heard.now(l, bs, two, w, ks, m, p, k, c)) -> L.Heard.now(l, cs, two, w, ks, m, p, k, c):
  match l h:
    case 0n Tuple{h1, h2}:
      (hears(two, bs, cs, m, ks, p, k, c, k80, k84, h1), away.same(two, w, bs, cs, P.Lanes.less(N.Cells.lanes(ks), 0n), P.Lanes.less(N.Cells.lanes(ks), 0n), {==}, j84, h2))
    case 1n++i Tuple{_, h2}:
      (Unit{}, away.same(two, w, bs, cs, P.Lanes.less(N.Cells.lanes(ks), 1n+i), P.Lanes.less(N.Cells.lanes(ks), 1n+i), {==}, k84, h2))

# LEMMA. Without pieces
def heard.none(l: Nat, +two: Nat, +w: Nat, +bs: Mm.Buffers, +m: U32, +ks: S.Cells, +p: U32, +k: U32, +c: U32, +e: {U32.is_eq(m, G.Mode.many()) == False{} : Bool}, +hw: Gc.Le(1n, w), +hu: S.Link.is(bs, two, G.At.used(), 0), +ha: S.Link.is(bs, two, G.At.away.now(), 0), +h: N.Alone.first(ks)) -> L.Heard.now(l, bs, two, w, ks, m, p, k, c):
  match l:
    case 0n:
      (Ht.hears.none(bs, two, m, ks, p, k, c, 0, 0, e, hu, ha), away.less(two, w, bs, N.Cells.lanes(ks), 0n, away.alone(two, w, bs, ks, hw, h)))
    case 1n++i:
      (Unit{}, away.less(two, w, bs, N.Cells.lanes(ks), 1n+i, away.alone(two, w, bs, ks, hw, h)))
