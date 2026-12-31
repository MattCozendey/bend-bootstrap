# The watched frames of a lane
# ============================
#
# A lane writes pointers to its forks in words that no cell has (S.Space.watch). So all that it holds stays.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/frames.bend as Fr
import ../../Link/proofs/refs.bend as Rf
import ../../tuning.bend as Tune
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as A
import ./lanes_jumps.bend as J

# Where they are
# --------------

# the place of the watched frames of s
def Area(s: S.Space) -> H.Spots():
  match s:
    case S.Space{_, _, +base, _, _, _}:
      [Gc.Spot{Nat.sub(base, S.Watch.words()), S.Watch.words()}]

def fst(-A: Data, -B: Data, h: Gc.And(A, B)) -> A:
  (a, _) = h
  a

def snd(-A: Data, -B: Data, h: Gc.And(A, B)) -> B:
  (_, b) = h
  b

def Apart.spans(+y: Rt.Layout, +s: S.Space) -> Data:
  S.Yes(S.Spots.are_apart(S.Space.spans(y, s)))

# the first lane of the list, or one of the rest
def pick(-P: S.Space -> Data, b: Bool, +rest: List<&2, S.Lane>, +l: Nat, +s0: S.Space, +s: S.Space, e: A.Next(rest, l, s0, s, b), a: P(s0), ih: A.Of(rest, l, s) -> P(s)) -> P(s):
  match b:
    case True{}:
      %K.some.inj(S.Space, s0, s, e) : P(_)
      a
    case False{}:
      ih(e)

def left.miss(xs: H.Spots(), +ys: H.Spots(), +a: Gc.Spot, +h: S.Yes(S.Spots.miss(A.app(xs, ys), a))) -> S.Yes(S.Spots.miss(xs, a)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(S.Spot.is_apart(a, x), S.Spots.miss(rest, a), K.and.l(S.Spot.is_apart(a, x), S.Spots.miss(A.app(rest, ys), a), h), left.miss(rest, ys, a, K.and.r(S.Spot.is_apart(a, x), S.Spots.miss(A.app(rest, ys), a), h)))

def left.are(xs: H.Spots(), +ys: H.Spots(), +h: S.Yes(S.Spots.are_apart(A.app(xs, ys)))) -> S.Yes(S.Spots.are_apart(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{+x, +rest}:
      K.and.i(S.Spots.miss(rest, x), S.Spots.are_apart(rest), left.miss(rest, ys, x, K.and.l(S.Spots.miss(A.app(rest, ys), x), S.Spots.are_apart(A.app(rest, ys)), h)), left.are(rest, ys, K.and.r(S.Spots.miss(A.app(rest, ys), x), S.Spots.are_apart(A.app(rest, ys)), h)))

# the three places of one lane are apart from each other
def own(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, e: A.Of(ss, l, s), +h: S.Yes(S.Spots.are_apart(S.Spaces.spans(ss, y)))) -> Apart.spans(y, s):
  match ss:
    case Nil{}:
      K.none.some(S.Space, Apart.spans(y, s), s, e)
    case Con{S.Lane{+k, +s0}, +rest}:
      pick(x => Apart.spans(y, x), Nat.is_eq(k, l), rest, l, s0, s, e, left.are(S.Space.spans(y, s0), S.Spaces.spans(rest, y), h),
        e0 => own(rest, y, l, s, e0, fst(S.Yes(S.Spots.are_apart(S.Spaces.spans(rest, y))), A.Apart(S.Space.spans(y, s0), S.Spaces.spans(rest, y)), A.are.app(S.Space.spans(y, s0), S.Spaces.spans(rest, y), h))))

# the other two places of a lane
def Room(+y: Rt.Layout, s: S.Space) -> H.Spots():
  match s:
    case S.Space{+start, +lim, +base, +old, r, _}:
      [Gc.Spot{start, Nat.sub(Nat.add(Rt.Layout.spare(y), lim), start)}, Gc.Spot{old, Nat.sub(Gc.Regs.end(r), old)}]

def room(+y: Rt.Layout, s: S.Space, +h: Apart.spans(y, s)) -> A.Apart(Room(y, s), Area(s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, +c} h0:
      +ls = Room(y, S.Space{start, lim, base, old, r, c})
      +a = Nat.sub(base, S.Watch.words())
      A.apart.sym([Gc.Spot{a, S.Watch.words()}], ls, (A.miss.apart(ls, a, S.Watch.words(), K.and.l(S.Spots.miss(ls, Gc.Spot{a, S.Watch.words()}), S.Spots.are_apart(ls), h0)), Unit{}))

def cells(+y: Rt.Layout, s: S.Space, fit: S.Space.fit(y, s), h: A.Apart(Room(y, s), Area(s))) -> Gc.And(A.Apart(A.Lay.new(S.Space.lay(s)), Area(s)), A.Apart(A.Lay.old(S.Space.lay(s)), Area(s))):
  match s fit h:
    case S.Space{+start, +lim, +base, +old, +r, +c} fit0 Tuple{a, Tuple{b, _}}:
      +s0 = {S.Space{start, lim, base, old, r, c} : S.Space}
      +i = A.inside(y, s0, fit0)
      +N = {A.Lay.new(c) : H.Spots()}
      +O = {A.Lay.old(c) : H.Spots()}
      (A.apart.within(N, start, A.Space.near(y, s0), Nat.sub(A.Space.near(y, s0), start), Area(s0), A.end.up(start, A.Space.near(y, s0)), a, fst(A.Within(N, start, A.Space.near(y, s0)), A.Within(O, old, A.Space.end(s0)), i)),
        A.apart.within(O, old, A.Space.end(s0), Nat.sub(A.Space.end(s0), old), Area(s0), A.end.up(old, A.Space.end(s0)), b, snd(A.Within(N, start, A.Space.near(y, s0)), A.Within(O, old, A.Space.end(s0)), i)))

# what is apart from all places of a lane is apart from its watched frames
def first(+y: Rt.Layout, +ps: H.Spots(), s: S.Space, h: A.Apart(ps, S.Space.spans(y, s))) -> A.Apart(ps, Area(s)):
  match s h:
    case S.Space{+start, +lim, +base, +old, +r, +c} h0:
      +s0 = {S.Space{start, lim, base, old, r, c} : S.Space}
      fst(A.Apart(ps, Area(s0)), A.Apart(ps, Room(y, s0)), A.apart.right(ps, Area(s0), Room(y, s0), h0))

def fits(ss: List<&2, S.Lane>, +y: Rt.Layout, +l: Nat, +s: S.Space, e: A.Of(ss, l, s), h: S.Spaces.fit(ss, y)) -> S.Space.fit(y, s):
  match ss h:
    case Nil{} _:
      K.none.some(S.Space, S.Space.fit(y, s), s, e)
    case Con{S.Lane{+k, +s0}, +rest} Tuple{a, b}:
      pick(x => S.Space.fit(y, x), Nat.is_eq(k, l), rest, l, s0, s, e, a, e0 => fits(rest, y, l, s, e0, b))

# the place is behind the word 4 of the memory, where the arrays and the bottom frame are
def behind(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, e: A.Of(ss, l, s), fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Hp.Spots.apart(Area(s), 0n, 4n):
  +all = S.Spaces.spans(ss, y)
  +a = A.places.low(y, m, shown, notes, ss, fine)
  +b = snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(A.app(notes, all), 0n, 4n), A.apart.app(shown, A.app(notes, all), 0n, 4n, a))
  +c = snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), A.apart.app(notes, all, 0n, 4n, b))
  fst(Hp.Spots.apart(Area(s), 0n, 4n), Unit, first(y, [Gc.Spot{0n, 4n}], s, A.spans.of(ss, y, l, s, [Gc.Spot{0n, 4n}], e, (c, Unit{}))))

# LEMMA: what the lane writes at its watched frames changes no word that it holds
def keeps(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: A.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, Area(s))) ->
  H.Keeps(m, S.Space.lay(s), shown, S.Puts.on(vs, m), S.Space.lay(s), shown):
  +all = S.Spaces.spans(ss, y)
  +are = A.places.are(y, m, shown, notes, ss, fine)
  +r = A.are.app(shown, A.app(notes, all), are)
  +q = A.are.app(notes, all, fst(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r))
  +ba = snd(A.Apart(shown, notes), A.Apart(shown, all), A.apart.right(shown, notes, all, snd(S.Yes(S.Spots.are_apart(A.app(notes, all))), A.Apart(shown, A.app(notes, all)), r)))
  A.keeps.of(m, S.Space.lay(s), shown, shown, Area(s),
    cells(y, s, fits(ss, y, l, s, e, fst(S.Spaces.fit(ss, y), Gc.And(S.Cells.last(y, shown, notes, ss), S.Yes(S.Spots.are_apart(Con{S.Low.words(), A.app(shown, A.app(notes, all))}))), fine)), room(y, s, own(ss, y, l, s, e, fst(S.Yes(S.Spots.are_apart(all)), A.Apart(notes, all), q)))),
    first(y, shown, s, A.spans.of(ss, y, l, s, shown, e, ba)), A.one.within(0n, 4n, 4n, Rt.Bottom.frame(), 2n, Area(s), {==}, {==}, {==}, behind(y, m, shown, notes, ss, l, s, e, fine)), Kp.more.refl(shown), vs, g)
