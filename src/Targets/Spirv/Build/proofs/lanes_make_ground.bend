# lanes: the pieces come, and what the checkpoint needs of the cells
# ==================================================================
#
# N.Check.kept after Pieces.make: no place of a lane is in the checkpoint, each shown cell is on one side of its end, and those before it point only to such ones. For a first checkpoint all cells are before it; with one that is
# there the old cells of the lane are behind it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_fresh.bend as Fr
import ./lanes_checkpoint.bend as Ck
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_ground.bend as E
import ./lanes_ground_start.bend as St
import ./lanes_ground_turn.bend as T

# The shown cells before the word b, and those behind it
# ------------------------------------------------------

def sides.all(ps: H.Spots(), +b: Nat, h: Ap.Within(ps, 0n, b)) -> N.Shown.sides(ps, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{Tuple{_, r}, t}:
      (Inl{r}, sides.all(rest, b, t))

def low.all(ps: H.Spots(), +b: Nat, h: Ap.Within(ps, 0n, b)) -> {N.Shown.low(ps, b) == ps : H.Spots()}:
  match ps h:
    case Nil{} _:
      {==}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{Tuple{_, r}, t}:
      %Equal.sym(Bool, Nat.is_le(Nat.add(n, a), b), True{}, r) : {Bool.pick(H.Spots(), _, Con{Gc.Spot{a, n}, N.Shown.low(rest, b)}, N.Shown.low(rest, b)) == Con{Gc.Spot{a, n}, rest} : H.Spots()}
      Equal.cong(H.Spots(), H.Spots(), qs => Con{Gc.Spot{a, n}, qs}, N.Shown.low(rest, b), rest, low.all(rest, b, t))

def cells.within(ps: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(ps, lo, hi)) -> Ap.Within(H.Spots.cells(ps), lo, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      cells.within(rest, lo, hi, t)
    case Con{Gc.Spot{_, 1n+_}, rest} Tuple{e, t}:
      (e, cells.within(rest, lo, hi, t))

def within.app(ps: H.Spots(), +qs: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(ps, lo, hi), g: Ap.Within(qs, lo, hi)) -> Ap.Within(Ap.app(ps, qs), lo, hi):
  match ps h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{e, t}:
      (e, within.app(rest, qs, lo, hi, t, g))

def below.within(ps: H.Spots(), +a: Nat, +b: Nat, +l: Gc.Le(a, b), h: S.Spots.below(ps, a)) -> Ap.Within(ps, 0n, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, +n}, rest} Tuple{e, t}:
      ((K.le.of_zero(x), K.le.trans(Nat.add(n, x), a, b, (%K.add.comm(x, n) : Gc.Le(_, a); e), l)), below.within(rest, a, b, l, t))

def within.zero(ps: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(ps, lo, hi)) -> Ap.Within(ps, 0n, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+x, _}, rest} Tuple{Tuple{_, r}, t}:
      ((K.le.of_zero(x), r), within.zero(rest, lo, hi, t))

def Shown(+shown: H.Spots(), +olds: H.Spots()) -> H.Spots():
  Ap.app(H.Spots.cells(olds), shown)

# what is shown points only to what is shown: so the old cells of the lane may be shown too
def Shut(+m: H.Mem(), +shown: H.Spots(), +olds: H.Spots()) -> Data:
  Lh.Closed(Shown(shown, olds), Shown(shown, olds), m)

# LEMMA: all shown cells are before a first checkpoint
def first.cells(+m: H.Mem(), +shown: H.Spots(), +olds: H.Spots(), +old: Nat, +top: Nat, +b: Nat, +ob: Gc.Le(old, b), +tb: Gc.Le(top, b), bs: S.Spots.below(shown, old), wo: Ap.Within(olds, old, top), sh: Shut(m, shown, olds)) ->
  Gc.And(N.Shown.sides(Shown(shown, olds), b), Lh.Closed(N.Shown.low(Shown(shown, olds), b), N.Shown.low(Shown(shown, olds), b), m)):
  +w = {within.app(H.Spots.cells(olds), shown, 0n, b, cells.within(olds, 0n, b, within.zero(olds, old, b, Ap.within.up(olds, old, top, b, tb, wo))), below.within(shown, old, b, ob, bs)) : Ap.Within(Shown(shown, olds), 0n, b)}
  (sides.all(Shown(shown, olds), b, w), (%Equal.sym(H.Spots(), N.Shown.low(Shown(shown, olds), b), Shown(shown, olds), low.all(Shown(shown, olds), b, w)) : Lh.Closed(_, _, m); sh))

# the old cells of the lane are behind the start of its old space
def cells.news(ps: H.Spots(), +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +top: Nat, +lo: Nat, h: Ap.Within(ps, old, top)) -> T.News(H.Spots.cells(ps), [S.Lane{l, S.Space{start, lim, base, old, r, y}}], lo):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest} Tuple{_, t}:
      cells.news(rest, l, start, lim, base, old, r, y, top, lo, t)
    case Con{Gc.Spot{_, 1n+(+n)}, rest} Tuple{Tuple{e, _}, t}:
      ((K.le.of_zero(n), Inr{Inl{Inr{e}}}), cells.news(rest, l, start, lim, base, old, r, y, top, lo, t))

# LEMMA: with a checkpoint the old cells of the lane are behind it
def more.cells(+m: H.Mem(), +shown: H.Spots(), +olds: H.Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +y: S.Lay, +top: Nat, +b: Nat, +p: N.Spaces.past([S.Lane{0n, S.Space{start, lim, base, old, r, y}}], b), +wo: Ap.Within(olds, old, top),
  h: Gc.And(N.Shown.sides(shown, b), Lh.Closed(N.Shown.low(shown, b), N.Shown.low(shown, b), m))) -> Gc.And(N.Shown.sides(Shown(shown, olds), b), Lh.Closed(N.Shown.low(Shown(shown, olds), b), N.Shown.low(Shown(shown, olds), b), m)):
  (sd, cl) = h
  +ss = {[S.Lane{0n, S.Space{start, lim, base, old, r, y}}] : List<&2, S.Lane>}
  +ns = {cells.news(olds, 0n, start, lim, base, old, r, y, top, b, wo) : T.News(H.Spots.cells(olds), ss, b)}
  (T.sides.app(H.Spots.cells(olds), shown, ss, b, b, p, K.le.refl(b), ns, sd), (%Equal.sym(H.Spots(), N.Shown.low(Shown(shown, olds), b), N.Shown.low(shown, b), T.low.app(H.Spots.cells(olds), shown, ss, b, b, p, K.le.refl(b), ns)) : Lh.Closed(_, _, m); cl))

# No lane writes there
# --------------------

def watch.low(+base: Nat, +x: Nat, h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +le: Gc.Le(base, x)) -> Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), x):
  L.fst(Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), x), Unit, Cp.watched(base, x, h4, le))

# LEMMA: for a first checkpoint. The old space of the lane is that of one lane
def first.clear(+y: Rt.Layout, +b: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +base: Nat, +e: Nat, +next: Nt.Wd, +notes: H.Spots(), +lb: Gc.Le(Rt.Layout.old(y), b), bn: S.Spots.below(notes, Rt.Layout.old(y)), h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), le: Gc.Le(base, Rt.Layout.old(y))) ->
  E.Clear(y, b, Ap.app(Fr.Pieces(n, b, p), notes), [S.Lane{0n, Ck.After(y, k, base, n, b, p, nb, e, next)}]):
  St.clear.made(y, b, b, n, p, nb, k, base, e, next, notes, lb, K.le.refl(b), St.notes.before(notes, Rt.Layout.old(y), E.Below(y, b), bn), Inl{watch.low(base, Rt.Layout.old(y), h4, le)})

def watch.was(+y: Rt.Layout, +b: Nat, +x: Nat, h: Gc.Alt(Gc.Le(Nat.add(E.Below(y, b), Rt.Layout.old(y)), x), Gc.Le(Nat.add(S.Watch.words(), x), Rt.Layout.old(y)))) -> Gc.Alt(Gc.Le(Nat.add(S.Watch.words(), x), Rt.Layout.old(y)), Gc.Le(b, x)):
  match h:
    case Inl{e}:
      Inr{K.le.trans(b, Nat.add(E.Below(y, b), Rt.Layout.old(y)), x, Ap.end.up(Rt.Layout.old(y), b), e)}
    case Inr{e}:
      Inl{e}

def first.watch(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +r: Gc.Regs, +z: S.Lay, +x: Nat, +k: Nat, h: Hp.Spots.apart(S.Spaces.spans([S.Lane{0n, S.Space{start, lim, base, old, r, z}}], y), x, k)) -> Gc.Alt(Gc.Le(Nat.add(k, x), Nat.sub(base, S.Watch.words())), Gc.Le(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), x)):
  (a, _) = h
  a

# LEMMA: with a checkpoint that is there
def more.clear(+y: Rt.Layout, +b: Nat, +b1: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +base: Nat, +e: Nat, +next: Nt.Wd, +notes: H.Spots(), +start: Nat, +lim: Nat, +old: Nat, +r: Gc.Regs, +z: S.Lay, +lb: Gc.Le(Rt.Layout.old(y), b), +bb: Gc.Le(b, b1), h: E.Clear(y, b, notes, [S.Lane{0n, S.Space{start, lim, base, old, r, z}}])) ->
  E.Clear(y, b, Ap.app(Fr.Pieces(n, b1, p), notes), [S.Lane{0n, Ck.After(y, k, base, n, b1, p, nb, e, next)}]):
  +sp = {S.Spaces.spans([S.Lane{0n, S.Space{start, lim, base, old, r, z}}], y) : H.Spots()}
  +x = Rt.Layout.old(y)
  +j = E.Below(y, b)
  +c = Ap.apart.app(notes, sp, x, j, h)
  St.clear.made(y, b, b1, n, p, nb, k, base, e, next, notes, lb, bb, L.fst(Hp.Spots.apart(notes, x, j), Hp.Spots.apart(sp, x, j), c), watch.was(y, b, Nat.sub(base, S.Watch.words()), first.watch(y, start, lim, base, old, r, z, x, j, L.snd(Hp.Spots.apart(notes, x, j), Hp.Spots.apart(sp, x, j), c))))
