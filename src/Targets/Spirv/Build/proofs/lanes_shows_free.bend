# lanes: the cells after Show are free, also behind a new nursery
# ===============================================================
#
# ./lanes_shows_cells.bend says that the cells are fine after each of the two steps of Show: the lane shows what it made, and then it may take a new nursery behind its old space. Here is one law for both, with the space Ss.Showed of the code. b: whether the lane was in its nursery; q: whether it takes a new one; g: whether its memory gets longer for that.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_fresh.bend as Fr
import ./lanes_show.bend as Sh
import ./lanes_make_numbers.bend as Mn
import ./lanes_show_space.bend as Ss
import ./lanes_shows_cells.bend as Ce

def Lanes() -> Data:
  List<&2, S.Lane>

# the space of a lane whose old space ends at a, after it took a new nursery or none
def Then(+q: Bool, +g: Bool, +t: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +en: Nat, +np: Nat, +next: Nt.Wd) -> S.Space:
  Sh.Space.slack(t, Ss.At(q, a, hp), Ss.At(q, Nat.sub(Ss.Far(np, a), 64n), lim), base, Ss.At(q, Ss.Far(np, a), a), Ss.At(Bool.and(q, g), Mn.W(Mn.Pages(Ss.Far(np, a))), en), next)

# a new nursery fits: it ends in the memory of the lane, which gets longer for the first lane only
def Fits(q: Bool, +g: Bool, l: Nat, +a: Nat, +en: Nat, +np: Nat) -> Data:
  match q l:
    case False{} _:
      Unit
    case True{} 0n:
      Gc.Le(Ss.Far(np, a), Ss.At(g, Mn.W(Mn.Pages(Ss.Far(np, a))), en))
    case True{} 1n+_:
      Gc.And({g == False{} : Bool}, Gc.Le(Ss.Far(np, a), en))

# the second step
def step(q: Bool, g: Bool, l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +en: Nat, +np: Nat, +next: Nt.Wd, +sp: {Rt.Layout.spare(y) == 64n : Nat}, +wa: Fr.Below([Sh.Watch(base)], a), +sn: Gc.Le(64n, Ss.Far(np, a)),
  f: Fits(q, g, l, a, en, np), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Sh.Space.slack(t, hp, lim, base, a, en, next))})) -> S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, l, Then(q, g, t, hp, lim, base, a, en, np, next))}):
  match q g l f:
    case False{} _ _ _:
      fine
    case True{} g 0n f:
      +e2 = Ss.At(g, Mn.W(Mn.Pages(Ss.Far(np, a))), en)
      %sp : S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, 0n, Sh.Space.slack(t, a, Nat.sub(Ss.Far(np, a), _), base, Ss.Far(np, a), e2, next))})
      Ce.first(y, t, t, m, shown, notes, ss, hp, lim, base, a, en, next, Mn.W(np), e2, wa, (%Equal.sym(Nat, Rt.Layout.spare(y), 64n, sp) : Gc.Le(_, Ss.Far(np, a)); sn), f, fine)
    case True{} True{} 1n+(+i) Tuple{e, _}:
      K.ft(S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, 1n+i, Then(True{}, True{}, t, hp, lim, base, a, en, np, next))}), e)
    case True{} False{} 1n+(+i) Tuple{_, le}:
      %sp : S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, 1n+i, Sh.Space.slack(t, a, Nat.sub(Ss.Far(np, a), _), base, Ss.Far(np, a), en, next))})
      Ce.helper(y, t, t, m, shown, notes, ss, i, hp, lim, base, a, en, next, Mn.W(np), (%Equal.sym(Nat, Rt.Layout.spare(y), 64n, sp) : Gc.Le(_, Ss.Far(np, a)); sn), le, fine)
