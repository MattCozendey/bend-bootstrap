# lanes: the pieces come, and all before them stays
# =================================================
#
# Pieces.make of ../../Machine/group.bend on the memory of the first lane, which is alone and has just collected: its nursery is empty. Its old cells are shown from now on, so nobody writes them. The n pieces of p words start at b,
# behind the old space, and the lane goes on behind them, with a nursery of nb words.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_fresh.bend as Fr
import ./lanes_kept_last.bend as La
import ./lanes_areas.bend as Ae

# the first lane after a collection
def Before(+start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots()) -> S.Space:
  S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}

# and after Pieces.make. k: Slack()
def After(+y: Rt.Layout, +k: Nat, +base: Nat, +n: Nat, +b: Nat, +p: Nat, +nb: Nat, +e: Nat, +next: Nt.Wd) -> S.Space:
  +u = Fr.Pieces.end(n, b, p)
  Sh.Space.empty(k, u, Nat.sub(Nat.add(nb, u), Rt.Layout.spare(y)), base, Nat.add(nb, u), e, next)

def Cells.made(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +olds: H.Spots(), +k: Nat, +base: Nat, +n: Nat, +b: Nat, +p: Nat, +nb: Nat, +e: Nat, +next: Nt.Wd) -> S.Cells:
  S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(n, b, p), notes), [S.Lane{0n, After(y, k, base, n, b, p, nb, e, next)}]}

# STATEMENT. Each word still has one lane that may write it, and no lane writes before b
def Made() -> Type:
  @+y: Rt.Layout -> @+k: Nat -> @+m: H.Mem() -> @+shown: H.Spots() -> @+notes: H.Spots() -> @+start: Nat -> @+lim: Nat -> @+base: Nat -> @+old: Nat -> @+hp: Nat -> @+from: Nt.Wd -> @+to: Nt.Wd -> @+top: Nat -> @+full: Nat -> @+end: Nat -> @+next: Nt.Wd -> @+olds: H.Spots() ->
    @+n: Nat -> @+b: Nat -> @+p: Nat -> @+nb: Nat -> @+e: Nat -> S.Cells.fine(y, S.Cells{m, shown, notes, [S.Lane{0n, Before(start, lim, base, old, hp, from, to, top, full, end, next, olds)}]}) -> N.Spaces.order([S.Lane{0n, Before(start, lim, base, old, hp, from, to, top, full, end, next, olds)}], y) ->
      Gc.Le(4n, Nat.sub(base, S.Watch.words())) -> Gc.Le(top, b) -> Gc.Le(Rt.Layout.spare(y), nb) -> Gc.Le(Nat.add(nb, Fr.Pieces.end(n, b, p)), e) ->
        Gc.And(S.Cells.fine(y, Cells.made(y, m, shown, notes, olds, k, base, n, b, p, nb, e, next)), Gc.And(N.Spaces.order([S.Lane{0n, After(y, k, base, n, b, p, nb, e, next)}], y), N.Spaces.past([S.Lane{0n, After(y, k, base, n, b, p, nb, e, next)}], b)))
