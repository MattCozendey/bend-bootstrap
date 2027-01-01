# A late value of a lane that works
# =================================
#
# LAW Late.law, open, of the owner of the kind lates: when a late value may be there, the search for it (Late of ../../Machine/group.bend) comes to its end. As Runs.law of ./lanes_behind_slot.bend, but from what the state says of the lane (Ground), not from the rightness of the program: a lane can use this only once, and it needs it behind the turn.

import Base
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_ground.bend as Bg
import ./lanes_calls_late.bend as Cl
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_inside_step.bend as St
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss

def Late.law() -> Type:
  @+h: L.Here -> @+x: Me.St -> @+u: Me.St -> @+a: S.All -> @+i: N.Far -> @+cs: S.Cells -> @+xs: St.Ts() -> @+ys: St.Ts() -> @+own: Maybe<&2, S.Own> -> @+c: Ss.Call -> @+es: List<&2, S.Entry> -> @+s: S.Space ->
    Lc.Bound(h) -> Bg.Ground(h, x, u, a, i, cs, xs, ys, own, c, es, s) -> Cl.Ends(h, x)
