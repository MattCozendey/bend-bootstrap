# The state "off" when a lane from 1 on has made its turn
# =======================================================
#
# The first lane has begun a new epoch in this dispatch (L.Open.off.far of ./lanes_lane.bend), and the lane 1 + j still works in the old one. As ./lanes_rest_all.bend for the state "on".
#
#   Off.law    all that is not of the lane stays, also the place where the program goes on

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Al
import ./lanes_rest_root.bend as Ro
import ./lanes_fewer_state.bend as Fs

# LAW, open
def Off.law() -> Type:
  @+nr: Maybe<&2, N.Far> -> @+g: N.Prog -> @+q: Ss.Fix -> @+s: Fl.Step -> @+r: U32 -> @+e: U32 -> @+wd: Nat -> @+j: Nat -> @+rs: Re.Recs() -> @+ls: List<&2, U32> -> @+gone: Re.Spots() -> @+cs: S.Cells -> @+cs2: S.Cells -> @+u: Mm.Buffers -> @+w: Mm.Buffers ->
    @+a: S.All -> @+w0: Nat -> @+p: U32 -> @+k: U32 -> @+c: U32 -> Gc.Le(wd, 64n) -> Gc.Le(w0, 64n) -> S.Yes(U32.is_lt(r, 2)) ->
      Re.Step(g, 1n+j, rs, ls, gone, cs, cs2, u, w) -> Re.Links.miss(ls) -> Re.Echo.over(g, 1n+j, ls, u) -> Al.Recs.right(rs, 1n+j, a, u) -> Al.Ids.noted(a, cs) -> Al.Ids.noted(a, cs2) -> Al.Told.new(g, rs, cs, cs2, w) -> Ro.Grows.lane(1n+j, g, q, gone, cs, cs2, N.All.check(a)) ->
        Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs, u, p, k, c) -> Fs.But.off(nr, N.Turn{g, q, s, r, e, wd}, 1n+j, w0, a, cs2, w, p, k, c)
