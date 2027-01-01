# The pass that ends at the next call, with the whole state behind it
# ==================================================================
#
# As the end of ./lanes_behind_ends.bend, for a pass that is the turn of the machine alone: y is the lane behind the pass, and it works on or is done. LEMMA goes: with the state behind it (Then of ./lanes_behind_after.bend), this is Goes of ./lanes_stay_kind.bend

import Base
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_inside_law.bend as I
import ./lanes_lane.bend as L
import ./lanes_lane_named.bend as Ln
import ./lanes_next_call.bend as Nc
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Sk
import ./lanes_behind_ends.bend as Be2
import ./lanes_behind_after.bend as Af

# the lane behind the pass works on, or is done
def ends(+h: L.Here, +y: Me.St, +w: Me.St, +z9: Me.St, +ds: S.Cells, +b: S.All, +i: N.Far, be: I.Behind(h, y), +sv: I.Saves(h, y, w), +op: Ln.Called.open(h, z9, ds, b, i, w), +t: Sk.Turned(Some{ds}, Some{ds}, h, C.St.bs(w)), +wi: Sk.With(Some{ds}, h, i, b, C.St.bs(w))) -> Sk.Ends(h, Some{ds}, b, w, y, w, b, i):
  match be:
    case Tuple{+kl, Inl{+wk}}:
      (Some{ds}, ((wi, t), Inl{((wk, Be2.new.on(False{}, h, z9, y, w, ds, b, i, kl, sv, op)), Inl{{==}})}))
    case Tuple{+kl, Inr{+st}}:
      (Some{ds}, ((wi, t), Inr{(st, Be2.new.on(True{}, h, z9, y, w, ds, b, i, kl, sv, op))}))

# LEMMA. y: the lane behind the pass, w: what it saves there
def goes(+h: L.Here, +x: Me.St, +u: Me.St, +y: Me.St, +w: Me.St, +z9: Me.St, +cs: S.Cells, +ds: S.Cells, +xs: Be2.Ts(), +ys: Be2.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +i: N.Far, +pa: L.Pass(L.Here.n(h), x, y), +be: I.Behind(h, y), +sv: I.Saves(h, y, w), th: Af.Then(h, cs, ds, Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, es), ys, sd, ck), i, C.St.bs(w), z9)) -> Sk.Goes(h, x, u, Nc.With(xs, Nc.Runs(L.Here.l(h), own, c, es), ys, sd, ck), Some{cs}):
  (me, (_, ((+on, +fr), +op))) = th
  +b = Nc.With(xs, Nc.Runs(L.Here.l(h), own, e, es), ys, sd, ck)
  (0n, (y, (w, (b, (i, (me, ((y, (pa, {==})), Be2.ends(h, u, w, y, w, cs, ds, xs, ys, sd, ck, own, c, e, es, b, i, fr, on, ends(h, y, w, z9, ds, b, i, be, sv, op, Be2.self.turned(h, C.St.bs(w), cs, ds, fr), Be2.open.with(h, z9, ds, b, i, w, op))))))))))

