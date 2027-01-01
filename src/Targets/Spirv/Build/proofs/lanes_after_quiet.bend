# From a state behind some code to the end of the pass, with the cells
# ====================================================================
#
# quiet of ./lanes_behind_ends.bend for code that changes the cells and the tasks: the lane is at z1 behind it, and the rest of the pass is the quiet block
#
#   after   LEMMA: After.at of ./lanes_lane_named.bend

import Base
import ./lanes_behind_ends.bend as Bq
import ../../Shader/proofs/code.bend as C
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Lnm
import ./lanes_lane_quiet.bend as Lq
import ./lanes_lane.bend as Lx
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_kind.bend as Skd
import ./lanes_inside_law.bend as I

def Mst() -> Data:
  Maybe<&2, Me.St>

def ends(+h: Lx.Here, +z: Me.St, +y: Me.St, +u: Me.St, +w: Me.St, +ds: S.Cells, +es: S.Cells, +b: S.All, +b2: S.All, +i: N.Far, r: Lq.Ready(h, y), +sv: I.Saves(h, y, w), +op: Lnm.Called.open(h, z, es, b2, i, w), +t: Skd.Turned(Some{ds}, Some{es}, h, C.St.bs(u)), +tk: Skd.Tasked(Some{ds}, Lx.Here.l(h), N.All.tasks(b), N.All.tasks(b2))) -> Skd.Ends(h, Some{ds}, b, u, y, w, b2, i):
  match r:
    case Tuple{+st, Tuple{Tuple{+k, Tuple{+lo, +mo}}, Tuple{+wt, Inl{+run}}}}:
      (Some{es}, ((Bq.open.with(h, z, es, b2, i, w, op), t), Inl{((Bq.works.on(h, y, st, run, (k, (lo, mo)), wt), Bq.new.on(False{}, h, z, y, w, es, b2, i, (k, lo), sv, op)), tk)}))
    case Tuple{_, Tuple{Tuple{+k, Tuple{+lo, _}}, Tuple{_, Inr{+run}}}}:
      (Some{es}, ((Bq.open.with(h, z, es, b2, i, w, op), t), Inr{(run, Bq.new.on(True{}, h, z, y, w, es, b2, i, (k, lo), sv, op))}))

def of(+h: Lx.Here, +z: Me.St, +z1: Me.St, +u: Me.St, +w: Me.St, +ds: S.Cells, +es: S.Cells, +b: S.All, +b2: S.All, +i: N.Far, me: N.Means(Lx.Here.t(h), b2), +op: Lnm.Called.open(h, z1, es, b2, i, w), +ec: {Lx.Does(Lc.After.code(), Lx.Here.n(h), z) == Lx.Does(Lc.Quiet.code(), Lx.Here.n(h), z1) : Mst()},
  +t: Skd.Turned(Some{ds}, Some{es}, h, C.St.bs(u)), +tk: Skd.Tasked(Some{ds}, Lx.Here.l(h), N.All.tasks(b), N.All.tasks(b2)), q: Bq.Quiet(h, z1, w)) -> Lnm.After.at(h, z, ds, b, u):
  (+y, (+r, (+k, +sv))) = q
  (y, (w, (b2, (i, (me, (Equal.trans(Mst(), Lx.Does(Lc.After.code(), Lx.Here.n(h), z), Lx.Does(Lc.Quiet.code(), Lx.Here.n(h), z1), Some{y}, ec, r), ends(h, z1, y, u, w, ds, es, b, b2, i, k, sv, op, t, tk)))))))

# LEMMA. u: what the lane would save at z if nothing more came, w: what it saves now. ds, b: the cells and the tasks of u, es, b2, i: those of w
def after(+h: Lx.Here, +z: Me.St, +z1: Me.St, +u: Me.St, +w: Me.St, +ds: S.Cells, +es: S.Cells, +b: S.All, +b2: S.All, +i: N.Far, +bd: Lc.Bound(h), me: N.Means(Lx.Here.t(h), b2), +v: Lnm.Called.vars(Lc.Quiet.code(), h, z1), +r: Lnm.Called.runs(h, z1, w), +op: Lnm.Called.open(h, z1, es, b2, i, w),
  +ec: {Lx.Does(Lc.After.code(), Lx.Here.n(h), z) == Lx.Does(Lc.Quiet.code(), Lx.Here.n(h), z1) : Mst()}, +t: Skd.Turned(Some{ds}, Some{es}, h, C.St.bs(u)), +tk: Skd.Tasked(Some{ds}, Lx.Here.l(h), N.All.tasks(b), N.All.tasks(b2))) -> Lnm.After.at(h, z, ds, b, u):
  of(h, z, z1, u, w, ds, es, b, b2, i, me, op, ec, t, tk, Bq.ready(Lc.Quiet.code(), h, z1, w, es, b2, i, bd, v, r, op, {==}))
