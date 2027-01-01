# The task behind the turn to the next known call
# ===============================================
#
# As ./lanes_behind_now.bend, for a pass that is the turn of the machine alone (./lanes_inside_hop_saved.bend). LEMMA now

import Base
import ./lanes_behind_open.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_holds.bend as H
import ./lanes_here_thin.bend as Ht
import ./lanes_lane_call.bend as Lc
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_meets.bend as Me
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Mr
import ./lanes_now.bend as N
import ../../../../Compiler/Native/impl.bend as Nt
import ./lanes_next_on.bend as On
import ./lanes_pieces.bend as P
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_behind_still.bend as Sl
import ./lanes_saves_on.bend as So
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_next_start.bend as St
import ./lanes_turns.bend as Tu
import ./lanes_walk_turn.bend as Wt
import ./lanes_behind_here.bend as Be
import ./lanes_behind_next.bend as Bn
import ./lanes_inside_ahead.bend as Ah
import ./lanes_joins_parked.bend as Jd
import ./lanes_here_state.bend as He
import ./lanes_behind_saved.bend as Sv0
import ./lanes_inside_hop_saved.bend as Kp
import ./lanes_behind_now.bend as Nb

def Es() -> Data:
  List<&2, S.Entry>

def Notes() -> Data:
  List<&2, S.Noted>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def sized.w(+two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +ns: Notes(), +ys: N.Halfs(), +z: S.Cpu, +v2: Mm.Buffers, +vs: List<&2, U32>, +v: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, h: Kp.Behind(two, own, es, ns, ys, z, v2, vs, v, qs, w)) -> So.Sized(two, w):
  ((a, _), _) = h
  a

def now.of(+k1: Nat, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +pg: Nat, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Nb.Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Nb.Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers,
  +u0: Mm.Buffers, +qq: Nat, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w1: Nt.Wd, +m2: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, +ds: Mm.Buffers,
  old: Gc.And(Sv0.Before(N.Prog{ps, n, y, top, two, ms}, ep, said, l, own, es, s, vs, v), Gc.And(S.Records.at(es, S.Cells{m1, shown, notes, ss}), Gc.And(N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))), N.Halves.start(ys, hs)))), +vo: S.View.of(u0, l, two, So.Out(two, vs, v)), sa: Be.Stands(N.Prog{ps, n, y, top, two, ms}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sd: Bn.Stood(y, n, ms, S.Cells{m1, shown, notes, ss}, u0, l, s, qq),
  ha: Me.Here(N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +h: Me.Next(1n+k1, N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Me.Pose{e, w1, m2, s2, zs}, z1, u1, hs), sn: Gc.And(Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), {Mr.Read(v2, 0, 0) == Mr.Read(t2, 0, 0) : Nb.Mu()}),
  +bh: Kp.Behind(two, own, es, ns, ys, z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +lk: Tu.Space.like(s, s2), fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: St.Joins(own, e, es, ns, ys, On.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two)) ->
  Lc.Start.now(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, ds, l, own, e, es):
  match old:
    case Tuple{+bf, Tuple{+rc, +nh}}:
      +g = {N.Prog{ps, n, y, top, two, ms} : N.Prog}
      +cs = {S.Cells{m1, shown, notes, ss} : S.Cells}
      +cs2 = {S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)} : S.Cells}
      +r2 = {Jd.records(es, m1, shown, notes, ss, P.Lanes.put(ss, l, s2), rc) : S.Records.at(es, cs2)}
      +sz = {Nb.size.v(g, ep, said, l, own, es, s, vs, v, bf) : So.Sized(two, v)}
      +sw = {sized.w(two, own, es, ns, ys, z1, v2, vs, v, qs, w, bh) : So.Sized(two, w)}
      Nb.start.of(k1, ps, n, y, top, two, ms, q, pg, ep, said, l, own, c, es, s, k, z, b, m, ks, hs, ns, ys, vs, v, u0, qq, m1, shown, notes, ss, e, w1, m2, s2, zs, z1, u1, t2, v2, qs, w, ds, rc, nh, ha, h,
        Nb.stands(g, q, cs, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m, sa), sn, Nb.one(l, two, vs, v, qs, w, u0, sz, sw, e1, vo), sd, fr, jn,
        Kp.saved(g, ep, said, l, own, es, ns, ys, s, s2, cs2, z1, v2, vs, v, qs, w, ds, bf, bh, vw, e1, lk, r2))

def now(+k1: Nat, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +pg: Nat, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Nb.Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Nb.Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers,
  +u0: Mm.Buffers, +qq: Nat, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w1: Nt.Wd, +m2: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, +ds: Mm.Buffers,
  old: Nb.Old(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u0, l, two, So.Out(two, vs, v)), sa: Be.Stands(N.Prog{ps, n, y, top, two, ms}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sd: Bn.Stood(y, n, ms, S.Cells{m1, shown, notes, ss}, u0, l, s, qq),
  ha: Me.Here(N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +h: Me.Next(1n+k1, N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Me.Pose{e, w1, m2, s2, zs}, z1, u1, hs), sn: Gc.And(Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), {Mr.Read(v2, 0, 0) == Mr.Read(t2, 0, 0) : Nb.Mu()}),
  +bh: Kp.Behind(two, own, es, ns, ys, z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +lk: Tu.Space.like(s, s2), fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: St.Joins(own, e, es, ns, ys, On.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two)) ->
  Lc.Start.now(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, ds, l, own, e, es):
  now.of(k1, ps, n, y, top, two, ms, q, pg, ep, said, l, own, c, es, s, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, u0, qq, m1, shown, notes, ss, e, w1, m2, s2, zs, z1, u1, t2, v2, qs, w, ds, Nb.before(ps, n, y, top, two, ms, ep, said, l, own, c, es, S.Cells{m1, shown, notes, ss}, s, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, old), vo, sa, sd, ha, h, sn, bh, vw, e1, lk, fr, jn)
