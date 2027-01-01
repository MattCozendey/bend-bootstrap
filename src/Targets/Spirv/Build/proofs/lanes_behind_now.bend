# The task of the lane at its next call
# =====================================
#
# From the walk to the next call (Came of ./lanes_behind_open.bend), and the words that the lane has at the end of its pass (Behind of ./lanes_behind_saved.bend): LEMMA now, the own task is at the start of the call e in the buffers that the lane saves (Start.now of ./lanes_lane_call.bend).
# Old: what the state before the pass says of the task. Put: what each kind of jump has to show of its frames and of the word that says where its value goes

import Base
import ./lanes_apart.bend as Ap
import ./lanes_block.bend as Bl
import ./lanes_behind_open.bend as Bo
import ./lanes_next_cells.bend as Ce
import ./lanes_inside_clause.bend as Cl
import ./lanes_call_now.bend as Cn
import ./lanes_next_done.bend as Dn
import ./lanes_due_places.bend as Dp
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../Machine/group.bend as G
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_grow.bend as Go
import ./lanes_ground.bend as Gr
import ../../../../Shared/proofs/u32_group.bend as Gu
import ./lanes_holds.bend as H
import ./lanes_here_flat.bend as Hf
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_here_thin.bend as Ht
import ./lanes_jumps.bend as J
import ./lanes_next_joined.bend as Jo
import ../../../../Shared/proofs/kit.bend as K
import ./lanes_lane_call.bend as Lc
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_main.bend as M
import ./lanes_meets.bend as Me
import ./lanes_next_means.bend as Me2
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Mr
import ./lanes_meets.bend as Mt
import ./lanes_next_moved.bend as Mv
import ./lanes_now.bend as N
import ./lanes_next_call.bend as Nc
import ./lanes_next_watch.bend as Nh
import ./lanes_next_memory.bend as Nm
import ./lanes_next_notes.bend as No
import ./lanes_start_saved.bend as Ns
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ./lanes_next_watched.bend as Nw
import ./lanes_next_opens.bend as Nx
import ./lanes_next_on.bend as On
import ./lanes_own_view.bend as Oo
import ./lanes_next_over.bend as Ov
import ./lanes_pieces.bend as P
import ./lanes_place_state.bend as Ps
import ../../../../Shared/proofs/numop.bend as Q
import ./lanes_next_room.bend as Rm
import ./lanes_room.bend as Ro
import ../../../../Compiler/Runtime/impl.bend as Rt
import ./lanes_state.bend as S
import ./lanes_save_counts.bend as Sc
import ./lanes_sees.bend as Se
import ./lanes_behind_still.bend as Sl
import ./lanes_saves_on.bend as So
import ./lanes_next_space.bend as Sp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_next_start.bend as St
import ./lanes_stands_watch.bend as Sw
import ./lanes_steps.bend as T
import ./lanes_turns.bend as Tu
import ./lanes_next_view.bend as Vw
import ../../Machine/proofs/writes.bend as W
import ./lanes_watch.bend as Wa
import ./lanes_next_walk.bend as Wk
import ./lanes_walk_turn.bend as Wt
import ./lanes_next_way.bend as Wy
import ./lanes_behind_here.bend as Be
import ./lanes_behind_next.bend as Bn
import ./lanes_behind_saved.bend as Sv
import ./lanes_behind_jump.bend as Bj
import ./lanes_inside_ahead.bend as Ah
import ./lanes_joins_parked.bend as Jd
import ./lanes_here_state.bend as He

def Es() -> Data:
  List<&2, S.Entry>

def Notes() -> Data:
  List<&2, S.Noted>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def held.mode(l: Nat, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +sz: So.Sized(two, v)) -> Se.Mode.goes(l, v, So.Out(two, vs, v), two):
  match l:
    case 0n:
      Cl.mode(two, vs, v, sz)
    case 1n+_:
      Unit{}

def cap.of(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +cs: S.Cells, +s: S.Space, +m: H.Mem(), +t: Mm.Buffers, +v: Mm.Buffers, +two: Nat, h: Se.Lane.held(l, y, ks, cs, s, m, t, v, two)) -> Se.Cap.now(l, s, v, two):
  ((_, a), _) = h
  a

# what the state before the pass says of the task
def Old(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +cs: S.Cells, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +at: Ah.At, +now: Ah.Now, +vm: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers) -> Data:
  Gc.And(Gc.And(So.Sized(N.Prog.two(g), v), Gc.And(Cl.Told(g, ep, said, l, own, es, So.Out(N.Prog.two(g), vs, v)), S.Records.at(es, cs))), Gc.And(Ah.Start.is(g, l, own, c, es, k, cs, s, at), Ah.Goes.on(g, l, own, es, cs, s, at, now, vm, v)))

def cap(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +cs: S.Cells, +s: S.Space, +z: S.Cpu, +b: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers, +sz: So.Sized(two, v),
  h: Ah.Goes.on(N.Prog{ps, n, y, top, two, ms}, l, own, es, cs, s, Ah.At{z, b, m, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, v)) -> Se.Cap.now(l, s, So.Out(two, vs, v), two):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, Tuple{+he, _}}}}:
      cap.of(l, y, ks, cs, s, m, t, So.Out(two, vs, v), two, Cl.held(l, y, ks, cs, s, m, t, v, So.Out(two, vs, v), two, Ns.sees(two, vs, v, sz), held.mode(l, two, vs, v, sz), he))

def before(+ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +cs: S.Cells, +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers,
  h: Old(N.Prog{ps, n, y, top, two, ms}, ep, said, cs, l, own, c, es, s, k, Ah.At{z, b, m, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v)) -> Gc.And(Sv.Before(N.Prog{ps, n, y, top, two, ms}, ep, said, l, own, es, s, vs, v), Gc.And(S.Records.at(es, cs), Gc.And(N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))), N.Halves.start(ys, hs)))):
  match h:
    case Tuple{Tuple{+sz, Tuple{+to, +rc}}, Tuple{Tuple{_, +nh}, +go}}:
      ((sz, (to, cap(ps, n, y, top, two, ms, l, own, es, cs, s, z, b, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, sz, go))), (rc, nh))

# the buffer 1 of the full buffers before the pass is that of the slice behind it
def one(+l: Nat, +two: Nat, +vs: List<&2, U32>, +v: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, +u: Mm.Buffers, +sz: So.Sized(two, v), +sw: So.Sized(two, w), +e: Sl.Same(v, w, 1), vw: S.View.of(u, l, two, So.Out(two, vs, v))) -> {Mm.Buffers.at(So.Out(two, qs, w), 1) == Mm.Buffers.at(u, 1) : Mb()}:
  match vw:
    case Tuple{_, Tuple{_, Tuple{+a, _}}}:
      Equal.trans(Mb(), Mm.Buffers.at(So.Out(two, qs, w), 1), Mm.Buffers.at(w, 1), Mm.Buffers.at(u, 1), Equal.sym(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(So.Out(two, qs, w), 1), Ns.sees.one(two, w, So.Out(two, qs, w), Ns.sees(two, qs, w, sw))),
        Equal.trans(Mb(), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), e, Equal.trans(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(So.Out(two, vs, v), 1), Mm.Buffers.at(u, 1), Ns.sees.one(two, v, So.Out(two, vs, v), Ns.sees(two, vs, v, sz)), a)))

def sized.w(+two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +z: S.Cpu, +v2: Mm.Buffers, +vs: List<&2, U32>, +v: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, h: Sv.Behind(two, own, es, c, z, v2, vs, v, qs, w)) -> So.Sized(two, w):
  ((a, _), _) = h
  a

# the count of the entries, and that each has a record
def Few(+own: Maybe<&2, S.Own>, +es: Es(), +ns: Notes(), +ys: N.Halfs()) -> Data:
  Gc.And(Gc.Le(J.Offered(own, es), 8n), Gc.And(Gc.Le(Nat.add(N.Task.count(own, es, ns), No.Halfs.len(ys)), 24n), Sc.Ids(es)))

def start.of(+k1: Nat, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +pg: Nat, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +vs: List<&2, U32>, +v: Mm.Buffers,
  +u0: Mm.Buffers, +qq: Nat, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w1: Nt.Wd, +m0: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, +ds: Mm.Buffers, +rc: S.Records.at(es, S.Cells{m1, shown, notes, ss}), +nh: Gc.And(N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))), N.Halves.start(ys, hs)),
  ha: Me.Here(N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +h: Me.Next(1n+k1, N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Me.Pose{e, w1, m0, s2, zs}, z1, u1, hs),
  me: Gc.And(Se.Lane.memory(ks, S.Cells{m1, shown, notes, ss}, m), N.Task.words(own, c, k, es, ns, ys, So.Out(two, vs, v), two, Se.Cells.seen(S.Cells{m1, shown, notes, ss}, m, ks), s)), sn: Gc.And(Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), {Mr.Read(v2, 0, 0) == Mr.Read(t2, 0, 0) : Mu()}),
  +e1: {Mm.Buffers.at(So.Out(two, qs, w), 1) == Mm.Buffers.at(u0, 1) : Mb()}, sd: Bn.Stood(y, n, ms, S.Cells{m1, shown, notes, ss}, u0, l, s, qq), fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: St.Joins(own, e, es, ns, ys, On.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  sv: Gc.And(Bn.Final(two, v2, So.Out(two, qs, w)), Bn.Saved(N.Prog{ps, n, y, top, two, ms}, ep, said, ds, l, own, es, ns, ys, z1, s2, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, So.Out(two, qs, w)))) -> Lc.Start.now(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, ds, l, own, e, es):
  (+nf, +hv) = nh
  (sm, wa) = me
  (se, sz) = sn
  (+fl, sa) = sv
  Bn.next(k1, ps, n, y, top, two, ms, He.With(q, pg), l, own, c, es, ns, ys, k, m, ks, s, e, w1, m0, s2, zs, z, b, z1, u1, hs, t2, v2, So.Out(two, qs, w), So.Out(two, vs, v), ep, said, ds, u0, qq, m1, shown, notes, ss, ha, h, wa, nf, hv, se, sz, fl, e1, sm, sd, fr, sa, jn)

def first(-A: Data, -B: Data, -C: Data, h: Gc.And(A, Gc.And(B, C))) -> Gc.And(A, B):
  (a, (b, _)) = h
  (a, b)

def stands(+g: N.Prog, +x: Ss.Fix, +cs: S.Cells, +l: Nat, +s: S.Space, +c: Ss.Call, +k: Nt.Wd, +z: S.Cpu, +u: Mm.Buffers, +ks: H.Spots(), +own: Maybe<&2, S.Own>, +es: Es(), +ns: Notes(), +ys: N.Halfs(), +w: Mm.Buffers, +m: H.Mem(), h: Be.Stands(g, x, cs, l, s, c, k, z, u, ks, own, es, ns, ys, w, m)) -> Gc.And(Se.Lane.memory(ks, cs, m), N.Task.words(own, c, k, es, ns, ys, w, N.Prog.two(g), Se.Cells.seen(cs, m, ks), s)):
  ((a, (b, _)), _) = h
  (a, b)

def size.v(+g: N.Prog, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +s: S.Space, +vs: List<&2, U32>, +v: Mm.Buffers, h: Sv.Before(g, ep, said, l, own, es, s, vs, v)) -> So.Sized(N.Prog.two(g), v):
  (a, _) = h
  a

def now.of(+k1: Nat, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +pg: Nat, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers,
  +u0: Mm.Buffers, +qq: Nat, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w1: Nt.Wd, +m2: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, +ds: Mm.Buffers,
  old: Gc.And(Sv.Before(N.Prog{ps, n, y, top, two, ms}, ep, said, l, own, es, s, vs, v), Gc.And(S.Records.at(es, S.Cells{m1, shown, notes, ss}), Gc.And(N.Noted.fine(ns, c, N.Entries.deep(es, S.Own.depth(own))), N.Halves.start(ys, hs)))), +vo: S.View.of(u0, l, two, So.Out(two, vs, v)), sa: Be.Stands(N.Prog{ps, n, y, top, two, ms}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sd: Bn.Stood(y, n, ms, S.Cells{m1, shown, notes, ss}, u0, l, s, qq),
  ha: Me.Here(N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +h: Me.Next(1n+k1, N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Me.Pose{e, w1, m2, s2, zs}, z1, u1, hs), sn: Gc.And(Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), {Mr.Read(v2, 0, 0) == Mr.Read(t2, 0, 0) : Mu()}),
  +bh: Sv.Behind(two, own, es, Nat.add(N.Task.count(own, es, ns), No.Halfs.len(ys)), z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), few: Few(own, es, ns, ys), +lk: Tu.Space.like(s, s2), fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: St.Joins(own, e, es, ns, ys, On.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two)) ->
  Lc.Start.now(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, ds, l, own, e, es):
  match old few:
    case Tuple{+bf, Tuple{+rc, +nh}} Tuple{+h8, Tuple{+cm, +id}}:
      +g = {N.Prog{ps, n, y, top, two, ms} : N.Prog}
      +cs = {S.Cells{m1, shown, notes, ss} : S.Cells}
      +cs2 = {S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)} : S.Cells}
      +r2 = {Jd.records(es, m1, shown, notes, ss, P.Lanes.put(ss, l, s2), rc) : S.Records.at(es, cs2)}
      +sz = {size.v(g, ep, said, l, own, es, s, vs, v, bf) : So.Sized(two, v)}
      +sw = {sized.w(two, own, es, Nat.add(N.Task.count(own, es, ns), No.Halfs.len(ys)), z1, v2, vs, v, qs, w, bh) : So.Sized(two, w)}
      start.of(k1, ps, n, y, top, two, ms, q, pg, ep, said, l, own, c, es, s, k, z, b, m, ks, hs, ns, ys, vs, v, u0, qq, m1, shown, notes, ss, e, w1, m2, s2, zs, z1, u1, t2, v2, qs, w, ds, rc, nh, ha, h,
        stands(g, q, cs, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m, sa), sn, one(l, two, vs, v, qs, w, u0, sz, sw, e1, vo), sd, fr, jn,
        Sv.saved(g, ep, said, l, own, es, ns, ys, s, s2, cs2, z1, v2, vs, v, qs, w, ds, bf, bh, vw, e1, lk, h8, cm, id, r2))

# LEMMA. m: the memory of the call as Next.law has it. u0, ds: the full buffers before the pass and behind it, as the lane saves them
def now(+k1: Nat, +ps: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +pg: Nat, +ep: U32, +said: List<&2, Nat>, +l: Nat, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +s: S.Space, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +vm: List<&2, U32>, +vs: List<&2, U32>, +v: Mm.Buffers,
  +u0: Mm.Buffers, +qq: Nat, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: Ss.Call, +w1: Nt.Wd, +m2: H.Mem(), +s2: S.Space, +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: List<&2, U32>, +w: Mm.Buffers, +ds: Mm.Buffers,
  old: Old(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u0, l, two, So.Out(two, vs, v)), sa: Be.Stands(N.Prog{ps, n, y, top, two, ms}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sd: Bn.Stood(y, n, ms, S.Cells{m1, shown, notes, ss}, u0, l, s, qq),
  ha: Me.Here(N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +h: Me.Next(1n+k1, N.Prog{ps, n, y, top, two, ms}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Me.Pose{e, w1, m2, s2, zs}, z1, u1, hs), sn: Gc.And(Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), {Mr.Read(v2, 0, 0) == Mr.Read(t2, 0, 0) : Mu()}),
  +bh: Sv.Behind(two, own, es, Nat.add(N.Task.count(own, es, ns), No.Halfs.len(ys)), z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), few: Few(own, es, ns, ys), +lk: Tu.Space.like(s, s2), fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: St.Joins(own, e, es, ns, ys, On.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two)) ->
  Lc.Start.now(N.Prog{ps, n, y, top, two, ms}, ep, said, S.Cells{m1, shown, notes, P.Lanes.put(ss, l, s2)}, ds, l, own, e, es):
  now.of(k1, ps, n, y, top, two, ms, q, pg, ep, said, l, own, c, es, s, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, u0, qq, m1, shown, notes, ss, e, w1, m2, s2, zs, z1, u1, t2, v2, qs, w, ds, before(ps, n, y, top, two, ms, ep, said, l, own, c, es, S.Cells{m1, shown, notes, ss}, s, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, old), vo, sa, sd, ha, h, sn, bh, vw, e1, few, lk, fr, jn)
