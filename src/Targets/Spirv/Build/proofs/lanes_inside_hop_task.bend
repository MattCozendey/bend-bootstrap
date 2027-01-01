# The state behind the turn to the next known call
# ================================================
#
# As ./lanes_behind_task.bend, for a pass that is the turn of the machine alone (./lanes_inside_hop_now.bend). LEMMA task

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Lr
import ../../Model/shared/memory.bend as Mm
import ./lanes_behind_after.bend as Af
import ./lanes_behind_facts.bend as Fa
import ./lanes_behind_flow.bend as Ff
import ./lanes_behind_here.bend as Be
import ./lanes_behind_next.bend as Bn
import ./lanes_behind_now.bend as Bb
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_spaces.bend as Bsp
import ./lanes_behind_still.bend as Sl
import ./lanes_behind_told.bend as Bt
import ./lanes_block.bend as Bl
import ./lanes_grown_next.bend as Gn
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_law.bend as I
import ./lanes_inside_step.bend as St
import ./lanes_joins_alike.bend as Ja
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_opens_on.bend as On
import ./lanes_jump_tasks.bend as Jt
import ./lanes_joins_step.bend as Jst
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_meets.bend as Mt
import ./lanes_next_call.bend as Nc
import ./lanes_next_means.bend as Me2
import ./lanes_next_means.bend as Nm
import ./lanes_stands_now.bend as No
import ./lanes_next_space.bend as Sp
import ./lanes_next_start.bend as Sn
import ./lanes_now.bend as N
import ./lanes_next_on.bend as Od
import ./lanes_room.bend as Ro
import ./lanes_saves_on.bend as So
import ./lanes_stands_watch.bend as Wtr
import ./lanes_state.bend as S
import ./lanes_tasks_entries.bend as Et
import ./lanes_turns.bend as Tu
import ./lanes_walk_turn.bend as Wt
import ./lanes_went_next.bend as Wn
import ./lanes_words.bend as Lw
import ./lanes_inside_hop_saved.bend as Kp
import ./lanes_inside_hop_now.bend as Nq
import ./lanes_behind_task.bend as Tb

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Lanes() -> Data:
  List<&2, S.Lane>

def Notes() -> Data:
  List<&2, S.Noted>

def Mu() -> Data:
  Maybe<&2, U32>

def Mb() -> Data:
  Maybe<&2, Mm.Buffer>

def same.one(+two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +ns: Notes(), +ys: N.Halfs(), +z: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, h: Kp.Behind(two, own, es, ns, ys, z, v2, vs, v, qs, w)) -> Sl.Same(v2, w, 1):
  match h:
    case Tuple{Tuple{_, Tuple{Tuple{a, _}, _}}, _}:
      a

def task.by(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +n: Nat,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Kp.Behind(two, own, es, ns, ys, z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Gc.Le(List.length(&2, S.Entry, es), 8n), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, +sp2: Gn.Stepped(bl, own, c, e, n), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  +lw = {Tb.later(own, c, es, ns, ys, e, l, top, s, s2, fr) : Gc.And(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)))}
  +kn = {Bsp.known(k1, bl, nu, y, top, two, mk, He.With(q, pg), l, c, k, m, s, Wtr.Trees(No.Kinds(own, c, es, ns)), z, b, ks, Nil{}, Ht.Mine(l, s), e, w1, m2, s2, zs, z1, u1, hs, ha, nx) : Bsp.Known(y, He.With(q, pg), l, s, s2, u1)}
  +sp = {Tb.spaced(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq, std) : Tb.Spaced(y, S.Cells{m1, shown, notes, ss}, u, l, s, qq)}
  +lk = {Tb.like(y, He.With(q, pg), l, s, s2, u1, kn) : Tu.Space.like(s, s2)}
  Af.after(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, n, z9,
    Nm.means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, k1, tx, ty, sd, ck, own, l, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}, es, Tb.rt(bl, q, eb), th, K.p2.fst(Mt.Blocks(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}), Hp.Ex(Nat, h => Gc.And(Mt.Deep(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), h), Mt.At(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs, h))), nx), K.p2.snd(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)), lw), me),
    old, op, fa, Tb.spaces(bl, nu, y, top, two, mk, q, ck, pg, l, s, s2, m1, shown, notes, ss, u, u1, ds, qq, kn, sp, Tb.pages.both(l, y, ks, ys, N.Task.count(own, es, ns), s, two, qq, vs, v, w, u, u1, t2, v2, sz, vo, e1, same.one(two, own, es, ns, ys, z1, v2, vs, v, qs, w, bh), Tb.pages.of(y, S.Cells{m1, shown, notes, ss}, u, l, s, qq, sp), se), ky, K.p2.fst(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)), lw), li), lk, z0, nw, en,
    Nq.now(k1, bl, nu, y, top, two, mk, q, pg, e0, S.Said.ids(sd), l, own, c, es, s, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, u, qq, m1, shown, notes, ss, e, w1, m2, s2, zs, z1, u1, t2, v2, qs, w, ds, tk, vo, sa, std, ha, nx, (se, st0), bh, vw, e1, lk, fr, jn),
    pl, ky, sp2, sk, few)

def task.on(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Kp.Behind(two, own, es, ns, ys, z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Gc.Le(List.length(&2, S.Entry, es), 8n), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)), x: Hp.Ex(Nat, n => Gn.Stepped(bl, own, c, e, n))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  (+n, +sp2) = x
  task.by(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, z9, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, pg, qq, w1, m2, zs, z1, u1, t2, v2, qs, w, n, old, op, fa, sk, z0, tk, vo, sa, sz, std, ha, nx, se, st0, bh, vw, e1, few, fr, jn, nw, en, pl, ky, bg, li, th, eb, sp2, me)

def task.told(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Kp.Behind(two, own, es, ns, ys, z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Gc.Le(List.length(&2, S.Entry, es), 8n), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)) & Gc.And(S.All.once(Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)), Bt.Told(bl, own, c, es))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  (me, (_, (+ow, (_, +dp)))) = me
  task.on(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, z9, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, pg, qq, w1, m2, zs, z1, u1, t2, v2, qs, w, old, op, fa, sk, z0, tk, vo, sa, sz, std, ha, nx, se, st0, bh, vw, e1, few, fr, jn, nw, en, pl, ky, bg, li, th, eb, me, Ff.steps(k1, bl, own, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}, K.p2.fst(Mt.Blocks(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}), Hp.Ex(Nat, h => Gc.And(Mt.Deep(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), h), Mt.At(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs, h))), nx),
    K.le.trans(S.Own.depth(own), N.Entries.deep(es, S.Own.depth(own)), Et.Len(Bl.Call.below(c)), dp, K.p2.snd(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)), Tb.later(own, c, es, ns, ys, e, l, top, s, s2, fr))), ow, bg))

def task(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Kp.Behind(two, own, es, ns, ys, z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Gc.Le(List.length(&2, S.Entry, es), 8n), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, me: Jt.Means(bl, s0, Me2.All(tx, ty, sd, ck, own, l, c, es))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  task.told(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, z9, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, pg, qq, w1, m2, zs, z1, u1, t2, v2, qs, w, old, op, fa, sk, z0, tk, vo, sa, sz, std, ha, nx, se, st0, bh, vw, e1, few, fr, jn, nw, en, pl, ky, bg, li, th, eb, Bt.told(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, tx, ty, sd, ck, own, l, c, es, me))
