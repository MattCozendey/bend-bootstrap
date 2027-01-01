# The state behind a turn to the next known call
# ============================================
#
# As ./lanes_behind_called.bend, for a pass that is the turn of the machine alone: no word of Before, and the slice behind the turn is what the lane saves. LEMMA then: with the next call of the walk, the whole state stands behind the pass (Then of ./lanes_behind_after.bend). z9: any state that says where the first word of the next call is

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
import ../../Shader/proofs/code.bend as C
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_all.bend as Tl
import ./lanes_behind_after.bend as Af
import ./lanes_behind_facts.bend as Fa
import ./lanes_behind_ground.bend as Bg
import ./lanes_behind_here.bend as Be
import ./lanes_behind_next.bend as Bn
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_spaces.bend as Bsp
import ./lanes_behind_start.bend as Bst
import ./lanes_inside_hop_task.bend as Ta
import ./lanes_behind_walk.bend as Wk
import ./lanes_bulk.bend as Blk
import ./lanes_here_state.bend as He
import ./lanes_here_thin.bend as Ht
import ./lanes_holds.bend as H
import ./lanes_inside_ahead.bend as Ah
import ./lanes_inside_busy.bend as Bu
import ./lanes_inside_clause.bend as Cl
import ./lanes_inside_step.bend as St
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_step.bend as Jst
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ./lanes_meets.bend as Mt
import ./lanes_next_call.bend as Nc
import ./lanes_next_on.bend as Od
import ./lanes_next_start.bend as Sn
import ./lanes_now.bend as N
import ./lanes_quits_saves.bend as Qs
import ./lanes_room.bend as Ro
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_walk_turn.bend as Wt
import ./lanes_words.bend as Lw
import ./lanes_behind_still.bend as Sl
import ./lanes_joins_alike.bend as Ja
import ./lanes_inside_hop_saved.bend as Kp

def Vs() -> Data:
  List<&2, U32>

# the next call e, and the frames that the lane watches there
def Named(+bl: S.Blocks(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +ns: List<&2, S.Noted>, +ys: N.Halfs(), +e: Ss.Call, +l: Nat, +top: Nat, +s: S.Space, +s2: S.Space) -> Data:
  Gc.And(Gc.And(Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), Gc.Le(List.length(&2, S.Entry, es), 8n)), Gc.And(Ja.Live(e), Gc.And({S.Call.is_own(own, e) == False{} : Bool}, S.There(bl, e))))

def zero(l: Nat, +two: Nat, +u: Mm.Buffers, h: Bu.Told(l, two, u)) -> Ro.First.has(l, S.Control.is(u, 0, 0)):
  match l h:
    case 0n Tuple{a, _}:
      a
    case 1n+_ _:
      Unit{}

def then.of(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +z9: Me.St, +qz: Vs(), +wz: Mm.Buffers, +ds: Mm.Buffers, +qq: Nat, +sz: Bg.Sized(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +st: Bg.State(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es), +tk: Bg.Task(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +tt: S.Call.suits(bl, c), +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m0), s), z, b, Ht.Thin(l, Be.Mem(l, m0), ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m0), s), Ht.Thin(l, Be.Mem(l, m0), ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Maybe<&2, U32>}, +wr: Gc.And(Kp.Behind(two, own, es, ns, ys, z1, v2, vs, Qs.At(l, two, bs), qz, wz), Sl.Same(Qs.At(l, two, bs), wz, 1)), +na: Named(bl, own, c, es, ns, ys, e, l, top, s, s2), +al: Ro.First.has(l, Pu.Alone(two, So.Out(two, vs, Qs.At(l, two, bs)), So.Out(two, qz, wz))), +vw: S.View.of(ds, l, two, So.Out(two, qz, wz)), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, C.St.bs(u), ds), +li: Bsp.Limit(l, q, ck, s2), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, C.St.bs(u), l, s, qq), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, Qs.At(l, two, bs)), Be.Mem(l, m0)), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qz, wz), two), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  match sz ln st tk wr na:
    case Tuple{Tuple{Tuple{+hl, +ro}, Tuple{+hr, _}}, Tuple{+ft, _}} Tuple{_, Tuple{Tuple{Tuple{_, +vo}, Tuple{Tuple{_, +sv}, _}}, Tuple{+wk, +su}}} Tuple{Tuple{+old, +bt}, Tuple{+op, _}} Tuple{Tuple{Tuple{+rc, +sp}, +to}, _} Tuple{+bh, +e1} Tuple{Tuple{+fr, +few}, Tuple{+en, Tuple{+bg, +th}}}:
      Ta.task(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, C.St.bs(u), ds, tx, ty, sd, ck, own, c, e, es, z9, k, z, b, m0, Be.Mem(l, m0), ks, hs, ns, ys, j, zh, wh, t, last, Blk.Of.machine(vs), vs, Qs.At(l, two, bs), pg, qq, w1, m2, zs, z1, u1, t2, v2, qz, wz,
        old, op, Fa.numbers(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, C.St.bs(u), hl, ro, hr, old), Fa.stands(l, N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, d, w0, most, a0, j0, b0, Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, hr, ft, wk, su, op), zero(l, two, C.St.bs(u), bt),
        ((sv, (to, rc)), (sr, go)), vo, sa, sv, std, ha, nx, se, st0, bh, vw, e1, few, fr, jn,
        Pu.news(l, N.Prog{bl, nu, y, top, two, mk}, S.Cells{m1, shown, notes, ss}, C.St.bs(u), ds, So.Out(two, vs, Qs.At(l, two, bs)), So.Out(two, qz, wz), ro, ky, vo, vw, al), en, pl, ky, bg, li, th, eb, me)

def then.stood(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +z9: Me.St, +qz: Vs(), +wz: Mm.Buffers, +ds: Mm.Buffers, +sz: Bg.Sized(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +st: Bg.State(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es), +tk: Bg.Task(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +tt: S.Call.suits(bl, c), +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m0), s), z, b, Ht.Thin(l, Be.Mem(l, m0), ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m0), s), Ht.Thin(l, Be.Mem(l, m0), ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Maybe<&2, U32>}, +wr: Gc.And(Kp.Behind(two, own, es, ns, ys, z1, v2, vs, Qs.At(l, two, bs), qz, wz), Sl.Same(Qs.At(l, two, bs), wz, 1)), +na: Named(bl, own, c, es, ns, ys, e, l, top, s, s2), +al: Ro.First.has(l, Pu.Alone(two, So.Out(two, vs, Qs.At(l, two, bs)), So.Out(two, qz, wz))), +vw: S.View.of(ds, l, two, So.Out(two, qz, wz)), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, C.St.bs(u), ds), +li: Bsp.Limit(l, q, ck, s2), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, Qs.At(l, two, bs)), Be.Mem(l, m0)), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qz, wz), two), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)), h: Hp.Ex(Nat, qq => Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, C.St.bs(u), l, s, qq))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  (+qq, +h) = h
  then.of(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, vs, bs, u, tx, ty, sd, ck, own, c, e, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, pg, w1, m2, zs, z1, u1, t2, v2, z9, qz, wz, ds, qq, sz, ln, st, tk, sr, go, wa, tt, ha, nx, se, st0, wr, na, al, vw, ky, li, pl, h, sa, eb, jn, me)

def space.of(+h: L.Here, +x: Me.St, +a: S.All, +i: N.Far, +cs: S.Cells, +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +s: S.Space, tk: Bg.Task(h, x, a, i, cs, own, c, es, s)) -> Ah.Space.is(L.Here.l(h), cs, s):
  match tk:
    case Tuple{Tuple{Tuple{_, a}, _}, _}:
      a

def stood.of(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +xs: St.Ts(), +ys: St.Ts(), +own: Maybe<&2, S.Own>, +c: Ss.Call, +es: List<&2, S.Entry>, +s: S.Space, +u: Me.St,
  st: Bg.State(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), u, a, i, cs, xs, ys, own, c, es), +sp: Ah.Space.is(l, cs, s)) -> Hp.Ex(Nat, qq => Bn.Stood(N.Prog.layout(g), N.Prog.nums(g), N.Prog.marks(g), cs, C.St.bs(u), l, s, qq)):
  match st:
    case Tuple{Tuple{+old, _}, Tuple{+op, _}}:
      Fa.stood(g, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, a, i, cs, s, C.St.bs(u), old, op, sp)

# LEMMA
def then(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +s2: S.Space, +vs: Vs(), +bs: Mm.Buffers, +u: Me.St, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: List<&2, S.Entry>, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: List<&2, S.Noted>, +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool, +pg: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +z9: Me.St, +qz: Vs(), +wz: Mm.Buffers, +ds: Mm.Buffers, +sz: Bg.Sized(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +ln: Bg.Lane(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u), +st: Bg.State(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es), +tk: Bg.Task(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, own, c, es, s), +sr: Ah.Start.is(N.Prog{bl, nu, y, top, two, mk}, l, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}), +go: Ah.Goes.on(N.Prog{bl, nu, y, top, two, mk}, l, own, es, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), Qs.At(l, two, bs)), +wa: Cl.Words(N.Prog{bl, nu, y, top, two, mk}, own, c, es, k, S.Cells{m1, shown, notes, ss}, s, Ah.At{z, b, m0, ks, hs, ns, ys}, So.Out(two, vs, Qs.At(l, two, bs))), +tt: S.Call.suits(bl, c), +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m0), s), z, b, Ht.Thin(l, Be.Mem(l, m0), ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, Be.Mem(l, m0), s), Ht.Thin(l, Be.Mem(l, m0), ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Maybe<&2, U32>}, +wr: Gc.And(Kp.Behind(two, own, es, ns, ys, z1, v2, vs, Qs.At(l, two, bs), qz, wz), Sl.Same(Qs.At(l, two, bs), wz, 1)), +na: Named(bl, own, c, es, ns, ys, e, l, top, s, s2), +al: Ro.First.has(l, Pu.Alone(two, So.Out(two, vs, Qs.At(l, two, bs)), So.Out(two, qz, wz))), +vw: S.View.of(ds, l, two, So.Out(two, qz, wz)), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, C.St.bs(u), ds), +li: Bsp.Limit(l, q, ck, s2), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qz, wz), two), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  +sp = {space.of(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, own, c, es, s, tk) : Ah.Space.is(l, S.Cells{m1, shown, notes, ss}, s)}
  then.stood(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, vs, bs, u, tx, ty, sd, ck, own, c, e, es, k, z, b, m0, ks, hs, ns, ys, j, zh, wh, t, last, pg, w1, m2, zs, z1, u1, t2, v2, z9, qz, wz, ds, sz, ln, st, tk, sr, go, wa, tt, ha, nx, se, st0, wr, na, al, vw, ky, li, pl, Bst.start(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Me.St{vs, bs}, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s, k, z, b, m0, ks, hs, ns, ys, Ah.Now{j, zh, wh, t, last}, Blk.Of.machine(vs), tt, sz, ln, st, sp, sr, go, wa),
    K.p2.fst({bl == Ss.Fix.bs(q) : S.Blocks()}, {N.All.tasks(Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)) == Tl.Tasks.at(tx, Nc.Runs(l, own, c, es), ty) : St.Ts()}, Wk.old(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, u, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, st)), jn, me,
    stood.of(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, tx, ty, own, c, es, s, u, st, sp))


