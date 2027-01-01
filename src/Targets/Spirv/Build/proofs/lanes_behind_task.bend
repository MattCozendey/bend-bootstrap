# From the next call of the walk to the state of the lanes
# ========================================================
#
# The turn of the lane came to the call e (Came of ./lanes_behind_open.bend), and the lane has the variables qs and the slice w at the end of its pass (Behind of ./lanes_behind_saved.bend). LEMMA task: what the state says then (Then of ./lanes_behind_after.bend).
# u, ds: what the lane saves before the pass and at its end

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Link/proofs/rel.bend as Lr
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ./lanes_apart.bend as Ap
import ./lanes_behind_after.bend as Af
import ./lanes_behind_facts.bend as Fa
import ./lanes_behind_flow.bend as Ff
import ./lanes_behind_here.bend as Be
import ./lanes_behind_next.bend as Bn
import ./lanes_behind_now.bend as Bb
import ./lanes_behind_open.bend as Bo
import ./lanes_behind_opens.bend as Op
import ./lanes_behind_rest.bend as Br
import ./lanes_behind_saved.bend as Sv
import ./lanes_behind_spaces.bend as Bsp
import ./lanes_behind_still.bend as Sl
import ./lanes_behind_told.bend as Bt
import ./lanes_block.bend as Bl
import ./lanes_due_places.bend as Dp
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
import ./lanes_jumps.bend as J
import ./lanes_joins_step.bend as Jst
import ./lanes_lane_call.bend as Lc
import ./lanes_main.bend as M
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_meets.bend as Mt
import ./lanes_next_call.bend as Nc
import ./lanes_next_means.bend as Me2
import ./lanes_next_means.bend as Nm
import ./lanes_next_notes.bend as Ho
import ./lanes_stands_now.bend as No
import ./lanes_next_space.bend as Sp
import ./lanes_next_start.bend as Sn
import ./lanes_now.bend as N
import ./lanes_next_on.bend as Od
import ./lanes_room.bend as Ro
import ./lanes_saves_on.bend as So
import ./lanes_solo_next.bend as Sx
import ./lanes_stands_watch.bend as Wtr
import ./lanes_start_saved.bend as Ns
import ./lanes_state.bend as S
import ./lanes_tasks_entries.bend as Et
import ./lanes_turns.bend as Tu
import ./lanes_walk_turn.bend as Wt
import ./lanes_watch.bend as Wa
import ./lanes_went_next.bend as Wn
import ./lanes_words.bend as Lw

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

# The pages
# ---------

def size.same(+v: Mm.Buffers, +w: Mm.Buffers, +e: Sl.Same(v, w, 1)) -> {W.Size(w, 1) == W.Size(v, 1) : Mu()}:
  Equal.cong(Mb(), Mu(), i => W.Size.of(i), Mm.Buffers.at(w, 1), Mm.Buffers.at(v, 1), e)

# the buffer 1 of the slice is that of the full buffers
def pages.slice(+l: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +u: Mm.Buffers, +qq: Nat, +sz: So.Sized(two, v), +vw: S.View.of(u, l, two, So.Out(two, vs, v)), +p: Wa.Pages(u, qq)) -> Wa.Pages(v, qq):
  Bn.sized(u, v, qq, Equal.cong(Mb(), Mu(), i => W.Size.of(i), Mm.Buffers.at(v, 1), Mm.Buffers.at(u, 1), Equal.trans(Mb(), Mm.Buffers.at(v, 1), Mm.Buffers.at(So.Out(two, vs, v), 1), Mm.Buffers.at(u, 1), Ns.sees.one(two, v, So.Out(two, vs, v), Ns.sees(two, vs, v, sz)), Bb.one(l, two, vs, v, vs, v, u, sz, sz, {==}, vw))), p)

def pages.first(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +qq: Nat, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +p: Wa.Pages(v2, qq), se: Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2)) -> Ro.First.has(l, Wa.Pages(u1, qq)):
  match se:
    case Tuple{_, Tuple{+kp, +vw}}:
      Bn.pages.walk(l, qq, u1, t2, Bn.noted.size(ys, n, s, u1, t2, Wt.kept.to(ys, n, s, u1, t2, kp)), Bn.pages(l, s, qq, t2, v2, p, Bn.rest.of(l, y, ks, s, t2, v2, two, vw)))

def pages.both(+l: Nat, +y: Rt.Layout, +ks: H.Spots(), +ys: N.Halfs(), +n: Nat, +s: S.Space, +two: Nat, +qq: Nat, +vs: Vs(), +v: Mm.Buffers, +w: Mm.Buffers, +u: Mm.Buffers, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +sz: So.Sized(two, v), +vw: S.View.of(u, l, two, So.Out(two, vs, v)), +e1: Sl.Same(v, w, 1), +e2: Sl.Same(v2, w, 1), +p: Wa.Pages(u, qq), se: Wt.Sees(l, y, ks, ys, n, s, two, False{}, u1, t2, v2)) -> Ro.First.has(l, Wa.Pages(u1, qq)):
  pages.first(l, y, ks, ys, n, s, two, qq, u1, t2, v2, Bn.sized(w, v2, qq, Equal.sym(Mu(), W.Size(w, 1), W.Size(v2, 1), size.same(v2, w, e2)), Bn.sized(v, w, qq, size.same(v, w, e1), pages.slice(l, two, vs, v, u, qq, sz, vw, p))), se)

# what the state knows of the spaces
def Spaced(+y: Rt.Layout, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +s: S.Space, +q: Nat) -> Data:
  Gc.And(Gc.And(S.Cells.fine(y, cs), N.Cells.real(y, bs, cs)), Gc.And(Gc.And(Gc.Le(S.Watch.words(), Rt.Layout.start(y)), Gc.And(Ap.Of(N.Cells.lanes(cs), l, s), N.Spaces.order(N.Cells.lanes(cs), y))), Gc.And(Dp.Small(q), Wa.Pages(bs, q))))

def spaced(+y: Rt.Layout, +n: Lr.Nums, +ms: Lw.Marks(), +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +s: S.Space, +q: Nat, h: Bn.Stood(y, n, ms, cs, bs, l, s, q)) -> Spaced(y, cs, bs, l, s, q):
  match h:
    case Tuple{Tuple{a, Tuple{b, _}}, r}:
      ((a, b), r)

def pages.of(+y: Rt.Layout, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +s: S.Space, +q: Nat, h: Spaced(y, cs, bs, l, s, q)) -> Wa.Pages(bs, q):
  match h:
    case Tuple{_, Tuple{_, Tuple{_, p}}}:
      p

def like(+y: Rt.Layout, +x: Ss.Fix, +l: Nat, +s: S.Space, +s2: S.Space, +u: Mm.Buffers, h: Bsp.Known(y, x, l, s, s2, u)) -> Tu.Space.like(s, s2):
  match h:
    case Tuple{_, Tuple{k, _}}:
      k

def later(+own: Maybe<&2, S.Own>, +c: Ss.Call, +es: Es(), +ns: Notes(), +ys: N.Halfs(), +e: Ss.Call, +l: Nat, +top: Nat, +s: S.Space, +s2: S.Space, h: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2)) -> Gc.And(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c))):
  match h:
    case Tuple{Tuple{_, lo}, Tuple{_, Tuple{_, Tuple{_, la}}}}:
      (la, lo)

# the turn of the walk, and the words that the lane has
def same.one(+two: Nat, +own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +z: S.Cpu, +v2: Mm.Buffers, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, h: Sv.Behind(two, own, es, c, z, v2, vs, v, qs, w)) -> Sl.Same(v2, w, 1):
  match h:
    case Tuple{Tuple{_, Tuple{Tuple{a, _}, _}}, _}:
      a

def offers(+own: Maybe<&2, S.Own>, +es: Es(), +ns: Notes(), +ys: N.Halfs(), h: Bb.Few(own, es, ns, ys)) -> Gc.Le(List.length(&2, S.Entry, es), 8n):
  match h:
    case Tuple{a, _}:
      K.le.trans(List.length(&2, S.Entry, es), J.Offered(own, es), 8n, K.le.right(S.Own.count(own), List.length(&2, S.Entry, es)), a)

# The meaning
# -----------

def means.of(+bl: S.Blocks(), +s0: Fl.Step, +q: Ss.Fix, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +l: Nat, +c: Ss.Call, +es: Es(), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, me: Bo.Means(q, s0, tx, ty, sd, ck, own, l, c, es)) -> Jt.Means(bl, s0, Me2.All(tx, ty, sd, ck, own, l, c, es)):
  (_, me) = me
  %Equal.sym(S.Blocks(), bl, Ss.Fix.bs(q), eb) : Jt.Means(_, s0, Me2.All(tx, ty, sd, ck, own, l, c, es))
  me

def rt(+bl: S.Blocks(), +q: Ss.Fix, +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}) -> Jt.Rt.there(bl):
  %Equal.sym(S.Blocks(), bl, Ss.Fix.bs(q), eb) : Jt.Rt.there(_)
  Sx.there(q)

# Together
# --------

def spaces(+bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +pg: Nat, +l: Nat, +s: S.Space, +s2: S.Space, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +u: Mm.Buffers, +u1: Mm.Buffers, +ds: Mm.Buffers, +qq: Nat, +kn: Bsp.Known(y, He.With(q, pg), l, s, s2, u1), +sp: Spaced(y, S.Cells{m1, shown, notes, ss}, u, l, s, qq), +pu: Ro.First.has(l, Wa.Pages(u1, qq)), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +la: Sp.Later(l, s, s2), +li: Bsp.Limit(l, q, ck, s2)) -> Op.Cells(N.Prog{bl, nu, y, top, two, mk}, q, ck, l, s, s2, m1, shown, notes, ss, ds):
  Bsp.spaces(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), q, ck, l, s, s2, m1, shown, notes, ss, u, u1, ds, qq, kn, sp, pu, Bn.sized(u, ds, qq, size.same(u, ds, Equal.sym(Mb(), Mm.Buffers.at(u, 1), Mm.Buffers.at(ds, 1), Br.one(N.Prog{bl, nu, y, top, two, mk}, l, S.Cells{m1, shown, notes, ss}, u, ds, ky))), pages.of(y, S.Cells{m1, shown, notes, ss}, u, l, s, qq, sp)), la, li)

def task.by(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +n: Nat,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Sv.Behind(two, own, es, Nat.add(N.Task.count(own, es, ns), Ho.Halfs.len(ys)), z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Bb.Few(own, es, ns, ys), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, +sp2: Gn.Stepped(bl, own, c, e, n), me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  +lw = {later(own, c, es, ns, ys, e, l, top, s, s2, fr) : Gc.And(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)))}
  +kn = {Bsp.known(k1, bl, nu, y, top, two, mk, He.With(q, pg), l, c, k, m, s, Wtr.Trees(No.Kinds(own, c, es, ns)), z, b, ks, Nil{}, Ht.Mine(l, s), e, w1, m2, s2, zs, z1, u1, hs, ha, nx) : Bsp.Known(y, He.With(q, pg), l, s, s2, u1)}
  +sp = {spaced(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq, std) : Spaced(y, S.Cells{m1, shown, notes, ss}, u, l, s, qq)}
  +lk = {like(y, He.With(q, pg), l, s, s2, u1, kn) : Tu.Space.like(s, s2)}
  Af.after(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, n, z9,
    Nm.means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, k1, tx, ty, sd, ck, own, l, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}, es, rt(bl, q, eb), th, K.p2.fst(Mt.Blocks(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}), Hp.Ex(Nat, h => Gc.And(Mt.Deep(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), h), Mt.At(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs, h))), nx), K.p2.snd(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)), lw), me),
    old, op, fa, spaces(bl, nu, y, top, two, mk, q, ck, pg, l, s, s2, m1, shown, notes, ss, u, u1, ds, qq, kn, sp, pages.both(l, y, ks, ys, N.Task.count(own, es, ns), s, two, qq, vs, v, w, u, u1, t2, v2, sz, vo, e1, same.one(two, own, es, Nat.add(N.Task.count(own, es, ns), Ho.Halfs.len(ys)), z1, v2, vs, v, qs, w, bh), pages.of(y, S.Cells{m1, shown, notes, ss}, u, l, s, qq, sp), se), ky, K.p2.fst(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)), lw), li), lk, z0, nw, en,
    Bb.now(k1, bl, nu, y, top, two, mk, q, pg, e0, S.Said.ids(sd), l, own, c, es, s, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, u, qq, m1, shown, notes, ss, e, w1, m2, s2, zs, z1, u1, t2, v2, qs, w, ds, tk, vo, sa, std, ha, nx, (se, st0), bh, vw, e1, few, lk, fr, jn),
    pl, ky, sp2, sk, offers(own, es, ns, ys, few))

def task.on(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Sv.Behind(two, own, es, Nat.add(N.Task.count(own, es, ns), Ho.Halfs.len(ys)), z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Bb.Few(own, es, ns, ys), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)), x: Hp.Ex(Nat, n => Gn.Stepped(bl, own, c, e, n))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  (+n, +sp2) = x
  task.by(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, z9, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, pg, qq, w1, m2, zs, z1, u1, t2, v2, qs, w, n, old, op, fa, sk, z0, tk, vo, sa, sz, std, ha, nx, se, st0, bh, vw, e1, few, fr, jn, nw, en, pl, ky, bg, li, th, eb, sp2, me)

def task.told(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Sv.Behind(two, own, es, Nat.add(N.Task.count(own, es, ns), Ho.Halfs.len(ys)), z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Bb.Few(own, es, ns, ys), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, me: N.Means(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)) & Gc.And(S.All.once(Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck)), Bt.Told(bl, own, c, es))) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  (me, (_, (+ow, (_, +dp)))) = me
  task.on(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, z9, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, pg, qq, w1, m2, zs, z1, u1, t2, v2, qs, w, old, op, fa, sk, z0, tk, vo, sa, sz, std, ha, nx, se, st0, bh, vw, e1, few, fr, jn, nw, en, pl, ky, bg, li, th, eb, me, Ff.steps(k1, bl, own, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}, K.p2.fst(Mt.Blocks(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), Mt.Pose{e, w1, m2, s2, zs}), Hp.Ex(Nat, h => Gc.And(Mt.Deep(1n+k1, bl, Bo.Pose(own, c, es, ns, k, m, s), h), Mt.At(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs, h))), nx),
    K.le.trans(S.Own.depth(own), N.Entries.deep(es, S.Own.depth(own)), Et.Len(Bl.Call.below(c)), dp, K.p2.snd(Sp.Later(l, s, s2), Me2.Low(own, es, Bl.Call.below(c)), later(own, c, es, ns, ys, e, l, top, s, s2, fr))), ow, bg))

# LEMMA
def task(+k1: Nat, +bl: S.Blocks(), +nu: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +mk: Lw.Marks(), +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m1: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space,
  +u: Mm.Buffers, +ds: Mm.Buffers, +tx: St.Ts(), +ty: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z9: Me.St, +k: Nt.Wd, +z: S.Cpu, +b: Mm.Buffers, +m0: H.Mem(), +m: H.Mem(), +ks: H.Spots(), +hs: N.Halfs(), +ns: Notes(), +ys: N.Halfs(), +j: Nat, +zh: S.Cpu, +wh: Mm.Buffers, +t: Mm.Buffers, +last: Bool,
  +vm: Vs(), +vs: Vs(), +v: Mm.Buffers, +pg: Nat, +qq: Nat, +w1: Nt.Wd, +m2: H.Mem(), +zs: Gc.Tree, +z1: S.Cpu, +u1: Mm.Buffers, +t2: Mm.Buffers, +v2: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers,
  +old: I.Old(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, u), +op: St.Open(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(tx, Nc.Runs(l, own, c, es), ty, sd, ck), i, S.Cells{m1, shown, notes, ss}, u), +fa: Fa.Numbers(N.Prog{bl, nu, y, top, two, mk}, r, wd, l, w0, u), +sk: Ro.First.has(l, Wn.Stands(two, ck, u)), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)),
  +tk: Bb.Old(N.Prog{bl, nu, y, top, two, mk}, e0, S.Said.ids(sd), S.Cells{m1, shown, notes, ss}, l, own, c, es, s, k, Ah.At{z, b, m0, ks, hs, ns, ys}, Ah.Now{j, zh, wh, t, last}, vm, vs, v), +vo: S.View.of(u, l, two, So.Out(two, vs, v)), +sa: Be.Stands(N.Prog{bl, nu, y, top, two, mk}, q, S.Cells{m1, shown, notes, ss}, l, s, c, k, z, b, ks, own, es, ns, ys, So.Out(two, vs, v), m), +sz: So.Sized(two, v), +std: Bn.Stood(y, nu, mk, S.Cells{m1, shown, notes, ss}, u, l, s, qq),
  +ha: Mt.Here(N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), z, b, Ht.Thin(l, m, ks, s)), +nx: Mt.Next(1n+k1, N.Prog{bl, nu, y, top, two, mk}, He.With(q, pg), l, Bo.Pose(own, c, es, ns, k, m, s), Ht.Thin(l, m, ks, s), Mt.Pose{e, w1, m2, s2, zs}, z1, u1, hs), +se: Wt.Sees(l, y, ks, ys, N.Task.count(own, es, ns), s, two, False{}, u1, t2, v2), +st0: {Me.Read(v2, 0, 0) == Me.Read(t2, 0, 0) : Mu()},
  +bh: Sv.Behind(two, own, es, Nat.add(N.Task.count(own, es, ns), Ho.Halfs.len(ys)), z1, v2, vs, v, qs, w), +vw: S.View.of(ds, l, two, So.Out(two, qs, w)), +e1: Sl.Same(v, w, 1), +few: Bb.Few(own, es, ns, ys), +fr: Bn.Frames(own, c, es, ns, ys, e, l, top, s, s2), jn: Sn.Joins(own, e, es, ns, ys, Od.Deep(ns, N.Entries.deep(es, S.Own.depth(own))), So.Out(two, qs, w), two),
  nw: On.News(N.Prog{bl, nu, y, top, two, mk}, l, u, ds), +en: Ja.Live(e), +pl: Lc.Place(N.Prog{bl, nu, y, top, two, mk}, e, z9), +ky: Jl.Stays(N.Prog{bl, nu, y, top, two, mk}, l, Nil{}, S.Cells{m1, shown, notes, ss}, u, ds), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +li: Bsp.Limit(l, q, ck, s2), +th: S.There(bl, e), +eb: {bl == Ss.Fix.bs(q) : S.Blocks()}, me: Bo.Means(q, s0, tx, ty, sd, ck, own, l, c, es)) -> Af.Then(St.H(N.Turn{N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m1, shown, notes, ss}, Jst.Now(m1, shown, notes, ss, l, s2), Nc.With(tx, Nc.Runs(l, own, e, es), ty, sd, ck), Nc.Far.next(l, i), ds, z9):
  task.told(k1, bl, nu, y, top, two, mk, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, m1, shown, notes, ss, s, s2, u, ds, tx, ty, sd, ck, own, c, e, es, z9, k, z, b, m0, m, ks, hs, ns, ys, j, zh, wh, t, last, vm, vs, v, pg, qq, w1, m2, zs, z1, u1, t2, v2, qs, w, old, op, fa, sk, z0, tk, vo, sa, sz, std, ha, nx, se, st0, bh, vw, e1, few, fr, jn, nw, en, pl, ky, bg, li, th, eb, Bt.told(N.Prog{bl, nu, y, top, two, mk}, q, s0, r, e0, wd, tx, ty, sd, ck, own, l, c, es, means.of(bl, s0, q, tx, ty, sd, ck, own, l, c, es, eb, me)))
