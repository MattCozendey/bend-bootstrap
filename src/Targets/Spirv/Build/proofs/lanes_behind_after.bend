# The state behind a jump that keeps the entries
# ==============================================
#
# The last half of Called of ./lanes_lane_call.bend: LEMMA after, the meaning, the count and the state at the next call e, from what the pass writes (Stays), the words of the own task (Start.now) and the spaces (Cells of ./lanes_behind_opens.bend). u, w: what the lane saves before the pass and behind it

import Base
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Shared/proofs/kit.bend as K
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_behind_count.bend as Bc
import ./lanes_behind_facts.bend as Fa
import ./lanes_behind_opens.bend as Op
import ./lanes_behind_told.bend as Bt
import ./lanes_boots.bend as Bo
import ./lanes_grown.bend as Gw
import ./lanes_grown_next.bend as Gn
import ./lanes_halts_goes.bend as Hg
import ./lanes_holds.bend as H
import ./lanes_inside_law.bend as I
import ./lanes_grows.bend as Gg
import ./lanes_joins_opens_off.bend as Of
import ./lanes_rest.bend as Re
import ./lanes_joins_opens_on.bend as On
import ./lanes_inside_step.bend as St
import ./lanes_joins_alike.bend as Ja
import ./lanes_joins_lane.bend as Jl
import ./lanes_joins_step.bend as Js
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_lane_named.bend as Ln
import ./lanes_stay_kind.bend as Sk
import ./lanes_behind_ends.bend as Be2
import ./lanes_room_rest.bend as Rm
import ./lanes_inside_off.bend as Io
import ./lanes_behind_tasked.bend as Tk
import ./lanes_main.bend as M
import ./lanes_next_call.bend as Nc
import ./lanes_next_opens.bend as Nx
import ./lanes_now.bend as N
import ./lanes_room.bend as Ro
import ./lanes_state.bend as S
import ./lanes_turns.bend as Tu
import ./lanes_went.bend as W
import ./lanes_went.bend as We
import ./lanes_went_next.bend as Wn

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def Lanes() -> Data:
  List<&2, S.Lane>

# the state at e. z: the lane behind the operation
def Then(+h: L.Here, +cs: S.Cells, +ds: S.Cells, +b: S.All, +i: N.Far, +w: Mm.Buffers, +z: Me.St) -> Type:
  N.Means(L.Here.t(h), b) & Lc.Called.moved(h, b, i, w) &
    Gc.And(Gc.And(S.All.once(b), Be2.Front(h, cs, ds)), Gc.And(Ln.Opens.at(i, L.Here.t(h), L.Here.l(h), L.Here.w0(h), ds, b, w, z), Gc.And(M.Fits(L.Here.d(h), L.Here.two(h), M.Turn.w(L.Here.t(h)), w),
    Gc.And(Bo.Sizes(L.Here.bs(h), w), Gc.And(Gc.And(We.Near(L.Here.most(h), i), L.Walked(True{}, L.Here.l(h), i)), L.Went.now(True{}, L.Here.t(h), L.Here.l(h), We.Seen(L.Here.two(h), L.Here.a(h), L.Here.now(h)), We.Left(L.Here.most(h), L.Here.j(h)), L.Here.now(h), We.Seen(L.Here.two(h), b, w), We.Left(L.Here.most(h), i), w))))))

def with(+t: N.Turn, +l: Nat, +w0: Nat, +a: S.All, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, +d: M.Disp, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, op: St.Open(St.H(t, d, l, w0, most, a0, j0, b0), a, i, cs, u)) -> Nx.Open.with(i, t, l, w0, a, u, cs):
  match t op:
    case N.Turn{_, _, _, _, _, _} Inl{h}:
      Inl{h}
    case N.Turn{_, _, _, _, _, _} Inr{h}:
      Inr{h}

# the own task fits
def fits.of(+bs: S.Blocks(), +own: Maybe<&2, S.Own>, +l: Nat, +e: Ss.Call, +es: Es(), +bg: {S.Call.is_own(own, e) == False{} : Bool}, +h8: Gc.Le(List.length(&2, S.Entry, es), 8n), h: Bt.Told(bs, own, e, es)) -> Gw.Task.fits(bs, Wn.Runs(l, own, e, es)):
  match h:
    case Tuple{_, Tuple{Inl{+k}, _}}:
      Empty.absurd(Gw.Task.fits(bs, Wn.Runs(l, own, e, es)), K.ft(Empty, Equal.trans(Bool, True{}, S.Call.is_own(own, e), False{}, Equal.sym(Bool, S.Call.is_own(own, e), True{}, k), bg)))
    case Tuple{_, Tuple{Inr{+k}, _}}:
      (h8, k)

def fine(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +a: S.All, +i: N.Far, +cs: S.Cells, +u: Mm.Buffers, op: St.Open(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), a, i, cs, u)) -> St.Fine(Some{cs}, N.Prog.layout(g)):
  match op:
    case Inl{Tuple{+m, Tuple{+p, Tuple{+k, Tuple{+c, Tuple{b, _}}}}}}:
      St.fine.on(g, q, a, cs, u, m, Rm.has(Some{i}, g, q, s0, r, e0, wd, l, a, cs, u, m, p, k, c, b))
    case Inr{h}:
      St.fine.off(g, a, cs, u, Io.has(Some{i}, g, q, s0, r, e0, wd, l, w0, a, u, cs, h))

def front.of(+h: L.Here, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +q: Ss.Fix, +ck: Maybe<&2, Ss.Call>, +w: Mm.Buffers, +le: Gc.Le(1n+L.Here.l(h), 64n), f: St.Fine(Some{S.Cells{m, shown, notes, ss}}, N.Prog.layout(Sk.Prog(h))), sp: Op.Cells(Sk.Prog(h), q, ck, L.Here.l(h), s, s2, m, shown, notes, ss, w)) -> Be2.Front(h, S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, L.Here.l(h), s2)):
  match f sp:
    case Tuple{f, Tuple{od, fw}} Tuple{+of, Tuple{Tuple{+sa, +sh}, Tuple{f2, _}}}:
      ((Nil{}, Js.cells(N.Prog.layout(Sk.Prog(h)), m, shown, notes, ss, L.Here.l(h), s, s2, le, of, sa, f, f2, od, fw)), ((s2, Nx.put.of(ss, L.Here.l(h), s2, Tk.eq.self(L.Here.l(h)))), ({==}, Gg.grow(h, q, ck, m, shown, notes, ss, s, s2, of, (sa, sh)))))

def count(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +u: Mm.Buffers, +w: Mm.Buffers, +xs: St.Ts(), +ys: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +n: Nat, +c: Ss.Call, +e: Ss.Call, +es: Es(), +z: Me.St,
  +bg: {S.Call.is_own(own, e) == False{} : Bool}, +h8: Gc.Le(List.length(&2, S.Entry, es), 8n), gr: Gw.Grown(N.Turn{g, q, s0, r, e0, wd}, l, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j0), N.Now(l, N.Prog.two(g), b0), Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), We.Left(most, Nc.Far.next(l, i)), w), g2: Gw.Grown(N.Turn{g, q, s0, r, e0, wd}, l, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j0), N.Now(l, N.Prog.two(g), b0), Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), We.Left(most, Nc.Far.next(l, i)), w),
  +cs: S.Cells, +ds: S.Cells, fo: Be2.Front(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), cs, ds), op: Ln.Opens.at(Nc.Far.next(l, i), N.Turn{g, q, s0, r, e0, wd}, l, w0, ds, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), w, z), ft: M.Fits(d, N.Prog.two(g), wd, w), sz: Bo.Sizes(b0, w), nr: Gc.And(We.Near(most, Nc.Far.next(l, i)), L.Walked(True{}, l, Nc.Far.next(l, i))),
  +co: Bc.Counted(g, l, cs, ck, own, c, e, n, u, w), +wt: L.Went.now(False{}, N.Turn{g, q, s0, r, e0, wd}, l, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j0), N.Now(l, N.Prog.two(g), b0), We.Seen(N.Prog.two(g), Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), u), We.Left(most, i), u),
  me: N.Means(N.Turn{g, q, s0, r, e0, wd}, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck)) & Gc.And(S.All.once(Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck)), Bt.Told(N.Prog.blocks(g), own, e, es))) ->
  Then(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), cs, ds, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), Nc.Far.next(l, i), w, z):
  (me, ot) = me
  (+on, +to) = ot
  +fi = {fits.of(N.Prog.blocks(g), own, l, e, es, bg, h8, to) : Gw.Task.fits(N.Prog.blocks(g), Wn.Runs(l, own, e, es))}
  (me, ((gr, Hg.goes(l, g, q, s0, r, e0, wd, n, own, c, e, es, xs, ys, sd, ck, We.Left(most, i), cs, u, w, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j0), N.Now(l, N.Prog.two(g), b0), on, fi, co, wt)), ((on, fo), (op, (ft, (sz, (nr, Bc.went(g, q, s0, r, e0, wd, l, own, e, es, xs, ys, sd, ck, We.Left(most, Nc.Far.next(l, i)), w, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j0), N.Now(l, N.Prog.two(g), b0), g2, on, fi))))))))

def wide(+g: N.Prog, +r: U32, +wd: Nat, +l: Nat, +w0: Nat, +u: Mm.Buffers, h: Of.Bound(g, r, wd, l, w0, u)) -> Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g))):
  match h:
    case Tuple{_, Tuple{_, Tuple{a, Tuple{b, _}}}}:
      (a, b)

# LEMMA. n: the steps between the calls c and e

def after(+g: N.Prog, +q: Ss.Fix, +s0: Fl.Step, +r: U32, +e0: U32, +wd: Nat, +d: M.Disp, +l: Nat, +w0: Nat, +most: Nat, +a0: S.All, +j0: N.Far, +b0: Mm.Buffers, +i: N.Far, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +u: Mm.Buffers, +w: Mm.Buffers, +xs: St.Ts(), +ys: St.Ts(), +sd: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +own: Maybe<&2, S.Own>, +c: Ss.Call, +e: Ss.Call, +es: Es(), +n: Nat, +z: Me.St,
  me: N.Means(N.Turn{g, q, s0, r, e0, wd}, Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck)), old: I.Old(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), i, u), +op: St.Open(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), i, S.Cells{m, shown, notes, ss}, u),
  nu: Fa.Numbers(g, r, wd, l, w0, u), +sp: Op.Cells(g, q, ck, l, s, s2, m, shown, notes, ss, w), +li: Tu.Space.like(s, s2), +z0: Ro.First.has(l, S.Control.is(u, 0, 0)), nw: On.News(g, l, u, w), +en: Ja.Live(e), +sa: Lc.Start.now(g, e0, S.Said.ids(sd), Js.Now(m, shown, notes, ss, l, s2), w, l, own, e, es), +pl: Lc.Place(g, e, z),
  +k: Jl.Stays(g, l, Nil{}, S.Cells{m, shown, notes, ss}, u, w), +sp2: Gn.Stepped(N.Prog.blocks(g), own, c, e, n), +sk: Ro.First.has(l, Wn.Stands(N.Prog.two(g), ck, u)), +h8: Gc.Le(List.length(&2, S.Entry, es), 8n)) ->
  Then(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, l, s2), Nc.With(xs, Nc.Runs(l, own, e, es), ys, sd, ck), Nc.Far.next(l, i), w, z):
  match old nu:
    case Tuple{+of, Tuple{+ft, Tuple{+sz, Tuple{+nr, +wt}}}} Tuple{Tuple{+bd, +wh}, Tuple{+lay, +ct}}:
      +lr = {wide(g, r, wd, l, w0, u, bd) : Gc.And(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g)))}
      +ro = {K.p2.snd(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g)), lr) : Re.Room(N.Prog.two(g))}
      +bg = {K.p2.snd(W.Point.went(own, N.Prog.blocks(g), S.Point.call{c}, S.Point.call{e}, n), W.Point.begun(own, S.Point.call{e}), K.p2.snd(Gn.How(N.Prog.blocks(g), c, e, n), Gc.And(W.Point.went(own, N.Prog.blocks(g), S.Point.call{c}, S.Point.call{e}, n), W.Point.begun(own, S.Point.call{e})), sp2)) : {S.Call.is_own(own, e) == False{} : Bool}}
      count(g, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, i, u, w, xs, ys, sd, ck, own, n, c, e, es, z, bg, h8,
        Bc.grown(g, q, s0, r, e0, wd, l, n, own, c, e, es, xs, ys, sd, ck, most, i, S.Cells{m, shown, notes, ss}, u, w, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j0), N.Now(l, N.Prog.two(g), b0), (lr, (sp2, (k, sk))), wt),
        Bc.grown(g, q, s0, r, e0, wd, l, n, own, c, e, es, xs, ys, sd, ck, most, i, S.Cells{m, shown, notes, ss}, u, w, We.Seen(N.Prog.two(g), a0, N.Now(l, N.Prog.two(g), b0)), We.Left(most, j0), N.Now(l, N.Prog.two(g), b0), (lr, (sp2, (k, sk))), wt),
        S.Cells{m, shown, notes, ss}, Js.Now(m, shown, notes, ss, l, s2), front.of(St.H(N.Turn{g, q, s0, r, e0, wd}, d, l, w0, most, a0, j0, b0), m, shown, notes, ss, s, s2, q, ck, w, K.p2.fst(Gc.Le(1n+l, 64n), Re.Room(N.Prog.two(g)), lr), fine(g, q, s0, r, e0, wd, d, l, w0, most, a0, j0, b0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), i, S.Cells{m, shown, notes, ss}, u, op), sp),
        Op.opens(i, g, q, s0, r, e0, wd, l, w0, m, shown, notes, ss, s, s2, u, w, xs, ys, sd, ck, own, c, e, es, z, bd, wh, lay, k, sp, li, z0, ct, en, nw, sa, pl, of, with(N.Turn{g, q, s0, r, e0, wd}, l, w0, Nc.With(xs, Nc.Runs(l, own, c, es), ys, sd, ck), i, S.Cells{m, shown, notes, ss}, u, d, most, a0, j0, b0, op)),
        Bc.fits(d, g, wd, l, S.Cells{m, shown, notes, ss}, u, w, ro, k, ft), Bc.sizes(g, l, S.Cells{m, shown, notes, ss}, b0, u, w, k, sz), Bc.near(most, l, i, nr),
        (lr, (sp2, (k, sk))), wt,
        Bt.told(g, q, s0, r, e0, wd, xs, ys, sd, ck, own, l, e, es, me))
