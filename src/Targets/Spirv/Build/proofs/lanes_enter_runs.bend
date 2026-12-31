# How the pass runs in which a lane takes an offer
# ================================================
#
# For Decide.law(Way.enters{}) of ./lanes_lane.bend: from what is known when the lane decides (Seen) to Good or Rest of ./lanes_left_law.bend. One premise is left, Place.law: the function of the frame of an offer is one of the program, so the
# module has a place for it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/double.bend as D0
import ../../../../Shared/proofs/u32.bend as Ut
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../tuning.bend as Tune
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/operand.bend as O
import ../../Code/impl.bend as Cd
import ../../Link/proofs/rel.bend as Lr
import ./lanes_apart.bend as Ap
import ./lanes_holds.bend as H
import ../../../../Shared/proofs/order_inc.bend as Oi
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_enter.bend as E
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ../../Link/proofs/turn.bend as Tu
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_jumps.bend as J
import ./lanes_show.bend as Shw
import ./lanes_clean_code.bend as Cc
import ./lanes_fresh_code.bend as Fc
import ./lanes_begin.bend as Be
import ./lanes_again.bend as Ag
import ./lanes_topped.bend as Td2
import ./lanes_make_numbers.bend as Mn
import ./lanes_enter_control.bend as Ec1
import ./lanes_enter_places.bend as Pl
import ./lanes_enter_begin.bend as Eb
import ./lanes_enter_again.bend as Ea
import ./lanes_enter_first.bend as Ef
import ./lanes_enter_counted.bend as Ec
import ./lanes_enter_memory.bend as Em
import ./lanes_enter_pass.bend as Ep
import ./lanes_enter_begins.bend as Eb0
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Select/proofs/rel.bend as Re
import ../../Machine/impl.bend as Ma
import ./lanes_steps.bend as T
import ./lanes_clean.bend as Cl
import ./lanes_pieces.bend as P
import ./lanes_atop.bend as At
import ./lanes_note_law.bend as Nl
import ./lanes_enter_top.bend as Et
import ./lanes_enter_law.bend as Lx
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_then.bend as T1
import ../../Machine/proofs/decides_text.bend as Y
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/work_over_text.bend as Ov
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/enter_ends.bend as Ee
import ./lanes_areas.bend as Ar
import ./lanes_enter_drops.bend as Dr
import ./lanes_left_law.bend as Ll
import ./lanes_decide_enter.bend as De
import ./lanes_enter_join.bend as Ej
import ./lanes_enter_kept.bend as Ek
import ./lanes_enter_outcome.bend as Oc
import ./lanes_enter_quiet.bend as Qu
import ./lanes_enter_ready.bend as Rd
import ./lanes_enter_starts.bend as Es
import ./lanes_enter_twice.bend as Tw
import ./lanes_links.bend as Ln
import ./lanes_takes_on.bend as To
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_whole.bend as Ew
import ./lanes_enter_step.bend as Es2
import ./lanes_first.bend as Fi
import ./lanes_gather.bend as Ga
import ./lanes_sees.bend as Se
import ../../Machine/proofs/park_words.bend as Pw
import ../../Machine/proofs/slice.bend as Sc
import ./lanes_enter_state.bend as Es3
import ../../../../Compiler/Runtime/proofs/gc_mem.bend as M
import ../../../../Compiler/Runtime/proofs/gc_keep.bend as Kp
import ../../../../Compiler/Native/proofs/view.bend as Nv
import ./lanes_enter_had.bend as Eh
import ./lanes_enter_piece.bend as Ec2
import ./lanes_enter_table.bend as Eta
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_enter_from.bend as Lf
import ../../Shader/proofs/code.bend as C
import ./lanes_enter_vars.bend as Ev
import ../../Machine/proofs/start_text.bend as Yt
import ../../Shader/impl.bend as Sh
import ../../Machine/proofs/run.bend as R
import ./lanes_lane.bend as La
import ./lanes_kept_back.bend as Kb
import ./lanes_enter_back.bend as Ba
import ../../Model/proofs/up.bend as Up
import ./lanes_enter_links.bend as Lk
import ./lanes_enter_all.bend as Al
import ./lanes_boots_act.bend as Bk
import ./lanes_enter_offer.bend as Eo
import ./lanes_boards.bend as Bd
import ./lanes_reads.bend as Rd2
import ./lanes_still_state.bend as Ss2
import ./lanes_rest_others.bend as Ro2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_enter_deal.bend as Dl
import ./lanes_enter_told.bend as Tl
import ./lanes_enter_way.bend as Wy
import ./lanes_left_given.bend as Gv
import ./lanes_main.bend as Mn2
import ../../../../Shared/proofs/max.bend as Mx
import ../../Machine/proofs/lens.bend as Le2
import ../../Machine/proofs/again.bend as Ag2
import ../../Machine/proofs/search.bend as Se2
import ./lanes_enter_seen.bend as Sn
import ./lanes_offer_real.bend as Of
import ./lanes_live.bend as Lve
import ./lanes_tasks_steps.bend as Ts
import ./lanes_program.bend as Pr
import ./lanes_went.bend as We
import ./lanes_lane_vars.bend as Lv

def Xs() -> Data:
  List<&2, U32>

def Len(+xs: Xs()) -> Nat:
  List.length(&2, U32, xs)

# The function of an offer
# ------------------------

# OPEN: the frame of an offer waits where a block of the program ends, so its function is one of the program, which the module has
def Place.law() -> Type:
  @+q: Ss.Fix -> @+pb: S.Blocks() -> @+n: Lr.Nums -> @+y: Rt.Layout -> @+top: Nat -> @+two: Nat -> @+ms: Lw.Marks() -> @+ds: Mm.Buffers -> Pr.Loaded(q, pb, n, y, top, two, ms, ds) -> @+o: S.Offer -> Ts.Fine(pb, o) -> Dl.Placed(n, o)

def fine.of(k: Nat, +pb: S.Blocks(), +s: Fl.Step, +o: S.Offer, h: Lve.Is.real(k, pb, s, o)) -> Ts.Fine(pb, o):
  match k:
    case 0n:
      (a, _) = h
      a
    case 1n+(+m):
      (a, _) = h
      a

def real.fine(+pb: S.Blocks(), +s: Fl.Step, +o: S.Offer, h: Lve.Real(pb, s, o)) -> Ts.Fine(pb, o):
  (+k, a) = h
  fine.of(k, pb, s, o, a)

def real.in(ts: List<&2, S.Task>, +u: S.Task, +pb: S.Blocks(), +s: Fl.Step, h: N.Owns.real(ts, pb, s), i: N.Task.in(ts, u)) -> Of.Task.real(pb, s, u):
  match ts h i:
    case Nil{} _ z:
      Empty.absurd(Of.Task.real(pb, s, u), z)
    case Con{+x, +rest} Tuple{+a, _} Inl{+e}:
      %e : Of.Task.real(pb, s, _)
      a
    case Con{+x, +rest} Tuple{_, r} Inr{t}:
      real.in(rest, u, pb, s, r, t)

def owned(+pb: S.Blocks(), +s: Fl.Step, +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, h: Of.Task.real(pb, s, S.Task.new(id, o, fs, l))) -> Ts.Fine(pb, o):
  (a, _) = h
  real.fine(pb, s, o, a)

def owns.of(a: S.All, +pb: S.Blocks(), +s: Fl.Step, h: N.All.real(a, pb, s)) -> N.Owns.real(N.All.tasks(a), pb, s):
  match a h:
    case S.All{+ts, _, _} Tuple{x, _}:
      x

# The machine and the program
# ---------------------------

def fits(d: Mn2.Disp, +two: Nat, +w: Nat, +bs: Mm.Buffers, h: Mn2.Fits(d, two, w, bs)) -> Kb.Fits(two):
  match d h:
    case Mn2.Disp{+n, +size, +k} Tuple{_, Tuple{_, Tuple{Tuple{_, +f}, Tuple{+le, _}}}}:
      Nu.fits.le(Nm.n30(), Nat.mul(64n, Sl.Slice.size(two)), U32.to_nat(size), K.le.trans(Nat.mul(64n, Sl.Slice.size(two)), Nat.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), U32.to_nat(size), K.le.add(Nat.mul(64n, Sl.Slice.size(two)), 64n), le), f)

def Programs(+n: Lr.Nums, +top: Nat, +two: Nat, +ms: Lw.Marks()) -> Data:
  Gc.And({n == Lw.Marked(n, ms) : Lr.Nums}, Ej.Top(two, top))

def program(q: Ss.Fix, +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +ds: Mm.Buffers, h: Pr.Loaded(q, pb, n, y, top, two, ms, ds)) -> Programs(n, top, two, ms):
  match q h:
    case Ss.Fix{+x, +lim, +max, +st, +ps} Tuple{_, Tuple{Tuple{_, +nm}, Tuple{+tt, Tuple{_, Tuple{_, Tuple{+t8, _}}}}}}:
      (nm, (tt, K.le.trans(2n, 8n, top, {==}, t8)))

# When the boards are quiet
# -------------------------

def link.at(+two: Nat, +v: Mm.Buffers, +b: Bool, +w: U32, h: S.Link.is(v, two, U32.add(109, U32.mul(5, Me.Bit(b))), w)) -> S.Link.is(v, two, Gr.U(Bt.Place(b, 0n)), w):
  %Bd.place.zero(b) : S.Link.is(v, two, _, w)
  h

# a word that a quiet board had before Kept.code it has after it
def quiet.one(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +b: Bool, +e: U32, +l: Nat, +hj: Gc.Le(1n+l, 64n), +w: U32, +sl: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), w), h: N.Board.quiet(ds, two, Me.Bit(b), e, l)) -> Bt.Slot.is(ds, two, l, Bt.Place(b, 0n), w):
  match h:
    case Tuple{+u, Tuple{+vu, Tuple{+x, Tuple{+lk, _}}}}:
      +sm = {K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), Kb.view.of(1n+i, two, nn, vs, bs, v, ws, ds, sa)) : Sw.Small(two)}
      +sx = {Sw.link.slot(ds, l, two, u, Bt.Place(b, 0n), x, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), vu, link.at(two, u, b, x, lk)) : Bt.Slot.is(ds, two, l, Bt.Place(b, 0n), x)}
      +z = {Dl.zero.free(b) : K.P2(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))))}
      +sy = {Kb.slot(1n+i, two, nn, vs, bs, v, ws, ds, l, Bt.Place(b, 0n), x, sa, f, hl, hj, K.p2.fst(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))), z), K.p2.snd(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))), z), sx) : Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), x)}
      %Rd2.one(bs, two, l, Bt.Place(b, 0n), x, w, sy, sl) : Bt.Slot.is(ds, two, l, Bt.Place(b, 0n), _)
      sx

def quiet.shown(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +b: Bool, +e: U32, +w0: Nat, +h0: Gc.Le(w0, 64n), +qt: N.Boards.quiet(w0, ds, two, Me.Bit(b), e), xs: Xs(), +l: Nat, +le: Gc.Le(Nat.add(Len(xs), l), w0), h: Bt.Shown(xs, l, bs, two, b, e)) -> Bt.Shown(xs, l, ds, two, b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+w, Tuple{+sl, ex}}, more}:
      +hj = {K.le.trans(1n+l, 1n+Nat.add(Len(rest), l), w0, K.le.right(Len(rest), l), le) : Gc.Le(1n+l, w0)}
      ((w, (quiet.one(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, b, e, l, K.le.trans(1n+l, w0, 64n, hj, h0), w, sl, Rd2.quiet.at(w0, l, ds, two, Me.Bit(b), e, qt, hj)), ex)),
        quiet.shown(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, b, e, w0, h0, qt, rest, 1n+l, (%Equal.sym(Nat, Nat.add(Len(rest), 1n+l), 1n+Nat.add(Len(rest), l), K.add.succ(Len(rest), l)) : Gc.Le(_, w0); le), more))

def shut.none(xs: Xs(), h: Rd2.Shut(xs)) -> {As.Opens(xs) == 0n : Nat}:
  match xs h:
    case Nil{} _:
      {==}
    case Con{+x, +rest} Tuple{+a, r}:
      %Equal.sym(Nat, As.Open(x), 0n, a) : {Nat.add(_, As.Opens(rest)) == 0n : Nat}
      shut.none(rest, r)

# LEMMA: then no lane gets an offer
def quiet.not(-Q: Type, +i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +b: Bool, +e: U32, +w0: Nat, +h0: Gc.Le(w0, 64n), +xs: Xs(), +le: Gc.Le(Len(xs), w0), +sx: Bt.Shown(xs, 0n, bs, two, b, e), +g: {X.Goes(xs, 1n+i, 0) == True{} : Bool}, +qt: N.Boards.quiet(w0, ds, two, Me.Bit(b), e)) -> Q:
  +sm = {K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), Kb.view.of(1n+i, two, nn, vs, bs, v, ws, ds, sa)) : Sw.Small(two)}
  +l0 = {(%Equal.sym(Nat, Nat.add(Len(xs), 0n), Len(xs), K.add.zero(Len(xs))) : Gc.Le(_, w0); le) : Gc.Le(Nat.add(Len(xs), 0n), w0)}
  +z = {shut.none(xs, Rd2.shut(xs, 0n, w0, ds, two, b, e, sm, quiet.shown(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, b, e, w0, h0, qt, xs, 0n, l0, sx), qt, l0)) : {As.Opens(xs) == 0n : Nat}}
  +fr = As.Frees(As.First(1n+i, xs))
  +lt = {K.p2.snd({As.Free(Gr.Nth(1n+i, xs)) == True{} : Bool}, {Nat.is_lt(fr, As.Opens(xs)) == True{} : Bool}, Sn.gives.of(xs, 1n+i, g)) : {Nat.is_lt(fr, As.Opens(xs)) == True{} : Bool}}
  K.ff(Q, Equal.trans(Bool, False{}, Nat.is_lt(fr, 0n), True{}, Equal.sym(Bool, Nat.is_lt(fr, 0n), False{}, K.lt.none(fr)), (%z : {Nat.is_lt(fr, _) == True{} : Bool}; lt)))

# The state after the lanes before this one
# -----------------------------------------

# what the lane has and reads. xs: the boards
def Basis(+i: Nat, +two: Nat, +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +w: Nat, +tn: U32, +e: U32, +r: U32, +w0: Nat, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs()) -> Data:
  Gc.And(Gc.And(Sn.Fixed(i, two, n, y, top, ms, w, tn, bs), Hp.Ex(Nat, qq => Gc.And(Dp.Small(qq), Wa.Pages(bs, qq)))), Gc.And(Gc.And(S.Link.is(v, two, G.At.epoch(), e), {Me.Bit(U32.is_eq(N.Other(r), 1)) == N.Other(r) : U32}), Gc.And(Gc.And({Len(xs) == Nat.min(w, w0) : Nat}, Bt.Board.read(vs, xs)),
    Gc.And(Gc.And(Bt.Shown(xs, 0n, bs, two, U32.is_eq(N.Other(r), 1), e), {X.Goes(xs, 1n+i, 0) == True{} : Bool}), Gc.And(Sn.Vars(i, two, U32.is_eq(N.Other(r), 1), vs, bs), Gv.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(U32.is_eq(N.Other(r), 1)))))))))

def near(+i: Nat, +two: Nat, +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +w: Nat, +tn: U32, +bs: Mm.Buffers, h: Sn.Fixed(i, two, n, y, top, ms, w, tn, bs)) -> Gc.Le(2n+i, 64n):
  ((_, (+a, +b)), _) = h
  K.le.trans(2n+i, w, 64n, b, a)

def small.lanes(+i: Nat, +two: Nat, +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +w: Nat, +tn: U32, +bs: Mm.Buffers, h: Sn.Fixed(i, two, n, y, top, ms, w, tn, bs)) -> Kb.Fits(two):
  ((f, _), _) = h
  f

def by(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +far: Maybe<&2, N.Far>, +xs: Xs(), +tn: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +p0: U32, +k0: U32, +c0: U32, ba: Basis(i, two, n, y, top, ms, w, tn, e, r, w0, v, vs, bs, xs),
  ot: N.Others.now.far(far, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, a, us, S.Cells{m, shown, notes, ss}, ds, p0, k0, c0), rn: N.Read.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, N.All.tasks(a), ds), +dn: N.Deal.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, N.All.tasks(a), S.Cells{m, shown, notes, ss}, ds), +rp: N.Read.pieces(ds, two, N.Other(r), p0, k0, c0, S.Cells{m, shown, notes, ss}), place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(N.All.tasks(a), S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Eta.Goal(i, vs, bs):
  ((+fx, +wp), ((+ep, +eb), ((+nx, +br), ((+sx, +g), (+va, +fr))))) = ba
  (((+fi, (+re, +td)), ((+od, _), _)), (_, (_, (_, (_, +la))))) = ot
  (_, (_, (+ts0, (+bn, _)))) = rn
  +hl = {near(i, two, n, y, top, ms, w, tn, bs, fx) : Gc.Le(2n+i, 64n)}
  Sn.whole(i, two, nn, vs, bs, v, ws, ds, sa, vw, pb, n, y, top, ms, q, s, r, e, w, m, shown, notes, ss, w0, N.All.tasks(a), ts0, xs, tn, p0, k0, c0, S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), 1n+i), fx, wp, (fi, (re, (td, od))),
    Sn.now.of(pb, n, y, top, two, ms, q, s, r, e, w, i, N.All.tasks(a), S.Said.ids(N.All.said(a)), m, shown, notes, ss, ds, p0, k0, c0, Rd2.lane.at(63n, i, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, N.Prog{pb, n, y, top, two, ms}, e, 1n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), S.Cells{m, shown, notes, ss}, ds, p0, k0, c0, la, hl)),
    ep, eb, nx, br, sx, g, dn, bn, rp, va, fr, place)

def quiet.by(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +w0: Nat, +h0: Gc.Le(w0, 64n), +xs: Xs(), +tn: U32, ba: Basis(i, two, n, y, top, ms, w, tn, e, r, w0, v, vs, bs, xs), +qt: N.Boards.quiet(w0, ds, two, N.Other(r), e)) -> Eta.Goal(i, vs, bs):
  ((+fx, _), ((_, +eb), ((+nx, _), ((+sx, +g), _)))) = ba
  quiet.not(Eta.Goal(i, vs, bs), i, two, nn, vs, bs, v, ws, ds, sa, small.lanes(i, two, n, y, top, ms, w, tn, bs, fx), near(i, two, n, y, top, ms, w, tn, bs, fx), U32.is_eq(N.Other(r), 1), e, w0, h0, xs, (%Equal.sym(Nat, Len(xs), Nat.min(w, w0), nx) : Gc.Le(_, w0); Mx.min.r(w, w0)), sx, g, (%Equal.sym(U32, Me.Bit(U32.is_eq(N.Other(r), 1)), N.Other(r), eb) : N.Boards.quiet(w0, ds, two, _, e); qt))

# LEMMA: in each state of the middle of a dispatch
def state(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +w0: Nat, +h0: Gc.Le(w0, 64n), +a: S.All, +far: N.Far, +xs: Xs(), +tn: U32, +ba: Basis(i, two, n, y, top, ms, w, tn, e, r, w0, v, vs, bs, xs),
  h: Gc.Alt(N.Mid.on.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds), Gc.Alt(N.Mid.off.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds), N.Mid.stop.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds))), place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(N.All.tasks(a), S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Eta.Goal(i, vs, bs):
  match h:
    case Inl{Tuple{S.Cells{+m, +shown, +notes, +ss}, Tuple{_, Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{Tuple{+ot, _}, Tuple{Tuple{+rn, Tuple{+dn, Tuple{_, +rp}}}, _}}}}}}}}:
      by(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, vw, w0, a, N.All.tasks(a), Some{far}, xs, tn, m, shown, notes, ss, p0, k0, c0, ba, ot, rn, dn, rp, place)
    case Inr{Inl{Tuple{S.Cells{+m, +shown, +notes, +ss}, Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{_, Tuple{+ot, Tuple{_, Tuple{Tuple{+rn, Tuple{+dn, +rp}}, _}}}}}}}}}}:
      by(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, vw, w0, a, S.Tasks.rest(N.All.tasks(a)), None{}, xs, tn, m, shown, notes, ss, p0, k0, c0, ba, ot, rn, dn, rp, place)
    case Inr{Inr{Tuple{_, Tuple{Tuple{_, +qt}, _}}}}:
      quiet.by(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, vw, w0, h0, xs, tn, ba, qt)

# The bank
# --------

def two.of(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +w0: Nat, +a: S.All, +far: N.Far, +ds: Mm.Buffers, h: Gc.Alt(N.Mid.on.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds), Gc.Alt(N.Mid.off.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds), N.Mid.stop.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds)))) -> S.Yes(U32.is_lt(r, 2)):
  match h:
    case Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{b, _}}}}}}}}}}:
      b
    case Inr{Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{b, _}, _}}}}}}}}}}}}}}:
      b
    case Inr{Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{b, _}}}}}}:
      b
