# How the pass runs in which a lane takes an offer
# ================================================
#
# For Decide.law(Way.enters{}) of ./lanes_lane.bend: from what is known when the lane decides (Seen) to Good or Rest of ./lanes_left_law.bend. Its premise Place.law, that the module has a place for the function of the frame of an offer, is proven in
# ./lanes_enter_fn.bend.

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

# The frame of an offer waits where a block of the program ends, so its function is one of the program, which the module has
def Place.law() -> Type:
  @+q: Ss.Fix -> @+pb: S.Blocks() -> @+n: Lr.Nums -> @+y: Rt.Layout -> @+top: Nat -> @+two: Nat -> @+ms: Lw.Marks() -> @+ds: Mm.Buffers -> Pr.Loaded(q, pb, n, y, top, two, ms, ds) -> @+o: S.Offer -> S.Offer.fine(pb, o) -> Dl.Placed(n, o)

# the offer of the own work of the task
def Own.fine(own: Maybe<&2, S.Own>, +pb: S.Blocks()) -> Data:
  match own:
    case None{}:
      Unit
    case Some{S.Own{_, +o, _}}:
      S.Offer.fine(pb, o)

def Task.own(t: S.Task, +pb: S.Blocks()) -> Data:
  match t:
    case S.Task{own, _, _, _}:
      Own.fine(own, pb)

def Offs(ts: List<&2, S.Task>, +pb: S.Blocks()) -> Data:
  match ts:
    case Nil{}:
      Unit
    case Con{t, rest}:
      Gc.And(Task.own(t, pb), Offs(rest, pb))

def own.of(+pb: S.Blocks(), +s: Fl.Step, own: Maybe<&2, S.Own>, +p: S.Point, c: S.Task.comes(pb, s, own, p)) -> Own.fine(own, pb) & S.Task.comes(pb, s, own, p):
  match own c:
    case None{} c0:
      (Unit{}, c0)
    case Some{S.Own{+w, +o, +fs}} Inl{Tuple{+b, e}}:
      (Inr{b}, Inl{(b, e)})
    case Some{S.Own{+w, +o, +fs}} Inr{Tuple{+f, r}}:
      (Inl{f}, Inr{(f, r)})

def offs.con(+t: S.Task, +rest: List<&2, S.Task>, +pb: S.Blocks(), +s: Fl.Step, a: Task.own(t, pb) & S.Task.fine(pb, s, t), b: Offs(rest, pb) & S.Tasks.fine(rest, pb, s)) -> Offs(Con{t, rest}, pb) & S.Tasks.fine(Con{t, rest}, pb, s):
  (a1, a2) = a
  (b1, b2) = b
  ((a1, b1), (a2, b2))

def task.back(+own: Maybe<&2, S.Own>, +hd: S.Hand, +p: S.Point, +es: List<&2, S.Entry>, +pb: S.Blocks(), +s: Fl.Step, c: Own.fine(own, pb) & S.Task.comes(pb, s, own, p), r: S.Point.suits(pb, p, hd) & S.Entries.fine(es, pb, S.Task.start(pb, s, own), p, S.Own.depth(own))) ->
  Own.fine(own, pb) & S.Task.fine(pb, s, S.Task{own, hd, p, es}):
  (a, b) = c
  (a, (b, r))

def task.of(t: S.Task, +pb: S.Blocks(), +s: Fl.Step, h: S.Task.fine(pb, s, t)) -> Task.own(t, pb) & S.Task.fine(pb, s, t):
  match t h:
    case S.Task{+own, +hd, +p, +es} Tuple{c, r}:
      task.back(own, hd, p, es, pb, s, own.of(pb, s, own, p, c), r)

def offs(ts: List<&2, S.Task>, +pb: S.Blocks(), +s: Fl.Step, h: S.Tasks.fine(ts, pb, s)) -> Offs(ts, pb) & S.Tasks.fine(ts, pb, s):
  match ts h:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{+t, +rest} Tuple{a, b}:
      offs.con(t, rest, pb, s, task.of(t, pb, s, a), offs(rest, pb, s, b))

def owned(ts: List<&2, S.Task>, +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +pb: S.Blocks(), h: Offs(ts, pb), i: N.Task.in(ts, S.Task.new(id, o, fs, l))) -> S.Offer.fine(pb, o):
  match ts h i:
    case Nil{} _ z:
      Empty.absurd(S.Offer.fine(pb, o), z)
    case Con{+x, +rest} Tuple{+a, _} Inl{+e}:
      (%e : Task.own(_, pb); a)
    case Con{+x, +rest} Tuple{_, r} Inr{t}:
      owned(rest, id, o, fs, l, pb, r, t)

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
    case Ss.Fix{+x, +lim, +max, +st, +ps} Tuple{_, Tuple{Tuple{_, +nm}, Tuple{Tuple{+tt, _}, Tuple{_, Tuple{_, Tuple{+t8, _}}}}}}:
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
    case Inr{Inl{Tuple{S.Cells{+m, +shown, +notes, +ss}, Tuple{+p0, Tuple{+k0, Tuple{+c0, Tuple{_, Tuple{+ot, Tuple{_, Tuple{Tuple{+rn, Tuple{+dn, Tuple{+rp, _}}}, _}}}}}}}}}}:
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

# What the lane knows
# -------------------

# the parts of Decides that hold when it decides, for the lane 1 + i
def First(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +d: Mn2.Disp, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Bt.Vars.has(vs, Ma.Run(), 1)), Gc.And(Gc.And(La.Holds(La.Fixed.code(), Gr.U(1n+i), Me.St{vs, bs}), La.Stays(La.Words.code(1n+i), Gr.U(1n+i), Me.St{vs, bs})), Gc.And(Gc.And(Bt.Vars.has(vs, G.Bank(), N.Other(r)), {List.length(&2, U32, vs) == List.length(&2, U32, Mn2.Vars(d)) : Nat}),
    La.Zeros([G.Fail(), G.Goes(), G.Again(), G.Taken(), G.Wish(), G.Flat(), G.Late.var()], Me.St{vs, bs}))))

def long(d: Mn2.Disp, +vs: Xs(), h: {List.length(&2, U32, vs) == List.length(&2, U32, Mn2.Vars(d)) : Nat}) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  match d:
    case Mn2.Disp{_, _, _}:
      h

def first.vars(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +d: Mn2.Disp, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers, +eb: {Me.Bit(U32.is_eq(N.Other(r), 1)) == N.Other(r) : U32}, h: First(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, vs, bs)) -> Sn.Vars(i, two, U32.is_eq(N.Other(r), 1), vs, bs):
  ((+hs, +rn), ((+fx, +wd), ((+bk, +le), +zs))) = h
  (long(d, vs, le), ((hs, rn), ((fx, wd), ((%Equal.sym(U32, Me.Bit(U32.is_eq(N.Other(r), 1)), N.Other(r), eb) : Bt.Vars.has(vs, G.Bank(), _); bk), Ev.zeros(Me.St{vs, bs}, zs)))))

# where the lane is
def Where(+i: Nat, +two: Nat, +tn: U32, +vs: Xs()) -> Data:
  Le.Has.all(Lv.Where(1n+i, two, tn), vs)

def knows(+i: Nat, +two: Nat, +tn: U32, +b: Bool, +e: U32, +vs: Xs(), +bs: Mm.Buffers, +r: Le.Room(vs), +sl: Bt.Slot.is(bs, two, 1n+i, 47n, e), +bk: Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), h: Where(i, two, tn, vs)) -> Bt.Knows(vs, bs, two, 1n+i, b, e):
  (w1, (w2, (_, (w4, (w5, _))))) = h
  (Lf.there(vs, r), (w1, (w2, (w5, (w4, (bk, sl))))))

def saves(+i: Nat, +two: Nat, +tn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+i, two, v), +r: Le.Room(vs), +dk: {T1.Code(La.Kept.code(), Gr.U(1n+i), vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>}, h: Where(i, two, tn, vs)) -> Kb.Saves(1n+i, two, Gr.U(1n+i), vs, bs, v, ws, ds):
  (_, (w2, (_, (_, (w5, _))))) = h
  ((sm, vw), ((r, (w5, w2)), dk))

def me.of(+i: Nat, +two: Nat, +tn: U32, +vs: Xs(), h: Where(i, two, tn, vs)) -> Bt.Vars.has(vs, G.Me(), Gr.U(1n+i)):
  (a, _) = h
  a

# the boards that it has read
def Read(+two: Nat, +r: U32, +e: U32, +w: Nat, +w0: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), xs => Gc.And(Bt.Shown(xs, 0n, bs, two, U32.is_eq(N.Other(r), 1), e), Gc.And({Len(xs) == Nat.min(w, w0) : Nat}, Bt.Board.read(vs, xs))))

def seen.of(+n: U32, +x: Me.St, h: Wy.Says(n, x)) -> {La.Is(Ma.And(G.Board(G.V(G.Me()), G.K(0)), G.K(29)), n, x) == True{} : Bool}:
  (_, (a, _)) = h
  a

def read.of(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +d: Mn2.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +sy: Wy.Says(Gr.U(1n+i), Me.St{vs, bs}), h: La.Boarded(La.Here{N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, d, 1n+i, w0, most, a, j, b0}, Me.St{vs, bs})) -> Read(two, r, e, w, w0, vs, bs):
  match h:
    case Inl{+no}:
      K.ff(Read(two, r, e, w, w0, vs, bs), Equal.trans(Bool, False{}, La.Is(La.Sees(1n+i), Gr.U(1n+i), Me.St{vs, bs}), True{}, Equal.sym(Bool, La.Is(La.Sees(1n+i), Gr.U(1n+i), Me.St{vs, bs}), False{}, no), seen.of(Gr.U(1n+i), Me.St{vs, bs}, sy)))
    case Inr{Tuple{+xs, Tuple{+sx, Tuple{+nx, Tuple{+br, _}}}}}:
      (xs, (sx, (nx, br)))


def vars.len(+i: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Sn.Vars(i, two, b, vs, bs)) -> {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}:
  (a, _) = h
  a

def vars.bank(+i: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Sn.Vars(i, two, b, vs, bs)) -> Bt.Vars.has(vs, G.Bank(), Me.Bit(b)):
  (_, (_, (_, (a, _)))) = h
  a

def vars.fixed(+i: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers, h: Sn.Vars(i, two, b, vs, bs)) -> Ag2.Still(La.Fixed.code(), Gr.U(1n+i), vs, bs):
  (_, (_, ((a, _), _))) = h
  a

def core(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +d: Mn2.Disp, +w0: Nat, +a: S.All, +far: N.Far, +vs: Xs(), +bs: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +lw: Gc.Le(2n+i, w), +h0: Gc.Le(w0, 64n), +sy: Wy.Says(Gr.U(1n+i), Me.St{vs, bs}), +dk: {T1.Code(La.Kept.code(), Gr.U(1n+i), vs, bs) == Some{Me.St{ws, ds}} : Maybe<&2, Me.St>},
  +fi: First(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, vs, bs), +gv0: Gv.Given(two, w, bs), gv: Gv.Given(two, w, bs), lk: N.Lane.link(bs, two, 1n+i, G.At.epoch(), e), rd: Read(two, r, e, w, w0, vs, bs), +ff: Kb.Fits(two), +pr: Programs(n, top, two, ms), +ey: {y == Tune.layout() : Rt.Layout},
  +st: Gc.Alt(N.Mid.on.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds), Gc.Alt(N.Mid.off.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds), N.Mid.stop.far(Some{far}, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, a, ds))), place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(N.All.tasks(a), S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Eta.Goal(i, vs, bs):
  match gv lk rd:
    case Tuple{+sm, Tuple{+hw, Tuple{+c4, Tuple{Tuple{+tn, +c2}, Tuple{+wh, _}}}}} Tuple{+v, Tuple{+vw, +ep}} Tuple{+xs, Tuple{+sx, Tuple{+nx, +br}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +nn = Gr.U(1n+i)
      +hl = {K.le.trans(2n+i, w, 64n, lw, hw) : Gc.Le(2n+i, 64n)}
      +eb = {Ev.other(r, two.of(pb, n, y, top, two, ms, q, s, r, e, w, i, w0, a, far, ds, st)) : {Me.Bit(b) == N.Other(r) : U32}}
      +va = {first.vars(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, vs, bs, eb, fi) : Sn.Vars(i, two, b, vs, bs)}
      +ro = {Sn.room.of(vs, vars.len(i, two, b, vs, bs, va)) : Le.Room(vs)}
      +wr = {Lv.placed(1n+i, vs, bs, two, tn, K.le.trans(1n+i, 64n, 448n, K.le.trans(1n+i, 2n+i, 64n, K.le.right(1n, 1n+i), hl), {==}), ro, c2, c4, vars.fixed(i, two, b, vs, bs, va)) : Where(i, two, tn, vs)}
      +sa = {saves(i, two, tn, vs, bs, v, ws, ds, sm, vw, ro, dk, wr) : Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds)}
      +s47 = {Sw.link.slot(bs, 1n+i, two, v, 47n, e, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), vw, ep) : Bt.Slot.is(bs, two, 1n+i, 47n, e)}
      +g = {Wy.goes(1n+i, vs, bs, xs, two, b, e, ro, Sn.few.of(w, w0, Len(xs), nx, hw), K.le.lt(1n+i, 64n, hl), knows(i, two, tn, b, e, vs, bs, ro, s47, vars.bank(i, two, b, vs, bs, va), wr), br, me.of(i, two, tn, vs, wr), sy) : {X.Goes(xs, 1n+i, 0) == True{} : Bool}}
      +fx = {((ff, (hw, lw)), ((c2, c4), (K.p2.fst({n == Lw.Marked(n, ms) : Lr.Nums}, Ej.Top(two, top), pr), (ey, K.p2.snd({n == Lw.Marked(n, ms) : Lr.Nums}, Ej.Top(two, top), pr))))) : Sn.Fixed(i, two, n, y, top, ms, w, tn, bs)}
      state(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, vw, w0, h0, a, far, xs, tn, ((fx, Lk.pages.of(bs, wh)), ((ep, eb), ((nx, br), ((sx, g), (va, Gv.free(two, w, bs, b, gv0)))))), st, place)

# The first lane takes no offer here
# ----------------------------------

def zero.me(+two: Nat, +tn: U32, +vs: Xs(), h: Le.Has.all(Lv.Where(0n, two, tn), vs)) -> Bt.Vars.has(vs, G.Me(), Gr.U(0n)):
  (a, _) = h
  a

def first.not(-Q: Type, d: Mn2.Disp, +two: Nat, +w: Nat, +vs: Xs(), +bs: Mm.Buffers, gv: Gv.Given(two, w, bs), +le: {List.length(&2, U32, vs) == List.length(&2, U32, Mn2.Vars(d)) : Nat}, +fx: La.Holds(La.Fixed.code(), Gr.U(0n), Me.St{vs, bs}), +h: {La.Is(G.V(G.Me()), Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}) -> Q:
  match d gv:
    case Mn2.Disp{+dn, +dz, +dk} Tuple{_, Tuple{_, Tuple{+c4, Tuple{Tuple{+tn, +c2}, _}}}}:
      +ro = {Sn.room.of(vs, le) : Le.Room(vs)}
      +me = {zero.me(two, tn, vs, Lv.placed(0n, vs, bs, two, tn, {==}, ro, c2, c4, fx)) : Bt.Vars.has(vs, G.Me(), Gr.U(0n))}
      K.ff(Q, (%Wy.value(G.V(G.Me()), Gr.U(0n), vs, bs, Gr.U(0n), ro, me) : {U32.is_ne(_, 0) == True{} : Bool}; h))

# WHAT IS KNOWN when the lane decides
# -----------------------------------

def Real(t: N.Turn, +a: S.All) -> Data:
  match t:
    case N.Turn{+g, _, +s, _, _, _}:
      Offs(N.All.tasks(a), N.Prog.blocks(g))

# all of Decides, but for what the tasks mean
def Seen(+h: La.Here, +x: Me.St) -> Data:
  Gc.And(Gc.And(Gc.And(La.Var(x, G.Stage(), 9), Gc.And(La.Var(x, Ma.Run(), 1), La.Fresh(h, x))), Gc.And(La.Known(h, x), Gc.And(La.Loaded(h, x), Gc.And(La.Boarded(h, x), Gc.And(La.Echoed(h, x), Gc.And(N.Lane.link(C.St.bs(x), La.Here.two(h), La.Here.l(h), G.At.epoch(), La.Turn.e(La.Here.t(h))),
    Gc.And(Mn2.Fits(La.Here.d(h), La.Here.two(h), Mn2.Turn.w(La.Here.t(h)), C.St.bs(x)), Mn2.Ready(La.Here.l(h), La.Here.two(h), C.St.bs(x))))))))),
    Gc.And(Real(La.Here.t(h), La.Here.a(h)), Hp.Ex(Me.St, y => Gc.And({La.Does(La.Kept.code(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, Gc.And(N.Within.far(Some{La.Here.j(h)}, La.Here.t(h), La.Here.l(h), La.Here.w0(h), La.Here.a(h), N.Now(La.Here.l(h), La.Here.two(h), C.St.bs(y))), Gc.And(We.Near(La.Here.most(h), La.Here.j(h)), La.Since(h, C.St.bs(y))))))))

def all.back(+ts: List<&2, S.Task>, +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +pb: S.Blocks(), +s: Fl.Step, h: Offs(ts, pb) & S.Tasks.fine(ts, pb, s), r: S.Said.fine(ss, pb) & S.All.once(S.All{ts, ss, ck}) & S.Named.agree(S.Tasks.named(ts, S.Saids.named(ss))) & S.Check.comes(pb, s, ck)) -> Offs(ts, pb) & S.All.fine(pb, s, S.All{ts, ss, ck}):
  (a, b) = h
  (a, (b, r))

def all.of(a: S.All, +pb: S.Blocks(), +s: Fl.Step, h: S.All.fine(pb, s, a)) -> Offs(N.All.tasks(a), pb) & S.All.fine(pb, s, a):
  match a h:
    case S.All{+ts, +ss, +ck} Tuple{b, r}:
      all.back(ts, ss, ck, pb, s, offs(ts, pb, s, b), r)

def real.back(+a: S.All, +pb: S.Blocks(), +s: Fl.Step, h: Offs(N.All.tasks(a), pb) & S.All.fine(pb, s, a), rr: N.All.real(a, pb, s)) -> Offs(N.All.tasks(a), pb) & (S.All.fine(pb, s, a) & N.All.real(a, pb, s)):
  (o, f) = h
  (o, (f, rr))

def real.of(t: N.Turn, +a: S.All, m: N.Means(t, a)) -> Real(t, a) & N.Means(t, a):
  match t m:
    case N.Turn{+g, +q, +s, +r, +e, +w} Tuple{f, +rr}:
      real.back(a, N.Prog.blocks(g), s, all.of(a, N.Prog.blocks(g), s, f), rr)

def both.of(+h: La.Here, +x: Me.St, +a: Gc.And(Gc.And(La.Var(x, G.Stage(), 9), Gc.And(La.Var(x, Ma.Run(), 1), La.Fresh(h, x))), Gc.And(La.Known(h, x), Gc.And(La.Loaded(h, x), Gc.And(La.Boarded(h, x), Gc.And(La.Echoed(h, x), Gc.And(N.Lane.link(C.St.bs(x), La.Here.two(h), La.Here.l(h), G.At.epoch(), La.Turn.e(La.Here.t(h))),
    Gc.And(Mn2.Fits(La.Here.d(h), La.Here.two(h), Mn2.Turn.w(La.Here.t(h)), C.St.bs(x)), Mn2.Ready(La.Here.l(h), La.Here.two(h), C.St.bs(x))))))))), +y: Me.St, +e: {La.Does(La.Kept.code(), La.Here.n(h), x) == Some{y} : Maybe<&2, Me.St>}, +w: Gc.And(N.Within.far(Some{La.Here.j(h)}, La.Here.t(h), La.Here.l(h), La.Here.w0(h), La.Here.a(h), N.Now(La.Here.l(h), La.Here.two(h), C.St.bs(y))), Gc.And(We.Near(La.Here.most(h), La.Here.j(h)), La.Since(h, C.St.bs(y)))),
  m: Real(La.Here.t(h), La.Here.a(h)) & N.Means(La.Here.t(h), La.Here.a(h))) -> Seen(h, x) & La.Decides(h, x):
  (+rr, mm) = m
  ((a, (rr, (y, (e, w)))), (a, (y, (e, (mm, w)))))

# LEMMA
def both(+h: La.Here, +x: Me.St, d: La.Decides(h, x)) -> Seen(h, x) & La.Decides(h, x):
  match d:
    case Tuple{+a, Tuple{+y, Tuple{+e, Tuple{m, +w}}}}:
      both.of(h, x, a, y, e, w, real.of(La.Here.t(h), La.Here.a(h), m))

# THE RUN
# -------

def other(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +d: Mn2.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +lw: Gc.Le(2n+i, w), +sy: Wy.Says(Gr.U(1n+i), Me.St{vs, bs}), place: Place.law(), h: Seen(La.Here{N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, d, 1n+i, w0, most, a, j, b0}, Me.St{vs, bs})) -> Eta.Goal(i, vs, bs):
  match h:
    case Tuple{Tuple{Tuple{+hs, Tuple{+rn, Tuple{_, Tuple{_, +zs}}}}, Tuple{Tuple{+hf, Tuple{+hw, Tuple{+bk, Tuple{_, +ln}}}}, Tuple{_, Tuple{+bo, Tuple{_, Tuple{+lk, Tuple{+ft, _}}}}}}}, Tuple{+rl, Tuple{Me.St{+ws, +ds}, Tuple{+dk, Tuple{Tuple{Tuple{+st, _}, Tuple{+h0, Tuple{_, Tuple{+pl, Tuple{_, Tuple{_, Tuple{+ey, _}}}}}}}, _}}}}}:
      +gv = {Gv.given(d, two, w, bs, ft) : Gv.Given(two, w, bs)}
      core(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, a, j, vs, bs, ws, ds, lw, h0, sy, dk, ((hs, rn), ((hf, hw), ((bk, ln), zs))), gv, gv, lk, read.of(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, most, a, j, b0, vs, bs, sy, bo), fits(d, two, w, bs, ft), program(q, pb, n, y, top, two, ms, ds, pl), ey, st,
        +id => +o => +fs => +in => place(q)(pb)(n)(y)(top)(two)(ms)(ds)(pl)(o)(owned(N.All.tasks(a), id, o, fs, 1n+i, pb, rl, in)))

def none(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +d: Mn2.Disp, +w0: Nat, +most: Nat, +a: S.All, +j: N.Far, +b0: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, sy: Wy.Says(Gr.U(0n), Me.St{vs, bs}), h: Seen(La.Here{N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, d, 0n, w0, most, a, j, b0}, Me.St{vs, bs}), -Q: Type) -> Q:
  match sy h:
    case Tuple{+m0, _} Tuple{Tuple{_, Tuple{Tuple{+hf, Tuple{_, Tuple{_, Tuple{_, +ln}}}}, Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{+ft, _}}}}}}}, _}:
      first.not(Q, d, two, w, vs, bs, Gv.given(d, two, w, bs, ft), ln, hf, m0)

def Runs.law() -> Type:
  @+h: La.Here -> @+x: Me.St -> Gc.Le(1n+La.Here.l(h), Mn2.Turn.w(La.Here.t(h))) -> {La.Way.of(h, x) == La.Way.enters{} : La.Way} -> Seen(h, x) -> Gc.Alt(Ll.Good(La.Here.n(h), C.St.vs(x), C.St.bs(x)), Ll.Rest(La.Here.n(h), C.St.vs(x), C.St.bs(x)))

def go(place: Place.law(), h: La.Here, x: Me.St, +le: Gc.Le(1n+La.Here.l(h), Mn2.Turn.w(La.Here.t(h))), +sy: Wy.Says(La.Here.n(h), x), +sn: Seen(h, x)) -> Gc.Alt(Ll.Good(La.Here.n(h), C.St.vs(x), C.St.bs(x)), Ll.Rest(La.Here.n(h), C.St.vs(x), C.St.bs(x))):
  match h x:
    case La.Here{N.Turn{N.Prog{+pb, +n, +y, +top, +two, +ms}, +q, +s, +r, +e, +w}, +d, 0n, +w0, +most, +a, +j, +b0} Me.St{+vs, +bs}:
      none(pb, n, y, top, two, ms, q, s, r, e, w, d, w0, most, a, j, b0, vs, bs, sy, sn, Gc.Alt(Ll.Good(Gr.U(0n), vs, bs), Ll.Rest(Gr.U(0n), vs, bs)))
    case La.Here{N.Turn{N.Prog{+pb, +n, +y, +top, +two, +ms}, +q, +s, +r, +e, +w}, +d, 1n+(+i), +w0, +most, +a, +j, +b0} Me.St{+vs, +bs}:
      other(pb, n, y, top, two, ms, q, s, r, e, w, i, d, w0, most, a, j, b0, vs, bs, le, sy, place, sn)

# LEMMA: how the pass runs
def runs(place: Place.law()) -> Runs.law():
  +h => +x => +le => +e => +sn => go(place, h, x, le, Wy.says(h, x, e), sn)
