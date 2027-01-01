# A lane takes an offer: the whole pass, from the state with its cells named
# =========================================================================
#
# As ./lanes_enter_seen.bend and `by` of ./lanes_enter_runs.bend, with all that is known at the end (./lanes_enters_piece.bend), and the task of the lane.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Link/proofs/rel.bend as Lr
import ./lanes_holds.bend as H
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_words.bend as Lw
import ./lanes_watch.bend as Wa
import ./lanes_enter_numbers.bend as En
import ../../../../Compiler/Flow/impl.bend as Fl
import ./lanes_steps.bend as T
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/board_text.bend as Bt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ./lanes_due_places.bend as Dp
import ./lanes_enter_piece.bend as Ec2
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/takes_text.bend as X
import ./lanes_kept_back.bend as Kb
import ./lanes_enter_offer.bend as Eo
import ./lanes_reads.bend as Rd2
import ./lanes_still_state.bend as Ss2
import ./lanes_rest_others.bend as Ro2
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ./lanes_left_given.bend as Gv
import ./lanes_enter_deal.bend as Dl
import ./lanes_enter_all.bend as Al
import ./lanes_enter_seen.bend as Sn
import ./lanes_enter_runs.bend as Rn
import ./lanes_enters_all.bend as Ga2
import ./lanes_enter_told.bend as Tl

def Xs() -> Data:
  List<&2, U32>

# qq: the pages of the buffer; p, k, c: the pieces that the lane read
def Goal(+i: Nat, +n: Lr.Nums, +ms: Lw.Marks(), +two: Nat, +top: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +vs: Xs(), +b: Bool, +p0: U32, +c0: U32, +ts: List<&2, S.Task>) -> Type:
  Sigma<Nat, qq => Sigma<U32, p => Sigma<U32, k => Sigma<U32, c => Gc.And(S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), En.Word.of(p, k, c)), Al.Cells(i, n, two, v, notes, ss, e, p, k, c, p0, c0)) & Ga2.Goal(i, n, ms, two, top, qq, v, bs, m, shown, notes, ss, e, vs, p, k, c, b, ts)>>>>

def job.put(+n: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +two: Nat, +bs: Mm.Buffers, +b: Bool, +j: Nat, +h: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +rc: S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), +sl: Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+h), S.Bytes(id)), +i: Nat, +ts: List<&2, S.Task>, +in: N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)), p: Dl.Placed(n, o)) -> Ga2.Job(n, m, shown, notes, ss, two, bs, b, j, h, i, ts):
  (+at, +pl) = p
  (id, (o, (fs, (at, (in, ((rc, pl), sl))))))

def job.of(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ts: List<&2, S.Task>, +xs: Xs(), +le: Gc.Le(Dl.Len(xs), 64n), +j: Nat, +h: Nat, +tk: As.Takes(xs, 1n+i, j, h),
  place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o), g: Eo.Got(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, ts, j, h)) -> Ga2.Job(n, m, shown, notes, ss, two, bs, U32.is_eq(N.Other(r), 1), j, h, i, ts):
  match g:
    case Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{_, Tuple{+in, Tuple{+rc, +sl}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +lt = Ss2.takes.last(xs, 1n+i, j, h, tk)
      job.put(n, m, shown, notes, ss, two, bs, b, j, h, id, o, fs, rc, Kb.slot(1n+i, two, nn, vs, bs, v, ws, ds, j, Bt.Place(b, 1n+h), S.Bytes(id), sa, f, hl, K.le.trans(1n+j, Dl.Len(xs), 64n, Ss2.shows.low(j, xs, h, lt), le), Ro2.offer(b, h, Gr.Nth(j, xs), lt), Dl.place.free(b, h, Ss2.few.word(Gr.Nth(j, xs), h, lt)), sl), i, ts, in, place(id)(o)(fs)(in))

def job(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ts: List<&2, S.Task>, +xs: Xs(), +le: Gc.Le(Dl.Len(xs), 64n), +sx: Bt.Shown(xs, 0n, ds, two, U32.is_eq(N.Other(r), 1), e), +g: Dl.Gives(xs, 1n+i), +d: N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), +j: Nat, +h: Nat, +tk: As.Takes(xs, 1n+i, j, h),
  place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Ga2.Job(n, m, shown, notes, ss, two, bs, U32.is_eq(N.Other(r), 1), j, h, i, ts):
  job.of(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, f, hl, m, shown, notes, ss, ts, xs, le, j, h, tk, place,
    Eo.taken(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, 1n+i, S.Cells{m, shown, notes, ss}, ds, ts, xs, j, h, sx, tk, K.p2.snd({As.Free(Gr.Nth(1n+i, xs)) == True{} : Bool}, {Nat.is_lt(As.Frees(As.First(1n+i, xs)), As.Opens(xs)) == True{} : Bool}, g), d))

def last(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +w0: Nat, +ts: List<&2, S.Task>, +xs: Xs(), +qq: Nat, +tn: U32, +p0: U32, +c0: U32, +fx: Sn.Fixed(i, two, n, y, top, ms, w, tn, bs), +cx: Ec2.Ctx(i, n, ms, two, top, qq, v, bs, m, shown, notes, ss, e), +ep: S.Link.is(v, two, G.At.epoch(), e), +nx: {Sn.Len(xs) == Nat.min(w, w0) : Nat}, +dl: Sn.Dealt(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, two, U32.is_eq(N.Other(r), 1), e, ts, xs), +g: {X.Goes(xs, 1n+i, 0) == True{} : Bool}, +fc: Bt.Vars.has(vs, G.Fc(), 0), +va: Sn.Vars(i, two, U32.is_eq(N.Other(r), 1), vs, bs),
  ce: Tl.Cells(i, n, two, bs, v, notes, ss, e, Me.Bit(U32.is_eq(N.Other(r), 1)), p0, c0), fr: Gv.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(U32.is_eq(N.Other(r), 1)))), bo: Sn.Own(i, two, e, U32.is_eq(N.Other(r), 1), xs, vs, bs),
  place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Goal(i, n, ms, two, top, v, bs, m, shown, notes, ss, e, vs, U32.is_eq(N.Other(r), 1), p0, c0, ts):
  ((+f, (+hw, +lw)), ((+c2, +c4), _)) = fx
  (+p, (+k, (+c, (+hp, +cel)))) = ce
  (+fv, +hf) = fr
  (+bw, +bds) = bo
  +b = U32.is_eq(N.Other(r), 1)
  +hl = {K.le.trans(2n+i, w, 64n, lw, hw) : Gc.Le(2n+i, 64n)}
  +sm = {K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), Kb.view.of(1n+i, two, nn, vs, bs, v, ws, ds, sa)) : Sw.Small(two)}
  (qq, (p, (k, (c, ((hp, cel), Ga2.run(ts, i, n, ms, two, top, qq, v, bs, m, shown, notes, ss, e, p, k, c, p0, c0, b, T.D(vs, G.Ent()), T.D(vs, G.Ready()), fv, bw, xs, vs, cx, cel, Sn.vars(i, two, sm, b, e, tn, En.Word.of(p, k, c), fv, vs, bs, v, vw, hl, c2, c4, ep, hp, hf, fc, va), bds,
    +j => +h => +tk => job(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, f, hl, m, shown, notes, ss, ts, xs, Sn.few.of(w, w0, Sn.Len(xs), nx, hw), K.p2.fst(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl), Sn.gives.of(xs, 1n+i, g), K.p2.snd(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl), j, h, tk, place)))))))

def whole(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +w0: Nat, +ts: List<&2, S.Task>, +ts0: List<&2, S.Task>, +xs: Xs(), +tn: U32, +p0: U32, +k0: U32, +c0: U32, +busy: Bool, +fx: Sn.Fixed(i, two, n, y, top, ms, w, tn, bs), wp: Hp.Ex(Nat, qq => Gc.And(Dp.Small(qq), Wa.Pages(bs, qq))), +he: Sn.Held(n, ms, y, m, shown, notes, ss, ds), sn: Sn.Seen(pb, n, y, top, two, ms, e, i, m, shown, notes, ss, ds, p0, k0, c0, busy),
  +ep: S.Link.is(v, two, G.At.epoch(), e), +eb: {Me.Bit(U32.is_eq(N.Other(r), 1)) == N.Other(r) : U32}, +nx: {Sn.Len(xs) == Nat.min(w, w0) : Nat}, +br: Bt.Board.read(vs, xs), +sx: Bt.Shown(xs, 0n, bs, two, U32.is_eq(N.Other(r), 1), e), +g: {X.Goes(xs, 1n+i, 0) == True{} : Bool}, +dn: N.Deal.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, ts, S.Cells{m, shown, notes, ss}, ds), +bn: N.Boards.now(w0, ds, two, N.Other(r), e, ts0), +rp: N.Read.pieces(ds, two, N.Other(r), p0, k0, c0, S.Cells{m, shown, notes, ss}),
  +va: Sn.Vars(i, two, U32.is_eq(N.Other(r), 1), vs, bs), fr: Gv.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(U32.is_eq(N.Other(r), 1)))), place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Goal(i, n, ms, two, top, v, bs, m, shown, notes, ss, e, vs, U32.is_eq(N.Other(r), 1), p0, c0, ts):
  ((+f, (+hw, +lw)), (_, (+nm, (+ey, +tp)))) = fx
  (+qq, (+lq, +pg)) = wp
  (+fi, (+re, (+td, +od))) = he
  (+u, (+vu, +nw)) = sn
  (+le, _) = va
  +b = U32.is_eq(N.Other(r), 1)
  +hl = {K.le.trans(2n+i, w, 64n, lw, hw) : Gc.Le(2n+i, 64n)}
  +sm = {K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), Kb.view.of(1n+i, two, nn, vs, bs, v, ws, ds, sa)) : Sw.Small(two)}
  +dl = {Sn.dealt(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, pb, n, y, top, ms, q, s, r, e, w, w0, S.Cells{m, shown, notes, ss}, ts, xs, hw, lw, nx, sx, dn) : Sn.Dealt(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, two, b, e, ts, xs)}
  +sd = K.p2.fst(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl)
  +wa = {Dl.waits(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, 1n+i, S.Cells{m, shown, notes, ss}, ds, ts, xs, Sn.gives.of(xs, 1n+i, g), K.p2.snd(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl)) : N.Lane.waits(n, y, two, N.Other(r), e, 1n+i, S.Cells{m, shown, notes, ss}, ds)}
  last(i, two, nn, vs, bs, v, ws, ds, sa, vw, pb, n, y, top, ms, q, s, r, e, w, m, shown, notes, ss, w0, ts, xs, qq, tn, p0, c0, fx, Sn.ctx(i, two, nn, vs, bs, v, ws, ds, sa, vw, n, ms, y, top, m, shown, notes, ss, e, qq, lq, pg, nm, ey, tp, fi, re, td, od, ep), ep, nx, dl, g, Sn.fc.of(i, two, nn, vs, bs, v, ws, ds, sa, n, y, N.Other(r), e, S.Cells{m, shown, notes, ss}, wa, Sn.room.of(vs, le)), va,
    Tl.cells(i, two, nn, vs, bs, v, ws, ds, sa, vw, b, f, hl, e, m, shown, notes, ss, u, vu, pb, n, y, top, ms, p0, k0, c0, busy, ey, nw, (%Equal.sym(U32, Me.Bit(b), N.Other(r), eb) : N.Read.pieces(ds, two, _, p0, k0, c0, S.Cells{m, shown, notes, ss}); rp), (%Equal.sym(U32, Me.Bit(b), N.Other(r), eb) : N.Lane.waits(n, y, two, _, e, 1n+i, S.Cells{m, shown, notes, ss}, ds); wa)),
    fr, Sn.boards(i, two, sm, ds, r, e, w, w0, ts0, xs, vs, bs, b, eb, nx, hw, hl, br, sx, sd, g, bn), place)

def by(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +w0: Nat, +a: S.All, +us: List<&2, S.Task>, +far: Maybe<&2, N.Far>, +xs: Xs(), +tn: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +p0: U32, +k0: U32, +c0: U32, ba: Rn.Basis(i, two, n, y, top, ms, w, tn, e, r, w0, v, vs, bs, xs),
  ot: N.Others.now.far(far, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, a, us, S.Cells{m, shown, notes, ss}, ds, p0, k0, c0), rn: N.Read.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, N.All.tasks(a), ds), +dn: N.Deal.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, N.All.tasks(a), S.Cells{m, shown, notes, ss}, ds), +rp: N.Read.pieces(ds, two, N.Other(r), p0, k0, c0, S.Cells{m, shown, notes, ss}), place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(N.All.tasks(a), S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Goal(i, n, ms, two, top, v, bs, m, shown, notes, ss, e, vs, U32.is_eq(N.Other(r), 1), p0, c0, N.All.tasks(a)):
  ((+fx, +wp), ((+ep, +eb), ((+nx, +br), ((+sx, +g), (+va, +fr))))) = ba
  (((+fi, (+re, +td)), ((+od, _), _)), (_, (_, (_, (_, +la))))) = ot
  (_, (_, (+ts0, (+bn, _)))) = rn
  +hl = {Rn.near(i, two, n, y, top, ms, w, tn, bs, fx) : Gc.Le(2n+i, 64n)}
  whole(i, two, nn, vs, bs, v, ws, ds, sa, vw, pb, n, y, top, ms, q, s, r, e, w, m, shown, notes, ss, w0, N.All.tasks(a), ts0, xs, tn, p0, k0, c0, S.Nats.has(S.Tasks.lanes(N.All.tasks(a)), 1n+i), fx, wp, (fi, (re, (td, od))),
    Sn.now.of(pb, n, y, top, two, ms, q, s, r, e, w, i, N.All.tasks(a), S.Said.ids(N.All.said(a)), m, shown, notes, ss, ds, p0, k0, c0, Rd2.lane.at(63n, i, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, N.Prog{pb, n, y, top, two, ms}, e, 1n+i, N.All.tasks(a), S.Said.ids(N.All.said(a)), S.Cells{m, shown, notes, ss}, ds, p0, k0, c0, la, hl)),
    ep, eb, nx, br, sx, g, dn, bn, rp, va, fr, place)
