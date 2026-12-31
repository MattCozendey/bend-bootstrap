# A lane that gets an offer: the whole pass, from the state and what the lane has
# ===============================================================================
#
# All that ./lanes_enter_all.bend asks, from the parts of the state (./lanes_now.bend) and of Decides (./lanes_lane.bend), taken apart. bs, v: the buffers when the lane decides and what it sees of them; ds: those after Kept.code, of which the state speaks.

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

def Xs() -> Data:
  List<&2, U32>

def Len(+xs: Xs()) -> Nat:
  List.length(&2, U32, xs)

# The cells
# ---------

def sized(+two: Nat, +v: Mm.Buffers, +bs: Mm.Buffers, +l: Nat, sm: Sw.Small(two), vw: S.View.of(bs, l, two, v)) -> Eb0.Sized(v, two):
  (_, f) = sm
  (_, (z, _)) = vw
  (f, z)

def ctx(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +n: Lr.Nums, +ms: Lw.Marks(), +y: Rt.Layout, +top: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +e: U32, +qq: Nat, +lq: Dp.Small(qq), +pg: Wa.Pages(bs, qq), +nm: {n == Lw.Marked(n, ms) : Lr.Nums}, +ey: {y == Tune.layout() : Rt.Layout}, +tp: Ej.Top(two, top),
  +fi: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +re: N.Cells.real(y, ds, S.Cells{m, shown, notes, ss}), +td: Se.Cells.told(n, ms, ds, S.Cells{m, shown, notes, ss}), +od: N.Spaces.order(ss, y), +ep: S.Link.is(v, two, G.At.epoch(), e)) -> Ec2.Ctx(i, n, ms, two, top, qq, v, bs, m, shown, notes, ss, e):
  +sm = {K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), Kb.view.of(1n+i, two, nn, vs, bs, v, ws, ds, sa)) : Sw.Small(two)}
  +z = U32.mul(U32.from_nat(qq), 16384)
  +pd = {Se.size.moved(bs, ds, z, Lk.sym(ds, bs, 1, Lk.kept(1n+i, two, nn, vs, bs, v, ws, ds, sa)), pg) : Wa.Pages(ds, qq)}
  +pv = {K.p2.fst(Wa.Pages(v, qq), Sc.Buffer.same(bs, v, 1), Es3.pages.move(bs, 1n+i, two, v, qq, pg, vw)) : Wa.Pages(v, qq)}
  +st = {(%ey : Dp.Stands(_, m, shown, notes, ss, qq); Dp.stands(y, m, shown, notes, ss, ds, qq, lq, pd, fi, re, od)) : Dp.Stands(Tune.layout(), m, shown, notes, ss, qq)}
  ((sm, vw), ((Dp.small.fits(qq, lq), pv), ((nm, st), (Se.spots.same(Es3.Told(shown, notes), n, ms, m, ds, v, Lk.memory(1n+i, two, nn, vs, bs, v, ws, ds, sa, vw), td), (tp, (sized(two, v, bs, 1n+i, sm, vw), ep))))))

# The boards
# ----------

def few.of(+w: Nat, +w0: Nat, +k: Nat, +e: {k == Nat.min(w, w0) : Nat}, +h: Gc.Le(w, 64n)) -> Gc.Le(k, 64n):
  %Equal.sym(Nat, k, Nat.min(w, w0), e) : Gc.Le(_, 64n)
  K.le.trans(Nat.min(w, w0), w, 64n, Mx.min.l(w, w0), h)

def Dealt(+t: N.Turn, +l: Nat, +cs: S.Cells, +ds: Mm.Buffers, +two: Nat, +b: Bool, +e: U32, +ts: List<&2, S.Task>, +xs: Xs()) -> Data:
  Gc.And(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(t, l, cs, ds, xs, ts, l))

def less(l: Nat, w: Nat, h: Gc.Le(1n+l, w)) -> Gc.Le(1n, Nat.sub(w, l)):
  match l w:
    case +j 0n:
      K.ff(Gc.Le(1n, Nat.sub(0n, j)), h)
    case 0n 1n+(+p):
      K.le.of_zero(p)
    case 1n+j 1n+p:
      less(j, p, h)

# the state deals by the boards that the lane has read
def dealt(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +w0: Nat, +cs: S.Cells, +ts: List<&2, S.Task>, +xs: Xs(), +hw: Gc.Le(w, 64n), +lw: Gc.Le(2n+i, w), +nx: {Len(xs) == Nat.min(w, w0) : Nat},
  +sx: Bt.Shown(xs, 0n, bs, two, U32.is_eq(N.Other(r), 1), e), h: N.Deal.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, ts, cs, ds)) -> Dealt(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, cs, ds, two, U32.is_eq(N.Other(r), 1), e, ts, xs):
  match h:
    case Tuple{+ys, Tuple{+sy, Tuple{+ny, +tk}}}:
      +eq = {Dl.read(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, U32.is_eq(N.Other(r), 1), e, xs, ys, Equal.trans(Nat, Len(xs), Nat.min(w, w0), Len(ys), nx, Equal.sym(Nat, Len(ys), Nat.min(w, w0), ny)), few.of(w, w0, Len(ys), ny, hw), sx, sy) : {xs == ys : Xs()}}
      %Equal.sym(Xs(), xs, ys, eq) : Dealt(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, cs, ds, two, U32.is_eq(N.Other(r), 1), e, ts, _)
      (sy, Dl.head(Nat.sub(w, 1n+i), 1n+i, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, cs, ds, ys, ts, less(1n+i, w, lw), tk))

def gives.of(+xs: Xs(), +l: Nat, +g: {X.Goes(xs, l, 0) == True{} : Bool}) -> Dl.Gives(xs, l):
  +z = {K.and.r(U32.is_ne(U32.or(Gr.U(l), 0), 0), As.Free(Gr.Nth(l, xs)) && Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)), g) : {As.Free(Gr.Nth(l, xs)) && Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)) == True{} : Bool}}
  (K.and.l(As.Free(Gr.Nth(l, xs)), Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)), z), K.and.r(As.Free(Gr.Nth(l, xs)), Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)), z))

def Own(+i: Nat, +two: Nat, +e: U32, +b: Bool, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, w => Al.Boards(i, two, e, b, w, xs, vs, bs))

def boards.put(+i: Nat, +two: Nat, +e: U32, +b: Bool, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +len: Gc.Le(Len(xs), 64n), +l64: Gc.Le(2n+i, 64n), a: Rd2.At(Gr.Nth(1n+i, xs), bs, two, b, e, 1n+i), f: Bd.Few(Gr.Nth(1n+i, xs)), +br: Bt.Board.read(vs, xs), +sx: Bt.Shown(xs, 0n, bs, two, b, e), +g: {X.Goes(xs, 1n+i, 0) == True{} : Bool}) -> Own(i, two, e, b, xs, vs, bs):
  match a f:
    case Tuple{+w, Tuple{+sl, _}} Tuple{+o4, +no}:
      (w, ((len, (K.le.lt(1n+i, 64n, l64), o4)), (no, (br, (sx, (sl, g))))))

# LEMMA. ts0: the tasks when the boards were written
def boards(+i: Nat, +two: Nat, +sm: Sw.Small(two), +ds: Mm.Buffers, +r: U32, +e: U32, +w: Nat, +w0: Nat, +ts0: List<&2, S.Task>, +xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +b: Bool, +eb: {Me.Bit(b) == N.Other(r) : U32}, +nx: {Len(xs) == Nat.min(w, w0) : Nat}, +hw: Gc.Le(w, 64n), +l64: Gc.Le(2n+i, 64n), +br: Bt.Board.read(vs, xs), +sx: Bt.Shown(xs, 0n, bs, two, b, e), +sd: Bt.Shown(xs, 0n, ds, two, b, e),
  +g: {X.Goes(xs, 1n+i, 0) == True{} : Bool}, +bn: N.Boards.now(w0, ds, two, N.Other(r), e, ts0)) -> Own(i, two, e, b, xs, vs, bs):
  +fr = {K.p2.fst({As.Free(Gr.Nth(1n+i, xs)) == True{} : Bool}, {Nat.is_lt(As.Frees(As.First(1n+i, xs)), As.Opens(xs)) == True{} : Bool}, gives.of(xs, 1n+i, g)) : {As.Free(Gr.Nth(1n+i, xs)) == True{} : Bool}}
  +in = {K.le.trans(2n+i, Len(xs), w0, Rd2.nth.in(1n+i, xs, fr), (%Equal.sym(Nat, Len(xs), Nat.min(w, w0), nx) : Gc.Le(_, w0); Mx.min.r(w, w0))) : Gc.Le(2n+i, w0)}
  boards.put(i, two, e, b, xs, vs, bs, few.of(w, w0, Len(xs), nx, hw), l64, (%K.add.zero(1n+i) : Rd2.At(Gr.Nth(1n+i, xs), bs, two, b, e, _); Rd2.shown.at(xs, 0n, 1n+i, bs, two, b, e, sx, fr)),
    Dl.few(two, sm, ds, b, e, 1n+i, ts0, xs, fr, sd, (%Equal.sym(U32, Me.Bit(b), N.Other(r), eb) : N.Board.now(ds, two, _, e, ts0, 1n+i); Bd.at(w0, 1n+i, ds, two, N.Other(r), e, ts0, bn, in))), br, sx, g)

# The variables
# -------------

# what the lane has in its variables, by the parts of Decides
def Vars(+i: Nat, +two: Nat, +b: Bool, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Gc.And({List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}, Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Bt.Vars.has(vs, Ma.Run(), 1)), Gc.And(Gc.And(Ag2.Still(La.Fixed.code(), Gr.U(1n+i), vs, bs), Ag2.Still(G.Group.slice(La.Words.code(1n+i)), Gr.U(1n+i), vs, bs)), Gc.And(Bt.Vars.has(vs, G.Bank(), Me.Bit(b)), Le.Has.all(Ev.Zeros(), vs)))))

def room.of(+vs: Xs(), +h: {List.length(&2, U32, vs) == Nat.add(U32.to_nat(G.Vars()), 2n) : Nat}) -> Le.Room(vs):
  Le2.room(vs, (%Equal.sym(Nat, List.length(&2, U32, vs), Nat.add(U32.to_nat(G.Vars()), 2n), h) : {Nat.is_le(U32.to_nat(G.Vars()), _) == True{} : Bool}; {==}))

def vars(+i: Nat, +two: Nat, +sm: Sw.Small(two), +b: Bool, +e: U32, +tn: U32, +pw: U32, +fr: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +vw: S.View.of(bs, 1n+i, two, v), +hl: Gc.Le(2n+i, 64n), +c2: {Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, +c4: {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}, +ep: S.Link.is(v, two, G.At.epoch(), e),
  +hp: S.Link.is(bs, two, U32.add(G.At.pieces(), Me.Bit(b)), pw), +hf: S.Link.is(bs, two, U32.add(G.At.free.said(), Me.Bit(b)), fr), +fc: Bt.Vars.has(vs, G.Fc(), 0), h: Vars(i, two, b, vs, bs)) -> Al.Vars(i, two, e, b, pw, T.D(vs, G.Ent()), T.D(vs, G.Ready()), fr, vs, bs):
  (+le, ((+hs, +rn), ((+fx, +wd), (+bk, +zs)))) = h
  +r = {room.of(vs, le) : Le.Room(vs)}
  ((le, r), ((hs, rn), (Ev.lists(i, two, tn, b, pw, vs, bs, sm, K.le.trans(1n+i, 64n, 448n, K.le.trans(1n+i, 2n+i, 64n, K.le.right(1n, 1n+i), hl), {==}), r, c2, c4, hp, fx, wd, bk, zs, fc), (Sw.link.slot(bs, 1n+i, two, v, 47n, e, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), vw, ep),
    (Lk.said(bs, two, G.At.pieces(), b, pw, hp), Lk.said(bs, two, G.At.free.said(), b, fr, hf))))))

# The pass
# --------

# what is known of the machine and of the program
def Fixed(+i: Nat, +two: Nat, +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +w: Nat, +tn: U32, +bs: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Kb.Fits(two), Gc.And(Gc.Le(w, 64n), Gc.Le(2n+i, w))), Gc.And(Gc.And({Me.Read(bs, 0, 2) == Some{tn} : Maybe<&2, U32>}, {Me.Read(bs, 3, 4) == Some{Gr.U(two)} : Maybe<&2, U32>}), Gc.And({n == Lw.Marked(n, ms) : Lr.Nums}, Gc.And({y == Tune.layout() : Rt.Layout}, Ej.Top(two, top)))))

# what the state says of the cells
def Held(+n: Lr.Nums, +ms: Lw.Marks(), +y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ds: Mm.Buffers) -> Data:
  Gc.And(S.Cells.fine(y, S.Cells{m, shown, notes, ss}), Gc.And(N.Cells.real(y, ds, S.Cells{m, shown, notes, ss}), Gc.And(Se.Cells.told(n, ms, ds, S.Cells{m, shown, notes, ss}), N.Spaces.order(ss, y))))

def last(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +w0: Nat, +ts: List<&2, S.Task>, +xs: Xs(), +qq: Nat, +tn: U32, +p0: U32, +c0: U32, +fx: Fixed(i, two, n, y, top, ms, w, tn, bs), +cx: Ec2.Ctx(i, n, ms, two, top, qq, v, bs, m, shown, notes, ss, e), +ep: S.Link.is(v, two, G.At.epoch(), e), +nx: {Len(xs) == Nat.min(w, w0) : Nat}, +dl: Dealt(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, two, U32.is_eq(N.Other(r), 1), e, ts, xs), +g: {X.Goes(xs, 1n+i, 0) == True{} : Bool}, +fc: Bt.Vars.has(vs, G.Fc(), 0), +va: Vars(i, two, U32.is_eq(N.Other(r), 1), vs, bs),
  ce: Tl.Cells(i, n, two, bs, v, notes, ss, e, Me.Bit(U32.is_eq(N.Other(r), 1)), p0, c0), fr: Gv.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(U32.is_eq(N.Other(r), 1)))), bo: Own(i, two, e, U32.is_eq(N.Other(r), 1), xs, vs, bs),
  place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Eta.Goal(i, vs, bs):
  ((+f, (+hw, +lw)), ((+c2, +c4), _)) = fx
  (+p, (+k, (+c, (+hp, +cel)))) = ce
  (+fv, +hf) = fr
  (+bw, +bds) = bo
  +b = U32.is_eq(N.Other(r), 1)
  +hl = {K.le.trans(2n+i, w, 64n, lw, hw) : Gc.Le(2n+i, 64n)}
  +sm = {K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), Kb.view.of(1n+i, two, nn, vs, bs, v, ws, ds, sa)) : Sw.Small(two)}
  Al.run(i, n, ms, two, top, qq, v, bs, m, shown, notes, ss, e, p, k, c, p0, c0, b, T.D(vs, G.Ent()), T.D(vs, G.Ready()), fv, bw, xs, vs, cx, cel, vars(i, two, sm, b, e, tn, En.Word.of(p, k, c), fv, vs, bs, v, vw, hl, c2, c4, ep, hp, hf, fc, va), bds,
    +j => +h => +tk => Dl.job(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, f, hl, m, shown, notes, ss, ts, xs, few.of(w, w0, Len(xs), nx, hw), K.p2.fst(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl), gives.of(xs, 1n+i, g), K.p2.snd(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl), j, h, tk, place))

# the link 44 of the lane is 0 in the state
def fc.of(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +n: Lr.Nums, +y: Rt.Layout, +b: U32, +e: U32, +cs: S.Cells, h: N.Lane.waits(n, y, two, b, e, 1n+i, cs, ds), +r: Le.Room(vs)) -> Bt.Vars.has(vs, G.Fc(), 0):
  match h:
    case Tuple{Tuple{+u, Tuple{+vu, Tuple{_, Tuple{+l44, _}}}}, _}:
      Ev.fc(1n+i, two, nn, vs, bs, v, ws, ds, u, r, sa, vu, l44)

def now.of(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +ts: List<&2, S.Task>, +said: List<&2, Nat>, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ds: Mm.Buffers, +p0: U32, +k0: U32, +c0: U32, h: Rd2.One(i, N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, N.Prog{pb, n, y, top, two, ms}, e, 1n+i, ts, said, S.Cells{m, shown, notes, ss}, ds, p0, k0, c0)) ->
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(ds, 1n+i, two, u), Tl.Now(N.Prog{pb, n, y, top, two, ms}, e, i, m, shown, notes, ss, ds, u, p0, k0, c0, S.Nats.has(S.Tasks.lanes(ts), 1n+i)))):
  match h:
    case Tuple{+u, Tuple{Tuple{+vu, _}, Inl{Tuple{_, +a}}}}:
      (u, (vu, Inl{a}))
    case Tuple{+u, Tuple{Tuple{+vu, _}, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, +a}}}}}}}:
      (u, (vu, Inr{a}))

def Seen(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +e: U32, +i: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ds: Mm.Buffers, +p0: U32, +k0: U32, +c0: U32, +busy: Bool) -> Data:
  Hp.Ex(Mm.Buffers, u => Gc.And(S.View.of(ds, 1n+i, two, u), Tl.Now(N.Prog{pb, n, y, top, two, ms}, e, i, m, shown, notes, ss, ds, u, p0, k0, c0, busy)))

# LEMMA: the whole pass. ts0: the tasks when the boards were written; p0, k0, c0: the pieces of now
def whole(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +vw: S.View.of(bs, 1n+i, two, v), +pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +w0: Nat, +ts: List<&2, S.Task>, +ts0: List<&2, S.Task>, +xs: Xs(), +tn: U32, +p0: U32, +k0: U32, +c0: U32, +busy: Bool, +fx: Fixed(i, two, n, y, top, ms, w, tn, bs), wp: Hp.Ex(Nat, qq => Gc.And(Dp.Small(qq), Wa.Pages(bs, qq))), +he: Held(n, ms, y, m, shown, notes, ss, ds), sn: Seen(pb, n, y, top, two, ms, e, i, m, shown, notes, ss, ds, p0, k0, c0, busy),
  +ep: S.Link.is(v, two, G.At.epoch(), e), +eb: {Me.Bit(U32.is_eq(N.Other(r), 1)) == N.Other(r) : U32}, +nx: {Len(xs) == Nat.min(w, w0) : Nat}, +br: Bt.Board.read(vs, xs), +sx: Bt.Shown(xs, 0n, bs, two, U32.is_eq(N.Other(r), 1), e), +g: {X.Goes(xs, 1n+i, 0) == True{} : Bool}, +dn: N.Deal.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, w0, ts, S.Cells{m, shown, notes, ss}, ds), +bn: N.Boards.now(w0, ds, two, N.Other(r), e, ts0), +rp: N.Read.pieces(ds, two, N.Other(r), p0, k0, c0, S.Cells{m, shown, notes, ss}),
  +va: Vars(i, two, U32.is_eq(N.Other(r), 1), vs, bs), fr: Gv.Known(two, bs, U32.add(G.At.free.said(), Me.Bit(U32.is_eq(N.Other(r), 1)))), place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Dl.Placed(n, o)) -> Eta.Goal(i, vs, bs):
  ((+f, (+hw, +lw)), (_, (+nm, (+ey, +tp)))) = fx
  (+qq, (+lq, +pg)) = wp
  (+fi, (+re, (+td, +od))) = he
  (+u, (+vu, +nw)) = sn
  (+le, _) = va
  +b = U32.is_eq(N.Other(r), 1)
  +hl = {K.le.trans(2n+i, w, 64n, lw, hw) : Gc.Le(2n+i, 64n)}
  +sm = {K.p2.fst(Sw.Small(two), S.View.of(bs, 1n+i, two, v), Kb.view.of(1n+i, two, nn, vs, bs, v, ws, ds, sa)) : Sw.Small(two)}
  +dl = {dealt(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, pb, n, y, top, ms, q, s, r, e, w, w0, S.Cells{m, shown, notes, ss}, ts, xs, hw, lw, nx, sx, dn) : Dealt(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, two, b, e, ts, xs)}
  +sd = K.p2.fst(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl)
  +wa = {Dl.waits(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, 1n+i, S.Cells{m, shown, notes, ss}, ds, ts, xs, gives.of(xs, 1n+i, g), K.p2.snd(Bt.Shown(xs, 0n, ds, two, b, e), N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), dl)) : N.Lane.waits(n, y, two, N.Other(r), e, 1n+i, S.Cells{m, shown, notes, ss}, ds)}
  last(i, two, nn, vs, bs, v, ws, ds, sa, vw, pb, n, y, top, ms, q, s, r, e, w, m, shown, notes, ss, w0, ts, xs, qq, tn, p0, c0, fx, ctx(i, two, nn, vs, bs, v, ws, ds, sa, vw, n, ms, y, top, m, shown, notes, ss, e, qq, lq, pg, nm, ey, tp, fi, re, td, od, ep), ep, nx, dl, g, fc.of(i, two, nn, vs, bs, v, ws, ds, sa, n, y, N.Other(r), e, S.Cells{m, shown, notes, ss}, wa, room.of(vs, le)), va,
    Tl.cells(i, two, nn, vs, bs, v, ws, ds, sa, vw, b, f, hl, e, m, shown, notes, ss, u, vu, pb, n, y, top, ms, p0, k0, c0, busy, ey, nw, (%Equal.sym(U32, Me.Bit(b), N.Other(r), eb) : N.Read.pieces(ds, two, _, p0, k0, c0, S.Cells{m, shown, notes, ss}); rp), (%Equal.sym(U32, Me.Bit(b), N.Other(r), eb) : N.Lane.waits(n, y, two, _, e, 1n+i, S.Cells{m, shown, notes, ss}, ds); wa)),
    fr, boards(i, two, sm, ds, r, e, w, w0, ts0, xs, vs, bs, b, eb, nx, hw, hl, br, sx, sd, g, bn), place)
