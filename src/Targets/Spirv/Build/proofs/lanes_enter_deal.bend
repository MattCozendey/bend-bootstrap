# A lane that gets an offer: the boards and the task, from the state
# ==================================================================
#
# The boards that the lane has read are those of the state after Kept.code (Deal.now of ./lanes_now.bend), so its offer is the one of its task (./lanes_enter_offer.bend). Its own board says that it is free, and then it has no offers.
# bs: the buffers when it decides, ds: after Kept.code. b: the bank that it reads.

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

def Xs() -> Data:
  List<&2, U32>

def Len(+xs: Xs()) -> Nat:
  List.length(&2, U32, xs)

# The words of the boards
# -----------------------

def place.free(b: Bool, k: Nat, h: Gc.Le(1n+k, 8n)) -> Kb.Free(Gr.U(Bt.Place(b, 1n+k))):
  match b k:
    case True{} 0n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 1n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 2n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 3n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 4n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 5n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 6n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 7n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case True{} 8n+(+j):
      K.ff(Kb.Free(Gr.U(Bt.Place(True{}, 9n+j))), h)
    case False{} 0n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 1n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 2n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 3n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 4n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 5n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 6n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 7n:
      ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
    case False{} 8n+(+j):
      K.ff(Kb.Free(Gr.U(Bt.Place(False{}, 9n+j))), h)

def zero.free(b: Bool) -> K.P2(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n)))):
  match b:
    case True{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))
    case False{}:
      ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))))

# the boards after Kept.code are those before it
def back(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +b: Bool, +e: U32, xs: Xs(), +l: Nat, +le: Gc.Le(Nat.add(Len(xs), l), 64n), h: Bt.Shown(xs, l, ds, two, b, e)) -> Bt.Shown(xs, l, bs, two, b, e):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{Tuple{+w, Tuple{+sl, ex}}, more}:
      +z = {zero.free(b) : K.P2(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))))}
      +hj = {K.le.trans(1n+l, 1n+Nat.add(Len(rest), l), 64n, K.le.right(Len(rest), l), le) : Gc.Le(1n+l, 64n)}
      ((w, (Kb.slot(1n+i, two, nn, vs, bs, v, ws, ds, l, Bt.Place(b, 0n), w, sa, f, hl, hj, K.p2.fst(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))), z), K.p2.snd(Gc.Le(1n+Bt.Place(b, 0n), 128n), Kb.Free(Gr.U(Bt.Place(b, 0n))), z), sl), ex)),
        back(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, b, e, rest, 1n+l, (%Equal.sym(Nat, Nat.add(Len(rest), 1n+l), 1n+Nat.add(Len(rest), l), K.add.succ(Len(rest), l)) : Gc.Le(_, 64n); le), more))

# LEMMA: what it read is what the state deals by
def read(+i: Nat, +two: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +b: Bool, +e: U32, +xs: Xs(), +ys: Xs(), +n: {Len(xs) == Len(ys) : Nat}, +le: Gc.Le(Len(ys), 64n), +sx: Bt.Shown(xs, 0n, bs, two, b, e), +sy: Bt.Shown(ys, 0n, ds, two, b, e)) -> {xs == ys : Xs()}:
  Eo.equal(xs, ys, bs, two, b, e, sx, back(i, two, nn, vs, bs, v, ws, ds, sa, f, hl, b, e, ys, 0n, (%Equal.sym(Nat, Nat.add(Len(ys), 0n), Len(ys), K.add.zero(Len(ys))) : Gc.Le(_, 64n); le), sy), n)

# Its own board
# -------------

def few.at(+two: Nat, +ds: Mm.Buffers, +b: Bool, +e: U32, +l: Nat, +ts: List<&2, S.Task>, +x: U32, a: Rd2.At(x, ds, two, b, e, l), h: Bd.Lane(l, e, ts, ds, two, b)) -> Bd.Few(x):
  match a h:
    case Tuple{+w, Tuple{+sl, +ex}} Tuple{+z, Tuple{Tuple{+w0, Tuple{+s0, +ez}}, +se}}:
      +ew = {Rd2.one(ds, two, l, Bt.Place(b, 0n), w0, w, s0, sl) : {w0 == w : U32}}
      +e1 = {Equal.trans(U32, z, Bt.Counted(w0, e), x, ez, Equal.trans(U32, Bt.Counted(w0, e), Bt.Counted(w, e), x, Equal.cong(U32, U32, q => Bt.Counted(q, e), w0, w, ew), Equal.sym(U32, x, Bt.Counted(w, e), ex))) : {z == x : U32}}
      %e1 : Bd.Few(_)
      Bd.few(z, e, ts, ds, two, l, b, se)

# LEMMA: at most 4 offers, and none when it is free. ts: the tasks when the boards were written
def few(+two: Nat, +sm: Sw.Small(two), +ds: Mm.Buffers, +b: Bool, +e: U32, +l: Nat, +ts: List<&2, S.Task>, +xs: Xs(), +fr: {As.Free(Gr.Nth(l, xs)) == True{} : Bool}, +sx: Bt.Shown(xs, 0n, ds, two, b, e), h: N.Board.now(ds, two, Me.Bit(b), e, ts, l)) -> Bd.Few(Gr.Nth(l, xs)):
  few.at(two, ds, b, e, l, ts, Gr.Nth(l, xs), (%K.add.zero(l) : Rd2.At(Gr.Nth(l, xs), ds, two, b, e, _); Rd2.shown.at(xs, 0n, l, ds, two, b, e, sx, fr)), Bd.lane(l, e, ts, ds, two, b, K.p2.fst(Sc.Yes(Nu.fits(Nm.n32(), Sl.Slice.size(two))), Sc.Yes(Nu.fits(Nm.n30(), Sl.Slice.size(two))), sm), h))

# The task
# --------

def head(k: Nat, +l: Nat, +t: N.Turn, +o: Nat, +cs: S.Cells, +ds: Mm.Buffers, +ys: Xs(), +ts: List<&2, S.Task>, h: Gc.Le(1n, k), a: N.Takers.now(k, l, t, o, cs, ds, ys, ts)) -> N.Taker.now(t, o, cs, ds, ys, ts, l):
  match k a:
    case 0n _:
      K.ff(N.Taker.now(t, o, cs, ds, ys, ts, l), h)
    case 1n+_ Tuple{x, _}:
      x

def Waits(t: N.Turn, +l: Nat, +cs: S.Cells, +ds: Mm.Buffers) -> Data:
  Eo.Waits(t, l, cs, ds)

def waits.due(t: N.Turn, u: S.Task, +o: Nat, +l: Nat, +cs: S.Cells, +ds: Mm.Buffers, +la: {S.Tasks.lanes([u]) == [l] : List<&2, Nat>}, d: N.Task.due(t, o, cs, ds, u)) -> Waits(t, l, cs, ds):
  match t u d:
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{+id, +f, +fs}}, S.Hand.runs{+m}, +p, +es} Tuple{Tuple{_, +wa}, _}:
      %Eo.head.eq(m, l, la) : N.Lane.waits(N.Prog.nums(g), N.Prog.layout(g), N.Prog.two(g), N.Other(r), e, _, cs, ds)
      wa
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{None{}, _, _, _} z:
      Empty.absurd(Waits(N.Turn{g, q, s, r, e, w}, l, cs, ds), z)
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{_, _, _}}, S.Hand.leaves{_}, _, _} z:
      Empty.absurd(Waits(N.Turn{g, q, s, r, e, w}, l, cs, ds), z)
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{_, _, _}}, S.Hand.left{}, _, _} z:
      Empty.absurd(Waits(N.Turn{g, q, s, r, e, w}, l, cs, ds), z)
    case N.Turn{+g, +q, +s, +r, +e, +w} S.Task{Some{S.Own{_, _, _}}, S.Hand.parks{}, _, _} z:
      Empty.absurd(Waits(N.Turn{g, q, s, r, e, w}, l, cs, ds), z)

# the boards give the lane l an offer
def Gives(+xs: Xs(), +l: Nat) -> Data:
  Gc.And({As.Free(Gr.Nth(l, xs)) == True{} : Bool}, {Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)) == True{} : Bool})

# LEMMA: it waits
def waits(+t: N.Turn, +o: Nat, +l: Nat, +cs: S.Cells, +ds: Mm.Buffers, +ts: List<&2, S.Task>, +xs: Xs(), +g: Gives(xs, l), d: N.Taker.now(t, o, cs, ds, xs, ts, l)) -> Waits(t, l, cs, ds):
  match d:
    case Inl{+e}:
      K.ff(Waits(t, l, cs, ds), Equal.trans(Bool, False{}, As.Free(Gr.Nth(l, xs)), True{}, Equal.sym(Bool, As.Free(Gr.Nth(l, xs)), False{}, e), K.p2.fst({As.Free(Gr.Nth(l, xs)) == True{} : Bool}, {Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)) == True{} : Bool}, g)))
    case Inr{Inl{+e}}:
      Empty.absurd(Waits(t, l, cs, ds), As.never(As.Frees(As.First(l, xs)), K.le.trans(1n+As.Frees(As.First(l, xs)), As.Opens(xs), As.Frees(As.First(l, xs)), K.lt.le(As.Frees(As.First(l, xs)), As.Opens(xs), K.p2.snd({As.Free(Gr.Nth(l, xs)) == True{} : Bool}, {Nat.is_lt(As.Frees(As.First(l, xs)), As.Opens(xs)) == True{} : Bool}, g)), e)))
    case Inr{Inr{Tuple{+u, Tuple{_, Tuple{+la, +du}}}}}:
      waits.due(t, u, o, l, cs, ds, la, du)

# where the function of the frame of an offer is
def Placed(+n: Lr.Nums, +f: S.Offer) -> Data:
  Hp.Ex(U32, at => Lr.Place.at(n, E.Offer.fn(f), at))

def job.put(+n: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +two: Nat, +bs: Mm.Buffers, +b: Bool, +j: Nat, +h: Nat, +id: Nat, +o: S.Offer, +fs: S.Frames(), +rc: S.Record.at(S.Cells{m, shown, notes, ss}, id, S.Offer.frame(o), fs), +sl: Bt.Slot.is(bs, two, j, Bt.Place(b, 1n+h), S.Bytes(id)), p: Placed(n, o)) -> Al.Job(n, m, shown, notes, ss, two, bs, b, j, h):
  (+at, +pl) = p
  (id, (o, (fs, (at, ((rc, pl), sl)))))

def job.of(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ts: List<&2, S.Task>, +xs: Xs(), +le: Gc.Le(Len(xs), 64n), +j: Nat, +h: Nat, +tk: As.Takes(xs, 1n+i, j, h),
  place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Placed(n, o), g: Eo.Got(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, ts, j, h)) -> Al.Job(n, m, shown, notes, ss, two, bs, U32.is_eq(N.Other(r), 1), j, h):
  match g:
    case Tuple{+id, Tuple{+o, Tuple{+fs, Tuple{_, Tuple{+in, Tuple{+rc, +sl}}}}}}:
      +b = U32.is_eq(N.Other(r), 1)
      +lt = Ss2.takes.last(xs, 1n+i, j, h, tk)
      job.put(n, m, shown, notes, ss, two, bs, b, j, h, id, o, fs, rc, Kb.slot(1n+i, two, nn, vs, bs, v, ws, ds, j, Bt.Place(b, 1n+h), S.Bytes(id), sa, f, hl, K.le.trans(1n+j, Len(xs), 64n, Ss2.shows.low(j, xs, h, lt), le), Ro2.offer(b, h, Gr.Nth(j, xs), lt), place.free(b, h, Ss2.few.word(Gr.Nth(j, xs), h, lt)), sl), place(id)(o)(fs)(in))

# LEMMA: with the offer h of the lane j it has its task
def job(+pb: S.Blocks(), +n: Lr.Nums, +y: Rt.Layout, +top: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +s: Fl.Step, +r: U32, +e: U32, +w: Nat, +i: Nat, +nn: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +ws: Xs(), +ds: Mm.Buffers, +sa: Kb.Saves(1n+i, two, nn, vs, bs, v, ws, ds), +f: Kb.Fits(two), +hl: Gc.Le(2n+i, 64n), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +ts: List<&2, S.Task>, +xs: Xs(), +le: Gc.Le(Len(xs), 64n), +sx: Bt.Shown(xs, 0n, ds, two, U32.is_eq(N.Other(r), 1), e), +g: Gives(xs, 1n+i), +d: N.Taker.now(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, S.Cells{m, shown, notes, ss}, ds, xs, ts, 1n+i), +j: Nat, +h: Nat, +tk: As.Takes(xs, 1n+i, j, h),
  place: @+id: Nat -> @+o: S.Offer -> @+fs: S.Frames() -> N.Task.in(ts, S.Task.new(id, o, fs, 1n+i)) -> Placed(n, o)) -> Al.Job(n, m, shown, notes, ss, two, bs, U32.is_eq(N.Other(r), 1), j, h):
  job.of(pb, n, y, top, two, ms, q, s, r, e, w, i, nn, vs, bs, v, ws, ds, sa, f, hl, m, shown, notes, ss, ts, xs, le, j, h, tk, place,
    Eo.taken(N.Turn{N.Prog{pb, n, y, top, two, ms}, q, s, r, e, w}, 1n+i, 1n+i, S.Cells{m, shown, notes, ss}, ds, ts, xs, j, h, sx, tk, K.p2.snd({As.Free(Gr.Nth(1n+i, xs)) == True{} : Bool}, {Nat.is_lt(As.Frees(As.First(1n+i, xs)), As.Opens(xs)) == True{} : Bool}, g), d))
