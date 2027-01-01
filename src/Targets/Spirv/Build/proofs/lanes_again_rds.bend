# The cut results are right for each task that the lane leaves
# ============================================================
#
# As ./lanes_waits_rds.bend, for a lane that works again: nothing is asked of the record that it waits for. Cut is the word that La.Left.code of ./lanes_lane.bend saves. LEMMA rds.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Compiler/Native/calls.bend as Nc
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_counted_proof.bend as Cp
import ./lanes_heard.bend as He
import ./lanes_left_found.bend as Lf
import ./lanes_left_records.bend as Rc
import ./lanes_left_state.bend as Lt
import ./lanes_left_which.bend as Lh
import ./lanes_lists.bend as Ls
import ./lanes_make_numbers.bend as Mn
import ./lanes_marks_shown.bend as Mk
import ./lanes_now.bend as N
import ./lanes_ready_moved.bend as Mv
import ./lanes_rest.bend as Re
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S
import ./lanes_table.bend as Tb
import ./lanes_takes_on.bend as Tk
import ./lanes_waits_ready.bend as Wr
import ../../Machine/proofs/top_text.bend as To
import ./lanes_again_word.bend as Aw
import ./lanes_waits_rds.bend as Rd

# The word of one task
# --------------------

# what the lane found. v: its slice, id: the offer
def Found(+two: Nat, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Data:
  Gc.And(Gc.And(Sw.Small(two), S.View.of(bs, l, two, v)), Gc.And(Rd.Place(bs, two, l, j, id), Gc.And(Mn.Near(id), Wr.Tolds(v, two, bs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7))))

def Cut(+two: Nat, +j: Nat, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> U32:
  U32.and(U32.and(Rd.Results(two, j, v, v0, v1, v2, v3, v4, v5, v6, v7), To.Mask(1n+j)), To.Mask(j))

# m: the number of the entries of the task, and its own work
def word(+two: Nat, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +es: Rd.Es(), +d: Nat, +vs: Rd.Ids(), +rs: U32, +g: Rd.Place(bs, two, l, 1n+He.Len(es), d), +ho: Bt.Slot.is(bs, two, l, 65n, 3), +hs: Mk.Held(es, 1n, bs, two, l), +kn: Sn.Knowns(es, bs, vs), +lk: Bt.Slot.is(bs, two, l, 103n, rs), +rn: N.Ready.now(rs, 1n, es, vs), h: Found(two, l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7)) -> N.Ready.now(Cut(two, j, v, v0, v1, v2, v3, v4, v5, v6, v7), 1n, es, vs):
  match g h:
    case Tuple{+g0, Tuple{+g1, +g2}} Tuple{Tuple{+sm, +vw}, Tuple{+p, Tuple{+ni, +t}}}:
      +m = {1n+He.Len(es) : Nat}
      +q = {Rd.same(bs, two, l, j, id, m, d, p, (g0, (g1, g2))) : Gc.And({j == m : Nat}, {S.Bytes(id) == S.Bytes(d) : U32})}
      +ej = K.p2.fst({j == m : Nat}, {S.Bytes(id) == S.Bytes(d) : U32}, q)
      +ei = K.p2.snd({j == m : Nat}, {S.Bytes(id) == S.Bytes(d) : U32}, q)
      +er = {Wr.one(bs, two, l, 103n, rs, Tk.Val(v, two, G.At.ready()), lk, Wr.slot(bs, two, l, v, 103n, {==}, sm, vw)) : {rs == Tk.Val(v, two, G.At.ready()) : U32}}
      %Equal.sym(Nat, j, m, ej) : N.Ready.now(Cut(two, _, v, v0, v1, v2, v3, v4, v5, v6, v7), 1n, es, vs)
      +em = {Equal.trans(Nat, Nat.add(He.Len(es), 1n), 1n+Nat.add(He.Len(es), 0n), m, K.add.succ(He.Len(es), 0n), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(He.Len(es), 0n), He.Len(es), K.add.zero(He.Len(es)))) : {Nat.add(He.Len(es), 1n) == m : Nat}}
      Aw.now(es, m, To.Mask(1n+m), Rd.Results(two, m, v, v0, v1, v2, v3, v4, v5, v6, v7), vs, em, K.le.trans(m, 1n+m, 8n, K.le.succ(m, m, K.le.refl(m)), g2),
        Aw.low(es, m, bs, two, l, v, b, vs, Tk.Val(v, two, G.At.ready()), v0, v1, v2, v3, v4, v5, v6, v7, em, g2, sm, vw, ho, hs, kn, (%ej : Wr.Tolds(v, two, bs, b, Gr.U(1n+_), v0, v1, v2, v3, v4, v5, v6, v7); t), (%er : N.Ready.now(_, 1n, es, vs); rn)))

def leaves(+g: N.Prog, +b1: Bool, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, own: Maybe<&2, S.Own>, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +d: Nat, +o: S.Offer, +r: Nc.Beside, +fs: S.Frames(), +es: Rd.Es(),
  +st: Rd.State(a, g, cs, bs), +fo: Found(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), +i: N.Task.in(N.All.tasks(a), S.Task{own, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es}), h: N.Task.leaves(g, Me.Bit(b1), e, S.Said.ids(N.All.said(a)), cs, bs, S.Task{own, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es})) ->
    N.Ready.now(Cut(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Own.count(own), es, S.Said.ids(N.All.said(a))):
  match own st fo i h:
    case None{} _ _ _ Tuple{_, Tuple{_, Tuple{+u, Tuple{_, Tuple{_, Tuple{Tuple{+la, _}, _}}}}}}:
      Empty.absurd(N.Ready.now(Cut(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), 0n, es, S.Said.ids(N.All.said(a))), Lt.no.own(cs, u, Me.Bit(b1), l, d, o, r, fs, es, la))
    case Some{S.Own{+i1, +o1, +f1}} Tuple{+nt, +qu} Tuple{Tuple{+sm, +vw}, +fr} +i Tuple{Tuple{+re, +ne}, Tuple{+rr, Tuple{+u, Tuple{+uw, Tuple{Tuple{_, Tuple{+rs, Tuple{+lk, +rn}}}, Tuple{_, Tuple{+s, Tuple{_, +ll}}}}}}}}:
      +two = {N.Prog.two(g) : Nat}
      +w = {S.Own{i1, o1, f1} : S.Own}
      +pa = {Rd.places(bs, two, l, u, w, es, d, sm, uw, Lt.lane(g, l, w, es, r, fs, d, cs, s, u, ll)) : Rd.Places(bs, two, l, es, d)}
      word(two, l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7, es, d, S.Said.ids(N.All.said(a)), rs,
        K.p2.fst(Rd.Place(bs, two, l, 1n+He.Len(es), d), Gc.And(Bt.Slot.is(bs, two, l, 65n, 3), Mk.Held(es, 1n, bs, two, l)), pa), Rd.own.phase(bs, two, l, es, d, pa), Rd.held(bs, two, l, es, d, pa),
        Sn.knowns(es, a, cs, N.Prog.layout(g), bs, S.Said.ids(N.All.said(a)), nt, qu, Rd.wants(N.All.tasks(a), Some{w}, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es, i)),
        Mk.link.of(bs, l, two, u, 103n, G.At.ready(), rs, sm, uw, {==}, lk), rn, ((sm, vw), fr))

def one(+g: N.Prog, +e: U32, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +t: S.Task, +st: Rd.State(a, g, cs, bs), +fo: Found(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), +i: N.Task.in(N.All.tasks(a), t), h: Lh.Leaving(t, g, e, S.Said.ids(N.All.said(a)), cs, bs, l)) -> Mv.Rd(t, Cut(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a))):
  match h:
    case Tuple{+b1, Tuple{+own, Tuple{+d, Tuple{+o, Tuple{+r, Tuple{+fs, Tuple{+es, Tuple{+ez, +x}}}}}}}}:
      +z = {S.Task{own, S.Hand.leaves{l}, S.Point.waits{d, o, r, fs}, es} : S.Task}
      %Equal.sym(S.Task, t, z, ez) : Mv.Rd(_, Cut(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a)))
      leaves(g, b1, e, a, cs, bs, own, l, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, d, o, r, fs, es, st, fo, (%ez : N.Task.in(N.All.tasks(a), _); i), x)

# Each task
# ---------

def small(+two: Nat, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +bs: Mm.Buffers, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, h: Found(two, l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7)) -> Sw.Small(two):
  ((a, _), _) = h
  a

def at(z: Bool, +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +l: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +t: S.Task, +sa: Lh.Says(bs, N.Prog.two(g), l), +st: Rd.State(a, g, cs, bs), +fo: Found(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), +i: N.Task.in(N.All.tasks(a), t),
  +ez: {S.Nats.has(S.Tasks.lanes([t]), l) == z : Bool}, h: N.Task.now.far(ix, N.Turn{g, q, s, Me.Bit(c), e, w}, n, S.Said.ids(N.All.said(a)), cs, bs, t)) -> Gc.Alt({S.Nats.has(S.Tasks.lanes([t]), l) == False{} : Bool}, Mv.Rd(t, Cut(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a)))):
  match z:
    case False{}:
      Inl{ez}
    case True{}:
      Inr{one(g, e, a, cs, bs, l, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, t, st, fo, i, Lh.task(ix, g, q, s, c, e, w, n, S.Said.ids(N.All.said(a)), cs, bs, l, small(N.Prog.two(g), l, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7, fo), sa, t, ez, h))}

# LEMMA. 1 + k: the lane
def rds(ts: Re.Tasks(), +ix: Maybe<&2, N.Far>, +g: N.Prog, +q: Ss.Fix, +s: Fl.Step, +c: Bool, +e: U32, +w: Nat, +n: Nat, +a: S.All, +cs: S.Cells, +bs: Mm.Buffers, +k: Nat, +j: Nat, +id: Nat, +b: Bool, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +sa: Lh.Says(bs, N.Prog.two(g), 1n+k), +st: Rd.State(a, g, cs, bs), +fo: Found(N.Prog.two(g), 1n+k, j, id, b, bs, v, v0, v1, v2, v3, v4, v5, v6, v7), i: Rd.All.in(ts, N.All.tasks(a)),
  h: N.Tasks.now.far(ix, ts, N.Turn{g, q, s, Me.Bit(c), e, w}, n, S.Said.ids(N.All.said(a)), cs, bs)) -> Mv.Rds(ts, 1n+k, Cut(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a))):
  match ts i h:
    case Nil{} _ _:
      Unit{}
    case Con{S.Task{+own, +hd, +p, +es}, +rest} Tuple{+i1, i2} Tuple{x, more}:
      +t = {S.Task{own, hd, p, es} : S.Task}
      (Rd.hand(hd, own, p, es, k, Cut(N.Prog.two(g), j, v, v0, v1, v2, v3, v4, v5, v6, v7), S.Said.ids(N.All.said(a)), at(S.Nats.has(S.Tasks.lanes([t]), 1n+k), ix, g, q, s, c, e, w, n, a, cs, bs, 1n+k, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, t, sa, st, fo, i1, {==}, x)), rds(rest, ix, g, q, s, c, e, w, n, a, cs, bs, k, j, id, b, v, v0, v1, v2, v3, v4, v5, v6, v7, sa, st, fo, i2, more))
