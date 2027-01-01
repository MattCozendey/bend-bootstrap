# A turn of the kind joins in the state
# =====================================
#
# The premises of LEMMA ran of ./lanes_puts_turn.bend, from what the state says of the lane, as ./lanes_calls_way.bend for the kind calls. LEMMA ran.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ./lanes_bulk.bend as Blk
import ./lanes_follow_front.bend as Ff
import ../../Machine/proofs/group_turn.bend as Gt
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_aims.bend as Ai
import ./lanes_behind_lane.bend as Ln
import ./lanes_behind_low.bend as Lo
import ./lanes_calls_late.bend as Cl
import ./lanes_calls_slot.bend as Cs
import ./lanes_calls_way.bend as Cw
import ./lanes_inside_law.bend as I
import ./lanes_jumps.bend as J
import ./lanes_lane.bend as L
import ./lanes_main.bend as M
import ./lanes_on_view.bend as V
import ./lanes_pops_turn.bend as Pt
import ./lanes_puts_quiet.bend as Pq
import ./lanes_puts_turn.bend as Pr
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_last.bend as Tl
import ./lanes_value_deed.bend as Vd

def Vs() -> Data:
  List<&2, U32>

def join.of(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +l: Tl.Long(Me.St{vs, bs}), +e: {L.Deed.of(n, Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}) -> S.Vars.has(vs, G.Join(), 0):
  %Lo.joins(n, Me.St{vs, bs}, l, e) : S.Vars.has(vs, G.Join(), _)
  T.held(vs, G.Join(), T.room(vs, l), {==})

def ran.on(+h: L.Here, +top: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, +la: S.Vars.has(vs, G.Late.var(), 0), +dq: {L.Deed.of(L.Here.n(h), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}, +ws: Vs(), +v2: Mm.Buffers, +d: S.Cpu, +start: U32, +size: Nat, +ec: {vs == Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)) : Vs()}, +f: Gt.Full(Blk.Of.machine(vs)), +l: Tl.Long(Me.St{vs, bs}), +se: V.Sees(vs, v, bs, start, size), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat},
  +cp: S.Vars.cpu(Blk.Of.machine(vs), d), +aim: Ai.Aims(top, d, v), +run: J.Runs(Ma.Turn(), Blk.Of.machine(vs), v, ws, v2), +sy: Ln.Steady(v2), hf: Hp.Ex(U32, a => Gc.And(S.Vars.has(Cw.After(vs, ws), Ma.Fp(), a), Cs.Framed(top, a))), wk: I.Works(h, Me.St{vs, bs})) -> Pr.Ran(two, top, vs, v, Cw.After(vs, ws), v2):
  match hf wk:
    case Tuple{+a, +fr} Tuple{+st, Tuple{_, Tuple{Tuple{Tuple{_, Tuple{_, Tuple{_, Tuple{+hw, _}}}}, Tuple{_, Tuple{_, Tuple{+fl, Tuple{_, Tuple{+ag, _}}}}}}, _}}}:
      +n = {L.Here.n(h) : U32}
      Pr.ran(n, two, top, d, vs, v, bs, start, size, Gr.U(M.Turn.w(L.Here.t(h))), Cw.After(vs, ws), v2, a, l, hw, fl, la, se, Vd.joins(n, Me.St{vs, bs}, l, dq), (%Equal.sym(Vs(), vs, Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)), ec) : La.Fits(_); Ff.fits(Blk.Of.machine(vs), Blk.Of.lane(vs), f)), sz, sm, e2, st, ag, join.of(n, vs, bs, l, dq),
        (%Equal.sym(Vs(), vs, Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)), ec) : S.Vars.cpu(_, d); Cw.cpu(d, Blk.Of.machine(vs), Blk.Of.lane(vs), v, cp)), aim, Cw.turn(vs, v, ws, v2, ec, f, run), sy, fr)

# LEMMA
def ran(+h: L.Here, +top: Nat, +two: Nat, +vs: Vs(), +bs: Mm.Buffers, +v: Mm.Buffers, late: Cl.Ends(h, Me.St{vs, bs}), +dq: {L.Deed.of(L.Here.n(h), Me.St{vs, bs}) == L.Deed.joins{} : L.Deed}, +ws: Vs(), +v2: Mm.Buffers, +d: S.Cpu, +start: U32, +size: Nat, +ec: {vs == Gt.Lane.vars(Blk.Of.machine(vs), Blk.Of.lane(vs)) : Vs()}, +f: Gt.Full(Blk.Of.machine(vs)), +l: Tl.Long(Me.St{vs, bs}), +se: V.Sees(vs, v, bs, start, size), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat},
  +cp: S.Vars.cpu(Blk.Of.machine(vs), d), +aim: Ai.Aims(top, d, v), +run: J.Runs(Ma.Turn(), Blk.Of.machine(vs), v, ws, v2), +sy: Ln.Steady(v2), +hf: Hp.Ex(U32, a => Gc.And(S.Vars.has(Cw.After(vs, ws), Ma.Fp(), a), Cs.Framed(top, a))), +wk: I.Works(h, Me.St{vs, bs})) -> Gc.And(S.Vars.has(vs, G.Late.var(), 0), Pr.Ran(two, top, vs, v, Cw.After(vs, ws), v2)):
  +la = {Pq.joins(h, vs, bs, late, l, wk, dq) : S.Vars.has(vs, G.Late.var(), 0)}
  (la, ran.on(h, top, two, vs, bs, v, la, dq, ws, v2, d, start, size, ec, f, l, se, sz, sm, e2, cp, aim, run, sy, hf, wk))
