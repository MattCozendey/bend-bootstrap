# What comes behind a call when the lane stops all, as one run
# ============================================================
#
# Due.code of ./lanes_lane_call.bend takes the arm Halt (./lanes_halts_arm.bend). Halt is its part before the collection (./lanes_halt_run.bend), then the collection (./lanes_halts_collect.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/areas_eval.bend as Ae
import ../../Machine/proofs/areas_run.bend as R
import ./lanes_links.bend as Ln
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_turn_last.bend as Tl
import ./lanes_on_view.bend as V
import ./lanes_halt_run.bend as Hr
import ./lanes_halts_arm.bend as Ar
import ./lanes_halts_collect.bend as Co

def Vs() -> Data:
  List<&2, U32>

def Ms() -> Data:
  Maybe<&2, Me.St>

# the variables behind the part of Halt before the collection
def Mid(+q: Hr.Vals, +vs: Vs(), +two: Nat, +m: U32, +pc: U32, +wi: U32) -> Vs():
  Le.Puts(Ae.Un(R.State.us(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs)

# and behind it
def Last(+ws: Vs(), +k: U32, +a: U32, +i: U32) -> Vs():
  Le.Puts(Co.Sets(a, k, i), ws)

def joined(+n: U32, +vs: Vs(), +bs: Mm.Buffers, +ws: Vs(), +cs: Mm.Buffers, +us: Vs(), +u: Mm.Buffers, +start: U32, +size: Nat, +e: {L.Does(Lc.Due.code(), n, Me.St{vs, bs}) == L.Does(Co.Code(), n, Me.St{ws, cs}) : Ms()}, h: V.Ended(Co.Code(), n, ws, cs, us, u, start, size)) -> V.Ended(Lc.Due.code(), n, vs, bs, us, u, start, size):
  (+ds, (+r, s)) = h
  (ds, (Equal.trans(Ms(), L.Does(Lc.Due.code(), n, Me.St{vs, bs}), L.Does(Co.Code(), n, Me.St{ws, cs}), Some{Me.St{us, ds}}, e, r), s))

# LEMMA. cs: the buffers behind the first part, v: what the lane sees of them
def due(+q: Hr.Vals, +two: Nat, +n: U32, +vs: Vs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +m: U32, +pc: U32, +wi: U32, +f: U32, +k: U32, +p: U32, +a: U32, +tb: U32, +i: U32, +start: U32, +size: Nat, +l: Tl.Long(Me.St{vs, bs}), +rm: Le.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)), +on: {Lc.Known.fn(n, Me.St{vs, bs}) == True{} : Bool}, +dd: {L.Is(G.Due(), n, Me.St{vs, bs}) == True{} : Bool},
  +d: Hr.Done(q, vs, bs, two, n, 0, m, pc, wi, cs), +r2: Le.Room(Mid(q, vs, two, m, pc, wi)), +se: V.Sees(Mid(q, vs, two, m, pc, wi), v, cs, start, size), +kn: Co.Known(Mid(q, vs, two, m, pc, wi), v, f, k, p, a, tb, i)) -> V.Ended(Lc.Due.code(), n, vs, bs, Last(Mid(q, vs, two, m, pc, wi), k, a, i), St.After(Co.Puts(a, f), v), start, size):
  +ws = Mid(q, vs, two, m, pc, wi)
  joined(n, vs, bs, ws, cs, Last(ws, k, a, i), St.After(Co.Puts(a, f), v), start, size,
    Equal.trans(Ms(), L.Does(Lc.Due.code(), n, Me.St{vs, bs}), L.Does(G.Halt(G.V(G.KF())), n, Me.St{vs, bs}), T.Code(G.Collect(G.V(G.KF()), Sh.Exp.at{3, G.V(G.KF())}), n, ws, cs), Ar.arm(n, vs, bs, l, rm, hv, on, dd), Hr.then(q, vs, bs, two, n, 0, m, pc, wi, cs, G.V(G.KF()), d)),
    V.does(Co.Code(), n, ws, v, cs, Last(ws, k, a, i), St.After(Co.Puts(a, f), v), start, size, {==}, se, Co.runs(0, ws, v, f, k, p, a, tb, i, r2, kn)))
