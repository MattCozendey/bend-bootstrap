# The pass of a stop, on the buffers
# ==================================
#
# LEMMA real: from the run of Halt (./lanes_halts_run.bend) and the pass behind it on what the lane sees (./lanes_halts_pass.bend), the run of the pass and of the save on the buffers themselves, and what the lane sees then.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/lets.bend as Le
import ../../Machine/proofs/leaves.bend as Lv
import ../../Machine/proofs/top_twice.bend as Tw
import ../../Machine/proofs/stores.bend as St
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_eval.bend as Ae
import ./lanes_links.bend as Ln
import ./lanes_state.bend as S
import ./lanes_lane.bend as L
import ./lanes_lane_call.bend as Lc
import ./lanes_turn_last.bend as Tl
import ./lanes_known_on.bend as Ko
import ./lanes_on_view.bend as V
import ./lanes_shows_tail.bend as Ta
import ./lanes_shows_pair.bend as Pr
import ./lanes_saves_on.bend as So
import ./lanes_halt_run.bend as Hr
import ./lanes_halts_collect.bend as Co
import ./lanes_halts_run.bend as Hru
import ./lanes_halts_pass.bend as Pas

def Vs() -> Data:
  List<&2, U32>

def Bs() -> Data:
  Mm.Buffers

def Ms() -> Data:
  Maybe<&2, Me.St>

# what the lane sees behind the save. u: at the end of the pass
def Real(+two: Nat, +vs: Vs(), +bs: Bs(), +u: Bs(), +y: U32) -> Data:
  Hp.Ex(Vs(), ws => Hp.Ex(Bs(), es => Hp.Ex(Bs(), cs => Gc.And(Gc.And({L.Does(Lc.After.code(), Gr.U(0n), Me.St{vs, bs}) == Some{Me.St{ws, es}} : Ms()}, {L.Does(L.Save.code(), Gr.U(0n), Me.St{ws, es}) == Some{Me.St{So.Out.vars(two, ws, u), cs}} : Ms()}),
    Gc.And(Gc.And(S.View.of(cs, 0n, two, So.Out(two, ws, u)), So.Quiet(two, ws, u, 0)), Gc.And(Tw.Is(ws, Ma.Pc(), y), Tw.Is(ws, Ma.Run(), 0)))))))

def saved(+two: Nat, +vs: Vs(), +bs: Bs(), +u: Bs(), +y: U32, +ws: Vs(), +es: Bs(), +e: {L.Does(Lc.After.code(), Gr.U(0n), Me.St{vs, bs}) == Some{Me.St{ws, es}} : Ms()}, +q: So.Quiet(two, ws, u, 0), +p: Gc.And(Tw.Is(ws, Ma.Pc(), y), Tw.Is(ws, Ma.Run(), 0)), h: V.Ended(L.Save.code(), Gr.U(0n), ws, es, So.Out.vars(two, ws, u), So.Out(two, ws, u), Ko.Start(0n, two), Ko.Size(two))) -> Real(two, vs, bs, u, y):
  match h:
    case (+cs, (+r, (_, (_, +w)))):
      (ws, (es, (cs, ((e, r), ((w, q), p)))))

def quiet(+two: Nat, +vs: Vs(), +bs: Bs(), +u: Bs(), +y: U32, +xs: Vs(), +ds: Bs(), +ws: Vs(), +e: {L.Does(Lc.Due.code(), Gr.U(0n), Me.St{vs, bs}) == Some{Me.St{xs, ds}} : Ms()}, +q: So.Quiet(two, ws, u, 0), +p: Gc.And(Tw.Is(ws, Ma.Pc(), y), Tw.Is(ws, Ma.Run(), 0)), h: V.Ended(Lc.Quiet.code(), Gr.U(0n), xs, ds, ws, u, Ko.Start(0n, two), Ko.Size(two))) -> Real(two, vs, bs, u, y):
  match h:
    case (+es, (+r, +se)):
      saved(two, vs, bs, u, y, ws, es, Pr.does.seq(Lc.Due.code(), Lc.Quiet.code(), Gr.U(0n), vs, bs, xs, ds, ws, es, e, r), q, p, So.saves(two, Gr.U(0n), ws, u, es, Ko.Start(0n, two), 0, q, se))

def behind(+two: Nat, +vs: Vs(), +bs: Bs(), +v1: Bs(), +u: Bs(), +y: U32, +xs: Vs(), +ws: Vs(), +r: Lv.Ran(Lc.Quiet.code(), 0, xs, v1, ws, u), +q: So.Quiet(two, ws, u, 0), +p: Gc.And(Tw.Is(ws, Ma.Pc(), y), Tw.Is(ws, Ma.Run(), 0)), h: V.Ended(Lc.Due.code(), Gr.U(0n), vs, bs, xs, v1, Ko.Start(0n, two), Ko.Size(two))) -> Real(two, vs, bs, u, y):
  match h:
    case (+ds, (+e, +se)):
      quiet(two, vs, bs, u, y, xs, ds, ws, e, q, p, V.does(Lc.Quiet.code(), Gr.U(0n), xs, v1, ds, ws, u, Ko.Start(0n, two), Ko.Size(two), {==}, se, r))

def passed(+two: Nat, +a: U32, +k: U32, +y: U32, +vs: Vs(), +bs: Bs(), +f: U32, +v: Bs(), +b: Nat, +c: Nat, +g: Ta.Gave, +i: Nat, +d: V.Ended(Lc.Due.code(), Gr.U(0n), vs, bs, Le.Puts(Pas.Us(a, k, y), vs), Pas.V1(a, f, v), Ko.Start(0n, two), Ko.Size(two)), h: Pas.Passed(two, a, k, y, vs, f, v, b, c, g, i)) -> Real(two, vs, bs, Pas.V3(a, k, y, vs, f, v, b, c, g, i), y):
  match h:
    case (+ws, (+r, (+p, +q))):
      behind(two, vs, bs, Pas.V1(a, f, v), Pas.V3(a, k, y, vs, f, v, b, c, g, i), y, Le.Puts(Pas.Us(a, k, y), vs), ws, r, q, p, d)

# LEMMA. cs: the buffers behind the first part of Halt, v: what the lane sees of them; i2: the word of the code that the collection goes on behind
def real(+q: Hr.Vals, +two: Nat, +vs: Vs(), +bs: Bs(), +cs: Bs(), +v: Bs(), +m: U32, +pc: U32, +wi: U32, +f: U32, +k: U32, +p: U32, +a: U32, +tb: U32, +i2: U32, +b: Nat, +c: Nat, +g: Ta.Gave, +i: Nat, +l: Tl.Long(Me.St{vs, bs}), +rm: Le.Room(vs), +hv: Lv.Value(Me.At(U32, vs, G.Vars(), 0)),
  +on: {Lc.Known.fn(Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}, +dd: {L.Is(G.Due(), Gr.U(0n), Me.St{vs, bs}) == True{} : Bool}, +d: Hr.Done(q, vs, bs, two, Gr.U(0n), 0, m, pc, wi, cs), +se: V.Sees(Hru.Mid(q, vs, two, m, pc, wi), v, cs, Ko.Start(0n, two), Ko.Size(two)), +kn: Co.Known(Hru.Mid(q, vs, two, m, pc, wi), v, f, k, p, a, tb, i2),
  h: Pas.Passed(two, a, k, U32.add(i2, 1), vs, f, v, b, c, g, i)) -> Real(two, vs, bs, Pas.V3(a, k, U32.add(i2, 1), vs, f, v, b, c, g, i), U32.add(i2, 1)):
  +r2 = {Le.room.puts(Ae.Un(R.State.us(Hr.After(q, 0, m, pc, wi)), Ln.Areas(Ln.Halves(two))), vs, rm) : Le.Room(Hru.Mid(q, vs, two, m, pc, wi))}
  passed(two, a, k, U32.add(i2, 1), vs, bs, f, v, b, c, g, i, (%Pas.sets(q, two, vs, m, pc, wi, k, a, i2) : V.Ended(Lc.Due.code(), Gr.U(0n), vs, bs, _, Pas.V1(a, f, v), Ko.Start(0n, two), Ko.Size(two));
    Hru.due(q, two, Gr.U(0n), vs, bs, cs, v, m, pc, wi, f, k, p, a, tb, i2, Ko.Start(0n, two), Ko.Size(two), l, rm, hv, on, dd, d, r2, se, kn)), h)
