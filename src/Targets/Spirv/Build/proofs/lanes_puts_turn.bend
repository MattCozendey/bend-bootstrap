# The pass of a sure jump of joins, from its start to its end
# ===========================================================
#
# As LEMMA ran of ./lanes_calls_ran.bend, for the kind joins: the value goes to the frame that the lane waits for. vs, v: all variables of the lane, and what it sees; p0, v2: behind the plain turn of the machine d, in the frame a of the next call.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_aims.bend as Ai
import ./lanes_behind_lane.bend as Ln
import ./lanes_calls_pass.bend as Cp
import ./lanes_calls_ran.bend as Cr
import ./lanes_calls_slot.bend as Cs
import ./lanes_jumps.bend as J
import ./lanes_on_view.bend as V
import ./lanes_plain_goto.bend as Pg
import ./lanes_pops_turn.bend as Pt
import ./lanes_puts_ran.bend as Pr
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_value_deed.bend as Vd
import ./lanes_value_met.bend as Vm
import ./lanes_value_turn.bend as Vt

def Vs() -> Data:
  List<&2, U32>

def At(+two: Nat, +top: Nat, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +xs: Vs()) -> Data:
  Gc.And(Cr.Turned(two, top, vs, v, p0, v2, xs), Pr.Behind(vs, v, xs, p0, v2))

def Ran(+two: Nat, +top: Nat, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), xs => At(two, top, vs, v, p0, v2, xs))

def ran.with(+n: U32, +two: Nat, +top: Nat, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +xs: Vs(), +l: Pt.Long(vs), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hj: S.Vars.has(vs, G.Join(), 0), +tn: J.Runs(Ma.Turn(), vs, v, p0, v2), +mt: Vm.Met(5n, n, vs, v, xs, bs), h: Gc.And({Me.Read(v, 3, Cp.XL(xs)) == Some{T.D(xs, Ma.PD())} : Maybe<&2, U32>}, Cr.Turned(two, top, vs, v, p0, v2, xs))) -> Ran(two, top, vs, v, p0, v2):
  match h:
    case Tuple{+rd, Tuple{Tuple{+hd, +jx}, Tuple{Tuple{+hc, +fa}, Tuple{Tuple{+gv, +sl}, +va}}}}:
      (xs, (((hd, jx), ((hc, fa), ((gv, sl), va))), Pr.read(n, two, vs, v, bs, xs, p0, v2, l, st, ag, hj, tn, sl, ((hd, jx), (mt, rd)))))

def ran.of(+n: U32, +two: Nat, +top: Nat, +d: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +p0: Vs(), +v2: Mm.Buffers, +a: U32, +l: Pt.Long(vs), +hw: S.Vars.has(vs, G.Vars(), w), +fl: S.Vars.has(vs, G.Fail(), 0), +la: S.Vars.has(vs, G.Late.var(), 0), +s: V.Sees(vs, v, bs, start, size), +dd: Vd.Deeds(5n, n, Me.St{vs, bs}), +full: La.Fits(vs), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat}, +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hj: S.Vars.has(vs, G.Join(), 0), +cp: S.Vars.cpu(vs, d), +aim: Ai.Aims(top, d, v),
  +tn: J.Runs(Ma.Turn(), vs, v, p0, v2), +sy: Ln.Steady(v2), hf: Gc.And(S.Vars.has(p0, Ma.Fp(), a), Cs.Framed(top, a)), h: Pg.Headed(vs, v, p0, v2)) -> Ran(two, top, vs, v, p0, v2):
  match hf h:
    case Tuple{+ha, +fr} Tuple{+xs, Tuple{Tuple{+hd, +jx}, Tuple{+hm, +sw}}}:
      +mt = {Vm.met(5n, n, vs, v, xs, bs, start, size, w, l, hw, fl, la, s, hd, jx, dd) : Vm.Met(5n, n, vs, v, xs, bs)}
      ran.with(n, two, top, vs, v, bs, p0, v2, xs, l, st, ag, hj, tn, mt, Cr.turned(two, top, d, vs, v, p0, v2, a, xs, l, full, sz, sm, e2, cp, aim, tn, sy, ha, fr, hd, jx, hm, sw, Vt.met.goto(5n, n, vs, v, xs, bs, mt)))

# LEMMA
def ran(+n: U32, +two: Nat, +top: Nat, +d: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +bs: Mm.Buffers, +start: U32, +size: Nat, +w: U32, +p0: Vs(), +v2: Mm.Buffers, +a: U32, +l: Pt.Long(vs), +hw: S.Vars.has(vs, G.Vars(), w), +fl: S.Vars.has(vs, G.Fail(), 0), +la: S.Vars.has(vs, G.Late.var(), 0), +s: V.Sees(vs, v, bs, start, size), +dd: Vd.Deeds(5n, n, Me.St{vs, bs}), +full: La.Fits(vs), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat}, +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +hj: S.Vars.has(vs, G.Join(), 0), +cp: S.Vars.cpu(vs, d), +aim: Ai.Aims(top, d, v),
  +tn: J.Runs(Ma.Turn(), vs, v, p0, v2), +sy: Ln.Steady(v2), hf: Gc.And(S.Vars.has(p0, Ma.Fp(), a), Cs.Framed(top, a))) -> Ran(two, top, vs, v, p0, v2):
  ran.of(n, two, top, d, vs, v, bs, start, size, w, p0, v2, a, l, hw, fl, la, s, dd, full, sz, sm, e2, st, ag, hj, cp, aim, tn, sy, hf, Pg.head(vs, v, p0, v2, l, tn))
