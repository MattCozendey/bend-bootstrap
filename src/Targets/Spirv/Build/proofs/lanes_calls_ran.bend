# The pass of a sure jump of calls, from its start to its end
# ===========================================================
#
# vs, v: all variables of the lane, and what it sees; p0, v2: behind the plain turn of the machine, in the frame a of the next call. LEMMA ran: the pass goes through the four steps of ./lanes_jump_steps.bend to ps, and its quiet end leaves the machine and the memory of the turn.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lane_same.bend as La
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_aims.bend as Ai
import ./lanes_behind_lane.bend as Ln
import ./lanes_behind_slot.bend as Bs
import ./lanes_calls_end.bend as Cn
import ./lanes_calls_pass.bend as Cp
import ./lanes_calls_slot.bend as Cs
import ./lanes_calls_steady.bend as Cy
import ./lanes_calls_turn.bend as Ct
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_last_jump.bend as Lj
import ./lanes_plain_goto.bend as Pg
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_end.bend as Te

def Vs() -> Data:
  List<&2, U32>

# what is known of the turn, xs: after its head
def Turned(+two: Nat, +top: Nat, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +xs: Vs()) -> Data:
  Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars())), Gc.And(Gc.And(S.Vars.has(xs, Ma.Code(), J.Goto()), Cs.Framed(top, T.D(xs, Ma.Alt()))), Gc.And(Gc.And(Bs.Given(top, v, Cp.XL(xs), T.D(xs, Ma.PE()), 1), Pt.Slot(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()))), Pv.Valued(vs, v, xs, p0, v2))))

# the pass. g: the mark; ws: where the operation begins; qs: at the end
def Passed(+vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +qs: Vs()) -> Data:
  Gc.And(Cp.Four(vs, v, xs, g, ws), Gc.And(Cn.Out(vs, v, xs, ws, qs), Pv.Same.turn(p0, v2, qs, Cn.Last(xs, v))))

def Ran(+two: Nat, +top: Nat, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers) -> Data:
  Hp.Ex(Vs(), xs => Gc.And(Turned(two, top, vs, v, p0, v2, xs), Hp.Ex(U32, g => Hp.Ex(Vs(), ws => Hp.Ex(Vs(), qs => Passed(vs, v, p0, v2, xs, g, ws, qs))))))

def code.of(+xs: Vs(), +v: Mm.Buffers, +q: U32, h: Ct.Met(xs, v, q)) -> S.Vars.has(xs, Ma.Code(), J.Goto()):
  match h:
    case Tuple{Tuple{Tuple{Tuple{+hc, _}, _}, _}, _}:
      hc

def ins.of(+v: Mm.Buffers, +two: Nat, +a: U32, +e: U32, h: Pt.Slot(v, two, a, e)) -> Gc.And(W.In(v, 0, Te.Spot(a, e)), W.In(v, 0, U32.add(Te.Spot(a, e), 1))):
  match h:
    case Tuple{_, Tuple{_, +i}}:
      i

def framed.to(+top: Nat, +a: U32, +b: U32, +e: {a == b : U32}, h: Cs.Framed(top, a)) -> Cs.Framed(top, b):
  %e : Cs.Framed(top, _)
  h

def sets.of(+vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), h: Cp.Four(vs, v, xs, g, ws)) -> J.Sets(Lj.Start(Pt.On(xs, g)), ws, Jo.Found()):
  match h:
    case Tuple{_, Tuple{_, Tuple{+j, _}}}:
      j

def ended(+vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +l: Pt.Long(vs), +va: Pv.Valued(vs, v, xs, p0, v2), +f: Cp.Four(vs, v, xs, g, ws), h: Hp.Ex(Vs(), qs => Cn.Out(vs, v, xs, ws, qs))) -> Hp.Ex(Vs(), qs => Passed(vs, v, p0, v2, xs, g, ws, qs)):
  (+qs, +o) = h
  (qs, (f, (o, Cn.same.of(vs, v, xs, ws, qs, p0, v2, l, va, o))))

def passed(+two: Nat, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +xs: Vs(), +l: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +ag: S.Vars.has(vs, G.Again(), 0), +hc: S.Vars.has(xs, Ma.Code(), J.Goto()), +va: Pv.Valued(vs, v, xs, p0, v2), +is2: Gc.And(W.In(v, 0, Cn.At(xs)), W.In(v, 0, U32.add(Cn.At(xs), 1))), h: Cp.Fours(vs, v, xs)) -> Hp.Ex(U32, g => Hp.Ex(Vs(), ws => Hp.Ex(Vs(), qs => Passed(vs, v, p0, v2, xs, g, ws, qs)))):
  (+g, h1) = h
  (+ws, +f) = h1
  (g, (ws, ended(vs, v, p0, v2, xs, g, ws, l, va, f, Cn.out(vs, v, xs, g, ws, l, jx, ag, hc, sets.of(vs, v, xs, g, ws, f), K.p2.fst(W.In(v, 0, Cn.At(xs)), W.In(v, 0, U32.add(Cn.At(xs), 1)), is2), K.p2.snd(W.In(v, 0, Cn.At(xs)), W.In(v, 0, U32.add(Cn.At(xs), 1)), is2)))))

# everything but the pass
def turned(+two: Nat, +top: Nat, +d: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +a: U32, +xs: Vs(), +l: Pt.Long(vs), +full: La.Fits(vs), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat}, +cp: S.Vars.cpu(vs, d), +aim: Ai.Aims(top, d, v), +tn: J.Runs(Ma.Turn(), vs, v, p0, v2), +sy: Ln.Steady(v2), +ha: S.Vars.has(p0, Ma.Fp(), a), +fr: Cs.Framed(top, a),
  +hd: J.Runs(Ks.Turn.head(), vs, v, xs, v), +jx: J.Sets(vs, xs, Pt.Head.vars()), +hm: S.Vars.has(xs, Ma.Many.var(), 0), +sw: J.Runs(Ks.Turn.sw(), xs, v, p0, v2), +hc: S.Vars.has(xs, Ma.Code(), J.Goto())) -> Gc.And({Me.Read(v, 3, Cp.XL(xs)) == Some{T.D(xs, Ma.PD())} : Maybe<&2, U32>}, Turned(two, top, vs, v, p0, v2, xs)):
  +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), l, jx) : Pt.Long(xs)}
  +rx = T.room(xs, lx)
  +rd = {Cy.arity(xs, v, p0, v2, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()), rx, hc, T.held(xs, Ma.XL(), rx, {==}), T.held(xs, Ma.PD(), rx, {==}), hm, sw, sy) : Pg.Sure(v, T.D(xs, Ma.XL()), T.D(xs, Ma.PD()))}
  +fa = {framed.to(top, a, T.D(xs, Ma.Alt()), Cs.same.var(p0, Ma.Fp(), a, T.D(xs, Ma.Alt()), ha, Cy.frame(xs, v, p0, v2, rx, hc, rd, sw)), fr) : Cs.Framed(top, T.D(xs, Ma.Alt()))}
  +gv = {Cs.given(top, d, v, vs, xs, full, lx, cp, hd, hc, rd, aim) : Bs.Given(top, v, Cp.XL(xs), T.D(xs, Ma.PE()), 1)}
  +sl = {Cs.slot(two, v, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), sz, sm, Cs.room(two, top, v, Cp.XL(xs), T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), e2, fa, gv)) : Pt.Slot(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()))}
  (rd, ((hd, jx), ((hc, fa), ((gv, sl), Pv.value(vs, v, xs, p0, v2, two, l, hd, jx, hc, rd, sl, tn)))))

def ran.with(+two: Nat, +top: Nat, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +q: U32, +xs: Vs(), +l: Pt.Long(vs), +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +mt: Ct.Met(xs, v, q), h: Gc.And({Me.Read(v, 3, Cp.XL(xs)) == Some{T.D(xs, Ma.PD())} : Maybe<&2, U32>}, Turned(two, top, vs, v, p0, v2, xs))) -> Ran(two, top, vs, v, p0, v2):
  match h:
    case Tuple{+rd, Tuple{Tuple{+hd, +jx}, Tuple{Tuple{+hc, +fa}, Tuple{Tuple{+gv, +sl}, +va}}}}:
      (xs, (((hd, jx), ((hc, fa), ((gv, sl), va))), passed(two, vs, v, p0, v2, xs, l, jx, ag, hc, va, ins.of(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), sl), Cp.four(vs, v, xs, q, l, jx, hd, st, ag, rd, mt))))

def ran.met(+two: Nat, +top: Nat, +d: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +a: U32, +q: U32, +xs: Vs(), +l: Pt.Long(vs), +full: La.Fits(vs), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat}, +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +cp: S.Vars.cpu(vs, d), +aim: Ai.Aims(top, d, v), +tn: J.Runs(Ma.Turn(), vs, v, p0, v2), +sy: Ln.Steady(v2), +hf: Gc.And(S.Vars.has(p0, Ma.Fp(), a), Cs.Framed(top, a)),
  +hx: Gc.And(Gc.And(J.Runs(Ks.Turn.head(), vs, v, xs, v), J.Sets(vs, xs, Pt.Head.vars())), Gc.And(S.Vars.has(xs, Ma.Many.var(), 0), J.Runs(Ks.Turn.sw(), xs, v, p0, v2))), +mt: Ct.Met(xs, v, q)) -> Ran(two, top, vs, v, p0, v2):
  match hf hx:
    case Tuple{+ha, +fr} Tuple{Tuple{+hd, +jx}, Tuple{+hm, +sw}}:
      ran.with(two, top, vs, v, p0, v2, q, xs, l, st, ag, mt, turned(two, top, d, vs, v, p0, v2, a, xs, l, full, sz, sm, e2, cp, aim, tn, sy, ha, fr, hd, jx, hm, sw, code.of(xs, v, q, mt)))

def ran.of(+two: Nat, +top: Nat, +d: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +a: U32, +q: U32, mt: @+xs: Vs() -> J.Runs(Ks.Turn.head(), vs, v, xs, v) -> J.Sets(vs, xs, Pt.Head.vars()) -> Ct.Met(xs, v, q), +l: Pt.Long(vs), +full: La.Fits(vs), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat}, +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +cp: S.Vars.cpu(vs, d), +aim: Ai.Aims(top, d, v), +tn: J.Runs(Ma.Turn(), vs, v, p0, v2), +sy: Ln.Steady(v2), +hf: Gc.And(S.Vars.has(p0, Ma.Fp(), a), Cs.Framed(top, a)), h: Pg.Headed(vs, v, p0, v2)) -> Ran(two, top, vs, v, p0, v2):
  match h:
    case Tuple{+xs, Tuple{Tuple{+hd, +jx}, +r}}:
      ran.met(two, top, d, vs, v, p0, v2, a, q, xs, l, full, sz, sm, e2, st, ag, cp, aim, tn, sy, hf, ((hd, jx), r), mt(xs)(hd)(jx))

# LEMMA. d: the machine where the turn starts; q: the late value; mt: LEMMA met of ./lanes_calls_turn.bend
def ran(+two: Nat, +top: Nat, +d: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +p0: Vs(), +v2: Mm.Buffers, +a: U32, +q: U32, mt: @+xs: Vs() -> J.Runs(Ks.Turn.head(), vs, v, xs, v) -> J.Sets(vs, xs, Pt.Head.vars()) -> Ct.Met(xs, v, q), +l: Pt.Long(vs), +full: La.Fits(vs), +sz: So.Sized(two, v), +sm: Sw.Small(two), +e2: {two == Nat.double(top) : Nat}, +st: S.Vars.has(vs, G.Stage(), 0), +ag: S.Vars.has(vs, G.Again(), 0), +cp: S.Vars.cpu(vs, d), +aim: Ai.Aims(top, d, v), +tn: J.Runs(Ma.Turn(), vs, v, p0, v2), +sy: Ln.Steady(v2), +hf: Gc.And(S.Vars.has(p0, Ma.Fp(), a), Cs.Framed(top, a))) -> Ran(two, top, vs, v, p0, v2):
  ran.of(two, top, d, vs, v, p0, v2, a, q, mt, l, full, sz, sm, e2, st, ag, cp, aim, tn, sy, hf, Pg.head(vs, v, p0, v2, l, tn))
