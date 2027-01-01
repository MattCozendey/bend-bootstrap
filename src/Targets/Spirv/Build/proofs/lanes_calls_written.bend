# What the pass of a sure call wrote, and its end
# ===============================================
# The mark and Before write nothing; the operation writes the value to two words of the frame of the function. LEMMA written: so Written of ./lanes_behind_put.bend holds for the pass of LEMMA ran (./lanes_calls_ran.bend).

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/ks.bend as Ks
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ./lanes_behind_keeps.bend as Bk
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_stays.bend as Bs2
import ./lanes_calls_end.bend as Cn
import ./lanes_calls_ended.bend as Ce
import ./lanes_calls_mark.bend as Mk
import ./lanes_calls_pass.bend as Cp
import ./lanes_calls_ran.bend as Cr
import ./lanes_enter_places.bend as Ep
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_kept_count.bend as Kc
import ./lanes_known_on.bend as Ko
import ./lanes_now.bend as N
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_end.bend as Te

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

# the pass as ./lanes_behind_put.bend has it
def Put.of(+xs: Vs(), +g: U32, +v: Mm.Buffers, +ws: Vs(), +qs: Vs()) -> Pu.Put:
  Pu.Put{Mk.Back(), xs, J.Goto(), g, 0, ws, v, Cn.Ps(xs, ws), qs, Cn.Last(xs, v), Nil{}, Nil{}, [Cn.At(xs), U32.add(Cn.At(xs), 1)], Nil{}}

def next.of(+i: Nat) -> {Gr.U(1n+i) == U32.add(Gr.U(i), 1) : U32}:
  %K.add.comm(i, 1n) : {Gr.U(_) == U32.add(Gr.U(i), Gr.U(1n)) : U32}
  Equal.sym(U32, U32.add(Gr.U(i), Gr.U(1n)), Gr.U(Nat.add(i, 1n)), Ep.link(i, 1n))

def frame.of(+two: Nat, +a: U32, +i: Nat, +e: {a == Gr.U(i) : U32}, +lo: Gc.Le(64n, i), +hi: Gc.Le(2n+i, Sl.Slice.links(two))) -> Bs2.Frame([a, U32.add(a, 1)], two):
  %Equal.sym(U32, a, Gr.U(i), e) : Bs2.Frame([_, U32.add(_, 1)], two)
  ((i, ({==}, (lo, K.le.trans(1n+i, 2n+i, Sl.Slice.links(two), K.le.succ(i, i, K.le.refl(i)), hi)))), ((1n+i, (next.of(i), (K.le.trans(64n, i, 1n+i, lo, K.le.succ(i, i, K.le.refl(i))), hi))), Unit{}))

def frame(+two: Nat, +v: Mm.Buffers, +alt: U32, +e: U32, h: Pt.Slot(v, two, alt, e)) -> Bs2.Frame([Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], two):
  match h:
    case Tuple{Tuple{+i, Tuple{+q, Tuple{+a, +b}}}, _}:
      frame.of(two, Te.Spot(alt, e), i, q, a, b)

def ran(+p: N.Prog, +l: Nat, +cs: S.Cells, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +qs: Vs(), +lg: Pt.Long(vs), +jx: J.Sets(vs, xs, Pt.Head.vars()), +sl: Pt.Slot(v, N.Prog.two(p), T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), fo: Cp.Four(vs, v, xs, g, ws), +ou: Cn.Out(vs, v, xs, ws, qs)) -> Pu.Ran(p, l, cs, vs, v, Put.of(xs, g, v, ws, qs)):
  (f, _) = fo
  (+r, (+w, _)) = ou
  ((f, Jo.long.sets(vs, xs, Pt.Head.vars(), lg, jx)), (r, (((Bk.none(v), Unit{}), (Unit{}, Unit{})), ((K.p2.snd(J.Sets(vs, qs, Cn.All.vars()), J.Writes(v, Cn.Last(xs, v), [Cn.At(xs), U32.add(Cn.At(xs), 1)], Nil{}), w), frame(N.Prog.two(p), v, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), sl)), (Unit{}, Unit{})))))

def ended(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +ws: Vs(), +qs: Vs(), +z1: S.Cpu, +p0: Vs(), +v2: Mm.Buffers, +lg: Pt.Long(vs), +h8: Gc.Le(J.Offered(own, es), 8n), +sl: Pt.Slot(v, two, T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), +sz: So.Sized(two, v), +c0: S.Control.is(v, 0, 0), +sm: Pv.Same.turn(p0, v2, qs, Cn.Last(xs, v)), +cp: S.Vars.cpu(p0, z1), +pl: S.Placed(z1),
  +fl: S.Vars.has(vs, G.Fail(), 0), +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +kp: Kc.Kept(own, es, c, two, vs, v), ou: Cn.Out(vs, v, xs, ws, qs)) -> Pu.Ended(two, own, es, c, z1, v2, vs, v, qs, Cn.Last(xs, v)):
  (_, (w, _)) = ou
  (+j, +wr) = w
  Ce.ended(own, es, c, two, vs, v, qs, Cn.Last(xs, v), Cn.All.vars(), T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), z1, p0, v2, h8, T.room(vs, lg), T.room(qs, Jo.long.sets(vs, qs, Cn.All.vars(), lg, j)), j, Ce.clean(), sl, wr, sz, c0, sm, cp, pl, fl, rl, kp)

# LEMMA. z1: the plain machine behind the turn. c: the entries and the noted frames
def written(+p: N.Prog, +l: Nat, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +top: Nat, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +qs: Vs(), +z1: S.Cpu, +p0: Vs(), +v2: Mm.Buffers, +lg: Pt.Long(vs), +h8: Gc.Le(J.Offered(own, es), 8n), +sz: So.Sized(N.Prog.two(p), v), +c0: S.Control.is(v, 0, 0), +cp: S.Vars.cpu(p0, z1), +pl: S.Placed(z1),
  +fl: S.Vars.has(vs, G.Fail(), 0), +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(N.Prog.two(p))), +kp: Kc.Kept(own, es, c, N.Prog.two(p), vs, v), tu: Cr.Turned(N.Prog.two(p), top, vs, v, p0, v2, xs), pa: Cr.Passed(vs, v, p0, v2, xs, g, ws, qs)) -> Pu.Written(p, l, cs, own, es, c, z1, v2, vs, v, Put.of(xs, g, v, ws, qs)):
  ((_, +jx), (_, ((_, +sl), _))) = tu
  (fo, (+ou, +sm)) = pa
  (ran(p, l, cs, vs, v, xs, g, ws, qs, lg, jx, sl, fo, ou), ended(own, es, c, N.Prog.two(p), vs, v, xs, ws, qs, z1, p0, v2, lg, h8, sl, sz, c0, sm, cp, pl, fl, rl, kp, ou))
