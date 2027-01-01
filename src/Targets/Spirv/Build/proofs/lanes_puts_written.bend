# What a jump of joins writes, as the laws ask for it
# ===================================================
#
# The pass of ./lanes_puts_turn.bend as one Put of ./lanes_behind_put.bend: nothing is written before the quiet end, and there only the two words of the value. LEMMA written.

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/stores.bend as St
import ../../Model/shared/memory.bend as Mm
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_stays.bend as Bs2
import ./lanes_calls_pass.bend as Cp
import ./lanes_joins.bend as Jo
import ./lanes_jumps.bend as J
import ./lanes_known_on.bend as Ko
import ./lanes_lane_call.bend as Lc
import ./lanes_now.bend as N
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_puts_pass.bend as Pp
import ./lanes_puts_ran.bend as Pr
import ./lanes_puts_words.bend as Pw
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_tracks_on.bend as To
import ./lanes_turn_end.bend as Te

def Vs() -> Data:
  List<&2, U32>

def Put(+v: Mm.Buffers, +xs: Vs(), +g: U32, +ws: Vs(), +qs: Vs()) -> Pu.Put:
  Pu.Put{Pp.Back(), xs, J.Goto(), g, 0, ws, v, Pp.Ps(xs, ws), qs, Pp.Last(xs, v), Nil{}, Nil{}, [Pp.At(xs), U32.add(Pp.At(xs), 1)], Nil{}}

def frame(+v: Mm.Buffers, +two: Nat, +alt: U32, +e: U32, h: Pt.Slot(v, two, alt, e)) -> Bs2.Frame([Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], two):
  match h:
    case Tuple{Tuple{+i, Tuple{+q, Tuple{+lo, +hi}}}, _}:
      ((i, (Equal.sym(U32, Te.Spot(alt, e), Gr.U(i), q), (lo, K.le.trans(1n+i, 2n+i, Sl.Slice.links(two), K.le.succ(1n+i, 1n+i, K.le.refl(1n+i)), hi)))),
        ((1n+i, ((%Equal.sym(U32, Te.Spot(alt, e), Gr.U(i), q) : {Gr.U(1n+i) == U32.add(_, 1) : U32}; Equal.sym(U32, U32.add(Gr.U(i), 1), Gr.U(1n+i), Pt.next(i))), (K.le.trans(64n, i, 1n+i, lo, K.le.succ(i, i, K.le.refl(i))), hi))), Unit{}))

# LEMMA
def written(+g: N.Prog, +l: Nat, +cs: S.Cells, +own: Maybe<&2, S.Own>, +es: List<&2, S.Entry>, +n: Nat, +z1: S.Cpu, +vs: Vs(), +v: Mm.Buffers, +xs: Vs(), +gm: U32, +ws: Vs(), +qs: Vs(), +p0: Vs(), +v2: Mm.Buffers, +lv: Pt.Long(vs), +en: {J.Offered(own, es) == n : Nat}, +sl: Pt.Slot(v, N.Prog.two(g), T.D(xs, Ma.Alt()), T.D(xs, Ma.PE())), +sz: So.Sized(N.Prog.two(g), v), +c0: S.Control.is(v, 0, 0), +cp: S.Vars.cpu(p0, z1), +pl: S.Placed(z1), +fl: S.Vars.has(vs, G.Fail(), 0), +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(N.Prog.two(g))), +ct: To.Control(own, es, vs, v, N.Prog.two(g)),
  h: Pr.Passed(vs, v, xs, gm, ws, qs, p0, v2)) -> Pu.Written(g, l, cs, own, es, n, z1, v2, vs, v, Put(v, xs, gm, ws, qs)):
  match h:
    case Tuple{Tuple{+hd, +jx}, Tuple{Tuple{+f, _}, Tuple{Tuple{+q, Tuple{Tuple{+js, +wt}, _}}, Tuple{_, +sm}}}}:
      +lx = {Jo.long.sets(vs, xs, Pt.Head.vars(), lv, jx) : Pt.Long(xs)}
      +lq = {Jo.long.sets(vs, qs, Pp.All.vars(), lv, js) : Pt.Long(qs)}
      (((f, lx), (q, ((((Nil{}, ({==}, (Unit{}, Unit{}))), Unit{}), (Unit{}, Unit{})), ((wt, frame(v, N.Prog.two(g), T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), sl)), (Unit{}, Unit{}))))),
        (%en : Pu.Ended(N.Prog.two(g), own, es, _, z1, v2, vs, v, qs, Pp.Last(xs, v));
          Pw.ended(own, es, N.Prog.two(g), vs, v, qs, Pp.Last(xs, v), Pp.All.vars(), T.D(xs, Ma.Alt()), T.D(xs, Ma.PE()), z1, p0, v2, T.room(vs, lv), T.room(qs, lq), js, ({==}, ({==}, ({==}, ({==}, ({==}, {==}))))), sl, wt, sz, c0, sm, cp, pl, fl, rl, ct)))
