# The words of the task behind a sure call
# ========================================
# As LEMMA ended of ./lanes_puts_words.bend, for a task that may have frames that are noted and not offered (Kept of ./lanes_kept_count.bend). c: the entries and the noted frames

import Base
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as Le
import ../../Model/shared/memory.bend as Mm
import ./lanes_behind_put.bend as Pu
import ./lanes_behind_saved.bend as Sv
import ./lanes_calls_end.bend as Cn
import ./lanes_jumps.bend as J
import ./lanes_kept_count.bend as Kc
import ./lanes_known_on.bend as Ko
import ./lanes_knows_on.bend as Kn
import ./lanes_plain_value.bend as Pv
import ./lanes_pops_turn.bend as Pt
import ./lanes_puts_words.bend as Pw
import ./lanes_saves_on.bend as So
import ./lanes_state.bend as S
import ./lanes_steps.bend as T
import ./lanes_turn_end.bend as Te

def Vs() -> Data:
  List<&2, U32>

def Es() -> Data:
  List<&2, S.Entry>

def counted(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +k: Nat, +vs: Vs(), +qs: Vs(), +js: Vs(), +r: Le.Room(vs), +j: J.Sets(vs, qs, js), +c2: {Bt.Numbers.has(js, G.Fc()) == False{} : Bool}, +c3: {Bt.Numbers.has(js, G.Ripe()) == False{} : Bool}, h: J.Counted(own, es, c, k, vs)) -> J.Counted(own, es, c, k, qs):
  match h:
    case Tuple{+sp, Tuple{+fc, Tuple{+x, Tuple{+ri, +ry}}}}:
      (sp, (T.sets.stay(vs, qs, js, G.Fc(), Gr.U(k), r, c2, j, fc), (x, (T.sets.stay(vs, qs, js, G.Ripe(), Gr.U(x), r, c3, j, ri), ry))))

def has(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +js: Vs(), +alt: U32, +e: U32, +h8: Gc.Le(J.Offered(own, es), 8n), +r: Le.Room(vs), +j: J.Sets(vs, qs, js), +c1: {Bt.Numbers.has(js, G.Ent()) == False{} : Bool}, +c2: {Bt.Numbers.has(js, G.Fc()) == False{} : Bool}, +c3: {Bt.Numbers.has(js, G.Ripe()) == False{} : Bool},
  +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), h: Kc.Kept(own, es, c, two, vs, v)) -> Sv.Has(two, own, es, c, qs, w):
  match h:
    case Tuple{+k, Tuple{Tuple{+en, +co}, Tuple{+ow, +of}}}:
      (k, ((T.sets.stay(vs, qs, js, G.Ent(), Gr.U(c), r, c1, j, en), counted(own, es, c, k, vs, qs, js, r, j, c2, c3, co)), (Pw.own.at(own, two, v, w, alt, e, sl, wt, ow), Pw.offers(es, S.Own.count(own), two, v, w, alt, e, sl, wt, h8, of))))

# LEMMA. ws0, v2: where the plain machine is
def ended(+own: Maybe<&2, S.Own>, +es: Es(), +c: Nat, +two: Nat, +vs: Vs(), +v: Mm.Buffers, +qs: Vs(), +w: Mm.Buffers, +js: Vs(), +alt: U32, +e: U32, +z1: S.Cpu, +ws0: Vs(), +v2: Mm.Buffers, +h8: Gc.Le(J.Offered(own, es), 8n), +r: Le.Room(vs), +rq: Le.Room(qs), +j: J.Sets(vs, qs, js), +cl: Pw.clean(js), +sl: Pt.Slot(v, two, alt, e), +wt: Kn.Value(v, w, alt, e), +sz: So.Sized(two, v), +c0: S.Control.is(v, 0, 0), +sm: Pv.Same.turn(ws0, v2, qs, w), +cp: S.Vars.cpu(ws0, z1), +pl: S.Placed(z1),
  +fl: S.Vars.has(vs, G.Fail(), 0), +rl: S.Vars.has(vs, G.Rel(), Ko.Rel(two)), +kp: Kc.Kept(own, es, c, two, vs, v)) -> Pu.Ended(two, own, es, c, z1, v2, vs, v, qs, w):
  (+c1, (+c2, (+c3, (+c4, (+c5, +c6))))) = cl
  ((((Pw.sized(two, v, w, Pw.size(v, w, alt, e, wt), sz), Pw.final(two, v2, w, Pw.same.of(ws0, v2, qs, w, sm))), ((Pv.cpu(z1, ws0, v2, qs, w, sm, cp), pl),
      (((Kn.link(two, v, w, alt, e, 47n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 17n, {==}, sl, wt)), ((Kn.link(two, v, w, alt, e, 119n, {==}, sl, wt), Kn.link(two, v, w, alt, e, 104n, {==}, sl, wt)), (Kn.link(two, v, w, alt, e, 49n, {==}, sl, wt), Pw.ready(vs, qs, js, r, c4, j)))),
        has(own, es, c, two, vs, v, qs, w, js, alt, e, h8, r, j, c1, c2, c3, sl, wt, kp)))),
    (Kn.other(v, w, [Te.Spot(alt, e), U32.add(Te.Spot(alt, e), 1)], 1, {==}, wt), Pw.control(two, v, w, alt, e, sl, wt, c0))),
    (rq, (T.sets.stay(vs, qs, js, G.Fail(), 0, r, c5, j, fl), T.sets.stay(vs, qs, js, G.Rel(), Ko.Rel(two), r, c6, j, rl))))

def clean() -> Pw.clean(Cn.All.vars()):
  ({==}, ({==}, ({==}, ({==}, ({==}, {==})))))
