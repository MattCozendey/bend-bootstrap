# The variables of a lane that found no result
# ============================================
#
# After the pass of ./lanes_left_waited.bend: Fin has the values of all variables that the state after it speaks of. The machine is as it was, the memory too.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_decide_left.bend as Dl
import ./lanes_lane_first.bend as Fs
import ./lanes_lane_vars.bend as Lv
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waited.bend as Wd
import ./lanes_left_waits.bend as Lw
import ./lanes_rests_known.bend as Rk
import ./lanes_steps.bend as T

def Xs() -> Data:
  List<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# m: the entries. rv: the results. vs: before the pass
def Fin(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fc: U32, +vs: Xs()) -> L.Sets():
  L.And.more(Lv.Where(l, two, tn), L.And.more(Rk.Lent(l, b, p), [L.Known{G.Fail(), 0}, L.Known{G.Ent(), U32.from_nat(m)}, L.Known{G.Fc(), fc}, L.Known{G.Join(), jo}, L.Known{G.Spec(), se}, L.Known{G.Ripe(), rp}, L.Known{G.Ready(), rv},
    L.Known{Ma.Pc(), T.D(vs, Ma.Pc())}, L.Known{Ma.Fp(), T.D(vs, Ma.Fp())}, L.Known{Ma.Alt(), T.D(vs, Ma.Alt())}, L.Known{Ma.Sp(), T.D(vs, Ma.Sp())}, L.Known{Ma.Acc(), T.D(vs, Ma.Acc())}, L.Known{G.Vars(), T.D(vs, G.Vars())}]))

def sort(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fc: U32, +o: Nat, +vs: Xs(), +ws: Xs(), h: L.Has.all(Wd.Regs(vs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o))), ws), +hf: Bt.Vars.has(ws, G.Fc(), fc)) -> L.Has.all(Fin(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs), ws):
  match h:
    case Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+r5, Tuple{+r6, Tuple{_, Tuple{+lo, Tuple{+rd, Tuple{_, Tuple{+hj, Tuple{+hs, Tuple{+hr, Tuple{+ht, Tuple{+h2, Tuple{+on, Tuple{+md, Tuple{+pc, Tuple{+as, Tuple{+fa, Tuple{_, Tuple{+re, Tuple{+ba, Tuple{+bk, Tuple{+en, Tuple{+me, _}}}}}}}}}}}}}}}}}}}}}}}}}}:
      (me, (ba, (ht, (h2, ((%Fs.rel(two) : Bt.Vars.has(ws, G.Rel(), _); re), (on, (bk, (md, (as, (pc, (lo, (fa, (en, (hf, (hj, (hs, (hr, (rd, (r1, (r2, (r3, (r4, (r5, (r6, Unit{}))))))))))))))))))))))))

# the last two variables that the pass sets, Run and T
def last(+kp: L.Sets(), +rs: A.Areas(), +ws: Xs(), +r: L.Room(ws), h: L.Has.all(kp, ws), n: L.Sets.not(kp, [Ma.Run(), G.T()])) -> L.Has.all(kp, L.Puts(V.Un(Wd.Sets(), rs), ws)):
  L.keep(kp, V.Un(Wd.Sets(), rs), [Ma.Run(), G.T()], ws, r, {==}, {==}, h, n)

# what is so after the pass
def Rested(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fc: U32, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), zs => Gc.And({Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{zs, bs}} : Out()}, Gc.And(Gc.And(Le.Enough(vs), Gc.And(Bt.Vars.has(zs, Ma.Run(), 0), {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat})), L.Has.all(Fin(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs), zs))))

def from(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +fc: U32, +o: Nat, +vs: Xs(), +bs: Mm.Buffers, h: Hp.Ex(Xs(), ws => Wd.Ends.at(Gr.U(l), vs, bs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), fc, Lt.Areas(Y.Halves(two), o), ws))) -> Rested(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs, bs):
  match h:
    case Tuple{+ws, Tuple{+hk, Tuple{+hf, Tuple{Tuple{+en, +ln}, +go}}}}:
      +rs = Lt.Areas(Y.Halves(two), o)
      +r = {Lp.many(vs, ws, en, ln) : L.Room(ws)}
      (L.Puts(V.Un(Wd.Sets(), rs), ws), (go, ((en, (L.knows(V.Un(Wd.Sets(), rs), ws, Ma.Run(), 0, r, {==}, {==}), Equal.trans(Nat, List.length(&2, U32, L.Puts(V.Un(Wd.Sets(), rs), ws)), List.length(&2, U32, ws), List.length(&2, U32, vs), Lp.length(V.Un(Wd.Sets(), rs), ws), ln))),
        last(Fin(l, two, tn, b, p, m, jo, se, rp, rv, fc, vs), rs, ws, r, sort(l, two, tn, b, p, m, jo, se, rp, rv, fc, o, vs, ws, hk, hf),
          ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))))))))))))))))))))))

# the same, by the words
def Rested.of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Rested(l, two, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), Gr.U(fc), vs, bs)

def of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Wd.Ends(i, vs, bs)) -> Rested.of(i, vs, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} h0:
      from(l, two, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), Gr.U(fc), o, vs, bs, h0)
