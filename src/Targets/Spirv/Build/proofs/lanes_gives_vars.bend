# The variables of a lane that gave its work up
# =============================================
#
# After the pass of ./lanes_gives_pass.bend: the same list as in ./lanes_waits_vars.bend, and the lane has no entries.

import Base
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
import ./lanes_left_waits.bend as Lw
import ./lanes_rests_known.bend as Rk
import ./lanes_steps.bend as T
import ./lanes_gives_pass.bend as Gp
import ./lanes_waits_vars.bend as Wv

def Xs() -> Data:
  List<&2, U32>

def Out() -> Data:
  Maybe<&2, Me.St>

# the variables that the pass leaves. vs: before the pass
def Stay(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +se: U32, +rv: U32, +vs: Xs()) -> L.Sets():
  L.And.more(Lv.Where(l, two, tn), L.And.more(Rk.Lent(l, b, p), [L.Known{G.Fail(), 0}, L.Known{G.Spec(), se}, L.Known{G.Ready(), rv},
    L.Known{Ma.Pc(), T.D(vs, Ma.Pc())}, L.Known{Ma.Fp(), T.D(vs, Ma.Fp())}, L.Known{Ma.Alt(), T.D(vs, Ma.Alt())}, L.Known{Ma.Sp(), T.D(vs, Ma.Sp())}, L.Known{Ma.Acc(), T.D(vs, Ma.Acc())}, L.Known{G.Vars(), T.D(vs, G.Vars())}]))

def Fin(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +se: U32, +rv: U32, +vs: Xs()) -> L.Sets():
  Wv.Fin(l, two, tn, b, p, 0n, 0, se, 0, rv, 0, vs)

def sort(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +o: Nat, +vs: Xs(), +ws: Xs(), h: L.Has.all(Gp.Regs(vs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o))), ws)) -> L.Has.all(Stay(l, two, tn, b, p, se, rv, vs), ws):
  match h:
    case Tuple{+r1, Tuple{+r2, Tuple{+r3, Tuple{+r4, Tuple{+r5, Tuple{+r6, Tuple{_, Tuple{+lo, Tuple{+rd, Tuple{_, Tuple{_, Tuple{+hs, Tuple{_, Tuple{+ht, Tuple{+h2, Tuple{+on, Tuple{+md, Tuple{+pc, Tuple{+as, Tuple{+fa, Tuple{_, Tuple{+re, Tuple{+ba, Tuple{+bk, Tuple{_, Tuple{+me, _}}}}}}}}}}}}}}}}}}}}}}}}}}:
      (me, (ba, (ht, (h2, ((%Fs.rel(two) : Bt.Vars.has(ws, G.Rel(), _); re), (on, (bk, (md, (as, (pc, (lo, (fa, (hs, (rd, (r1, (r2, (r3, (r4, (r5, (r6, Unit{}))))))))))))))))))))

def six() -> List<&2, U32>:
  [Ma.Run(), G.Join(), G.Ripe(), G.Fc(), G.Ent(), G.T()]

def last(+kp: L.Sets(), +rs: A.Areas(), +ws: Xs(), +r: L.Room(ws), h: L.Has.all(kp, ws), n: L.Sets.not(kp, six())) -> L.Has.all(kp, L.Puts(V.Un(Gp.Sets(), rs), ws)):
  L.keep(kp, V.Un(Gp.Sets(), rs), six(), ws, r, {==}, {==}, h, n)

def join(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +se: U32, +rv: U32, +vs: Xs(), +zs: Xs(), +he: Bt.Vars.has(zs, G.Ent(), 0), +hf: Bt.Vars.has(zs, G.Fc(), 0), +hj: Bt.Vars.has(zs, G.Join(), 0), +hr: Bt.Vars.has(zs, G.Ripe(), 0), h: L.Has.all(Stay(l, two, tn, b, p, se, rv, vs), zs)) -> L.Has.all(Fin(l, two, tn, b, p, se, rv, vs), zs):
  match h:
    case Tuple{+a1, Tuple{+a2, Tuple{+a3, Tuple{+a4, Tuple{+a5, Tuple{+a6, Tuple{+a7, Tuple{+a8, Tuple{+a9, Tuple{+b1, Tuple{+b2, Tuple{+fa, Tuple{+hs, Tuple{+rd, +more}}}}}}}}}}}}}}:
      (a1, (a2, (a3, (a4, (a5, (a6, (a7, (a8, (a9, (b1, (b2, (fa, (he, (hf, (hj, (hs, (hr, (rd, more))))))))))))))))))

# what is so after the pass. cs: the memory after it
def Rested.at(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +se: U32, +rv: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(Xs(), zs => Gc.And({Me.Code.run(Pa.Pass(), Gr.U(l), 0, 0, vs, bs) == Some{Me.St{zs, cs}} : Out()}, Gc.And(Gc.And(Le.Enough(vs), Gc.And(Bt.Vars.has(zs, Ma.Run(), 0), {List.length(&2, U32, zs) == List.length(&2, U32, vs) : Nat})), L.Has.all(Fin(l, two, tn, b, p, se, rv, vs), zs))))

def from(+l: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +m: Nat, +jo: U32, +se: U32, +rp: U32, +rv: U32, +o: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, h: Hp.Ex(Xs(), ws => Gp.Ends.at(Gr.U(l), vs, bs, cs, Lp.Then(two, l, tn, b, p, m, jo, se, rp, rv, Lr.None.facts(Lw.At(l, two), b, m, Gr.U(l)), Lt.Areas(Y.Halves(two), o)), Lt.Areas(Y.Halves(two), o), ws))) -> Rested.at(l, two, tn, b, p, se, rv, vs, bs, cs):
  match h:
    case Tuple{+ws, Tuple{+hk, Tuple{Tuple{+en, +ln}, +go}}}:
      +rs = Lt.Areas(Y.Halves(two), o)
      +r = {Lp.many(vs, ws, en, ln) : L.Room(ws)}
      +us = V.Un(Gp.Sets(), rs)
      (L.Puts(us, ws), (go, ((en, (L.knows(us, ws, Ma.Run(), 0, r, {==}, {==}), Equal.trans(Nat, List.length(&2, U32, L.Puts(us, ws)), List.length(&2, U32, ws), List.length(&2, U32, vs), Lp.length(us, ws), ln))),
        join(l, two, tn, b, p, se, rv, vs, L.Puts(us, ws), L.knows(us, ws, G.Ent(), 0, r, {==}, {==}), L.knows(us, ws, G.Fc(), 0, r, {==}, {==}), L.knows(us, ws, G.Join(), 0, r, {==}, {==}), L.knows(us, ws, G.Ripe(), 0, r, {==}, {==}),
          last(Stay(l, two, tn, b, p, se, rv, vs), rs, ws, r, sort(l, two, tn, b, p, m, jo, se, rp, rv, o, vs, ws, hk), ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{})))))))))))))))))))))))))

# the same, by the words
def Rested.of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  match i:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa}:
      Hp.Ex(Mm.Buffers, cs => Gc.And(Gp.Two(Y.Halves(two), o, Lw.At(l, two), b, bs, cs), Rested.at(l, two, tn, b, p, se, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), vs, bs, cs)))

def of(i: Lp.Words, +vs: Xs(), +bs: Mm.Buffers, h: Gp.Ends(i, vs, bs)) -> Rested.of(i, vs, bs):
  match i h:
    case Lp.W{+two, +l, +tn, +b, +p, +m, +jo, +se, +rd, +fc, +rp, +f, +r0, +p0, +r1, +p1, +r2, +p2, +r3, +p3, +r4, +p4, +r5, +p5, +r6, +p6, +r7, +p7, +v0, +v1, +v2, +v3, +v4, +v5, +v6, +v7, +w, +hd, +lf, +y, +t, +x, +o, +own, +bw, +e, +xs, +sa} Tuple{+cs, Tuple{+tw, +h0}}:
      (cs, (tw, from(l, two, tn, b, p, m, jo, se, rp, Dl.Results(Gr.U(fc), rd, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7), o, vs, bs, cs, h0)))
