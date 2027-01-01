# The first lane away from its place: the pass up to Work.start
# ==============================================================
#
# ./lanes_owner_pass.bend asks nothing of the link At.park. Here it is for a lane that parked its place (p), from one list of variables and what the lane reads of its entries (sn, Seens of ./lanes_seen_entries.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/pieces_text.bend as Pt
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_now.bend as N
import ./lanes_owner_opens.bend as Oo
import ./lanes_owner_pass.bend as Po
import ./lanes_owner_start.bend as Lo
import ./lanes_seen_entries.bend as Sn
import ./lanes_state.bend as S

def Xs() -> Data:
  List<&2, U32>

def Start(+two: Nat, +b: Bool, +f: Nat, +k: Nat, +m: U32, +cl: U32, +p: U32, +rd: U32, +lt: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> L.Sets():
  [L.Known{G.Stage(), 9}, L.Known{Ma.Run(), 1}, L.Known{G.Me(), 0}, L.Known{G.Base(), 0}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Aside(), p}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Mode(), m}, L.Known{G.Piece(), Pt.Piece.of(cl)}, L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Fc(), Gr.U(f)}, L.Known{G.Ready(), rd}, L.Known{G.Late.var(), lt}, L.Known{G.Flat(), 0}, L.Known{G.Wish(), 0}, L.Known{G.Fail(), 0}, L.Known{G.T2(), t2}, L.Known{G.U0(), u0}, L.Known{G.FL(), fl}, L.Known{G.FH(), fh}, L.Known{G.Vars(), w}]

# what is known at the start, but the places for entries
def Given(+vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +p: U32, +rd: U32, +lt: U32, +fr: U32) -> Data:
  Gc.And(L.Room(vs), Gc.And(L.Has.all(Start(two, b, f, k, m, cl, p, rd, lt, t2, u0, fl, fh, w), vs), Gc.And(Sw.Small(two), Gc.And(S.View.of(bs, 0n, two, v), Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.class(), cl), Gc.And({U32.is_eq(m, G.Mode.asked()) == False{} : Bool},
    Gc.And(N.Asks.now(bs, two), Gc.And(M.Answered(two, bs), {Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{fr} : Maybe<&2, U32>})))))))))

# the variables behind the first part
def Met(+vs: Xs(), +k: Nat, +fr: U32, +sn: List<&2, D.Seen>, +f: Nat, +rd: U32) -> Xs():
  De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, sn, Gr.U(f), rd))

# STATEMENT. What is left is De.Rest: Work.start, and what the last entry is
def Goal(+vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +p: U32, +rd: U32, +lt: U32, +fr: U32, +sn: List<&2, D.Seen>) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, cs => Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == T.Code(De.Rest(), 0, L.Puts(V.Un(Lo.End.sets(e), Ln.Areas(Ln.Halves(two))), Met(vs, k, fr, sn, f, rd)), cs) : Maybe<&2, Me.St>},
    Gc.And(Gc.And({T.Code(G.Owner.start(), 0, Met(vs, k, fr, sn, f, rd), bs) == Some{Me.St{L.Puts(V.Un(Lo.End.sets(e), Ln.Areas(Ln.Halves(two))), Met(vs, k, fr, sn, f, rd)), cs}} : Maybe<&2, Me.St>}, Nr.Near(kk, Ln.Areas(Ln.Halves(two)), 0, Lo.End.words(e), bs, cs)), Gc.And(Lo.Common(two, bs, cs, Lo.End.mode(e, m)), Lo.End.says(e, 0, Met(vs, k, fr, sn, f, rd), two, bs, cs, m, t2, u0, fl, fh)))))))

def premises(+vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +p: U32, +rd: U32, +lt: U32, +fr: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, g: Given(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr), h: Sn.Seens(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], bs, two, 0n, b, Gr.U(f))) ->
    Po.Premises(0, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, Gr.U(f), rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, U32.from_nat(k), fr):
  match g h:
    case Tuple{+rm, Tuple{Tuple{+s9, Tuple{+run, Tuple{+me, Tuple{+ba, Tuple{+re, Tuple{+tw, Tuple{+ap, Tuple{+bk, Tuple{+mo, Tuple{+pi, Tuple{+en, Tuple{+fo, Tuple{+rr, Tuple{+la, Tuple{+ff, Tuple{+hw, Tuple{+fa, Tuple{+t, Tuple{+u, Tuple{+lo, Tuple{+hi, Tuple{+va, _}}}}}}}}}}}}}}}}}}}}}}, Tuple{+sm, Tuple{+vw, Tuple{+lm, Tuple{+lc, Tuple{+sh, Tuple{+ak, Tuple{+an, +hr}}}}}}}}} Tuple{Tuple{+a0, Tuple{+c0, +t0}}, Tuple{Tuple{+a1, Tuple{+c1, +t1}}, Tuple{Tuple{+a2, Tuple{+c2, +t2}}, Tuple{Tuple{+a3, Tuple{+c3, +t3}}, Tuple{Tuple{+a4, Tuple{+c4, +t4}}, Tuple{Tuple{+a5, Tuple{+c5, +t5}}, Tuple{Tuple{+a6, Tuple{+c6, +t6}}, Tuple{Tuple{+a7, Tuple{+c7, +t7}}, _}}}}}}}}:
      +rl = {Oo.rel(two, vs, re) : Bt.Vars.has(vs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0))}
      ((s9, ((en, (me, (pi, (rl, (ba, (bk, (fo, (rr, (la, Unit{}))))))))), (hr, (Oo.holds(bs, two, 64n, r0, sm, {==}, a0), (Oo.holds(bs, two, 65n, p0, sm, {==}, c0), (Oo.holds(bs, two, 66n, r1, sm, {==}, a1), (Oo.holds(bs, two, 67n, p1, sm, {==}, c1), (Oo.holds(bs, two, 68n, r2, sm, {==}, a2), (Oo.holds(bs, two, 69n, p2, sm, {==}, c2), (Oo.holds(bs, two, 70n, r3, sm, {==}, a3), (Oo.holds(bs, two, 71n, p3, sm, {==}, c3), (Oo.holds(bs, two, 72n, r4, sm, {==}, a4), (Oo.holds(bs, two, 73n, p4, sm, {==}, c4), (Oo.holds(bs, two, 74n, r5, sm, {==}, a5), (Oo.holds(bs, two, 75n, p5, sm, {==}, c5), (Oo.holds(bs, two, 76n, r6, sm, {==}, a6), (Oo.holds(bs, two, 77n, p6, sm, {==}, c6), (Oo.holds(bs, two, 78n, r7, sm, {==}, a7), (Oo.holds(bs, two, 79n, p7, sm, {==}, c7), Unit{}))))))))))))))))))), ((t0, (t1, (t2, (t3, (t4, (t5, (t6, t7))))))), (sm, (rm, ((rl, (ba, (me, (mo, (pi, (t, (u, (lo, (hi, (va, Unit{})))))))))), (vw, (lm, (lc, (Inl{sh}, (ak, an))))))))))

# LEMMA
def pass(+vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +p: U32, +rd: U32, +lt: U32, +fr: U32, sn: List<&2, D.Seen>, g: Given(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr), h: Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(f))) -> Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, sn):
  match sn h:
    case Nil{} e:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Nil{}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Nil{}} Tuple{+g0, e}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Nil{}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Nil{}}} Tuple{+g0, Tuple{+g1, e}}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Nil{}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Nil{}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, e}}}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Nil{}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Nil{}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, e}}}}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Nil{}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Nil{}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, e}}}}}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Nil{}}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Nil{}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, e}}}}}}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Con{D.Seen{r5, p5, v5}, Nil{}}}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Con{D.Seen{+r6, +p6, +v6}, Nil{}}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, e}}}}}}}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Con{D.Seen{r5, p5, v5}, Con{D.Seen{r6, p6, v6}, Nil{}}}}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Con{D.Seen{+r6, +p6, +v6}, Con{D.Seen{+r7, +p7, +v7}, Nil{}}}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, _}}}}}}}}:
      Po.decides.of(0, vs, two, bs, v, m, cl, t2, u0, fl, fh, w, b, Gr.U(f), rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, U32.from_nat(k), fr, premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, g, (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, Unit{}))))))))))
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Con{D.Seen{+r6, +p6, +v6}, Con{D.Seen{+r7, +p7, +v7}, Con{+y, +more}}}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, e}}}}}}}}:
      Empty.absurd(Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, p, rd, lt, fr, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Con{D.Seen{r5, p5, v5}, Con{D.Seen{r6, p6, v6}, Con{D.Seen{r7, p7, v7}, Con{y, more}}}}}}}}}), e)
