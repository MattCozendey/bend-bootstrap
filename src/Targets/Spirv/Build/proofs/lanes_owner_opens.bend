# The first lane decides: from what it has and what the slice says
# ================================================================
#
# `decided` of ./lanes_owner_ends.bend asks for each word of the 8 places for entries by a name of its own, and for each part of the pass the variables again. Here they come from one list of variables and from Seens of
# ./lanes_seen_entries.bend. sn: what the lane reads of the entries.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/assign.bend as As
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/near.bend as Nr
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/decides_text.bend as De
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/owner_gives.bend as Og
import ./lanes_state.bend as S
import ./lanes_links.bend as Ln
import ./lanes_first_writes.bend as Fa
import ./lanes_make_words.bend as Mw
import ./lanes_owner_start.bend as Lo
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/owner_marks.bend as Mk
import ./lanes_owner_pass.bend as Po
import ./lanes_owner_work.bend as Ow
import ./lanes_owner_last.bend as La
import ./lanes_owner_writes.bend as Lw
import ./lanes_now.bend as N
import ./lanes_owner_done.bend as Do
import ./lanes_first_ends.bend as Fe
import ./lanes_asks.bend as Lk
import ./lanes_owner_keeps.bend as Ke
import ./lanes_owner_saved.bend as Sa
import ./lanes_main.bend as Mn
import ./lanes_seen_entries.bend as Sn
import ./lanes_owner_ends.bend as En

def Start(+two: Nat, +b: Bool, +f: Nat, +k: Nat, +m: U32, +cl: U32, +rd: U32, +lt: U32, +rp: U32, +sp: U32, +fx: U32, +wi: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32) -> L.Sets():
  [L.Known{G.Stage(), 9}, L.Known{Ma.Run(), 1}, L.Known{G.Me(), 0}, L.Known{G.Base(), 0}, L.Known{G.Rel(), Gr.U(Sl.Slice.links(two))}, L.Known{Ma.Two(), Gr.U(two)}, L.Known{G.Aside(), 0}, L.Known{G.Bank(), Me.Bit(b)}, L.Known{G.Mode(), m}, L.Known{G.Piece(), Pt.Piece.of(cl)}, L.Known{G.Ent(), U32.from_nat(k)}, L.Known{G.Fc(), Gr.U(f)}, L.Known{G.Ready(), rd}, L.Known{G.Late.var(), lt}, L.Known{G.Ripe(), rp}, L.Known{G.Spec(), sp}, L.Known{G.Flat(), fx}, L.Known{G.Wish(), wi}, L.Known{G.T2(), t2}, L.Known{G.U0(), u0}, L.Known{G.FL(), fl}, L.Known{G.FH(), fh}, L.Known{G.Vars(), w}]

# WHAT IS KNOWN AT THE START, but the places for entries. The names are those of Premises of ./lanes_owner_done.bend
def Given(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32) -> Data:
  Gc.And(L.Room(vs), Gc.And(L.Has.all(Start(two, b, f, k, m, cl, rd, lt, rp, sp, fx, wi, t2, u0, fl, fh, w), vs), Gc.And(Sw.Small(two), Gc.And(Fa.Fit(two), Gc.And(Li.Le(f, 8n), Gc.And({Nat.is_lt(k, 9n) == True{} : Bool}, Gc.And(S.View.of(bs, 0n, two, v), Gc.And(S.Link.is(bs, two, G.At.mode(), m), Gc.And(S.Link.is(bs, two, G.At.class(), cl), Gc.And(Gc.Alt({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool}))), Gc.And(N.Asks.now(bs, two), Gc.And(Mn.Answered(two, bs), Gc.And({Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{fr} : Maybe<&2, U32>}, Gc.And(Bt.Slot.is(bs, two, 0n, 47n, ep), Gc.And(Og.Board(vs, bs, two, b, ep, xs, f, wb), Gc.And(Ar.Areas.fine(La.Ts(two, a)), Gc.And(V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), Gc.And(S.Control.is(bs, G.Reg.start(), sa), Gc.And({U32.is_ne(sa, 0) == True{} : Bool}, {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>})))))))))))))))))))

# STATEMENT. The words are those of Goal of ./lanes_owner_ends.bend
def Goal(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +sn: List<&2, D.Seen>) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, ds => Hp.Ex(Nat, g => Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, cs => Hp.Ex(List<&2, U32>, ws2 => Hp.Ex(Mm.Buffers, es => Gc.And(Gc.And(Fe.Ends(ws2, two, k, Lo.End.mode(e, m), Ow.End.runs(e), b, Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, sn, Gr.U(f), rd), rp, sp), Sa.Saved(two, a, Sa.Kept(z, Ow.End.runs(e), k, D.Readies(8n, 0n, sn, Gr.U(f), rd), rp, sp), Nat.add(f, g), ws2, bs, es)), Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>},
    Gc.And(Gc.And(Nr.Near(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds), Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, sn, Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh)))),
      Gc.And(Gc.And(Gc.And(Gc.And(Do.Count(g, xs), L.Has.all(Ow.Others(e, Pt.Piece.of(cl), fr, wi), ws)), L.Room(ws)), Gc.And({Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, Lw.Wrote(Lw.Last.places(), two, a, cs, es))), Gc.And(L.Has.all(La.Vars(two, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, sn, Gr.U(f), rd), lt, rp, sp, fx, b), ws),
        Gc.Alt(Gc.And({Ow.End.runs(e) == False{} : Bool}, La.Quits(ws, cs, ws2, es)), Gc.And({Ow.End.runs(e) == True{} : Bool}, La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, sn, Gr.U(f), rd), lt, rp, sp, fx, b))))))))))))))))

# Proof
# -----

def rel(+two: Nat, +vs: List<&2, U32>, h: Bt.Vars.has(vs, G.Rel(), Gr.U(Sl.Slice.links(two)))) -> Bt.Vars.has(vs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0)):
  %Equal.sym(U32, U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0), Gr.U(Nat.double(Ln.Halves(two))), Gr.zero(Gr.U(Nat.double(Ln.Halves(two))))) : Bt.Vars.has(vs, G.Rel(), _)
  %Equal.sym(Nat, Nat.double(Ln.Halves(two)), Sl.Slice.links(two), Ln.halves(two)) : Bt.Vars.has(vs, G.Rel(), Gr.U(_))
  h

# a link of the first lane, as a word of the areas
def holds(+bs: Mm.Buffers, +two: Nat, +i: Nat, +x: U32, +sm: Sw.Small(two), +g: {Ar.Has(Do.Rs(two), 1n, Gr.U(i)) == True{} : Bool}, h: Bt.Slot.is(bs, two, 0n, i, x)) -> V.Holds(1n, Gr.U(i), x, Do.Rs(two), 0, bs):
  ((%Equal.sym(U32, Ar.Addr(Do.Rs(two), 0, 1n, Gr.U(i)), Gr.U(Nat.add(Sl.Slice.links(two), i)), Ln.place(two, 0n, Ln.Halves(two), i, Ln.halves(two))) : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h), g)

def premises(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +rm: L.Room(vs), +sm: Sw.Small(two), +fit: Fa.Fit(two), +hf: Li.Le(f, 8n), +hk: {Nat.is_lt(k, 9n) == True{} : Bool}, +vw: S.View.of(bs, 0n, two, v), +lm: S.Link.is(bs, two, G.At.mode(), m), +lc: S.Link.is(bs, two, G.At.class(), cl), +sh: Gc.Alt({U32.is_eq(m, G.Mode.asked()) == False{} : Bool}, Hp.Ex(U32, q => Gc.And(S.Link.is(bs, two, G.At.short(), q), {U32.is_eq(q, 2) == False{} : Bool}))), +ak: N.Asks.now(bs, two), +an: Mn.Answered(two, bs), +hr: {Me.Read(bs, 0, De.Said(Ln.Halves(two), G.At.free.said(), b)) == Some{fr} : Maybe<&2, U32>}, +hz: Bt.Slot.is(bs, two, 0n, 47n, ep), +hb: Og.Board(vs, bs, two, b, ep, xs, f, wb), +gi: Ar.Areas.fine(La.Ts(two, a)), +al: V.All(To.Words(k, o0, o1, wt, po), La.Ts(two, a), 0, bs), +hst: S.Control.is(bs, G.Reg.start(), sa), +hs: {U32.is_ne(sa, 0) == True{} : Bool}, +hx: {Me.Read(bs, 2, 0) == Some{x} : Maybe<&2, U32>}, hv: L.Has.all(Start(two, b, f, k, m, cl, rd, lt, rp, sp, fx, wi, t2, u0, fl, fh, w), vs), h: Sn.Seens(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], bs, two, 0n, b, Gr.U(f))) -> Do.Premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match hv h:
    case Tuple{+s9, Tuple{+run, Tuple{+me, Tuple{+ba, Tuple{+re, Tuple{+tw, Tuple{+ap, Tuple{+bk, Tuple{+mo, Tuple{+pi, Tuple{+en, Tuple{+fo, Tuple{+rr, Tuple{+la, Tuple{+ri, Tuple{+se, Tuple{+ff, Tuple{+hw, Tuple{+t, Tuple{+u, Tuple{+lo, Tuple{+hi, Tuple{+va, _}}}}}}}}}}}}}}}}}}}}}}} Tuple{Tuple{+a0, Tuple{+c0, +t0}}, Tuple{Tuple{+a1, Tuple{+c1, +t1}}, Tuple{Tuple{+a2, Tuple{+c2, +t2}}, Tuple{Tuple{+a3, Tuple{+c3, +t3}}, Tuple{Tuple{+a4, Tuple{+c4, +t4}}, Tuple{Tuple{+a5, Tuple{+c5, +t5}}, Tuple{Tuple{+a6, Tuple{+c6, +t6}}, Tuple{Tuple{+a7, Tuple{+c7, +t7}}, _}}}}}}}}:
      +rl = {rel(two, vs, re) : Bt.Vars.has(vs, G.Rel(), U32.add(Gr.U(Nat.double(Ln.Halves(two))), 0))}
      (((s9, ((en, (me, (pi, (rl, (ba, (bk, (fo, (rr, (la, Unit{}))))))))), (hr, (holds(bs, two, 64n, r0, sm, {==}, a0), (holds(bs, two, 65n, p0, sm, {==}, c0), (holds(bs, two, 66n, r1, sm, {==}, a1), (holds(bs, two, 67n, p1, sm, {==}, c1), (holds(bs, two, 68n, r2, sm, {==}, a2), (holds(bs, two, 69n, p2, sm, {==}, c2), (holds(bs, two, 70n, r3, sm, {==}, a3), (holds(bs, two, 71n, p3, sm, {==}, c3), (holds(bs, two, 72n, r4, sm, {==}, a4), (holds(bs, two, 73n, p4, sm, {==}, c4), (holds(bs, two, 74n, r5, sm, {==}, a5), (holds(bs, two, 75n, p5, sm, {==}, c5), (holds(bs, two, 76n, r6, sm, {==}, a6), (holds(bs, two, 77n, p6, sm, {==}, c6), (holds(bs, two, 78n, r7, sm, {==}, a7), (holds(bs, two, 79n, p7, sm, {==}, c7), Unit{}))))))))))))))))))), ((t0, (t1, (t2, (t3, (t4, (t5, (t6, t7))))))), (sm, (rm, ((rl, (ba, (me, (mo, (pi, (t, (u, (lo, (hi, (va, Unit{})))))))))), (vw, (lm, (lc, (sh, (ak, an)))))))))),
        ((run, (tw, (ap, (ff, (ri, (se, (hw, Unit{}))))))), ((hz, hb), ((fit, (hf, hk)), ((gi, al), (hst, (hs, hx)))))))

def by(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +s0: U32, +mo: En.More(z, vs, bs, xs, f, k, s0), +h: Sn.Seens(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], bs, two, 0n, b, Gr.U(f)), g: Given(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi)) -> Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}]):
  match g:
    case (+rm, (+hv, (+sm, (+fit, (+hf, (+hk, (+vw, (+lm, (+lc, (+sh, (+ak, (+an, (+hr, (+hz, (+hb, (+gi, (+al, (+hst, (+hs, +hx))))))))))))))))))):
      En.decided(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, s0, premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, rm, sm, fit, hf, hk, vw, lm, lc, sh, ak, an, hr, hz, hb, gi, al, hst, hs, hx, hv, h), mo)

# LAW
def at(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +sn: List<&2, D.Seen>, +s0: U32, +mo: En.More(z, vs, bs, xs, f, k, s0), +g: Given(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi), h: Sn.Seens(8n, 0n, sn, bs, two, 0n, b, Gr.U(f))) -> Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, sn):
  match sn h:
    case Nil{} e:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Nil{}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Nil{}} Tuple{+g0, e}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Nil{}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Nil{}}} Tuple{+g0, Tuple{+g1, e}}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Nil{}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Nil{}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, e}}}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Nil{}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Nil{}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, e}}}}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Nil{}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Nil{}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, e}}}}}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Nil{}}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Nil{}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, e}}}}}}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Con{D.Seen{r5, p5, v5}, Nil{}}}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Con{D.Seen{+r6, +p6, +v6}, Nil{}}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, e}}}}}}}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Con{D.Seen{r5, p5, v5}, Con{D.Seen{r6, p6, v6}, Nil{}}}}}}}}), e)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Con{D.Seen{+r6, +p6, +v6}, Con{D.Seen{+r7, +p7, +v7}, Nil{}}}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, +u}}}}}}}}:
      by(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, s0, mo, (g0, (g1, (g2, (g3, (g4, (g5, (g6, (g7, u)))))))), g)
    case Con{D.Seen{+r0, +p0, +v0}, Con{D.Seen{+r1, +p1, +v1}, Con{D.Seen{+r2, +p2, +v2}, Con{D.Seen{+r3, +p3, +v3}, Con{D.Seen{+r4, +p4, +v4}, Con{D.Seen{+r5, +p5, +v5}, Con{D.Seen{+r6, +p6, +v6}, Con{D.Seen{+r7, +p7, +v7}, Con{+y, +more}}}}}}}}} Tuple{+g0, Tuple{+g1, Tuple{+g2, Tuple{+g3, Tuple{+g4, Tuple{+g5, Tuple{+g6, Tuple{+g7, e}}}}}}}}:
      Empty.absurd(Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, Con{D.Seen{r0, p0, v0}, Con{D.Seen{r1, p1, v1}, Con{D.Seen{r2, p2, v2}, Con{D.Seen{r3, p3, v3}, Con{D.Seen{r4, p4, v4}, Con{D.Seen{r5, p5, v5}, Con{D.Seen{r6, p6, v6}, Con{D.Seen{r7, p7, v7}, Con{y, more}}}}}}}}}), e)
