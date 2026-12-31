# The first lane has decided: all that is known then
# ==================================================
#
# ./lanes_owner_done.bend (the run of the pass) with ./lanes_owner_saved.bend (what it saves then).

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

def Xs() -> Data:
  List<&2, U32>

# what is known besides: the machine and Join, that nothing failed, and the status. All entries that the lane may give away are there
def More(+z: Sa.Rests, +vs: Xs(), +bs: Mm.Buffers, +xs: Xs(), +f: Nat, +k: Nat, +s0: U32) -> Data:
  Gc.And(Sa.Has(z, vs), Gc.And(Bt.Vars.has(vs, G.Fail(), 0), Gc.And(Gc.And(S.Control.is(bs, 0, s0), {U32.is_eq(s0, 6) == False{} : Bool}), Li.Le(Nat.add(f, As.Gives(xs, 0n)), k))))

# The status after Owner.start
# ----------------------------

def Status(+ds: Mm.Buffers) -> Data:
  Hp.Ex(U32, s => Gc.And(S.Control.is(ds, 0, s), {U32.is_eq(s, 6) == False{} : Bool}))

def status.near(+e: Lo.End, +two: Nat, +kk: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +s0: U32, +sm: Sw.Small(two), +n: Nr.Near(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds), +h: S.Control.is(bs, 0, s0), +ne: {U32.is_eq(s0, 6) == False{} : Bool}, +fr: La.Control.free(e, two, 0)) -> Status(ds):
  (s0, (Equal.trans(Maybe<&2, U32>, Me.Read(ds, 0, 0), Me.Read(bs, 0, 0), Some{s0}, K.p2.fst({Me.Read(ds, 0, 0) == Me.Read(bs, 0, 0) : Maybe<&2, U32>}, {W.Size(ds, 0) == W.Size(bs, 0) : Maybe<&2, U32>}, Nr.kept(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds, Ln.fine(two, sm), 0, 0, Mw.misses(Lo.End.words(e), 0n, 0, Do.Rs(two), Ln.fine(two, sm), {==}, {==}, fr), n)), h), ne))

def status.said(how: Lk.How, +bs: Mm.Buffers, +ds: Mm.Buffers, +p: U32, +ba: U32, +cl: U32, +many: U32, h: Lk.How.said(how, bs, ds, p, ba, cl, many)) -> Status(ds):
  match how h:
    case Lk.How.fits{} Tuple{a, _}:
      (0, (a, {==}))
    case Lk.How.less{_} Tuple{a, _}:
      (0, (a, {==}))
    case Lk.How.again{_} Tuple{a, _}:
      (4, (a, {==}))
    case Lk.How.off{_} Tuple{a, _}:
      (0, (a, {==}))

def status(e: Lo.End, +two: Nat, +kk: Nat, +vs: Xs(), +bs: Mm.Buffers, +ds: Mm.Buffers, +m: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +s0: U32, +sm: Sw.Small(two), +n: Nr.Near(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds), +h: S.Control.is(bs, 0, s0), +ne: {U32.is_eq(s0, 6) == False{} : Bool}, s: Lo.End.says(e, 0, vs, two, bs, ds, m, t2, u0, fl, fh)) -> Status(ds):
  match e s:
    case Lo.End.plain{} _:
      status.near(Lo.End.plain{}, two, kk, bs, ds, s0, sm, n, h, ne, {==})
    case Lo.End.many{+a, +b, +c, +d, +x, +y} _:
      status.near(Lo.End.many{a, b, c, d, x, y}, two, kk, bs, ds, s0, sm, n, h, ne, {==})
    case Lo.End.asked{+how, +cl} Tuple{_, Tuple{+p, Tuple{+ba, Tuple{+many, Tuple{+le, Tuple{+q, Tuple{_, Tuple{_, Tuple{t, _}}}}}}}}}:
      status.said(how, bs, ds, p, ba, cl, many, t)

# STATEMENT. The run, and what is so after it. The words are those of Goal of ./lanes_owner_done.bend. z: what the pass does not change
def Goal(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32) -> Data:
  Hp.Ex(Lo.End, e => Hp.Ex(Nat, kk => Hp.Ex(Mm.Buffers, ds => Hp.Ex(Nat, g => Hp.Ex(List<&2, U32>, ws => Hp.Ex(Mm.Buffers, cs => Hp.Ex(List<&2, U32>, ws2 => Hp.Ex(Mm.Buffers, es => Gc.And(Gc.And(Fe.Ends(ws2, two, k, Lo.End.mode(e, m), Ow.End.runs(e), b, Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), rp, sp), Sa.Saved(two, a, Sa.Kept(z, Ow.End.runs(e), k, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), rp, sp), Nat.add(f, g), ws2, bs, es)), Gc.And({Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>},
    Gc.And(Gc.And(Nr.Near(kk, Do.Rs(two), 0, Lo.End.words(e), bs, ds), Gc.And(Lw.Wrote(Lw.Start.places(), two, a, bs, ds), Gc.And(Lo.Common(two, bs, ds, Lo.End.mode(e, m)), Lo.End.says(e, 0, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), two, bs, ds, m, t2, u0, fl, fh)))),
      Gc.And(Gc.And(Gc.And(Gc.And(Do.Count(g, xs), L.Has.all(Ow.Others(e, Pt.Piece.of(cl), fr, wi), ws)), L.Room(ws)), Gc.And({Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, Lw.Wrote(Lw.Last.places(), two, a, cs, es))), Gc.And(L.Has.all(La.Vars(two, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b), ws),
        Gc.Alt(Gc.And({Ow.End.runs(e) == False{} : Bool}, La.Quits(ws, cs, ws2, es)), Gc.And({Ow.End.runs(e) == True{} : Bool}, La.Tops(ws, cs, ws2, es, two, a, o0, o1, wt, x, k, Lo.End.mode(e, m), Ow.End.runs(e), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b))))))))))))))))

def count.le(+g: Nat, +f: Nat, +k: Nat, +xs: Xs(), +hf: Li.Le(Nat.add(f, As.Gives(xs, 0n)), k), h: Do.Count(g, xs)) -> Li.Le(Nat.add(f, g), k):
  match h:
    case Inl{+e}:
      %Equal.sym(Nat, g, 0n, e) : Li.Le(Nat.add(f, _), k)
      %Equal.sym(Nat, Nat.add(f, 0n), f, K.add.zero(f)) : Li.Le(_, k)
      K.le.trans(f, Nat.add(f, As.Gives(xs, 0n)), k, K.le.add(f, As.Gives(xs, 0n)), hf)
    case Inr{+e}:
      %Equal.sym(Nat, g, As.Gives(xs, 0n), e) : Li.Le(Nat.add(f, _), k)
      hf

def le.eight(+k: Nat, h: {Nat.is_lt(k, 9n) == True{} : Bool}) -> Li.Le(k, 8n):
  K.lt.le(k, 9n, h)

# with the status
def with.status(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +e: Lo.End, +kk: Nat, +ds: Mm.Buffers, +g: Nat, +ws: List<&2, U32>, +cs: Mm.Buffers, +ws2: List<&2, U32>, +es: Mm.Buffers, +s0: U32, +mo: More(z, vs, bs, xs, f, k, s0), +hs9: Bt.Vars.has(vs, G.Stage(), 9), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +k8: Li.Le(k, 8n), +hk: Li.Le(Nat.add(f, g), k), +hz: Sa.Has(z, vs), +hl: Bt.Vars.has(vs, G.Fail(), 0),
    +run: {Me.Code.run(Pa.Pass(), 0, 0, 0, vs, bs) == Some{Me.St{ws2, es}} : Maybe<&2, Me.St>}, +w1: Lw.Wrote(Lw.Start.places(), two, a, bs, ds), +mk: {Bt.Marked(g, f, ds, two, 0n) == Some{cs} : Maybe<&2, Mm.Buffers>}, +w3: Lw.Wrote(Lw.Last.places(), two, a, cs, es), +en: Fe.Ends(ws2, two, k, Lo.End.mode(e, m), Ow.End.runs(e), b, Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), rp, sp), x: Status(ds)) -> Sa.Saved(two, a, Sa.Kept(z, Ow.End.runs(e), k, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), rp, sp), Nat.add(f, g), ws2, bs, es):
  match x:
    case (+s, (+h, +ne)):
      Sa.saved(z, Ow.End.runs(e), two, a, f, g, k, Lo.End.mode(e, m), b, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), rp, sp, ws2, bs, v, ds, cs, es, s, sm, vw, K.p2.snd(Bt.Vars.has(ws2, G.Me(), 0), Bt.Vars.has(ws2, G.Aside(), 0), Ke.home(0, vs, bs, ws2, es, run, hs9, hm, ha)), Ke.keeps(G.Fail(), 0, 0, vs, bs, ws2, es, {==}, run, hs9, hm, ha, hl), Sa.keeps(z, vs, bs, ws2, es, run, hs9, hm, ha, hz), h, ne, hk, k8, w1, mk, w3, en)

def got(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +s0: U32, +mo: More(z, vs, bs, xs, f, k, s0), +hs9: Bt.Vars.has(vs, G.Stage(), 9), +hm: Bt.Vars.has(vs, G.Me(), 0), +ha: Bt.Vars.has(vs, G.Aside(), 0), +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +k8: Li.Le(k, 8n), mo1: More(z, vs, bs, xs, f, k, s0), h: Do.Goal(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi)) -> Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match mo1 h:
    case Tuple{+hz, Tuple{+hl, Tuple{Tuple{+st, +ne}, +hg}}} Tuple{+e, Tuple{+kk, Tuple{+ds, Tuple{+g, Tuple{+ws, Tuple{+cs, Tuple{+ws2, Tuple{+es, Tuple{+run, Tuple{Tuple{+n, Tuple{+w1, Tuple{+cm, +sy}}}, Tuple{Tuple{Tuple{Tuple{+cg, +ot}, +rm}, Tuple{+mk, +w3}}, Tuple{+hv, +alt}}}}}}}}}}}}:
      +hk = {count.le(g, f, k, xs, hg, cg) : Li.Le(Nat.add(f, g), k)}
      +en = {Fe.ends(Ow.End.runs(e), ws, cs, ws2, es, two, a, o0, o1, wt, x, k, Lo.End.mode(e, m), Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), lt, rp, sp, fx, b, rm, hv, alt) : Fe.Ends(ws2, two, k, Lo.End.mode(e, m), Ow.End.runs(e), b, Gr.U(Nat.add(f, g)), D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd), rp, sp)}
      (e, (kk, (ds, (g, (ws, (cs, (ws2, (es, ((en, with.status(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, e, kk, ds, g, ws, cs, ws2, es, s0, mo, hs9, hm, ha, sm, vw, k8, hk, hz, hl, run, w1, mk, w3, en, status(e, two, kk, De.Met(vs, U32.from_nat(k), fr, D.Readies(8n, 0n, [D.Seen{r0, p0, v0}, D.Seen{r1, p1, v1}, D.Seen{r2, p2, v2}, D.Seen{r3, p3, v3}, D.Seen{r4, p4, v4}, D.Seen{r5, p5, v5}, D.Seen{r6, p6, v6}, D.Seen{r7, p7, v7}], Gr.U(f), rd)), bs, ds, m, t2, u0, fl, fh, s0, sm, n, st, ne, sy))), (run, ((n, (w1, (cm, sy))), ((((cg, ot), rm), (mk, w3)), (hv, alt)))))))))))))

def Firsts(+vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +k: Nat) -> Data:
  Gc.And(Gc.And(Bt.Vars.has(vs, G.Stage(), 9), Gc.And(Bt.Vars.has(vs, G.Me(), 0), Bt.Vars.has(vs, G.Aside(), 0))), Gc.And(Gc.And(Sw.Small(two), S.View.of(bs, 0n, two, v)), {Nat.is_lt(k, 9n) == True{} : Bool}))

def firsts(+vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, h: Do.Premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi)) -> Firsts(vs, bs, v, two, k):
  match h:
    case (((+s9, ((_, (+me, _)), _)), (_, (+sm, (_, (_, (+vw, _)))))), ((_, (_, (+ap, _))), (_, ((_, (_, +hk)), _)))):
      ((s9, (me, ap)), ((sm, vw), hk))

def decided.of(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +s0: U32, +p: Do.Premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi), +mo: More(z, vs, bs, xs, f, k, s0), h: Firsts(vs, bs, v, two, k)) -> Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  match h:
    case ((+s9, (+me, +ap)), ((+sm, +vw), +hk)):
      got(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, s0, mo, s9, me, ap, sm, vw, le.eight(k, hk), mo, Do.done.of(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, p))

# LAW
def decided(+z: Sa.Rests, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +m: U32, +cl: U32, +t2: U32, +u0: U32, +fl: U32, +fh: U32, +w: U32, +b: Bool, +f: Nat, +k: Nat, +rd: U32, +lt: U32, +r0: U32, +p0: U32, +r1: U32, +p1: U32, +r2: U32, +p2: U32, +r3: U32, +p3: U32, +r4: U32, +p4: U32, +r5: U32, +p5: U32, +r6: U32, +p6: U32, +r7: U32, +p7: U32, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +fr: U32, +fx: U32, +rp: U32, +sp: U32, +ep: U32, +xs: List<&2, U32>, +wb: U32, +a: Nat, +o0: U32, +o1: U32, +wt: Ar.Val, +po: Ar.Val, +sa: U32, +x: U32, +wi: U32, +s0: U32, +p: Do.Premises(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi), +mo: More(z, vs, bs, xs, f, k, s0)) -> Goal(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi):
  decided.of(z, vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, s0, p, mo, firsts(vs, bs, v, two, m, cl, t2, u0, fl, fh, w, b, f, k, rd, lt, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5, p5, r6, p6, r7, p7, v0, v1, v2, v3, v4, v5, v6, v7, fr, fx, rp, sp, ep, xs, wb, a, o0, o1, wt, po, sa, x, wi, p))
