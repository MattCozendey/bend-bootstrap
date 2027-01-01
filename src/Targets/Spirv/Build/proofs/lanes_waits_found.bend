# What a lane reads that waits on
# ===============================
#
# ./lanes_left_found.bend, but it keeps the words: Words. The eight places are read as ./lanes_waits_ready.bend takes them. LEMMA rested: so the pass ends, and the variables are those of ./lanes_waits_vars.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_decide_left.bend as Dl
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waits.bend as Lw
import ./lanes_links.bend as Ln
import ./lanes_noted_left.bend as Nd
import ./lanes_takes_on.bend as Tk
import ./lanes_told_entries.bend as Te
import ./lanes_kept_same.bend as Ks
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lx
import ./lanes_left_moves.bend as Lm
import ./lanes_left_reads.bend as Ld
import ./lanes_left_same.bend as Sm
import ./lanes_left_waited.bend as Wd
import ./lanes_note_areas.bend as Nr
import ./lanes_steps.bend as Ns
import ./lanes_waits_ready.bend as Wr
import ./lanes_waits_vars.bend as Wv

def Xs() -> Data:
  List<&2, U32>

def Words(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Lp.Words:
  Lp.W{two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), 1n+j, Tk.Val(v, two, 45), f, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7, w, Lt.Heard.none{}, lf, y, t, 0, id, 0n, bw, e, xs, sa}

def Some.found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, v0 => Hp.Ex(U32, v1 => Hp.Ex(U32, v2 => Hp.Ex(U32, v3 => Hp.Ex(U32, v4 => Hp.Ex(U32, v5 => Hp.Ex(U32, v6 => Hp.Ex(U32, v7 => Gc.And(Lw.Found(Words(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), vs, bs), Wr.Tolds(v, two, bs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7))))))))))

def all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Lx.Record(bs, id, b, y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), t0: Te.Told(v, two, bs, b, Gr.U(1n+j), 0n), t1: Te.Told(v, two, bs, b, Gr.U(1n+j), 1n), t2: Te.Told(v, two, bs, b, Gr.U(1n+j), 2n), t3: Te.Told(v, two, bs, b, Gr.U(1n+j), 3n), t4: Te.Told(v, two, bs, b, Gr.U(1n+j), 4n), t5: Te.Told(v, two, bs, b, Gr.U(1n+j), 5n), t6: Te.Told(v, two, bs, b, Gr.U(1n+j), 6n), t7: Te.Told(v, two, bs, b, Gr.U(1n+j), 7n)) -> Some.found(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs):
  match t0 t1 t2 t3 t4 t5 t6 t7:
    case Tuple{+v0, +a0} Tuple{+v1, +a1} Tuple{+v2, +a2} Tuple{+v3, +a3} Tuple{+v4, +a4} Tuple{+v5, +a5} Tuple{+v6, +a6} Tuple{+v7, +a7}:
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, (((en, (sl, ne)), (ha, ((Ln.fine(two, sm), Lx.fine(two, id, sm, fi)), ((hp, (hf, (Lx.links(two, 1n+k, bs, v, sm, vw), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7)))))))))), (bo, (hw, ((K.le.of_zero(j), h8), (Lx.words(two, 1n+k, bs, v, j, id, b, y, lf, t, sm, vw, h8, h17, hi, hr), Lx.start(two, 1n+k, bs, v, sa, sm, vw, hs))))))))), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7))))))))))))))))

def small(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Se.Small(1n+j):
  K.le.trans(1n+j, 8n, 448n, h, {==})

# LEMMA. cs: the cells of the state
def found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Lx.Record(bs, id, b, y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ly: Rt.Layout, +cs: S.Cells, +re: N.Cells.real(ly, bs, cs), +wh: M.Whole(bs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cs))) -> Some.found(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs):
  all(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, vs, bs, v, en, sl, ne, ha, fi, hp, hf, bo, hw, hr, sm, vw, hs, h8, h17, hi, Te.told(ly, cs, v, two, bs, b, 1n+j, 0n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 1n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 2n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 3n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 4n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 5n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 6n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 7n, re, wh, no, small(j, h8), {==}))

# The end of the pass
# -------------------

def Rested(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, v0 => Hp.Ex(U32, v1 => Hp.Ex(U32, v2 => Hp.Ex(U32, v3 => Hp.Ex(U32, v4 => Hp.Ex(U32, v5 => Hp.Ex(U32, v6 => Hp.Ex(U32, v7 => Gc.And(Wv.Rested(1n+k, two, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, 45), D.Readies(8n, 0n, Wr.Eight(v, two, v0, v1, v2, v3, v4, v5, v6, v7), Gr.U(1n+j), Tk.Val(v, two, G.At.ready())), Gr.U(1n+j), vs, bs), Wr.Tolds(v, two, cs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7))))))))))

def ends(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(bs, cs), +hv: S.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +q: {(Lt.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}, h: Some.found(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, cs)) -> Rested(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs, cs):
  match h:
    case (+v0, (+v1, (+v2, (+v3, (+v4, (+v5, (+v6, (+v7, (+a, +ts))))))))):
      +i = {Words(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7) : Lp.Words}
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, (Wv.of(i, vs, bs, Wd.passes(i, vs, bs, hv, Lm.waits(i, vs, bs, cs, ks, a), q)), ts)))))))))

# LEMMA
def rested(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +rc: Lx.Record(cs, id, b, y, lf, t), +hv: S.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +q: {(Lt.Here(Gr.U(1n+k), w) && lf) == False{} : Bool}) -> Rested(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs, cs):
  match d fs st:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ha}}, _}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, Tuple{+hi, Tuple{+sp, Tuple{+no, _}}}}}, Tuple{+re, Tuple{+wh, +fine}}}}:
      ends(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs, cs, ks, hv, q, found(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, vs, cs, v, en, sl, Ld.not.first(k, sl), Fa.sets(k, two, tn, b, p, j, vs, bs, cs, v, ks, hp, vw, a20, a44, d), Nr.fits(ly, cl, cs, id, re, wh, sp), Fa.said(two, b, cs, G.At.pieces(), p, hp), Fa.said(two, b, cs, G.At.free.said(), f, hf), Lm.board(two, 1n+k, b, bw, e, xs, vs, cs, bs, Ks.flip(bs, cs, ks), bo), hw, rc, sm, vw, hs, h8, h17, hi, ly, cl, re, wh, no))
