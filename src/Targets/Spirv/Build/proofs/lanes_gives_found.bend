# What a lane reads that gives its work up
# ========================================
#
# As the end of ./lanes_waits_found.bend, which has the words that it reads. LEMMA rested: so the pass ends, with the variables of ./lanes_gives_vars.bend, and its two writes.

import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/start_text.bend as Y
import ./lanes_state.bend as S
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waits.bend as Lw
import ./lanes_takes_on.bend as Tk
import ./lanes_kept_same.bend as Ks
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lx
import ./lanes_left_moves.bend as Lm
import ./lanes_left_reads.bend as Ld
import ./lanes_gives_pass.bend as Gp
import ./lanes_note_areas.bend as Nr
import ./lanes_steps.bend as Ns
import ./lanes_waits_ready.bend as Wr
import ./lanes_gives_vars.bend as Wv
import ./lanes_waits_found.bend as Wf

def Xs() -> Data:
  List<&2, U32>

def Rested(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +id: Nat, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, rv => Hp.Ex(Mm.Buffers, cs => Gc.And(Gp.Two(Y.Halves(two), id, Lw.At(1n+k, two), b, bs, cs), Wv.Rested.at(1n+k, two, tn, b, p, Tk.Val(v, two, 22), rv, vs, bs, cs))))

def ends(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +ks: Ks.Same(bs, cs), +hv: S.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +q: {(Lt.Here(Gr.U(1n+k), w) && lf) == True{} : Bool}, h: Wf.Some.found(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, cs)) -> Rested(k, two, tn, b, p, id, v, vs, bs):
  match h:
    case (+v0, (+v1, (+v2, (+v3, (+v4, (+v5, (+v6, (+v7, (+a, +ts))))))))):
      +i = {Wf.Words(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7) : Lp.Words}
      (D.Readies(8n, 0n, Wr.Eight(v, two, v0, v1, v2, v3, v4, v5, v6, v7), Gr.U(1n+j), Tk.Val(v, two, G.At.ready())), Wv.of(i, vs, bs, Gp.passes(i, vs, bs, hv, Lm.waits(i, vs, bs, cs, ks, a), q)))

# LEMMA
def rested(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +rc: Lx.Record(cs, id, b, y, lf, t), +hv: S.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +q: {(Lt.Here(Gr.U(1n+k), w) && lf) == True{} : Bool}) -> Rested(k, two, tn, b, p, id, v, vs, bs):
  match d fs st:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ha}}, _}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, Tuple{+hi, Tuple{+sp, Tuple{+no, _}}}}}, Tuple{+re, Tuple{+wh, +fine}}}}:
      ends(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, v, vs, bs, cs, ks, hv, q, Wf.found(k, two, tn, b, p, j, f, w, lf, y, t, id, bw, e, xs, sa, vs, cs, v, en, sl, Ld.not.first(k, sl), Fa.sets(k, two, tn, b, p, j, vs, bs, cs, v, ks, hp, vw, a20, a44, d), Nr.fits(ly, cl, cs, id, re, wh, sp), Fa.said(two, b, cs, G.At.pieces(), p, hp), Fa.said(two, b, cs, G.At.free.said(), f, hf), Lm.board(two, 1n+k, b, bw, e, xs, vs, cs, bs, Ks.flip(bs, cs, ks), bo), hw, rc, sm, vw, hs, h8, h17, hi, ly, cl, re, wh, no))
