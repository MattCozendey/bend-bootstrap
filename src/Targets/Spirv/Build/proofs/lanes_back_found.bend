# What a lane reads that works again, and what its pass leaves
# ===========================================================
#
# As ./lanes_waits_found.bend, for a lane that left and hears of its offer, and whose own work is still needed. LEMMA found: the words that it reads are those of its slice. LEMMA passes: its pass ends. It writes the link 17 and, in the record of its own
# work, one word that nobody has (Gh.At): what it saves then is as ./lanes_back_save.bend takes it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/top_text.bend as To
import ../../Machine/proofs/work_whole_text.bend as X2
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_decide_left.bend as Dl
import ./lanes_left_again.bend as La
import ./lanes_left_found.bend as Lf
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_links.bend as Ln
import ./lanes_note_areas.bend as Nr
import ./lanes_takes_on.bend as Tk
import ./lanes_told_entries.bend as Te
import ../../Link/proofs/state.bend as Ls
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ./lanes_kept_same.bend as Ks
import ./lanes_left_facts.bend as Fa
import ./lanes_left_moves.bend as Lm
import ./lanes_left_owned.bend as Lo
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/writes.bend as W
import ./lanes_back_pass.bend as Bp
import ./lanes_back_save.bend as Bs
import ./lanes_back_words.bend as Bw
import ./lanes_ghost.bend as Gh
import ./lanes_ready_save.bend as Sv
import ./lanes_steps.bend as Ns
import ./lanes_waits_ready.bend as Wr
import ./lanes_waits_rds.bend as Wds
import ./lanes_left_reads.bend as Ld

def Xs() -> Data:
  List<&2, U32>

def Words(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Lp.Words:
  Lp.W{two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), 1n+j, Tk.Val(v, two, 45), f, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7, w, hd, lf, y, t, x, id, own, bw, e, xs, sa}

def Some.found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +i: La.Tops, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, v0 => Hp.Ex(U32, v1 => Hp.Ex(U32, v2 => Hp.Ex(U32, v3 => Hp.Ex(U32, v4 => Hp.Ex(U32, v5 => Hp.Ex(U32, v6 => Hp.Ex(U32, v7 => Gc.And(La.Found(Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), i, vs, bs), Wr.Tolds(v, two, bs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7))))))))))

def all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Lo.Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +hg: Bt.Vars.has(vs, G.Goes(), 0), +ha2: Bt.Vars.has(vs, G.Again(), 0), +ft: A.Areas.fine(To.Areas(Y.Halves(two), a)), +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, +s0: {U32.is_ne(sa, 0) == True{} : Bool}, +tw: V.All(To.Words(1n+j, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), Ln.Start(1n+k, two), bs), t0: Te.Told(v, two, bs, b, Gr.U(1n+j), 0n), t1: Te.Told(v, two, bs, b, Gr.U(1n+j), 1n), t2: Te.Told(v, two, bs, b, Gr.U(1n+j), 2n), t3: Te.Told(v, two, bs, b, Gr.U(1n+j), 3n), t4: Te.Told(v, two, bs, b, Gr.U(1n+j), 4n), t5: Te.Told(v, two, bs, b, Gr.U(1n+j), 5n), t6: Te.Told(v, two, bs, b, Gr.U(1n+j), 6n), t7: Te.Told(v, two, bs, b, Gr.U(1n+j), 7n)) -> Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, La.Tops{a, o0, o1, wa, ph}, vs, bs):
  match t0 t1 t2 t3 t4 t5 t6 t7:
    case Tuple{+v0, +a0} Tuple{+v1, +a1} Tuple{+v2, +a2} Tuple{+v3, +a3} Tuple{+v4, +a4} Tuple{+v5, +a5} Tuple{+v6, +a6} Tuple{+v7, +a7}:
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, (((en, (sl, ne)), ((ha, (hg, ha2)), ((Ln.fine(two, sm), (Lo.fine(two, id, own, sm, fi, fo, ap), ft)), ((hp, (hf, (Lf.links(two, 1n+k, bs, v, sm, vw), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7)))))))))), (bo, (hw, (((K.le.of_zero(j), h8), (nw, nx)), (Lo.words(two, 1n+k, bs, v, j, id, own, b, Lt.Heard.word(hd), y, lf, t, x, sm, vw, h8, h17, hi, hr, ho, hx), (Lf.start(two, 1n+k, bs, v, sa, sm, vw, hs), (s0, tw)))))))))), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7))))))))))))))))

# LEMMA. cs: the cells of the state
def found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Lo.Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +hg: Bt.Vars.has(vs, G.Goes(), 0), +ha2: Bt.Vars.has(vs, G.Again(), 0), +ft: A.Areas.fine(To.Areas(Y.Halves(two), a)), +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, +s0: {U32.is_ne(sa, 0) == True{} : Bool}, +tw: V.All(To.Words(1n+j, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), Ln.Start(1n+k, two), bs), +ly: Rt.Layout, +cs: S.Cells, +re: N.Cells.real(ly, bs, cs), +wh: M.Whole(bs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cs))) -> Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, La.Tops{a, o0, o1, wa, ph}, vs, bs):
  all(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, bs, v, en, sl, ne, ha, fi, hp, hf, bo, hw, hr, sm, vw, hs, h8, h17, hi, ho, hx, fo, ap, a, o0, o1, wa, ph, hg, ha2, ft, nw, nx, s0, tw, Te.told(ly, cs, v, two, bs, b, 1n+j, 0n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 1n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 2n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 3n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 4n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 5n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 6n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 7n, re, wh, no, Lf.small(j, h8), {==}))

def reads(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +x: U32, +own: Nat, +rc: Lo.Record(cs, id, b, Lt.Heard.word(hd), y, lf, t), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, +i: La.Tops, +tp: Ld.Top(k, two, j, cs, sa, i)) -> Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, i, vs, cs):
  match d fs st i tp:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ha}}, _}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, Tuple{+hi, Tuple{+sp, Tuple{+no, _}}}}}, Tuple{+re, Tuple{+wh, +fine}}}} La.Tops{+a, +o0, +o1, +wa, +ph} Tuple{+ft, Tuple{+s0, +tw}}:
      found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, cs, v, en, sl, Ld.not.first(k, sl), Fa.sets(k, two, tn, b, p, j, vs, bs, cs, v, ks, hp, vw, a20, a44, d), Nr.fits(ly, cl, cs, id, re, wh, sp), Fa.said(two, b, cs, G.At.pieces(), p, hp), Fa.said(two, b, cs, G.At.free.said(), f, hf), Lm.board(two, 1n+k, b, bw, e, xs, vs, cs, bs, Ks.flip(bs, cs, ks), bo), hw, rc, sm, vw, hs, h8, h17, hi, ho, hx, Nr.fits(ly, cl, cs, own, re, wh, so), Nr.apart(ly, cl, id, own, Ld.turned(own, id, ne), fine, sp, so), a, o0, o1, wa, ph, hg, ha, ft, nw, nx, s0, tw, ly, cl, re, wh, no)

# The end of the pass
# -------------------

def Some.passes(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, v0 => Hp.Ex(U32, v1 => Hp.Ex(U32, v2 => Hp.Ex(U32, v3 => Hp.Ex(U32, v4 => Hp.Ex(U32, v5 => Hp.Ex(U32, v6 => Hp.Ex(U32, v7 => Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, c1 => Hp.Ex(Mm.Buffer, d => Gc.And(Gc.And({Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Maybe<&2, Me.St>}, Gc.And({Mm.Buffers.at(c1, 1) == Some{d} : Maybe<&2, Mm.Buffer>}, Bw.Ends(two, 1n+k, cs, c1, d))), Gc.And(Bp.Vars(Bp.Stay(1n+k, two, tn, b, p, 1n+j, Tk.Val(v, two, 21), vs), 1n+j, Gr.U(1n+j), Tk.Val(v, two, 45), Wds.Results(two, j, v, v0, v1, v2, v3, v4, v5, v6, v7), ys), Wr.Tolds(v, two, cs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7))))))))))))))

def then(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +ys: Xs(), +c1: Mm.Buffers, +go: {Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Maybe<&2, Me.St>}, +va: Bp.Vars(Bp.Stay(1n+k, two, tn, b, p, 1n+j, Tk.Val(v, two, 21), vs), 1n+j, Gr.U(1n+j), Tk.Val(v, two, 45), Wds.Results(two, j, v, v0, v1, v2, v3, v4, v5, v6, v7), ys), +ts: Wr.Tolds(v, two, cs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7), h: Hp.Ex(Mm.Buffer, d => Gc.And({Mm.Buffers.at(c1, 1) == Some{d} : Maybe<&2, Mm.Buffer>}, Bw.Ends(two, 1n+k, cs, c1, d)))) -> Some.passes(k, two, tn, b, p, j, v, vs, bs, cs):
  match h:
    case Tuple{+d, +q}:
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, (ys, (c1, (d, ((go, q), (va, ts)))))))))))))

def ends(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +i: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, +tw: Sv.Twin(cs, bs), +sz: Hp.Ex(U32, n => {W.Size(cs, 1) == Some{n} : Maybe<&2, U32>}), +fo: La.Found(Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), i, vs, bs), +ts: Wr.Tolds(v, two, cs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7), h: Bw.Got(Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), i, vs, bs)) -> Some.passes(k, two, tn, b, p, j, v, vs, bs, cs):
  match h:
    case Tuple{+ys, Tuple{+c1, Tuple{+go, Tuple{Tuple{+l1, +kn}, +va}}}}:
      then(k, two, tn, b, p, j, v, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, ys, c1, go, va, ts, Bw.passed(Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), i, vs, bs, ys, c1, cs, tw, fo, go, kn, l1, sz))

# Top writes the number of the entries, and no words that it keeps, as they are
def New(+k: Nat, +j: Nat, i: La.Tops) -> Data:
  match i:
    case La.Tops{_, +o0, +o1, _, _}:
      Gc.And({o0 == U32.from_nat(1n+j) : U32}, {o1 == To.Keeps(Gr.U(1n+k), G.Mode.none()) : U32})

def new(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, i: La.Tops, n: New(k, j, i)) -> Bw.New(Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), i):
  match i n:
    case La.Tops{_, _, _, _, _} Tuple{a, b}:
      (a, b)

def found.ends(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +i: La.Tops, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +tw: Sv.Twin(cs, bs), +ks: Ks.Same(bs, cs), +sz: Hp.Ex(U32, n => {W.Size(cs, 1) == Some{n} : Maybe<&2, U32>}), +hv: S.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), n: New(k, j, i), h: Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, i, vs, cs)) -> Some.passes(k, two, tn, b, p, j, v, vs, bs, cs):
  match h:
    case Tuple{+v0, Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+v7, Tuple{+a, +ts}}}}}}}}}:
      +q = {Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7) : Lp.Words}
      +fo = {Lm.works(q, i, vs, bs, cs, ks, a) : La.Found(q, i, vs, bs)}
      ends(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, i, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, tw, sz, fo, ts, Bw.got(q, i, vs, bs, new(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7, i, n), Bp.writes(q, i, vs, bs, hv, fo)))
