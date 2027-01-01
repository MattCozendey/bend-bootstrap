# What a lane reads that gives its own work up, and what its pass leaves
# ======================================================================
#
# As ./lanes_back_found.bend, for a lane that left and hears of its offer, while its own record says that nobody waits for its work. LEMMA reads: the words that it reads are those of its slice. LEMMA passes: its pass ends with Run 0 and Fail 1, and it
# writes the link 17 and words that nobody has.

import Base
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Machine/group.bend as G
import ../../Machine/impl.bend as Ma
import ../../Machine/proofs/areas.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/leave_end_text.bend as Lt
import ../../Machine/proofs/left_goes.bend as Lg
import ../../Machine/proofs/left_rests.bend as Lr
import ../../Machine/proofs/lens.bend as Le
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/passes.bend as Pa
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/writes.bend as W
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_decide_left.bend as Dl
import ./lanes_ghost.bend as Gh
import ./lanes_gone_pass.bend as Gp
import ./lanes_gone_words.bend as Gw
import ./lanes_kept_same.bend as Ks
import ./lanes_left_facts.bend as Fa
import ./lanes_left_found.bend as Lf
import ./lanes_left_moves.bend as Lm
import ./lanes_left_owned.bend as Lo
import ./lanes_left_pass.bend as Lp
import ./lanes_left_reads.bend as Ld
import ./lanes_links.bend as Ln
import ./lanes_main.bend as M
import ./lanes_note_areas.bend as Nr
import ./lanes_now.bend as N
import ./lanes_ready_save.bend as Sv
import ./lanes_state.bend as S
import ./lanes_steps.bend as Ns
import ./lanes_takes_on.bend as Tk
import ./lanes_told_entries.bend as Te
import ./lanes_waits_ready.bend as Wr

def Xs() -> Data:
  List<&2, U32>


def Words(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32) -> Lp.Words:
  Lp.W{two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), 1n+j, Tk.Val(v, two, 45), f, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7, w, hd, lf, y, t, x, id, own, bw, e, xs, sa}


def Some.found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, v0 => Hp.Ex(U32, v1 => Hp.Ex(U32, v2 => Hp.Ex(U32, v3 => Hp.Ex(U32, v4 => Hp.Ex(U32, v5 => Hp.Ex(U32, v6 => Hp.Ex(U32, v7 => Gc.And(Lp.Found(Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), vs, bs), Wr.Tolds(v, two, bs, b, Gr.U(1n+j), v0, v1, v2, v3, v4, v5, v6, v7))))))))))


def waits(hd: Lt.Heard, +x: U32, +n: {U32.is_ne(x, 0) == True{} : Bool}) -> Lr.Waits(hd, x):
  match hd:
    case Lt.Heard.none{}:
      Unit{}
    case Lt.Heard.value{}:
      n
    case Lt.Heard.never{}:
      n

def all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Lo.Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}, t0: Te.Told(v, two, bs, b, Gr.U(1n+j), 0n), t1: Te.Told(v, two, bs, b, Gr.U(1n+j), 1n), t2: Te.Told(v, two, bs, b, Gr.U(1n+j), 2n), t3: Te.Told(v, two, bs, b, Gr.U(1n+j), 3n), t4: Te.Told(v, two, bs, b, Gr.U(1n+j), 4n), t5: Te.Told(v, two, bs, b, Gr.U(1n+j), 5n), t6: Te.Told(v, two, bs, b, Gr.U(1n+j), 6n), t7: Te.Told(v, two, bs, b, Gr.U(1n+j), 7n)) -> Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, vs, bs):
  match t0 t1 t2 t3 t4 t5 t6 t7:
    case Tuple{+v0, +a0} Tuple{+v1, +a1} Tuple{+v2, +a2} Tuple{+v3, +a3} Tuple{+v4, +a4} Tuple{+v5, +a5} Tuple{+v6, +a6} Tuple{+v7, +a7}:
      (v0, (v1, (v2, (v3, (v4, (v5, (v6, (v7, (((en, (sl, ne)), (ha, ((Ln.fine(two, sm), Lo.fine(two, id, own, sm, fi, fo, ap)), ((hp, (hf, (Lf.links(two, 1n+k, bs, v, sm, vw), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7)))))))))), (bo, (hw, (((K.le.of_zero(j), h8), waits(hd, x, nx)), (Lo.words(two, 1n+k, bs, v, j, id, own, b, Lt.Heard.word(hd), y, lf, t, x, sm, vw, h8, h17, hi, hr, ho, hx), Lf.start(two, 1n+k, bs, v, sa, sm, vw, hs))))))))), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7))))))))))))))))


def found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, Tk.Val(v, two, 21), Tk.Val(v, two, 22), Tk.Val(v, two, G.At.ready()), Gr.U(1n+j), Tk.Val(v, two, 45)), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Lo.Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}, +ly: Rt.Layout, +cs: S.Cells, +re: N.Cells.real(ly, bs, cs), +wh: M.Whole(bs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cs))) -> Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, vs, bs):
  all(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, bs, v, en, sl, ne, ha, fi, hp, hf, bo, hw, hr, sm, vw, hs, h8, h17, hi, ho, hx, fo, ap, nw, nx, Te.told(ly, cs, v, two, bs, b, 1n+j, 0n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 1n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 2n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 3n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 4n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 5n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 6n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 7n, re, wh, no, Lf.small(j, h8), {==}))


def reads(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +f: U32, +w: U32, +j: Nat, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +lf: Bool, +t: U32, +y: U32, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v: Mm.Buffers, +ly: Rt.Layout, +cl: S.Cells, +ks: Ks.Same(bs, cs), +d: Fa.Decided(k, two, tn, b, vs, bs), +fs: Fa.First(two, b, cs, p, f, w), +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +st: Ld.Stands(k, two, j, id, cs, v, ly, cl), +hd: Lt.Heard, +x: U32, +own: Nat, +rc: Lo.Record(cs, id, b, Lt.Heard.word(hd), y, lf, t), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(cs, own, U32.add(9, Me.Bit(b)), x), +so: Gc.Spots.has(N.Cells.notes(cl), own, S.Record.words()), +ne: {Nat.is_eq(own, id) == False{} : Bool}, +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}) -> Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, vs, cs):
  match d fs st:
    case Tuple{Tuple{+en, Tuple{+sl, +sm}}, Tuple{_, Tuple{Tuple{_, Tuple{+hg, +ha}}, _}}} Tuple{+hp, Tuple{+hf, +hw}} Tuple{+vw, Tuple{Tuple{Tuple{+h8, +h17}, Tuple{Tuple{+a20, +a44}, Tuple{+hi, Tuple{+sp, Tuple{+no, _}}}}}, Tuple{+re, Tuple{+wh, +fine}}}}:
      found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, cs, v, en, sl, Ld.not.first(k, sl), Fa.sets(k, two, tn, b, p, j, vs, bs, cs, v, ks, hp, vw, a20, a44, d), Nr.fits(ly, cl, cs, id, re, wh, sp), Fa.said(two, b, cs, G.At.pieces(), p, hp), Fa.said(two, b, cs, G.At.free.said(), f, hf), Lm.board(two, 1n+k, b, bw, e, xs, vs, cs, bs, Ks.flip(bs, cs, ks), bo), hw, rc, sm, vw, hs, h8, h17, hi, ho, hx, Nr.fits(ly, cl, cs, own, re, wh, so), Nr.apart(ly, cl, id, own, Ld.turned(own, id, ne), fine, sp, so), nw, nx, ly, cl, re, wh, no)


# The end of the pass
# -------------------

def Some.passes(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers) -> Data:
  Hp.Ex(U32, rv => Hp.Ex(Xs(), ys => Hp.Ex(Mm.Buffers, c1 => Hp.Ex(Mm.Buffer, d => Gc.And(Gc.And({Me.Code.run(Pa.Pass(), Gr.U(1n+k), 0, 0, vs, bs) == Some{Me.St{ys, c1}} : Maybe<&2, Me.St>}, {Mm.Buffers.at(c1, 1) == Some{d} : Maybe<&2, Mm.Buffer>}),
    Gc.And(Gc.And(Gw.Went(5, two, 1n+k, Gh.At(cs, d), c1), Gh.Only(cs, Gh.At(cs, d))), Gc.And(L.Has.all(Gp.Stay(1n+k, two, tn, b, p, 1n+j, rv, vs), ys), Gc.And(Bt.Vars.has(ys, Ma.Run(), 0), Bt.Vars.has(ys, G.Fail(), 1)))))))))

def ends(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +v0: U32, +v1: U32, +v2: U32, +v3: U32, +v4: U32, +v5: U32, +v6: U32, +v7: U32, h: Gw.Got(Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7), vs, bs, cs)) -> Some.passes(k, two, tn, b, p, j, vs, bs, cs):
  match h:
    case Tuple{+ys, Tuple{+c1, Tuple{+go, Tuple{+va, Tuple{+d, Tuple{+at, +en}}}}}}:
      (Dl.Results(Gr.U(1n+j), Tk.Val(v, two, G.At.ready()), Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7), (ys, (c1, (d, ((go, at), (en, va))))))

# LEMMA. cs: the cells of the state
def passes(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +v: Mm.Buffers, +vs: Xs(), +bs: Mm.Buffers, +cs: Mm.Buffers, +tw: Sv.Twin(cs, bs), +ks: Ks.Same(bs, cs), +sz: Hp.Ex(U32, n => {W.Size(cs, 1) == Some{n} : Maybe<&2, U32>}), +hv: Bt.Vars.has(vs, G.Vars(), Ns.D(vs, G.Vars())), +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == True{} : Bool}, h: Some.found(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, vs, cs)) -> Some.passes(k, two, tn, b, p, j, vs, bs, cs):
  match h:
    case Tuple{+v0, Tuple{+v1, Tuple{+v2, Tuple{+v3, Tuple{+v4, Tuple{+v5, Tuple{+v6, Tuple{+v7, Tuple{+fo, _}}}}}}}}}:
      +q = {Words(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, v0, v1, v2, v3, v4, v5, v6, v7) : Lp.Words}
      ends(k, two, tn, b, p, j, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, v, vs, bs, cs, v0, v1, v2, v3, v4, v5, v6, v7, Gw.got(q, vs, bs, cs, tw, (hv, ((nw, nx), Lm.rests(q, vs, bs, cs, ks, fo))), sz))
