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

# The words of a lane that left, when there is a result
# =====================================================
#
# As ./lanes_left_found.bend, when the record that the lane waits for says that it has a value, or never will have one (hd). Then the lane also reads the record of its own work: own, and x is what that says in the bank of this dispatch
# (is it still needed). It rests (Found of ./lanes_left_pass.bend), or it works again (Found of ./lanes_left_again.bend).

def Xs() -> Data:
  List<&2, U32>

# the four words of the record, in the banks of this dispatch. z: what it says of the result
def Record(+bs: Mm.Buffers, +id: Nat, +b: Bool, +z: U32, +y: U32, +lf: Bool, +t: U32) -> Data:
  Gc.And(S.Note.is(bs, id, U32.add(2, Me.Bit(b)), z), Gc.And(S.Note.is(bs, id, U32.add(2, Me.Bit(Bool.not(b))), y), Gc.And(S.Note.is(bs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), S.Note.is(bs, id, U32.add(6, Me.Bit(Bool.not(b))), t))))

# a word of the own record
def note(+bs: Mm.Buffers, +two: Nat, +l: Nat, +id: Nat, +own: Nat, b: Bool, +x: U32, h: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x)) -> V.Holds(3n, U32.add(9, Me.Bit(b)), x, Lg.Rs(Y.Halves(two), id, own), Ln.Start(l, two), bs):
  match b h:
    case True{} h:
      ((%Ls.at.u(own) : {Me.Read(bs, 1, U32.add(_, 10)) == Some{x} : Maybe<&2, U32>}; h), {==})
    case False{} h:
      ((%Ls.at.u(own) : {Me.Read(bs, 1, U32.add(_, 9)) == Some{x} : Maybe<&2, U32>}; h), {==})

# the words of both records, and the pointer to the own one
def back(+two: Nat, +l: Nat, +bs: Mm.Buffers, +id: Nat, +own: Nat, b: Bool, +z: U32, +y: U32, +lf: Bool, +t: U32, +x: U32, +s3: V.Holds(1n, 102, A.Real(A.Ptr{3n, 0}, Lg.Rs(Y.Halves(two), id, own)), Lg.Rs(Y.Halves(two), id, own), Ln.Start(l, two), bs), hr: Record(bs, id, b, z, y, lf, t), hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x)) -> V.All([V.Cell{2n, 2, A.Num{Lt.At0(b, z, y)}}, V.Cell{2n, 3, A.Num{Lt.At0(Bool.not(b), z, y)}}, V.Cell{2n, 6, A.Num{Lt.At0(b, Me.Bit(lf), t)}}, V.Cell{2n, 7, A.Num{Lt.At0(Bool.not(b), Me.Bit(lf), t)}}, V.Cell{1n, G.At.own(), A.Ptr{3n, 0}}, V.Cell{3n, U32.add(9, Me.Bit(b)), A.Num{x}}], Lg.Rs(Y.Halves(two), id, own), Ln.Start(l, two), bs):
  match b hr hx:
    case True{} Tuple{+h2, Tuple{+h3, Tuple{+h6, +h7}}} +hx:
      (Tk.note(bs, two, l, id, 2, y, h3, {==}), (Tk.note(bs, two, l, id, 3, z, h2, {==}), (Tk.note(bs, two, l, id, 6, t, h7, {==}), (Tk.note(bs, two, l, id, 7, Me.Bit(lf), h6, {==}), (s3, (note(bs, two, l, id, own, True{}, x, hx), Unit{}))))))
    case False{} Tuple{+h2, Tuple{+h3, Tuple{+h6, +h7}}} +hx:
      (Tk.note(bs, two, l, id, 2, z, h2, {==}), (Tk.note(bs, two, l, id, 3, y, h3, {==}), (Tk.note(bs, two, l, id, 6, Me.Bit(lf), h6, {==}), (Tk.note(bs, two, l, id, 7, t, h7, {==}), (s3, (note(bs, two, l, id, own, False{}, x, hx), Unit{}))))))

def words(+two: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +j: Nat, +id: Nat, +own: Nat, +b: Bool, +z: U32, +y: U32, +lf: Bool, +t: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +hr: Record(bs, id, b, z, y, lf, t), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x)) -> V.All(X2.Both(1n+j, b, 4, z, y, Me.Bit(lf), t, x), Lg.Rs(Y.Halves(two), id, own), Ln.Start(l, two), bs):
  +s1 = Tk.at(bs, two, l, v, 17n, 17, 4, sm, vw, {==}, h17, {==})
  +s2 = {(%Equal.sym(U32, A.Real(A.Ptr{2n, 0}, Lt.Areas(Y.Halves(two), id)), S.Bytes(id), Tk.ptr(two, id)) : V.Holds(1n, U32.add(62, U32.shln(U32.from_nat(1n+j), 1n)), _, Lt.Areas(Y.Halves(two), id), Ln.Start(l, two), bs);
    Tk.at(bs, two, l, v, Nat.add(64n, Nat.double(j)), U32.add(62, U32.shln(U32.from_nat(1n+j), 1n)), S.Bytes(id), sm, vw, Lf.last(j, h8), (%Lf.last(j, h8) : S.Link.is(v, two, _, S.Bytes(id)); hi), Lf.last.has(two, j, h8))) : V.Holds(1n, U32.add(62, U32.shln(U32.from_nat(1n+j), 1n)), A.Real(A.Ptr{2n, 0}, Lg.Rs(Y.Halves(two), id, own)), Lg.Rs(Y.Halves(two), id, own), Ln.Start(l, two), bs)}
  +s3 = {(%Equal.sym(U32, A.Real(A.Ptr{3n, 0}, Lg.Rs(Y.Halves(two), id, own)), S.Bytes(own), Gr.zero(S.Bytes(own))) : V.Holds(1n, 102, _, Lg.Rs(Y.Halves(two), id, own), Ln.Start(l, two), bs); Tk.at(bs, two, l, v, 102n, 102, S.Bytes(own), sm, vw, {==}, ho, {==})) : V.Holds(1n, 102, A.Real(A.Ptr{3n, 0}, Lg.Rs(Y.Halves(two), id, own)), Lg.Rs(Y.Halves(two), id, own), Ln.Start(l, two), bs)}
  (s1, (s2, back(two, l, bs, id, own, b, z, y, lf, t, x, s3, hr, hx)))

# the areas
def three(+two: Nat, +id: Nat, +own: Nat, h: A.Areas.fine(Ln.Areas(Ln.Halves(two))), +f: A.Area.fits(Nr.Rec(id)), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}) -> A.Areas.fine(Lg.Rs(Y.Halves(two), id, own)):
  (a, ((c, _), (d, _))) = h
  (a, ((c, ({==}, ({==}, Unit{}))), (d, (({==}, ({==}, Unit{})), (f, ((ap, Unit{}), (fo, (Unit{}, Unit{}))))))))

def fine(+two: Nat, +id: Nat, +own: Nat, +sm: Sw.Small(two), +f: A.Area.fits(Nr.Rec(id)), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}) -> A.Areas.fine(Lg.Rs(Y.Halves(two), id, own)):
  +h = {Ln.fine(two, sm) : A.Areas.fine(Ln.Areas(Ln.Halves(two)))}
  three(two, id, own, h, f, fo, ap)

# It rests
# --------

def Some.rests(+l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Lp.Words, i => Gc.And({Ll.Lane(i) == l : Nat}, Lp.Found(i, vs, bs)))

def rest.all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +jo: U32, +se: U32, +rd: U32, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, jo, se, rd, Gr.U(1n+j), rp), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +wt: Lr.Waits(hd, x), t0: Te.Told(v, two, bs, b, Gr.U(1n+j), 0n), t1: Te.Told(v, two, bs, b, Gr.U(1n+j), 1n), t2: Te.Told(v, two, bs, b, Gr.U(1n+j), 2n), t3: Te.Told(v, two, bs, b, Gr.U(1n+j), 3n), t4: Te.Told(v, two, bs, b, Gr.U(1n+j), 4n), t5: Te.Told(v, two, bs, b, Gr.U(1n+j), 5n), t6: Te.Told(v, two, bs, b, Gr.U(1n+j), 6n), t7: Te.Told(v, two, bs, b, Gr.U(1n+j), 7n)) -> Some.rests(1n+k, vs, bs):
  match t0 t1 t2 t3 t4 t5 t6 t7:
    case Tuple{+v0, +a0} Tuple{+v1, +a1} Tuple{+v2, +a2} Tuple{+v3, +a3} Tuple{+v4, +a4} Tuple{+v5, +a5} Tuple{+v6, +a6} Tuple{+v7, +a7}:
      (Lp.W{two, 1n+k, tn, b, p, 1n+j, jo, se, rd, 1n+j, rp, f, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7, w, hd, lf, y, t, x, id, own, bw, e, xs, sa}, ({==}, ((en, (sl, ne)), (ha, ((Ln.fine(two, sm), fine(two, id, own, sm, fi, fo, ap)), ((hp, (hf, (Lf.links(two, 1n+k, bs, v, sm, vw), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7)))))))))), (bo, (hw, (((K.le.of_zero(j), h8), wt), (words(two, 1n+k, bs, v, j, id, own, b, Lt.Heard.word(hd), y, lf, t, x, sm, vw, h8, h17, hi, hr, ho, hx), Lf.start(two, 1n+k, bs, v, sa, sm, vw, hs)))))))))))

# LEMMA. cs: the cells of the state
def rests(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +jo: U32, +se: U32, +rd: U32, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, jo, se, rd, Gr.U(1n+j), rp), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +wt: Lr.Waits(hd, x), +ly: Rt.Layout, +cs: S.Cells, +re: N.Cells.real(ly, bs, cs), +wh: M.Whole(bs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cs))) -> Some.rests(1n+k, vs, bs):
  rest.all(k, two, tn, b, p, j, jo, se, rd, rp, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, bs, v, en, sl, ne, ha, fi, hp, hf, bo, hw, hr, sm, vw, hs, h8, h17, hi, ho, hx, fo, ap, wt, Te.told(ly, cs, v, two, bs, b, 1n+j, 0n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 1n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 2n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 3n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 4n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 5n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 6n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 7n, re, wh, no, Lf.small(j, h8), {==}))

# It works again
# --------------

def Some.works(+l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Lp.Words, i => Hp.Ex(La.Tops, j => Gc.And({Ll.Lane(i) == l : Nat}, La.Found(i, j, vs, bs))))

def work.all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +jo: U32, +se: U32, +rd: U32, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, jo, se, rd, Gr.U(1n+j), rp), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +hg: Bt.Vars.has(vs, G.Goes(), 0), +ha2: Bt.Vars.has(vs, G.Again(), 0), +ft: A.Areas.fine(To.Areas(Y.Halves(two), a)), +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, +s0: {U32.is_ne(sa, 0) == True{} : Bool}, +tw: V.All(To.Words(1n+j, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), Ln.Start(1n+k, two), bs), t0: Te.Told(v, two, bs, b, Gr.U(1n+j), 0n), t1: Te.Told(v, two, bs, b, Gr.U(1n+j), 1n), t2: Te.Told(v, two, bs, b, Gr.U(1n+j), 2n), t3: Te.Told(v, two, bs, b, Gr.U(1n+j), 3n), t4: Te.Told(v, two, bs, b, Gr.U(1n+j), 4n), t5: Te.Told(v, two, bs, b, Gr.U(1n+j), 5n), t6: Te.Told(v, two, bs, b, Gr.U(1n+j), 6n), t7: Te.Told(v, two, bs, b, Gr.U(1n+j), 7n)) -> Some.works(1n+k, vs, bs):
  match t0 t1 t2 t3 t4 t5 t6 t7:
    case Tuple{+v0, +a0} Tuple{+v1, +a1} Tuple{+v2, +a2} Tuple{+v3, +a3} Tuple{+v4, +a4} Tuple{+v5, +a5} Tuple{+v6, +a6} Tuple{+v7, +a7}:
      (Lp.W{two, 1n+k, tn, b, p, 1n+j, jo, se, rd, 1n+j, rp, f, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7, w, hd, lf, y, t, x, id, own, bw, e, xs, sa}, (La.Tops{a, o0, o1, wa, ph}, ({==}, ((en, (sl, ne)), ((ha, (hg, ha2)), ((Ln.fine(two, sm), (fine(two, id, own, sm, fi, fo, ap), ft)), ((hp, (hf, (Lf.links(two, 1n+k, bs, v, sm, vw), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7)))))))))), (bo, (hw, (((K.le.of_zero(j), h8), (nw, nx)), (words(two, 1n+k, bs, v, j, id, own, b, Lt.Heard.word(hd), y, lf, t, x, sm, vw, h8, h17, hi, hr, ho, hx), (Lf.start(two, 1n+k, bs, v, sa, sm, vw, hs), (s0, tw)))))))))))))

# LEMMA. a: where the frames that the lane watches are. o0, o1, wa, ph: the words that Top reads (Tops of ./lanes_left_again.bend)
def works(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +jo: U32, +se: U32, +rd: U32, +rp: U32, +f: U32, +w: U32, +hd: Lt.Heard, +lf: Bool, +y: U32, +t: U32, +x: U32, +id: Nat, +own: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, jo, se, rd, Gr.U(1n+j), rp), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Record(bs, id, b, Lt.Heard.word(hd), y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ho: S.Link.is(v, two, 102, S.Bytes(own)), +hx: S.Note.is(bs, own, U32.add(9, Me.Bit(b)), x), +fo: A.Area.fits(Nr.Rec(own)), +ap: {A.Area.apart(Nr.Rec(id), Nr.Rec(own)) == True{} : Bool}, +a: Nat, +o0: U32, +o1: U32, +wa: A.Val, +ph: A.Val, +hg: Bt.Vars.has(vs, G.Goes(), 0), +ha2: Bt.Vars.has(vs, G.Again(), 0), +ft: A.Areas.fine(To.Areas(Y.Halves(two), a)), +nw: Lg.Now(hd), +nx: {U32.is_ne(x, 0) == False{} : Bool}, +s0: {U32.is_ne(sa, 0) == True{} : Bool}, +tw: V.All(To.Words(1n+j, o0, o1, wa, ph), To.Areas(Y.Halves(two), a), Ln.Start(1n+k, two), bs), +ly: Rt.Layout, +cs: S.Cells, +re: N.Cells.real(ly, bs, cs), +wh: M.Whole(bs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cs))) -> Some.works(1n+k, vs, bs):
  work.all(k, two, tn, b, p, j, jo, se, rd, rp, f, w, hd, lf, y, t, x, id, own, bw, e, xs, sa, vs, bs, v, en, sl, ne, ha, fi, hp, hf, bo, hw, hr, sm, vw, hs, h8, h17, hi, ho, hx, fo, ap, a, o0, o1, wa, ph, hg, ha2, ft, nw, nx, s0, tw, Te.told(ly, cs, v, two, bs, b, 1n+j, 0n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 1n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 2n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 3n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 4n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 5n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 6n, re, wh, no, Lf.small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 7n, re, wh, no, Lf.small(j, h8), {==}))
