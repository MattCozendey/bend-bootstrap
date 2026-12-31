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
import ./lanes_left_law.bend as Ll
import ./lanes_left_pass.bend as Lp
import ./lanes_left_waits.bend as Lw
import ./lanes_links.bend as Ln
import ./lanes_noted_left.bend as Nd
import ./lanes_takes_on.bend as Tk
import ./lanes_told_entries.bend as Te

# The words of a lane that left, when there is no result
# ======================================================
#
# From what the state says of the slice of the lane (Left) to all that its pass reads (Found of ./lanes_left_waits.bend). The lane is 1 + k, and has 1 + j entries. v: what it sees of its slice. id: the record that it waits for.

def Xs() -> Data:
  List<&2, U32>

# WHAT BOTH CASES HAVE: the task is there (N.Task.leaves), or it is not there any more (N.Lane.gone)
def Left(+bs: Mm.Buffers, +v: Mm.Buffers, +two: Nat, +notes: List<&2, Gc.Spot>, +j: Nat, +id: Nat) -> Data:
  Gc.And(Gc.And(Gc.Le(1n+j, 8n), S.Link.is(v, two, 17, 4)), Gc.And(Gc.And(S.Link.is(v, two, 20, Gr.U(1n+j)), S.Link.is(v, two, 44, Gr.U(1n+j))), Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)),
    Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Gc.And(N.Entries.noted(1n+j, 0n, v, two, notes), Gc.And(N.Flag.right(bs, id, 6), N.Flag.right(bs, id, 7)))))))

# the four words of the record, in the banks of this dispatch: nothing is there
def Record(+bs: Mm.Buffers, +id: Nat, +b: Bool, +y: U32, +lf: Bool, +t: U32) -> Data:
  Gc.And(S.Note.is(bs, id, U32.add(2, Me.Bit(b)), 0), Gc.And(S.Note.is(bs, id, U32.add(2, Me.Bit(Bool.not(b))), y), Gc.And(S.Note.is(bs, id, U32.add(6, Me.Bit(b)), Me.Bit(lf)), S.Note.is(bs, id, U32.add(6, Me.Bit(Bool.not(b))), t))))

def four(+two: Nat, +l: Nat, +bs: Mm.Buffers, +id: Nat, b: Bool, +y: U32, +lf: Bool, +t: U32, h: Record(bs, id, b, y, lf, t)) -> V.All([V.Cell{2n, 2, A.Num{Lt.At0(b, 0, y)}}, V.Cell{2n, 3, A.Num{Lt.At0(Bool.not(b), 0, y)}}, V.Cell{2n, 6, A.Num{Lt.At0(b, Me.Bit(lf), t)}}, V.Cell{2n, 7, A.Num{Lt.At0(Bool.not(b), Me.Bit(lf), t)}}], Lt.Areas(Y.Halves(two), id), Ln.Start(l, two), bs):
  match b h:
    case True{} Tuple{+h2, Tuple{+h3, Tuple{+h6, +h7}}}:
      (Tk.note(bs, two, l, id, 2, y, h3, {==}), (Tk.note(bs, two, l, id, 3, 0, h2, {==}), (Tk.note(bs, two, l, id, 6, t, h7, {==}), (Tk.note(bs, two, l, id, 7, Me.Bit(lf), h6, {==}), Unit{}))))
    case False{} Tuple{+h2, Tuple{+h3, Tuple{+h6, +h7}}}:
      (Tk.note(bs, two, l, id, 2, 0, h2, {==}), (Tk.note(bs, two, l, id, 3, y, h3, {==}), (Tk.note(bs, two, l, id, 6, Me.Bit(lf), h6, {==}), (Tk.note(bs, two, l, id, 7, t, h7, {==}), Unit{}))))

# the place of the last entry
def last(j: Nat, h: Gc.Le(1n+j, 8n)) -> {Gr.U(Nat.add(64n, Nat.double(j))) == U32.add(62, U32.shln(U32.from_nat(1n+j), 1n)) : U32}:
  match j h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n+(+q) h:
      K.ff({Gr.U(Nat.add(64n, Nat.double(8n+q))) == U32.add(62, U32.shln(U32.from_nat(9n+q), 1n)) : U32}, h)

def last.has(+two: Nat, j: Nat, h: Gc.Le(1n+j, 8n)) -> {A.Has(Ln.Areas(Ln.Halves(two)), 1n, U32.add(62, U32.shln(U32.from_nat(1n+j), 1n))) == True{} : Bool}:
  match j h:
    case 0n _:
      {==}
    case 1n _:
      {==}
    case 2n _:
      {==}
    case 3n _:
      {==}
    case 4n _:
      {==}
    case 5n _:
      {==}
    case 6n _:
      {==}
    case 7n _:
      {==}
    case 8n+(+q) h:
      K.ff({A.Has(Ln.Areas(Ln.Halves(two)), 1n, U32.add(62, U32.shln(U32.from_nat(9n+q), 1n))) == True{} : Bool}, h)

# the words of Leave.end
def words(+two: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +j: Nat, +id: Nat, +b: Bool, +y: U32, +lf: Bool, +t: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +hr: Record(bs, id, b, y, lf, t)) -> V.All(Lt.Words(1n+j, b, 4, 0, y, Me.Bit(lf), t), Lt.Areas(Y.Halves(two), id), Ln.Start(l, two), bs):
  (Tk.at(bs, two, l, v, 17n, 17, 4, sm, vw, {==}, h17, {==}),
    ((%Equal.sym(U32, A.Real(A.Ptr{2n, 0}, Lt.Areas(Y.Halves(two), id)), S.Bytes(id), Tk.ptr(two, id)) : V.Holds(1n, U32.add(62, U32.shln(U32.from_nat(1n+j), 1n)), _, Lt.Areas(Y.Halves(two), id), Ln.Start(l, two), bs);
      Tk.at(bs, two, l, v, Nat.add(64n, Nat.double(j)), U32.add(62, U32.shln(U32.from_nat(1n+j), 1n)), S.Bytes(id), sm, vw, last(j, h8), (%last(j, h8) : S.Link.is(v, two, _, S.Bytes(id)); hi), last.has(two, j, h8))), four(two, l, bs, id, b, y, lf, t, hr)))

# the links of the entries, as they are
def links(+two: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v)) -> V.All(D.Words(Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79)), Ln.Areas(Ln.Halves(two)), Ln.Start(l, two), bs):
  (Tk.read(bs, two, l, v, 64n, 64, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 65n, 65, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 66n, 66, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 67n, 67, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 68n, 68, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 69n, 69, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 70n, 70, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 71n, 71, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 72n, 72, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 73n, 73, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 74n, 74, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 75n, 75, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 76n, 76, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 77n, 77, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 78n, 78, sm, vw, {==}, {==}, {==}), (Tk.read(bs, two, l, v, 79n, 79, sm, vw, {==}, {==}, {==}), Unit{}))))))))))))))))

# the start of the room
def start(+two: Nat, +l: Nat, +bs: Mm.Buffers, +v: Mm.Buffers, +sa: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +h: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}) -> {Me.Read(bs, 0, U32.add(Ln.Start(l, two), G.Reg.start())) == Some{sa} : Maybe<&2, U32>}:
  Sc.read.zero(v, bs, Ln.Start(l, two), Sl.Slice.size(two), G.Reg.start(), sa, Ln.fits(two, sm), vw, h)

# the areas
def three(+two: Nat, +id: Nat, h: A.Areas.fine(Ln.Areas(Ln.Halves(two))), +f: A.Area.fits(A.Area{False{}, id, 12})) -> A.Areas.fine(Lt.Areas(Y.Halves(two), id)):
  (a, ((c, _), (d, _))) = h
  (a, ((c, ({==}, Unit{})), (d, (({==}, Unit{}), (f, (Unit{}, Unit{}))))))

def fine(+two: Nat, +id: Nat, +sm: Sw.Small(two), +f: A.Area.fits(A.Area{False{}, id, 12})) -> A.Areas.fine(Lt.Areas(Y.Halves(two), id)):
  +h = {Ln.fine(two, sm) : A.Areas.fine(Ln.Areas(Ln.Halves(two)))}
  three(two, id, h, f)

def Some.words(+l: Nat, +vs: Xs(), +bs: Mm.Buffers) -> Data:
  Hp.Ex(Lp.Words, i => Gc.And({Ll.Lane(i) == l : Nat}, Lw.Found(i, vs, bs)))

def all(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +jo: U32, +se: U32, +rd: U32, +rp: U32, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, jo, se, rd, Gr.U(1n+j), rp), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Record(bs, id, b, y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), t0: Te.Told(v, two, bs, b, Gr.U(1n+j), 0n), t1: Te.Told(v, two, bs, b, Gr.U(1n+j), 1n), t2: Te.Told(v, two, bs, b, Gr.U(1n+j), 2n), t3: Te.Told(v, two, bs, b, Gr.U(1n+j), 3n), t4: Te.Told(v, two, bs, b, Gr.U(1n+j), 4n), t5: Te.Told(v, two, bs, b, Gr.U(1n+j), 5n), t6: Te.Told(v, two, bs, b, Gr.U(1n+j), 6n), t7: Te.Told(v, two, bs, b, Gr.U(1n+j), 7n)) -> Some.words(1n+k, vs, bs):
  match t0 t1 t2 t3 t4 t5 t6 t7:
    case Tuple{+v0, +a0} Tuple{+v1, +a1} Tuple{+v2, +a2} Tuple{+v3, +a3} Tuple{+v4, +a4} Tuple{+v5, +a5} Tuple{+v6, +a6} Tuple{+v7, +a7}:
      (Lp.W{two, 1n+k, tn, b, p, 1n+j, jo, se, rd, 1n+j, rp, f, Tk.Val(v, two, 64), Tk.Val(v, two, 65), Tk.Val(v, two, 66), Tk.Val(v, two, 67), Tk.Val(v, two, 68), Tk.Val(v, two, 69), Tk.Val(v, two, 70), Tk.Val(v, two, 71), Tk.Val(v, two, 72), Tk.Val(v, two, 73), Tk.Val(v, two, 74), Tk.Val(v, two, 75), Tk.Val(v, two, 76), Tk.Val(v, two, 77), Tk.Val(v, two, 78), Tk.Val(v, two, 79), v0, v1, v2, v3, v4, v5, v6, v7, w, Lt.Heard.none{}, lf, y, t, 0, id, 0n, bw, e, xs, sa}, ({==}, ((en, (sl, ne)), (ha, ((Ln.fine(two, sm), fine(two, id, sm, fi)), ((hp, (hf, (links(two, 1n+k, bs, v, sm, vw), (a0, (a1, (a2, (a3, (a4, (a5, (a6, a7)))))))))), (bo, (hw, ((K.le.of_zero(j), h8), (words(two, 1n+k, bs, v, j, id, b, y, lf, t, sm, vw, h8, h17, hi, hr), start(two, 1n+k, bs, v, sa, sm, vw, hs)))))))))))

def small(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Se.Small(1n+j):
  K.le.trans(1n+j, 8n, 448n, h, {==})

# LEMMA. cs: the cells of the state
def found(+k: Nat, +two: Nat, +tn: U32, +b: Bool, +p: U32, +j: Nat, +jo: U32, +se: U32, +rd: U32, +rp: U32, +f: U32, +w: U32, +lf: Bool, +y: U32, +t: U32, +id: Nat, +bw: U32, +e: U32, +xs: Xs(), +sa: U32, +vs: Xs(), +bs: Mm.Buffers, +v: Mm.Buffers, +en: Le.Enough(vs), +sl: Se.Small(1n+k), +ne: {U32.is_eq(Gr.U(1n+k), 0) == False{} : Bool}, +ha: L.Has.all(Dl.Sets(two, 1n+k, tn, b, p, 1n+j, jo, se, rd, Gr.U(1n+j), rp), vs), +fi: A.Area.fits(A.Area{False{}, id, 12}), +hp: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.pieces(), b)) == Some{p} : Maybe<&2, U32>}, +hf: {Me.Read(bs, 0, Dt.Said(Y.Halves(two), G.At.free.said(), b)) == Some{f} : Maybe<&2, U32>},
    +bo: Lp.Board(two, 1n+k, b, bw, e, xs, vs, bs), +hw: S.Link.is(bs, two, U32.add(G.At.width(), Me.Bit(b)), w), +hr: Record(bs, id, b, y, lf, t), +sm: Sw.Small(two), +vw: S.View.of(bs, 1n+k, two, v), +hs: {Me.Read(v, 0, G.Reg.start()) == Some{sa} : Maybe<&2, U32>}, +h8: Gc.Le(1n+j, 8n), +h17: S.Link.is(v, two, 17, 4), +hi: S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(j))), S.Bytes(id)), +ly: Rt.Layout, +cs: S.Cells, +re: N.Cells.real(ly, bs, cs), +wh: M.Whole(bs, 1), +no: N.Entries.noted(1n+j, 0n, v, two, N.Cells.notes(cs))) -> Some.words(1n+k, vs, bs):
  all(k, two, tn, b, p, j, jo, se, rd, rp, f, w, lf, y, t, id, bw, e, xs, sa, vs, bs, v, en, sl, ne, ha, fi, hp, hf, bo, hw, hr, sm, vw, hs, h8, h17, hi, Te.told(ly, cs, v, two, bs, b, 1n+j, 0n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 1n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 2n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 3n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 4n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 5n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 6n, re, wh, no, small(j, h8), {==}), Te.told(ly, cs, v, two, bs, b, 1n+j, 7n, re, wh, no, small(j, h8), {==}))
