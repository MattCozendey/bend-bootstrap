import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/loop.bend as Lo
import ../../Shader/impl.bend as Sh
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/assign.bend as A
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/columns.bend as C
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/places.bend as Pl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/cells.bend as Ce
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as Rr
import ../../Machine/proofs/areas_then.bend as T
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/still.bend as St
import ../../Machine/proofs/work_start.bend as Ws
import ../../Machine/proofs/reads.bend as Re
import ../../Machine/proofs/report_text.bend as Rt
import ../../Machine/proofs/start_text.bend as Y
import ../../Machine/proofs/decides_text.bend as Dt
import ../../Machine/proofs/takes_text.bend as X
import ../../Machine/proofs/idle_pass.bend as Ip
import ../../Machine/proofs/idle_loop.bend as Il
import ../../Machine/proofs/idle_end.bend as Ie
import ../../Machine/proofs/idle_run.bend as Ir
import ../../Machine/proofs/idle_reads.bend as Ird
import ../../Machine/proofs/idle_first.bend as If
import ../../Machine/proofs/idle_start.bend as Is
import ../../Machine/proofs/idle_begin.bend as Ib
import ../../Machine/proofs/epoch.bend as Ep
import ../../Machine/peers.bend as Pr
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice.bend as Sc
import ../../Machine/proofs/park_pass.bend as Pp
import ./lanes_links.bend as Ln
import ./lanes_idle_run.bend as Ru
import ./lanes_idle_board.bend as Rb
import ./lanes_idle_whole.bend as Wh
import ./lanes_idle_apart.bend as Ap
import ./lanes_idle_words.bend as Wd

# A lane without work in a new epoch
# ==================================
#
# Epoch.see of ../../Machine/group.bend writes some words of its slice. So what the lane reads after it of the other lanes is as at its start, and the premises of `new.at` of ./lanes_idle_words.bend are of that memory.

def Xs() -> Data:
  List<&2, U32>

def ins(b: Bool, +two: Nat, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +sa: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +fu: U32, +fo: U32, +co: U32, +ec: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32, +br: U32) -> L.Yes(Ap.Ins(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br), Ln.Areas(Ln.Halves(two)))):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# a word of another lane, or of the counts, after Epoch.see
def stays(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +pb: U32, +ck: U32, +e: U32, +p: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +b: Bool, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +sa: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +fu: U32, +fo: U32, +co: U32, +ec: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32, +br: U32, +cs: Mm.Buffers, +fi: Ar.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn)), Y.Areas(two)), vs), +al: V.All(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br), Y.Areas(two), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +run: {Rr.Run(Ep.Forgets(), Gr.U(l), Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}, vs, bs, Ln.Areas(Ln.Halves(two))) == Some{Me.St{L.Puts(V.Un(Con{V.Fact{G.Ready(), Ar.Num{0}}, Con{V.Fact{G.Join(), Ar.Num{0}}, Con{V.Fact{G.Late.var(), Ar.Num{0}}, Con{V.Fact{G.Spec(), Ar.Num{0}}, Con{V.Fact{G.Aged(), Ar.Num{0}}, Con{V.Fact{G.Ripe(), Ar.Num{0}}, Con{V.Fact{G.Fc(), Ar.Num{0}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}}}}}}}}}, Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +j: Nat, +o: Ap.Out(l, two, j), +hj: Li.Le(1n+j, Nat.mul(64n, Sl.Slice.size(two)))) -> Ce.Kept(bs, cs, 0, Gr.U(j)):
  +a = Nat.mul(64n, Sl.Slice.size(two))
  Ib.stays(vs, bs, two, Gr.U(l), Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn), ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, fi, r, ha, al, cs, run, 0, Gr.U(j), Ap.misses(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br), l, two, j, Wd.slice.fits(two, l, f30, lt), Wd.fits.all(two, f30, j, K.le.trans(j, a, Nat.add(a, 64n), K.le.trans(j, 1n+j, a, K.le.succ(j, j, K.le.refl(j)), hj), K.le.add(a, 64n))), o, ins(b, two, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br)))

def read.kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, +i: U32, +x: U32, +e: {i == j : U32}, k: Ce.Kept(bs, cs, 0, j), h: {Me.Read(bs, 0, i) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, i) == Some{x} : Maybe<&2, U32>}:
  match k:
    case Tuple{+a, _}:
      %Equal.sym(U32, i, j, e) : {Me.Read(cs, 0, _) == Some{x} : Maybe<&2, U32>}
      Equal.trans(Maybe<&2, U32>, Me.Read(cs, 0, j), Me.Read(bs, 0, j), Some{x}, a, (%e : {Me.Read(bs, 0, _) == Some{x} : Maybe<&2, U32>}; h))

def size.kept(+bs: Mm.Buffers, +cs: Mm.Buffers, +j: U32, k: Ce.Kept(bs, cs, 0, j)) -> {Wr.Size(cs, 0) == Wr.Size(bs, 0) : Maybe<&2, U32>}:
  match k:
    case Tuple{_, e}:
      e

# a word of the first lane that goes with the bank
def told(+vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +pb: U32, +ck: U32, +e: U32, +p: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +b: Bool, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +sa: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +fu: U32, +fo: U32, +co: U32, +ec: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32, +br: U32, +cs: Mm.Buffers, +fi: Ar.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn)), Y.Areas(two)), vs), +al: V.All(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br), Y.Areas(two), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +run: {Rr.Run(Ep.Forgets(), Gr.U(l), Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}, vs, bs, Ln.Areas(Ln.Halves(two))) == Some{Me.St{L.Puts(V.Un(Con{V.Fact{G.Ready(), Ar.Num{0}}, Con{V.Fact{G.Join(), Ar.Num{0}}, Con{V.Fact{G.Late.var(), Ar.Num{0}}, Con{V.Fact{G.Spec(), Ar.Num{0}}, Con{V.Fact{G.Aged(), Ar.Num{0}}, Con{V.Fact{G.Ripe(), Ar.Num{0}}, Con{V.Fact{G.Fc(), Ar.Num{0}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}}}}}}}}}, Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +c: Nat, +i: U32, +x: U32, +hc: Li.Le(2n+c, 128n), +ei: {i == Gr.U(Nat.add(c, A.One(b))) : U32}, +h: {Me.Read(bs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), i)) == Some{x} : Maybe<&2, U32>}) -> {Me.Read(cs, 0, U32.add(Gr.U(Nat.double(Ln.Halves(two))), i)) == Some{x} : Maybe<&2, U32>}:
  +j = Nat.add(Sl.Slice.links(two), Nat.add(c, A.One(b)))
  +hi = Wd.links.in(two, Nat.add(c, A.One(b)), Wd.bank.in(b, c, hc))
  read.kept(bs, cs, Gr.U(j), U32.add(Gr.U(Nat.double(Ln.Halves(two))), i), x, Wd.told.at(two, b, c, i, ei), stays(vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, cs, fi, r, ha, al, run, f30, l1, lt, j, Wd.before(two, l, j, l1, hi), K.le.trans(1n+j, Sl.Slice.size(two), Nat.mul(64n, Sl.Slice.size(two)), hi, Wd.slice.most(two))), h)

def place.in(b: Bool) -> Li.Le(1n+Bt.Place(b, 0n), 128n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# the board of the lane q: another lane, or this one, whose board Epoch.see does not write
def board(z: Bool, +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +pb: U32, +ck: U32, +e: U32, +p: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +b: Bool, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +sa: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +fu: U32, +fo: U32, +co: U32, +ec: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32, +br: U32, +cs: Mm.Buffers, +fi: Ar.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn)), Y.Areas(two)), vs), +al: V.All(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br), Y.Areas(two), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +run: {Rr.Run(Ep.Forgets(), Gr.U(l), Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}, vs, bs, Ln.Areas(Ln.Halves(two))) == Some{Me.St{L.Puts(V.Un(Con{V.Fact{G.Ready(), Ar.Num{0}}, Con{V.Fact{G.Join(), Ar.Num{0}}, Con{V.Fact{G.Late.var(), Ar.Num{0}}, Con{V.Fact{G.Spec(), Ar.Num{0}}, Con{V.Fact{G.Aged(), Ar.Num{0}}, Con{V.Fact{G.Ripe(), Ar.Num{0}}, Con{V.Fact{G.Fc(), Ar.Num{0}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}}}}}}}}}, Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +q: Nat, +y: U32, +hq: Li.Le(1n+q, 64n), +ez: {Nat.is_eq(q, l) == z : Bool}, +h0: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), br), +h1: Bt.Slot.is(cs, two, l, Bt.Place(b, 0n), br), +h: Bt.Slot.is(bs, two, q, Bt.Place(b, 0n), y)) -> Bt.Slot.is(cs, two, q, Bt.Place(b, 0n), y):
  match z:
    case True{}:
      %Equal.sym(Nat, q, l, K.eq.nat(q, l, ez)) : Bt.Slot.is(cs, two, _, Bt.Place(b, 0n), y)
      %K.some.inj(U32, br, y, Equal.trans(Maybe<&2, U32>, Some{br}, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{y}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, Bt.Place(b, 0n)), Some{br}, h0), (%K.eq.nat(q, l, ez) : Bt.Slot.is(bs, two, _, Bt.Place(b, 0n), y); h))) : {Bt.Slot(cs, two, l, Bt.Place(b, 0n)) == Some{_} : Maybe<&2, U32>}
      h1
    case False{}:
      +i = Nat.add(Sl.Slice.links(two), Bt.Place(b, 0n))
      +hi = Wd.links.in(two, Bt.Place(b, 0n), place.in(b))
      +j = Nat.add(Nat.mul(q, Sl.Slice.size(two)), i)
      read.kept(bs, cs, Gr.U(j), Gr.U(j), y, {==}, stays(vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, cs, fi, r, ha, al, run, f30, l1, lt, j, Ap.other(Nat.is_lt(q, l), l, q, two, i, {==}, ez, hi), K.le.trans(1n+j, Nat.add(Nat.mul(q, Sl.Slice.size(two)), Sl.Slice.size(two)), Nat.mul(64n, Sl.Slice.size(two)), Wd.more.in(Nat.mul(q, Sl.Slice.size(two)), i, Sl.Slice.size(two), hi), Wd.slice.in(two, q, hq))), h)

# the boards of the lanes from q on
def shown(xs: Xs(), +vs: Xs(), +bs: Mm.Buffers, +two: Nat, +l: Nat, +wn: Nat, +tn: U32, +pb: U32, +ck: U32, +e: U32, +p: U32, +a0: U32, +a1: U32, +a2: U32, +a3: U32, +a4: U32, +q45: U32, +q20: U32, +q21: U32, +q22: U32, +q44: U32, +q103: U32, +q48: U32, +ct: U32, +y0: U32, +b: Bool, +r0: U32, +r1: U32, +r2: U32, +r3: U32, +r4: U32, +r5: U32, +r6: U32, +r7: U32, +r8: U32, +r9: U32, +r10: U32, +r11: U32, +wk: U32, +fl: U32, +ep: U32, +old: U32, +o0: U32, +o1: U32, +o2: U32, +o3: U32, +o4: U32, +sa: U32, +p0: U32, +p1: U32, +p2: U32, +p3: U32, +p4: U32, +p5: U32, +p6: U32, +p7: U32, +fu: U32, +fo: U32, +co: U32, +ec: U32, +gd: U32, +md: U32, +pk: U32, +cl: U32, +br: U32, +cs: Mm.Buffers, +fi: Ar.Areas.fine(Y.Areas(two)), +r: L.Room(vs), +ha: L.Has.all(V.Un(Is.Facts(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(l), tn, pb, Gr.U(wn)), Y.Areas(two)), vs), +al: V.All(Is.Slice(a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, Rt.Recs{r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11}, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br), Y.Areas(two), Gr.U(Nat.mul(l, Sl.Slice.size(two))), bs), +run: {Rr.Run(Ep.Forgets(), Gr.U(l), Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}, vs, bs, Ln.Areas(Ln.Halves(two))) == Some{Me.St{L.Puts(V.Un(Con{V.Fact{G.Ready(), Ar.Num{0}}, Con{V.Fact{G.Join(), Ar.Num{0}}, Con{V.Fact{G.Late.var(), Ar.Num{0}}, Con{V.Fact{G.Spec(), Ar.Num{0}}, Con{V.Fact{G.Aged(), Ar.Num{0}}, Con{V.Fact{G.Ripe(), Ar.Num{0}}, Con{V.Fact{G.Fc(), Ar.Num{0}}, Con{V.Fact{G.Ent(), Ar.Num{0}}, Con{V.Fact{G.T(), Ar.Num{e}}, Con{V.Fact{G.Bank(), Ar.Num{Me.Bit(b)}}, Y.Resumed(two, Gr.U(l), tn, a0, a1, a2, a3, a4, q20, q21, q22, q103, q44, q45, q48, gd, md, pk, cl)}}}}}}}}}}, Ln.Areas(Ln.Halves(two))), vs), cs}} : Maybe<&2, Me.St>}, +f30: Wd.Fits(two), +l1: Li.Le(1n, l), +lt: Li.Le(1n+l, 64n), +q: Nat, +e2: U32, +hq: Li.Le(Nat.add(List.length(&2, U32, xs), q), 64n), +h0: Bt.Slot.is(bs, two, l, Bt.Place(b, 0n), br), +h1: Bt.Slot.is(cs, two, l, Bt.Place(b, 0n), br), h: Bt.Shown(xs, q, bs, two, b, e2)) -> Bt.Shown(xs, q, cs, two, b, e2):
  match xs h:
    case Nil{} _:
      Unit{}
    case Con{+x, +rest} Tuple{(+y, Tuple{+hy, ex}), more}:
      +n = List.length(&2, U32, rest)
      +g = {(%Equal.trans(Nat, 1n+Nat.add(n, q), 1n+Nat.add(q, n), Nat.add(n, 1n+q), Equal.cong(Nat, Nat, x => 1n+x, Nat.add(n, q), Nat.add(q, n), K.add.comm(n, q)), K.add.comm(1n+q, n)) : Li.Le(_, 64n); hq) : Li.Le(Nat.add(n, 1n+q), 64n)}
      ((y, (board(Nat.is_eq(q, l), vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, cs, fi, r, ha, al, run, f30, l1, lt, q, y, K.le.trans(1n+q, Nat.add(n, 1n+q), 64n, K.le.right(n, 1n+q), g), {==}, h0, h1, hy), ex)), shown(rest, vs, bs, two, l, wn, tn, pb, ck, e, p, a0, a1, a2, a3, a4, q45, q20, q21, q22, q44, q103, q48, ct, y0, b, r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, wk, fl, ep, old, o0, o1, o2, o3, o4, sa, p0, p1, p2, p3, p4, p5, p6, p7, fu, fo, co, ec, gd, md, pk, cl, br, cs, fi, r, ha, al, run, f30, l1, lt, 1n+q, e2, g, h0, h1, more))
