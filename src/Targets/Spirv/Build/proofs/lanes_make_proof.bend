# lanes: Pieces.make in the state of all lanes (lanes_make.bend)
# ==============================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../Code/impl.bend as Cd
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/areas.bend as Ar
import ../../Machine/proofs/areas_eval.bend as V
import ../../Machine/proofs/areas_run.bend as R
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/slide_word.bend as Sj
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_show.bend as Sh
import ./lanes_links.bend as Ln
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_words.bend as Mw
import ./lanes_make_places.bend as Mp
import ./lanes_make_regs.bend as Mr
import ./lanes_make_space.bend as Ms
import ./lanes_make.bend as Mk
import ./lanes_make_links.bend as Ml
import ./lanes_make_memory.bend as Mx
import ./lanes_make_common.bend as Mc
import ./lanes_make_ready.bend as My
import ./lanes_make_ends.bend as Me2
import ./lanes_make_end.bend as En
import ./lanes_areas.bend as Ae
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Shp
import ../../Machine/proofs/lets.bend as Le
import ./lanes_pieces.bend as P
import ./lanes_words.bend as Lw
import ./lanes_checkpoint.bend as Ck
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_fresh.bend as Fr
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ../../tuning.bend as Tu
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/u32.bend as U321
import ./lanes_clean_code.bend as Cc
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/turn.bend as Tn
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/spares.bend as Sp

def near.hp(+hp: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat, h: Me2.Ends(hp, lim, old, top, end)) -> Gc.Le(hp, Nat.add(64n, lim)):
  match h:
    case (a, _):
      a

def near.top(+hp: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat, h: Me2.Ends(hp, lim, old, top, end)) -> Gc.Le(Nat.add(64n, lim), top):
  match h:
    case (_, (a, (b, _))):
      K.le.trans(Nat.add(64n, lim), old, top, a, b)

def top.end(+hp: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat, h: Me2.Ends(hp, lim, old, top, end)) -> Gc.Le(top, end):
  match h:
    case (_, (_, (_, a))):
      a

def read.top(+bs: Mm.Buffers, +two: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, h: My.Reads(bs, two, from, to, top, full, end)) -> {Mw.X(bs, two, 0n, 24) == S.Bytes(top) : U32}:
  match h:
    case (_, (_, (a, _))):
      a

def read.end(+bs: Mm.Buffers, +two: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, h: My.Reads(bs, two, from, to, top, full, end)) -> {Mw.X(bs, two, 0n, 28) == S.Bytes(end) : U32}:
  match h:
    case (_, (_, (_, (_, a)))):
      a

def regs.lim(+hp2: Nat, +lim2: Nat, +from2: Nt.Wd, +to2: Nt.Wd, +top2: Nat, +full2: Nat, +end2: Nat, +next2: Nt.Wd, +k2: H.Mem(), +g2: Hp.Eng, +new2: H.Spots(), +old2: H.Spots(), +two: Nat, +bs: Mm.Buffers, +m: H.Mem(), +b: Nat, h: N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, bs, m, b)) -> {lim2 == Rt.Layout.lim(Tu.layout()) : Nat}:
  match h:
    case (_, (a, _)):
      a

def regs.top(+hp2: Nat, +lim2: Nat, +from2: Nt.Wd, +to2: Nt.Wd, +top2: Nat, +full2: Nat, +end2: Nat, +next2: Nt.Wd, +k2: H.Mem(), +g2: Hp.Eng, +new2: H.Spots(), +old2: H.Spots(), +two: Nat, +bs: Mm.Buffers, +m: H.Mem(), +b: Nat, h: N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, bs, m, b)) -> Gc.Le(top2, b):
  match h:
    case (_, (_, (_, (a, _)))):
      a

# LEMMA: without a checkpoint. The first one is there then, with its words (Mk.Begun)
def none.at(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +cl: U32, +le: U32, +ep: U32, +w: U32, +pg: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: Hp.Eng, +fr: Nat, +fp: U32, +pd: U32, +fx: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +v: Mm.Buffers, +el: {Mk.Fix.layout(q) == Tu.layout() : Rt.Layout}, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +fd: Ae.Framed(two, fr, 1n), +es: {U32.add(fp, U32.add(pd, 6)) == Gr.U(fr) : U32}, +r: Le.Room(vs), +ha: Le.Has.all(V.Un(Pt.Facts(0, fp, pd, fx, w, Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +rp: {Me.Read(bs, 0, G.Pages.all()) == Some{pg} : Maybe<&2, U32>}, al0: Mk.Alone.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, None{}, b, cl, le, ep, S.Cells{m, shown, notes, [S.Lane{0n, Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds)}]}, Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds), bs), cm: Mk.Comes.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, c, e, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, olds, fr, fx, bs), +fi: Mk.Fits(top, w, le, ep, cl, pg)) -> Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws1, cs}} : Maybe<&2, Me.St>}, Gc.And(Mk.Pieces.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, c, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs), Mk.Begun(two, nn, Tu.layout(), m, c, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, next}, e, Nil{}, olds}, Mk.First.word(Mk.Page.of(top)), fx, from, to, top, full, cs)))>>>:
  match al0 cm:
    case Tuple{(+fine, (+od, +wa)), (((+wr, _), (+idle, (+arrs, (+p0, (+ee, (+qq, (+a, (+lt, (+size, ((+d1, +d2), (+d3, +d4))))))))))), ((+lg, ((_, (+zs, +zn)), ((+hs, (+hl, _)), _))), (((+eo, (+fn, +cz)), (((+gn, (+ge, (+gl, _))), _), +eb)), ((+lcl, +hcl), ((+lle, +lep), +lla)))))} Tuple{+a0, (+ws, (+ha0, (+pl, (+wse, (+ti, (+ho, (+go, (+lo, (+hi, +td)))))))))}:
      +mk = {My.marks(hp, lim, base, old, from, to, top, full, end, next, olds, My.fit.of(m, shown, notes, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds), fine)) : Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd})}
      +rd = {My.reads(nn, bs, two, hp, lim, from, to, top, full, end, next, L.fst({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, mk), L.snd({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, mk), wr) : My.Reads(bs, two, from, to, top, full, end)}
      +e24 = {read.top(bs, two, from, to, top, full, end, rd) : {Mw.X(bs, two, 0n, 24) == S.Bytes(top) : U32}}
      +lpy = {K.le.trans(Rt.Layout.pages(Tu.layout()), gn, p0, gl, Mn.words.out(gn, p0, (%Equal.trans(Nat, Mn.W(gn), end, Mn.W(p0), Equal.sym(Nat, end, Mn.W(gn), ge), ee) : Gc.Le(Mn.W(gn), _); K.le.refl(Mn.W(gn))))) : Gc.Le(Rt.Layout.pages(Tu.layout()), p0)}
      +e28 = {(%ee : {Mw.X(bs, two, 0n, 28) == S.Bytes(_) : U32}; read.end(bs, two, from, to, top, full, end, rd)) : {Mw.X(bs, two, 0n, 28) == S.Bytes(Mn.W(p0)) : U32}}
      +ns = {Mc.nursed.of(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, fine) : Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds)}
      +en = {Me2.ends(hp, lim, base, old, from, to, top, full, end, next, olds, ns, od) : Me2.Ends(hp, lim, old, top, end)}
      +lqc = {Mx.q.most(qq, lt) : Gc.Le(qq, U32.to_nat(65535))}
      +nt = {K.le.trans(top, end, Mn.T(13n, U32.to_nat(65535)), top.end(hp, lim, old, top, end, en), (%Equal.sym(Nat, end, Mn.W(p0), ee) : Mn.Near(_); Mn.whole.near(p0, K.le.trans(p0, qq, U32.to_nat(65535), a, lqc)))) : Mn.Near(top)}
      +hc = {Mn.class(cl, hcl) : Mn.Class(cl)}
      +ecl = {Ml.was(bs, two, 100n, cl, lcl) : {Mw.X(bs, two, 1n, G.At.class()) == cl : U32}}
      +ele = {Ml.was(bs, two, 57n, le, lle) : {Mw.X(bs, two, 1n, G.At.less()) == le : U32}}
      +eep = {Ml.was(bs, two, 47n, ep, lep) : {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}}
      +epg = {Mw.x.is(bs, two, 0n, G.Pages.all(), pg, rp) : {Mw.X(bs, two, 0n, G.Pages.all()) == pg : U32}}
      +lp = {K.le.trans(Mn.T(13n, 32n), Nat.add(64n, lim), top, (%Equal.sym(Nat, lim, Rt.Layout.lim(Tu.layout()), hl) : Gc.Le(Mn.T(13n, 32n), Nat.add(64n, _)); {==}), near.top(hp, lim, old, top, end, en)) : Gc.Le(Mn.T(13n, 32n), top)}
      +hq8 = {(%Me2.pages.is(bs, pg, qq, lt, rp, d3) : Gc.Le(Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), _); Mn.enough(Mn.Pages(top), Pt.Most(w, le, ep), pg, cl, hc, Mn.many.pages(top, lp), Mn.pages.most(top, nt), Mn.most.few(w, le, ep),
        (%Mn.up(top, nt) : {U32.is_ge(pg, Pt.Need(_, cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}; L.snd({U32.is_ne(Pt.Most(w, le, ep), 0) == True{} : Bool}, {U32.is_ge(pg, Pt.Need(Mk.Page.of(top), cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}, fi)))) : Gc.Le(Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), qq)}
      +hqs = {(%Me2.pages.is(bs, pg, qq, lt, rp, d3) : Gc.Le(Nat.add(N.Spare.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), _); Mn.enough.spare(Mn.Pages(top), Pt.Most(w, le, ep), pg, cl, hc, Mn.many.pages(top, lp), Mn.pages.most(top, nt), Mn.most.few(w, le, ep),
        (%Mn.up(top, nt) : {U32.is_ge(pg, Pt.Need(_, cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}; L.snd({U32.is_ne(Pt.Most(w, le, ep), 0) == True{} : Bool}, {U32.is_ge(pg, Pt.Need(Mk.Page.of(top), cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}, fi)))) : Gc.Le(Nat.add(N.Spare.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq)}
      +ro = {(K.le.trans(Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), qq, U32.to_nat(65535), hq8, lqc), K.le.trans(Nat.add(N.Spare.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq, U32.to_nat(65535), hqs, lqc)) : Mr.Room(w, cl, le, ep, top)}
      +hq = {K.le.trans(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), qq, K.le.right(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), hq8) : Gc.Le(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq)}
      +gb = U32.is_lt(Mw.X(bs, two, 0n, 28), Pt.End(Pt.Up(Mw.X(bs, two, 0n, 24)), Pt.Most(w, Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch())), Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.class())))
      +h = {((sm, vw), ((r, ha), ((My.can(bs, two, w, fp, pd, fx, cl, le, ep, pg, top, e24, ecl, ele, eep, epg, fi), ((%Equal.sym(U32, Mw.X(bs, two, 1n, G.At.ground()), 0, Ml.was(bs, two, 124n, 0, lg)) : {U32.is_ne(_, 0) == False{} : Bool}; {==}), {==})), (My.slot.read(nn, bs, fr, fp, pd, a0, es, ha0), My.slot.miss(bs, two, fr, fp, pd, sm, fd, es))))) : Mw.Ready(vs, bs, two, v, n, False{}, gb, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl))}
      +kn = {((e24, (ecl, ((ele, eep), (nt, hc)))), ((e28, {==}), (ro, (a, (hq, lt))))) : Mc.Known(vs, bs, two, v, n, False{}, gb, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq)}
      +pd2 = {(size, ((d1, d2), (d3, d4))) : Mc.Paged(bs, p0, qq)}
      +me = {((fine, (od, wa)), ((%ee : Cc.Idle(nn, bs, hp, lim, base, old, _, next); idle), (arrs, lpy))) : Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)}
      Me2.none.end(bb, nn, tp, two, ms, q, c, vs, bs, v, n, fp, pd, fx, w, cl, le, ep, gb, p0, qq, m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, a0, ws, e, sm, h, kn, pd2, me, ns, rd, nt, hc, ecl, ele, eep, lla, eb, lp, hs, hl, pl, wse, ti, ho, go, lo, hi, td, zs, zn, ee, eo, fn, cz, fine, Mw.got(vs, bs, two, v, n, False{}, gb, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), h))

def some.at(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +d: Ss.Call, +c: Ss.Call, +b: Nat, +cl: U32, +le: U32, +ep: U32, +w: U32, +pg: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: Hp.Eng, +fr: Nat, +fp: U32, +pd: U32, +fx: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +v: Mm.Buffers, +el: {Mk.Fix.layout(q) == Tu.layout() : Rt.Layout}, +sm: Sw.Small(two), +vw: S.View.of(bs, 0n, two, v), +fd: Ae.Framed(two, fr, 1n), +es: {U32.add(fp, U32.add(pd, 6)) == Gr.U(fr) : U32}, +r: Le.Room(vs), +ha: Le.Has.all(V.Un(Pt.Facts(0, fp, pd, fx, w, Pt.Piece.of(cl)), Ln.Areas(Ln.Halves(two))), vs), +rp: {Me.Read(bs, 0, G.Pages.all()) == Some{pg} : Maybe<&2, U32>}, al0: Mk.Alone.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, Some{d}, b, cl, le, ep, S.Cells{m, shown, notes, [S.Lane{0n, Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds)}]}, Ck.Before(hp, lim, base, old, hp, from, to, top, full, end, next, olds), bs), cm: Mk.Comes.if(Some{d}, N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, c, e, m, Gc.Regs{hp, lim, from, to, top, full, end, next}, olds, fr, fx, bs), +fi: Mk.Fits(top, w, le, ep, cl, pg)) -> Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws1, cs}} : Maybe<&2, Me.St>}, Mk.Pieces.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, d, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs))>>>:
  match al0 cm:
    case Tuple{(+fine, (+od, +wa)), (((+wr, _), (+idle, (+arrs, (+p0, (+ee, (+qq, (+a, (+lt, (+size, ((+d1, +d2), (+d3, +d4))))))))))), (((Ss.Here{+k2, Gc.Regs{+hp2, +lim2, +from2, +to2, +top2, +full2, +end2, +next2}, +g2, +new2, +old2}, (+a2, (+at2, (+ws2, ((+lg, +nz), (+lb, (+lb1, (+pl2, (+wse2, (+ti2, (+ho2, (+go2, (+rg, +su))))))))))))), (+kp, ((+hb, +jn), (+t2, (+lt2, (+le2, +tw2)))))), ((_, (((+gn, (+ge, (+gl, _))), _), +eb)), ((+lcl, +hcl), ((+lle, +lep), +lla)))))} Tuple{+a0, +ha0}:
      +mk = {My.marks(hp, lim, base, old, from, to, top, full, end, next, olds, My.fit.of(m, shown, notes, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds), fine)) : Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd})}
      +rd = {My.reads(nn, bs, two, hp, lim, from, to, top, full, end, next, L.fst({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, mk), L.snd({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, mk), wr) : My.Reads(bs, two, from, to, top, full, end)}
      +e24 = {read.top(bs, two, from, to, top, full, end, rd) : {Mw.X(bs, two, 0n, 24) == S.Bytes(top) : U32}}
      +lpy = {K.le.trans(Rt.Layout.pages(Tu.layout()), gn, p0, gl, Mn.words.out(gn, p0, (%Equal.trans(Nat, Mn.W(gn), end, Mn.W(p0), Equal.sym(Nat, end, Mn.W(gn), ge), ee) : Gc.Le(Mn.W(gn), _); K.le.refl(Mn.W(gn))))) : Gc.Le(Rt.Layout.pages(Tu.layout()), p0)}
      +e28 = {(%ee : {Mw.X(bs, two, 0n, 28) == S.Bytes(_) : U32}; read.end(bs, two, from, to, top, full, end, rd)) : {Mw.X(bs, two, 0n, 28) == S.Bytes(Mn.W(p0)) : U32}}
      +ns = {Mc.nursed.of(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, fine) : Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds)}
      +en = {Me2.ends(hp, lim, base, old, from, to, top, full, end, next, olds, ns, od) : Me2.Ends(hp, lim, old, top, end)}
      +lqc = {Mx.q.most(qq, lt) : Gc.Le(qq, U32.to_nat(65535))}
      +nt = {K.le.trans(top, end, Mn.T(13n, U32.to_nat(65535)), top.end(hp, lim, old, top, end, en), (%Equal.sym(Nat, end, Mn.W(p0), ee) : Mn.Near(_); Mn.whole.near(p0, K.le.trans(p0, qq, U32.to_nat(65535), a, lqc)))) : Mn.Near(top)}
      +hc = {Mn.class(cl, hcl) : Mn.Class(cl)}
      +ecl = {Ml.was(bs, two, 100n, cl, lcl) : {Mw.X(bs, two, 1n, G.At.class()) == cl : U32}}
      +ele = {Ml.was(bs, two, 57n, le, lle) : {Mw.X(bs, two, 1n, G.At.less()) == le : U32}}
      +eep = {Ml.was(bs, two, 47n, ep, lep) : {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}}
      +epg = {Mw.x.is(bs, two, 0n, G.Pages.all(), pg, rp) : {Mw.X(bs, two, 0n, G.Pages.all()) == pg : U32}}
      +lp = {K.le.trans(Mn.T(13n, 32n), top2, top, My.deep(q, k2, hp2, lim2, from2, to2, top2, full2, end2, next2, g2, new2, old2, el, regs.lim(hp2, lim2, from2, to2, top2, full2, end2, next2, k2, g2, new2, old2, two, bs, m, b, rg), ti2), K.le.trans(top2, b, top, regs.top(hp2, lim2, from2, to2, top2, full2, end2, next2, k2, g2, new2, old2, two, bs, m, b, rg), (%hb : Gc.Le(_, top); K.le.trans(hp, Nat.add(64n, lim), top, near.hp(hp, lim, old, top, end, en), near.top(hp, lim, old, top, end, en))))) : Gc.Le(Mn.T(13n, 32n), top)}
      +hq8 = {(%Me2.pages.is(bs, pg, qq, lt, rp, d3) : Gc.Le(Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), _); Mn.enough(Mn.Pages(top), Pt.Most(w, le, ep), pg, cl, hc, Mn.many.pages(top, lp), Mn.pages.most(top, nt), Mn.most.few(w, le, ep),
        (%Mn.up(top, nt) : {U32.is_ge(pg, Pt.Need(_, cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}; L.snd({U32.is_ne(Pt.Most(w, le, ep), 0) == True{} : Bool}, {U32.is_ge(pg, Pt.Need(Mk.Page.of(top), cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}, fi)))) : Gc.Le(Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), qq)}
      +hqs = {(%Me2.pages.is(bs, pg, qq, lt, rp, d3) : Gc.Le(Nat.add(N.Spare.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), _); Mn.enough.spare(Mn.Pages(top), Pt.Most(w, le, ep), pg, cl, hc, Mn.many.pages(top, lp), Mn.pages.most(top, nt), Mn.most.few(w, le, ep),
        (%Mn.up(top, nt) : {U32.is_ge(pg, Pt.Need(_, cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}; L.snd({U32.is_ne(Pt.Most(w, le, ep), 0) == True{} : Bool}, {U32.is_ge(pg, Pt.Need(Mk.Page.of(top), cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}, fi)))) : Gc.Le(Nat.add(N.Spare.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq)}
      +ro = {(K.le.trans(Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), qq, U32.to_nat(65535), hq8, lqc), K.le.trans(Nat.add(N.Spare.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq, U32.to_nat(65535), hqs, lqc)) : Mr.Room(w, cl, le, ep, top)}
      +hq = {K.le.trans(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), Nat.add(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), qq, K.le.right(8n, Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)))), hq8) : Gc.Le(Nat.add(Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top))), qq)}
      +gb = U32.is_lt(Mw.X(bs, two, 0n, 28), Pt.End(Pt.Up(Mw.X(bs, two, 0n, 24)), Pt.Most(w, Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch())), Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.class())))
      +h = {((sm, vw), ((r, ha), ((My.can(bs, two, w, fp, pd, fx, cl, le, ep, pg, top, e24, ecl, ele, eep, epg, fi), ((%Equal.sym(U32, Mw.X(bs, two, 1n, G.At.ground()), S.Bytes(b), Ml.was(bs, two, 124n, S.Bytes(b), lg)) : {U32.is_ne(_, 0) == True{} : Bool}; %Equal.sym(Bool, U32.is_eq(S.Bytes(b), 0), False{}, nz) : {Bool.not(_) == True{} : Bool}; {==}), {==})), (My.slot.read(nn, bs, fr, fp, pd, a0, es, ha0), My.slot.miss(bs, two, fr, fp, pd, sm, fd, es))))) : Mw.Ready(vs, bs, two, v, n, True{}, gb, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl))}
      +kn = {((e24, (ecl, ((ele, eep), (nt, hc)))), ((e28, {==}), (ro, (a, (hq, lt))))) : Mc.Known(vs, bs, two, v, n, True{}, gb, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq)}
      +pd2 = {(size, ((d1, d2), (d3, d4))) : Mc.Paged(bs, p0, qq)}
      +me = {((fine, (od, wa)), ((%ee : Cc.Idle(nn, bs, hp, lim, base, old, _, next); idle), (arrs, lpy))) : Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)}
      Me2.some.end(bb, nn, tp, two, ms, q, c, vs, bs, v, n, fp, pd, fx, w, cl, le, ep, gb, p0, qq, m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, a0, d, b, k2, hp2, lim2, from2, to2, top2, full2, end2, next2, g2, new2, old2, a2, at2, ws2, sm, h, kn, pd2, me, ns, rd, nt, hc, ecl, ele, eep, lla, eb, hb, jn, en, fine, lg, nz, lb, lb1, pl2, wse2, ti2, ho2, go2, rg, su, kp, t2, lt2, le2, tw2, Mw.got(vs, bs, two, v, n, True{}, gb, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), h))

def plain(-R: List<&2, U32> -> Mm.Buffers -> Data, -Q: Mm.Buffers -> Nat -> Data, -B: Mm.Buffers -> Data, x: Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And(R(ws1)(cs), Gc.And(Q(cs)(e2), B(cs)))>>>) -> Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And(R(ws1)(cs), Q(cs)(e2))>>>:
  match x:
    case (ws1, (cs, (e2, (r, (a, _))))):
      (ws1, (cs, (e2, (r, a))))

def of.check(ck: Maybe<&2, Ss.Call>, +bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +b: Nat, +cl: U32, +le: U32, +ep: U32, +w: U32, +pg: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: Hp.Eng, +fr: Nat, +fp: U32, +pd: U32, +fx: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +v: Mm.Buffers) -> Mk.Makes.of(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, ck, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v):
  match ck:
    case None{}:
      +el => +sm => +vw => +fd => +es => +r => +ha => +rp => al0 => cm => +fi => plain(ws1 => cs => {Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws1, cs}} : Maybe<&2, Me.St>}, cs => e2 => Mk.Pieces.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, c, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs), cs => Mk.Begun(two, nn, Tu.layout(), m, c, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, next}, e, Nil{}, olds}, Mk.First.word(Mk.Page.of(top)), fx, from, to, top, full, cs), none.at(bb, nn, tp, two, ms, q, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v, el, sm, vw, fd, es, r, ha, rp, al0, cm, fi))
    case Some{+d}:
      +el => +sm => +vw => +fd => +es => +r => +ha => +rp => al0 => cm => +fi => some.at(bb, nn, tp, two, ms, q, d, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v, el, sm, vw, fd, es, r, ha, rp, al0, cm, fi)

def of.prog(g: N.Prog, +ck: Maybe<&2, Ss.Call>, +q: Ss.Fix, +c: Ss.Call, +b: Nat, +cl: U32, +le: U32, +ep: U32, +w: U32, +pg: U32, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +e: Hp.Eng, +fr: Nat, +fp: U32, +pd: U32, +fx: U32, +vs: List<&2, U32>, +bs: Mm.Buffers, +n: U32, +v: Mm.Buffers, ey: {N.Prog.layout(g) == Tu.layout() : Rt.Layout}) -> Mk.Makes.of(g, q, ck, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v):
  match g ey:
    case N.Prog{+bb, +nn, +y, +tp, +two, +ms} +e0:
      %Equal.sym(Rt.Layout, y, Tu.layout(), e0) : Mk.Makes.of(N.Prog{bb, nn, _, tp, two, ms}, q, ck, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v)
      of.check(ck, bb, nn, tp, two, ms, q, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v)

# LAW
def makes() -> Mk.Makes():
  +g => +q => +ck => +c => +b => +cl => +le => +ep => +w => +pg => +m => +shown => +notes => +lim => +base => +old => +hp => +from => +to => +top => +full => +end => +next => +olds => +e => +fr => +fp => +pd => +fx => +vs => +bs => +n => +v => ey =>
    of.prog(g, ck, q, c, b, cl, le, ep, w, pg, m, shown, notes, lim, base, old, hp, from, to, top, full, end, next, olds, e, fr, fp, pd, fx, vs, bs, n, v, ey)
