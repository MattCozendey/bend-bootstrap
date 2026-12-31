# lanes: Pieces.make gives the state with the pieces and the checkpoint
# ====================================================================

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/double.bend as Db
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
import ./lanes_make_shown.bend as Mh
import ./lanes_told_words.bend as Tb
import ./lanes_make_grows.bend as Gw
import ./lanes_ground.bend as E
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Lh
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

def idle.of(+bs: Mm.Buffers, +nn: Lr.Nums, +p0: Nat, +top: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> Cc.Idle(nn, bs, hp, lim, base, old, Mn.W(p0), next):
  match h:
    case (_, (a, _)):
      a

def low.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +nt: Mn.Near(top), k: Mc.Known(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq)) -> Mk.Pieces.low(Mk.Page.of(top), Pt.Most(w, le, ep), cl):
  match k:
    case (_, (_, (ro, _))):
      %Equal.sym(Nat, U32.to_nat(Mk.Page.of(top)), Mn.Pages(top), Mc.page.nat(top, nt)) : Gc.Le(Nat.add(8n, Nat.add(Nat.mul(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl)), _)), U32.to_nat(65535))
      Li.le([Mn.Nursery.pages(cl), Mn.Next(U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mn.Pages(top)), U32.to_nat(65535)], [Li.Two{Li.E.a{Li.E.k{8n}, Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}, Li.E.v{2n}}], Li.E.a{Li.E.k{8n}, Li.E.v{1n}}, Li.E.v{2n}, (ro, Unit{}), {==})

def first.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> Gc.And(S.Cells.fine(Tu.layout(), Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Gc.And(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), N.Cells.real(Tu.layout(), cs, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)))):
  match h:
    case (a, _):
      a

def second.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> Gc.And(S.Space.at(nn, cs, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), S.Arrays.at(0n, nn, cs, m, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next))):
  match h:
    case (_, (a, _)):
      a

def third.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top))):
  match h:
    case (_, (_, (a, _))):
      a

def fourth.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> N.Spaces.pages([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()):
  match h:
    case (_, (_, (_, a))):
      a

def aged.of(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +end: Nat, +olds: H.Spots(), h: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds)) -> Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)):
  match h:
    case (_, (_, (_, (a, _)))):
      a

def below.shown(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: S.Cells.last(Tu.layout(), shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}])) -> S.Spots.below(shown, old):
  match h:
    case (_, (a, _)):
      a

def below.notes(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: S.Cells.last(Tu.layout(), shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}])) -> S.Spots.below(notes, old):
  match h:
    case (_, (_, (a, _))):
      a

def past.low(+l: Nat, s: S.Space, +lo: Nat, +hi: Nat, +le: Gc.Le(lo, hi), h: N.Spaces.past([S.Lane{l, s}], hi)) -> N.Spaces.past([S.Lane{l, s}], lo):
  match s h:
    case S.Space{+start, _, _, +old, _, _} Tuple{Tuple{a, b}, _}:
      ((K.le.trans(lo, hi, start, le, a), K.le.trans(lo, hi, old, le, b)), Unit{})

# what the first lane has in its nursery and in its old space
def Ends(+hp: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat) -> Data:
  Gc.And(Gc.Le(hp, Nat.add(64n, lim)), Gc.And(Gc.Le(Nat.add(64n, lim), old), Gc.And(Gc.Le(old, top), Gc.Le(top, end))))

def ends(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), od: N.Spaces.order([S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], Tu.layout())) -> Ends(hp, lim, old, top, end):
  match h od:
    case Tuple{_, (_, (a, (ag, d)))} Tuple{(_, b), _}:
      (a, (b, (Ap.aged.le(olds, old, top, Gc.Wd.place(from), ag), d)))

def pages.is(+bs: Mm.Buffers, +pg: U32, +qq: Nat, +lt: {Nat.is_lt(qq, Nm.n65536()) == True{} : Bool}, a: {Me.Read(bs, 0, 34) == Some{pg} : Maybe<&2, U32>}, b: {Me.Read(bs, 0, 34) == Some{U32.from_nat(qq)} : Maybe<&2, U32>}) -> {U32.to_nat(pg) == qq : Nat}:
  %Equal.sym(U32, pg, U32.from_nat(qq), K.some.inj(U32, pg, U32.from_nat(qq), Equal.trans(Maybe<&2, U32>, Some{pg}, Me.Read(bs, 0, 34), Some{U32.from_nat(qq)}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 0, 34), Some{pg}, a), b))) : {U32.to_nat(_) == qq : Nat}
  U321.to.from(qq, Nu.fits.le(Nm.n32(), qq, U32.to_nat(65535), Mx.q.most(qq, lt), Na.to.fits(65535)))

# Behind the checkpoint
# ---------------------

# a page that ends behind the start of the old space has the spare words behind it too
def wide.of(c: Bool, +p: Nat, e: {Nat.is_lt(32n, p) == c : Bool}, +far: Gc.Le(Rt.Layout.old(Tu.layout()), Mn.T(13n, p))) -> Gc.Le(Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), Mn.T(13n, p)):
  match c:
    case True{}:
      K.le.trans(Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), Mn.T(13n, 33n), Mn.T(13n, p), {==}, Db.times2.le(13n, 33n, p, K.lt.le(32n, p, e)))
    case False{}:
      K.ff(Gc.Le(Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), Mn.T(13n, p)), K.le.trans(Rt.Layout.old(Tu.layout()), Mn.T(13n, p), Mn.T(13n, 32n), far, Db.times2.le(13n, p, 32n, K.lt.not(32n, p, e))))

def wide(+p: Nat, +x: Nat, +ex: {x == Mn.W(p) : Nat}, +far: Gc.Le(Rt.Layout.old(Tu.layout()), x)) -> Gc.Le(Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), x):
  %Equal.sym(Nat, x, Mn.W(p), ex) : Gc.Le(Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), _)
  %Equal.sym(Nat, Mn.W(p), Mn.T(13n, p), Fm.mul.times2(13n, p)) : Gc.Le(Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), _)
  wide.of(Nat.is_lt(32n, p), p, {==}, (%Fm.mul.times2(13n, p) : Gc.Le(Rt.Layout.old(Tu.layout()), _); %ex : Gc.Le(Rt.Layout.old(Tu.layout()), _); far))

def old.top(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +end: Nat, +olds: H.Spots(), h: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds)) -> Gc.Le(old, top):
  match h:
    case (_, (_, (_, (ag, _)))):
      Ap.aged.le(olds, old, top, Gc.Wd.place(from), ag)

# the new nursery has all its words behind the pieces
def room(+nb: Nat, +b: Nat, +x: Nat, +n: Nat, +p: Nat, +bx: Gc.Le(b, x), +sn: Gc.Le(Rt.Layout.spare(Tu.layout()), nb)) -> Gc.Le(Nat.add(nb, b), Nat.add(Rt.Layout.spare(Tu.layout()), Nat.sub(Nat.add(nb, Fr.Pieces.end(n, x, p)), Rt.Layout.spare(Tu.layout())))):
  +u = Fr.Pieces.end(n, x, p)
  %Equal.sym(Nat, Nat.add(Rt.Layout.spare(Tu.layout()), Nat.sub(Nat.add(nb, u), Rt.Layout.spare(Tu.layout()))), Nat.add(nb, u), Cp.past(Tu.layout(), nb, u, sn)) : Gc.Le(Nat.add(nb, b), _)
  K.le.mono(nb, b, u, K.le.trans(b, x, u, bx, Fr.pieces.le(n, x, p)))

def room.words(+cl: U32, +hc: Mn.Class(cl)) -> Gc.Le(Rt.Layout.spare(Tu.layout()), N.Nursery.words(cl)):
  %Equal.sym(Nat, N.Nursery.words(cl), Mn.W(Mn.Nursery.pages(cl)), Mc.nursery(cl, hc)) : Gc.Le(Rt.Layout.spare(Tu.layout()), _)
  Mr.whole64(Mn.Nursery.pages(cl), Mr.nursery.some(cl, hc))

# Without a checkpoint: the call that goes on is it
# -------------------------------------------------

def none.end(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +n: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +g: Bool, +p0: Nat, +qq: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +a0: Nat, +ws: List<&2, Nt.Wd>, +e: Hp.Eng, +sm: Sw.Small(two), +h: Mw.Ready(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl)), +kn: Mc.Known(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq), +pd2: Mc.Paged(bs, p0, qq), +me: Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds), +ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), +rd: My.Reads(bs, two, from, to, top, full, end),
  +nt: Mn.Near(top), +hc: Mn.Class(cl), +ecl: {Mw.X(bs, two, 1n, G.At.class()) == cl : U32}, +ele: {Mw.X(bs, two, 1n, G.At.less()) == le : U32}, +eep: {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}, +lla: S.Link.is(bs, two, G.At.last(), 0), +eb: {base == Rt.Layout.start(Tu.layout()) : Nat}, +lp: Gc.Le(Mn.T(13n, 32n), top), +hs: {hp == Rt.Layout.start(Tu.layout()) : Nat}, +hl: {lim == Rt.Layout.lim(Tu.layout()) : Nat}, +pl: Lr.Place.at(nn, Ss.Call.fn(c), fx), +wse: {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a0) : List<&2, Nt.Wd>}, +ti: Ss.Here.tight(q, Ss.Here{m, My.Regs(hp, lim, from, to, top, full, end, next), e, Nil{}, olds}), +ho: Ss.Here.all(Ss.Here{m, My.Regs(hp, lim, from, to, top, full, end, next), e, Nil{}, olds}, Ss.Call.trees(c), ws), +go: N.Call.goes(c), +lo: Gc.Le(Rt.Layout.old(Tu.layout()), a0), +hi: Gc.Le(Nat.add(List.length(&2, Nt.Wd, ws), a0), top), +td: Lw.Words(Hp.Mem.words(Nat.sub(top, Rt.Layout.old(Tu.layout())), m, Rt.Layout.old(Tu.layout())), nn, ms, bs, 1, Rt.Layout.old(Tu.layout())), +zs: {shown == Nil{} : H.Spots()}, +zn: {notes == Nil{} : H.Spots()}, +ee: {end == Mn.W(p0) : Nat}, +lt: Cc.Low(Gc.Wd.place(to)), +lf: Cc.Low(full), +eo: {old == Rt.Layout.old(Tu.layout()) : Nat}, +fn: H.Flat.none(m), +cz: Lh.Closed(H.Show.of(S.Lay{Nil{}, olds}, shown), H.Show.of(S.Lay{Nil{}, olds}, shown), m), +fine: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}), x: Sigma<&2, &2, Mm.Buffers, cs => K.P2(Mw.Done(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), cs), V.All(Mw.Next(False{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 23), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 27), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs))>) -> Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws1, cs}} : Maybe<&2, Me.St>}, Gc.And(Mk.Pieces.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, c, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs), Mk.Begun(two, nn, Tu.layout(), m, c, Ss.Here{m, Gc.Regs{hp, lim, from, to, top, full, end, next}, e, Nil{}, olds}, Mk.First.word(Mk.Page.of(top)), fx, from, to, top, full, cs)))>>>:
  match rd x:
    case Tuple{+r20, (+r22, (+r24, (+r26, _)))} Tuple{+cs, (+dn, +al)}:
      +af = {(h, (dn, (al, sm))) : Ms.After(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs)}
      +th = {Mc.then.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, af, al, kn, pd2, me, ns) : Mc.Then(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)}
      +fw = Mc.first.word(top, nt)
      +tb = {(%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Gc.Le(top, _); Mc.top.word(top, nt)) : Gc.Le(top, Mk.First.word(Mk.Page.of(top)))}
      (Le.Puts(V.Un(R.State.us(Pt.Made(True{}, False{}, g, S.Bytes(a0), 0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 23), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 27), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide()))), Ln.Areas(Ln.Halves(two))), vs), (cs, (Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), (dn, ((first.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th), (second.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th),
        (((Mk.First.word(Mk.Page.of(top)), (((Ss.Here{m, My.Regs(hp, lim, from, to, top, full, end, next), e, Nil{}, olds}, (a0, (fx, (ws, (((%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : S.Link.is(cs, two, G.At.ground(), S.Bytes(_)); %Equal.sym(U32, S.Bytes(Mn.W(Mn.Pages(top))), O.Left(Gr.U(Mn.Pages(top)), 16n), Mn.page(Mn.Pages(top))) : S.Link.is(cs, two, G.At.ground(), _); %Mn.up(top, nt) : S.Link.is(cs, two, G.At.ground(), O.Left(_, 16n)); %r24 : S.Link.is(cs, two, G.At.ground(), O.Left(Pt.Up(_), 16n)); Ml.at.gd(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), My.bytes.some(Mk.First.word(Mk.Page.of(top)), (%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Mn.Near(_); Mn.whole.near(Mn.Pages(top), Mn.pages.most(top, nt))), K.le.trans(1n, top, Mk.First.word(Mk.Page.of(top)), K.le.trans(1n, Mn.T(13n, 32n), top, {==}, lp), tb))), (Ml.at.b0(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), (Ml.at.b1(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), (pl, (wse, (ti, (ho, (go,
          ((hs, (hl, ({==}, (tb, ((%r20 : S.Link.is(cs, two, U32.add(G.At.back(), 2), _); Ml.at.b2(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r22 : S.Link.is(cs, two, U32.add(G.At.back(), 3), _); Ml.at.b3(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r24 : S.Link.is(cs, two, U32.add(G.At.back(), 4), _); Ml.at.b4(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r26 : S.Link.is(cs, two, U32.add(G.At.back(), 5), _); Ml.at.b5(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ({==}, Gw.ends(bs, cs, Mn.W(p0), Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), to, full, end, ee, lt, lf, Gw.grows(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, af, al, kn, hp, lim, base, old, next, idle.of(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, me)))))))))))), ((lo, (hi, wide(Mn.Pages(top), Mk.First.word(Mk.Page.of(top)), fw, K.le.trans(Rt.Layout.old(Tu.layout()), top, Mk.First.word(Mk.Page.of(top)), (%eo : Gc.Le(_, top); old.top(hp, lim, base, old, from, to, top, end, olds, ns)), tb)))), ({==}, fn)))))))))))))))),
          (Mh.none.kept(c, m, shown, notes, olds, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds), old, top, Gc.Wd.place(from), Mk.First.word(Mk.Page.of(top)), U32.to_nat(Pt.Most(w, le, ep)), Mk.Piece.words(cl), N.Nursery.words(cl), U32.to_nat(G.Slack()), base, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next, aged.of(hp, lim, base, old, from, to, top, end, olds, ns), tb, eo, eb, zs, zn, below.shown(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, Mh.last.of(m, shown, notes, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds), fine)), below.notes(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, Mh.last.of(m, shown, notes, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds), fine)), cz, third.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th)), ((0n, (Ml.at.ho(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), Inl{{==}})), Ml.stays(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, 127n, 0, af, {==}, {==}, lla), (Inl{{==}}, ((cl, ((%ecl : S.Link.is(cs, two, G.At.class(), _); Ml.at.cl(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), room(N.Nursery.words(cl), Mk.First.word(Mk.Page.of(top)), Mk.First.word(Mk.Page.of(top)), U32.to_nat(Pt.Most(w, le, ep)), Mk.Piece.words(cl), K.le.refl(Mk.First.word(Mk.Page.of(top))), room.words(cl, hc)))), (top, ((%r24 : S.Link.is(cs, two, U32.add(G.At.back(), 4), _); Ml.at.b4(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (tb, Tb.kept(Hp.Mem.words(Nat.sub(top, Rt.Layout.old(Tu.layout())), m, Rt.Layout.old(Tu.layout())), Lw.Marked(nn, ms), bs, cs, Rt.Layout.old(Tu.layout()), Mw.others(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), cs, 1, dn, {==}), td)))))))))), (fourth.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th), (eb, Unit{}))),
          ((Ml.at.md(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), Inl{({==}, ((%r24 : S.Link.is(cs, two, G.At.base(), Pt.Up(_)); Ml.at.ba(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%eep : S.Link.is(cs, two, G.At.many(), Pt.Most(w, le, _)); %ele : S.Link.is(cs, two, G.At.many(), Pt.Most(w, _, Mw.X(bs, two, 1n, G.At.epoch()))); Ml.at.many(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%ecl : S.Link.is(cs, two, G.At.class(), _); Ml.at.cl(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (low.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, nt, kn), Mn.most.few(w, le, ep))))))}), (Mx.noted.first(U32.to_nat(Pt.Most(w, le, ep)), Mk.Page.of(top), cl, notes), low.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, nt, kn)))))), (a0, (ws, (((pl, (wse, (go, (lo, hi)))), ho), ((%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : S.Link.is(cs, two, G.At.ground(), S.Bytes(_)); %Equal.sym(U32, S.Bytes(Mn.W(Mn.Pages(top))), O.Left(Gr.U(Mn.Pages(top)), 16n), Mn.page(Mn.Pages(top))) : S.Link.is(cs, two, G.At.ground(), _); %Mn.up(top, nt) : S.Link.is(cs, two, G.At.ground(), O.Left(_, 16n)); %r24 : S.Link.is(cs, two, G.At.ground(), O.Left(Pt.Up(_), 16n)); Ml.at.gd(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (Ml.at.b0(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), (Ml.at.b1(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), ((%r20 : S.Link.is(cs, two, U32.add(G.At.back(), 2), _); Ml.at.b2(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r22 : S.Link.is(cs, two, U32.add(G.At.back(), 3), _); Ml.at.b3(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r24 : S.Link.is(cs, two, U32.add(G.At.back(), 4), _); Ml.at.b4(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (%r26 : S.Link.is(cs, two, U32.add(G.At.back(), 5), _); Ml.at.b5(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al))))))))))))))))

# With a checkpoint: it stays
# ---------------------------

def sure.old(h: Ss.Here, +m: H.Mem(), +a: Nat, +n: Nat, +b: Nat, s: N.Check.sure(Tu.layout(), h, m, a, n, b)) -> Gc.Le(Rt.Layout.old(Tu.layout()), b):
  match h s:
    case Ss.Here{_, _, _, _, _} Tuple{Tuple{_, Tuple{_, r}}, _}:
      K.le.trans(Rt.Layout.old(Tu.layout()), Nat.add(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), b, K.le.right(Rt.Layout.spare(Tu.layout()), Rt.Layout.old(Tu.layout())), r)

def le.one(j: Nat, +b: Nat, h: Gc.Le(1n, j)) -> Gc.Le(1n+b, Nat.add(j, b)):
  match j:
    case 0n:
      K.ff(Gc.Le(1n+b, b), h)
    case 1n+i:
      K.le.right(i, b)

def behind.old(+j: Nat, +b: Nat, +hp: Nat, +lim: Nat, +old: Nat, +top: Nat, +end: Nat, +jn: Gc.Le(Nat.add(j, b), Nat.add(64n, lim)), en: Ends(hp, lim, old, top, end), +j1: Gc.Le(1n, j)) -> Gc.Le(1n+b, old):
  match en:
    case (_, (a, _)):
      K.le.trans(1n+b, Nat.add(j, b), old, le.one(j, b, j1), K.le.trans(Nat.add(j, b), Nat.add(64n, lim), old, jn, a))

def hole.end(+j: Nat, +b: Nat, +lim: Nat, +old: Nat, +top: Nat, +x: Nat, +hp: Nat, +end: Nat, +jn: Gc.Le(Nat.add(j, b), Nat.add(64n, lim)), en: Ends(hp, lim, old, top, end), +tb: Gc.Le(top, x)) -> Gc.Le(Nat.add(j, b), x):
  match en:
    case (_, (a, (c, _))):
      K.le.trans(Nat.add(j, b), Nat.add(64n, lim), x, jn, K.le.trans(Nat.add(64n, lim), old, x, a, K.le.trans(old, top, x, c, tb)))

def hole.of(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +n: Nat, +pp: Nat, +j: Nat, +fine: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}), ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), +tp: Gc.Le(top, Mn.W(p)), en: Ends(hp, lim, old, top, end), +jn: Gc.Le(Nat.add(j, hp), Nat.add(64n, lim))) ->
    Hp.Spots.apart(Ap.app(Ap.app(H.Spots.cells(olds), shown), Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes)), hp, j):
  match ns en:
    case Tuple{_, (_, (_, (ag, _)))} Tuple{_, (no, _)}:
      Mx.hole(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, Gc.Wd.place(from), p, n, pp, j, fine, ag, tp, no, jn)

def regs.stay(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +cs: Mm.Buffers, +al: V.All(Mw.Next(True{}, g, x0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 23), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 27), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs), +k2: H.Mem(), +hp2: Nat, +lim2: Nat, +from2: Nt.Wd, +to2: Nt.Wd, +top2: Nat, +full2: Nat, +end2: Nat, +next2: Nt.Wd, +g2: Hp.Eng, +new2: H.Spots(), +old2: H.Spots(), +m: H.Mem(), +b: Nat, up: E.Ends.up(bs, cs), rg: N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, bs, m, b)) -> N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, cs, m, b):
  match rg:
    case (r1, (r2, (r3, (r4, (l2, (l3, (l4, (l5, (r9, en))))))))):
      (r1, (r2, (r3, (r4, ((%Ml.was(bs, two, 60n, S.Bytes(Gc.Wd.place(from2)), l2) : S.Link.is(cs, two, U32.add(G.At.back(), 2), _); Ml.at.b2(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 61n, S.Bytes(Gc.Wd.place(to2)), l3) : S.Link.is(cs, two, U32.add(G.At.back(), 3), _); Ml.at.b3(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 62n, S.Bytes(top2), l4) : S.Link.is(cs, two, U32.add(G.At.back(), 4), _); Ml.at.b4(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 63n, S.Bytes(full2), l5) : S.Link.is(cs, two, U32.add(G.At.back(), 5), _); Ml.at.b5(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), (r9, E.ends.go(bs, cs, to2, full2, end2, up, en))))))))))

def some.end(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +n: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +g: Bool, +p0: Nat, +qq: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +a0: Nat, +d: Ss.Call, +b: Nat, +k2: H.Mem(), +hp2: Nat, +lim2: Nat, +from2: Nt.Wd, +to2: Nt.Wd, +top2: Nat, +full2: Nat, +end2: Nat, +next2: Nt.Wd, +g2: Hp.Eng, +new2: H.Spots(), +old2: H.Spots(), +a2: Nat, +at2: U32, +ws2: List<&2, Nt.Wd>, +sm: Sw.Small(two), +h: Mw.Ready(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl)), +kn: Mc.Known(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq), +pd2: Mc.Paged(bs, p0, qq), +me: Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds), +ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), +rd: My.Reads(bs, two, from, to, top, full, end),
  +nt: Mn.Near(top), +hc: Mn.Class(cl), +ecl: {Mw.X(bs, two, 1n, G.At.class()) == cl : U32}, +ele: {Mw.X(bs, two, 1n, G.At.less()) == le : U32}, +eep: {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}, +lla: S.Link.is(bs, two, G.At.last(), 0), +eb: {base == Rt.Layout.start(Tu.layout()) : Nat}, +hb: {hp == b : Nat}, +jn: Gc.Le(Nat.add(N.Nursery.words(cl), b), Nat.add(64n, lim)), +en: Ends(hp, lim, old, top, end), +fine: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}),
  +lg: S.Link.is(bs, two, G.At.ground(), S.Bytes(b)), +nz: {U32.is_eq(S.Bytes(b), 0) == False{} : Bool}, +lb: S.Link.is(bs, two, G.At.back(), S.Bytes(a2)), +lb1: S.Link.is(bs, two, U32.inc(G.At.back()), at2), +pl: Lr.Place.at(nn, Ss.Call.fn(d), at2), +wse: {ws2 == Hp.Mem.words(List.length(&2, Nt.Wd, ws2), m, a2) : List<&2, Nt.Wd>},
  +ti: Ss.Here.tight(q, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}), +ho: Ss.Here.all(Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, Ss.Call.trees(d), ws2), +go: N.Call.goes(d), +rg: N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, bs, m, b), +su: N.Check.sure(Tu.layout(), Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, m, a2, List.length(&2, Nt.Wd, ws2), b), +kp: N.Check.kept(Tu.layout(), Some{d}, b, G.Mode.off(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}), +t2: Nat, +lt2: S.Link.is(bs, two, U32.add(G.At.back(), 4), S.Bytes(t2)), +le2: Gc.Le(t2, b), +tw2: Lw.Words(Hp.Mem.words(Nat.sub(t2, Rt.Layout.old(Tu.layout())), m, Rt.Layout.old(Tu.layout())), nn, ms, bs, 1, Rt.Layout.old(Tu.layout())), x: Sigma<&2, &2, Mm.Buffers, cs => K.P2(Mw.Done(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), cs), V.All(Mw.Next(True{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 23), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 27), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs))>) -> Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws1, cs}} : Maybe<&2, Me.St>}, Mk.Pieces.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, d, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs))>>>:
  match rd x:
    case Tuple{+r20, (+r22, (+r24, (+r26, _)))} Tuple{+cs, (+dn, +al)}:
      +af = {(h, (dn, (al, sm))) : Ms.After(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs)}
      +th = {Mc.then.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, af, al, kn, pd2, me, ns) : Mc.Then(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)}
      +fw = Mc.first.word(top, nt)
      +tb = {(%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Gc.Le(top, _); Mc.top.word(top, nt)) : Gc.Le(top, Mk.First.word(Mk.Page.of(top)))}
      +nw = Mc.nursery(cl, hc)
      +hj = {(%Equal.sym(Nat, hp, b, hb) : Gc.Le(Nat.add(N.Nursery.words(cl), _), Nat.add(64n, lim)); jn) : Gc.Le(Nat.add(N.Nursery.words(cl), hp), Nat.add(64n, lim))}
      +jw = {hole.end(N.Nursery.words(cl), b, lim, old, top, Mk.First.word(Mk.Page.of(top)), hp, end, jn, en, tb) : Gc.Le(Nat.add(N.Nursery.words(cl), b), Mk.First.word(Mk.Page.of(top)))}
      +bw = {K.le.trans(b, Nat.add(N.Nursery.words(cl), b), Mk.First.word(Mk.Page.of(top)), K.le.right(N.Nursery.words(cl), b), jw) : Gc.Le(b, Mk.First.word(Mk.Page.of(top)))}
      +pt = {third.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th) : N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top)))}
      (Le.Puts(V.Un(R.State.us(Pt.Made(True{}, True{}, g, S.Bytes(a0), 0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 23), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 27), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide()))), Ln.Areas(Ln.Halves(two))), vs), (cs, (Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), (dn, (first.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th), (second.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th),
        (((b, ((Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, (a2, (at2, (ws2, (((%Ml.was(bs, two, 124n, S.Bytes(b), lg) : S.Link.is(cs, two, G.At.ground(), _); Ml.at.gd(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), nz), ((%Ml.was(bs, two, 58n, S.Bytes(a2), lb) : S.Link.is(cs, two, G.At.back(), _); Ml.at.b0(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 59n, at2, lb1) : S.Link.is(cs, two, U32.inc(G.At.back()), _); Ml.at.b1(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (pl, (wse, (ti, (ho, (go, (regs.stay(vs, bs, two, v, n, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al, k2, hp2, lim2, from2, to2, top2, full2, end2, next2, g2, new2, old2, m, b, Gw.up(bs, cs, Mn.W(p0), Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), Gw.grows(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, af, al, kn, hp, lim, base, old, next, idle.of(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, me))), rg), su))))))))))))),
          (Mh.some.kept(d, m, shown, notes, olds, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}], old, top, Gc.Wd.place(from), b, Mk.First.word(Mk.Page.of(top)), U32.to_nat(Pt.Most(w, le, ep)), Mk.Piece.words(cl), N.Nursery.words(cl), U32.to_nat(G.Slack()), base, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next, aged.of(hp, lim, base, old, from, to, top, end, olds, ns), sure.old(Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, m, a2, List.length(&2, Nt.Wd, ws2), b, su), behind.old(N.Nursery.words(cl), b, hp, lim, old, top, end, jn, en, (%Equal.sym(Nat, N.Nursery.words(cl), Mn.W(Mn.Nursery.pages(cl)), nw) : Gc.Le(1n, _); K.le.trans(1n, 64n, Mn.W(Mn.Nursery.pages(cl)), {==}, Mr.whole64(Mn.Nursery.pages(cl), Mr.nursery.some(cl, hc))))), bw, eb, kp, past.low(0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next), b, Mk.First.word(Mk.Page.of(top)), bw, pt)), ((N.Nursery.words(cl), ((%Equal.sym(Nat, N.Nursery.words(cl), Mn.W(Mn.Nursery.pages(cl)), nw) : S.Link.is(cs, two, G.At.hole(), S.Bytes(_)); %Equal.sym(U32, S.Bytes(Mn.W(Mn.Nursery.pages(cl))), O.Left(Gr.U(Mn.Nursery.pages(cl)), 16n), Mn.page(Mn.Nursery.pages(cl))) : S.Link.is(cs, two, G.At.hole(), _); %Mn.nursery.bytes(cl, hc) : S.Link.is(cs, two, G.At.hole(), _); %ecl : S.Link.is(cs, two, G.At.hole(), Pt.Nb(_)); Ml.at.ho(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)),
          Inr{({==}, (past.low(0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next), Nat.add(N.Nursery.words(cl), b), Mk.First.word(Mk.Page.of(top)), jw, pt), (%hb : Hp.Spots.apart(Ap.app(H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), Mk.First.word(Mk.Page.of(top)), Mk.Piece.words(cl)), notes)), _, N.Nursery.words(cl)); %Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Hp.Spots.apart(Ap.app(H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), _, Mk.Piece.words(cl)), notes)), hp, N.Nursery.words(cl));
            hole.of(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, Mn.Pages(top), U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), N.Nursery.words(cl), fine, ns, Mc.top.word(top, nt), en, hj))))})), (Ml.stays(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, 127n, 0, af, {==}, {==}, lla), (Inl{{==}}, ((cl, ((%ecl : S.Link.is(cs, two, G.At.class(), _); Ml.at.cl(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), room(N.Nursery.words(cl), b, Mk.First.word(Mk.Page.of(top)), U32.to_nat(Pt.Most(w, le, ep)), Mk.Piece.words(cl), bw, room.words(cl, hc)))), (t2, ((%Ml.was(bs, two, 62n, S.Bytes(t2), lt2) : S.Link.is(cs, two, U32.add(G.At.back(), 4), _); Ml.at.b4(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (le2, Tb.kept(Hp.Mem.words(Nat.sub(t2, Rt.Layout.old(Tu.layout())), m, Rt.Layout.old(Tu.layout())), Lw.Marked(nn, ms), bs, cs, Rt.Layout.old(Tu.layout()), Mw.others(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), cs, 1, dn, {==}), tw2))))))))))), (fourth.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th), (eb, Unit{}))),
          ((Ml.at.md(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), Inl{({==}, ((%r24 : S.Link.is(cs, two, G.At.base(), Pt.Up(_)); Ml.at.ba(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%eep : S.Link.is(cs, two, G.At.many(), Pt.Most(w, le, _)); %ele : S.Link.is(cs, two, G.At.many(), Pt.Most(w, _, Mw.X(bs, two, 1n, G.At.epoch()))); Ml.at.many(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%ecl : S.Link.is(cs, two, G.At.class(), _); Ml.at.cl(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (low.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, nt, kn), Mn.most.few(w, le, ep))))))}), (Mx.noted.first(U32.to_nat(Pt.Most(w, le, ep)), Mk.Page.of(top), cl, notes), low.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, nt, kn))))))))))

