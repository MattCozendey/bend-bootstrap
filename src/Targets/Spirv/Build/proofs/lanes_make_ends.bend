# lanes: Pieces.make gives the state with the pieces and the checkpoint
# ====================================================================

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
import ./lanes_show.bend as Sho
import ./lanes_make.bend as Mk
import ./lanes_make_links.bend as Ml
import ./lanes_make_memory.bend as Mx
import ./lanes_make_common.bend as Mc
import ./lanes_make_ready.bend as My
import ./lanes_areas.bend as Ae
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../../../Compiler/Select/proofs/sim_heap.bend as Shp
import ../../Machine/proofs/lets.bend as Le
import ./lanes_pieces.bend as P
import ./lanes_words.bend as Lw
import ./lanes_checkpoint.bend as Ck
import ./lanes_make_ground.bend as Mg
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_fresh.bend as Fr
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ../../tuning.bend as Tu
import ../../../../Compiler/Runtime/proofs/arr_hold.bend as Ah
import ../../../../Compiler/Runtime/proofs/arr_spec.bend as Ab
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Shared/proofs/u32.bend as U321
import ./lanes_clean_code.bend as Cc
import ../../../../Shared/proofs/numop.bend as Q
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/turn.bend as Tn
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Machine/proofs/spares.bend as Sp

def first.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> Gc.And(S.Cells.fine(Tu.layout(), Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Gc.And(N.Spaces.order([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Tu.layout()), Mk.Cells.there(Tu.layout(), cs, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)))):
  match h:
    case (a, _):
      a

def second.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> Gc.And(S.Space.at(nn, cs, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)), Mk.Arrays.full(Tu.layout(), nn, cs, m, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next))):
  match h:
    case (_, (a, _)):
      a

def third.of(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +p: Bool, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +p0: Nat, +qq: Nat, +cs: Mm.Buffers, +nn: Lr.Nums, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: Mc.Then(vs, bs, two, v, n, p, g, x0, fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)) -> N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top))):
  match h:
    case (_, (_, a)):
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

# What the cells give
# -------------------

def olds.within(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +end: Nat, +olds: H.Spots(), h: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds)) -> Ap.Within(olds, old, top):
  match h:
    case (_, (_, (_, (ag, _)))):
      Ap.aged.within(olds, old, top, Gc.Wd.place(from), ag)

def cells.below(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]})) ->
  Gc.And(S.Spots.below(shown, old), S.Spots.below(notes, old)):
  match h:
    case (_, ((_, (a, (b, _))), _)):
      (a, b)

def nursed.top(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +end: Nat, +olds: H.Spots(), h: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds)) -> Gc.Le(old, top):
  match h:
    case (_, (_, (_, (ag, _)))):
      Ap.aged.le(olds, old, top, Gc.Wd.place(from), ag)

# what the state says of the places, in the words of the first checkpoint
def first.kept(+c: Ss.Call, +bs: Mm.Buffers, +nn: Lr.Nums, +p0: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +a: Nat, +ln: Nat, +b: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +e: Nat, +mo: U32,
  +ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), me: Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds), +hs: {hp == Rt.Layout.start(Tu.layout()) : Nat}, +tb: Gc.Le(top, b), fs: Mk.First(Tu.layout(), m, shown, olds, old, top, a, ln),
  pt: N.Spaces.past([S.Lane{0n, Ck.After(Tu.layout(), k, base, n, b, p, nb, e, next)}], b)) -> N.Check.kept(Tu.layout(), Some{c}, b, mo, S.Cells{m, Mg.Shown(shown, olds), Ap.app(Fr.Pieces(n, b, p), notes), [S.Lane{0n, Ck.After(Tu.layout(), k, base, n, b, p, nb, e, next)}]}):
  match me fs:
    case Tuple{(+fine, (+od, +wa)), _} Tuple{+eo, (_, (_, sh))}:
      +wo = {olds.within(hp, lim, base, old, from, to, top, end, olds, ns) : Ap.Within(olds, old, top)}
      +bl = {cells.below(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, fine) : Gc.And(S.Spots.below(shown, old), S.Spots.below(notes, old))}
      +or = {Mc.order.of(hp, lim, base, old, from, to, top, full, end, next, olds, od) : Gc.And(Gc.Le(base, hp), Gc.Le(Sho.Near(Tu.layout(), lim), old))}
      +ot = {nursed.top(hp, lim, base, old, from, to, top, end, olds, ns) : Gc.Le(old, top)}
      +ob = {K.le.trans(old, top, b, ot, tb) : Gc.Le(old, b)}
      ((pt, Mg.first.clear(Tu.layout(), b, n, p, nb, k, base, e, next, notes, (%eo : Gc.Le(_, b); ob), (%eo : S.Spots.below(notes, _); L.snd(S.Spots.below(shown, old), S.Spots.below(notes, old), bl)), Mc.there.w4(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, bs, wa),
          K.le.trans(base, hp, Rt.Layout.old(Tu.layout()), L.fst(Gc.Le(base, hp), Gc.Le(Sho.Near(Tu.layout(), lim), old), or), (%Equal.sym(Nat, hp, Rt.Layout.start(Tu.layout()), hs) : Gc.Le(_, Rt.Layout.old(Tu.layout())); {==})))),
        Mg.first.cells(m, shown, olds, old, top, b, ob, tb, L.fst(S.Spots.below(shown, old), S.Spots.below(notes, old), bl), wo, sh))

# and in those of one that is there
def more.kept(+d: Ss.Call, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +b: Nat, +b1: Nat, +n: Nat, +p: Nat, +nb: Nat, +k: Nat, +e: Nat, +mo: U32, +mo1: U32,
  +ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), +lb: Gc.Le(Rt.Layout.old(Tu.layout()), b), +bb: Gc.Le(b, b1), kp: N.Check.kept(Tu.layout(), Some{d}, b, mo, S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}),
  pt: N.Spaces.past([S.Lane{0n, Ck.After(Tu.layout(), k, base, n, b1, p, nb, e, next)}], b)) -> N.Check.kept(Tu.layout(), Some{d}, b, mo1, S.Cells{m, Mg.Shown(shown, olds), Ap.app(Fr.Pieces(n, b1, p), notes), [S.Lane{0n, Ck.After(Tu.layout(), k, base, n, b1, p, nb, e, next)}]}):
  match kp:
    case ((+ps, +cl), sc):
      ((pt, Mg.more.clear(Tu.layout(), b, b1, n, p, nb, k, base, e, next, notes, hp, lim, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{Nil{}, olds}, lb, bb, cl)),
        Mg.more.cells(m, shown, olds, hp, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{Nil{}, olds}, top, b, ps, olds.within(hp, lim, base, old, from, to, top, end, olds, ns), sc))

# where the words of the first call are
def first.sure(+k: H.Mem(), +r: Gc.Regs, +e: Hp.Eng, +new: H.Spots(), +olds: H.Spots(), +shown: H.Spots(), +old: Nat, +top: Nat, +a: Nat, +ln: Nat, +b: Nat, +tb: Gc.Le(top, b), fs: Mk.First(Tu.layout(), k, shown, olds, old, top, a, ln)) -> N.Check.sure(Tu.layout(), Ss.Here{k, r, e, new, olds}, k, a, ln, b):
  match fs:
    case (_, ((lo, hi), (nf, _))):
      ((lo, K.le.trans(Nat.add(ln, a), top, b, hi, tb)), ({==}, nf))

def sure.old(+y: Rt.Layout, h: Ss.Here, +m: H.Mem(), +a: Nat, +n: Nat, +b: Nat, s: N.Check.sure(y, h, m, a, n, b)) -> Gc.Le(Rt.Layout.old(y), b):
  match h s:
    case Ss.Here{_, _, _, _, _} Tuple{Tuple{lo, hi}, _}:
      K.le.trans(Rt.Layout.old(y), a, b, lo, K.le.trans(a, Nat.add(n, a), b, K.le.right(n, a), hi))

# Without a checkpoint: the call that goes on is it
# -------------------------------------------------

def none.end(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +n: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +g: Bool, +p0: Nat, +qq: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +a0: Nat, +ws: List<&2, Nt.Wd>, +e: Hp.Eng, +sm: Sw.Small(two), +h: Mw.Ready(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl)), +kn: Mc.Known(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq), +pd2: Mc.Paged(bs, p0, qq), +me: Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds), +ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), +rd: My.Reads(bs, two, from, to, top, full, end),
  +nt: Mn.Near(top), +hc: Mn.Class(cl), +ecl: {Mw.X(bs, two, 1n, G.At.class()) == cl : U32}, +ele: {Mw.X(bs, two, 1n, G.At.less()) == le : U32}, +eep: {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}, +lla: S.Link.is(bs, two, G.At.last(), 0), +lp: Gc.Le(Mn.T(13n, 32n), top), +hs: {hp == Rt.Layout.start(Tu.layout()) : Nat}, +hl: {lim == Rt.Layout.lim(Tu.layout()) : Nat}, +pl: Lr.Place.at(nn, Ss.Call.fn(c), fx), +wse: {ws == Hp.Mem.words(List.length(&2, Nt.Wd, ws), m, a0) : List<&2, Nt.Wd>}, +ti: Ss.Here.tight(q, Ss.Here{m, My.Regs(hp, lim, from, to, top, full, end, next), e, Nil{}, olds}), +ho: Ss.Here.all(Ss.Here{m, My.Regs(hp, lim, from, to, top, full, end, next), e, Nil{}, olds}, Ss.Call.trees(c), ws), +go: N.Call.goes(c), +fs: Mk.First(Tu.layout(), m, shown, olds, old, top, a0, List.length(&2, Nt.Wd, ws)), x: Sigma<&2, &2, Mm.Buffers, cs => K.P2(Mw.Done(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), cs), V.All(Mw.Next(False{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs))>) -> Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws1, cs}} : Maybe<&2, Me.St>}, Mk.Pieces.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, c, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs))>>>:
  match rd x:
    case Tuple{+r20, (+r22, (+r24, (+r26, _)))} Tuple{+cs, (+dn, +al)}:
      +af = {(h, (dn, (al, sm))) : Ms.After(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs)}
      +th = {Mc.then.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, af, al, kn, pd2, me, ns) : Mc.Then(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)}
      +fw = Mc.first.word(top, nt)
      +tb = {(%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Gc.Le(top, _); Mc.top.word(top, nt)) : Gc.Le(top, Mk.First.word(Mk.Page.of(top)))}
      (Le.Puts(V.Un(R.State.us(Pt.Made(True{}, False{}, g, S.Bytes(a0), 0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide()))), Ln.Areas(Ln.Halves(two))), vs), (cs, (Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), (dn, (first.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th), (second.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th),
        ((Mk.First.word(Mk.Page.of(top)), ((Ss.Here{m, My.Regs(hp, lim, from, to, top, full, end, next), e, Nil{}, olds}, (a0, (fx, (ws, (((%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : S.Link.is(cs, two, G.At.ground(), S.Bytes(_)); %Equal.sym(U32, S.Bytes(Mn.W(Mn.Pages(top))), O.Left(Gr.U(Mn.Pages(top)), 16n), Mn.page(Mn.Pages(top))) : S.Link.is(cs, two, G.At.ground(), _); %Mn.up(top, nt) : S.Link.is(cs, two, G.At.ground(), O.Left(_, 16n)); %r24 : S.Link.is(cs, two, G.At.ground(), O.Left(Pt.Up(_), 16n)); Ml.at.gd(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), My.bytes.some(Mk.First.word(Mk.Page.of(top)), (%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Mn.Near(_); Mn.whole.near(Mn.Pages(top), Mn.pages.most(top, nt))), K.le.trans(1n, top, Mk.First.word(Mk.Page.of(top)), K.le.trans(1n, Mn.T(13n, 32n), top, {==}, lp), tb))), (Ml.at.b0(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), (Ml.at.b1(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), (pl, (wse, (ti, (ho, (go, (
          (hs, (hl, ({==}, (tb, ((%r20 : S.Link.is(cs, two, U32.add(G.At.back(), 2), _); Ml.at.b2(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r22 : S.Link.is(cs, two, U32.add(G.At.back(), 3), _); Ml.at.b3(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r24 : S.Link.is(cs, two, U32.add(G.At.back(), 4), _); Ml.at.b4(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%r26 : S.Link.is(cs, two, U32.add(G.At.back(), 5), _); Ml.at.b5(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), {==}))))))))), first.sure(m, My.Regs(hp, lim, from, to, top, full, end, next), e, Nil{}, olds, shown, old, top, a0, List.length(&2, Nt.Wd, ws), Mk.First.word(Mk.Page.of(top)), tb, fs))))))))))))),
          (first.kept(c, bs, nn, p0, m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, a0, List.length(&2, Nt.Wd, ws), Mk.First.word(Mk.Page.of(top)), U32.to_nat(Pt.Most(w, le, ep)), Mk.Piece.words(cl), Mk.Nursery.words(cl), U32.to_nat(G.Slack()), Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), G.Mode.many(), ns, me, hs, tb, fs, third.of(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th)), ((0n, (Ml.at.ho(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), Inl{{==}})), (Ml.stays(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, 127n, 0, af, {==}, {==}, lla), Inl{{==}}))))),
          ((Ml.at.md(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), Inl{({==}, ((%r24 : S.Link.is(cs, two, G.At.base(), Pt.Up(_)); Ml.at.ba(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%eep : S.Link.is(cs, two, G.At.many(), Pt.Most(w, le, _)); %ele : S.Link.is(cs, two, G.At.many(), Pt.Most(w, _, Mw.X(bs, two, 1n, G.At.epoch()))); Ml.at.many(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (%ecl : S.Link.is(cs, two, G.At.class(), _); Ml.at.cl(vs, bs, two, v, n, False{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)))))}), Mx.noted.first(U32.to_nat(Pt.Most(w, le, ep)), Mk.Page.of(top), cl, notes)))))))))

# With a checkpoint: it stays
# ---------------------------

def hole.end(+j: Nat, +b: Nat, +lim: Nat, +old: Nat, +top: Nat, +x: Nat, +hp: Nat, +end: Nat, +jn: Gc.Le(Nat.add(j, b), Nat.add(64n, lim)), en: Ends(hp, lim, old, top, end), +tb: Gc.Le(top, x)) -> Gc.Le(Nat.add(j, b), x):
  match en:
    case (_, (a, (c, _))):
      K.le.trans(Nat.add(j, b), Nat.add(64n, lim), x, jn, K.le.trans(Nat.add(64n, lim), old, x, a, K.le.trans(old, top, x, c, tb)))

def hole.of(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +n: Nat, +pp: Nat, +j: Nat, +fine: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}), ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), +tp: Gc.Le(top, Mn.W(p)), en: Ends(hp, lim, old, top, end), +jn: Gc.Le(Nat.add(j, hp), Nat.add(64n, lim))) ->
    Hp.Spots.apart(Ap.app(Ap.app(H.Spots.cells(olds), shown), Ap.app(Fr.Pieces(n, Mn.W(p), Mn.W(pp)), notes)), hp, j):
  match ns en:
    case Tuple{_, (_, (_, (ag, _)))} Tuple{_, (no, _)}:
      Mx.hole(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, Gc.Wd.place(from), p, n, pp, j, fine, ag, tp, no, jn)

def regs.stay(+vs: List<&2, U32>, +bs: Mm.Buffers, +two: Nat, +v: Mm.Buffers, +n: U32, +g: Bool, +x0: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +top: Nat, +cs: Mm.Buffers, +al: V.All(Mw.Next(True{}, g, x0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs), +k2: H.Mem(), +hp2: Nat, +lim2: Nat, +from2: Nt.Wd, +to2: Nt.Wd, +top2: Nat, +full2: Nat, +end2: Nat, +next2: Nt.Wd, +g2: Hp.Eng, +new2: H.Spots(), +old2: H.Spots(), +m: H.Mem(), +b: Nat, rg: N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, bs, m, b)) -> N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, cs, m, b):
  match rg:
    case (r1, (r2, (r3, (r4, (l2, (l3, (l4, (l5, r9)))))))):
      (r1, (r2, (r3, (r4, ((%Ml.was(bs, two, 60n, S.Bytes(Gc.Wd.place(from2)), l2) : S.Link.is(cs, two, U32.add(G.At.back(), 2), _); Ml.at.b2(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 61n, S.Bytes(Gc.Wd.place(to2)), l3) : S.Link.is(cs, two, U32.add(G.At.back(), 3), _); Ml.at.b3(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 62n, S.Bytes(top2), l4) : S.Link.is(cs, two, U32.add(G.At.back(), 4), _); Ml.at.b4(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 63n, S.Bytes(full2), l5) : S.Link.is(cs, two, U32.add(G.At.back(), 5), _); Ml.at.b5(vs, bs, two, v, n, True{}, g, x0, fp, pd, fx, w, cl, le, ep, top, cs, al)), r9))))))))

def some.end(+bb: S.Blocks(), +nn: Lr.Nums, +tp: Nat, +two: Nat, +ms: Lw.Marks(), +q: Ss.Fix, +c: Ss.Call, +vs: List<&2, U32>, +bs: Mm.Buffers, +v: Mm.Buffers, +n: U32, +fp: U32, +pd: U32, +fx: U32, +w: U32, +cl: U32, +le: U32, +ep: U32, +g: Bool, +p0: Nat, +qq: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +a0: Nat, +d: Ss.Call, +b: Nat, +k2: H.Mem(), +hp2: Nat, +lim2: Nat, +from2: Nt.Wd, +to2: Nt.Wd, +top2: Nat, +full2: Nat, +end2: Nat, +next2: Nt.Wd, +g2: Hp.Eng, +new2: H.Spots(), +old2: H.Spots(), +a2: Nat, +at2: U32, +ws2: List<&2, Nt.Wd>, +sm: Sw.Small(two), +h: Mw.Ready(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl)), +kn: Mc.Known(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq), +pd2: Mc.Paged(bs, p0, qq), +me: Mc.Memory(bs, nn, p0, top, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds), +ns: Cp.Nursed(Tu.layout(), hp, lim, base, old, hp, from, to, top, end, olds), +rd: My.Reads(bs, two, from, to, top, full, end),
  +nt: Mn.Near(top), +hc: Mn.Class(cl), +ecl: {Mw.X(bs, two, 1n, G.At.class()) == cl : U32}, +ele: {Mw.X(bs, two, 1n, G.At.less()) == le : U32}, +eep: {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}, +lla: S.Link.is(bs, two, G.At.last(), 0), +hb: {hp == b : Nat}, +jn: Gc.Le(Nat.add(Mk.Nursery.words(cl), b), Nat.add(64n, lim)), +en: Ends(hp, lim, old, top, end), +fine: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}),
  +lg: S.Link.is(bs, two, G.At.ground(), S.Bytes(b)), +nz: {U32.is_eq(S.Bytes(b), 0) == False{} : Bool}, +lb: S.Link.is(bs, two, G.At.back(), S.Bytes(a2)), +lb1: S.Link.is(bs, two, U32.inc(G.At.back()), at2), +pl: Lr.Place.at(nn, Ss.Call.fn(d), at2), +wse: {ws2 == Hp.Mem.words(List.length(&2, Nt.Wd, ws2), m, a2) : List<&2, Nt.Wd>},
  +ti: Ss.Here.tight(q, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}), +ho: Ss.Here.all(Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, Ss.Call.trees(d), ws2), +go: N.Call.goes(d), +rg: N.Check.regs(Tu.layout(), two, Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, bs, m, b), +su: N.Check.sure(Tu.layout(), Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, m, a2, List.length(&2, Nt.Wd, ws2), b), +kp: N.Check.kept(Tu.layout(), Some{d}, b, G.Mode.none(), S.Cells{m, shown, notes, [S.Lane{0n, Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds)}]}), x: Sigma<&2, &2, Mm.Buffers, cs => K.P2(Mw.Done(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), cs), V.All(Mw.Next(True{}, g, S.Bytes(a0), fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())), Ln.Areas(Ln.Halves(two)), 0, cs))>) -> Sigma<&2, &2, List<&2, U32>, ws1 => Sigma<&2, &2, Mm.Buffers, cs => Sigma<&2, &2, Nat, e2 => Gc.And({Me.Code.run(G.Group.slice(G.Pieces.make()), n, 0, 0, vs, bs) == Some{Me.St{ws1, cs}} : Maybe<&2, Me.St>}, Mk.Pieces.now(N.Prog{bb, nn, Tu.layout(), tp, two, ms}, q, d, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mk.Cells.next(Tu.layout(), m, shown, notes, olds, base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, e2, next), cs))>>>:
  match rd x:
    case Tuple{+r20, (+r22, (+r24, (+r26, _)))} Tuple{+cs, (+dn, +al)}:
      +af = {(h, (dn, (al, sm))) : Ms.After(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs)}
      +th = {Mc.then.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, af, al, kn, pd2, me, ns) : Mc.Then(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds)}
      +fw = Mc.first.word(top, nt)
      +tb = {(%Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Gc.Le(top, _); Mc.top.word(top, nt)) : Gc.Le(top, Mk.First.word(Mk.Page.of(top)))}
      +nw = Mc.nursery(cl, hc)
      +hj = {(%Equal.sym(Nat, hp, b, hb) : Gc.Le(Nat.add(Mk.Nursery.words(cl), _), Nat.add(64n, lim)); jn) : Gc.Le(Nat.add(Mk.Nursery.words(cl), hp), Nat.add(64n, lim))}
      +jw = {hole.end(Mk.Nursery.words(cl), b, lim, old, top, Mk.First.word(Mk.Page.of(top)), hp, end, jn, en, tb) : Gc.Le(Nat.add(Mk.Nursery.words(cl), b), Mk.First.word(Mk.Page.of(top)))}
      +bw = {K.le.trans(b, Nat.add(Mk.Nursery.words(cl), b), Mk.First.word(Mk.Page.of(top)), K.le.right(Mk.Nursery.words(cl), b), jw) : Gc.Le(b, Mk.First.word(Mk.Page.of(top)))}
      +pt = {third.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th) : N.Spaces.past([S.Lane{0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next)}], Mk.First.word(Mk.Page.of(top)))}
      (Le.Puts(V.Un(R.State.us(Pt.Made(True{}, True{}, g, S.Bytes(a0), 0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide()))), Ln.Areas(Ln.Halves(two))), vs), (cs, (Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), (dn, (first.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th), (second.of(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, p0, qq, cs, nn, m, shown, notes, hp, lim, base, old, from, to, full, end, next, olds, th),
        ((b, ((Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, (a2, (at2, (ws2, (((%Ml.was(bs, two, 124n, S.Bytes(b), lg) : S.Link.is(cs, two, G.At.ground(), _); Ml.at.gd(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), nz), ((%Ml.was(bs, two, 58n, S.Bytes(a2), lb) : S.Link.is(cs, two, G.At.back(), _); Ml.at.b0(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%Ml.was(bs, two, 59n, at2, lb1) : S.Link.is(cs, two, U32.inc(G.At.back()), _); Ml.at.b1(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (pl, (wse, (ti, (ho, (go, (regs.stay(vs, bs, two, v, n, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al, k2, hp2, lim2, from2, to2, top2, full2, end2, next2, g2, new2, old2, m, b, rg), su))))))))))))),
          (more.kept(d, m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, b, Mk.First.word(Mk.Page.of(top)), U32.to_nat(Pt.Most(w, le, ep)), Mk.Piece.words(cl), Mk.Nursery.words(cl), U32.to_nat(G.Slack()), Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), G.Mode.none(), G.Mode.many(), ns, sure.old(Tu.layout(), Ss.Here{k2, My.Regs(hp2, lim2, from2, to2, top2, full2, end2, next2), g2, new2, old2}, m, a2, List.length(&2, Nt.Wd, ws2), b, su), bw, kp, past.low(0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next), b, Mk.First.word(Mk.Page.of(top)), bw, pt)), ((Mk.Nursery.words(cl), ((%Equal.sym(Nat, Mk.Nursery.words(cl), Mn.W(Mn.Nursery.pages(cl)), nw) : S.Link.is(cs, two, G.At.hole(), S.Bytes(_)); %Equal.sym(U32, S.Bytes(Mn.W(Mn.Nursery.pages(cl))), O.Left(Gr.U(Mn.Nursery.pages(cl)), 16n), Mn.page(Mn.Nursery.pages(cl))) : S.Link.is(cs, two, G.At.hole(), _); %Mn.nursery.bytes(cl, hc) : S.Link.is(cs, two, G.At.hole(), _); %ecl : S.Link.is(cs, two, G.At.hole(), Pt.Nb(_)); Ml.at.ho(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)),
          Inr{({==}, (past.low(0n, Mk.Behind(Tu.layout(), base, Mk.Page.of(top), Pt.Most(w, le, ep), cl, Mn.W(Mr.Pages.next(g, p0, w, cl, le, ep, top)), next), Nat.add(Mk.Nursery.words(cl), b), Mk.First.word(Mk.Page.of(top)), jw, pt), (%hb : Hp.Spots.apart(Ap.app(H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), Mk.First.word(Mk.Page.of(top)), Mk.Piece.words(cl)), notes)), _, Mk.Nursery.words(cl)); %Equal.sym(Nat, Mk.First.word(Mk.Page.of(top)), Mn.W(Mn.Pages(top)), fw) : Hp.Spots.apart(Ap.app(H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(Fr.Pieces(U32.to_nat(Pt.Most(w, le, ep)), _, Mk.Piece.words(cl)), notes)), hp, Mk.Nursery.words(cl));
            hole.of(m, shown, notes, hp, lim, base, old, from, to, top, full, end, next, olds, Mn.Pages(top), U32.to_nat(Pt.Most(w, le, ep)), N.Piece.pages(cl), Mk.Nursery.words(cl), fine, ns, Mc.top.word(top, nt), en, hj))))})), (Ml.stays(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, 127n, 0, af, {==}, {==}, lla), Inl{{==}}))))),
          ((Ml.at.md(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al), Inl{({==}, ((%r24 : S.Link.is(cs, two, G.At.base(), Pt.Up(_)); Ml.at.ba(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), ((%eep : S.Link.is(cs, two, G.At.many(), Pt.Most(w, le, _)); %ele : S.Link.is(cs, two, G.At.many(), Pt.Most(w, _, Mw.X(bs, two, 1n, G.At.epoch()))); Ml.at.many(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)), (%ecl : S.Link.is(cs, two, G.At.class(), _); Ml.at.cl(vs, bs, two, v, n, True{}, g, S.Bytes(a0), fp, pd, fx, w, cl, le, ep, top, cs, al)))))}), Mx.noted.first(U32.to_nat(Pt.Most(w, le, ep)), Mk.Page.of(top), cl, notes)))))))))

