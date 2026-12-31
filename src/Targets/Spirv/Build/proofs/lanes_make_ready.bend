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
import ./lanes_make.bend as Mk
import ./lanes_make_links.bend as Ml
import ./lanes_make_memory.bend as Mx
import ./lanes_make_common.bend as Mc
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

def bytes.of(a: Nat, h: Gc.Le(1n, a)) -> {Nat.is_eq(Mn.T(3n, a), 0n) == False{} : Bool}:
  match a:
    case 0n:
      K.ff(({Nat.is_eq(Mn.T(3n, 0n), 0n) == False{} : Bool}), h)
    case 1n+_:
      {==}

# an address that is not that of the word 0
def bytes.some(+a: Nat, +near: Mn.Near(a), +h: Gc.Le(1n, a)) -> {U32.is_eq(S.Bytes(a), 0) == False{} : Bool}:
  %Equal.sym(Bool, U32.is_eq(S.Bytes(a), 0), Nat.is_eq(U32.to_nat(S.Bytes(a)), 0n), Na.eq.to(S.Bytes(a), 0)) : {_ == False{} : Bool}
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {Nat.is_eq(U32.to_nat(_), 0n) == False{} : Bool}
  %Equal.sym(Nat, U32.to_nat(Gr.U(Mn.T(3n, a))), Mn.T(3n, a), Pc.to.u(Mn.T(3n, a), Mp.fits8(a, near))) : {Nat.is_eq(_, 0n) == False{} : Bool}
  bytes.of(a, h)

def can(+bs: Mm.Buffers, +two: Nat, +w: U32, +fp: U32, +pd: U32, +fx: U32, +cl: U32, +le: U32, +ep: U32, +pg: U32, +top: Nat, +e24: {Mw.X(bs, two, 0n, 24) == S.Bytes(top) : U32}, +ecl: {Mw.X(bs, two, 1n, G.At.class()) == cl : U32}, +ele: {Mw.X(bs, two, 1n, G.At.less()) == le : U32}, +eep: {Mw.X(bs, two, 1n, G.At.epoch()) == ep : U32}, +epg: {Mw.X(bs, two, 0n, G.Pages.all()) == pg : U32}, h: Mk.Fits(top, w, le, ep, cl, pg)) -> {Pt.Can(0, fp, pd, fx, w, Pt.Piece.of(cl), Mw.X(bs, two, 1n, G.At.many()), Mw.X(bs, two, 1n, G.At.base()), Mw.X(bs, two, 1n, G.At.live()), Mw.X(bs, two, 1n, G.At.ground()), Mw.X(bs, two, 1n, G.At.hole()), Mw.X(bs, two, 1n, G.At.back()), Mw.X(bs, two, 1n, U32.add(G.At.back(), 1)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 2)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 3)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 4)), Mw.X(bs, two, 1n, U32.add(G.At.back(), 5)), Mw.X(bs, two, 1n, G.At.full()), Mw.X(bs, two, 1n, G.At.short()), Mw.X(bs, two, 1n, G.At.need()), Mw.X(bs, two, 1n, G.At.mode()), Mw.X(bs, two, 1n, G.At.class()), Mw.X(bs, two, 1n, G.At.less()), Mw.X(bs, two, 1n, G.At.epoch()), Mw.X(bs, two, 0n, 0), Mw.X(bs, two, 0n, 3), Mw.X(bs, two, 0n, 4), Mw.X(bs, two, 0n, 16), Mw.X(bs, two, 0n, 18), Mw.X(bs, two, 0n, 20), Mw.X(bs, two, 0n, 22), Mw.X(bs, two, 0n, 24), Mw.X(bs, two, 0n, 26), Mw.X(bs, two, 0n, 28), Mw.X(bs, two, 0n, G.Pages.used()), Mw.X(bs, two, 0n, G.Pages.all()), Mw.X(bs, two, 0n, G.Reg.start()), Mw.X(bs, two, 0n, G.Reg.old()), Mw.X(bs, two, 0n, G.Reg.lim()), Mw.X(bs, two, 0n, G.Reg.slide())) == True{} : Bool}:
  (+a, +b) = h
  %Equal.sym(U32, Mw.X(bs, two, 1n, G.At.less()), le, ele) : {U32.is_ne(Pt.Most(w, _, Mw.X(bs, two, 1n, G.At.epoch())), 0) && U32.is_ge(Mw.X(bs, two, 0n, G.Pages.all()), Pt.Need(Pt.Up(Mw.X(bs, two, 0n, 24)), Mw.X(bs, two, 1n, G.At.class()), Pt.Most(w, _, Mw.X(bs, two, 1n, G.At.epoch())), Pt.Piece.of(cl))) == True{} : Bool}
  %Equal.sym(U32, Mw.X(bs, two, 1n, G.At.epoch()), ep, eep) : {U32.is_ne(Pt.Most(w, le, _), 0) && U32.is_ge(Mw.X(bs, two, 0n, G.Pages.all()), Pt.Need(Pt.Up(Mw.X(bs, two, 0n, 24)), Mw.X(bs, two, 1n, G.At.class()), Pt.Most(w, le, _), Pt.Piece.of(cl))) == True{} : Bool}
  %Equal.sym(U32, Mw.X(bs, two, 0n, G.Pages.all()), pg, epg) : {U32.is_ne(Pt.Most(w, le, ep), 0) && U32.is_ge(_, Pt.Need(Pt.Up(Mw.X(bs, two, 0n, 24)), Mw.X(bs, two, 1n, G.At.class()), Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}
  %Equal.sym(U32, Mw.X(bs, two, 0n, 24), S.Bytes(top), e24) : {U32.is_ne(Pt.Most(w, le, ep), 0) && U32.is_ge(pg, Pt.Need(Pt.Up(_), Mw.X(bs, two, 1n, G.At.class()), Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}
  %Equal.sym(U32, Mw.X(bs, two, 1n, G.At.class()), cl, ecl) : {U32.is_ne(Pt.Most(w, le, ep), 0) && U32.is_ge(pg, Pt.Need(Pt.Up(S.Bytes(top)), _, Pt.Most(w, le, ep), Pt.Piece.of(cl))) == True{} : Bool}
  K.and.i(U32.is_ne(Pt.Most(w, le, ep), 0), U32.is_ge(pg, Pt.Need(Pt.Up(S.Bytes(top)), cl, Pt.Most(w, le, ep), Pt.Piece.of(cl))), a, b)

# the word that the code reads as the frame of the call
def slot.read(+nn: Lr.Nums, +bs: Mm.Buffers, +fr: Nat, +fp: U32, +pd: U32, +a: Nat, +e: {U32.add(fp, U32.add(pd, 6)) == Gr.U(fr) : U32}, h: Ls.Has(nn, Nt.Wd.adr{a}, bs, 0, fr)) -> {Me.Read(bs, 0, U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n))) == Some{S.Bytes(a)} : Maybe<&2, U32>}:
  %Equal.sym(U32, U32.add(fp, U32.add(pd, 6)), Gr.U(fr), e) : {Me.Read(bs, 0, U32.add(0, O.Left(_, 1n))) == Some{S.Bytes(a)} : Maybe<&2, U32>}
  %Equal.sym(U32, U32.add(0, O.Left(Gr.U(fr), 1n)), O.Left(Gr.U(fr), 1n), Gr.zero.l(O.Left(Gr.U(fr), 1n))) : {Me.Read(bs, 0, _) == Some{S.Bytes(a)} : Maybe<&2, U32>}
  %Nu.u32.from(fr) : {Me.Read(bs, 0, O.Left(_, 1n)) == Some{S.Bytes(a)} : Maybe<&2, U32>}
  Mp.low(nn, a, bs, fr, h)

def slot.miss(+bs: Mm.Buffers, +two: Nat, +fr: Nat, +fp: U32, +pd: U32, +sm: Sw.Small(two), +fd: Ae.Framed(two, fr, 1n), +e: {U32.add(fp, U32.add(pd, 6)) == Gr.U(fr) : U32}) -> R.Miss(Mw.Now(bs, two), Ln.Areas(Ln.Halves(two)), 0, 0, U32.add(0, O.Left(U32.add(fp, U32.add(pd, 6)), 1n))):
  %Mp.slot(two, fr, fp, pd, e) : R.Miss(Mw.Now(bs, two), Ln.Areas(Ln.Halves(two)), 0, 0, _)
  Mw.misses(Mw.Now(bs, two), 2n, 0, Mp.Three(two, fr), Mp.three.fine(two, fr, sm, fd), {==}, {==}, {==})

# The registers that Pieces.make reads
# ------------------------------------

def Regs(+hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd) -> Gc.Regs:
  Gc.Regs{hp, lim, from, to, top, full, end, next}

def adr.word(+nn: Lr.Nums, +bs: Mm.Buffers, +i: Nat, +x: Nt.Wd, e: {x == Nt.Wd.adr{Gc.Wd.place(x)} : Nt.Wd}, h: Ls.Has(nn, x, bs, 0, i)) -> {Me.Read(bs, 0, Ls.At(i)) == Some{S.Bytes(Gc.Wd.place(x))} : Maybe<&2, U32>}:
  Mp.low(nn, Gc.Wd.place(x), bs, i, (%e : Ls.Has(nn, _, bs, 0, i); h))

def Reads(+bs: Mm.Buffers, +two: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat) -> Data:
  Gc.And({Mw.X(bs, two, 0n, 20) == S.Bytes(Gc.Wd.place(from)) : U32}, Gc.And({Mw.X(bs, two, 0n, 22) == S.Bytes(Gc.Wd.place(to)) : U32}, Gc.And({Mw.X(bs, two, 0n, 24) == S.Bytes(top) : U32}, Gc.And({Mw.X(bs, two, 0n, 26) == S.Bytes(full) : U32}, {Mw.X(bs, two, 0n, 28) == S.Bytes(end) : U32}))))

def reads(+nn: Lr.Nums, +bs: Mm.Buffers, +two: Nat, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, ef: {from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, et: {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}, h: Ls.Words(Gc.Regs.words(Regs(hp, lim, from, to, top, full, end, next)), nn, bs, 0, 8n)) -> Reads(bs, two, from, to, top, full, end):
  match h:
    case (_, (_, (a, (b, (c, (d, (e, _))))))):
      (Mw.x.is(bs, two, 0n, 20, S.Bytes(Gc.Wd.place(from)), adr.word(nn, bs, 10n, from, ef, a)), (Mw.x.is(bs, two, 0n, 22, S.Bytes(Gc.Wd.place(to)), adr.word(nn, bs, 11n, to, et, b)), (Mw.x.is(bs, two, 0n, 24, S.Bytes(top), Mp.low(nn, top, bs, 12n, c)),
        (Mw.x.is(bs, two, 0n, 26, S.Bytes(full), Mp.low(nn, full, bs, 13n, d)), Mw.x.is(bs, two, 0n, 28, S.Bytes(end), Mp.low(nn, end, bs, 14n, e))))))

def marks(+hp: Nat, +lim: Nat, +base: Nat, +old: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: S.Space.fit(Tu.layout(), Mx.Held(hp, lim, base, old, from, to, top, full, end, next, olds))) -> Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd}):
  match h:
    case Tuple{_, Inl{Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{a, Tuple{b, _}}, _}}}}}}:
      (a, b)
    case Tuple{_, Inr{Tuple{e, _}}}:
      K.ff((Gc.And({from == Nt.Wd.adr{Gc.Wd.place(from)} : Nt.Wd}, {to == Nt.Wd.adr{Gc.Wd.place(to)} : Nt.Wd})), Equal.trans(Bool, False{}, Nat.is_eq(lim, lim), True{}, Equal.sym(Bool, Nat.is_eq(lim, lim), False{}, e), K.eq.refl(lim)))

def fit.of(+m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +s: S.Space, h: S.Cells.fine(Tu.layout(), S.Cells{m, shown, notes, [S.Lane{0n, s}]})) -> S.Space.fit(Tu.layout(), s):
  match h:
    case ((f, _), _):
      f

# How far the old space of one lane is
# ------------------------------------

def regs.deep(+y: Rt.Layout, +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +old: H.Spots(), +ey: {y == Tu.layout() : Rt.Layout}, +el: {lim == Rt.Layout.lim(Tu.layout()) : Nat}, h: Gc.Regs.fit(y, Regs(hp, lim, from, to, top, full, end, next), new, old)) -> Gc.Le(Mn.T(13n, 32n), top):
  match h:
    case Inl{(_, (_, (_, ((_, (_, ag)), _))))}:
      K.le.trans(Mn.T(13n, 32n), Rt.Layout.old(Tu.layout()), top, {==}, (%ey : Gc.Le(Rt.Layout.old(_), top); Ap.aged.le(old, Rt.Layout.old(y), top, Gc.Wd.place(from), ag)))
    case Inr{(a, _)}:
      K.ff((Gc.Le(Mn.T(13n, 32n), top)), (%el : Gc.Le(Rt.Layout.old(Tu.layout()), _); %ey : Gc.Le(Rt.Layout.old(_), lim); a))

def live.fit(+y: Rt.Layout, +q: Gc.Lim, +max: Nat, +r: Gc.Regs, g: Hp.Eng, +new: H.Spots(), +old: H.Spots(), h: Hp.Live(y, q, max, r, g, new, old)) -> Gc.Regs.fit(y, r, new, old):
  match g h:
    case Hp.Eng{_, _, _} Tuple{Tuple{_, Tuple{fit, _}}, _}:
      fit

def deep(q: Ss.Fix, +k: H.Mem(), +hp: Nat, +lim: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +g: Hp.Eng, +new: H.Spots(), +old: H.Spots(), +ey: {Mk.Fix.layout(q) == Tu.layout() : Rt.Layout}, +el: {lim == Rt.Layout.lim(Tu.layout()) : Nat}, h: Ss.Here.tight(q, Ss.Here{k, Regs(hp, lim, from, to, top, full, end, next), g, new, old})) -> Gc.Le(Mn.T(13n, 32n), top):
  match q h:
    case Ss.Fix{+y, +lq, +max, +st, +ps} Tuple{li, _}:
      regs.deep(y, hp, lim, from, to, top, full, end, next, new, old, ey, el, live.fit(y, lq, max, Regs(hp, lim, from, to, top, full, end, next), g, new, old, Shp.live.out(y, lq, max, st, ps, k, Regs(hp, lim, from, to, top, full, end, next), g, new, old, li)))

