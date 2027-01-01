# lanes: the cells after a turn that shows
# ========================================
#
# From the state of the cells before the turn to the cells with the space that the lane has after it, Ss.Showed. All that ./lanes_shows_cells.bend and ./lanes_shows_free.bend ask of the places comes from the clauses of the state: Space.fit, Spaces.order, and that a call finds no words past the room.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Machine/proofs/slice_view.bend as Vw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_fresh.bend as Fr
import ./lanes_show.bend as Sh
import ./lanes_watch.bend as Wa
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_show_space.bend as Ss
import ./lanes_records.bend as Rs
import ./lanes_records_kept.bend as Rk
import ./lanes_shows_cells.bend as Ce
import ./lanes_shows_free.bend as Fe

# Two places of 4 GB with other numbers have other bytes
# ------------------------------------------------------

def side(a: Nat, b: Nat, h: {Nat.is_eq(a, b) == False{} : Bool}) -> Gc.Alt(Gc.Le(1n+a, b), Gc.Le(1n+b, a)):
  match a b h:
    case 0n 0n e:
      K.ft(Gc.Alt(Gc.Le(1n, 0n), Gc.Le(1n, 0n)), e)
    case 0n 1n+(+q) _:
      Inl{K.le.of_zero(q)}
    case 1n+(+p) 0n _:
      Inr{K.le.of_zero(p)}
    case 1n+p 1n+q e:
      side(p, q, e)

def bytes.less(+a: Nat, +b: Nat, +ha: Mn.Near(a), +hb: Mn.Near(b), +l: Gc.Le(1n+a, b)) -> {U32.is_eq(S.Bytes(a), S.Bytes(b)) == False{} : Bool}:
  +x = Mn.T(3n, a)
  %Equal.sym(U32, S.Bytes(a), Gr.U(Mn.T(3n, a)), Mn.bytes(a)) : {U32.is_eq(_, S.Bytes(b)) == False{} : Bool}
  %Equal.sym(U32, S.Bytes(b), Gr.U(Mn.T(3n, b)), Mn.bytes(b)) : {U32.is_eq(Gr.U(Mn.T(3n, a)), _) == False{} : Bool}
  Vw.u.ne.if(U32.is_eq(Gr.U(Mn.T(3n, a)), Gr.U(Mn.T(3n, b))), Mn.T(3n, a), Mn.T(3n, b), Mp.fits8(a, ha), Mp.fits8(b, hb), K.le.lt(Mn.T(3n, a), Mn.T(3n, b), K.le.trans(1n+x, 8n+x, Mn.T(3n, b), Li.le([x], [], Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.a{Li.E.k{8n}, Li.E.v{0n}}, Unit{}, {==}), Dou.times2.le(3n, 1n+a, b, l))), {==})

def bytes.side(+a: Nat, +b: Nat, +ha: Mn.Near(a), +hb: Mn.Near(b), h: Gc.Alt(Gc.Le(1n+a, b), Gc.Le(1n+b, a))) -> {U32.is_eq(S.Bytes(a), S.Bytes(b)) == False{} : Bool}:
  match h:
    case Inl{l}:
      bytes.less(a, b, ha, hb, l)
    case Inr{l}:
      Q.eq.sym(S.Bytes(b), S.Bytes(a), False{}, bytes.less(b, a, hb, ha, l))

def same.no(-G: Type, +x: U32, e: {U32.is_eq(x, x) == False{} : Bool}) -> G:
  K.ft(G, Equal.trans(Bool, True{}, U32.is_eq(x, x), False{}, Equal.sym(Bool, U32.is_eq(x, x), True{}, Q.eq.same(x)), e))

# The two kinds of memory
# -----------------------

# the records end 48 words after hp at most, and 64 words are behind the room
def after(+hp: Nat, +lr: Nat, +p: Nat, +hi: Nat, +ti: Gc.Le(hp, lr), +le: Gc.Le(p, Nat.add(48n, hp)), +h: Gc.Le(Nat.add(64n, lr), hi)) -> Gc.Le(p, hi):
  Li.le([hp, lr, p, hi], [Li.Two{Li.E.v{0n}, Li.E.v{1n}}, Li.Two{Li.E.v{2n}, Li.E.a{Li.E.k{48n}, Li.E.v{0n}}}, Li.Two{Li.E.a{Li.E.k{64n}, Li.E.v{1n}}, Li.E.v{3n}}], Li.E.v{2n}, Li.E.v{3n}, (ti, (le, (h, Unit{}))), {==})

def near.of(+y: Rt.Layout, +lr: Nat, +sp: {Rt.Layout.spare(y) == 64n : Nat}) -> Gc.Le(Nat.add(64n, lr), Sh.Near(y, lr)):
  %Equal.sym(Nat, Rt.Layout.spare(y), 64n, sp) : Gc.Le(Nat.add(64n, lr), Nat.add(_, lr))
  K.le.refl(Nat.add(64n, lr))

# LEMMA: the lane is in its nursery
def nursery(+q: Bool, +g: Bool, +l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +np: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lim),
  +fs: Gc.Spots.fit(ns, hp, p), +le: Gc.Le(p, Nat.add(48n, hp)), +sn: Gc.Le(64n, Ss.Far(np, tp)), +f: Fe.Fits(q, g, l, tp, en, np), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})),
  +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, tp, fr), +te: Gc.Le(tp, en)) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next))}):
  +nr = Sh.Near(y, lim)
  +ln = near.of(y, lim, sp)
  +hn = K.le.trans(hp, Nat.add(64n, lim), nr, K.le.trans(hp, lim, Nat.add(64n, lim), ti, K.le.right(64n, lim)), ln)
  +bt = K.le.trans(base, old, tp, K.le.trans(base, nr, old, K.le.trans(base, hp, nr, K.le.trans(base, start, hp, bs, Ap.fit.le(new, start, hp, fn)), hn), od), Ap.aged.le(olds, old, tp, fr, fo))
  Fe.step(q, g, l, y, t, m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), ss, p, lim, base, tp, en, np, next, sp, Cp.watched(base, tp, h4, bt), sn, f,
    Ce.small(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, after(hp, lim, p, nr, ti, le, ln), od, own))

# LEMMA: the lane is in a room at the end of its old space
def in.room(+q: Bool, +g: Bool, +l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +np: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lr),
  +fs: Gc.Spots.fit(ns, hp, p), +le: Gc.Le(p, Nat.add(48n, hp)), +sn: Gc.Le(64n, Ss.Far(np, p)), +f: Fe.Fits(q, g, l, p, en, np), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{Nil{}, olds}})),
  +low: Gc.Le(Rt.Layout.start(y), base), +ns0: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, fr), +te: Gc.Le(Sh.Near(y, lr), en)) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next))}):
  +nr = Sh.Near(y, lim)
  +bt = K.le.trans(base, old, p, K.le.trans(base, nr, old, K.le.trans(base, start, nr, bs, ns0), od), K.le.trans(old, hp, p, Ap.aged.le(olds, old, hp, fr, fo), Ap.fit.le(ns, hp, p, fs)))
  Fe.step(q, g, l, y, t, m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(ns, notes), ss, start, lim, base, p, en, np, next, sp, Cp.watched(base, p, h4, bt), sn, f,
    Ce.room(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, olds, p, ns, e, fine, low, ns0, fo, fs, after(hp, lr, p, en, ti, le, K.le.trans(Nat.add(64n, lr), Sh.Near(y, lr), en, near.of(y, lr, sp), te)), own))

# LAW. b: whether the lane is in its nursery, as the code asks it. ns: the notes of its records, from hp to p. All premises but fs, le, sn and f are clauses of the state at a call
def shows(b: Bool, +q: Bool, +g: Bool, +l: Nat, +y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(), +np: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bs: Gc.Le(base, start), +od: Gc.Le(Sh.Near(y, lim), old), +ti: Gc.Le(hp, lr), +hl: Mn.Near(lr), +hm: Mn.Near(lim),
  eb: {U32.is_eq(S.Bytes(lr), S.Bytes(lim)) == b : Bool}, +fs: Gc.Spots.fit(ns, hp, p), +le: Gc.Le(p, Nat.add(48n, hp)), +sn: Gc.Le(64n, Ss.Far(np, Ss.At(b, tp, p))), +f: Fe.Fits(q, g, l, Ss.At(b, tp, p), en, np),
  +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Ss.Showed(b, q, g, t, p, start, lim, tp, en, base, np, next))}):
  match b eb fit:
    case True{} _ Tuple{+low, Inl{Tuple{+el, Tuple{+fn, Tuple{_, Tuple{Tuple{_, Tuple{_, +fo}}, +te}}}}}}:
      nursery(q, g, l, y, t, m, shown, notes, ss, start, lim, base, old, hp, fr, to, tp, full, en, next, new, olds, p, ns, np,
        (%el : Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, _, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}); e), fine, sp, h4, bs, od, (%el : Gc.Le(hp, _); ti), fs, le, sn, f, own, low, fn, fo, te)
    case False{} eb Tuple{_, Inl{Tuple{+el, _}}}:
      same.no(S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next))}), S.Bytes(lim), (%el : {U32.is_eq(S.Bytes(_), S.Bytes(lim)) == False{} : Bool}; eb))
    case True{} eb Tuple{_, Inr{Tuple{ne, _}}}:
      K.ff(S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Ss.Showed(True{}, q, g, t, p, start, lim, tp, en, base, np, next))}), Equal.trans(Bool, False{}, U32.is_eq(S.Bytes(lr), S.Bytes(lim)), True{}, Equal.sym(Bool, U32.is_eq(S.Bytes(lr), S.Bytes(lim)), False{}, bytes.side(lr, lim, hl, hm, side(lr, lim, ne))), eb))
    case False{} _ Tuple{+low, Inr{Tuple{_, Tuple{+ns0, Tuple{_, Tuple{+en0, Tuple{Tuple{_, Tuple{_, +fo}}, Tuple{_, Tuple{+te, _}}}}}}}}}:
      %Equal.sym(H.Spots(), new, Nil{}, en0) : S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{_, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Ss.Showed(False{}, q, g, t, p, start, lim, tp, en, base, np, next))})
      in.room(q, g, l, y, t, m, shown, notes, ss, start, lim, base, old, hp, lr, fr, to, tp, full, en, next, olds, p, ns, np,
        (%en0 : Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{_, olds}}); e), fine, sp, h4, bs, od, ti, fs, le, sn, f, own, low, ns0, fo, te)
