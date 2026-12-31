# lanes: the memory of the state after a lane showed
# ==================================================
#
# When the lane is at its call, the state may have the memory of the lane as its own. Then after a turn that shows the state has it with the records. told: what more than one lane reads of it is in the buffer (Se.Cells.told).
# same: at the bottom frame and at the cells that were shown nothing is new, so what the other lanes hold stays (held.keeps of ./lanes_sees.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Shw
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ../../Model/shared/memory.bend as Mm
import ../../Link/proofs/rel.bend as Lr
import ./lanes_words.bend as Lw
import ./lanes_sees.bend as Se
import ./lanes_records_kept.bend as Rk

# LAW. k: the memory with the records, all of whose words the buffer has (words of ./lanes_shows_state.bend). shown, notes: those after the turn
def told(+n: Lr.Nums, +ms: Lw.Marks(), +u: Mm.Buffers, +k: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +h: Lw.Words(k, n, ms, u, 1, 0n)) -> Se.Cells.told(n, ms, u, S.Cells{k, shown, notes, ss}):
  Se.spots.told(Con{Se.Bottom(), List.append(&2, Gc.Spot, shown, notes)}, n, ms, k, u, u, {==}, h)

# writes in the places of the lane
def same.of(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +ls: H.Spots(), +c: P.Cover(ls, S.Space.spans(y, s)), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, ls)) ->
  Hp.Spots.same(Con{Se.Bottom(), shown}, m, S.Puts.on(vs, m)):
  +all = S.Spaces.spans(ss, y)
  +qs = S.Space.spans(y, s)
  +r = Ap.are.app(shown, Ap.app(notes, all), Ap.places.are(y, m, shown, notes, ss, fine))
  +ba = L.snd(Ap.Apart(shown, notes), Ap.Apart(shown, all), Ap.apart.right(shown, notes, all, L.snd(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), r)))
  +sh = Ap.apart.sym(ls, shown, P.cover.apart(ls, qs, shown, c, Ap.apart.sym(shown, qs, Ap.spans.of(ss, y, l, s, shown, e, ba))))
  +lo = Ap.places.low(y, m, shown, notes, ss, fine)
  +l1 = L.snd(Hp.Spots.apart(shown, 0n, 4n), Hp.Spots.apart(Ap.app(notes, all), 0n, 4n), Ap.apart.app(shown, Ap.app(notes, all), 0n, 4n, lo))
  +l2 = L.snd(Hp.Spots.apart(notes, 0n, 4n), Hp.Spots.apart(all, 0n, 4n), Ap.apart.app(notes, all, 0n, 4n, l1))
  +lw = {[Gc.Spot{0n, 4n}] : H.Spots()}
  +b = Ap.apart.sym(ls, lw, P.cover.apart(ls, qs, lw, c, Ap.apart.sym(lw, qs, Ap.spans.of(ss, y, l, s, lw, e, (l2, Unit{})))))
  Ap.puts.spots(Con{Se.Bottom(), shown}, vs, m, ls, (Ap.one.within(0n, 4n, 4n, 2n, 2n, ls, {==}, {==}, {==}, L.fst(Hp.Spots.apart(ls, 0n, 4n), Unit, b)), sh), g)

# the records, from hp up
def records(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +es: Rs.Ones(), +hp: Nat, +b: Nat, +e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +c: P.Cover(Rk.Free(hp, Rs.All.end(es, hp)), S.Space.spans(y, s))) ->
  Hp.Spots.same(Con{Se.Bottom(), shown}, m, Ra.All.mem(es, hp, b, m, m)):
  +p = Rs.All.end(es, hp)
  %Equal.sym(H.Mem(), Ra.All.mem(es, hp, b, m, m), S.Puts.on(Rk.All.puts(es, hp, b, m), m), Rk.all.is(es, hp, b, m, m)) : Hp.Spots.same(Con{Se.Bottom(), shown}, m, _)
  same.of(y, m, shown, notes, ss, l, s, e, fine, Rk.Free(hp, p), c, Rk.All.puts(es, hp, b, m), Rk.all.in(es, hp, p, hp, b, m, Rk.end.le(es, hp), K.le.refl(hp), K.le.refl(p)))

# LAW: for a lane in its nursery
def nursery(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +rr: Gc.Regs, +lay: S.Lay, +es: Rs.Ones(), +hp: Nat, +b: Nat, +e: Ap.Of(ss, l, S.Space{start, lim, base, old, rr, lay}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}),
  +sh: Gc.Le(start, hp), +near: Gc.Le(Rs.All.end(es, hp), Shw.Near(y, lim))) -> Hp.Spots.same(Con{Se.Bottom(), shown}, m, Ra.All.mem(es, hp, b, m, m)):
  +p = Rs.All.end(es, hp)
  +nr = Shw.Near(y, lim)
  +hs = Rk.end.le(es, hp)
  +ls = Rk.Free(hp, p)
  records(y, m, shown, notes, ss, l, S.Space{start, lim, base, old, rr, lay}, es, hp, b, e, fine, Shw.sub.cover(ls, start, nr, [Shw.Watch(base), Shw.Sub(start, nr), Shw.Sub(old, Gc.Regs.end(rr))], Ap.within.up(ls, start, p, nr, near, Shw.within.low(ls, start, hp, p, sh, Shw.sub.within(hp, hp, p, K.le.refl(hp), hs))),
    K.le.trans(start, p, nr, K.le.trans(start, hp, p, sh, hs), near), Shw.in.second(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(nr, start), [Shw.Sub(old, Gc.Regs.end(rr))])))

# LAW: for a lane in a room at the end of its old space
def in.room(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +rr: Gc.Regs, +lay: S.Lay, +es: Rs.Ones(), +hp: Nat, +b: Nat, +e: Ap.Of(ss, l, S.Space{start, lim, base, old, rr, lay}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}),
  +oh: Gc.Le(old, hp), +pe: Gc.Le(Rs.All.end(es, hp), Gc.Regs.end(rr))) -> Hp.Spots.same(Con{Se.Bottom(), shown}, m, Ra.All.mem(es, hp, b, m, m)):
  +p = Rs.All.end(es, hp)
  +nr = Shw.Near(y, lim)
  +end = Gc.Regs.end(rr)
  +hs = Rk.end.le(es, hp)
  +ls = Rk.Free(hp, p)
  records(y, m, shown, notes, ss, l, S.Space{start, lim, base, old, rr, lay}, es, hp, b, e, fine, Shw.sub.cover(ls, old, end, [Shw.Watch(base), Shw.Sub(start, nr), Shw.Sub(old, end)], Ap.within.up(ls, old, p, end, pe, Shw.within.low(ls, old, hp, p, oh, Shw.sub.within(hp, hp, p, K.le.refl(hp), hs))),
    K.le.trans(old, p, end, K.le.trans(old, hp, p, oh, hs), pe), Shw.in.third(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(nr, start), old, Nat.sub(end, old))))
