# lanes: what a lane holds stays when it writes its records
# =========================================================
#
# For both kinds of memory of a lane, from the clauses of the state: the records are in its own places, behind its cells (./lanes_records_kept.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_records.bend as Rs
import ./lanes_records_all.bend as Ra
import ./lanes_records_kept.bend as Rk
import ./lanes_shows_places.bend as Pl

# LAW. p: the end of the records
def keeps(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +es: Rs.Ones(), +ba: Nat,
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +sp: {Rt.Layout.spare(y) == 64n : Nat}, +ti: Gc.Le(hp, lr), +le: Gc.Le(Rs.All.end(es, hp), Nat.add(48n, hp)),
  +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})), fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) ->
  H.Keeps(m, S.Lay{new, olds}, shown, Ra.All.mem(es, hp, ba, m, m), S.Lay{new, olds}, shown):
  match fit:
    case Tuple{_, Inl{Tuple{+el, Tuple{+fn, Tuple{_, Tuple{Tuple{_, Tuple{_, +fo}}, +te}}}}}}:
      Rk.nursery(y, m, shown, notes, ss, l, start, lim, base, old, hp, Nt.Wd.adr{fr}, to, tp, full, en, next, new, olds, es, ba, (%el : Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, _, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}}); e), fine, fn, fo, te,
        Pl.after(hp, lim, Rs.All.end(es, hp), Sh.Near(y, lim), (%el : Gc.Le(hp, _); ti), le, Pl.near.of(y, lim, sp)), own)
    case Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{+en0, Tuple{Tuple{_, Tuple{_, +fo}}, Tuple{_, Tuple{+te, _}}}}}}}}}:
      %Equal.sym(H.Spots(), new, Nil{}, en0) : H.Keeps(m, S.Lay{_, olds}, shown, Ra.All.mem(es, hp, ba, m, m), S.Lay{_, olds}, shown)
      Rk.in.room(y, m, shown, notes, ss, l, start, lim, base, old, hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next, olds, es, ba, (%en0 : Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{_, olds}}); e), fine, fo,
        Pl.after(hp, lr, Rs.All.end(es, hp), en, ti, le, K.le.trans(Nat.add(64n, lr), Sh.Near(y, lr), en, Pl.near.of(y, lr, sp), te)))

# LAW: where the records are
def cover(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +lr: Nat, +fr: Nat, +to: Nt.Wd, +tp: Nat, +full: Nat, +en: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +sp: {Rt.Layout.spare(y) == 64n : Nat}, +ti: Gc.Le(hp, lr), +hs: Gc.Le(hp, p), +le: Gc.Le(p, Nat.add(48n, hp)),
  fit: S.Space.fit(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})) -> P.Cover(Rk.Free(hp, p), S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lr, Nt.Wd.adr{fr}, to, tp, full, en, next}, S.Lay{new, olds}})):
  match fit:
    case Tuple{_, Inl{Tuple{+el, Tuple{+fn, _}}}}:
      +nr = Sh.Near(y, lim)
      +ls = Rk.Free(hp, p)
      +sh = Ap.fit.le(new, start, hp, fn)
      +near = Pl.after(hp, lim, p, nr, (%el : Gc.Le(hp, _); ti), le, Pl.near.of(y, lim, sp))
      Sh.sub.cover(ls, start, nr, [Sh.Watch(base), Sh.Sub(start, nr), Sh.Sub(old, en)], Ap.within.up(ls, start, p, nr, near, Sh.within.low(ls, start, hp, p, sh, Sh.sub.within(hp, hp, p, K.le.refl(hp), hs))),
        K.le.trans(start, p, nr, K.le.trans(start, hp, p, sh, hs), near), Sh.in.second(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(nr, start), [Sh.Sub(old, en)]))
    case Tuple{_, Inr{Tuple{_, Tuple{_, Tuple{_, Tuple{_, Tuple{Tuple{_, Tuple{_, +fo}}, Tuple{_, Tuple{+te, _}}}}}}}}}:
      +nr = Sh.Near(y, lim)
      +ls = Rk.Free(hp, p)
      +oh = Ap.aged.le(olds, old, hp, fr, fo)
      +pe = Pl.after(hp, lr, p, en, ti, le, K.le.trans(Nat.add(64n, lr), Sh.Near(y, lr), en, Pl.near.of(y, lr, sp), te))
      Sh.sub.cover(ls, old, en, [Sh.Watch(base), Sh.Sub(start, nr), Sh.Sub(old, en)], Ap.within.up(ls, old, p, en, pe, Sh.within.low(ls, old, hp, p, oh, Sh.sub.within(hp, hp, p, K.le.refl(hp), hs))),
        K.le.trans(old, p, en, K.le.trans(old, hp, p, oh, hs), pe), Sh.in.third(Nat.sub(base, S.Watch.words()), S.Watch.words(), start, Nat.sub(nr, start), old, Nat.sub(en, old)))
