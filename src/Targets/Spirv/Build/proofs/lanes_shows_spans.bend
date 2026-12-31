# lanes: a lane that shows stays in its places
# ============================================
#
# For whoever says that the other lanes stay as they are: each cell that a turn shows newly has a word and is in the nursery or the old space that the lane had before the turn, never in its watched words (small.shown, room.shown), and so is each new record (small.notes, room.notes). The places that it has after the turn
# are in those before (small.spans, room.spans, and helper.spans when it takes a new nursery), also without the watched words (small.room, room.room, helper.room). The first lane may get more memory at its end, so the last one is for the others only.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_fresh.bend as Fr
import ./lanes_kept_last.bend as La
import ./lanes_checkpoint_proof.bend as Cp
import ./lanes_shows_cells.bend as Ce
import ./lanes_watch.bend as Wa

# each cell has a word
def Some(ps: H.Spots()) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{Gc.Spot{_, +n}, rest}:
      Gc.And(Gc.Le(1n, n), Some(rest))

def cells.some(ps: H.Spots()) -> Some(H.Spots.cells(ps)):
  match ps:
    case Nil{}:
      Unit{}
    case Con{Gc.Spot{_, 0n}, rest}:
      cells.some(rest)
    case Con{Gc.Spot{_, 1n+(+n)}, rest}:
      (K.le.of_zero(n), cells.some(rest))

def app.some(xs: H.Spots(), +ys: H.Spots(), h: Some(xs), g: Some(ys)) -> Some(Ap.app(xs, ys)):
  match xs h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{a, t}:
      (a, app.some(rest, ys, t, g))

# LAW: what a turn that shows adds to the shown cells
def some(+new: H.Spots(), +olds: H.Spots()) -> Some(Ap.app(H.Spots.cells(new), H.Spots.cells(olds))):
  app.some(H.Spots.cells(new), H.Spots.cells(olds), cells.some(new), cells.some(olds))

# LAW
def small.shown(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end),
  +fs: Gc.Spots.fit(ns, hp, p), +near: Gc.Le(p, Sh.Near(y, lim)), +od: Gc.Le(Sh.Near(y, lim), old), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) ->
  P.Cover(Ap.app(H.Spots.cells(new), H.Spots.cells(olds)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, p, lim, base, top, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = Wa.Room(y, s)
  +c1 = H.Spots.cells(new)
  +c2 = H.Spots.cells(olds)
  +sh = Ap.fit.le(new, start, hp, fn)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +hn = K.le.trans(hp, p, n, hps, near)
  +sn = K.le.trans(start, hp, n, sh, hn)
  +ot = Ap.aged.le(olds, old, top, Gc.Wd.place(from), fo)
  +oe = K.le.trans(old, top, end, ot, te)
  +nt = K.le.trans(n, old, top, od, ot)
  +w1 = Ap.within.up(c1, start, hp, n, hn, Sh.cells.within(new, start, hp, Ap.fit.within(new, start, hp, fn)))
  +w2 = Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, Gc.Wd.place(from), fo))
  +wn = Ap.within.up(ns, hp, p, n, near, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.first(start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.second(start, Nat.sub(n, start), old, Nat.sub(end, old), Nil{})
  P.cover.app(c1, c2, qs, Sh.sub.cover(c1, start, n, qs, w1, sn, jx), Sh.sub.cover(c2, old, end, qs, Ap.within.up(c2, old, top, end, te, w2), oe, jz))

# LAW
def small.spans(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end),
  +fs: Gc.Spots.fit(ns, hp, p), +near: Gc.Le(p, Sh.Near(y, lim)), +od: Gc.Le(Sh.Near(y, lim), old), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) ->
  P.Cover(S.Space.spans(y, Sh.Space.slack(t, p, lim, base, top, end, next)), S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, p, lim, base, top, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = S.Space.spans(y, s)
  +c1 = H.Spots.cells(new)
  +c2 = H.Spots.cells(olds)
  +sh = Ap.fit.le(new, start, hp, fn)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +hn = K.le.trans(hp, p, n, hps, near)
  +sn = K.le.trans(start, hp, n, sh, hn)
  +ot = Ap.aged.le(olds, old, top, Gc.Wd.place(from), fo)
  +oe = K.le.trans(old, top, end, ot, te)
  +nt = K.le.trans(n, old, top, od, ot)
  +w1 = Ap.within.up(c1, start, hp, n, hn, Sh.cells.within(new, start, hp, Ap.fit.within(new, start, hp, fn)))
  +w2 = Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, Gc.Wd.place(from), fo))
  +wn = Ap.within.up(ns, hp, p, n, near, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.second(w, S.Watch.words(), start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.third(w, S.Watch.words(), start, Nat.sub(n, start), old, Nat.sub(end, old))
  (Sh.in.first(w, S.Watch.words(), [Sh.Sub(start, n), Sh.Sub(old, end)]), P.cover.app([Sh.Sub(p, n)], [Sh.Sub(top, end)], qs, Sh.sub.cover([Sh.Sub(p, n)], start, n, qs, Sh.sub.within(start, p, n, K.le.trans(start, hp, p, sh, hps), near), sn, jx),
        Sh.sub.cover([Sh.Sub(top, end)], old, end, qs, Sh.sub.within(old, top, end, ot, te), oe, jz)))

# LAW
def room.shown(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +sn: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)),
  +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, end), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}))) -> P.Cover(H.Spots.cells(olds), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, start, lim, base, p, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = Wa.Room(y, s)
  +c2 = H.Spots.cells(olds)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +oh = Ap.aged.le(olds, old, hp, Gc.Wd.place(from), fo)
  +op = K.le.trans(old, hp, p, oh, hps)
  +oe = K.le.trans(old, p, end, op, pe)
  +w2 = Ap.within.up(c2, old, hp, p, hps, Sh.cells.within(olds, old, hp, Ap.aged.within(olds, old, hp, Gc.Wd.place(from), fo)))
  +wn = Sh.within.low(ns, old, hp, p, oh, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.first(start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.second(start, Nat.sub(n, start), old, Nat.sub(end, old), Nil{})
  Sh.sub.cover(c2, old, end, qs, Ap.within.up(c2, old, p, end, pe, w2), oe, jz)

# LAW
def room.spans(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +sn: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)),
  +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, end), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}))) ->
  P.Cover(S.Space.spans(y, Sh.Space.slack(t, start, lim, base, p, end, next)), S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, start, lim, base, p, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = S.Space.spans(y, s)
  +c2 = H.Spots.cells(olds)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +oh = Ap.aged.le(olds, old, hp, Gc.Wd.place(from), fo)
  +op = K.le.trans(old, hp, p, oh, hps)
  +oe = K.le.trans(old, p, end, op, pe)
  +w2 = Ap.within.up(c2, old, hp, p, hps, Sh.cells.within(olds, old, hp, Ap.aged.within(olds, old, hp, Gc.Wd.place(from), fo)))
  +wn = Sh.within.low(ns, old, hp, p, oh, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.second(w, S.Watch.words(), start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.third(w, S.Watch.words(), start, Nat.sub(n, start), old, Nat.sub(end, old))
  (Sh.in.first(w, S.Watch.words(), [Sh.Sub(start, n), Sh.Sub(old, end)]), (jx, Sh.sub.cover([Sh.Sub(p, end)], old, end, qs, Sh.sub.within(old, p, end, op, pe), oe, jz)))

# LAW: with the step before it by cover.trans, when the lane takes a new nursery. s: the space after that step
def helper.spans(+y: Rt.Layout, +t: Nat, +t2: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), +ne: Gc.Le(Nat.add(n, a), end)) ->
  P.Cover(S.Space.spans(y, Ce.Next(y, t2, base, a, n, end, next)), S.Space.spans(y, Sh.Space.slack(t, hp, lim, base, a, end, next))):
  +s = Sh.Space.slack(t, hp, lim, base, a, end, next)
  +s2 = Ce.Next(y, t2, base, a, n, end, next)
  +u = Nat.add(n, a)
  +w = Nat.sub(base, S.Watch.words())
  +qs = S.Space.spans(y, s)
  +au = K.le.right(n, a)
  +ae = K.le.trans(a, u, end, au, ne)
  +jz = Sh.in.third(w, S.Watch.words(), hp, Nat.sub(Sh.Near(y, lim), hp), a, Nat.sub(end, a))
  +eq = K.le.sub(Rt.Layout.spare(y), u, sn)
  (Sh.in.first(w, S.Watch.words(), [Sh.Sub(hp, Sh.Near(y, lim)), Sh.Sub(a, end)]), P.cover.app([Sh.Sub(a, Sh.Near(y, Nat.sub(u, Rt.Layout.spare(y))))], [Sh.Sub(u, end)], qs,
    (%Equal.sym(Nat, Sh.Near(y, Nat.sub(u, Rt.Layout.spare(y))), u, eq) : P.Cover([Sh.Sub(a, _)], qs); Sh.sub.cover([Sh.Sub(a, u)], a, end, qs, Ap.within.up([Sh.Sub(a, u)], a, u, end, ne, Sh.sub.within(a, a, u, K.le.refl(a), au)), ae, jz)),
    Sh.sub.cover([Sh.Sub(u, end)], a, end, qs, Sh.sub.within(a, u, end, au, ne), ae, jz)))

# The same without the watched words
# ----------------------------------

# LAW
def small.room(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end),
  +fs: Gc.Spots.fit(ns, hp, p), +near: Gc.Le(p, Sh.Near(y, lim)), +od: Gc.Le(Sh.Near(y, lim), old), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) ->
  P.Cover(Wa.Room(y, Sh.Space.slack(t, p, lim, base, top, end, next)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, p, lim, base, top, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = Wa.Room(y, s)
  +c1 = H.Spots.cells(new)
  +c2 = H.Spots.cells(olds)
  +sh = Ap.fit.le(new, start, hp, fn)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +hn = K.le.trans(hp, p, n, hps, near)
  +sn = K.le.trans(start, hp, n, sh, hn)
  +ot = Ap.aged.le(olds, old, top, Gc.Wd.place(from), fo)
  +oe = K.le.trans(old, top, end, ot, te)
  +nt = K.le.trans(n, old, top, od, ot)
  +w1 = Ap.within.up(c1, start, hp, n, hn, Sh.cells.within(new, start, hp, Ap.fit.within(new, start, hp, fn)))
  +w2 = Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, Gc.Wd.place(from), fo))
  +wn = Ap.within.up(ns, hp, p, n, near, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.first(start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.second(start, Nat.sub(n, start), old, Nat.sub(end, old), Nil{})
  P.cover.app([Sh.Sub(p, n)], [Sh.Sub(top, end)], qs, Sh.sub.cover([Sh.Sub(p, n)], start, n, qs, Sh.sub.within(start, p, n, K.le.trans(start, hp, p, sh, hps), near), sn, jx),
        Sh.sub.cover([Sh.Sub(top, end)], old, end, qs, Sh.sub.within(old, top, end, ot, te), oe, jz))

# LAW
def room.room(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +sn: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)),
  +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, end), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}))) ->
  P.Cover(Wa.Room(y, Sh.Space.slack(t, start, lim, base, p, end, next)), Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, start, lim, base, p, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = Wa.Room(y, s)
  +c2 = H.Spots.cells(olds)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +oh = Ap.aged.le(olds, old, hp, Gc.Wd.place(from), fo)
  +op = K.le.trans(old, hp, p, oh, hps)
  +oe = K.le.trans(old, p, end, op, pe)
  +w2 = Ap.within.up(c2, old, hp, p, hps, Sh.cells.within(olds, old, hp, Ap.aged.within(olds, old, hp, Gc.Wd.place(from), fo)))
  +wn = Sh.within.low(ns, old, hp, p, oh, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.first(start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.second(start, Nat.sub(n, start), old, Nat.sub(end, old), Nil{})
  (jx, Sh.sub.cover([Sh.Sub(p, end)], old, end, qs, Sh.sub.within(old, p, end, op, pe), oe, jz))

# LAW: with the step before it by cover.trans, when the lane takes a new nursery. s: the space after that step
def helper.room(+y: Rt.Layout, +t: Nat, +t2: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), +ne: Gc.Le(Nat.add(n, a), end)) ->
  P.Cover(Wa.Room(y, Ce.Next(y, t2, base, a, n, end, next)), Wa.Room(y, Sh.Space.slack(t, hp, lim, base, a, end, next))):
  +s = Sh.Space.slack(t, hp, lim, base, a, end, next)
  +s2 = Ce.Next(y, t2, base, a, n, end, next)
  +u = Nat.add(n, a)
  +w = Nat.sub(base, S.Watch.words())
  +qs = Wa.Room(y, s)
  +au = K.le.right(n, a)
  +ae = K.le.trans(a, u, end, au, ne)
  +jz = Sh.in.second(hp, Nat.sub(Sh.Near(y, lim), hp), a, Nat.sub(end, a), Nil{})
  +eq = K.le.sub(Rt.Layout.spare(y), u, sn)
  P.cover.app([Sh.Sub(a, Sh.Near(y, Nat.sub(u, Rt.Layout.spare(y))))], [Sh.Sub(u, end)], qs,
    (%Equal.sym(Nat, Sh.Near(y, Nat.sub(u, Rt.Layout.spare(y))), u, eq) : P.Cover([Sh.Sub(a, _)], qs); Sh.sub.cover([Sh.Sub(a, u)], a, end, qs, Ap.within.up([Sh.Sub(a, u)], a, u, end, ne, Sh.sub.within(a, a, u, K.le.refl(a), au)), ae, jz)),
    Sh.sub.cover([Sh.Sub(u, end)], a, end, qs, Sh.sub.within(a, u, end, au, ne), ae, jz))

# The new notes
# -------------

# LAW
def small.notes(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end),
  +fs: Gc.Spots.fit(ns, hp, p), +near: Gc.Le(p, Sh.Near(y, lim)), +od: Gc.Le(Sh.Near(y, lim), old), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) ->
  P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, p, lim, base, top, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = Wa.Room(y, s)
  +c1 = H.Spots.cells(new)
  +c2 = H.Spots.cells(olds)
  +sh = Ap.fit.le(new, start, hp, fn)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +hn = K.le.trans(hp, p, n, hps, near)
  +sn = K.le.trans(start, hp, n, sh, hn)
  +ot = Ap.aged.le(olds, old, top, Gc.Wd.place(from), fo)
  +oe = K.le.trans(old, top, end, ot, te)
  +nt = K.le.trans(n, old, top, od, ot)
  +w1 = Ap.within.up(c1, start, hp, n, hn, Sh.cells.within(new, start, hp, Ap.fit.within(new, start, hp, fn)))
  +w2 = Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, Gc.Wd.place(from), fo))
  +wn = Ap.within.up(ns, hp, p, n, near, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.first(start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.second(start, Nat.sub(n, start), old, Nat.sub(end, old), Nil{})
  Sh.sub.cover(ns, start, n, qs, Sh.within.low(ns, start, hp, n, sh, wn), sn, jx)

# LAW
def room.notes(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +sn: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)),
  +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, end), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}))) -> P.Cover(ns, Wa.Room(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}})):
  +s = {S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}} : S.Space}
  +s2 = Sh.Space.slack(t, start, lim, base, p, end, next)
  +n = Sh.Near(y, lim)
  +w = Nat.sub(base, S.Watch.words())
  +qs = Wa.Room(y, s)
  +c2 = H.Spots.cells(olds)
  +hps = Ap.fit.le(ns, hp, p, fs)
  +oh = Ap.aged.le(olds, old, hp, Gc.Wd.place(from), fo)
  +op = K.le.trans(old, hp, p, oh, hps)
  +oe = K.le.trans(old, p, end, op, pe)
  +w2 = Ap.within.up(c2, old, hp, p, hps, Sh.cells.within(olds, old, hp, Ap.aged.within(olds, old, hp, Gc.Wd.place(from), fo)))
  +wn = Sh.within.low(ns, old, hp, p, oh, Ap.fit.within(ns, hp, p, fs))
  +jx = Sh.in.first(start, Nat.sub(n, start), [Sh.Sub(old, end)])
  +jz = Sh.in.second(start, Nat.sub(n, start), old, Nat.sub(end, old), Nil{})
  Sh.sub.cover(ns, old, end, qs, Ap.within.up(ns, old, p, end, pe, wn), oe, jz)

# The order of the spaces
# -----------------------

def order.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout, h: N.Spaces.order(Con{S.Lane{k, s0}, rest}, y), n: N.Spaces.order([S.Lane{l, s}], y), ih: N.Spaces.order(P.Lanes.put(rest, l, s), y)) ->
  N.Spaces.order(Bool.pick(List<&2, S.Lane>, b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s)}), y):
  match b s0 s h n:
    case True{} S.Space{_, _, _, _, _, _} S.Space{_, _, _, _, _, _} Tuple{_, t} Tuple{a, _}:
      (a, t)
    case False{} S.Space{_, _, _, _, _, _} S.Space{_, _, _, _, _, _} Tuple{a, _} _:
      (a, ih)

def order.rest(+k: Nat, s0: S.Space, +rest: List<&2, S.Lane>, +y: Rt.Layout, h: N.Spaces.order(Con{S.Lane{k, s0}, rest}, y)) -> N.Spaces.order(rest, y):
  match s0 h:
    case S.Space{_, _, _, _, _, _} Tuple{_, t}:
      t

# LAW: when the new space of the lane l is in order, all are
def order(ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +y: Rt.Layout, +n: N.Spaces.order([S.Lane{l, s}], y), +h: N.Spaces.order(ss, y)) -> N.Spaces.order(P.Lanes.put(ss, l, s), y):
  match ss:
    case Nil{}:
      n
    case Con{S.Lane{+k, +s0}, +rest}:
      order.pick(Nat.is_eq(k, l), k, l, s0, s, rest, y, h, n, order(rest, l, s, y, n, order.rest(k, s0, rest, y, h)))

# LAW: the new space of a lane that showed: from hp on, with the limit lim, and the old space from a on
def slack(+l: Nat, +y: Rt.Layout, +t: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, b: Gc.Le(base, hp), n: Gc.Le(Sh.Near(y, lim), a)) -> N.Spaces.order([S.Lane{l, Sh.Space.slack(t, hp, lim, base, a, end, next)}], y):
  ((b, n), Unit{})

# LAW: and with a new nursery of n words
def nursery(+l: Nat, +y: Rt.Layout, +t: Nat, +base: Nat, +a: Nat, +n: Nat, +end: Nat, +next: Nt.Wd, b: Gc.Le(base, a), +sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a))) -> N.Spaces.order([S.Lane{l, Ce.Next(y, t, base, a, n, end, next)}], y):
  +u = Nat.add(n, a)
  ((b, (%Equal.sym(Nat, Sh.Near(y, Nat.sub(u, Rt.Layout.spare(y))), u, K.le.sub(Rt.Layout.spare(y), u, sn)) : Gc.Le(_, u); K.le.refl(u))), Unit{})
