# lanes: the cells after a lane showed
# ====================================
#
# S.Cells.fine after a turn that shows, for each of its steps: the cells of the lane are shown and its records are notes (small, for a lane in its nursery; room, for one in a room), then the lane may take a new nursery (next).
# The records are the notes ns.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_show.bend as Sh
import ./lanes_fresh.bend as Fr
import ./lanes_kept_last.bend as La
import ./lanes_checkpoint_proof.bend as Cp

def Lanes() -> Data:
  List<&2, S.Lane>

# A lane that is put
# ------------------

def of.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +rest: Lanes(), +e: {Nat.is_eq(k, l) == b : Bool}, ih: Ap.Of(P.Lanes.put(rest, l, s), l, s)) -> Ap.Of(Bool.pick(Lanes(), b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s)}), l, s):
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, S.Spaces.of(rest, l)) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s0}, S.Spaces.of(P.Lanes.put(rest, l, s), l)) == Some{s} : Maybe<&2, S.Space>}
      ih

def put.of(ss: Lanes(), +l: Nat, +s: S.Space) -> Ap.Of(P.Lanes.put(ss, l, s), l, s):
  match ss:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Maybe<&2, S.Space>, _, Some{s}, None{}) == Some{s} : Maybe<&2, S.Space>}
      {==}
    case Con{S.Lane{+k, +s0}, +rest}:
      of.pick(Nat.is_eq(k, l), k, l, s0, s, rest, {==}, put.of(rest, l, s))

def twice.pick(b: Bool, +k: Nat, +l: Nat, +s0: S.Space, +s: S.Space, +s2: S.Space, +rest: Lanes(), +e: {Nat.is_eq(k, l) == b : Bool}, ih: {P.Lanes.put(P.Lanes.put(rest, l, s), l, s2) == P.Lanes.put(rest, l, s2) : Lanes()}) ->
  {P.Lanes.put(Bool.pick(Lanes(), b, Con{S.Lane{l, s}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s)}), l, s2) == Bool.pick(Lanes(), b, Con{S.Lane{l, s2}, rest}, Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)}) : Lanes()}:
  match b:
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Lanes(), _, Con{S.Lane{l, s2}, rest}, Con{S.Lane{l, s}, P.Lanes.put(rest, l, s2)}) == Con{S.Lane{l, s2}, rest} : Lanes()}
      {==}
    case False{}:
      %Equal.sym(Bool, Nat.is_eq(k, l), False{}, e) : {Bool.pick(Lanes(), _, Con{S.Lane{l, s2}, P.Lanes.put(rest, l, s)}, Con{S.Lane{k, s0}, P.Lanes.put(P.Lanes.put(rest, l, s), l, s2)}) == Con{S.Lane{k, s0}, P.Lanes.put(rest, l, s2)} : Lanes()}
      Equal.cong(Lanes(), Lanes(), z => Con{S.Lane{k, s0}, z}, P.Lanes.put(P.Lanes.put(rest, l, s), l, s2), P.Lanes.put(rest, l, s2), ih)

def put.twice(ss: Lanes(), +l: Nat, +s: S.Space, +s2: S.Space) -> {P.Lanes.put(P.Lanes.put(ss, l, s), l, s2) == P.Lanes.put(ss, l, s2) : Lanes()}:
  match ss:
    case Nil{}:
      %Equal.sym(Bool, Nat.is_eq(l, l), True{}, K.eq.refl(l)) : {Bool.pick(Lanes(), _, [S.Lane{l, s2}], Con{S.Lane{l, s}, [S.Lane{l, s2}]}) == [S.Lane{l, s2}] : Lanes()}
      {==}
    case Con{S.Lane{+k, +s0}, +rest}:
      twice.pick(Nat.is_eq(k, l), k, l, s0, s, s2, rest, {==}, put.twice(rest, l, s, s2))

# The first lane stays the last one in the memory
# -----------------------------------------------

# cs: what is shown now, ns: the notes. For the first lane they are before its new old space; for a helper they are in its spans, and so are its new ones
def last(l: Nat, +y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +s: S.Space, +s2: S.Space, +cs: H.Spots(), +ns: H.Spots(), +e: Ap.Of(ss, l, s), +a: P.Cover(cs, S.Space.spans(y, s)), +b: P.Cover(ns, S.Space.spans(y, s)), +c: P.Cover(S.Space.spans(y, s2), S.Space.spans(y, s)),
  +le: Gc.Le(Ap.Space.old(s), Ap.Space.old(s2)), +x: S.Spots.below(cs, Ap.Space.old(s2)), +z: S.Spots.below(ns, Ap.Space.old(s2)), +h: S.Cells.last(y, shown, notes, ss)) -> S.Cells.last(y, Ap.app(cs, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)):
  match l:
    case 0n:
      La.first(y, shown, notes, ss, s, s2, cs, ns, e, le, x, z, h)
    case 1n+(+i):
      La.helper(y, shown, notes, ss, 1n+i, s, s2, cs, ns, {==}, e, a, b, c, h)

def last.of(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> S.Cells.last(y, shown, notes, ss):
  (_, (a, _)) = fine
  a

def show.of(+c1: H.Spots(), +c2: H.Spots(), +y: Rt.Layout, +shown: H.Spots(), +ns: H.Spots(), +ss: Lanes(), h: S.Cells.last(y, Ap.app(Ap.app(c1, c2), shown), ns, ss)) -> S.Cells.last(y, Ap.app(c1, Ap.app(c2, shown)), ns, ss):
  %K.app.assoc(Gc.Spot, c1, c2, shown) : S.Cells.last(y, _, ns, ss)
  h

# The cells are shown
# -------------------

# LAW: a lane in its nursery, from start to lim. p: the end of its records. od: the nursery ends before the old space
def small(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: H.Spots(), +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +fn: Gc.Spots.fit(new, start, hp), +fo: Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), +te: Gc.Le(top, end),
  +fs: Gc.Spots.fit(ns, hp, p), +near: Gc.Le(p, Sh.Near(y, lim)), +od: Gc.Le(Sh.Near(y, lim), old), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, lim, from, to, top, full, end, next}, S.Lay{new, olds}}))) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Sh.Space.slack(t, p, lim, base, top, end, next))}):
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
  Sh.show.small.slack(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, from, to, top, full, end, next, new, olds, p, ns, e, fine, low, fn, fo, te, fs, near,
    show.of(c1, c2, y, shown, Ap.app(ns, notes), P.Lanes.put(ss, l, s2), last(l, y, shown, notes, ss, s, s2, Ap.app(c1, c2), ns, e,
      P.cover.app(c1, c2, qs, Sh.sub.cover(c1, start, n, qs, w1, sn, jx), Sh.sub.cover(c2, old, end, qs, Ap.within.up(c2, old, top, end, te, w2), oe, jz)),
      Sh.sub.cover(ns, start, n, qs, Sh.within.low(ns, start, hp, n, sh, wn), sn, jx),
      (Sh.in.first(w, S.Watch.words(), [Sh.Sub(start, n), Sh.Sub(old, end)]), P.cover.app([Sh.Sub(p, n)], [Sh.Sub(top, end)], qs, Sh.sub.cover([Sh.Sub(p, n)], start, n, qs, Sh.sub.within(start, p, n, K.le.trans(start, hp, p, sh, hps), near), sn, jx),
        Sh.sub.cover([Sh.Sub(top, end)], old, end, qs, Sh.sub.within(old, top, end, ot, te), oe, jz))),
      ot, La.bel.app(c1, c2, top, Cp.bel.within(c1, start, top, Ap.within.up(c1, start, n, top, nt, w1)), Cp.bel.within(c2, old, top, w2)), Cp.bel.within(ns, hp, top, Ap.within.up(ns, hp, n, top, nt, wn)), last.of(y, m, shown, notes, ss, fine))), own)

# LAW: a lane in a room at the end of its old space, up to r
def room(+y: Rt.Layout, +t: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +l: Nat, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +r: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +p: Nat, +ns: H.Spots(),
  +e: Ap.Of(ss, l, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +low: Gc.Le(Rt.Layout.start(y), base), +sn: Gc.Le(start, Sh.Near(y, lim)), +fo: Gc.Spots.aged(olds, old, hp, Gc.Wd.place(from)),
  +fs: Gc.Spots.fit(ns, hp, p), +pe: Gc.Le(p, end), +own: P.Are(S.Space.spans(y, S.Space{start, lim, base, old, Gc.Regs{hp, r, from, to, top, full, end, next}, S.Lay{Nil{}, olds}}))) ->
  S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, Sh.Space.slack(t, start, lim, base, p, end, next))}):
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
  Sh.show.room.slack(y, t, m, shown, notes, ss, l, start, lim, base, old, hp, r, from, to, top, full, end, next, olds, p, ns, e, fine, low, sn, fo, fs, pe,
    last(l, y, shown, notes, ss, s, s2, c2, ns, e, Sh.sub.cover(c2, old, end, qs, Ap.within.up(c2, old, p, end, pe, w2), oe, jz), Sh.sub.cover(ns, old, end, qs, Ap.within.up(ns, old, p, end, pe, wn), oe, jz),
      (Sh.in.first(w, S.Watch.words(), [Sh.Sub(start, n), Sh.Sub(old, end)]), (jx, Sh.sub.cover([Sh.Sub(p, end)], old, end, qs, Sh.sub.within(old, p, end, op, pe), oe, jz))),
      op, Cp.bel.within(c2, old, p, w2), Cp.bel.within(ns, old, p, wn), last.of(y, m, shown, notes, ss, fine)), own)

# The new nursery
# ---------------

def Next(+y: Rt.Layout, +t2: Nat, +base: Nat, +a: Nat, +n: Nat, +end: Nat, +next: Nt.Wd) -> S.Space:
  Sh.Space.slack(t2, a, Nat.sub(Nat.add(n, a), Rt.Layout.spare(y)), base, Nat.add(n, a), end, next)

# LAW: a lane with no cell takes the n words from the end a of its old space on. e2: where its memory ends now, for a helper the same place
def first(+y: Rt.Layout, +t: Nat, +t2: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +e2: Nat, +wa: Fr.Below([Sh.Watch(base)], a), +sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), +ne: Gc.Le(Nat.add(n, a), e2),
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, 0n, Sh.Space.slack(t, hp, lim, base, a, end, next))})) -> S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, 0n, Next(y, t2, base, a, n, e2, next))}):
  +s = Sh.Space.slack(t, hp, lim, base, a, end, next)
  +s2 = Next(y, t2, base, a, n, e2, next)
  +ss1 = P.Lanes.put(ss, 0n, s)
  +e = put.of(ss, 0n, s)
  +la = last.of(y, m, shown, notes, ss1, fine)
  %put.twice(ss, 0n, s, s2) : S.Cells.fine(y, S.Cells{m, shown, notes, _})
  Fr.next.last.slack(y, t, t2, m, shown, notes, ss1, 0n, hp, lim, base, a, end, next, n, e2, e, fine, La.last(y, shown, notes, ss1, s, e, la), wa, sn, ne, La.first(y, shown, notes, ss1, s, s2, Nil{}, Nil{}, e, K.le.right(n, a), Unit{}, Unit{}, la))

def helper(+y: Rt.Layout, +t: Nat, +t2: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: Lanes(), +i: Nat, +hp: Nat, +lim: Nat, +base: Nat, +a: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +sn: Gc.Le(Rt.Layout.spare(y), Nat.add(n, a)), +ne: Gc.Le(Nat.add(n, a), end),
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, 1n+i, Sh.Space.slack(t, hp, lim, base, a, end, next))})) -> S.Cells.fine(y, S.Cells{m, shown, notes, P.Lanes.put(ss, 1n+i, Next(y, t2, base, a, n, end, next))}):
  +l = {1n+i : Nat}
  +s = Sh.Space.slack(t, hp, lim, base, a, end, next)
  +s2 = Next(y, t2, base, a, n, end, next)
  +ss1 = P.Lanes.put(ss, l, s)
  +e = put.of(ss, l, s)
  +u = Nat.add(n, a)
  +w = Nat.sub(base, S.Watch.words())
  +qs = S.Space.spans(y, s)
  +au = K.le.right(n, a)
  +ae = K.le.trans(a, u, end, au, ne)
  +jz = Sh.in.third(w, S.Watch.words(), hp, Nat.sub(Sh.Near(y, lim), hp), a, Nat.sub(end, a))
  +eq = K.le.sub(Rt.Layout.spare(y), u, sn)
  +c = {(Sh.in.first(w, S.Watch.words(), [Sh.Sub(hp, Sh.Near(y, lim)), Sh.Sub(a, end)]), P.cover.app([Sh.Sub(a, Sh.Near(y, Nat.sub(u, Rt.Layout.spare(y))))], [Sh.Sub(u, end)], qs,
    (%Equal.sym(Nat, Sh.Near(y, Nat.sub(u, Rt.Layout.spare(y))), u, eq) : P.Cover([Sh.Sub(a, _)], qs); Sh.sub.cover([Sh.Sub(a, u)], a, end, qs, Ap.within.up([Sh.Sub(a, u)], a, u, end, ne, Sh.sub.within(a, a, u, K.le.refl(a), au)), ae, jz)),
    Sh.sub.cover([Sh.Sub(u, end)], a, end, qs, Sh.sub.within(a, u, end, au, ne), ae, jz))) : P.Cover(S.Space.spans(y, s2), qs)}
  %put.twice(ss, l, s, s2) : S.Cells.fine(y, S.Cells{m, shown, notes, _})
  Fr.next.fine.slack(y, t, t2, m, shown, notes, ss1, l, hp, lim, base, a, end, next, n, e, fine, sn, ne, La.helper(y, shown, notes, ss1, l, s, s2, Nil{}, Nil{}, {==}, e, Unit{}, Unit{}, c, last.of(y, m, shown, notes, ss1, fine)))
