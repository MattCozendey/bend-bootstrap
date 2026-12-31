import Base
import ../../../../Shared/proofs/kit.bend as K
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
import ./lanes_areas.bend as Ae
import ./lanes_checkpoint.bend as Ck

# The pieces come: Show, the pieces, and a new nursery, one after the other
# =========================================================================

# what the first lane has, when it is in its nursery
def Nursed(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +end: Nat, +olds: H.Spots()) -> Data:
  Gc.And(Gc.Le(Rt.Layout.start(y), base), Gc.And(Gc.Le(start, hp), Gc.And(Gc.Le(hp, Sh.Near(y, lim)), Gc.And(Gc.Spots.aged(olds, old, top, Gc.Wd.place(from)), Gc.Le(top, end)))))

def nursed(+y: Rt.Layout, +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), h: S.Space.fit(y, Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds))) -> Nursed(y, start, lim, base, old, hp, from, to, top, end, olds):
  match h:
    case Tuple{a, Inl{Tuple{_, Tuple{b, Tuple{c, Tuple{Tuple{_, Tuple{_, d}}, f}}}}}}:
      (a, (b, (c, (d, f))))
    case Tuple{a, Inr{Tuple{e, _}}}:
      K.ff(Nursed(y, start, lim, base, old, hp, from, to, top, end, olds), Equal.trans(Bool, False{}, Nat.is_eq(lim, lim), True{}, Equal.sym(Bool, Nat.is_eq(lim, lim), False{}, e), K.eq.refl(lim)))

def bel.within(ps: H.Spots(), +lo: Nat, +hi: Nat, h: Ap.Within(ps, lo, hi)) -> La.Bel(ps, hi):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{Tuple{_, r}, t}:
      ((%K.add.comm(n, a) : Gc.Le(_, hi); r), bel.within(rest, lo, hi, t))

def One(+s: S.Space) -> List<&2, S.Lane>:
  [S.Lane{0n, s}]

def watched(+base: Nat, +x: Nat, h4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +le: Gc.Le(base, x)) -> Fr.Below([Sh.Watch(base)], x):
  (K.le.trans(Nat.add(S.Watch.words(), Nat.sub(base, S.Watch.words())), base, x, (%K.add.comm(Nat.sub(base, S.Watch.words()), S.Watch.words()) : Gc.Le(_, base); Ae.sub.le(base, S.Watch.words(), K.le.trans(1n, 4n, Nat.sub(base, S.Watch.words()), {==}, h4))), le), Unit{})

# the third step: a nursery of nb words behind the pieces
def third(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +u: Nat, +e: Nat, +next: Nt.Wd, +nb: Nat, +fine: S.Cells.fine(y, S.Cells{m, shown, notes, One(Sh.Space.empty(k, hp, lim, base, u, e, next))}),
  +w: Fr.Below([Sh.Watch(base)], u), +sn: Gc.Le(Rt.Layout.spare(y), nb), +ne: Gc.Le(Nat.add(nb, u), e)) -> S.Cells.fine(y, S.Cells{m, shown, notes, One(Sh.Space.empty(k, u, Nat.sub(Nat.add(nb, u), Rt.Layout.spare(y)), base, Nat.add(nb, u), e, next))}):
  +s = Sh.Space.empty(k, hp, lim, base, u, e, next)
  +s2 = Sh.Space.empty(k, u, Nat.sub(Nat.add(nb, u), Rt.Layout.spare(y)), base, Nat.add(nb, u), e, next)
  +la = {L.fst(S.Cells.last(y, shown, notes, One(s)), S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(shown, Ap.app(notes, S.Spaces.spans(One(s), y)))})), L.snd(S.Spaces.fit(One(s), y), Gc.And(S.Cells.last(y, shown, notes, One(s)), S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(shown, Ap.app(notes, S.Spaces.spans(One(s), y)))}))), fine)) : S.Cells.last(y, shown, notes, One(s))}
  Fr.next.last(y, k, m, shown, notes, One(s), 0n, hp, lim, base, u, e, next, nb, e, {==}, fine, La.last(y, shown, notes, One(s), s, {==}, la), w, K.le.trans(Rt.Layout.spare(y), nb, Nat.add(nb, u), sn, K.le.add(nb, u)), ne,
    La.first(y, shown, notes, One(s), s, s2, Nil{}, Nil{}, {==}, K.le.right(nb, u), Unit{}, Unit{}, la))

# the second one: the pieces
def second(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +hp: Nat, +lim: Nat, +base: Nat, +top: Nat, +end: Nat, +next: Nt.Wd, +n: Nat, +b: Nat, +p: Nat, +nb: Nat, +e: Nat, +fine: S.Cells.fine(y, S.Cells{m, shown, notes, One(Sh.Space.empty(k, hp, lim, base, top, end, next))}),
  +w4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +bt: Gc.Le(base, top), +hn: Gc.Le(hp, Sh.Near(y, lim)), +nt: Gc.Le(Sh.Near(y, lim), top), +tb: Gc.Le(top, b), +sn: Gc.Le(Rt.Layout.spare(y), nb), +ne: Gc.Le(Nat.add(nb, Fr.Pieces.end(n, b, p)), e)) ->
    S.Cells.fine(y, S.Cells{m, shown, Ap.app(Fr.Pieces(n, b, p), notes), One(Ck.After(y, k, base, n, b, p, nb, e, next))}):
  +u = Fr.Pieces.end(n, b, p)
  +s = Sh.Space.empty(k, hp, lim, base, top, end, next)
  +s2 = Sh.Space.empty(k, hp, lim, base, u, e, next)
  +bu = Fr.pieces.le(n, b, p)
  +tu = K.le.trans(top, b, u, tb, bu)
  +ue = K.le.trans(u, Nat.add(nb, u), e, K.le.right(nb, u), ne)
  +la = {L.fst(S.Cells.last(y, shown, notes, One(s)), S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(shown, Ap.app(notes, S.Spaces.spans(One(s), y)))})), L.snd(S.Spaces.fit(One(s), y), Gc.And(S.Cells.last(y, shown, notes, One(s)), S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(shown, Ap.app(notes, S.Spaces.spans(One(s), y)))}))), fine)) : S.Cells.last(y, shown, notes, One(s))}
  third(y, k, m, shown, Ap.app(Fr.Pieces(n, b, p), notes), hp, lim, base, u, e, next, nb,
    Fr.pieces.fine(y, k, m, shown, notes, One(s), 0n, hp, lim, base, top, end, next, n, b, p, e, {==}, fine, La.last(y, shown, notes, One(s), s, {==}, la), watched(base, top, w4, bt), ((K.le.trans(Nat.add(Nat.sub(Sh.Near(y, lim), hp), hp), Sh.Near(y, lim), top, Sh.sub.end(hp, Sh.Near(y, lim), hn), nt)), Unit{}), hn, tb, ue,
      La.first(y, shown, notes, One(s), s, s2, Nil{}, Fr.Pieces(n, b, p), {==}, tu, Unit{}, bel.within(Fr.Pieces(n, b, p), b, u, Fr.pieces.within(n, b, p)), la)),
    watched(base, u, w4, K.le.trans(base, top, u, bt, tu)), sn, ne)

# the first one: the old cells are shown
def shows(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, One(Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds))}),
  ns: Nursed(y, start, lim, base, old, hp, from, to, top, end, olds)) -> S.Cells.fine(y, S.Cells{m, H.Show.of(S.Lay{Nil{}, olds}, shown), notes, One(Sh.Space.empty(k, hp, lim, base, top, end, next))}):
  (+low, (+sh, (+hn, (+ag, +te)))) = ns
  +s = Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds)
  +s2 = Sh.Space.empty(k, hp, lim, base, top, end, next)
  +la = {L.fst(S.Cells.last(y, shown, notes, One(s)), S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(shown, Ap.app(notes, S.Spaces.spans(One(s), y)))})), L.snd(S.Spaces.fit(One(s), y), Gc.And(S.Cells.last(y, shown, notes, One(s)), S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(shown, Ap.app(notes, S.Spaces.spans(One(s), y)))}))), fine)) : S.Cells.last(y, shown, notes, One(s))}
  Sh.show.small(y, k, m, shown, notes, One(s), 0n, start, lim, base, old, hp, from, to, top, full, end, next, Nil{}, olds, hp, Nil{}, {==}, fine, low, sh, ag, te, K.le.refl(hp), hn,
    La.first(y, shown, notes, One(s), s, s2, H.Spots.cells(olds), Nil{}, {==}, Ap.aged.le(olds, old, top, Gc.Wd.place(from), ag), bel.within(H.Spots.cells(olds), old, top, Sh.cells.within(olds, old, top, Ap.aged.within(olds, old, top, Gc.Wd.place(from), ag))), Unit{}, la),
    Fr.spans.are(y, k, m, shown, notes, One(s), 0n, s, {==}, fine))

def past(+y: Rt.Layout, +nb: Nat, +u: Nat, +sn: Gc.Le(Rt.Layout.spare(y), nb)) -> {Nat.add(Rt.Layout.spare(y), Nat.sub(Nat.add(nb, u), Rt.Layout.spare(y))) == Nat.add(nb, u) : Nat}:
  K.le.sub(Rt.Layout.spare(y), Nat.add(nb, u), K.le.trans(Rt.Layout.spare(y), nb, Nat.add(nb, u), sn, K.le.add(nb, u)))

def made.of(+y: Rt.Layout, +k: Nat, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +start: Nat, +lim: Nat, +base: Nat, +old: Nat, +hp: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +olds: H.Spots(), +n: Nat, +b: Nat, +p: Nat, +nb: Nat, +e: Nat,
  +fine: S.Cells.fine(y, S.Cells{m, shown, notes, One(Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds))}), od: N.Spaces.order(One(Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds)), y), +w4: Gc.Le(4n, Nat.sub(base, S.Watch.words())), +tb: Gc.Le(top, b), +sn: Gc.Le(Rt.Layout.spare(y), nb), +ne: Gc.Le(Nat.add(nb, Fr.Pieces.end(n, b, p)), e),
  ns: Nursed(y, start, lim, base, old, hp, from, to, top, end, olds)) ->
    Gc.And(S.Cells.fine(y, Ck.Cells.made(y, m, shown, notes, olds, k, base, n, b, p, nb, e, next)), Gc.And(N.Spaces.order(One(Ck.After(y, k, base, n, b, p, nb, e, next)), y), N.Spaces.past(One(Ck.After(y, k, base, n, b, p, nb, e, next)), b))):
  ((+bs, +no), _) = od
  (+low, (+sh, (+hn, (+ag, +te)))) = ns
  +u = Fr.Pieces.end(n, b, p)
  +nt = K.le.trans(Sh.Near(y, lim), old, top, no, Ap.aged.le(olds, old, top, Gc.Wd.place(from), ag))
  +bt = K.le.trans(base, start, top, bs, K.le.trans(start, hp, top, sh, K.le.trans(hp, Sh.Near(y, lim), top, hn, nt)))
  +bu = Fr.pieces.le(n, b, p)
  (second(y, k, m, H.Show.of(S.Lay{Nil{}, olds}, shown), notes, hp, lim, base, top, end, next, n, b, p, nb, e, shows(y, k, m, shown, notes, start, lim, base, old, hp, from, to, top, full, end, next, olds, fine, (low, (sh, (hn, (ag, te))))), w4, bt, hn, nt, tb, sn, ne),
    (((K.le.trans(base, top, u, bt, K.le.trans(top, b, u, tb, bu)), (%Equal.sym(Nat, Nat.add(Rt.Layout.spare(y), Nat.sub(Nat.add(nb, u), Rt.Layout.spare(y))), Nat.add(nb, u), past(y, nb, u, sn)) : Gc.Le(_, Nat.add(nb, u)); K.le.refl(Nat.add(nb, u)))), Unit{}), ((bu, K.le.trans(b, u, Nat.add(nb, u), bu, K.le.right(nb, u))), Unit{})))

# LAW
def made() -> Ck.Made():
  +y => +k => +m => +shown => +notes => +start => +lim => +base => +old => +hp => +from => +to => +top => +full => +end => +next => +olds => +n => +b => +p => +nb => +e => +fine => +od => +w4 => +tb => +sn => +ne =>
    made.of(y, k, m, shown, notes, start, lim, base, old, hp, from, to, top, full, end, next, olds, n, b, p, nb, e, fine, od, w4, tb, sn, ne,
      nursed(y, start, lim, base, old, hp, from, to, top, full, end, next, olds, L.fst(S.Space.fit(y, Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds)), Unit, L.fst(S.Spaces.fit(One(Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds)), y),
        Gc.And(S.Cells.last(y, shown, notes, One(Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds))), S.Yes(S.Spots.are_apart(Con{S.Low.words(), Ap.app(shown, Ap.app(notes, S.Spaces.spans(One(Ck.Before(start, lim, base, old, hp, from, to, top, full, end, next, olds)), y)))}))), fine))))
