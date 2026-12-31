# lanes: the cells after a lane showed
# ====================================
#
# Cells.next of ./lanes_next_call.bend for a turn that shows. The lane wrote in its own places only, so what is shown, the notes and the places of the other lanes are as they were, also since the state of the turn's start, of which the walk of the lane says the same. That the new cells are free is of ./lanes_shows_cells.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sees.bend as Se
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_pieces.bend as P
import ./lanes_shows_told.bend as To
import ./lanes_shows_records.bend as Re
import ./lanes_next_call.bend as Nc

def stay.of(ps: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: Hp.Spots.same(ps, m, k)) -> N.Stay(ps, k, m):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, rest} Tuple{x, t}:
      (x, stay.of(rest, m, k, t))

def stay.trans(ps: H.Spots(), +a: H.Mem(), +b: H.Mem(), +c: H.Mem(), h: N.Stay(ps, a, b), g: N.Stay(ps, b, c)) -> N.Stay(ps, a, c):
  match ps h g:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{+p, +n}, rest} Tuple{x, t} Tuple{y, u}:
      (Equal.trans(H.Mem(), Hp.Mem.words(n, a, p), Hp.Mem.words(n, b, p), Hp.Mem.words(n, c, p), x, y), stay.trans(rest, a, b, c, t, u))

def stay.app(ps: H.Spots(), +qs: H.Spots(), +a: H.Mem(), +b: H.Mem(), h: N.Stay(ps, a, b), g: N.Stay(qs, a, b)) -> N.Stay(Ap.app(ps, qs), a, b):
  match ps h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, rest} Tuple{x, t}:
      (x, stay.app(rest, qs, a, b, t, g))

def stay.left(ps: H.Spots(), +qs: H.Spots(), +a: H.Mem(), +b: H.Mem(), h: N.Stay(Ap.app(ps, qs), a, b)) -> N.Stay(ps, a, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{x, t}:
      (x, stay.left(rest, qs, a, b, t))

def stay.right(ps: H.Spots(), +qs: H.Spots(), +a: H.Mem(), +b: H.Mem(), h: N.Stay(Ap.app(ps, qs), a, b)) -> N.Stay(qs, a, b):
  match ps h:
    case Nil{} t:
      t
    case Con{Gc.Spot{_, _}, rest} Tuple{_, t}:
      stay.right(rest, qs, a, b, t)

def notes.stay(ps: H.Spots(), +m: H.Mem(), +k: H.Mem(), h: N.Stay(ps, m, k)) -> Nc.Notes.stay(ps, m, k):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, rest} Tuple{x, t}:
      (Inl{(x, Unit{})}, notes.stay(rest, m, k, t))

# what the walk of the lane says, with the notes after the rest
def order(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, h: N.Stay(N.Lane.others(l, y, S.Cells{m0, shown, notes, ss}), m, m0)) ->
  Gc.And(N.Stay(Con{Se.Bottom(), Ap.app(shown, S.Spaces.spans(P.Lanes.less(ss, l), y))}, m, m0), N.Stay(notes, m, m0)):
  (b, +t) = h
  +qs = S.Spaces.spans(P.Lanes.less(ss, l), y)
  +u = stay.right(shown, Ap.app(notes, qs), m, m0, t)
  ((b, stay.app(shown, qs, m, m0, stay.left(shown, Ap.app(notes, qs), m, m0, t), stay.right(notes, qs, m, m0, u))), stay.left(notes, qs, m, m0, u))

# no write of the lane is in the places of another one
def others(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat, +s: S.Space, +e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +ls: H.Spots(), +c: P.Cover(ls, S.Space.spans(y, s)), +vs: List<&2, S.Put>, +g: S.Puts.in(vs, ls)) ->
  Hp.Spots.same(S.Spaces.spans(P.Lanes.less(ss, l), y), m, S.Puts.on(vs, m)):
  +all = S.Spaces.spans(ss, y)
  +qs = S.Space.spans(y, s)
  +os = S.Spaces.spans(P.Lanes.less(ss, l), y)
  +q = Ap.are.app(notes, all, L.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, all))), Ap.Apart(shown, Ap.app(notes, all)), Ap.are.app(shown, Ap.app(notes, all), Ap.places.are(y, m, shown, notes, ss, fine))))
  Ap.puts.spots(os, vs, m, ls, Ap.apart.sym(ls, os, P.cover.apart(ls, qs, os, c, P.less.own(ss, l, y, s, e, P.are.of(all, L.fst(S.Yes(S.Spots.are_apart(all)), Ap.Apart(notes, all), q))))), g)

def both(+shown: H.Spots(), +qs: H.Spots(), +a: H.Mem(), +b: H.Mem(), h: N.Stay(Con{Se.Bottom(), shown}, a, b), g: N.Stay(qs, a, b)) -> N.Stay(Con{Se.Bottom(), Ap.app(shown, qs)}, a, b):
  (x, t) = h
  (x, stay.app(shown, qs, a, b, t, g))

# what is shown, and the places of the other lanes
def Rest(+y: Rt.Layout, +shown: H.Spots(), +ss: List<&2, S.Lane>, +l: Nat) -> H.Spots():
  Con{Se.Bottom(), Ap.app(shown, S.Spaces.spans(P.Lanes.less(ss, l), y))}

# LEMMA: they and the notes stay since m0, when the lane writes vs in its own places ls. The cells are those before the lane showed
def stays(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s: S.Space, +ls: H.Spots(), +vs: List<&2, S.Put>, +e: Ap.Of(ss, l, s), +fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss}), +c: P.Cover(ls, S.Space.spans(y, s)), +g: S.Puts.in(vs, ls),
  w: Gc.And(N.Stay(Rest(y, shown, ss, l), m, m0), N.Stay(notes, m, m0))) -> Gc.And(N.Stay(Rest(y, shown, ss, l), S.Puts.on(vs, m), m0), N.Stay(notes, S.Puts.on(vs, m), m0)):
  (w1, w2) = w
  +k = S.Puts.on(vs, m)
  +os = S.Spaces.spans(P.Lanes.less(ss, l), y)
  +a = both(shown, os, k, m, stay.of(Con{Se.Bottom(), shown}, m, k, To.same.of(y, m, shown, notes, ss, l, s, e, fine, ls, c, vs, g)), stay.of(os, m, k, others(y, m, shown, notes, ss, l, s, e, fine, ls, c, vs, g)))
  +b = stay.of(notes, m, k, Re.notes.same(y, m, shown, notes, ss, l, s, e, fine, ls, c, vs, g))
  (stay.trans(Rest(y, shown, ss, l), k, m, m0, a, w1), stay.trans(notes, k, m, m0, b, w2))

# LAW. m0: the memory of the state, k: that of now. new, olds: the cells that the lane showed, ns: the notes that it made, s2: its space
def next(+l: Nat, +y: Rt.Layout, +m0: H.Mem(), +k: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +s2: S.Space, +new: H.Spots(), +olds: H.Spots(), +ns: H.Spots(), w: Gc.And(N.Stay(Rest(y, shown, ss, l), k, m0), N.Stay(notes, k, m0)),
  f2: S.Cells.fine(y, S.Cells{k, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)})) -> Nc.Cells.next(l, y, S.Cells{m0, shown, notes, ss}, S.Cells{k, H.Show.of(S.Lay{new, olds}, shown), Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}):
  (w1, w2) = w
  +c1 = H.Spots.cells(new)
  +c2 = H.Spots.cells(olds)
  (f2, (k, (Ap.app(c1, c2), (ns, (s2, (Equal.cong(H.Spots(), S.Cells, z => S.Cells{k, z, Ap.app(ns, notes), P.Lanes.put(ss, l, s2)}, Ap.app(c1, Ap.app(c2, shown)), Ap.app(Ap.app(c1, c2), shown), Equal.sym(H.Spots(), Ap.app(Ap.app(c1, c2), shown), Ap.app(c1, Ap.app(c2, shown)), K.app.assoc(Gc.Spot, c1, c2, shown))), (w1, notes.stay(notes, k, m0, w2))))))))
