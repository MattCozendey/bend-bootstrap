# The way into a stop: from the text of the state
# ===============================================
#
# Before of lanes_halt_plan.bend, for a first lane in its turn, from the clauses of lanes_now.bend. One thing the text of the state does not say: how the words At.used and At.away.now of the first lane, which Halt counts with,
# belong to the pieces. The first lane sets them at the start of a dispatch from the boards of the last one, no other lane has its turn before it ends its own, and Forget sets them to 0. This is Heard.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Runtime/proofs/gc_lin.bend as L
import ../../../../Compiler/Runtime/proofs/lane_shown.bend as Sh
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/pieces_text.bend as Pt
import ../../Shader/proofs/meaning.bend as Me
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_common.bend as Mc
import ./lanes_halt_into.bend as Hi
import ./lanes_halt_pieces.bend as Hq
import ./lanes_halt_start.bend as Hs
import ./lanes_halt_numbers.bend as Hn
import ./lanes_halt_plan.bend as Hp0

def Spots() -> Data:
  List<&2, Gc.Spot>

def Words() -> Data:
  List<&2, Nt.Wd>

def Lanes() -> Data:
  List<&2, S.Lane>

# WHAT THE FIRST LANE HAS HEARD of the pieces: us are the pages that the other lanes use, one number for each piece, and the two words say their sum, or a lane was away and all count as used. rest: the other lanes, k: how many
# pieces there are. In a mode without pieces there is nothing to hear
def Heard(+bs: Mm.Buffers, +two: Nat, +mo: U32, +rest: Lanes(), +notes: Spots(), +p: U32, +k: U32, +c: U32, +us: List<&2, Nat>, +used: U32, +aw: U32) -> Data:
  Gc.And(S.Link.is(bs, two, G.At.used(), used), Gc.And(S.Link.is(bs, two, G.At.away.now(), aw), Gc.And(Hq.Pieces.used(us, rest, notes, p, c, 0n), Hn.Told(U32.is_eq(mo, G.Mode.many()), us, k, c, Me.Pick(aw, U32.mul(k, Pt.Piece.of(c)), used)))))

# the same as a clause of the state: for the first lane, with the cells, the pieces and the mode that the state names
def Hears(+bs: Mm.Buffers, +two: Nat, +mo: U32, cs: S.Cells, +p: U32, +k: U32, +c: U32) -> Data:
  match cs:
    case S.Cells{_, _, _, Nil{}}:
      Unit
    case S.Cells{_, _, +notes, Con{_, +rest}}:
      Hp.Ex(List<&2, Nat>, us => Hp.Ex(U32, used => Hp.Ex(U32, aw => Heard(bs, two, mo, rest, notes, p, k, c, us, used, aw))))

# without pieces it says nothing but that the two words are there
def hears.none(+bs: Mm.Buffers, +two: Nat, +mo: U32, cs: S.Cells, +p: U32, +k: U32, +c: U32, +used: U32, +aw: U32, +e: {U32.is_eq(mo, G.Mode.many()) == False{} : Bool}, +l1: S.Link.is(bs, two, G.At.used(), used), +l2: S.Link.is(bs, two, G.At.away.now(), aw)) -> Hears(bs, two, mo, cs, p, k, c):
  match cs:
    case S.Cells{_, _, _, Nil{}}:
      Unit{}
    case S.Cells{_, _, +notes, Con{_, +rest}}:
      (Nil{}, (used, (aw, (l1, (l2, (Unit{}, (%Equal.sym(Bool, U32.is_eq(mo, G.Mode.many()), False{}, e) : Hn.Told(_, Nil{}, k, c, Me.Pick(aw, U32.mul(k, Pt.Piece.of(c)), used)); {==})))))))

# The clauses of the checkpoint
# -----------------------------

def sides.of(ks: Spots(), +y: Rt.Layout, +b: Nat, s: N.Shown.sides(ks, b), r: N.Shown.real(ks, y)) -> Hi.Sides(ks, Rt.Layout.old(y), b):
  match ks s r:
    case Nil{} _ _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{t, s1} Tuple{Tuple{one, l}, r1}:
      ((one, (l, t)), sides.of(rest, y, b, s1, r1))

def notes.of(ps: Spots(), +b: Nat, h: N.Notes.past(ps, b)) -> Hq.From.all(ps, b):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, r}:
      (e, notes.of(rest, b, r))

# a place that is on one side of b is apart from no words there
def side.none(ps: Spots(), +b: Nat, h: N.Shown.sides(ps, b)) -> Hp.Spots.apart(ps, b, 0n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{Inl{e}, r}:
      (Inr{e}, side.none(rest, b, r))
    case Con{Gc.Spot{_, _}, +rest} Tuple{Inr{e}, r}:
      (Inl{e}, side.none(rest, b, r))

def past.none(ps: Spots(), +b: Nat, h: N.Notes.past(ps, b)) -> Hp.Spots.apart(ps, b, 0n):
  match ps h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{_, _}, +rest} Tuple{e, r}:
      (Inl{e}, past.none(rest, b, r))

# what the hole of hn words gives
def Holed(+ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +b: Nat, +hn: Nat) -> Data:
  Gc.And(Hp.Spots.apart(ks, b, hn), Gc.And(Hp.Spots.apart(notes, b, hn), Gc.And(N.Spaces.past(rest, Nat.add(hn, b)), Gc.Le(Nat.add(hn, b), start))))

# the last part of N.Hole.now, for hn words: S.Lane{0n, s} is the first lane
def Hole.is(+hn: Nat, +b: Nat, +mo: U32, +ks: Spots(), +notes: Spots(), +ss: Lanes()) -> Data:
  Gc.Alt({hn == 0n : Nat}, Gc.And({mo == G.Mode.many() : U32}, Gc.And(N.Spaces.past(ss, Nat.add(hn, b)), Hp.Spots.apart(List.append(&2, Gc.Spot, ks, notes), b, hn))))

def holed(+ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +mo: U32, h: Hole.is(hn, b, mo, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}), +sd: N.Shown.sides(ks, b), +np: N.Notes.past(notes, b), pa: N.Spaces.past(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, b)) -> Holed(ks, notes, rest, start, b, hn):
  match h pa:
    case Inl{+e} Tuple{Tuple{+s0, _}, +r0}:
      %Equal.sym(Nat, hn, 0n, e) : Holed(ks, notes, rest, start, b, _)
      (side.none(ks, b, sd), (past.none(notes, b, np), (r0, s0)))
    case Inr{Tuple{_, Tuple{Tuple{Tuple{+s1, _}, +r1}, +ap}}} _:
      +a = Ap.apart.app(ks, notes, b, hn, ap)
      (L.fst(Hp.Spots.apart(ks, b, hn), Hp.Spots.apart(notes, b, hn), a), (L.snd(Hp.Spots.apart(ks, b, hn), Hp.Spots.apart(notes, b, hn), a), (r1, s1)))

# From the text
# -------------

# the clauses that are taken, by their names in lanes_now.bend, for the class c of the pieces. low: the watched frames of one lane have their place before it; near, te: the memory has at most 65535 pages, and the free words of the old space are in it
def Text(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +mo: U32) -> Data:
  Gc.And(S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), Gc.And(N.Spaces.order(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, y), Gc.And({base == Rt.Layout.start(y) : Nat}, Gc.And(N.Spaces.past(Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}, b),
    Gc.And(N.Shown.sides(ks, b), Gc.And(N.Shown.real(ks, y), Gc.And(N.Notes.past(notes, b), Gc.And(Hole.is(hn, b, mo, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}),
      Gc.And(Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b), Gc.And(Gc.Le(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim)), Gc.And(Hq.Pieces.used(us, rest, notes, p, c, 0n), Gc.And(Mn.Class(c),
        Gc.And(Gc.Le(Nat.add(4n, S.Watch.words()), Rt.Layout.start(y)), Gc.And(Mn.Near(end), Gc.Le(top, end)))))))))))))))

def before.go(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +fine: S.Cells.fine(y, S.Cells{m, ks, notes, Con{S.Lane{0n, Hs.First(start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds)}, rest}}), order: Gc.And(Gc.Le(base, start), Gc.Le(Nat.add(Rt.Layout.spare(y), lim), od)), +eb: {base == Rt.Layout.start(y) : Nat}, +sd: N.Shown.sides(ks, b), +re: N.Shown.real(ks, y), +np: N.Notes.past(notes, b), +ob: Gc.Le(Nat.add(Rt.Layout.spare(y), Rt.Layout.old(y)), b),
  +nu: Gc.Le(Nat.add(N.Nursery.words(c), b), Nat.add(Rt.Layout.spare(y), lim)), +used: Hq.Pieces.used(us, rest, notes, p, c, 0n), +hc: Mn.Class(c), +low: Gc.Le(Nat.add(4n, S.Watch.words()), Rt.Layout.start(y)), +ne: Mn.Near(end), +te: Gc.Le(top, end), ho: Holed(ks, notes, rest, start, b, hn)) -> Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c):
  (_, sp) = order
  (kb, (nh, (pa, hs))) = ho
  (fine, (sp, ((%Equal.sym(Nat, base, Rt.Layout.start(y), eb) : Gc.Le(Nat.add(4n, S.Watch.words()), _); low), (eb, (sides.of(ks, y, b, sd, re), (ob, (kb, (notes.of(notes, b, np), (nh, (pa, (hs, (nu, (used, (Mc.pieces.some(c, hc), (ne, te)))))))))))))))

# LEMMA: they give what the way into a stop asks of the memory
def before(+y: Rt.Layout, +m: Words(), +ks: Spots(), +notes: Spots(), +rest: Lanes(), +start: Nat, +lim: Nat, +base: Nat, +od: Nat, +hp: Nat, +l: Nat, +from: Nt.Wd, +to: Nt.Wd, +top: Nat, +full: Nat, +end: Nat, +next: Nt.Wd, +new: Spots(), +olds: Spots(), +b: Nat, +hn: Nat, +us: List<&2, Nat>, +p: U32, +c: U32, +mo: U32, h: Text(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, mo)) -> Hp0.Before(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c):
  (+fine, ((+order, _), (+eb, (+pa, (+sd, (+re, (+np, (+ho, (+ob, (+nu, (+used, (+hc, (+low, (+ne, +te)))))))))))))) = h
  before.go(y, m, ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, us, p, c, fine, order, eb, sd, re, np, ob, nu, used, hc, low, ne, te, holed(ks, notes, rest, start, lim, base, od, hp, l, from, to, top, full, end, next, new, olds, b, hn, mo, ho, sd, np, pa))
