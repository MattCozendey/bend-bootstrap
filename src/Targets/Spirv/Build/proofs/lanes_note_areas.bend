import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/areas.bend as Ar
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Ae
import ./lanes_make_memory.bend as Mk
import ./lanes_make_numbers.bend as Mn
import ./lanes_noted_left.bend as Nd

# Records as areas
# ================
#
# The record of an offer is a note of 6 cells, 12 words. As an area of ../../Machine/proofs/areas.bend it fits, and two records with different numbers are apart.

def Rec(+id: Nat) -> Ar.Area:
  Ar.Area{False{}, id, 12}

# It fits
# -------

def low(ps: H.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(ps, a, n), r: N.Places.real(ps)) -> Gc.Le(4n, a):
  match ps h r:
    case Nil{} h _:
      Empty.absurd(Gc.Le(4n, a), h)
    case Con{Gc.Spot{+b, _}, _} Inl{Tuple{+e, _}} Tuple{+l, _}:
      %e : Gc.Le(4n, _)
      l
    case Con{_, +rest} Inr{h1} Tuple{_, r1}:
      low(rest, a, n, h1, r1)

def end(+id: Nat, +q: Nat, +le: Gc.Le(Nat.add(6n, id), Mn.W(q))) -> Li.Le(Ar.End(id, 12), Nd.T14(q)):
  %Equal.sym(Nat, Nat.add(Nat.double(id), 12n), 1n+Nat.add(Nat.double(id), 11n), K.add.succ(Nat.double(id), 11n)) : Li.Le(_, Nd.T14(q))
  Nd.before(id, 6n, 11n, q, le, {==})

def fits.of(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, +id: Nat, +sp: Gc.Spots.has(notes, id, 6n), +h: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss}), +l4: Gc.Le(4n, id), p: Hp.Ex(Nat, q => Nd.Sized(bs, q))) -> Ar.Area.fits(Rec(id)):
  match p:
    case Tuple{+q, Tuple{+e, +lt}}:
      +g = {Nu.fits.le(Nm.n30(), Ar.End(id, 12), Nd.T14(q), end(id, q, Nd.one(notes, id, 6n, 0n, Mn.W(q), sp, Nd.ends(y, m, shown, notes, ss, bs, q, (e, lt), h))), Nd.f30(q, lt)) : {Nu.fits(Nm.n30(), Ar.End(id, 12)) == True{} : Bool}}
      (Dou.fits.times2(2n, Nm.n30(), Ar.End(id, 12), g), K.le.trans(1n, 4n, id, {==}, l4))

def first(+shown: H.Spots(), +more: H.Spots(), h: N.Places.real(Ap.app(shown, more))) -> N.Places.real(more):
  K.p2.snd(N.Places.real(shown), N.Places.real(more), Mk.real.split(shown, more, h))

def reals(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +bs: Mm.Buffers, h: N.Cells.real(y, bs, S.Cells{m, shown, notes, ss})) -> N.Places.real(notes):
  match h:
    case Tuple{+r, _}:
      +ps = {S.Spaces.spans(ss, y) : H.Spots()}
      K.p2.fst(N.Places.real(notes), N.Places.real(ps), Mk.real.split(notes, ps, first(shown, Ap.app(notes, ps), r)))

# LEMMA
def fits(+y: Rt.Layout, cs: S.Cells, +bs: Mm.Buffers, +id: Nat, +h: N.Cells.real(y, bs, cs), +w: M.Whole(bs, 1), +sp: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words())) -> Ar.Area.fits(Rec(id)):
  match cs h sp:
    case S.Cells{+m, +shown, +notes, +ss} +h +sp:
      fits.of(y, m, shown, notes, ss, bs, id, sp, h, low(notes, id, 6n, sp, reals(y, m, shown, notes, ss, bs, h)), Nd.pages(bs, w))

# Two of them
# -----------

def two(ps: H.Spots(), +a: Nat, +n: Nat, +b: Nat, +m: Nat, +ne: {Nat.is_eq(a, b) == False{} : Bool}, +h: S.Yes(S.Spots.are_apart(ps)), g: Gc.Spots.has(ps, a, n), i: Gc.Spots.has(ps, b, m)) -> Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a)):
  match ps g i:
    case Nil{} e _:
      match e:
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{+e, +f}} Inl{Tuple{+e2, _}}:
      K.ft((Gc.Alt(Gc.Le(Nat.add(n, a), b), Gc.Le(Nat.add(m, b), a))), Equal.trans(Bool, True{}, Nat.is_eq(a, b), False{}, Equal.sym(Bool, Nat.is_eq(a, b), True{}, (%e : {Nat.is_eq(_, b) == True{} : Bool}; %e2 : {Nat.is_eq(x, _) == True{} : Bool}; K.eq.refl(x))), ne))
    case Con{Gc.Spot{+x, +k}, +rest} Inl{Tuple{+e, +f}} Inr{i1}:
      Ae.head.apart(rest, x, k, a, n, b, m, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), i1)
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inl{Tuple{+e, +f}}:
      Ap.swap(Gc.Le(Nat.add(m, b), a), Gc.Le(Nat.add(n, a), b), Ae.head.apart(rest, x, k, b, m, a, n, e, f, K.and.l(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1))
    case Con{Gc.Spot{+x, +k}, +rest} Inr{g1} Inr{i1}:
      two(rest, a, n, b, m, ne, K.and.r(S.Spots.miss(rest, Gc.Spot{x, k}), S.Spots.are_apart(rest), h), g1, i1)

def notes.are(+y: Rt.Layout, +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +h: S.Yes(S.Spots.are_apart(Ap.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)))))) -> S.Yes(S.Spots.are_apart(notes)):
  Ae.are.left(notes, S.Spaces.spans(ss, y), K.p2.fst(S.Yes(S.Spots.are_apart(Ap.app(notes, S.Spaces.spans(ss, y)))), Ap.Apart(shown, Ap.app(notes, S.Spaces.spans(ss, y))), Ap.are.app(shown, Ap.app(notes, S.Spaces.spans(ss, y)), h)))

# LEMMA
def apart(+y: Rt.Layout, cs: S.Cells, +a: Nat, +b: Nat, +ne: {Nat.is_eq(a, b) == False{} : Bool}, +h: S.Cells.fine(y, cs), +g: Gc.Spots.has(N.Cells.notes(cs), a, S.Record.words()), +i: Gc.Spots.has(N.Cells.notes(cs), b, S.Record.words())) -> {Ar.Area.apart(Rec(a), Rec(b)) == True{} : Bool}:
  match cs h g i:
    case S.Cells{+m, +shown, +notes, +ss} +h +g +i:
      Ae.mem.apart(a, 6n, 12, b, 6n, 12, {==}, {==}, two(notes, a, 6n, b, 6n, ne, notes.are(y, shown, notes, ss, Ap.places.are(y, m, shown, notes, ss, h)), g, i))

# What the state says of its numbers
# ----------------------------------

def noted.if(q: Bool, +rest: List<&2, Nat>, +notes: H.Spots(), +id: Nat, +x: Nat, +e: {Nat.is_eq(id, x) == q : Bool}, +a: Gc.Spots.has(notes, x, S.Record.words()), i: {Bool.or(q, S.Nats.has(rest, id)) == True{} : Bool}, more: {S.Nats.has(rest, id) == True{} : Bool} -> Gc.Spots.has(notes, id, S.Record.words())) -> Gc.Spots.has(notes, id, S.Record.words()):
  match q:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Gc.Spots.has(notes, _, S.Record.words())
      a
    case False{}:
      more(i)

# LEMMA. One of the numbers is a note
def noted(ids: List<&2, Nat>, +notes: H.Spots(), +id: Nat, h: N.Noted(ids, notes), i: {S.Nats.has(ids, id) == True{} : Bool}) -> Gc.Spots.has(notes, id, S.Record.words()):
  match ids h i:
    case Nil{} _ i:
      K.ff(Gc.Spots.has(notes, id, S.Record.words()), i)
    case Con{+x, +rest} Tuple{+a, +r} +i:
      noted.if(Nat.is_eq(id, x), rest, notes, id, x, {==}, a, i, z => noted(rest, notes, id, r, z))
