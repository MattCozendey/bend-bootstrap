import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/bits.bend as Bi
import ../../../../Shared/proofs/nat.bend as Na
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Uu
import ../../../../Shared/proofs/divide.bend as Dv
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/spared.bend as Sp
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/passes_count.bend as Pc
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_apart.bend as Ap
import ./lanes_areas.bend as Aa
import ./lanes_end_words.bend as Ew
import ./lanes_saved.bend as Sa
import ./lanes_saved_places.bend as Pl
import ./lanes_saved_memory.bend as Me2
import ./lanes_marked_half.bend as Ml
import ./lanes_rest.bend as Re
import ./lanes_rest_view.bend as V
import ./lanes_rest_slots.bend as Ss
import ./lanes_rest_records.bend as Rr

# One half of a record after a turn
# =================================
#
# For ./lanes_rest_records.bend. LEMMA half: the half i of the record id, which is a note after the turn too, is as before, or the turn wrote this very half (rs). It is in no memory of the lane, and in nothing that the lane takes.

def No(b: Bool) -> Data:
  {b == False{} : Bool}

# How large the memory is
# -----------------------

def bit.le(b: Bool, +h: Nat) -> Gc.Le(Nat.double(h), Q.bit(b, h)):
  match b:
    case True{}:
      K.le.right(1n, Nat.double(h))
    case False{}:
      K.le.refl(Nat.double(h))

def half.le(+n: Nat) -> Gc.Le(Nat.double(Q.half(n)), n):
  %Q.halves(n) : Gc.Le(Nat.double(Q.half(n)), _)
  bit.le(Q.odd(n), Q.half(n))

def shr.le(+x: U32) -> Gc.Le(Nat.double(U32.to_nat(U32.shrn(x, 1n))), U32.to_nat(x)):
  +n = U32.to_nat(x)
  +f = Na.to.fits(x)
  %Na.from.to(x) : Gc.Le(Nat.double(U32.to_nat(U32.shrn(_, 1n))), n)
  %Equal.sym(U32, U32.shrn(U32.from_nat(n), 1n), U32.from_nat(Q.half(n)), Uu.shr.half(n, f)) : Gc.Le(Nat.double(U32.to_nat(_)), n)
  %Equal.sym(Nat, U32.to_nat(U32.from_nat(Q.half(n))), Q.half(n), Uu.to.from(Q.half(n), Q.half.fits(n, Nu.n31(), f))) : Gc.Le(Nat.double(_), n)
  half.le(n)

# a record that ends in the memory has numbers of 32 bits
def Fits(+id: Nat) -> Data:
  Pc.Fits(Nat.double(Nat.add(6n, id)))

def fits.of(+id: Nat, +n: U32, h: Gc.Le(Nat.add(6n, id), U32.to_nat(U32.shrn(n, 1n)))) -> Fits(id):
  Nm.fits.le(Nu.n32(), Nat.double(Nat.add(6n, id)), U32.to_nat(n), K.le.trans(Nat.double(Nat.add(6n, id)), Nat.double(U32.to_nat(U32.shrn(n, 1n))), U32.to_nat(n), Ml.double.le(Nat.add(6n, id), U32.to_nat(U32.shrn(n, 1n)), h), shr.le(n)), Na.to.fits(n))

def within.at(ps: Re.Spots(), +a: Nat, +hi: Nat, h: Ap.Within(ps, 0n, hi), g: Gc.Spots.has(ps, a, 6n)) -> Gc.Le(Nat.add(6n, a), hi):
  match ps h g:
    case Nil{} _ e:
      Empty.absurd(Gc.Le(Nat.add(6n, a), hi), e)
    case Con{Gc.Spot{+x, +k}, _} Tuple{Tuple{_, l}, _} Inl{Tuple{+e, +f}}:
      %e : Gc.Le(Nat.add(6n, _), hi)
      %f : Gc.Le(Nat.add(_, x), hi)
      l
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, h} Inr{g}:
      within.at(rest, a, hi, h, g)

def has.left(ps: Re.Spots(), +qs: Re.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(ps, a, n)) -> Gc.Spots.has(List.append(&2, Gc.Spot, ps, qs), a, n):
  match ps h:
    case Nil{} e:
      Empty.absurd(Gc.Spots.has(qs, a, n), e)
    case Con{Gc.Spot{_, _}, _} Inl{e}:
      Inl{e}
    case Con{Gc.Spot{_, _}, +rest} Inr{h}:
      Inr{has.left(rest, qs, a, n, h)}

def has.right(ps: Re.Spots(), +qs: Re.Spots(), +a: Nat, +n: Nat, h: Gc.Spots.has(qs, a, n)) -> Gc.Spots.has(List.append(&2, Gc.Spot, ps, qs), a, n):
  match ps:
    case Nil{}:
      h
    case Con{Gc.Spot{_, _}, +rest}:
      Inr{has.right(rest, qs, a, n, h)}

# LEMMA
def fits(+y: Rt.Layout, +u: Mm.Buffers, cs: S.Cells, +id: Nat, r: N.Cells.real(y, u, cs), h: Gc.Spots.has(N.Cells.notes(cs), id, 6n)) -> Fits(id):
  match cs r:
    case S.Cells{_, +shown, +notes, +ss} Tuple{_, Tuple{+n, Tuple{_, g}}}:
      +sp = S.Spaces.spans(ss, y)
      fits.of(id, n, within.at(List.append(&2, Gc.Spot, shown, List.append(&2, Gc.Spot, notes, sp)), id, U32.to_nat(U32.shrn(n, 1n)), g, has.right(shown, List.append(&2, Gc.Spot, notes, sp), id, 6n, has.left(notes, sp, id, 6n, h))))

# the place of the half i
def end.le(+id: Nat, +i: Nat, h: Gc.Le(1n+i, 12n)) -> Gc.Le(Nat.add(i, Nat.double(id)), Nat.double(Nat.add(6n, id))):
  Bi.le.add2(i, Nat.double(id), 12n, Nat.double(id), Ml.less(i, 12n, h), K.le.refl(Nat.double(id)))

def number(+id: Nat, +i: U32, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +f: Fits(id)) -> {U32.to_nat(U32.add(Ls.At(id), i)) == Nat.add(Nat.double(id), U32.to_nat(i)) : Nat}:
  +c = U32.to_nat(i)
  %Equal.sym(U32, i, Gr.U(c), Dv.U32.nat(i)) : {U32.to_nat(U32.add(Ls.At(id), _)) == Nat.add(Nat.double(id), c) : Nat}
  %Equal.sym(U32, U32.add(Ls.At(id), Gr.U(c)), Gr.U(Nat.add(c, Nat.double(id))), Ml.word(id, c)) : {U32.to_nat(_) == Nat.add(Nat.double(id), c) : Nat}
  Equal.trans(Nat, U32.to_nat(Gr.U(Nat.add(c, Nat.double(id)))), Nat.add(c, Nat.double(id)), Nat.add(Nat.double(id), c), Pc.to.u(Nat.add(c, Nat.double(id)), Nm.fits.le(Nu.n32(), Nat.add(c, Nat.double(id)), Nat.double(Nat.add(6n, id)), end.le(id, c, hi), f)), K.add.comm(c, Nat.double(id)))

# Nothing that the lane has or takes
# ----------------------------------

def apart.at(ls: Re.Spots(), +a: Nat, +n: Nat, +id: Nat, h: Hp.Spots.apart(ls, a, n), g: Gc.Spots.has(ls, id, 6n)) -> Gc.Alt(Gc.Le(Nat.add(6n, id), a), Gc.Le(Nat.add(n, a), id)):
  match ls h g:
    case Nil{} _ e:
      Empty.absurd(Gc.Alt(Gc.Le(Nat.add(6n, id), a), Gc.Le(Nat.add(n, a), id)), e)
    case Con{Gc.Spot{+x, +k}, _} Tuple{Inl{l}, _} Inl{Tuple{+e, _}}:
      Inr{(%e : Gc.Le(Nat.add(n, a), _); l)}
    case Con{Gc.Spot{+x, +k}, _} Tuple{Inr{l}, _} Inl{Tuple{+e, +f}}:
      Inl{(%e : Gc.Le(Nat.add(6n, _), a); %f : Gc.Le(Nat.add(_, x), a); l)}
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, h} Inr{g}:
      apart.at(rest, a, n, id, h, g)

def taken(gone: Re.Spots(), +notes: Re.Spots(), +id: Nat, +g: Gc.Spots.has(notes, id, 6n), h: Ap.Apart(gone, notes)) -> Hp.Spots.apart(gone, id, 6n):
  match gone h:
    case Nil{} _:
      Unit{}
    case Con{Gc.Spot{+a, +n}, +rest} Tuple{x, h}:
      (apart.at(notes, a, n, id, x, g), taken(rest, notes, id, g, h))

def pick(ps: Re.Spots(), +ls: Re.Spots(), +id: Nat, h: Ap.Apart(ps, ls), g: Gc.Spots.has(ps, id, 6n)) -> Hp.Spots.apart(ls, id, 6n):
  match ps h g:
    case Nil{} _ e:
      Empty.absurd(Hp.Spots.apart(ls, id, 6n), e)
    case Con{Gc.Spot{+x, +k}, _} Tuple{a, _} Inl{Tuple{+e, +f}}:
      %e : Hp.Spots.apart(ls, _, 6n)
      %f : Hp.Spots.apart(ls, x, _)
      a
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, h} Inr{g}:
      pick(rest, ls, id, h, g)

def snd(-a: Data, -b: Data, h: Gc.And(a, b)) -> b:
  (_, y) = h
  y

def fst(-a: Data, -b: Data, h: Gc.And(a, b)) -> a:
  (x, _) = h
  x

def apart.on(ps: Re.Spots(), +qs: Re.Spots(), +id: Nat, h: Hp.Spots.apart(ps, id, 6n), g: Hp.Spots.apart(qs, id, 6n)) -> Hp.Spots.apart(List.append(&2, Gc.Spot, ps, qs), id, 6n):
  match ps h:
    case Nil{} _:
      g
    case Con{Gc.Spot{_, _}, +rest} Tuple{a, h}:
      (a, apart.on(rest, qs, id, h, g))

def only.if(q: Bool, +s: S.Space, +k: Nat, +rest: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +id: Nat, h: Gc.And(Hp.Spots.apart(S.Space.spans(y, s), id, 6n), Hp.Spots.apart(S.Spaces.spans(rest, y), id, 6n)), next: Hp.Spots.apart(S.Spaces.spans(rest, y), id, 6n) -> Hp.Spots.apart(Re.Own.spans(rest, l, y), id, 6n)) ->
  Hp.Spots.apart(S.Spaces.spans(Bool.pick(List<&2, S.Lane>, q, [S.Lane{k, s}], Re.Lanes.only(rest, l)), y), id, 6n):
  match q h:
    case True{} Tuple{a, _}:
      apart.on(S.Space.spans(y, s), Nil{}, id, a, Unit{})
    case False{} Tuple{_, b}:
      next(b)

def only(ss: List<&2, S.Lane>, +l: Nat, +y: Rt.Layout, +id: Nat, h: Hp.Spots.apart(S.Spaces.spans(ss, y), id, 6n)) -> Hp.Spots.apart(Re.Own.spans(ss, l, y), id, 6n):
  match ss:
    case Nil{}:
      Unit{}
    case Con{S.Lane{+k, +s}, +rest}:
      only.if(Nat.is_eq(k, l), s, k, rest, l, y, id, Ap.apart.app(S.Space.spans(y, s), S.Spaces.spans(rest, y), id, 6n, h), g => only(rest, l, y, id, g))

def had(ps: Re.Spots(), +qs: Re.Spots(), +id: Nat, h: Re.All.had(ps, qs), g: Gc.Spots.has(ps, id, 6n)) -> Gc.Spots.has(qs, id, 6n):
  match ps h g:
    case Nil{} _ e:
      Empty.absurd(Gc.Spots.has(qs, id, 6n), e)
    case Con{Gc.Spot{+x, +k}, _} Tuple{a, _} Inl{Tuple{+e, +f}}:
      %e : Gc.Spots.has(qs, _, 6n)
      %f : Gc.Spots.has(qs, x, _)
      a
    case Con{Gc.Spot{_, _}, +rest} Tuple{_, h} Inr{g}:
      had(rest, qs, id, h, g)

# what the step of the cells says of a record that is a note after it
def Clear(+y: Rt.Layout, +l: Nat, +gone: Re.Spots(), +cs: S.Cells, +id: Nat) -> Data:
  Gc.And(Gc.And(Gc.Spots.has(N.Cells.notes(cs), id, 6n), S.Yes(S.Spots.are_apart(N.Cells.notes(cs)))), Gc.And(Hp.Spots.apart(gone, id, 6n), Hp.Spots.apart(Re.Own.spans(N.Cells.lanes(cs), l, y), id, 6n)))

def clear.of(+y: Rt.Layout, +l: Nat, +gone: Re.Spots(), +m: List<&2, Nt.Wd>, +shown: Re.Spots(), +notes: Re.Spots(), +ss: List<&2, S.Lane>, +notes2: Re.Spots(), +id: Nat, +g: Gc.Spots.has(notes2, id, 6n), a: Re.All.had(notes2, notes), b: Ap.Apart(gone, notes2), fine: S.Cells.fine(y, S.Cells{m, shown, notes, ss})) -> Clear(y, l, gone, S.Cells{m, shown, notes, ss}, id):
  +sp = S.Spaces.spans(ss, y)
  +n = had(notes2, notes, id, a, g)
  +r = {fst(S.Yes(S.Spots.are_apart(List.append(&2, Gc.Spot, notes, sp))), Ap.Apart(shown, List.append(&2, Gc.Spot, notes, sp)), Ap.are.app(shown, List.append(&2, Gc.Spot, notes, sp), Ap.places.are(y, m, shown, notes, ss, fine))) : S.Yes(S.Spots.are_apart(List.append(&2, Gc.Spot, notes, sp)))}
  ((n, Aa.are.left(notes, sp, r)), (taken(gone, notes2, id, g, b), only(ss, l, y, id, pick(notes, sp, id, snd(S.Yes(S.Spots.are_apart(sp)), Ap.Apart(notes, sp), Ap.are.app(notes, sp, r)), n))))

def clear(+y: Rt.Layout, +l: Nat, +rs: Re.Recs(), +gone: Re.Spots(), cs: S.Cells, cs2: S.Cells, +id: Nat, g: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), h: Re.Cells.step(y, l, rs, gone, cs, cs2)) -> Clear(y, l, gone, cs, id):
  match cs cs2 h:
    case S.Cells{+m, +shown, +notes, +ss} S.Cells{_, _, +notes2, _} Tuple{Tuple{f, _}, Tuple{_, Tuple{Tuple{Tuple{a, _}, Tuple{_, b}}, _}}}:
      clear.of(y, l, gone, m, shown, notes, ss, notes2, id, g, a, b, f)

# The halves that the turn writes
# -------------------------------

# this half is not in rs, or its new word is as G says
def Goods(rs: Re.Recs(), +id: Nat, +i: U32, -G: U32 -> Data) -> Data:
  match rs:
    case Nil{}:
      Unit
    case Con{Re.Rec{+k, +j, +x}, rest}:
      Gc.And(Gc.Alt(Gc.Alt(No(Nat.is_eq(id, k)), No(U32.is_eq(i, j))), G(x)), Goods(rest, id, i, G))

def Found(+w: Mm.Buffers, +id: Nat, +i: U32, -G: U32 -> Data) -> Data:
  Hp.Ex(U32, x => Gc.And(S.Note.is(w, id, i, x), G(x)))

def one.side(+x: Nat, +a: Nat, h: Gc.Alt(Gc.Le(1n+x, a), Gc.Le(1n+a, x))) -> No(Nat.is_le(a, x) && Nat.is_lt(x, Nat.add(a, 1n))):
  match h:
    case Inl{l}:
      Me2.and.l(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(a, 1n)), Me2.no.le(a, x, l))
    case Inr{l}:
      Me2.and.r(Nat.is_le(a, x), Nat.is_lt(x, Nat.add(a, 1n)), Me2.no.lt(x, Nat.add(a, 1n), (%K.add.comm(1n, a) : Gc.Le(_, x); l)))

def one.no(+j: U32, +a: Nat, +n: No(Nat.is_eq(U32.to_nat(j), a))) -> No(Zo.Zone.has(Zo.Zone{True{}, 1, a, 1n}, T.Touch{True{}, 1, j})):
  one.side(U32.to_nat(j), a, V.order(U32.to_nat(j), a, n))

def never(+x: Nat, h: Gc.Le(1n+x, x)) -> Empty:
  K.ff(Empty, Equal.trans(Bool, False{}, Nat.is_le(1n+x, x), True{}, Equal.sym(Bool, Nat.is_le(1n+x, x), False{}, Ew.never(x)), h))

def u32.same(+i: U32, +j: U32, h: {U32.to_nat(i) == U32.to_nat(j) : Nat}) -> {i == j : U32}:
  Equal.trans(U32, i, Gr.U(U32.to_nat(i)), j, Dv.U32.nat(i), (%Equal.sym(Nat, U32.to_nat(i), U32.to_nat(j), h) : {Gr.U(_) == j : U32}; Equal.sym(U32, j, Gr.U(U32.to_nat(j)), Dv.U32.nat(j))))

# a record that is before another one has its halves before those of the other one
def clash(+a: Nat, +b: Nat, +p: Nat, +q: Nat, +hp: Gc.Le(1n+p, 12n), +l: Gc.Le(Nat.add(6n, a), b), e: {Nat.add(Nat.double(a), p) == Nat.add(Nat.double(b), q) : Nat}) -> Empty:
  +x = Nat.add(Nat.double(a), p)
  never(x, (%Equal.sym(Nat, x, Nat.add(Nat.double(b), q), e) : Gc.Le(1n+x, _); K.le.trans(1n+x, Nat.double(b), Nat.add(Nat.double(b), q), Me2.left(a, 6n, b, p, hp, l), K.le.add(Nat.double(b), q))))

# two halves at one place are one half
def same.half(+id: Nat, +k: Nat, +i: U32, +j: U32, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +hj: Gc.Le(1n+U32.to_nat(j), 12n), +e: {Nat.add(Nat.double(id), U32.to_nat(i)) == Nat.add(Nat.double(k), U32.to_nat(j)) : Nat}, h: Ml.Two(id, k)) -> Gc.And({id == k : Nat}, {i == j : U32}):
  match h:
    case Inl{+f}:
      (f, u32.same(i, j, Ew.left(Nat.double(id), U32.to_nat(i), U32.to_nat(j), (%Equal.sym(Nat, id, k, f) : {Nat.add(Nat.double(id), U32.to_nat(i)) == Nat.add(Nat.double(_), U32.to_nat(j)) : Nat}; e))))
    case Inr{Inl{l}}:
      Empty.absurd(Gc.And({id == k : Nat}, {i == j : U32}), clash(id, k, U32.to_nat(i), U32.to_nat(j), hi, l, e))
    case Inr{Inr{l}}:
      Empty.absurd(Gc.And({id == k : Nat}, {i == j : U32}), clash(k, id, U32.to_nat(j), U32.to_nat(i), hj, l, Equal.sym(Nat, Nat.add(Nat.double(id), U32.to_nat(i)), Nat.add(Nat.double(k), U32.to_nat(j)), e)))

def eq.self(+a: Nat, +b: Nat, +e: {a == b : Nat}, n: No(Nat.is_eq(a, b))) -> Empty:
  K.ft(Empty, (%n : {True{} == _ : Bool}; %e : {True{} == Nat.is_eq(a, _) : Bool}; Equal.sym(Bool, Nat.is_eq(a, a), True{}, K.eq.refl(a))))

def u32.self(+a: U32, +b: U32, +e: {a == b : U32}, n: No(U32.is_eq(a, b))) -> Empty:
  K.ft(Empty, (%n : {True{} == _ : Bool}; %e : {True{} == U32.is_eq(a, _) : Bool}; Equal.sym(Bool, U32.is_eq(a, a), True{}, Q.eq.same(a))))

def good(+id: Nat, +k: Nat, +i: U32, +j: U32, -A: Data, e: Gc.And({id == k : Nat}, {i == j : U32}), g: Gc.Alt(Gc.Alt(No(Nat.is_eq(id, k)), No(U32.is_eq(i, j))), A)) -> A:
  match e g:
    case Tuple{+a, _} Inl{Inl{n}}:
      Empty.absurd(A, eq.self(id, k, a, n))
    case Tuple{_, +b} Inl{Inr{n}}:
      Empty.absurd(A, u32.self(i, j, b, n))
    case _ Inr{x}:
      x

def more(+a: Bool, +b: Bool, -F: Data, n: No(a), h: Gc.Alt(No(b), F)) -> Gc.Alt(No(a || b), F):
  match h:
    case Inl{m}:
      Inl{Me2.or.no(a, b, n, m)}
    case Inr{f}:
      Inr{f}

def find.one(q: Bool, +zs: Zo.Zones(), +w: Mm.Buffers, +id: Nat, +i: U32, +k: Nat, +j: U32, +x: U32, -G: U32 -> Data, e: {Nat.is_eq(U32.to_nat(U32.add(Ls.At(id), i)), U32.to_nat(U32.add(Ls.At(k), j))) == q : Bool}, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +hj: Gc.Le(1n+U32.to_nat(j), 12n), +fi: Fits(id), +fk: Fits(k), t: Ml.Two(id, k),
  n: S.Note.is(w, k, j, x), g: Gc.Alt(Gc.Alt(No(Nat.is_eq(id, k)), No(U32.is_eq(i, j))), G(x)), h: Gc.Alt(No(Zo.Zones.have(zs, T.Touch{True{}, 1, U32.add(Ls.At(id), i)})), Found(w, id, i, G))) ->
    Gc.Alt(No(Zo.Zones.have(Con{Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(k), j)), 1n}, zs}, T.Touch{True{}, 1, U32.add(Ls.At(id), i)})), Found(w, id, i, G)):
  match q:
    case False{}:
      more(Zo.Zone.has(Zo.Zone{True{}, 1, U32.to_nat(U32.add(Ls.At(k), j)), 1n}, T.Touch{True{}, 1, U32.add(Ls.At(id), i)}), Zo.Zones.have(zs, T.Touch{True{}, 1, U32.add(Ls.At(id), i)}), Found(w, id, i, G), one.no(U32.add(Ls.At(id), i), U32.to_nat(U32.add(Ls.At(k), j)), e), h)
    case True{}:
      +a = U32.add(Ls.At(id), i)
      +b = U32.add(Ls.At(k), j)
      +ab = K.eq.nat(U32.to_nat(a), U32.to_nat(b), e)
      +nn = {Equal.trans(Nat, Nat.add(Nat.double(id), U32.to_nat(i)), U32.to_nat(a), Nat.add(Nat.double(k), U32.to_nat(j)), Equal.sym(Nat, U32.to_nat(a), Nat.add(Nat.double(id), U32.to_nat(i)), number(id, i, hi, fi)), Equal.trans(Nat, U32.to_nat(a), U32.to_nat(b), Nat.add(Nat.double(k), U32.to_nat(j)), ab, number(k, j, hj, fk))) :
        {Nat.add(Nat.double(id), U32.to_nat(i)) == Nat.add(Nat.double(k), U32.to_nat(j)) : Nat}}
      Inr{(x, ((%Equal.sym(U32, a, b, u32.same(a, b, ab)) : {Me.Read(w, 1, _) == Some{x} : Maybe<&2, U32>}; n), good(id, k, i, j, G(x), same.half(id, k, i, j, hi, hj, nn, t), g)))}

def find(rs: Re.Recs(), +y: Rt.Layout, +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, -G: U32 -> Data, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +rl: N.Cells.real(y, u, cs), +hn: Gc.Spots.has(N.Cells.notes(cs), id, 6n), +ap: S.Yes(S.Spots.are_apart(N.Cells.notes(cs))), n: Re.Recs.now(rs, cs, u, w), g: Goods(rs, id, i, G)) ->
  Gc.Alt(No(Zo.Zones.have(Re.Rec.zones(rs), T.Touch{True{}, 1, U32.add(Ls.At(id), i)})), Found(w, id, i, G)):
  match rs n g:
    case Nil{} _ _:
      Inl{{==}}
    case Con{Re.Rec{+k, +j, +x}, +rest} Tuple{Tuple{+hk, +hj}, Tuple{Tuple{_, m}, n}} Tuple{a, g}:
      find.one(Nat.is_eq(U32.to_nat(U32.add(Ls.At(id), i)), U32.to_nat(U32.add(Ls.At(k), j))), Re.Rec.zones(rest), w, id, i, k, j, x, G, {==}, hi, hj, fits(y, u, cs, id, rl, hn), fits(y, u, cs, k, rl, hk), Ml.two(N.Cells.notes(cs), id, k, ap, hn, hk), m, a, find(rest, y, cs, u, w, id, i, G, hi, rl, hn, ap, n, g))

# One half
# --------

def arrays.one(l: Nat) -> V.Free(Sa.Arrays(l), 1):
  match l:
    case 0n:
      ({==}, Unit{})
    case 1n+_:
      Unit{}

def Half(+u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, -G: U32 -> Data) -> Data:
  Gc.Alt({Me.Read(w, 1, U32.add(Ls.At(id), i)) == Me.Read(u, 1, U32.add(Ls.At(id), i)) : Maybe<&2, U32>}, Found(w, id, i, G))

def half.of(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, -G: U32 -> Data, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +f: Fits(id), +a1: Hp.Spots.apart(gone, id, 6n), +a2: Hp.Spots.apart(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), id, 6n), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w),
  h: Gc.Alt(No(Zo.Zones.have(Re.Rec.zones(rs), T.Touch{True{}, 1, U32.add(Ls.At(id), i)})), Found(w, id, i, G))) -> Half(u, w, id, i, G):
  match h:
    case Inr{x}:
      Inr{x}
    case Inl{n}:
      +two = N.Prog.two(g)
      +a = Nat.mul(l, Sl.Slice.size(two))
      +j = U32.add(Ls.At(id), i)
      +t = {T.Touch{True{}, 1, j} : T.Touch}
      +e = number(id, i, hi, f)
      +z0 = Sa.Spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)))
      +z1 = List.append(&2, Zo.Zone, Sa.Spots(gone), z0)
      +z2 = List.append(&2, Zo.Zone, Sa.Arrays(l), z1)
      +z3 = List.append(&2, Zo.Zone, Re.Rec.zones(rs), z2)
      Inl{V.same.read(u, w, 1, j, Pl.keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w, 1, j,
        Ss.have.app(Sa.Control(a, two), List.append(&2, Zo.Zone, Re.Link.zones(ls, a, two), z3), t, V.free.none(Sa.Control(a, two), 1, j, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, ({==}, Unit{}))))))))),
          Ss.have.app(Re.Link.zones(ls, a, two), z3, t, V.free.none(Re.Link.zones(ls, a, two), 1, j, V.free.links(ls, a, two, 1, {==})),
            Ss.have.app(Re.Rec.zones(rs), z2, t, n, Ss.have.app(Sa.Arrays(l), z1, t, V.free.none(Sa.Arrays(l), 1, j, arrays.one(l)),
              Ss.have.app(Sa.Spots(gone), z0, t, Me2.free.spots(gone, id, 6n, U32.to_nat(i), j, e, hi, a1), Me2.free.spots(Re.Own.spans(N.Cells.lanes(cs), l, N.Prog.layout(g)), id, 6n, U32.to_nat(i), j, e, hi, a2)))))), k))}

def half.clear(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, -G: U32 -> Data, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +k: Sa.Keeps(Re.Zones(g, l, cs, rs, ls, gone), u, w), +rl: N.Cells.real(N.Prog.layout(g), u, cs), n: Re.Recs.now(rs, cs, u, w), gs: Goods(rs, id, i, G), c: Clear(N.Prog.layout(g), l, gone, cs, id)) -> Half(u, w, id, i, G):
  match c:
    case Tuple{Tuple{+hn, +ap}, Tuple{+a1, +a2}}:
      half.of(g, l, rs, ls, gone, cs, u, w, id, i, G, hi, fits(N.Prog.layout(g), u, cs, id, rl, hn), a1, a2, k, find(rs, N.Prog.layout(g), cs, u, w, id, i, G, hi, rl, hn, ap, n, gs))

# LEMMA
def half(+g: N.Prog, +l: Nat, +rs: Re.Recs(), +ls: List<&2, U32>, +gone: Re.Spots(), +cs: S.Cells, +cs2: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, -G: U32 -> Data, +hi: Gc.Le(1n+U32.to_nat(i), 12n), +rl: N.Cells.real(N.Prog.layout(g), u, cs), +hn: Gc.Spots.has(N.Cells.notes(cs2), id, 6n), gs: Goods(rs, id, i, G), st: Re.Step(g, l, rs, ls, gone, cs, cs2, u, w)) -> Half(u, w, id, i, G):
  match st:
    case Tuple{_, Tuple{k, Tuple{c, Tuple{Tuple{_, n}, _}}}}:
      half.clear(g, l, rs, ls, gone, cs, u, w, id, i, G, hi, k, rl, n, gs, clear(N.Prog.layout(g), l, rs, gone, cs, cs2, id, hn, c))
