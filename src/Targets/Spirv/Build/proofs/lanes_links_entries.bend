import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Compiler/Flow/impl.bend as Fl
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/decide_text.bend as D
import ../../Machine/proofs/find.bend as Fi
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_main.bend as M
import ./lanes_noted_left.bend as Nd
import ./lanes_takes_on.bend as Tk

# What the lane reads of the records of its entries
# =================================================
#
# At the start of its decision a lane asks each entry below the word 44 whether its result is there (Told of ../../Machine/proofs/decide_text.bend). N.Entries.noted of ./lanes_now.bend says that each of them has no record, or one that is a
# note: so the words are there. v: what the lane sees. c: how many entries there are.

def Named(+v: Mm.Buffers, +two: Nat, +i: Nat) -> U32:
  Tk.Val(v, two, Gr.U(Nat.add(64n, Nat.double(i))))

def Phased(+v: Mm.Buffers, +two: Nat, +i: Nat) -> U32:
  Tk.Val(v, two, Gr.U(Nat.add(65n, Nat.double(i))))

# what the state says of one entry
def Clause(+v: Mm.Buffers, +two: Nat, +notes: List<&2, Gc.Spot>, +i: Nat) -> Data:
  Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), 0), Gc.Alt(S.Link.is(v, two, Gr.U(Nat.add(65n, Nat.double(i))), 3),
    Hp.Ex(Nat, id => Gc.And(S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id)), Gc.Spots.has(notes, id, S.Record.words())))))

def nth(k: Nat, +s: Nat, j: Nat, +v: Mm.Buffers, +two: Nat, +notes: List<&2, Gc.Spot>, h: N.Entries.noted(k, s, v, two, notes), l: {Nat.is_lt(j, k) == True{} : Bool}) -> Clause(v, two, notes, Nat.add(s, j)):
  match k j h l:
    case 0n +j _ l:
      K.lt.zero(Clause(v, two, notes, Nat.add(s, j)), j, l)
    case 1n+(+k) 0n Tuple{a, _} _:
      %Equal.sym(Nat, Nat.add(s, 0n), s, K.add.zero(s)) : Clause(v, two, notes, _)
      a
    case 1n+(+k) 1n+(+j) Tuple{_, b} l:
      %Equal.sym(Nat, Nat.add(s, 1n+j), 1n+Nat.add(s, j), K.add.succ(s, j)) : Clause(v, two, notes, _)
      nth(k, 1n+s, j, v, two, notes, b, l)

# an entry
# --------

def Told(+v: Mm.Buffers, +two: Nat, +bs: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat) -> Data:
  Hp.Ex(U32, x => D.Told(bs, b, fc, i, Named(v, two, i), Phased(v, two, i), x))

# nobody asks it
def no(+v: Mm.Buffers, +two: Nat, +bs: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, h: {D.Taken(U32.from_nat(i), fc, Named(v, two, i), Phased(v, two, i)) == False{} : Bool}) -> Told(v, two, bs, b, fc, i):
  (0, Inl{h})

def value(+v: Mm.Buffers, +two: Nat, +i: U32, +x: U32, h: S.Link.is(v, two, i, x)) -> {Tk.Val(v, two, i) == x : U32}:
  Equal.cong(Maybe<&2, U32>, U32, m => Maybe.default(&2, U32, m, 0), S.Link(v, two, i), Some{x}, h)

def and.zero(a: Bool, +p: Bool) -> {a && (False{} && p) == False{} : Bool}:
  K.and.f(a)

def and.three(a: Bool, +r: Bool) -> {a && (r && False{}) == False{} : Bool}:
  %Equal.sym(Bool, r && False{}, False{}, K.and.f(r)) : {a && _ == False{} : Bool}
  K.and.f(a)

def bank(b: Bool) -> {Gr.U(Nat.add(2n, Bool.pick(Nat, b, 1n, 0n))) == U32.add(2, Me.Bit(b)) : U32}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def within.bank(b: Bool) -> Li.Le(1n+Nat.add(2n, Bool.pick(Nat, b, 1n, 0n)), 12n):
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def there(+v: Mm.Buffers, +two: Nat, +bs: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +id: Nat, +e: {Named(v, two, i) == S.Bytes(id) : U32}, +r: {O.Right(S.Bytes(id), 2n) == Ls.At(id) : U32}, h: Nd.Has.word(bs, id, Nat.add(2n, Bool.pick(Nat, b, 1n, 0n)))) -> Told(v, two, bs, b, fc, i):
  (+x, +a) = h
  (x, Inr{(%Equal.sym(U32, Named(v, two, i), S.Bytes(id), e) : {Me.Read(bs, 1, U32.add(O.Right(_, 2n), U32.add(2, Me.Bit(b)))) == Some{x} : Maybe<&2, U32>}; %Equal.sym(U32, O.Right(S.Bytes(id), 2n), Ls.At(id), r) : {Me.Read(bs, 1, U32.add(_, U32.add(2, Me.Bit(b)))) == Some{x} : Maybe<&2, U32>};
    %bank(b) : {Me.Read(bs, 1, U32.add(Ls.At(id), _)) == Some{x} : Maybe<&2, U32>}; a)})

def kind(+y: Rt.Layout, +cs: S.Cells, +v: Mm.Buffers, +two: Nat, +bs: Mm.Buffers, +b: Bool, +fc: U32, +i: Nat, +h: N.Cells.real(y, bs, cs), +w: M.Whole(bs, 1), k: Clause(v, two, N.Cells.notes(cs), i)) -> Told(v, two, bs, b, fc, i):
  match k:
    case Inl{+a}:
      no(v, two, bs, b, fc, i, (%Equal.sym(U32, Named(v, two, i), 0, value(v, two, Gr.U(Nat.add(64n, Nat.double(i))), 0, a)) : {U32.is_lt(U32.from_nat(i), fc) && (U32.is_ne(_, 0) && U32.is_ne(Phased(v, two, i), 3)) == False{} : Bool}; and.zero(U32.is_lt(U32.from_nat(i), fc), U32.is_ne(Phased(v, two, i), 3))))
    case Inr{Inl{+a}}:
      no(v, two, bs, b, fc, i, (%Equal.sym(U32, Phased(v, two, i), 3, value(v, two, Gr.U(Nat.add(65n, Nat.double(i))), 3, a)) : {U32.is_lt(U32.from_nat(i), fc) && (U32.is_ne(Named(v, two, i), 0) && U32.is_ne(_, 3)) == False{} : Bool}; and.three(U32.is_lt(U32.from_nat(i), fc), U32.is_ne(Named(v, two, i), 0))))
    case Inr{Inr{Tuple{+id, Tuple{+a, +s}}}}:
      there(v, two, bs, b, fc, i, id, value(v, two, Gr.U(Nat.add(64n, Nat.double(i))), S.Bytes(id), a), Nd.record(y, cs, bs, id, 6n, h, w, s, {==}), Nd.read(y, cs, bs, id, 6n, Nat.add(2n, Bool.pick(Nat, b, 1n, 0n)), h, w, s, within.bank(b)))

def by(q: Bool, +y: Rt.Layout, +cs: S.Cells, +v: Mm.Buffers, +two: Nat, +bs: Mm.Buffers, +b: Bool, +c: Nat, +i: Nat, +h: N.Cells.real(y, bs, cs), +w: M.Whole(bs, 1), +e: N.Entries.noted(c, 0n, v, two, N.Cells.notes(cs)), +sc: Se.Small(c), +si: Se.Small(i), +l: {Nat.is_lt(i, c) == q : Bool}) -> Told(v, two, bs, b, Gr.U(c), i):
  match q:
    case True{}:
      kind(y, cs, v, two, bs, b, Gr.U(c), i, h, w, nth(c, 0n, i, v, two, N.Cells.notes(cs), e, l))
    case False{}:
      no(v, two, bs, b, Gr.U(c), i, (%Equal.sym(Bool, U32.is_lt(U32.from_nat(i), Gr.U(c)), False{}, (%Equal.sym(U32, U32.from_nat(i), Gr.U(i), Nu.u32.from(i)) : {U32.is_lt(_, Gr.U(c)) == False{} : Bool}; Equal.trans(Bool, U32.is_lt(Gr.U(i), Gr.U(c)), Nat.is_lt(i, c), False{}, Fi.lt.small(i, c, si, sc), l))) :
        {_ && (U32.is_ne(Named(v, two, i), 0) && U32.is_ne(Phased(v, two, i), 3)) == False{} : Bool}; {==}))

# LEMMA. For each entry i, also one that is not there
def told(+y: Rt.Layout, +cs: S.Cells, +v: Mm.Buffers, +two: Nat, +bs: Mm.Buffers, +b: Bool, +c: Nat, +i: Nat, +h: N.Cells.real(y, bs, cs), +w: M.Whole(bs, 1), +e: N.Entries.noted(c, 0n, v, two, N.Cells.notes(cs)), +sc: Se.Small(c), +si: Se.Small(i)) -> Told(v, two, bs, b, Gr.U(c), i):
  by(Nat.is_lt(i, c), y, cs, v, two, bs, b, c, i, h, w, e, sc, si, {==})

# A task that is there
# --------------------

def two.on(+n: Nat) -> {U32.add(Gr.U(n), 2) == Gr.U(2n+n) : U32}:
  %K.add.comm(n, 2n) : {U32.add(Gr.U(n), 2) == Gr.U(_) : U32}
  Gr.add.nat(n, 2n)

def spot.of(cs: S.Cells, +id: Nat, +f: Fl.Frame, +fs: S.Frames(), h: S.Record.at(cs, id, f, fs)) -> Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()):
  match cs h:
    case S.Cells{+m, +shown, +notes, _} Tuple{a, _}:
      a

# the offers es from the entry s on, and c entries behind them
def offers(es: List<&2, S.Entry>, +s: Nat, +c: Nat, +v: Mm.Buffers, +two: Nat, +cs: S.Cells, h: S.Offers.at(es, v, two, Gr.U(Nat.add(64n, Nat.double(s)))), r: S.Records.at(es, cs), more: N.Entries.noted(c, Nat.add(List.length(&2, S.Entry, es), s), v, two, N.Cells.notes(cs))) ->
    N.Entries.noted(Nat.add(List.length(&2, S.Entry, es), c), s, v, two, N.Cells.notes(cs)):
  match es h r:
    case Nil{} _ _:
      more
    case Con{S.Entry.closed{+f, +fs}, +rest} Tuple{Tuple{+a, _}, g} r:
      (Inl{a}, offers(rest, 1n+s, c, v, two, cs, (%two.on(Nat.add(64n, Nat.double(s))) : S.Offers.at(rest, v, two, _); g), r, (%Equal.sym(Nat, Nat.add(List.length(&2, S.Entry, rest), 1n+s), 1n+Nat.add(List.length(&2, S.Entry, rest), s), K.add.succ(List.length(&2, S.Entry, rest), s)) : N.Entries.noted(c, _, v, two, N.Cells.notes(cs)); more)))
    case Con{S.Entry{+id, +o, +p, +fs}, +rest} Tuple{Tuple{+a, _}, g} Tuple{+q, r}:
      (Inr{Inr{(id, (a, spot.of(cs, id, S.Offer.frame(o), fs, q)))}}, offers(rest, 1n+s, c, v, two, cs, (%two.on(Nat.add(64n, Nat.double(s))) : S.Offers.at(rest, v, two, _); g), r, (%Equal.sym(Nat, Nat.add(List.length(&2, S.Entry, rest), 1n+s), 1n+Nat.add(List.length(&2, S.Entry, rest), s), K.add.succ(List.length(&2, S.Entry, rest), s)) : N.Entries.noted(c, _, v, two, N.Cells.notes(cs)); more)))

# how many entries a lane has that waits for the offer id
def Count(+es: List<&2, S.Entry>) -> Nat:
  2n+List.length(&2, S.Entry, es)

# LEMMA. The entries of a lane that works for an offer and waits: its own work, its offers, and the one that it waits for
def waits(+v: Mm.Buffers, +two: Nat, +w: S.Own, +es: List<&2, S.Entry>, +id: Nat, +cs: S.Cells, +sp: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), +r: S.Records.at(es, cs), h: N.Waits.at(v, two, Some{w}, es, id)) -> N.Entries.noted(Count(es), 0n, v, two, N.Cells.notes(cs)):
  match w h:
    case S.Own{+own, +o, +fs} Tuple{_, Tuple{Tuple{_, Tuple{+a3, _}}, Tuple{+of, Tuple{+la, _}}}}:
      +n = List.length(&2, S.Entry, es)
      (Inr{Inl{a3}}, (%K.add.comm(n, 1n) : N.Entries.noted(_, 1n, v, two, N.Cells.notes(cs)); offers(es, 1n, 1n, v, two, cs, of, r, (Inr{Inr{(id, ((%K.add.comm(1n, n) : S.Link.is(v, two, Gr.U(Nat.add(64n, Nat.double(_))), S.Bytes(id)); la), sp))}}, Unit{}))))
