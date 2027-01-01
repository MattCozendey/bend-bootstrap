# The words of the records that a lane writes when it quits
# =========================================================
#
# It marks each record that it offered (the word 9 or 10, which the state never reads) and closes its own with 3 (the word 2 or 3). Rest.law of ./lanes_rest_all.bend takes them as Recs: what they were, what they are, and that no other
# task minds: another lane may only wait for this work, and it never saw a 2 there.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../../../Compiler/Select/proofs/sim_spec.bend as Ss
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_holds.bend as H
import ./lanes_apart.bend as Ap
import ./lanes_main.bend as M
import ./lanes_jumps.bend as J
import ./lanes_make_numbers.bend as Mn
import ./lanes_noted_left.bend as Nl
import ./lanes_all.bend as Al
import ./lanes_all_lists.bend as Ls2
import ./lanes_quits_bare.bend as Qe
import ./lanes_rest.bend as Re
import ./lanes_rest_all.bend as Ra
import ./lanes_rest_records.bend as Rr
import ./lanes_given_up.bend as Gu
import ./lanes_fewer.bend as Fw
import ./lanes_fewer_task.bend as Ft
import ./lanes_quits_notes.bend as Qn

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Nats() -> Data:
  List<&2, Nat>

def Es() -> Data:
  List<&2, S.Entry>

def Val(+w: Mm.Buffers, +id: Nat, +i: U32) -> U32:
  Maybe.default(&2, U32, Me.Read(w, 1, U32.add(Ls.At(id), i)), 0)

def Marks(es: Es(), +b: U32, +w: Mm.Buffers) -> Re.Recs():
  match es:
    case Nil{}:
      Nil{}
    case Con{S.Entry.closed{_, _}, rest}:
      Marks(rest, b, w)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Con{Re.Rec{id, U32.add(9, J.Other(b)), Val(w, id, U32.add(9, J.Other(b)))}, Marks(rest, b, w)}

# w: the buffers behind the turn
def Recs(+id: Nat, +es: Es(), +b: U32, +w: Mm.Buffers) -> Re.Recs():
  Con{Re.Rec{id, U32.add(2, J.Other(b)), 3}, Marks(es, b, w)}

# What the words were and are
# ---------------------------

def val(+w: Mm.Buffers, +id: Nat, +i: U32, h: Hp.Ex(U32, y => S.Note.is(w, id, i, y))) -> S.Note.is(w, id, i, Val(w, id, i)):
  match h:
    case (+y, +e):
      %Equal.sym(Maybe<&2, U32>, Me.Read(w, 1, U32.add(Ls.At(id), i)), Some{y}, e) : {_ == Some{Maybe.default(&2, U32, _, 0)} : Maybe<&2, U32>}
      {==}

def word(+v: Mm.Buffers, +id: Nat, +i: Nat, +q: Nat, +z: Nl.Sized(v, q), +le: Gc.Le(Nat.add(6n, id), Mn.W(q)), +hi: Gc.Le(1n+i, 12n)) -> Hp.Ex(U32, y => S.Note.is(v, id, Gr.U(i), y)):
  Nl.word(v, id, i, Rf.read.in(v, 1, U32.add(Ls.At(id), Gr.U(i)), Nl.there(v, id, 6n, i, q, le, hi, z)))

def Were(+notes: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +x: U32) -> Data:
  Gc.And(Gc.And(Gc.Spots.has(notes, id, S.Record.words()), Gc.Le(1n+U32.to_nat(i), Nat.double(S.Record.words()))), Gc.And(Hp.Ex(U32, y => S.Note.is(u, id, i, y)), S.Note.is(w, id, i, x)))

def mark(+notes: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +b: U32, +q: Nat, +zu: Nl.Sized(u, q), +zw: Nl.Sized(w, q), +le: Gc.Le(Nat.add(6n, id), Mn.W(q)), +sp: Gc.Spots.has(notes, id, S.Record.words()), h: Qn.Bank(b)) -> Were(notes, u, w, id, U32.add(9, J.Other(b)), Val(w, id, U32.add(9, J.Other(b)))):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : Were(notes, u, w, id, U32.add(9, J.Other(_)), Val(w, id, U32.add(9, J.Other(_))))
      ((sp, {==}), (word(u, id, 10n, q, zu, le, {==}), val(w, id, 10, word(w, id, 10n, q, zw, le, {==}))))
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : Were(notes, u, w, id, U32.add(9, J.Other(_)), Val(w, id, U32.add(9, J.Other(_))))
      ((sp, {==}), (word(u, id, 9n, q, zu, le, {==}), val(w, id, 9, word(w, id, 9n, q, zw, le, {==}))))

def mine(+notes: H.Spots(), +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +b: U32, +q: Nat, +zu: Nl.Sized(u, q), +le: Gc.Le(Nat.add(6n, id), Mn.W(q)), +sp: Gc.Spots.has(notes, id, S.Record.words()), +n: S.Note.is(w, id, U32.add(2, J.Other(b)), 3), h: Qn.Bank(b)) -> Were(notes, u, w, id, U32.add(2, J.Other(b)), 3):
  match h:
    case Inl{+e}:
      +n1 = {(%e : S.Note.is(w, id, U32.add(2, J.Other(_)), 3); n) : S.Note.is(w, id, 3, 3)}
      %Equal.sym(U32, b, 0, e) : Were(notes, u, w, id, U32.add(2, J.Other(_)), 3)
      ((sp, {==}), (word(u, id, 3n, q, zu, le, {==}), n1))
    case Inr{+e}:
      +n1 = {(%e : S.Note.is(w, id, U32.add(2, J.Other(_)), 3); n) : S.Note.is(w, id, 2, 3)}
      %Equal.sym(U32, b, 1, e) : Were(notes, u, w, id, U32.add(2, J.Other(_)), 3)
      ((sp, {==}), (word(u, id, 2n, q, zu, le, {==}), n1))

def were(+cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +i: U32, +x: U32, +rs: Re.Recs(), h: Were(N.Cells.notes(cs), u, w, id, i, x), t: Re.Recs.now(rs, cs, u, w)) -> Re.Recs.now(Con{Re.Rec{id, i, x}, rs}, cs, u, w):
  match h:
    case Tuple{a, b}:
      (a, (b, t))

def marks(es: Es(), +cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +b: U32, +q: Nat, +zu: Nl.Sized(u, q), +zw: Nl.Sized(w, q), +wi: Ap.Within(N.Cells.notes(cs), 0n, Mn.W(q)), +h: Qn.Bank(b), n: N.Noted(S.Entries.ids(es), N.Cells.notes(cs))) -> Re.Recs.now(Marks(es, b, w), cs, u, w):
  match es n:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} n:
      marks(rest, cs, u, w, b, q, zu, zw, wi, h, n)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{+a, n}:
      were(cs, u, w, id, U32.add(9, J.Other(b)), Val(w, id, U32.add(9, J.Other(b))), Marks(rest, b, w), mark(N.Cells.notes(cs), u, w, id, b, q, zu, zw, Nl.one(N.Cells.notes(cs), id, 6n, 0n, Mn.W(q), a, wi), a, h), marks(rest, cs, u, w, b, q, zu, zw, wi, h, n))

def now.of(+y: Rt.Layout, +m: H.Mem(), +shown: H.Spots(), +notes: H.Spots(), +ss: List<&2, S.Lane>, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +es: Es(), +b: U32, +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, +re: N.Cells.real(y, u, S.Cells{m, shown, notes, ss}), +h: Qn.Bank(b), +a: Gc.Spots.has(notes, id, S.Record.words()), +n: N.Noted(S.Entries.ids(es), notes), +mn: S.Note.is(w, id, U32.add(2, J.Other(b)), 3),
  p: Hp.Ex(Nat, q => Nl.Sized(u, q))) -> Re.Recs.now(Recs(id, es, b, w), S.Cells{m, shown, notes, ss}, u, w):
  match p:
    case Tuple{+q, Tuple{+e, +lt}}:
      +zu = {(e, lt) : Nl.Sized(u, q)}
      +zw = {(Equal.trans(Maybe<&2, U32>, W.Size(w, 1), W.Size(u, 1), Some{U32.mul(U32.from_nat(q), 16384)}, sz, e), lt) : Nl.Sized(w, q)}
      +wi = Nl.ends(y, m, shown, notes, ss, u, q, zu, re)
      +cs = {S.Cells{m, shown, notes, ss} : S.Cells}
      were(cs, u, w, id, U32.add(2, J.Other(b)), 3, Marks(es, b, w), mine(notes, u, w, id, b, q, zu, Nl.one(notes, id, 6n, 0n, Mn.W(q), a, wi), a, mn, h), marks(es, cs, u, w, b, q, zu, zw, wi, h, n))

# LEMMA
def now(+y: Rt.Layout, cs: S.Cells, +u: Mm.Buffers, +w: Mm.Buffers, +id: Nat, +es: Es(), +b: U32, +sz: {W.Size(w, 1) == W.Size(u, 1) : Maybe<&2, U32>}, re: N.Cells.real(y, u, cs), +wh: M.Whole(u, 1), +h: Qn.Bank(b), a: Gc.Spots.has(N.Cells.notes(cs), id, S.Record.words()), n: N.Noted(S.Entries.ids(es), N.Cells.notes(cs)), +mn: S.Note.is(w, id, U32.add(2, J.Other(b)), 3)) -> Re.Recs.now(Recs(id, es, b, w), cs, u, w):
  match cs re a n:
    case S.Cells{+m, +shown, +notes, +ss} re a n:
      now.of(y, m, shown, notes, ss, u, w, id, es, b, sz, re, h, a, n, mn, Nl.pages(u, wh))

# Nobody minds the marks
# ----------------------

def unread(+b: U32, h: Qn.Bank(b)) -> Re.Half.unread(U32.add(9, J.Other(b))):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : Re.Half.unread(U32.add(9, J.Other(_)))
      Inr{{==}}
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : Re.Half.unread(U32.add(9, J.Other(_)))
      Inl{{==}}

# a word that is none of the six from 2 to 7
def Far(+i: U32) -> Data:
  Gc.And(Gc.And({U32.is_eq(i, 2) == False{} : Bool}, {U32.is_eq(i, 3) == False{} : Bool}), Gc.And(Gc.And({U32.is_eq(i, 4) == False{} : Bool}, {U32.is_eq(i, 5) == False{} : Bool}), Gc.And({U32.is_eq(i, 6) == False{} : Bool}, {U32.is_eq(i, 7) == False{} : Bool})))

def far(+b: U32, h: Qn.Bank(b)) -> Far(U32.add(9, J.Other(b))):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : Far(U32.add(9, J.Other(_)))
      (({==}, {==}), (({==}, {==}), ({==}, {==})))
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : Far(U32.add(9, J.Other(_)))
      (({==}, {==}), (({==}, {==}), ({==}, {==})))

def not.low(+b: U32, h: Qn.Bank(b)) -> Gc.And({U32.is_eq(U32.add(9, J.Other(b)), 2) == False{} : Bool}, {U32.is_eq(U32.add(9, J.Other(b)), 3) == False{} : Bool}):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : Gc.And({U32.is_eq(U32.add(9, J.Other(_)), 2) == False{} : Bool}, {U32.is_eq(U32.add(9, J.Other(_)), 3) == False{} : Bool})
      ({==}, {==})
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : Gc.And({U32.is_eq(U32.add(9, J.Other(_)), 2) == False{} : Bool}, {U32.is_eq(U32.add(9, J.Other(_)), 3) == False{} : Bool})
      ({==}, {==})

def harmless(es: Es(), +b: U32, +w: Mm.Buffers, +ids: Nats(), +u: Mm.Buffers, +h: Qn.Bank(b)) -> Re.Recs.harmless(Marks(es, b, w), ids, u):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest}:
      harmless(rest, b, w, ids, u, h)
    case Con{S.Entry{_, _, _, _}, +rest}:
      (Inr{Inl{unread(b, h)}}, harmless(rest, b, w, ids, u, h))

def known(es: Es(), +b: U32, +w: Mm.Buffers, +ids: Nats(), +h: Qn.Bank(b)) -> Re.Recs.known(Marks(es, b, w), ids):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest}:
      known(rest, b, w, ids, h)
    case Con{S.Entry{_, _, _, _}, +rest}:
      (Inr{unread(b, h)}, known(rest, b, w, ids, h))


def Three(+rs: Re.Recs(), +as: Nats(), +bs: Nats(), +cs: Nats()) -> Data:
  Gc.And(Rr.Values(rs, as), Gc.And(Rr.Quiets(rs, bs), Rr.Zeros(rs, cs)))

def three.con(+id: Nat, +i: U32, +x: U32, +rs: Re.Recs(), +as: Nats(), +bs: Nats(), +cs: Nats(), +nb: {S.Nats.has(bs, id) == False{} : Bool}, f: Far(i), h: Three(rs, as, bs, cs)) -> Three(Con{Re.Rec{id, i, x}, rs}, as, bs, cs):
  match f h:
    case Tuple{+f2, Tuple{f4, f6}} Tuple{a, Tuple{b, c}}:
      ((Inr{(f4, Inl{f2})}, a), ((Inl{nb}, b), (Inr{Inl{f6}}, c)))

def three(es: Es(), +b: U32, +w: Mm.Buffers, +as: Nats(), +bs: Nats(), +cs: Nats(), +h: Qn.Bank(b), nn: Qe.Nones(es, bs)) -> Three(Marks(es, b, w), as, bs, cs):
  match es nn:
    case Nil{} _:
      (Unit{}, (Unit{}, Unit{}))
    case Con{S.Entry.closed{_, _}, +rest} nn:
      three(rest, b, w, as, bs, cs, h, nn)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{+nb, nn}:
      three.con(id, U32.add(9, J.Other(b)), Val(w, id, U32.add(9, J.Other(b))), Marks(rest, b, w), as, bs, cs, nb, far(b, h), three(rest, b, w, as, bs, cs, h, nn))

# Nobody minds that the own record is closed
# ------------------------------------------

# the word 2 or 3
def Two(+i: U32) -> Data:
  Gc.And(Gc.Alt({i == 2 : U32}, {i == 3 : U32}), Gc.And({U32.is_eq(i, 6) == False{} : Bool}, {U32.is_eq(i, 7) == False{} : Bool}))

def two(+b: U32, h: Qn.Bank(b)) -> Two(U32.add(2, J.Other(b))):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : Two(U32.add(2, J.Other(_)))
      (Inr{{==}}, ({==}, {==}))
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : Two(U32.add(2, J.Other(_)))
      (Inl{{==}}, ({==}, {==}))

# not the word 9 or 10
def Ten(+i: U32) -> Data:
  Gc.And({U32.is_eq(i, 9) == False{} : Bool}, {U32.is_eq(i, 10) == False{} : Bool})

def ten(+b: U32, h: Qn.Bank(b)) -> Ten(U32.add(2, J.Other(b))):
  match h:
    case Inl{e}:
      %Equal.sym(U32, b, 0, e) : Ten(U32.add(2, J.Other(_)))
      ({==}, {==})
    case Inr{e}:
      %Equal.sym(U32, b, 1, e) : Ten(U32.add(2, J.Other(_)))
      ({==}, {==})

def three.own(+id: Nat, +i: U32, +rs: Re.Recs(), +as: Nats(), +bs: Nats(), +cs: Nats(), +n: {S.Nats.has(as, id) == False{} : Bool}, +te: Ten(i), f: Two(i), h: Three(rs, as, bs, cs)) -> Three(Con{Re.Rec{id, i, 3}, rs}, as, bs, cs):
  match f h:
    case Tuple{_, f6} Tuple{a, Tuple{b, c}}:
      ((Inl{n}, a), ((Inr{Inr{Inr{({==}, te)}}}, b), (Inr{Inl{f6}}, c)))

# no half 2 or 3 but the own one, and that one the lane has said to all: fo
def freshes(es: Es(), +b: U32, +x: Mm.Buffers, +ids: Nats(), +t: N.Turn, +o: Nat, +owns: Nats(), +w: Mm.Buffers, +h: Qn.Bank(b)) -> Rr.Freshes(Marks(es, b, x), ids, t, o, owns, w):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest}:
      freshes(rest, b, x, ids, t, o, owns, w, h)
    case Con{S.Entry{_, _, _, _}, +rest}:
      (Inr{Inl{not.low(b, h)}}, freshes(rest, b, x, ids, t, o, owns, w, h))

def marked(+id: Nat, +i: U32, +es: Es(), +b: U32, +x: Mm.Buffers, +as: Nats(), +bs: Nats(), +cs: Nats(), +t: N.Turn, +o: Nat, +owns: Nats(), +w: Mm.Buffers, +h: Qn.Bank(b), fo: N.Fresh.one(t, o, owns, w, id), z: Three(Con{Re.Rec{id, i, 3}, Marks(es, b, x)}, as, bs, cs)) ->
  Gc.And(Rr.Values(Con{Re.Rec{id, i, 3}, Marks(es, b, x)}, as), Gc.And(Rr.Quiets(Con{Re.Rec{id, i, 3}, Marks(es, b, x)}, bs), Rr.Marks(Con{Re.Rec{id, i, 3}, Marks(es, b, x)}, cs, t, o, owns, w))):
  match z:
    case Tuple{a, Tuple{c, d}}:
      (a, (c, (d, (Inr{Inr{Inr{fo}}}, freshes(es, b, x, cs, t, o, owns, w, h)))))

def but.if(b: Bool, +x: S.Task, +less: Fw.Tasks(), +rest: Fw.Tasks(), h: Gc.And(Fw.Fewer(S.Tasks.owns(less), S.Tasks.owns(rest)), Fw.Fewer(S.Tasks.wants(less), S.Tasks.wants(rest)))) ->
  Gc.And(Fw.Fewer(S.Tasks.owns(Bool.pick(Fw.Tasks(), b, Con{x, less}, less)), S.Tasks.owns(Con{x, rest})), Fw.Fewer(S.Tasks.wants(Bool.pick(Fw.Tasks(), b, Con{x, less}, less)), S.Tasks.wants(Con{x, rest}))):
  match b x h:
    case True{} S.Task{None{}, _, +p, +es} Tuple{a, c}:
      (a, Fw.both(S.Point.ids(p), S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(less)), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)), Fw.self(S.Point.ids(p)), Fw.both(S.Entries.ids(es), S.Entries.ids(es), S.Tasks.wants(less), S.Tasks.wants(rest), Fw.self(S.Entries.ids(es)), c)))
    case True{} S.Task{Some{S.Own{+id, _, _}}, _, +p, +es} Tuple{a, c}:
      (Fw.both([id], [id], S.Tasks.owns(less), S.Tasks.owns(rest), Fw.self([id]), a), Fw.both(S.Point.ids(p), S.Point.ids(p), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(less)), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)), Fw.self(S.Point.ids(p)), Fw.both(S.Entries.ids(es), S.Entries.ids(es), S.Tasks.wants(less), S.Tasks.wants(rest), Fw.self(S.Entries.ids(es)), c)))
    case False{} S.Task{None{}, _, +p, +es} Tuple{a, c}:
      (a, Fw.behind(S.Point.ids(p), S.Tasks.wants(less), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)), Fw.behind(S.Entries.ids(es), S.Tasks.wants(less), S.Tasks.wants(rest), c)))
    case False{} S.Task{Some{S.Own{+id, _, _}}, _, +p, +es} Tuple{a, c}:
      (Fw.more(S.Tasks.owns(less), id, S.Tasks.owns(rest), a), Fw.behind(S.Point.ids(p), S.Tasks.wants(less), List.append(&2, Nat, S.Entries.ids(es), S.Tasks.wants(rest)), Fw.behind(S.Entries.ids(es), S.Tasks.wants(less), S.Tasks.wants(rest), c)))

# the tasks of the others have no more records
def but(ts: Fw.Tasks(), +l: Nat) -> Gc.And(Fw.Fewer(S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.owns(ts)), Fw.Fewer(S.Tasks.wants(Re.Tasks.but(ts, l)), S.Tasks.wants(ts))):
  match ts:
    case Nil{}:
      (Unit{}, Unit{})
    case Con{S.Task{+own, +h, +p, +es}, +rest}:
      but.if(Re.Hand.not(Re.Hand.lanes(h), l), S.Task{own, h, p, es}, Re.Tasks.but(rest, l), rest, but(rest, l))

def not.two(x: U32, h: Gc.Alt({x == 0 : U32}, {x == 3 : U32})) -> {U32.is_eq(x, 2) == False{} : Bool}:
  match h:
    case Inl{e}:
      %Equal.sym(U32, x, 0, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}
    case Inr{e}:
      %Equal.sym(U32, x, 3, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}

def quiet.at(+u: Mm.Buffers, +id: Nat, +i: U32, h: N.Word.quiet(u, id, i)) -> Hp.Ex(U32, y => Gc.And(S.Note.is(u, id, i, y), {U32.is_eq(y, 2) == False{} : Bool})):
  match h:
    case (+y, (e, a)):
      (y, (e, not.two(y, a)))

def half(+u: Mm.Buffers, +id: Nat, +i: U32, h: Gc.Alt({i == 2 : U32}, {i == 3 : U32}), q: N.Record.quiet(u, id)) -> Re.Half.none(u, id, i, 3):
  match h q:
    case Inl{+e} Tuple{a, _}:
      %Equal.sym(U32, i, 2, e) : Re.Half.none(u, id, _, 3)
      (Inl{{==}}, ({==}, quiet.at(u, id, 2, a)))
    case Inr{+e} Tuple{_, c}:
      %Equal.sym(U32, i, 3, e) : Re.Half.none(u, id, _, 3)
      (Inr{{==}}, ({==}, quiet.at(u, id, 3, c)))

def two.fst(+i: U32, h: Two(i)) -> Gc.Alt({i == 2 : U32}, {i == 3 : U32}):
  match h:
    case Tuple{a, _}:
      a

def quiet.of(+id: Nat, +said: Nats(), +u: Mm.Buffers, +n: {S.Nats.has(said, id) == False{} : Bool}, h: Fw.Quiet.one(id, said, u)) -> N.Record.quiet(u, id):
  match h:
    case Tuple{Inl{a}, _}:
      K.ft(N.Record.quiet(u, id), Equal.trans(Bool, True{}, S.Nats.has(said, id), False{}, Equal.sym(Bool, S.Nats.has(said, id), True{}, a), n))
    case Tuple{Inr{a}, _}:
      a

def no.of(b: Bool, h: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}:
      K.ff({True{} == False{} : Bool}, h)
    case False{}:
      {==}

# who else may want the record: only a task that waits for it, and the record was quiet
def wanted(q: Bool, +ts: Fw.Tasks(), +l: Nat, +said: Nats(), +u: Mm.Buffers, +id: Nat, +i: U32, +e: {S.Nats.has(S.Tasks.wants(Re.Tasks.but(ts, l)), id) == q : Bool}, +n: {S.Nats.has(said, id) == False{} : Bool}, +t: Two(i), rq: N.Records.quiet(S.Tasks.wants(ts), said, u)) ->
  Gc.Alt({S.Nats.has(S.Tasks.wants(Re.Tasks.but(ts, l)), id) == False{} : Bool}, Re.Half.none(u, id, i, 3)):
  match q:
    case False{}:
      Inl{e}
    case True{}:
      Inr{half(u, id, i, two.fst(i, t), quiet.of(id, said, u, n, Fw.quiet.at(S.Tasks.wants(ts), said, u, id, rq, Fw.has(S.Tasks.wants(Re.Tasks.but(ts, l)), S.Tasks.wants(ts), id, K.p2.snd(Fw.Fewer(S.Tasks.owns(Re.Tasks.but(ts, l)), S.Tasks.owns(ts)), Fw.Fewer(S.Tasks.wants(Re.Tasks.but(ts, l)), S.Tasks.wants(ts)), but(ts, l)), e))))}

def neither(+as: Nats(), +bs: Nats(), +id: Nat, +u: Mm.Buffers, +i: U32, +n: {S.Nats.has(as, id) == False{} : Bool}, h: Gc.Alt({S.Nats.has(bs, id) == False{} : Bool}, Re.Half.none(u, id, i, 3))) -> Gc.Alt({S.Nats.has(List.append(&2, Nat, as, bs), id) == False{} : Bool}, Gc.Alt(Re.Half.unread(i), Re.Half.none(u, id, i, 3))):
  match h:
    case Inl{+m}:
      Inl{(%Equal.sym(Bool, S.Nats.has(List.append(&2, Nat, as, bs), id), Bool.or(S.Nats.has(as, id), S.Nats.has(bs, id)), Gu.has.app(as, bs, id)) : {_ == False{} : Bool}; %Equal.sym(Bool, S.Nats.has(as, id), False{}, n) : {Bool.or(_, S.Nats.has(bs, id)) == False{} : Bool}; m)}
    case Inr{x}:
      Inr{Inr{x}}

# The clause of Rest.law
# ----------------------

def Bef(+zs: Fw.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Fw.Tasks()) -> Fw.Tasks():
  Al.Tasks.at(zs, Ft.Work(id, o, fs, l, p, es), ys)

# the lane has this record alone
def none.else(+zs: Fw.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Fw.Tasks(), +vs: Nats(), +k: Ls2.Once(Ls2.On(S.Tasks.owns(Bef(zs, id, o, fs, l, p, es, ys)), vs))) -> {S.Nats.has(S.Tasks.owns(Re.Tasks.but(Bef(zs, id, o, fs, l, p, es, ys), l)), id) == False{} : Bool}:
  +js = Ft.Join(zs, ys)
  no.of(S.Nats.has(S.Tasks.owns(Re.Tasks.but(Bef(zs, id, o, fs, l, p, es, ys), l)), id), (%Equal.sym(Fw.Tasks(), Re.Tasks.but(Bef(zs, id, o, fs, l, p, es, ys), l), Re.Tasks.but(js, l), Ft.buts(zs, id, o, fs, l, p, es, ys)) : Yes(Bool.not(S.Nats.has(S.Tasks.owns(_), id)));
    Fw.none(S.Tasks.owns(Re.Tasks.but(js, l)), S.Tasks.owns(js), id, K.p2.fst(Fw.Fewer(S.Tasks.owns(Re.Tasks.but(js, l)), S.Tasks.owns(js)), Fw.Fewer(S.Tasks.wants(Re.Tasks.but(js, l)), S.Tasks.wants(js)), but(js, l)), Gu.no.owner(zs, id, o, fs, S.Hand.runs{l}, p, es, ys, vs, k))))

# the half that the lane leaves 3 in is the other half of its answer
def back(+b: U32, +w: Mm.Buffers, +id: Nat, h: Qn.Bank(b), n: S.Note.is(w, id, U32.add(2, J.Other(b)), 3)) -> S.Note.is(w, id, U32.sub(5, U32.add(2, b)), 3):
  match h:
    case Inl{+e}:
      %Equal.sym(U32, b, 0, e) : S.Note.is(w, id, U32.sub(5, U32.add(2, _)), 3)
      (%e : S.Note.is(w, id, U32.add(2, J.Other(_)), 3); n)
    case Inr{+e}:
      %Equal.sym(U32, b, 1, e) : S.Note.is(w, id, U32.sub(5, U32.add(2, _)), 3)
      (%e : S.Note.is(w, id, U32.add(2, J.Other(_)), 3); n)

def works(es: Es(), +b: U32, +w: Mm.Buffers, +owns: Nats(), +h: Qn.Bank(b)) -> Rr.Works(Marks(es, b, w), owns):
  match es:
    case Nil{}:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest}:
      works(rest, b, w, owns, h)
    case Con{S.Entry{_, _, _, _}, +rest}:
      (Inr{not.low(b, h)}, works(rest, b, w, owns, h))

def off.right(b: Bool, h: Yes(Bool.or(b, False{}))) -> Yes(b):
  match b:
    case True{}:
      {==}
    case False{}:
      h

def own.it(+zs: Fw.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Fw.Tasks()) -> Yes(S.Nats.has(S.Tasks.owns(Bef(zs, id, o, fs, l, p, es, ys)), id)):
  +ow = S.Tasks.owns(Bef(zs, id, o, fs, l, p, es, ys))
  off.right(S.Nats.has(ow, id), (%Gu.has.app(ow, Nil{}, id) : Yes(_); Gu.owned(zs, id, o, fs, S.Hand.runs{l}, p, es, ys, Nil{})))

def right.of(+zs: Fw.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Fw.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +b: U32, +w: Mm.Buffers, +u: Mm.Buffers, +h: Qn.Bank(b), +k: Ls2.Once(Ls2.On(S.Tasks.owns(Bef(zs, id, o, fs, l, p, Nil{}, ys)), S.Said.ids(ss))),
  +n: {S.Nats.has(S.Said.ids(ss), id) == False{} : Bool}, rq: N.Records.quiet(S.Tasks.wants(Bef(zs, id, o, fs, l, p, Nil{}, ys)), S.Said.ids(ss), u), +t: N.Turn, fo: N.Fresh.one(t, 1n+l, S.Tasks.owns(Bef(zs, id, o, fs, l, p, Nil{}, ys)), w, id), nn: Qe.Nones(es, S.Tasks.wants(Bef(zs, id, o, fs, l, p, Nil{}, ys)))) -> Ra.Recs.right(Recs(id, es, b, w), l, S.All{Bef(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}, u, t, w):
  +ts = {Bef(zs, id, o, fs, l, p, Nil{}, ys) : Fw.Tasks()}
  +less = {Re.Tasks.but(ts, l) : Fw.Tasks()}
  +said = {S.Said.ids(ss) : Nats()}
  +i = U32.add(2, J.Other(b))
  ((neither(S.Tasks.owns(less), S.Tasks.wants(less), id, u, i, none.else(zs, id, o, fs, l, p, Nil{}, ys, said, k), wanted(S.Nats.has(S.Tasks.wants(less), id), ts, l, said, u, id, i, {==}, n, two(b, h), rq)), harmless(es, b, w, List.append(&2, Nat, S.Tasks.owns(less), S.Tasks.wants(less)), u, h)),
    (((Inl{Gu.owned(zs, id, o, fs, S.Hand.runs{l}, p, Nil{}, ys, List.append(&2, Nat, S.Tasks.wants(ts), said))}, known(es, b, w, List.append(&2, Nat, S.Tasks.owns(ts), List.append(&2, Nat, S.Tasks.wants(ts), said)), h)),
      (Inl{own.it(zs, id, o, fs, l, p, Nil{}, ys)}, works(es, b, w, S.Tasks.owns(ts), h))),
      marked(id, i, es, b, w, said, S.Tasks.wants(ts), List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), t, 1n+l, S.Tasks.owns(ts), w, h, fo, three.own(id, i, Marks(es, b, w), said, S.Tasks.wants(ts), List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), n, ten(b, h), two(b, h), three(es, b, w, said, S.Tasks.wants(ts), List.append(&2, Nat, S.Tasks.owns(ts), N.Tasks.open(ts)), h, nn)))))

# LEMMA: with the bare task of ./lanes_quits_bare.bend. The entries were wanted ones, and behind the turn their records are marked
def right(+zs: Fw.Tasks(), +id: Nat, +o: S.Offer, +fs: S.Frames(), +l: Nat, +p: S.Point, +es: Es(), +ys: Fw.Tasks(), +ss: List<&2, S.Said>, +ck: Maybe<&2, Ss.Call>, +b: U32, +w: Mm.Buffers, +u: Mm.Buffers, +h: Qn.Bank(b), +k: Ls2.Once(Ls2.On(S.Tasks.owns(Bef(zs, id, o, fs, l, p, es, ys)), S.Said.ids(ss))),
  +n: {S.Nats.has(S.Said.ids(ss), id) == False{} : Bool}, rq: N.Records.quiet(S.Tasks.wants(Bef(zs, id, o, fs, l, p, es, ys)), S.Said.ids(ss), u), +t: N.Turn, fo: N.Fresh.one(t, 1n+l, S.Tasks.owns(Bef(zs, id, o, fs, l, p, es, ys)), w, id), +wo: Ls2.Once(S.Tasks.wants(Bef(zs, id, o, fs, l, p, es, ys)))) -> Ra.Recs.right(Recs(id, es, b, w), l, S.All{Bef(zs, id, o, fs, l, p, Nil{}, ys), ss, ck}, u, t, w):
  +os = Qe.owns.same(zs, id, o, fs, l, p, es, ys)
  right.of(zs, id, o, fs, l, p, es, ys, ss, ck, b, w, u, h, (%os : Ls2.Once(Ls2.On(_, S.Said.ids(ss))); k), n, Fw.quiet(S.Tasks.wants(Bef(zs, id, o, fs, l, p, Nil{}, ys)), S.Tasks.wants(Bef(zs, id, o, fs, l, p, es, ys)), S.Said.ids(ss), u, Qe.wants(zs, id, o, fs, l, p, es, ys), rq), t,
    (%os : N.Fresh.one(t, 1n+l, _, w, id); fo), Qe.nones(zs, id, o, fs, l, p, es, ys, wo))
