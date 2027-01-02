import Base
import ../../../Shared/shared.bend as Sd
import ../../../Book/impl.bend as Bk
import ../../../Eval/impl.bend as Ev
import ../../../Theory/impl.bend as Th
import ../../../Theory/live.bend as Lv
import ../../../Theory/proofs/typed_data.bend as TD
import ../../../Shared/proofs/kit.bend as K
import ../../../Shared/proofs/num.bend as N
import ../../../Shared/proofs/numop.bend as Q
import ../../../Shared/proofs/sums.bend as U
import ../store.bend as S
import ../check.bend as Ch
import ../live.bend as L
import ../read.bend as R
import ../known.bend as Kn
import ../impl.bend as C
import ./array.bend as Ar
import ./places.bend as P
import ./meaning.bend as Mg
import ./state.bend as St
import ./store.bend as Sl
import ./subst.bend as Su
import ./check.bend as Cl
import ./live.bend as Ll
import ./top_nums.bend as T
import ./top_places.bend as Tp
import ../../../Theory/proofs/free.bend as Fr
import ./store_keep.bend as Sk

import ./impl.bend as I
import ../laws.bend as La
import ../../spec.bend as D

import ./top_core.bend as Co
import ./top_data.bend as Da
import ./top_over.bend as Ov

import ./top_ask.bend as As
import ./top_dead.bend as De

import ./top_shut.bend as Sh
import ./top_bytes.bend as By

import ./read_on.bend as Ro
import ./read_start.bend as Rs
import ./read_first.bend as Rea
import ./read_token.bend as Rea2
import ./read_begin.bend as Rea3
import ./read_new.bend as Rea4
import ./read_names.bend as Rea5
import ./known_terms.bend as Kno
import ./read_seek.bend as Rea6
import ./read_rel.bend as Rea7
import ./store_bits.bend as Sto
import ./read_freeze.bend as Rea8
import ./read_step.bend as Rea9
import ./terms.bend as Te
import ../../../Shared/proofs/split.bend as Spl

# The reader
# ==========

# the book is read so far: the bytes bs are the start of one
def Reading(-bs: List<&2, Word(8n)>, -c: C.Core) -> Data:
  Ro.Reading<bs, c>

# the core gave up, or no book begins with the bytes, or they are read so far
type Read<-bs: List<&2, Word(8n)>, -c: C.Core> is Data:
  Read.shut{h: Sh.Shut<c>}
  Read.lost{o: By.Open<c>, l: By.Never<bs>}
  Read.on{h: Reading(bs, c)}

def read_as(-bs: List<&2, Word(8n)>, -c: C.Core, h: Ro.Read<bs, c>) -> Read<bs, c>:
  match h:
    case Ro.Read.shut{h}:
      Read.shut{h}
    case Ro.Read.lost{o, l}:
      Read.lost{o, l}
    case Ro.Read.on{h}:
      Read.on{h}

# a new book. The sizes are 2^24 at most, and the finder of the book is not the small one
def start(+rows: Nat, +book: Nat, +names: Nat, +letters: Nat,
  +hr: K.Yes(Nat.is_le(rows, 24n)), hb: K.Yes(Nat.is_le(book, 24n)), hs: K.No(Nat.is_eq(book, 12n)),
  +hn: K.Yes(Nat.is_le(names, 24n)), hl: K.Yes(Nat.is_le(letters, 24n))
) -> Read<Nil{}, C.Core.new(rows, book, names, letters)>:
  -t10 = U32.shln(1, names)
  -t9 = Array.new(U32, letters, 0)
  +t8: R.Letter = R.Letter{0, 0, 0}
  -t7 = U32.shln(1, letters)
  +t6 = Rea4.New(letters, names)
  -t4 = Ar.arr(U32, Ar.Fill(U32, letters, 0))
  -t3 = Ar.arr(R.Letter, Ar.Fill(R.Letter, letters, t8))
  -t1 = Kn.Names.add(Kn.Known.names(), C.Names.new(letters, names))
  -t5 = C.Reader.new(Te.first.new(rows, book, names), t1, names)
  read_as(Nil{}, C.Core.new(rows, book, names, letters), Rs.core_of(Kn.Start.new(t5), rows, names, Rs.start_new(t5, rows, names, {\{Rea.First.no: +n => e => z => (%Equal.sym(R.Names, t1, Da.na(n), e) : Rea2.Tk<Some{Nil{}}, C.Reader.new(Te.first.new(rows, book, names), _, names), rows, names, None{}>; Rea2.Tk.over{{\{Da.PairOf: +m => x => e2 => (%Equal.sym(S.St & U32, Te.first.new(rows, book, names), (St.st(m), x), e2) : Ov.Over<C.Reader.new(_, Da.na(n), names)>; %Equal.sym(Array<U32>, Array.new(U32, names, 0), Ar.arr(U32, Ar.Fill(U32, names, 0)), Rea3.new_is(U32, names, 0)) : Ov.Over<R.Reader{St.st(m), Da.na(n), Nil{}, _, 0, False{}}>; Ov.Over.out{m, n, Nil{}, Ar.Fill(U32, names, 0), 0, False{}, Ov.Out.room{Rea4.room_no(n, z)}, {==}}); \{}} : @p2: Da.PairOf<Te.first.new(rows, book, names)> -> Ov.Over<C.Reader.new(Te.first.new(rows, book, names), Da.na(n), names)>}(Da.pair_of(Te.first.new(rows, book, names)))}); \{Rea.First.on: +n => +l => e => +tb => (%Equal.sym(R.Names, t1, Da.na(n), e) : Rea2.Tk<Some{Nil{}}, C.Reader.new(Te.first.new(rows, book, names), _, names), rows, names, None{}>; Rs.first_on(Te.first.new(rows, book, names), rows, names, n, l, tb, Rea3.begin(rows, book, names, hr, hb, hs, hn, {\{Rea5.Tb: _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => _ => ms => Rs.five(names, ms); \{}} : @t2: Rea5.Tb<n, l, Con{Nil{}, Kno.Kt.names()}, names> -> K.Yes(Nat.is_le(5n, names))}(tb)))); \{}}} : @f2: Rea.First<names, t1> -> Rea2.Tk<Some{Nil{}}, t5, rows, names, None{}>}(Rea.first_of(names, t1, (%{{==} : {Rea4.Grow(Kn.Known.names(), [Nil{}]) == Con{Nil{}, Kno.Kt.names()} : Mg.Names}} : Rea4.Added<_, names, t1>; Rea4.add(Kn.Known.names(), [Nil{}], names, C.Names.new(letters, names), {==}, Rea4.Added.on{t6, Rea4.Zero(), (%Equal.sym(Array<R.Letter>, Array.new(R.Letter, letters, t8), t3, Rea3.new_is(R.Letter, letters, t8)) : {R.Names{_, t9, U32.sub(t7, 1), 1, t7, t9, 1, t10} == Da.na(t6) : R.Names}; %Equal.sym(Array<U32>, t9, t4, Rea3.new_is(U32, letters, 0)) : {R.Names{t3, _, U32.sub(t7, 1), 1, t7, _, 1, t10} == Da.na(t6) : R.Names}; %Equal.sym(U32, t7, U.U(P.Pow(letters)), Rea3.shln_pow(letters)) : {R.Names{t3, t4, U32.sub(_, 1), 1, _, t4, 1, t10} == Da.na(t6) : R.Names}; %Equal.sym(U32, t10, U.U(P.Pow(names)), Rea3.shln_pow(names)) : {R.Names{t3, t4, U32.sub(U.U(P.Pow(letters)), 1), 1, U.U(P.Pow(letters)), t4, 1, _} == Da.na(t6) : R.Names}; {==}), Rea5.Tb{Ar.Fill(R.Letter, letters, t8), Ar.Fill(U32, letters, 0), Ar.Fill(U32, letters, 0), letters, Rea4.Zero(), {==}, {==}, hl, hn, Rea3.fill_full(R.Letter, letters, t8), Rea3.fill_full(U32, letters, 0), Rea3.fill_full(U32, letters, 0), Rea6.LtOk.zero{{==}, {==}, Rea4.fill_at(R.Letter, letters, t8, 0), Unit{}}, Ar.Both{Rea5.Link.zero{{==}}, Unit{}}, Ar.new_all(U32, x => Rea6.Nx<Rea4.Zero(), x>, letters, 0, Rea6.Nx.none{{==}}), Ar.Both{Rea5.Num.none{Rea4.fill_at(U32, letters, 0, 0)}, Unit{}}, Unit{}, Rea4.blank(P.Pow(letters), letters, 1n), Rea4.le_one(P.Pow(letters), P.pow_pos(letters)), {==}, {==}, Rea4.le_one(P.Pow(names), P.pow_pos(names))}})))))))

def text(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading(bs, c), +xs: List<&2, Word(8n)>) -> Read<List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs))>:
  read_as(List.append(&2, Word(8n), bs, xs), La.Reply.core(C.Core.text(c, xs)), Ro.text(bs, c, h, xs))

def shape(-bs: List<&2, Word(8n)>, -c: C.Core, h: Reading(bs, c)) -> As.Shape<c>:
  Ro.shape(bs, c, h)
