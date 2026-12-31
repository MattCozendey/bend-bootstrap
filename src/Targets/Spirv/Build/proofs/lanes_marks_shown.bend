# The offers that a lane marks are given
# ======================================
#
# Given of ../../Machine/group.bend writes 1 into the phases of the entries from the word 44 on, one after the other: Marked of ../../Machine/proofs/board_text.bend. The offers that the board shows are these entries
# (Rows of ./lanes_lined.bend), so the words after it are those of the entries with the first n open offers given: Give of ./lanes_give.bend. This is for each lane, and for its first n offers.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/numop.bend as No
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/group.bend as Sl
import ../../Machine/proofs/writes.bend as Wr
import ../../Machine/proofs/places.bend as P
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/find.bend as F
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/slot_view.bend as Sw
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_boards.bend as Br
import ./lanes_links.bend as Ln
import ./lanes_taken.bend as T
import ./lanes_give.bend as Gv
import ./lanes_lined.bend as Le

# Two words behind a machine
# --------------------------

def Base.at(+l: Nat, +two: Nat) -> U32:
  U32.add(Gr.U(Nat.mul(l, Sl.Slice.size(two))), Gr.U(Sl.Slice.links(two)))

def split(+l: Nat, +two: Nat, +i: Nat) -> {P.At(l, two, i) == U32.add(Gr.U(i), Base.at(l, two)) : U32}:
  +a = Gr.U(Nat.mul(l, Sl.Slice.size(two)))
  +k = Gr.U(Sl.Slice.links(two))
  %P.own(l, two, i) : {_ == U32.add(Gr.U(i), U32.add(a, k)) : U32}
  %Gr.assoc(a, k, Gr.U(i)) : {_ == U32.add(Gr.U(i), U32.add(a, k)) : U32}
  Gr.comm(U32.add(a, k), Gr.U(i))

def apart.if(q: Bool, +l: Nat, +two: Nat, +i: Nat, +j: Nat, +e: {U32.is_eq(P.At(l, two, i), P.At(l, two, j)) == q : Bool}, +ne: {U32.is_eq(Gr.U(i), Gr.U(j)) == False{} : Bool}) -> {q == False{} : Bool}:
  match q:
    case False{}:
      {==}
    case True{}:
      +k = Base.at(l, two)
      +s = {Gr.cancel(Gr.U(i), Gr.U(j), k, Equal.trans(U32, U32.add(Gr.U(i), k), P.At(l, two, i), U32.add(Gr.U(j), k), Equal.sym(U32, P.At(l, two, i), U32.add(Gr.U(i), k), split(l, two, i)),
        Equal.trans(U32, P.At(l, two, i), P.At(l, two, j), U32.add(Gr.U(j), k), No.eq.of(P.At(l, two, i), P.At(l, two, j), e), split(l, two, j)))) : {Gr.U(i) == Gr.U(j) : U32}}
      Equal.trans(Bool, True{}, U32.is_eq(Gr.U(j), Gr.U(j)), False{}, Equal.sym(Bool, U32.is_eq(Gr.U(j), Gr.U(j)), True{}, No.eq.same(Gr.U(j))), (%s : {U32.is_eq(_, Gr.U(j)) == False{} : Bool}; ne))

# two of them are two
def apart(+l: Nat, +two: Nat, +i: Nat, +j: Nat, +si: Se.Small(i), +sj: Se.Small(j), +ne: {Nat.is_eq(i, j) == False{} : Bool}) -> {U32.is_eq(P.At(l, two, i), P.At(l, two, j)) == False{} : Bool}:
  apart.if(U32.is_eq(P.At(l, two, i), P.At(l, two, j)), l, two, i, j, {==},
    Equal.trans(Bool, U32.is_eq(Gr.U(i), Gr.U(j)), Nat.is_eq(i, j), False{}, Equal.cong(Cmp, Bool, c => Cmp.is_eq(c), U32.cmp(Gr.U(i), Gr.U(j)), Nat.cmp(i, j), F.cmp.small(i, j, si, sj)), ne))

def write.other(+l: Nat, +two: Nat, +i: Nat, +j: Nat, +x: U32, +bs: Mm.Buffers, +cs: Mm.Buffers, +si: Se.Small(i), +sj: Se.Small(j), +ne: {Nat.is_eq(j, i) == False{} : Bool}, h: {Bt.Hold.go(bs, two, l, i, x) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> {Bt.Slot(cs, two, l, j) == Bt.Slot(bs, two, l, j) : Maybe<&2, U32>}:
  Wr.other(bs, 0, P.At(l, two, i), x, cs, 0, P.At(l, two, j), h, (%Equal.sym(Bool, U32.is_eq(P.At(l, two, j), P.At(l, two, i)), False{}, apart(l, two, j, i, sj, si, ne)) : {Bool.not(_) == True{} : Bool}; {==}))

# The words that are marked
# -------------------------

# the record and the phase of the entry j
def Rec(+j: Nat) -> Nat:
  Nat.add(64n, Nat.double(j))

def Phase(+j: Nat) -> Nat:
  Nat.add(65n, Nat.double(j))

# the word q is none of the phases of the n entries from f on
def Off(+n: Nat, +f: Nat, +q: Nat) -> Data:
  Gc.Alt(Gc.Le(1n+q, Phase(f)), Gc.Le(Rec(Nat.add(n, f)), q))

def lt.ne(+a: Nat, +b: Nat, h: Gc.Le(1n+a, b)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  K.lt.ne(a, b, K.le.lt(a, b, h))

def ne.lt(+a: Nat, +b: Nat, h: Gc.Le(1n+b, a)) -> {Nat.is_eq(a, b) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_eq(a, b), Nat.is_eq(b, a), False{}, No.neq.sym(a, b), lt.ne(b, a, h))

def phase.up(+n: Nat, +f: Nat) -> Gc.Le(1n+Phase(f), Rec(Nat.add(1n+n, f))):
  Li.le([n, f], Nil{}, Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{1n}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}}}, Unit{}, {==})

def phase.small(+n: Nat, +f: Nat, +h: Gc.Le(Nat.add(1n+n, f), 8n)) -> Se.Small(Phase(f)):
  Li.le([n, f], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.v{1n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{1n}}}, Li.E.k{448n}, (h, (h, Unit{})), {==})

def off.now(+n: Nat, +f: Nat, +q: Nat, h: Off(1n+n, f, q)) -> {Nat.is_eq(q, Phase(f)) == False{} : Bool}:
  match h:
    case Inl{a}:
      lt.ne(q, Phase(f), a)
    case Inr{a}:
      ne.lt(q, Phase(f), K.le.trans(1n+Phase(f), Rec(Nat.add(1n+n, f)), q, phase.up(n, f), a))

def off.next(+n: Nat, +f: Nat, +q: Nat, h: Off(1n+n, f, q)) -> Off(n, 1n+f, q):
  match h:
    case Inl{a}:
      Inl{K.le.trans(1n+q, Phase(f), Phase(1n+f), a, Li.le([f], Nil{}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Unit{}, {==}))}
    case Inr{a}:
      Inr{(%Equal.sym(Nat, Nat.add(n, 1n+f), 1n+Nat.add(n, f), K.add.succ(n, f)) : Gc.Le(Rec(_), q); a)}

def cut(m: Maybe<&2, Mm.Buffers>, +n: Nat, +f: Nat, +two: Nat, +l: Nat, +cs: Mm.Buffers, h: {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, m, ds => Bt.Marked(n, 1n+f, ds, two, l)) == Some{cs} : Maybe<&2, Mm.Buffers>}) -> Hp.Ex(Mm.Buffers, ds => Gc.And({m == Some{ds} : Maybe<&2, Mm.Buffers>}, {Bt.Marked(n, 1n+f, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>})):
  match m:
    case Some{+ds}:
      (ds, ({==}, h))
    case None{}:
      K.none.some(Mm.Buffers, (Hp.Ex(Mm.Buffers, ds => Gc.And({None{} == Some{ds} : Maybe<&2, Mm.Buffers>}, {Bt.Marked(n, 1n+f, ds, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}))), cs, h)

def Marks(+n: Nat, +f: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  {Bt.Marked(n, f, bs, two, l) == Some{cs} : Maybe<&2, Mm.Buffers>}

def up.next(+n: Nat, +f: Nat, h: Gc.Le(Nat.add(1n+n, f), 8n)) -> Gc.Le(Nat.add(n, 1n+f), 8n):
  %Equal.sym(Nat, Nat.add(n, 1n+f), 1n+Nat.add(n, f), K.add.succ(n, f)) : Gc.Le(_, 8n)
  h

def other.step(+p: Nat, +f: Nat, +q: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +sq: Se.Small(q), +sf: Se.Small(Phase(f)), +ne: {Nat.is_eq(q, Phase(f)) == False{} : Bool}, next: @+ds: Mm.Buffers -> Marks(p, 1n+f, ds, cs, two, l) -> {Bt.Slot(cs, two, l, q) == Bt.Slot(ds, two, l, q) : Maybe<&2, U32>},
    s: Hp.Ex(Mm.Buffers, ds => Gc.And({Bt.Hold.go(bs, two, l, Phase(f), 1) == Some{ds} : Maybe<&2, Mm.Buffers>}, Marks(p, 1n+f, ds, cs, two, l)))) -> {Bt.Slot(cs, two, l, q) == Bt.Slot(bs, two, l, q) : Maybe<&2, U32>}:
  match s:
    case (+ds, (+e, +g)):
      Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, l, q), Bt.Slot(ds, two, l, q), Bt.Slot(bs, two, l, q), next(ds)(g), write.other(l, two, Phase(f), q, 1, bs, ds, sf, sq, ne, e))

# LEMMA. Each other word of the slice stays
def other(n: Nat, +f: Nat, +q: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +h8: Gc.Le(Nat.add(n, f), 8n), +sq: Se.Small(q), +o: Off(n, f, q), h: Marks(n, f, bs, cs, two, l)) -> {Bt.Slot(cs, two, l, q) == Bt.Slot(bs, two, l, q) : Maybe<&2, U32>}:
  match n:
    case 0n:
      Equal.cong(Mm.Buffers, Maybe<&2, U32>, z => Bt.Slot(z, two, l, q), cs, bs, Equal.sym(Mm.Buffers, bs, cs, K.some.inj(Mm.Buffers, bs, cs, h)))
    case 1n+(+p):
      other.step(p, f, q, bs, cs, two, l, sq, phase.small(p, f, h8), off.now(p, f, q, o), +ds => g => other(p, 1n+f, q, ds, cs, two, l, up.next(p, f, h8), sq, off.next(p, f, q, o), g), cut(Bt.Hold.go(bs, two, l, Phase(f), 1), p, f, two, l, cs, h))

# Entries as words of a slice
# ---------------------------

# as S.Offers.at, from the place j on
def Held(es: T.Entries(), +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Gc.And(Gc.And(Bt.Slot.is(bs, two, l, Rec(j), 0), Bt.Slot.is(bs, two, l, Phase(j), 4)), Held(rest, 1n+j, bs, two, l))
    case Con{S.Entry{+id, _, p, _}, rest}:
      Gc.And(Gc.And(Bt.Slot.is(bs, two, l, Rec(j), S.Bytes(id)), Bt.Slot.is(bs, two, l, Phase(j), S.Phase.number(p))), Held(rest, 1n+j, bs, two, l))

# n entries from the place j on have a record
def Some.recs(n: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Hp.Ex(U32, x => Gc.And(Bt.Slot.is(bs, two, l, Rec(j), x), {U32.is_eq(x, 0) == False{} : Bool})), Some.recs(p, 1n+j, bs, two, l))

def slot.move(+bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +q: Nat, +x: U32, +e: {Bt.Slot(cs, two, l, q) == Bt.Slot(bs, two, l, q) : Maybe<&2, U32>}, h: Bt.Slot.is(bs, two, l, q, x)) -> Bt.Slot.is(cs, two, l, q, x):
  Equal.trans(Maybe<&2, U32>, Bt.Slot(cs, two, l, q), Bt.Slot(bs, two, l, q), Some{x}, e, h)

def rec.small(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Se.Small(Rec(j)):
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{448n}, (h, (h, Unit{})), {==})

def pha.small(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Se.Small(Phase(j)):
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{448n}, (h, (h, Unit{})), {==})

# the entries from j on are none of those that are marked: they come before the n from f on, or after them
def Away(+n: Nat, +f: Nat, +j: Nat, +len: Nat) -> Data:
  Gc.Alt(Gc.Le(Nat.add(len, j), f), Gc.Le(Nat.add(n, f), j))

def away.rec(+n: Nat, +f: Nat, +j: Nat, +m: Nat, h: Away(n, f, j, 1n+m)) -> Off(n, f, Rec(j)):
  match h:
    case Inl{+a}:
      Inl{Li.le([f, j, m], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{1n}}}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, (a, (a, Unit{})), {==})}
    case Inr{+a}:
      Inr{Li.le([n, f, j], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.v{2n}}}, (a, (a, Unit{})), {==})}

def away.pha(+n: Nat, +f: Nat, +j: Nat, +m: Nat, h: Away(n, f, j, 1n+m)) -> Off(n, f, Phase(j)):
  match h:
    case Inl{+a}:
      Inl{Li.le([f, j, m], [Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.E.v{0n}}, Li.Two{Li.E.a{Li.E.a{Li.E.k{1n}, Li.E.v{2n}}, Li.E.v{1n}}, Li.E.v{0n}}], Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{1n}}}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, (a, (a, Unit{})), {==})}
    case Inr{+a}:
      Inr{Li.le([n, f, j], [Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}, Li.E.v{2n}}], Li.E.a{Li.E.k{64n}, Li.E.d{Li.E.a{Li.E.v{0n}, Li.E.v{1n}}}}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{2n}}}, (a, (a, Unit{})), {==})}

def away.next(+n: Nat, +f: Nat, +j: Nat, +m: Nat, h: Away(n, f, j, 1n+m)) -> Away(n, f, 1n+j, m):
  match h:
    case Inl{a}:
      Inl{(%Equal.sym(Nat, Nat.add(m, 1n+j), 1n+Nat.add(m, j), K.add.succ(m, j)) : Gc.Le(_, f); a)}
    case Inr{a}:
      Inr{K.le.succ(Nat.add(n, f), j, a)}

def first.of(+m: Nat, +j: Nat, h: Gc.Le(Nat.add(1n+m, j), 8n)) -> Gc.Le(1n+j, 8n):
  K.le.trans(1n+j, 1n+Nat.add(m, j), 8n, K.le.both(j, Nat.add(m, j), K.le.right(m, j)), h)

# LEMMA. Entries that are not marked stay
def away(es: T.Entries(), +n: Nat, +f: Nat, +j: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +h8: Gc.Le(Nat.add(n, f), 8n), +hj: Gc.Le(Nat.add(List.length(&2, S.Entry, es), j), 8n), +o: Away(n, f, j, List.length(&2, S.Entry, es)), +g: Marks(n, f, bs, cs, two, l), h: Held(es, j, bs, two, l)) -> Held(es, j, cs, two, l):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a, b}, c}:
      +m = List.length(&2, S.Entry, rest)
      ((slot.move(bs, cs, two, l, Rec(j), 0, other(n, f, Rec(j), bs, cs, two, l, h8, rec.small(j, first.of(m, j, hj)), away.rec(n, f, j, m, o), g), a), slot.move(bs, cs, two, l, Phase(j), 4, other(n, f, Phase(j), bs, cs, two, l, h8, pha.small(j, first.of(m, j, hj)), away.pha(n, f, j, m, o), g), b)),
        away(rest, n, f, 1n+j, bs, cs, two, l, h8, up.next(m, j, hj), away.next(n, f, j, m, o), g, c))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a, b}, c}:
      +m = List.length(&2, S.Entry, rest)
      ((slot.move(bs, cs, two, l, Rec(j), S.Bytes(id), other(n, f, Rec(j), bs, cs, two, l, h8, rec.small(j, first.of(m, j, hj)), away.rec(n, f, j, m, o), g), a), slot.move(bs, cs, two, l, Phase(j), S.Phase.number(p), other(n, f, Phase(j), bs, cs, two, l, h8, pha.small(j, first.of(m, j, hj)), away.pha(n, f, j, m, o), g), b)),
        away(rest, n, f, 1n+j, bs, cs, two, l, h8, up.next(m, j, hj), away.next(n, f, j, m, o), g, c))

# The entries that are marked
# ---------------------------

def one.mark(+f: Nat, +bs: Mm.Buffers, +ds: Mm.Buffers, +two: Nat, +l: Nat, +e: {Bt.Hold.go(bs, two, l, Phase(f), 1) == Some{ds} : Maybe<&2, Mm.Buffers>}) -> Marks(1n, f, bs, ds, two, l):
  %Equal.sym(Maybe<&2, Mm.Buffers>, Bt.Hold.go(bs, two, l, Phase(f), 1), Some{ds}, e) : {Maybe.bind(&2, Mm.Buffers, Mm.Buffers, _, z => Some{z}) == Some{ds} : Maybe<&2, Mm.Buffers>}
  {==}

# each of them has a record, so it is open: the state has only open ones and those without a record there
def Openly(n: Nat, es: T.Entries()) -> Data:
  match n es:
    case 0n _:
      Unit
    case 1n+p Con{S.Entry{_, _, S.Phase.open{}, _}, rest}:
      Openly(p, rest)
    case _ _:
      Empty

def no.rec(-G: Type, +bs: Mm.Buffers, +two: Nat, +l: Nat, +q: Nat, a: Bt.Slot.is(bs, two, l, q, 0), h: Hp.Ex(U32, x => Gc.And(Bt.Slot.is(bs, two, l, q, x), {U32.is_eq(x, 0) == False{} : Bool}))) -> G:
  match h:
    case (+x, (+b, +c)):
      K.ft(G, (%Equal.sym(U32, 0, x, K.some.inj(U32, 0, x, Equal.trans(Maybe<&2, U32>, Some{0}, Bt.Slot(bs, two, l, q), Some{x}, Equal.sym(Maybe<&2, U32>, Bt.Slot(bs, two, l, q), Some{0}, a), b))) : {U32.is_eq(_, 0) == False{} : Bool}; c))

def openly(n: Nat, es: T.Entries(), +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +le: Gc.Le(n, List.length(&2, S.Entry, es)), w: N.Entries.wait(es), r: Some.recs(n, f, bs, two, l), h: Held(es, f, bs, two, l)) -> Openly(n, es):
  match n es w r h:
    case 0n _ _ _ _:
      Unit{}
    case 1n+(+p) Nil{} _ _ _:
      K.ff(Openly(1n+p, Nil{}), le)
    case 1n+(+p) Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest} w0 Tuple{_, r1} Tuple{_, h1}:
      openly(p, rest, 1n+f, bs, two, l, le, w0, r1, h1)
    case 1n+(+p) Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest} w0 _ _:
      Empty.absurd(Openly(1n+p, Con{S.Entry{id, o, S.Phase.given{}, fs}, rest}), w0)
    case 1n+(+p) Con{S.Entry{+id, +o, S.Phase.self{+q}, +fs}, +rest} w0 _ _:
      Empty.absurd(Openly(1n+p, Con{S.Entry{id, o, S.Phase.self{q}, fs}, rest}), w0)
    case 1n+(+p) Con{S.Entry.closed{+g, +fs}, +rest} _ Tuple{r0, _} Tuple{Tuple{h0, _}, _}:
      no.rec(Openly(1n+p, Con{S.Entry.closed{g, fs}, rest}), bs, two, l, Rec(f), h0, r0)

def rec.off(+n: Nat, +f: Nat) -> Off(n, f, Rec(f)):
  Inl{K.le.refl(Phase(f))}

def pha.off(+n: Nat, +f: Nat) -> Off(n, 1n+f, Phase(f)):
  Inl{Li.le([f], Nil{}, Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{0n}}}, Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}}}, Unit{}, {==})}

def give.step(+p: Nat, +id: Nat, +rest: T.Entries(), +f: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +h8: Gc.Le(Nat.add(1n+p, f), 8n), +hj: Gc.Le(Nat.add(1n+List.length(&2, S.Entry, rest), f), 8n), a: Bt.Slot.is(bs, two, l, Rec(f), S.Bytes(id)), +h: Held(rest, 1n+f, bs, two, l), +g: Marks(1n+p, f, bs, cs, two, l),
    next: @+ds: Mm.Buffers -> Held(rest, 1n+f, ds, two, l) -> Marks(p, 1n+f, ds, cs, two, l) -> Held(Gv.Give(p, rest), 1n+f, cs, two, l), s: Hp.Ex(Mm.Buffers, ds => Gc.And({Bt.Hold.go(bs, two, l, Phase(f), 1) == Some{ds} : Maybe<&2, Mm.Buffers>}, Marks(p, 1n+f, ds, cs, two, l)))) ->
      Gc.And(Gc.And(Bt.Slot.is(cs, two, l, Rec(f), S.Bytes(id)), Bt.Slot.is(cs, two, l, Phase(f), 1)), Held(Gv.Give(p, rest), 1n+f, cs, two, l)):
  match s:
    case (+ds, (+e, +q)):
      +m = List.length(&2, S.Entry, rest)
      +f8 = {first.of(p, f, h8) : Gc.Le(1n+f, 8n)}
      ((slot.move(bs, cs, two, l, Rec(f), S.Bytes(id), other(1n+p, f, Rec(f), bs, cs, two, l, h8, rec.small(f, f8), rec.off(1n+p, f), g), a), slot.move(ds, cs, two, l, Phase(f), 1, other(p, 1n+f, Phase(f), ds, cs, two, l, up.next(p, f, h8), pha.small(f, f8), pha.off(p, f), q), Wr.there(bs, 0, P.At(l, two, Phase(f)), 1, ds, e))),
        next(ds)(away(rest, 1n, f, 1n+f, bs, ds, two, l, f8, up.next(m, f, hj), Inr{K.le.refl(1n+f)}, one.mark(f, bs, ds, two, l, e), h))(q))

# LEMMA. The words after the marks are those of the entries, of which the first n are given
def give(n: Nat, es: T.Entries(), +f: Nat, +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +h8: Gc.Le(Nat.add(n, f), 8n), +hj: Gc.Le(Nat.add(List.length(&2, S.Entry, es), f), 8n), o: Openly(n, es), h: Held(es, f, bs, two, l), +g: Marks(n, f, bs, cs, two, l)) -> Held(Gv.Give(n, es), f, cs, two, l):
  match n es o h:
    case 0n +es0 _ h0:
      %K.some.inj(Mm.Buffers, bs, cs, g) : Held(es0, f, _, two, l)
      h0
    case 1n+(+p) Nil{} o0 _:
      Empty.absurd(Held(Gv.Give(1n+p, Nil{}), f, cs, two, l), o0)
    case 1n+(+p) Con{S.Entry{+id, +ob, S.Phase.open{}, +fs}, +rest} +o0 Tuple{Tuple{a, _}, +c}:
      give.step(p, id, rest, f, bs, cs, two, l, h8, hj, a, c, g, +ds => h1 => +q => give(p, rest, 1n+f, ds, cs, two, l, up.next(p, f, h8), up.next(List.length(&2, S.Entry, rest), f, hj), o0, h1, q), cut(Bt.Hold.go(bs, two, l, Phase(f), 1), p, f, two, l, cs, g))
    case 1n+(+p) Con{S.Entry{+id, +ob, S.Phase.given{}, +fs}, +rest} o0 _:
      Empty.absurd(Held(Gv.Give(1n+p, Con{S.Entry{id, ob, S.Phase.given{}, fs}, rest}), f, cs, two, l), o0)
    case 1n+(+p) Con{S.Entry{+id, +ob, S.Phase.self{+q}, +fs}, +rest} o0 _:
      Empty.absurd(Held(Gv.Give(1n+p, Con{S.Entry{id, ob, S.Phase.self{q}, fs}, rest}), f, cs, two, l), o0)
    case 1n+(+p) Con{S.Entry.closed{+w, +fs}, +rest} o0 _:
      Empty.absurd(Held(Gv.Give(1n+p, Con{S.Entry.closed{w, fs}, rest}), f, cs, two, l), o0)

# As the state says it
# --------------------

def next.word(+j: Nat, +c: Nat) -> {U32.add(Gr.U(Nat.add(c, Nat.double(j))), 2) == Gr.U(Nat.add(c, Nat.double(1n+j))) : U32}:
  %Gr.nat(Nat.add(c, Nat.double(j)), 2n) : {_ == Gr.U(Nat.add(c, Nat.double(1n+j))) : U32}
  %Li.lineq([c, Nat.double(j)], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.k{2n}, Li.Ex.v{1n}}}, Li.Ex.add{Li.Ex.add{Li.Ex.v{0n}, Li.Ex.v{1n}}, Li.Ex.k{2n}}, {==}) : {Gr.U(_) == Gr.U(Nat.add(c, Nat.double(1n+j))) : U32}
  {==}

def inc.word(+j: Nat) -> {U32.inc(Gr.U(Rec(j))) == Gr.U(Phase(j)) : U32}:
  Br.next(Rec(j))

def link.of(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +i: Nat, +w: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +e: {w == Gr.U(i) : U32}, h: S.Link.is(v, two, w, x)) -> Bt.Slot.is(bs, two, l, i, x):
  Sw.link.slot(bs, l, two, v, i, x, Ln.fits(two, sm), vw, (%e : S.Link.is(v, two, _, x); h))

def inc.of(+w: U32, +j: Nat, +e: {w == Gr.U(Rec(j)) : U32}) -> {U32.inc(w) == Gr.U(Phase(j)) : U32}:
  Equal.trans(U32, U32.inc(w), U32.inc(Gr.U(Rec(j))), Gr.U(Phase(j)), Equal.cong(U32, U32, z => U32.inc(z), w, Gr.U(Rec(j)), e), inc.word(j))

def two.of(+w: U32, +j: Nat, +e: {w == Gr.U(Rec(j)) : U32}) -> {U32.add(w, 2) == Gr.U(Rec(1n+j)) : U32}:
  Equal.trans(U32, U32.add(w, 2), U32.add(Gr.U(Rec(j)), 2), Gr.U(Rec(1n+j)), Equal.cong(U32, U32, z => U32.add(z, 2), w, Gr.U(Rec(j)), e), next.word(j, 64n))

def rec.low(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Li.Le(1n+Rec(j), 128n):
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{65n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (h, (h, Unit{})), {==})

def pha.low(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Li.Le(1n+Phase(j), 128n):
  Li.le([j], [Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}, Li.Two{Li.E.a{Li.E.k{1n}, Li.E.v{0n}}, Li.E.k{8n}}], Li.E.a{Li.E.k{66n}, Li.E.d{Li.E.v{0n}}}, Li.E.k{128n}, (h, (h, Unit{})), {==})

# the words of S.Offers.at are those of Held
def held.of(es: T.Entries(), +j: Nat, +w: U32, +bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +e: {w == Gr.U(Rec(j)) : U32}, h: S.Offers.at(es, v, two, w)) -> Held(es, j, bs, two, l):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a, b}, c}:
      ((link.of(bs, l, two, v, Rec(j), w, 0, sm, vw, e, a), link.of(bs, l, two, v, Phase(j), U32.inc(w), 4, sm, vw, inc.of(w, j, e), b)), held.of(rest, 1n+j, U32.add(w, 2), bs, l, two, v, sm, vw, two.of(w, j, e), c))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a, b}, c}:
      ((link.of(bs, l, two, v, Rec(j), w, S.Bytes(id), sm, vw, e, a), link.of(bs, l, two, v, Phase(j), U32.inc(w), S.Phase.number(p), sm, vw, inc.of(w, j, e), b)), held.of(rest, 1n+j, U32.add(w, 2), bs, l, two, v, sm, vw, two.of(w, j, e), c))

def of.link(+bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +i: Nat, +w: U32, +x: U32, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +hi: Li.Le(1n+i, 128n), +e: {w == Gr.U(i) : U32}, h: Bt.Slot.is(bs, two, l, i, x)) -> S.Link.is(v, two, w, x):
  %Equal.sym(U32, w, Gr.U(i), e) : S.Link.is(v, two, _, x)
  Sw.slot.link(bs, l, two, v, i, x, Ln.fits(two, sm), hi, vw, h)

def of.held(es: T.Entries(), +j: Nat, +w: U32, +bs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +hj: Gc.Le(Nat.add(List.length(&2, S.Entry, es), j), 8n), +e: {w == Gr.U(Rec(j)) : U32}, h: Held(es, j, bs, two, l)) -> S.Offers.at(es, v, two, w):
  match es h:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} Tuple{Tuple{a, b}, c}:
      +f8 = {first.of(List.length(&2, S.Entry, rest), j, hj) : Gc.Le(1n+j, 8n)}
      ((of.link(bs, l, two, v, Rec(j), w, 0, sm, vw, rec.low(j, f8), e, a), of.link(bs, l, two, v, Phase(j), U32.inc(w), 4, sm, vw, pha.low(j, f8), inc.of(w, j, e), b)), of.held(rest, 1n+j, U32.add(w, 2), bs, l, two, v, sm, vw, up.next(List.length(&2, S.Entry, rest), j, hj), two.of(w, j, e), c))
    case Con{S.Entry{+id, _, +p, _}, +rest} Tuple{Tuple{a, b}, c}:
      +f8 = {first.of(List.length(&2, S.Entry, rest), j, hj) : Gc.Le(1n+j, 8n)}
      ((of.link(bs, l, two, v, Rec(j), w, S.Bytes(id), sm, vw, rec.low(j, f8), e, a), of.link(bs, l, two, v, Phase(j), U32.inc(w), S.Phase.number(p), sm, vw, pha.low(j, f8), inc.of(w, j, e), b)), of.held(rest, 1n+j, U32.add(w, 2), bs, l, two, v, sm, vw, up.next(List.length(&2, S.Entry, rest), j, hj), two.of(w, j, e), c))

# With the entries before them
# ----------------------------

def On(xs: T.Entries(), ys: T.Entries()) -> T.Entries():
  List.append(&2, S.Entry, xs, ys)

def Len(xs: T.Entries()) -> Nat:
  List.length(&2, S.Entry, xs)

def con.nil(-G: Type, +x: Nat, +xs: T.Nats(), h: {Con{x, xs} == Nil{} : T.Nats()}) -> G:
  K.ft(G, Equal.cong(T.Nats(), Bool, z => Bool.not(Nat.is_eq(List.length(&2, Nat, z), 0n)), Con{x, xs}, Nil{}, h))

# no open one is among ds
def give.skip(n: Nat, ds: T.Entries(), +os: T.Entries(), +h: {S.Entries.open(ds) == Nil{} : T.Nats()}) -> {Gv.Give(n, On(ds, os)) == On(ds, Gv.Give(n, os)) : T.Entries()}:
  match n ds:
    case 0n _:
      {==}
    case 1n+(+p) Nil{}:
      {==}
    case 1n+(+p) Con{S.Entry{+id, +o, S.Phase.open{}, +fs}, +rest}:
      con.nil({Gv.Give(1n+p, On(Con{S.Entry{id, o, S.Phase.open{}, fs}, rest}, os)) == On(Con{S.Entry{id, o, S.Phase.open{}, fs}, rest}, Gv.Give(1n+p, os)) : T.Entries()}, id, S.Entries.open(rest), h)
    case 1n+(+p) Con{S.Entry{+id, +o, S.Phase.given{}, +fs}, +rest}:
      Equal.cong(T.Entries(), T.Entries(), z => Con{S.Entry{id, o, S.Phase.given{}, fs}, z}, Gv.Give(1n+p, On(rest, os)), On(rest, Gv.Give(1n+p, os)), give.skip(1n+p, rest, os, h))
    case 1n+(+p) Con{S.Entry{+id, +o, S.Phase.self{+q}, +fs}, +rest}:
      Equal.cong(T.Entries(), T.Entries(), z => Con{S.Entry{id, o, S.Phase.self{q}, fs}, z}, Gv.Give(1n+p, On(rest, os)), On(rest, Gv.Give(1n+p, os)), give.skip(1n+p, rest, os, h))
    case 1n+(+p) Con{S.Entry.closed{+g, +fs}, +rest}:
      Equal.cong(T.Entries(), T.Entries(), z => Con{S.Entry.closed{g, fs}, z}, Gv.Give(1n+p, On(rest, os)), On(rest, Gv.Give(1n+p, os)), give.skip(1n+p, rest, os, h))

def held.con(+x: S.Entry, +ds: T.Entries(), +os: T.Entries(), +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, -A: Data, a: A, h: Gc.And(Held(ds, 1n+j, bs, two, l), Held(os, Nat.add(Len(ds), 1n+j), bs, two, l))) -> Gc.And(Gc.And(A, Held(ds, 1n+j, bs, two, l)), Held(os, 1n+Nat.add(Len(ds), j), bs, two, l)):
  match h:
    case (b, c):
      ((a, b), (%K.add.succ(Len(ds), j) : Held(os, _, bs, two, l); c))

def held.cut(ds: T.Entries(), +os: T.Entries(), +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, h: Held(On(ds, os), j, bs, two, l)) -> Gc.And(Held(ds, j, bs, two, l), Held(os, Nat.add(Len(ds), j), bs, two, l)):
  match ds h:
    case Nil{} h0:
      (Unit{}, h0)
    case Con{S.Entry.closed{+g, +fs}, +rest} Tuple{a, b}:
      held.con(S.Entry.closed{g, fs}, rest, os, j, bs, two, l, Gc.And(Bt.Slot.is(bs, two, l, Rec(j), 0), Bt.Slot.is(bs, two, l, Phase(j), 4)), a, held.cut(rest, os, 1n+j, bs, two, l, b))
    case Con{S.Entry{+id, +o, +p, +fs}, +rest} Tuple{a, b}:
      held.con(S.Entry{id, o, p, fs}, rest, os, j, bs, two, l, Gc.And(Bt.Slot.is(bs, two, l, Rec(j), S.Bytes(id)), Bt.Slot.is(bs, two, l, Phase(j), S.Phase.number(p))), a, held.cut(rest, os, 1n+j, bs, two, l, b))

def held.join(ds: T.Entries(), +os: T.Entries(), +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, h: Held(ds, j, bs, two, l), g: Held(os, Nat.add(Len(ds), j), bs, two, l)) -> Held(On(ds, os), j, bs, two, l):
  match ds h:
    case Nil{} _:
      g
    case Con{S.Entry.closed{_, _}, +rest} Tuple{a, b}:
      (a, held.join(rest, os, 1n+j, bs, two, l, b, (%Equal.sym(Nat, Nat.add(Len(rest), 1n+j), 1n+Nat.add(Len(rest), j), K.add.succ(Len(rest), j)) : Held(os, _, bs, two, l); g)))
    case Con{S.Entry{_, _, _, _}, +rest} Tuple{a, b}:
      (a, held.join(rest, os, 1n+j, bs, two, l, b, (%Equal.sym(Nat, Nat.add(Len(rest), 1n+j), 1n+Nat.add(Len(rest), j), K.add.succ(Len(rest), j)) : Held(os, _, bs, two, l); g)))

# the entries es: ds are before the first one that may be on a board, and os the others. f: how many are before it, with the own work o
def Shape(+o: Nat, +es: T.Entries(), +f: Nat, +ds: T.Entries(), +os: T.Entries()) -> Data:
  Gc.And({es == On(ds, os) : T.Entries()}, Gc.And({S.Entries.open(ds) == Nil{} : T.Nats()}, Gc.And(N.Entries.wait(os), Gc.And(Gc.Le(Nat.add(o, Len(es)), 8n), {f == Nat.add(o, Len(ds)) : Nat}))))

# the first n of them, given, and the others
def Start(n: Nat, es: T.Entries()) -> T.Entries():
  match n es:
    case 0n _:
      Nil{}
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{e, rest}:
      Con{e, Start(p, rest)}

def Rest(n: Nat, es: T.Entries()) -> T.Entries():
  match n es:
    case 0n es0:
      es0
    case 1n+p Nil{}:
      Nil{}
    case 1n+p Con{_, rest}:
      Rest(p, rest)

def Parts(+n: Nat, +os: T.Entries()) -> Data:
  Gc.And({Gv.Give(n, os) == On(Start(n, Gv.Give(n, os)), Rest(n, os)) : T.Entries()}, Gc.And({S.Entries.open(Start(n, Gv.Give(n, os))) == Nil{} : T.Nats()}, Gc.And(N.Entries.wait(Rest(n, os)), {Len(Start(n, Gv.Give(n, os))) == n : Nat})))

def parts.con(+p: Nat, +rest: T.Entries(), +id: Nat, +o: S.Offer, +fs: S.Frames(), h: Parts(p, rest)) -> Parts(1n+p, Con{S.Entry{id, o, S.Phase.open{}, fs}, rest}):
  match h:
    case (+a, (b, (c, +d))):
      (Equal.cong(T.Entries(), T.Entries(), z => Con{S.Entry{id, o, S.Phase.given{}, fs}, z}, Gv.Give(p, rest), On(Start(p, Gv.Give(p, rest)), Rest(p, rest)), a), (b, (c, Equal.cong(Nat, Nat, z => 1n+z, Len(Start(p, Gv.Give(p, rest))), p, d))))

def parts(n: Nat, os: T.Entries(), w: N.Entries.wait(os), o: Openly(n, os)) -> Parts(n, os):
  match n os w o:
    case 0n _ w0 _:
      ({==}, ({==}, (w0, {==})))
    case 1n+(+p) Nil{} _ o0:
      Empty.absurd(Parts(1n+p, Nil{}), o0)
    case 1n+(+p) Con{S.Entry{+id, +ob, S.Phase.open{}, +fs}, +rest} w0 o0:
      parts.con(p, rest, id, ob, fs, parts(p, rest, w0, o0))
    case 1n+(+p) Con{S.Entry{+id, +ob, S.Phase.given{}, +fs}, +rest} _ o0:
      Empty.absurd(Parts(1n+p, Con{S.Entry{id, ob, S.Phase.given{}, fs}, rest}), o0)
    case 1n+(+p) Con{S.Entry{+id, +ob, S.Phase.self{+q}, +fs}, +rest} _ o0:
      Empty.absurd(Parts(1n+p, Con{S.Entry{id, ob, S.Phase.self{q}, fs}, rest}), o0)
    case 1n+(+p) Con{S.Entry.closed{+w1, +fs}, +rest} _ o0:
      Empty.absurd(Parts(1n+p, Con{S.Entry.closed{w1, fs}, rest}), o0)

# The board
# ---------

def add.word(+a: Nat, +b: Nat, +i: Nat, +e: {Gr.U(a) == Gr.U(b) : U32}) -> {Gr.U(Nat.add(i, a)) == Gr.U(Nat.add(i, b)) : U32}:
  Equal.trans(U32, Gr.U(Nat.add(i, a)), U32.add(Gr.U(i), Gr.U(a)), Gr.U(Nat.add(i, b)), Gr.nat(i, a), (%Equal.sym(U32, Gr.U(a), Gr.U(b), e) : {U32.add(Gr.U(i), _) == Gr.U(Nat.add(i, b)) : U32}; Equal.sym(U32, Gr.U(Nat.add(i, b)), U32.add(Gr.U(i), Gr.U(b)), Gr.nat(i, b))))

def twice.word(+a: Nat, +b: Nat, +e: {Gr.U(a) == Gr.U(b) : U32}) -> {Gr.U(Nat.double(a)) == Gr.U(Nat.double(b)) : U32}:
  %Equal.sym(Nat, Nat.double(a), Nat.add(a, a), No.twice(a)) : {Gr.U(_) == Gr.U(Nat.double(b)) : U32}
  %Equal.sym(Nat, Nat.double(b), Nat.add(b, b), No.twice(b)) : {Gr.U(Nat.add(a, a)) == Gr.U(_) : U32}
  Equal.trans(U32, Gr.U(Nat.add(a, a)), Gr.U(Nat.add(a, b)), Gr.U(Nat.add(b, b)), add.word(a, b, a, e), (%Equal.sym(Nat, Nat.add(a, b), Nat.add(b, a), K.add.comm(a, b)) : {Gr.U(_) == Gr.U(Nat.add(b, b)) : U32}; add.word(a, b, b, e)))

# the word 44 is a number of 32 bits, so the entries are found by its value
def rec.word(+i: Nat, +a: Nat, +b: Nat, +e: {Gr.U(a) == Gr.U(b) : U32}) -> {Gr.U(Nat.add(64n, Nat.double(Nat.add(i, a)))) == Gr.U(Rec(Nat.add(i, b))) : U32}:
  add.word(Nat.double(Nat.add(i, a)), Nat.double(Nat.add(i, b)), 64n, twice.word(Nat.add(i, a), Nat.add(i, b), add.word(a, b, i, e)))

# the records that the board shows are those of the entries
def recs(n: Nat, +i: Nat, +a: Nat, +f: Nat, +bs: Mm.Buffers, +l: Nat, +two: Nat, +b: Bool, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +e: {Gr.U(a) == Gr.U(f) : U32}, h: Le.Rows(n, i, a, v, two, b)) -> Some.recs(n, Nat.add(i, f), bs, two, l):
  match n h:
    case 0n _:
      Unit{}
    case 1n+(+p) Tuple{Tuple{+x, Tuple{c, Tuple{_, d}}}, more}:
      ((x, (link.of(bs, l, two, v, Rec(Nat.add(i, f)), Gr.U(Nat.add(64n, Nat.double(Nat.add(i, a)))), x, sm, vw, rec.word(i, a, f, e), c), d)), recs(p, 1n+i, a, f, bs, l, two, b, v, sm, vw, e, more))

# The lemma
# ---------

def len.on(xs: T.Entries(), +ys: T.Entries()) -> {Len(On(xs, ys)) == Nat.add(Len(xs), Len(ys)) : Nat}:
  match xs:
    case Nil{}:
      {==}
    case Con{_, +rest}:
      Equal.cong(Nat, Nat, z => 1n+z, Len(On(rest, ys)), Nat.add(Len(rest), Len(ys)), len.on(rest, ys))

def nats.nil(+xs: T.Nats(), +ys: T.Nats(), +e: {xs == Nil{} : T.Nats()}) -> {List.append(&2, Nat, xs, ys) == ys : T.Nats()}:
  %Equal.sym(T.Nats(), xs, Nil{}, e) : {List.append(&2, Nat, _, ys) == ys : T.Nats()}
  {==}

def open.on(xs: T.Entries(), +ys: T.Entries()) -> {S.Entries.open(On(xs, ys)) == List.append(&2, Nat, S.Entries.open(xs), S.Entries.open(ys)) : T.Nats()}:
  match xs:
    case Nil{}:
      {==}
    case Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest}:
      Equal.cong(T.Nats(), T.Nats(), z => Con{id, z}, S.Entries.open(On(rest, ys)), List.append(&2, Nat, S.Entries.open(rest), S.Entries.open(ys)), open.on(rest, ys))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest}:
      open.on(rest, ys)
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest}:
      open.on(rest, ys)
    case Con{S.Entry.closed{_, _}, +rest}:
      open.on(rest, ys)

def open.len(xs: T.Entries()) -> Gc.Le(List.length(&2, Nat, S.Entries.open(xs)), Len(xs)):
  match xs:
    case Nil{}:
      {==}
    case Con{S.Entry{+id, _, S.Phase.open{}, _}, +rest}:
      K.le.both(List.length(&2, Nat, S.Entries.open(rest)), Len(rest), open.len(rest))
    case Con{S.Entry{_, _, S.Phase.given{}, _}, +rest}:
      K.le.succ(List.length(&2, Nat, S.Entries.open(rest)), Len(rest), open.len(rest))
    case Con{S.Entry{_, _, S.Phase.self{_}, _}, +rest}:
      K.le.succ(List.length(&2, Nat, S.Entries.open(rest)), Len(rest), open.len(rest))
    case Con{S.Entry.closed{_, _}, +rest}:
      K.le.succ(List.length(&2, Nat, S.Entries.open(rest)), Len(rest), open.len(rest))

def few(+n: Nat, +ds: T.Entries(), +os: T.Entries(), +e: {S.Entries.open(ds) == Nil{} : T.Nats()}, h: Gc.Le(n, List.length(&2, Nat, S.Entries.open(On(ds, os))))) -> Gc.Le(n, Len(os)):
  K.le.trans(n, List.length(&2, Nat, S.Entries.open(os)), Len(os), (%nats.nil(S.Entries.open(ds), S.Entries.open(os), e) : Gc.Le(n, List.length(&2, Nat, _)); %open.on(ds, os) : Gc.Le(n, List.length(&2, Nat, _)); h), open.len(os))

# what the words of the slice say after the marks: the entries, and that word 44 counts those before the first one that may still be on a board, when it is f
def After(+o: Nat, +es: T.Entries(), +f: Nat, +cs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  Gc.And(Held(es, o, cs, two, l), Hp.Ex(T.Entries(), ds => Hp.Ex(T.Entries(), os => Shape(o, es, f, ds, os))))

def open.none(+xs: T.Entries(), +ys: T.Entries(), +a: {S.Entries.open(xs) == Nil{} : T.Nats()}, +b: {S.Entries.open(ys) == Nil{} : T.Nats()}) -> {S.Entries.open(On(xs, ys)) == Nil{} : T.Nats()}:
  Equal.trans(T.Nats(), S.Entries.open(On(xs, ys)), List.append(&2, Nat, S.Entries.open(xs), S.Entries.open(ys)), Nil{}, open.on(xs, ys), Equal.trans(T.Nats(), List.append(&2, Nat, S.Entries.open(xs), S.Entries.open(ys)), S.Entries.open(ys), Nil{}, nats.nil(S.Entries.open(xs), S.Entries.open(ys), a), b))

def shape(+n: Nat, +o: Nat, +ds: T.Entries(), +os: T.Entries(), +od: {S.Entries.open(ds) == Nil{} : T.Nats()}, +h8: Gc.Le(Nat.add(o, Nat.add(Len(ds), Len(os))), 8n), +q: {Gv.Give(n, os) == On(Start(n, Gv.Give(n, os)), Rest(n, os)) : T.Entries()}, +x: {S.Entries.open(Start(n, Gv.Give(n, os))) == Nil{} : T.Nats()}, y: N.Entries.wait(Rest(n, os)),
    +z: {Len(Start(n, Gv.Give(n, os))) == n : Nat}) -> Shape(o, On(ds, Gv.Give(n, os)), Nat.add(n, Nat.add(o, Len(ds))), On(ds, Start(n, Gv.Give(n, os))), Rest(n, os)):
  +gs = Gv.Give(n, os)
  +a = Start(n, gs)
  +b = Rest(n, os)
  (Equal.trans(T.Entries(), On(ds, gs), On(ds, On(a, b)), On(On(ds, a), b), Equal.cong(T.Entries(), T.Entries(), k => On(ds, k), gs, On(a, b), q), Equal.sym(T.Entries(), On(On(ds, a), b), On(ds, On(a, b)), K.app.assoc(S.Entry, ds, a, b))), (open.none(ds, a, od, x), (y,
    ((%Equal.sym(Nat, Len(On(ds, gs)), Nat.add(Len(ds), Len(gs)), len.on(ds, gs)) : Gc.Le(Nat.add(o, _), 8n); %Equal.sym(Nat, Len(gs), Len(os), Gv.give.len(n, os)) : Gc.Le(Nat.add(o, Nat.add(Len(ds), _)), 8n); h8),
      (%Equal.sym(Nat, Len(On(ds, a)), Nat.add(Len(ds), Len(a)), len.on(ds, a)) : {Nat.add(n, Nat.add(o, Len(ds))) == Nat.add(o, _) : Nat}; %Equal.sym(Nat, Len(a), n, z) : {Nat.add(n, Nat.add(o, Len(ds))) == Nat.add(o, Nat.add(Len(ds), _)) : Nat};
        Li.lineq([n, o, Len(ds)], Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.add{Li.Ex.v{2n}, Li.Ex.v{0n}}}, {==}))))))

def after(+n: Nat, +o: Nat, +ds: T.Entries(), +os: T.Entries(), +bs: Mm.Buffers, +cs: Mm.Buffers, +two: Nat, +l: Nat, +od: {S.Entries.open(ds) == Nil{} : T.Nats()}, +w: N.Entries.wait(os), +h8: Gc.Le(Nat.add(o, Nat.add(Len(ds), Len(os))), 8n), +le: Gc.Le(n, Len(os)), +op: Openly(n, os), h: Gc.And(Held(ds, o, bs, two, l), Held(os, Nat.add(Len(ds), o), bs, two, l)), +g: Marks(n, Nat.add(Len(ds), o), bs, cs, two, l), p: Parts(n, os)) -> After(o, Gv.Give(n, On(ds, os)), Nat.add(n, Nat.add(o, Len(ds))), cs, two, l):
  match h p:
    case Tuple{a, b} Tuple{+q, Tuple{+x, Tuple{y, +z}}}:
      +f = {Nat.add(Len(ds), o) : Nat}
      +gs = Gv.Give(n, os)
      +n8 = {Li.lin([o, Len(ds), Len(os), n], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{8n}}, Li.Hy{1n, Li.Ex.v{3n}, Li.Ex.v{2n}}], Li.Ex.add{Li.Ex.v{3n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Li.Ex.k{8n}, {==}, (h8, (le, {==}))) : Gc.Le(Nat.add(n, f), 8n)}
      +d8 = {Li.lin([o, Len(ds), Len(os)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}, Li.Ex.k{8n}, {==}, (h8, {==})) : Gc.Le(f, 8n)}
      +o8 = {Li.lin([o, Len(ds), Len(os)], [Li.Hy{1n, Li.Ex.add{Li.Ex.v{0n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{2n}}}, Li.Ex.k{8n}}], Li.Ex.add{Li.Ex.v{2n}, Li.Ex.add{Li.Ex.v{1n}, Li.Ex.v{0n}}}, Li.Ex.k{8n}, {==}, (h8, {==})) : Gc.Le(Nat.add(Len(os), f), 8n)}
      +sk = give.skip(n, ds, os, od)
      %Equal.sym(T.Entries(), Gv.Give(n, On(ds, os)), On(ds, gs), sk) : After(o, _, Nat.add(n, Nat.add(o, Len(ds))), cs, two, l)
      (held.join(ds, gs, o, cs, two, l, away(ds, n, f, o, bs, cs, two, l, n8, d8, Inl{K.le.refl(f)}, g, a), give(n, os, f, bs, cs, two, l, n8, o8, op, b, g)),
        (On(ds, Start(n, gs)), (Rest(n, os), shape(n, o, ds, os, od, h8, q, x, y, z))))

def opens(+n: Nat, +os: T.Entries(), +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +le: Gc.Le(n, Len(os)), w: N.Entries.wait(os), r: Some.recs(n, f, bs, two, l), +ds: T.Entries(), +o: Nat, h: Gc.And(Held(ds, o, bs, two, l), Held(os, f, bs, two, l))) -> Openly(n, os):
  match h:
    case (_, b):
      openly(n, os, f, bs, two, l, le, w, r, b)

def swap(+o: Nat, +ds: T.Entries()) -> {Nat.add(o, Len(ds)) == Nat.add(Len(ds), o) : Nat}:
  K.add.comm(o, Len(ds))

def marked.of(+n: Nat, +o: Nat, +ds: T.Entries(), +os: T.Entries(), +a: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +od: {S.Entries.open(ds) == Nil{} : T.Nats()}, +w: N.Entries.wait(os), +h8: Gc.Le(Nat.add(o, Len(On(ds, os))), 8n),
    +le: Gc.Le(n, Len(os)), +ea: {Gr.U(a) == Gr.U(Nat.add(o, Len(ds))) : U32}, rows: Le.Rows(n, 0n, a, v, two, b), h: S.Offers.at(On(ds, os), v, two, Gr.U(Rec(o))), +g: Marks(n, Nat.add(o, Len(ds)), bs, cs, two, l)) -> After(o, Gv.Give(n, On(ds, os)), Nat.add(n, Nat.add(o, Len(ds))), cs, two, l):
  +f = {Nat.add(Len(ds), o) : Nat}
  +hs = {held.cut(ds, os, o, bs, two, l, held.of(On(ds, os), o, Gr.U(Rec(o)), bs, l, two, v, sm, vw, {==}, h)) : Gc.And(Held(ds, o, bs, two, l), Held(os, f, bs, two, l))}
  +rs = {(%swap(o, ds) : Some.recs(n, _, bs, two, l); recs(n, 0n, a, Nat.add(o, Len(ds)), bs, l, two, b, v, sm, vw, ea, rows)) : Some.recs(n, f, bs, two, l)}
  +op = {opens(n, os, f, bs, two, l, le, w, rs, ds, o, hs) : Openly(n, os)}
  after(n, o, ds, os, bs, cs, two, l, od, w, (%len.on(ds, os) : Gc.Le(Nat.add(o, _), 8n); h8), le, op, hs, (%swap(o, ds) : Marks(n, _, bs, cs, two, l); g), parts(n, os, w, op))

# LEMMA. The marks of the lane l on its first n offers, in the words of the state: after them its entries are those with n offers given, and word 44 counts n more. a: the number that word 44 is, as Lined of ./lanes_lined.bend has it
def marked(+n: Nat, +o: Nat, +es: T.Entries(), +f: Nat, +a: Nat, +b: Bool, +bs: Mm.Buffers, +cs: Mm.Buffers, +l: Nat, +two: Nat, +v: Mm.Buffers, +sm: Sw.Small(two), +vw: S.View.of(bs, l, two, v), +le: Gc.Le(n, List.length(&2, Nat, S.Entries.open(es))), +ea: {Gr.U(a) == Gr.U(f) : U32}, rows: Le.Rows(n, 0n, a, v, two, b),
    h: S.Offers.at(es, v, two, Gr.U(Rec(o))), +g: Marks(n, f, bs, cs, two, l), s: Hp.Ex(T.Entries(), ds => Hp.Ex(T.Entries(), os => Shape(o, es, f, ds, os)))) -> After(o, Gv.Give(n, es), Nat.add(n, f), cs, two, l):
  match s:
    case (+ds, (+os, (+e, (+od, (+w, (+h8, +ef)))))):
      %Equal.sym(T.Entries(), es, On(ds, os), e) : After(o, Gv.Give(n, _), Nat.add(n, f), cs, two, l)
      %Equal.sym(Nat, f, Nat.add(o, Len(ds)), ef) : After(o, Gv.Give(n, On(ds, os)), Nat.add(n, _), cs, two, l)
      marked.of(n, o, ds, os, a, b, bs, cs, l, two, v, sm, vw, od, w, (%e : Gc.Le(Nat.add(o, Len(_)), 8n); h8), few(n, ds, os, od, (%e : Gc.Le(n, List.length(&2, Nat, S.Entries.open(_))); le)), (%ef : {Gr.U(a) == Gr.U(_) : U32}; ea), rows, (%e : S.Offers.at(_, v, two, Gr.U(Rec(o))); h), (%ef : Marks(n, _, bs, cs, two, l); g))
