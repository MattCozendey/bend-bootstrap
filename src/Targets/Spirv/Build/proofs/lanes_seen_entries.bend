# What a lane reads of its entries
# ================================
#
# At the decision a lane looks at 8 places for entries: at the record, at the phase, and at what the record says in the bank of this dispatch (Seens). Here these words come from the state: the entries of its task are in the first
# places, the words of the others are any, and a record that says 2 is of an offer with a value (Reads of ./lanes_heard.bend).

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/lin.bend as Li
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/double.bend as Dou
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Compiler/Runtime/impl.bend as Rt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Model/proofs/up.bend as Up
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Machine/proofs/operand.bend as O
import ../../Machine/proofs/slot_view.bend as Sw
import ../../Machine/proofs/slice_view.bend as Sv
import ../../Machine/proofs/board_text.bend as Bt
import ../../Machine/proofs/find.bend as Fi
import ../../Machine/proofs/search.bend as Se
import ../../Machine/proofs/decide_text.bend as D
import ../../Link/proofs/state.bend as Ls
import ../../Link/proofs/refs.bend as Rf
import ../../Link/proofs/boot.bend as Bo
import ../../Link/proofs/frames.bend as Fm
import ../../Link/proofs/writes.bend as Wr
import ./lanes_state.bend as S
import ./lanes_apart.bend as Ap
import ./lanes_now.bend as N
import ./lanes_taken.bend as T
import ./lanes_make_numbers.bend as Mn
import ./lanes_make_places.bend as Mp
import ./lanes_lists.bend as Li2
import ./lanes_marks_shown.bend as Mk
import ./lanes_heard.bend as He
import ./lanes_counted.bend as Co
import ./lanes_counted_proof.bend as Cp

# A word of a record
# ------------------

# in words of 32 bits
def At(+id: Nat, +q: Nat) -> Nat:
  Nat.add(q, Nat.double(id))

# the record id is in a memory of m pages: 6 words of 64 bits
def In(+id: Nat, +m: Nat) -> Data:
  Gc.Le(Nat.add(6n, id), Mn.T(13n, m))

def below(+id: Nat, +q: Nat, +m: Nat, +hq: Gc.Le(q, 11n), +h: In(id, m)) -> Gc.Le(1n+At(id, q), Mn.T(14n, m)):
  %Q.times2.out(13n, m) : Gc.Le(1n+At(id, q), _)
  Li.le([id, q, Mn.T(13n, m)], [Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.a{Li.E.k{6n}, Li.E.v{0n}}, Li.E.v{2n}}, Li.Two{Li.E.v{1n}, Li.E.k{11n}}], Li.E.a{Li.E.k{1n}, Li.E.a{Li.E.v{1n}, Li.E.d{Li.E.v{0n}}}}, Li.E.d{Li.E.v{2n}}, (h, (h, (hq, Unit{}))), {==})

# 65536 pages have 2^30 words
def pages.le(+m: Nat, +c: Nat, +e: {1n+c == Mn.T(16n, 1n) : Nat}, +hm: Gc.Le(m, c)) -> Gc.Le(Mn.T(14n, m), Mn.T(30n, 1n)):
  %Mn.twice.up(14n, 16n, 1n) : Gc.Le(Mn.T(14n, m), _)
  Dou.times2.le(14n, m, Mn.T(16n, 1n), (%e : Gc.Le(m, _); K.le.succ(m, c, hm)))

def fits30(+x: Nat, +m: Nat, +h: Gc.Le(1n+x, Mn.T(14n, m)), +hm: Gc.Le(m, U32.to_nat(65535))) -> {Nu.fits(Nm.n30(), x) == True{} : Bool}:
  Wr.lt.fits.of(Nm.n30(), x, K.le.trans(1n+x, Mn.T(14n, m), Mn.T(30n, 1n), h, pages.le(m, U32.to_nat(65535), Mn.most(), hm)))

def fits32(+x: Nat, +h: {Nu.fits(Nm.n30(), x) == True{} : Bool}) -> {Nu.fits(Nm.n32(), x) == True{} : Bool}:
  Nu.fits.more(Nm.n30(), 2n, x, h)

def word.in(+bs: Mm.Buffers, +i: U32, +n: U32, sz: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, a: {U32.is_lt(i, 1073741824) == True{} : Bool}, b: {U32.is_lt(i, n) == True{} : Bool}) -> Sigma<&2, &2, U32, y => {Me.Read(bs, 1, i) == Some{y} : Maybe<&2, U32>}>:
  Sw.has.there(Mm.Buffers.at(bs, 1), i, n, sz, K.and.i(U32.is_lt(i, 1073741824), U32.is_lt(i, n), a, b))

def has.word(+bs: Mm.Buffers, +x: Nat, +n: U32, +y: Nat, +sz: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, +en: {n == Gr.U(y) : U32}, +h: Gc.Le(1n+x, y), +f: {Nu.fits(Nm.n30(), x) == True{} : Bool}, +g: {Nu.fits(Nm.n32(), y) == True{} : Bool}) -> Sigma<&2, &2, U32, z => {Me.Read(bs, 1, Gr.U(x)) == Some{z} : Maybe<&2, U32>}>:
  word.in(bs, Gr.U(x), n, sz, Fm.lt.pow30(x, f), (%Equal.sym(U32, n, Gr.U(y), en) : {U32.is_lt(Gr.U(x), _) == True{} : Bool}; Sv.u.lt(x, y, fits32(x, f), g, K.le.lt(x, y, h))))

def word.at(+bs: Mm.Buffers, +id: Nat, +q: Nat, +n: U32, +m: Nat, +sz: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, +en: {n == Gr.U(Mn.T(14n, m)) : U32}, +hm: Gc.Le(m, U32.to_nat(65535)), +hq: Gc.Le(q, 11n), +h: Gc.Le(Nat.add(6n, id), U32.to_nat(U32.shrn(n, 1n)))) -> Sigma<&2, &2, U32, y => {Me.Read(bs, 1, Gr.U(At(id, q))) == Some{y} : Maybe<&2, U32>}>:
  +g = {Li2.fits14(m, hm) : Mn.Fits(Mn.T(14n, m))}
  +i = {K.le.trans(Nat.add(6n, id), U32.to_nat(U32.shrn(n, 1n)), Mn.T(13n, m), h, (%Equal.sym(U32, U32.shrn(n, 1n), Gr.U(Mn.T(13n, m)), Li2.shift(n, m, en, g)) : Gc.Le(U32.to_nat(_), Mn.T(13n, m)); Li2.number.le(Mn.T(13n, m)))) : In(id, m)}
  +x = {below(id, q, m, hq, i) : Gc.Le(1n+At(id, q), Mn.T(14n, m))}
  has.word(bs, At(id, q), n, Mn.T(14n, m), sz, en, x, fits30(At(id, q), m, x, hm), g)

# LEMMA. Each word of a record in the memory has a value
def word(+bs: Mm.Buffers, +id: Nat, +q: Nat, +n: U32, +sz: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, pg: Up.Paged(n), +hq: Gc.Le(q, 11n), +h: Gc.Le(Nat.add(6n, id), U32.to_nat(U32.shrn(n, 1n)))) -> Sigma<&2, &2, U32, y => {Me.Read(bs, 1, Gr.U(At(id, q))) == Some{y} : Maybe<&2, U32>}>:
  match pg:
    case (+l, +e):
      word.at(bs, id, q, n, U32.to_nat(U32.div(n, 16384)), sz, Li2.pages(n, U32.div(n, 16384), l, e), Li2.most(U32.div(n, 16384), l), hq, h)

def number(+id: Nat, +q: Nat) -> {U32.add(Gr.U(Nat.double(id)), Gr.U(q)) == Gr.U(At(id, q)) : U32}:
  Equal.trans(U32, U32.add(Gr.U(Nat.double(id)), Gr.U(q)), U32.add(Gr.U(q), Gr.U(Nat.double(id))), Gr.U(At(id, q)), Gr.comm(Gr.U(Nat.double(id)), Gr.U(q)), Equal.sym(U32, Gr.U(At(id, q)), U32.add(Gr.U(q), Gr.U(Nat.double(id))), Gr.nat(q, Nat.double(id))))

# as the state finds it
def note(+id: Nat, +q: Nat) -> {U32.add(Ls.At(id), Gr.U(q)) == Gr.U(At(id, q)) : U32}:
  %Equal.sym(U32, U32.from_nat(id), Gr.U(id), Nu.u32.from(id)) : {U32.add(O.Left(_, 1n), Gr.U(q)) == Gr.U(At(id, q)) : U32}
  %Equal.sym(U32, O.Left(Gr.U(id), 1n), Gr.U(Mn.T(1n, id)), Mn.left(1n, id)) : {U32.add(_, Gr.U(q)) == Gr.U(At(id, q)) : U32}
  number(id, q)

# and as the lane does, from the address in bytes
def address(+id: Nat, +nr: Mn.Near(id)) -> {O.Right(S.Bytes(id), 2n) == Gr.U(Nat.double(id)) : U32}:
  %Equal.sym(U32, S.Bytes(id), Gr.U(Mn.T(3n, id)), Mn.bytes(id)) : {O.Right(_, 2n) == Gr.U(Nat.double(id)) : U32}
  %Equal.sym(U32, O.Right(Gr.U(Mn.T(3n, id)), 2n), Gr.U(Q.halved(2n, Mn.T(3n, id))), Mn.right(2n, Mn.T(3n, id), Mp.fits8(id, nr))) : {_ == Gr.U(Nat.double(id)) : U32}
  %Equal.sym(Nat, Q.halved(2n, Mn.T(3n, id)), Nat.double(id), Rf.halved2.times2_3(id)) : {Gr.U(_) == Gr.U(Nat.double(id)) : U32}
  {==}

# the word that says in the bank b whether there is a value
def Told.at(b: Bool) -> Nat:
  match b:
    case False{}:
      2n
    case True{}:
      3n

def told(b: Bool, +id: Nat, +nr: Mn.Near(id)) -> {U32.add(O.Right(S.Bytes(id), 2n), U32.add(2, Me.Bit(b))) == Gr.U(At(id, Told.at(b))) : U32}:
  match b:
    case False{}:
      %Equal.sym(U32, O.Right(S.Bytes(id), 2n), Gr.U(Nat.double(id)), address(id, nr)) : {U32.add(_, 2) == Gr.U(At(id, 2n)) : U32}
      number(id, 2n)
    case True{}:
      %Equal.sym(U32, O.Right(S.Bytes(id), 2n), Gr.U(Nat.double(id)), address(id, nr)) : {U32.add(_, 3) == Gr.U(At(id, 3n)) : U32}
      number(id, 3n)

def not.two(+x: U32, h: Gc.Alt({x == 0 : U32}, {x == 3 : U32})) -> {U32.is_eq(x, 2) == False{} : Bool}:
  match h:
    case Inl{+e}:
      %Equal.sym(U32, x, 0, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}
    case Inr{+e}:
      %Equal.sym(U32, x, 3, e) : {U32.is_eq(_, 2) == False{} : Bool}
      {==}

def quiet.if(z: Bool, +bs: Mm.Buffers, +id: Nat, +q: Nat, +y: U32, +ez: {U32.is_eq(y, 2) == z : Bool}, +r: {Me.Read(bs, 1, Gr.U(At(id, q))) == Some{y} : Maybe<&2, U32>}, h: N.Word.quiet(bs, id, Gr.U(q))) -> {z == False{} : Bool}:
  match h:
    case (+x, (+a, +c)):
      +e = {K.some.inj(U32, x, y, Equal.trans(Maybe<&2, U32>, Some{x}, Me.Read(bs, 1, Gr.U(At(id, q))), Some{y}, Equal.sym(Maybe<&2, U32>, Me.Read(bs, 1, Gr.U(At(id, q))), Some{x}, (%note(id, q) : {Me.Read(bs, 1, _) == Some{x} : Maybe<&2, U32>}; a)), r)) : {x == y : U32}}
      Equal.trans(Bool, z, U32.is_eq(y, 2), False{}, Equal.sym(Bool, U32.is_eq(y, 2), z, ez), (%e : {U32.is_eq(_, 2) == False{} : Bool}; not.two(x, c)))

def one.quiet(b: Bool, +bs: Mm.Buffers, +id: Nat, h: N.Record.quiet(bs, id)) -> N.Word.quiet(bs, id, Gr.U(Told.at(b))):
  match b h:
    case False{} Tuple{x, _}:
      x
    case True{} Tuple{_, y}:
      y

# LEMMA. When the record says 2, the offer has a value
def value(+b: Bool, +bs: Mm.Buffers, +id: Nat, +vs: T.Nats(), +y: U32, +r: {Me.Read(bs, 1, Gr.U(At(id, Told.at(b)))) == Some{y} : Maybe<&2, U32>}, h: Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id))) -> Gc.Alt({U32.is_eq(y, 2) == False{} : Bool}, S.Yes(S.Nats.has(vs, id))):
  match h:
    case Inl{a}:
      Inr{a}
    case Inr{a}:
      Inl{quiet.if(U32.is_eq(y, 2), bs, id, Told.at(b), y, {==}, r, one.quiet(b, bs, id, a))}

# The places for entries
# ----------------------

# k places from the place j on: the words of the slice of the lane l, and what the records of taken entries say in the bank b
def Seens(k: Nat, +j: Nat, xs: List<&2, D.Seen>, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +fc: U32) -> Data:
  match k xs:
    case 0n Nil{}:
      Unit
    case 1n+p Con{D.Seen{+r, +q, +v}, more}:
      Gc.And(Gc.And(Bt.Slot.is(bs, two, l, Mk.Rec(j), r), Gc.And(Bt.Slot.is(bs, two, l, Mk.Phase(j), q), D.Told(bs, b, fc, j, r, q, v))), Seens(p, 1n+j, more, bs, two, l, b, fc))
    case _ _:
      Empty

# each word of these places has a value
def Theres(k: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat) -> Data:
  match k:
    case 0n:
      Unit
    case 1n+p:
      Gc.And(Gc.And(Hp.Ex(U32, x => Bt.Slot.is(bs, two, l, Mk.Rec(j), x)), Hp.Ex(U32, x => Bt.Slot.is(bs, two, l, Mk.Phase(j), x))), Theres(p, 1n+j, bs, two, l))

def Known(+id: Nat, +bs: Mm.Buffers, +vs: T.Nats()) -> Data:
  Gc.And(Mn.Near(id), Gc.And(Gc.And(Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, 2n))) == Some{y} : Maybe<&2, U32>}), Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, 3n))) == Some{y} : Maybe<&2, U32>})), Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id))))

# what is known of the offers of the entries: the record is in the memory, and it says 2 only with a value
def Knowns(es: T.Entries(), +bs: Mm.Buffers, +vs: T.Nats()) -> Data:
  match es:
    case Nil{}:
      Unit
    case Con{S.Entry.closed{_, _}, rest}:
      Knowns(rest, bs, vs)
    case Con{S.Entry{+id, _, _, _}, rest}:
      Gc.And(Known(id, bs, vs), Knowns(rest, bs, vs))

def Both(+xs: List<&2, D.Seen>, +es: T.Entries(), +k: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +fc: U32, +vs: T.Nats()) -> Data:
  Gc.And(Seens(k, j, xs, bs, two, l, b, fc), He.Reads(xs, es, j, fc, vs))

def Some.seen(+es: T.Entries(), +k: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +fc: U32, +vs: T.Nats()) -> Data:
  Hp.Ex(List<&2, D.Seen>, xs => Both(xs, es, k, j, bs, two, l, b, fc, vs))

# a place at which the lane does not look for a value
def and.no(a: Bool, +b: Bool, +c: Bool, h: {a == False{} : Bool}) -> {(a && b) && c == False{} : Bool}:
  match a:
    case True{}:
      K.ft({(True{} && b) && c == False{} : Bool}, h)
    case False{}:
      {==}

def not.taken(+j: Nat, +fc: U32, +r: U32, +q: U32, +v: U32, +h: {D.Taken(U32.from_nat(j), fc, r, q) == False{} : Bool}) -> {He.Hits(j, fc, D.Seen{r, q, v}) == False{} : Bool}:
  %Equal.sym(Bool, D.Taken(U32.from_nat(j), fc, r, q), False{}, h) : {_ && U32.is_eq(v, 2) == False{} : Bool}
  {==}

def con.idle(+p: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +fc: U32, +vs: T.Nats(), +r: U32, +q: U32, +a: Bt.Slot.is(bs, two, l, Mk.Rec(j), r), +c: Bt.Slot.is(bs, two, l, Mk.Phase(j), q), +t: {D.Taken(U32.from_nat(j), fc, r, q) == False{} : Bool}, h: Some.seen(Nil{}, p, 1n+j, bs, two, l, b, fc, vs)) -> Some.seen(Nil{}, 1n+p, j, bs, two, l, b, fc, vs):
  match h:
    case (+xs, (d, f)):
      (Con{D.Seen{r, q, 0}, xs}, (((a, (c, Inl{t})), d), (not.taken(j, fc, r, q, 0, t), f)))

def con.entry(+e: S.Entry, +rest: T.Entries(), +p: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +fc: U32, +vs: T.Nats(), +r: U32, +q: U32, +v: U32, +a: Bt.Slot.is(bs, two, l, Mk.Rec(j), r), +c: Bt.Slot.is(bs, two, l, Mk.Phase(j), q), +t: D.Told(bs, b, fc, j, r, q, v), +g: He.Fits(e, He.Hits(j, fc, D.Seen{r, q, v}), vs), h: Some.seen(rest, p, 1n+j, bs, two, l, b, fc, vs)) ->
    Some.seen(Con{e, rest}, 1n+p, j, bs, two, l, b, fc, vs):
  match h:
    case (+xs, (d, f)):
      (Con{D.Seen{r, q, v}, xs}, (((a, (c, t)), d), (g, f)))

def le.not(f: Nat, j: Nat, h: Gc.Le(f, j)) -> {Nat.is_lt(j, f) == False{} : Bool}:
  match f j:
    case 0n 0n:
      {==}
    case 0n 1n+_:
      {==}
    case 1n+(+p) 0n:
      K.ff({Nat.is_lt(0n, 1n+p) == False{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      le.not(p, q, h)

# the entry j is not one of the first f
def far(+j: Nat, +f: Nat, +sj: Se.Small(j), +sf: Se.Small(f), +h: Gc.Le(f, j)) -> {U32.is_lt(U32.from_nat(j), Gr.U(f)) == False{} : Bool}:
  %Equal.sym(U32, U32.from_nat(j), Gr.U(j), Nu.u32.from(j)) : {U32.is_lt(_, Gr.U(f)) == False{} : Bool}
  %Equal.sym(Bool, U32.is_lt(Gr.U(j), Gr.U(f)), Nat.is_lt(j, f), Fi.lt.small(j, f, sj, sf)) : {_ == False{} : Bool}
  le.not(f, j, h)


def and.first(a: Bool, +b: Bool, h: {a == False{} : Bool}) -> {a && b == False{} : Bool}:
  match a:
    case True{}:
      K.ft({True{} && b == False{} : Bool}, h)
    case False{}:
      {==}

def and.none(a: Bool) -> {a && False{} == False{} : Bool}:
  match a:
    case True{}:
      {==}
    case False{}:
      {==}

def no.record(+j: Nat, +fc: U32, +q: U32) -> {D.Taken(U32.from_nat(j), fc, 0, q) == False{} : Bool}:
  and.none(U32.is_lt(U32.from_nat(j), fc))

def hit(+j: Nat, +fc: U32, +r: U32, +q: U32, +v: U32, -A: Data, h: Gc.Alt({U32.is_eq(v, 2) == False{} : Bool}, A)) -> Gc.Alt({He.Hits(j, fc, D.Seen{r, q, v}) == False{} : Bool}, A):
  match h:
    case Inl{+a}:
      Inl{(%Equal.sym(Bool, U32.is_eq(v, 2), False{}, a) : {D.Taken(U32.from_nat(j), fc, r, q) && _ == False{} : Bool}; and.none(D.Taken(U32.from_nat(j), fc, r, q)))}
    case Inr{a}:
      Inr{a}

def said(b: Bool, +bs: Mm.Buffers, +id: Nat, h: Gc.And(Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, 2n))) == Some{y} : Maybe<&2, U32>}), Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, 3n))) == Some{y} : Maybe<&2, U32>}))) -> Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, Told.at(b)))) == Some{y} : Maybe<&2, U32>}):
  match b h:
    case False{} Tuple{x, _}:
      x
    case True{} Tuple{_, y}:
      y

def entry(+id: Nat, +o: S.Offer, +ph: S.Phase, +fs: S.Frames(), +rest: T.Entries(), +p: Nat, +j: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +fc: U32, +vs: T.Nats(), +a: Bt.Slot.is(bs, two, l, Mk.Rec(j), S.Bytes(id)), +c: Bt.Slot.is(bs, two, l, Mk.Phase(j), S.Phase.number(ph)), +nr: Mn.Near(id), +kn: Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id)),
    h: Some.seen(rest, p, 1n+j, bs, two, l, b, fc, vs), y: Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, Told.at(b)))) == Some{y} : Maybe<&2, U32>})) -> Some.seen(Con{S.Entry{id, o, ph, fs}, rest}, 1n+p, j, bs, two, l, b, fc, vs):
  match y:
    case (+v, +e):
      con.entry(S.Entry{id, o, ph, fs}, rest, p, j, bs, two, l, b, fc, vs, S.Bytes(id), S.Phase.number(ph), v, a, c, Inr{(%Equal.sym(U32, U32.add(O.Right(S.Bytes(id), 2n), U32.add(2, Me.Bit(b))), Gr.U(At(id, Told.at(b))), told(b, id, nr)) : {Me.Read(bs, 1, _) == Some{v} : Maybe<&2, U32>}; e)},
        hit(j, fc, S.Bytes(id), S.Phase.number(ph), v, S.Yes(S.Nats.has(vs, id)), value(b, bs, id, vs, v, e, kn)), h)

def up.far(+f: Nat, +m: Nat, +j: Nat, h: Gc.Le(f, Nat.add(1n+m, j))) -> Gc.Le(f, Nat.add(m, 1n+j)):
  %Equal.sym(Nat, Nat.add(m, 1n+j), 1n+Nat.add(m, j), K.add.succ(m, j)) : Gc.Le(f, _)
  h

def small(+j: Nat, +h: Gc.Le(1n+j, 8n)) -> Se.Small(j):
  K.le.trans(j, 8n, 448n, K.le.trans(j, 1n+j, 8n, K.le.succ(j, j, K.le.refl(j)), h), {==})

# LEMMA. What the lane reads of k places from j on. es: the entries of its task from the number j on. f: how many entries are offered, all of them among these or before
def seens(k: Nat, es: T.Entries(), +j: Nat, +f: Nat, +bs: Mm.Buffers, +two: Nat, +l: Nat, +b: Bool, +vs: T.Nats(), +h8: Gc.Le(Nat.add(k, j), 8n), +sf: Se.Small(f), +hf: Gc.Le(f, Nat.add(He.Len(es), j)), t: Theres(k, j, bs, two, l), h: Mk.Held(es, j, bs, two, l), kn: Knowns(es, bs, vs)) -> Some.seen(es, k, j, bs, two, l, b, Gr.U(f), vs):
  match k es t h kn:
    case 0n +es0 _ _ _:
      (Nil{}, (Unit{}, Unit{}))
    case 1n+(+p) Nil{} Tuple{Tuple{Tuple{+r, +a}, Tuple{+q, +c}}, more} _ _:
      con.idle(p, j, bs, two, l, b, Gr.U(f), vs, r, q, a, c, and.first(U32.is_lt(U32.from_nat(j), Gr.U(f)), U32.is_ne(r, 0) && U32.is_ne(q, 3), far(j, f, small(j, He.here(p, j, h8)), sf, hf)),
        seens(p, Nil{}, 1n+j, f, bs, two, l, b, vs, He.up.next(p, j, h8), sf, K.le.succ(f, j, hf), more, Unit{}, Unit{}))
    case 1n+(+p) Con{S.Entry.closed{+g, +fs}, +rest} Tuple{_, more} Tuple{Tuple{+a, +c}, d} kn0:
      con.entry(S.Entry.closed{g, fs}, rest, p, j, bs, two, l, b, Gr.U(f), vs, 0, 4, 0, a, c, Inl{no.record(j, Gr.U(f), 4)}, not.taken(j, Gr.U(f), 0, 4, 0, no.record(j, Gr.U(f), 4)),
        seens(p, rest, 1n+j, f, bs, two, l, b, vs, He.up.next(p, j, h8), sf, up.far(f, He.Len(rest), j, hf), more, d, kn0))
    case 1n+(+p) Con{S.Entry{+id, +o, +ph, +fs}, +rest} Tuple{_, more} Tuple{Tuple{+a, +c}, d} Tuple{Tuple{+nr, Tuple{ys, +kq}}, kn0}:
      entry(id, o, ph, fs, rest, p, j, bs, two, l, b, Gr.U(f), vs, a, c, nr, kq, seens(p, rest, 1n+j, f, bs, two, l, b, vs, He.up.next(p, j, h8), sf, up.far(f, He.Len(rest), j, hf), more, d, kn0), said(b, bs, id, ys))

# From the state
# --------------

def In.memory(+id: Nat, +bs: Mm.Buffers) -> Data:
  Hp.Ex(U32, n => Gc.And({W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, Gc.And(Up.Paged(n), Gc.Le(Nat.add(6n, id), U32.to_nat(U32.shrn(n, 1n))))))

def in.size(+id: Nat, +n: U32, +m: U32, +bs: Mm.Buffers, +ns: List<&2, Gc.Spot>, +e: {W.Size(bs, 1) == Some{n} : Maybe<&2, U32>}, +f: {W.Size(bs, 1) == Some{m} : Maybe<&2, U32>}, wh: Up.Paged(m), w: Ap.Within(ns, 0n, U32.to_nat(U32.shrn(n, 1n))), h: Gc.Spots.has(ns, id, S.Record.words())) -> In.memory(id, bs):
  (n, (e, ((%K.some.inj(U32, m, n, Equal.trans(Maybe<&2, U32>, Some{m}, W.Size(bs, 1), Some{n}, Equal.sym(Maybe<&2, U32>, W.Size(bs, 1), Some{m}, f), e)) : Up.Paged(_); wh), Li2.within.has(ns, id, S.Record.words(), 0n, U32.to_nat(U32.shrn(n, 1n)), w, h))))

# the record of an offer that counts is in the memory
def in.memory(+a: S.All, cs: S.Cells, +y: Rt.Layout, +bs: Mm.Buffers, +id: Nat, h: Cp.Notes(a, cs, y, bs), i: S.Yes(S.Nats.has(N.Numbers(a), id))) -> In.memory(id, bs):
  match cs h:
    case S.Cells{_, +shown, +notes, +ss} Tuple{no, Tuple{Tuple{_, Tuple{+n, Tuple{+e, w}}}, Tuple{+m, Tuple{+f, wh}}}}:
      in.size(id, n, m, bs, notes, e, f, wh, Cp.middle(shown, notes, S.Spaces.spans(ss, y), U32.to_nat(U32.shrn(n, 1n)), Li2.within.app(shown, List.append(&2, Gc.Spot, notes, S.Spaces.spans(ss, y)), 0n, U32.to_nat(U32.shrn(n, 1n)), w)),
        Cp.noted.at(N.Numbers(a), id, notes, no, i))

def some.of(+bs: Mm.Buffers, +id: Nat, +q: Nat, h: Sigma<&2, &2, U32, y => {Me.Read(bs, 1, Gr.U(At(id, q))) == Some{y} : Maybe<&2, U32>}>) -> Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, q))) == Some{y} : Maybe<&2, U32>}):
  h

def some.word(+bs: Mm.Buffers, +id: Nat, +q: Nat, +hq: Gc.Le(q, 11n), h: In.memory(id, bs)) -> Hp.Ex(U32, y => {Me.Read(bs, 1, Gr.U(At(id, q))) == Some{y} : Maybe<&2, U32>}):
  match h:
    case (+n, (+e, (+pg, +l))):
      some.of(bs, id, q, word(bs, id, q, n, e, pg, hq, l))

def quiet.at(c: Bool, +x: Nat, +id: Nat, +vs: T.Nats(), +bs: Mm.Buffers, +r: Bool, +e: {Nat.is_eq(id, x) == c : Bool}, a: Gc.Alt(S.Yes(S.Nats.has(vs, x)), N.Record.quiet(bs, x)), i: S.Yes(Bool.or(c, r)), f: S.Yes(r) -> Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id))) -> Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id)):
  match c:
    case True{}:
      %Equal.sym(Nat, id, x, K.eq.nat(id, x, e)) : Gc.Alt(S.Yes(S.Nats.has(vs, _)), N.Record.quiet(bs, _))
      a
    case False{}:
      f(i)

def quiet.of(ids: T.Nats(), +id: Nat, +vs: T.Nats(), +bs: Mm.Buffers, h: N.Records.quiet(ids, vs, bs), i: S.Yes(S.Nats.has(ids, id))) -> Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id)):
  match ids h:
    case Nil{} _:
      K.ff(Gc.Alt(S.Yes(S.Nats.has(vs, id)), N.Record.quiet(bs, id)), i)
    case Con{+x, +rest} Tuple{Tuple{a, _}, +b}:
      quiet.at(Nat.is_eq(id, x), x, id, vs, bs, S.Nats.has(rest, id), {==}, a, i, z => quiet.of(rest, id, vs, bs, b, z))

# LEMMA. es: entries whose offers somebody wants
def knowns(es: T.Entries(), +a: S.All, +cs: S.Cells, +y: Rt.Layout, +bs: Mm.Buffers, +vs: T.Nats(), +nt: Cp.Notes(a, cs, y, bs), +q: N.Records.quiet(S.Tasks.wants(N.All.tasks(a)), vs, bs), i: Cp.Subs(S.Entries.ids(es), S.Tasks.wants(N.All.tasks(a)))) -> Knowns(es, bs, vs):
  match es i:
    case Nil{} _:
      Unit{}
    case Con{S.Entry.closed{_, _}, +rest} i0:
      knowns(rest, a, cs, y, bs, vs, nt, q, i0)
    case Con{S.Entry{+id, _, _, _}, +rest} Tuple{+h, more}:
      +m = {in.memory(a, cs, y, bs, id, nt, Cp.number.wants(a, id, h)) : In.memory(id, bs)}
      ((Cp.less.near(id, Cp.near(a, cs, y, bs, id, nt, Cp.number.wants(a, id, h))), ((some.word(bs, id, 2n, {==}, m), some.word(bs, id, 3n, {==}, m)), quiet.of(S.Tasks.wants(N.All.tasks(a)), id, vs, bs, q, h))), knowns(rest, a, cs, y, bs, vs, nt, q, more))
