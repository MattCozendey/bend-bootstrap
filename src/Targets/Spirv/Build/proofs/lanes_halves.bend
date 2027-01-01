# The half that a lane owes is in no other word
# =============================================
#
# A lane writes the half i0 of the record id0 that it owes (Debt). LEMMA apart: what any lane says of a half that it owes is of another record, or it is the same half of this one. It follows from Sole of ./lanes_sole.bend.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/numop.bend as Qo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S
import ./lanes_sole.bend as So
import ./lanes_sole_law.bend as Ol
import ./lanes_sole_words.bend as Os
import ./lanes_rest_echo.bend as E

def No(b: Bool) -> Data:
  {b == False{} : Bool}

def Nats() -> Data:
  List<&2, Nat>

def No.same(+x: Nat, +y: Nat, +e: {x == y : Nat}, +n: No(Nat.is_eq(x, y))) -> Empty:
  K.ft(Empty, Equal.trans(Bool, True{}, Nat.is_eq(x, y), False{}, Equal.sym(Bool, Nat.is_eq(x, y), True{}, (%e : S.Yes(Nat.is_eq(x, _)); K.eq.refl(x))), n))

# Two lanes that owe
# ------------------

def has.now(b: Bool, +x: Nat, +xs: Nats(), h: S.Yes(b)) -> S.Yes(S.Nats.has(Bool.pick(Nats(), b, Con{x, xs}, xs), x)):
  match b:
    case False{}:
      K.ff(S.Yes(S.Nats.has(xs, x)), h)
    case True{}:
      %Equal.sym(Bool, Nat.is_eq(x, x), True{}, K.eq.refl(x)) : S.Yes(Bool.or(_, S.Nats.has(xs, x)))
      {==}

def has.more(b: Bool, +x: Nat, +z: Nat, +xs: Nats(), h: S.Yes(S.Nats.has(xs, x))) -> S.Yes(S.Nats.has(Bool.pick(Nats(), b, Con{z, xs}, xs), x)):
  match b:
    case False{}:
      h
    case True{}:
      Ol.or.r(Nat.is_eq(x, z), S.Nats.has(xs, x), h)

# who owes is in the list
def has.at(b: Bool, +bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +m: Nat, +eq: {Nat.is_eq(l, m) == b : Bool}, +hl: {Nat.is_lt(l, 1n+m) == True{} : Bool}, +ow: S.Yes(So.Owes(bs, two, e, l)), next: {Nat.is_lt(l, m) == True{} : Bool} -> S.Yes(S.Nats.has(So.Owed(m, bs, two, e), So.Record(bs, two, l)))) -> S.Yes(S.Nats.has(So.Owed(1n+m, bs, two, e), So.Record(bs, two, l))):
  match b next:
    case True{} _:
      %K.eq.nat(l, m, eq) : S.Yes(S.Nats.has(Bool.pick(Nats(), So.Owes(bs, two, e, _), Con{So.Record(bs, two, _), So.Owed(m, bs, two, e)}, So.Owed(m, bs, two, e)), So.Record(bs, two, l)))
      has.now(So.Owes(bs, two, e, l), So.Record(bs, two, l), So.Owed(m, bs, two, e), ow)
    case False{} next:
      has.more(So.Owes(bs, two, e, m), So.Record(bs, two, l), So.Record(bs, two, m), So.Owed(m, bs, two, e), next(K.lt.before(l, m, hl, eq)))

def has(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +hl: {Nat.is_lt(l, n) == True{} : Bool}, +ow: S.Yes(So.Owes(bs, two, e, l))) -> S.Yes(S.Nats.has(So.Owed(n, bs, two, e), So.Record(bs, two, l))):
  match n hl:
    case 0n +hl:
      K.lt.zero(S.Yes(S.Nats.has(So.Owed(0n, bs, two, e), So.Record(bs, two, l))), l, hl)
    case 1n++m +hl:
      has.at(Nat.is_eq(l, m), bs, two, e, l, m, {==}, hl, ow, k => has(m, bs, two, e, l, k, ow))

# the lane m is in front of a list that has the record of l
def front(+x: Nat, +y: Nat, +xs: Nats(), +o: S.Yes(S.Nats.once(Con{x, xs})), +h: S.Yes(S.Nats.has(xs, y))) -> No(Nat.is_eq(x, y)):
  Ol.no.of(Nat.is_eq(x, y), +q => K.ft(Empty, Equal.trans(Bool, True{}, S.Nats.has(xs, y), False{}, Equal.sym(Bool, S.Nats.has(xs, y), True{}, h), (%K.eq.nat(x, y, q) : No(S.Nats.has(xs, _)); Ol.front.no(xs, x, o)))))

def flip(+x: Nat, +y: Nat, +h: No(Nat.is_eq(x, y))) -> No(Nat.is_eq(y, x)):
  Ol.no.of(Nat.is_eq(y, x), +q => No.same(x, y, Equal.sym(Nat, y, x, K.eq.nat(y, x, q)), h))

def owed.front(+bs: Mm.Buffers, +two: Nat, +e: U32, +m: Nat, +ow: S.Yes(So.Owes(bs, two, e, m)), o: S.Yes(S.Nats.once(So.Owed(1n+m, bs, two, e)))) -> S.Yes(S.Nats.once(Con{So.Record(bs, two, m), So.Owed(m, bs, two, e)})):
  %ow : S.Yes(S.Nats.once(Bool.pick(Nats(), _, Con{So.Record(bs, two, m), So.Owed(m, bs, two, e)}, So.Owed(m, bs, two, e))))
  o

def pair.at(a: Bool, b: Bool, +bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +m: Nat, +k: Nat, +ea: {Nat.is_eq(l, k) == a : Bool}, +eb: {Nat.is_eq(m, k) == b : Bool}, +ne: No(Nat.is_eq(l, m)), +hl: {Nat.is_lt(l, 1n+k) == True{} : Bool}, +hm: {Nat.is_lt(m, 1n+k) == True{} : Bool}, +ol: S.Yes(So.Owes(bs, two, e, l)), +om: S.Yes(So.Owes(bs, two, e, m)), +o: S.Yes(S.Nats.once(So.Owed(1n+k, bs, two, e))),
  next: {Nat.is_lt(l, k) == True{} : Bool} -> {Nat.is_lt(m, k) == True{} : Bool} -> S.Yes(S.Nats.once(So.Owed(k, bs, two, e))) -> No(Nat.is_eq(So.Record(bs, two, l), So.Record(bs, two, m)))) -> No(Nat.is_eq(So.Record(bs, two, l), So.Record(bs, two, m))):
  match a b next:
    case True{} True{} _:
      Empty.absurd(No(Nat.is_eq(So.Record(bs, two, l), So.Record(bs, two, m))), No.same(l, m, Equal.trans(Nat, l, k, m, K.eq.nat(l, k, ea), Equal.sym(Nat, m, k, K.eq.nat(m, k, eb))), ne))
    case True{} False{} _:
      +q = {Equal.sym(Nat, l, k, K.eq.nat(l, k, ea)) : {k == l : Nat}}
      front(So.Record(bs, two, l), So.Record(bs, two, m), So.Owed(l, bs, two, e), owed.front(bs, two, e, l, ol, (%q : S.Yes(S.Nats.once(So.Owed(1n+_, bs, two, e))); o)), has(l, bs, two, e, m, (%q : {Nat.is_lt(m, _) == True{} : Bool}; K.lt.before(m, k, hm, eb)), om))
    case False{} True{} _:
      +q = {Equal.sym(Nat, m, k, K.eq.nat(m, k, eb)) : {k == m : Nat}}
      flip(So.Record(bs, two, m), So.Record(bs, two, l), front(So.Record(bs, two, m), So.Record(bs, two, l), So.Owed(m, bs, two, e), owed.front(bs, two, e, m, om, (%q : S.Yes(S.Nats.once(So.Owed(1n+_, bs, two, e))); o)), has(m, bs, two, e, l, (%q : {Nat.is_lt(l, _) == True{} : Bool}; K.lt.before(l, k, hl, ea)), ol)))
    case False{} False{} next:
      next(K.lt.before(l, k, hl, ea))(K.lt.before(m, k, hm, eb))(Ol.front.rest(So.Owes(bs, two, e, k), So.Owed(k, bs, two, e), So.Record(bs, two, k), o))

# LEMMA: two lanes that owe do not owe the same record
def pair(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +m: Nat, +ne: No(Nat.is_eq(l, m)), +hl: {Nat.is_lt(l, n) == True{} : Bool}, +hm: {Nat.is_lt(m, n) == True{} : Bool}, +ol: S.Yes(So.Owes(bs, two, e, l)), +om: S.Yes(So.Owes(bs, two, e, m)), +o: S.Yes(S.Nats.once(So.Owed(n, bs, two, e)))) -> No(Nat.is_eq(So.Record(bs, two, l), So.Record(bs, two, m))):
  match n hl hm o:
    case 0n +hl _ _:
      K.lt.zero(No(Nat.is_eq(So.Record(bs, two, l), So.Record(bs, two, m))), l, hl)
    case 1n++k +hl +hm +o:
      pair.at(Nat.is_eq(l, k), Nat.is_eq(m, k), bs, two, e, l, m, k, {==}, {==}, ne, hl, hm, ol, om, o, x => y => z => pair(k, bs, two, e, l, m, ne, x, y, ol, om, z))

# The words of a lane that owes
# -----------------------------

def ne.of(+x: U32, h: No(U32.is_eq(x, 0))) -> S.Yes(U32.is_ne(x, 0)):
  %Equal.sym(Bool, U32.is_eq(x, 0), False{}, h) : S.Yes(Bool.not(_))
  {==}

def owes(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat, +x: U32, +k: Bt.Slot.is(bs, two, l, 47n, e), +h: Bt.Slot.is(bs, two, l, 104n, x), +nz: No(U32.is_eq(x, 0))) -> S.Yes(So.Owes(bs, two, e, l)):
  %Equal.sym(U32, So.Link(bs, two, l, G.At.epoch()), e, Os.link(bs, two, l, G.At.epoch(), e, k)) : S.Yes(Bool.and(U32.is_eq(_, e), U32.is_ne(So.Link(bs, two, l, G.At.echo()), 0)))
  %Equal.sym(U32, So.Link(bs, two, l, G.At.echo()), x, Os.link(bs, two, l, G.At.echo(), x, h)) : S.Yes(Bool.and(U32.is_eq(e, e), U32.is_ne(_, 0)))
  %Equal.sym(Bool, U32.is_eq(e, e), True{}, Qo.eq.same(e)) : S.Yes(Bool.and(_, U32.is_ne(x, 0)))
  ne.of(x, nz)

def eight.not(+e: {8 == 12 : U32}) -> Empty:
  K.ft(Empty, (%e : {True{} == U32.is_eq(8, _) : Bool}; {==}))

def eight(+id: Nat, +e: {Os.At(id, 2) == Os.At(id, 3) : U32}) -> Empty:
  eight.not(Gr.cancel(8, 12, S.Bytes(id), Equal.trans(U32, U32.add(8, S.Bytes(id)), Os.At(id, 2), U32.add(12, S.Bytes(id)), Gr.comm(8, S.Bytes(id)), Equal.trans(U32, Os.At(id, 2), Os.At(id, 3), U32.add(12, S.Bytes(id)), e, Gr.comm(S.Bytes(id), 12)))))

def same.half(+id: Nat, +i: U32, +j: U32, +e: {Os.At(id, i) == Os.At(id, j) : U32}, a: Os.Two(i), b: Os.Two(j)) -> {i == j : U32}:
  match a b:
    case Inl{+x} Inl{+y}:
      Equal.trans(U32, i, 2, j, x, Equal.sym(U32, j, 2, y))
    case Inr{+x} Inr{+y}:
      Equal.trans(U32, i, 3, j, x, Equal.sym(U32, j, 3, y))
    case Inl{+x} Inr{+y}:
      Empty.absurd({i == j : U32}, eight(id, (%x : {Os.At(id, _) == Os.At(id, 3) : U32}; %y : {Os.At(id, i) == Os.At(id, _) : U32}; e)))
    case Inr{+x} Inl{+y}:
      Empty.absurd({i == j : U32}, eight(id, Equal.sym(U32, Os.At(id, 3), Os.At(id, 2), (%x : {Os.At(id, _) == Os.At(id, 2) : U32}; %y : {Os.At(id, i) == Os.At(id, _) : U32}; e))))

# THE DEBT: the lane l0 owes the half i0 of the record id0, and no other lane owes this record
def Debt(+u: Mm.Buffers, +two: Nat, +e: U32, +l0: Nat, +id0: Nat, +i0: U32) -> Data:
  Gc.And(Gc.And(E.Far(id0), Os.Two(i0)), Gc.And(Gc.And({Nat.is_lt(l0, 64n) == True{} : Bool}, No(U32.is_eq(Os.At(id0, i0), 0))), Gc.And(Gc.And(Bt.Slot.is(u, two, l0, 47n, e), Bt.Slot.is(u, two, l0, 104n, Os.At(id0, i0))), So.Sole(u, two, e))))

def Apart(+id0: Nat, +i0: U32, +id: Nat, +i: U32) -> Data:
  Gc.Alt(Gc.And({id == id0 : Nat}, {i == i0 : U32}), No(Nat.is_eq(id, id0)))

def apart.at(b: Bool, +u: Mm.Buffers, +two: Nat, +e: U32, +l0: Nat, +id0: Nat, +i0: U32, +m: Nat, +id: Nat, +i: U32, +eq: {Nat.is_eq(m, l0) == b : Bool}, +hm: {Nat.is_lt(m, 64n) == True{} : Bool}, +f: E.Far(id), +t: Os.Two(i), +nz: No(U32.is_eq(Os.At(id, i), 0)), +k: Bt.Slot.is(u, two, m, 47n, e), +h: Bt.Slot.is(u, two, m, 104n, Os.At(id, i)), d: Debt(u, two, e, l0, id0, i0)) -> Apart(id0, i0, id, i):
  match b d:
    case True{} Tuple{Tuple{+f0, +t0}, Tuple{_, Tuple{Tuple{_, +h0}, _}}}:
      +same = {K.eq.nat(m, l0, eq) : {m == l0 : Nat}}
      +h1 = {(%same : Bt.Slot.is(u, two, _, 104n, Os.At(id, i)); h) : Bt.Slot.is(u, two, l0, 104n, Os.At(id, i))}
      +ids = {Equal.trans(Nat, id, So.Record(u, two, l0), id0, Equal.sym(Nat, So.Record(u, two, l0), id, Os.record(u, two, l0, id, i, f, t, h1)), Os.record(u, two, l0, id0, i0, f0, t0, h0)) : {id == id0 : Nat}}
      +ats = {K.some.inj(U32, Os.At(id, i), Os.At(id0, i0), Equal.trans(Maybe<&2, U32>, Some{Os.At(id, i)}, Bt.Slot(u, two, l0, 104n), Some{Os.At(id0, i0)}, Equal.sym(Maybe<&2, U32>, Bt.Slot(u, two, l0, 104n), Some{Os.At(id, i)}, h1), h0)) : {Os.At(id, i) == Os.At(id0, i0) : U32}}
      Inl{(ids, same.half(id0, i, i0, (%ids : {Os.At(_, i) == Os.At(id0, i0) : U32}; ats), t, t0))}
    case False{} Tuple{Tuple{+f0, +t0}, Tuple{Tuple{+hl, +nz0}, Tuple{Tuple{+k0, +h0}, +so}}}:
      +p = {pair(64n, u, two, e, m, l0, eq, hm, hl, owes(u, two, e, m, Os.At(id, i), k, h, nz), owes(u, two, e, l0, Os.At(id0, i0), k0, h0, nz0), so) : No(Nat.is_eq(So.Record(u, two, m), So.Record(u, two, l0)))}
      Inr{(%Os.record(u, two, m, id, i, f, t, h) : No(Nat.is_eq(_, id0)); %Os.record(u, two, l0, id0, i0, f0, t0, h0) : No(Nat.is_eq(So.Record(u, two, m), _)); p)}

# LEMMA
def apart(+u: Mm.Buffers, +two: Nat, +e: U32, +l0: Nat, +id0: Nat, +i0: U32, +m: Nat, +id: Nat, +i: U32, +hm: {Nat.is_lt(m, 64n) == True{} : Bool}, +f: E.Far(id), +t: Os.Two(i), +nz: No(U32.is_eq(Os.At(id, i), 0)), +k: Bt.Slot.is(u, two, m, 47n, e), +h: Bt.Slot.is(u, two, m, 104n, Os.At(id, i)), d: Debt(u, two, e, l0, id0, i0)) -> Apart(id0, i0, id, i):
  apart.at(Nat.is_eq(m, l0), u, two, e, l0, id0, i0, m, id, i, {==}, hm, f, t, nz, k, h, d)
