# Who has the word that a lane owes
# =================================
#
# For the touches of a lane (./lanes_stay_mine.bend). A lane may owe a word of a record (N.Echo.now of ./lanes_now.bend). The places of ./lanes_stay_places.bend give this word to the lane that is first in the list Echoes. LEMMA owed: when no two lanes owe the same offer (Sole), and
# nobody works for it, the word is in the zones of the lane that owes it.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nu
import ../../../../Shared/proofs/nums.bend as Nm
import ../../../../Shared/proofs/numop.bend as Q
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../../../Shared/proofs/bools.bend as Bo
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Shader/impl.bend as Sh
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/group.bend as G
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ../../Machine/proofs/dispatch_deal.bend as Dd
import ../../Machine/proofs/operand.bend as O
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_make_numbers.bend as Mn
import ./lanes_counted_proof.bend as Cp
import ./lanes_puts_late.bend as Pu
import ./lanes_echo_touched.bend as Et
import ./lanes_stay_deal.bend as De
import ./lanes_stay_places.bend as Pl
import ./lanes_sole.bend as Ec
import ./lanes_touch_own.bend as Ow

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Spots() -> Data:
  List<&2, Gc.Spot>

# The numbers
# -----------

def More(z: Bool) -> Nat:
  Bool.pick(Nat, z, 12n, 8n)

def Is(+id: Nat, +z: Bool) -> Nat:
  Nat.add(Nat.double(id), Bool.pick(Nat, z, 3n, 2n))

def owed.word(z: Bool, +id: Nat) -> {Cp.Owed(id, Me.Bit(z)) == Gr.U(Nat.add(More(z), Mn.T(3n, id))) : U32}:
  match z:
    case False{}:
      %Equal.sym(U32, S.Bytes(id), Gr.U(Mn.T(3n, id)), Mn.bytes(id)) : {U32.add(_, 8) == Gr.U(Nat.add(8n, Mn.T(3n, id))) : U32}
      %Equal.sym(U32, Gr.U(Nat.add(8n, Mn.T(3n, id))), U32.add(8, Gr.U(Mn.T(3n, id))), Gr.nat(8n, Mn.T(3n, id))) : {U32.add(Gr.U(Mn.T(3n, id)), 8) == _ : U32}
      Gr.comm(Gr.U(Mn.T(3n, id)), 8)
    case True{}:
      %Equal.sym(U32, S.Bytes(id), Gr.U(Mn.T(3n, id)), Mn.bytes(id)) : {U32.add(_, 12) == Gr.U(Nat.add(12n, Mn.T(3n, id))) : U32}
      %Equal.sym(U32, Gr.U(Nat.add(12n, Mn.T(3n, id))), U32.add(12, Gr.U(Mn.T(3n, id))), Gr.nat(12n, Mn.T(3n, id))) : {U32.add(Gr.U(Mn.T(3n, id)), 12) == _ : U32}
      Gr.comm(Gr.U(Mn.T(3n, id)), 12)

def less(+n: Nat) -> {U32.sub(Gr.U(Nat.add(8n, n)), 8) == Gr.U(n) : U32}:
  Gr.cancel(U32.sub(Gr.U(Nat.add(8n, n)), 8), Gr.U(n), 8, Equal.trans(U32, U32.add(U32.sub(Gr.U(Nat.add(8n, n)), 8), 8), Gr.U(Nat.add(8n, n)), U32.add(Gr.U(n), 8), Gr.back(Gr.U(Nat.add(8n, n)), 8),
    Equal.trans(U32, Gr.U(Nat.add(8n, n)), U32.add(8, Gr.U(n)), U32.add(Gr.U(n), 8), Gr.nat(8n, n), Gr.comm(8, Gr.U(n)))))

def third(z: Bool, +id: Nat) -> {Q.halved(3n, Nat.add(Bool.pick(Nat, z, 4n, 0n), Mn.T(3n, id))) == id : Nat}:
  match z:
    case False{}:
      %Q.bit.half(False{}, id) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == _ : Nat}
      %Q.bit.half(False{}, Nat.double(id)) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == Q.half(_) : Nat}
      %Q.bit.half(False{}, Nat.double(Nat.double(id))) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(Nat.double(id)))))) == Q.half(Q.half(_)) : Nat}
      {==}
    case True{}:
      +m = {1n+Nat.double(id) : Nat}
      %Q.bit.half(True{}, id) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == _ : Nat}
      %Q.bit.half(False{}, m) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == Q.half(_) : Nat}
      %Q.bit.half(False{}, Nat.double(m)) : {Q.half(Q.half(Q.half(Nat.double(Nat.double(m))))) == Q.half(Q.half(_)) : Nat}
      {==}

def quarter(+m: Nat) -> {Q.halved(2n, Nat.double(Nat.double(m))) == m : Nat}:
  %Q.bit.half(False{}, m) : {Q.half(Q.half(Nat.double(Nat.double(m)))) == _ : Nat}
  %Q.bit.half(False{}, Nat.double(m)) : {Q.half(Q.half(Nat.double(Nat.double(m)))) == Q.half(_) : Nat}
  {==}

def four(z: Bool, +id: Nat) -> {Q.halved(2n, Nat.add(More(z), Mn.T(3n, id))) == Is(id, z) : Nat}:
  match z:
    case False{}:
      %K.add.comm(2n, Nat.double(id)) : {Q.halved(2n, Nat.add(8n, Mn.T(3n, id))) == _ : Nat}
      quarter(2n+Nat.double(id))
    case True{}:
      %K.add.comm(3n, Nat.double(id)) : {Q.halved(2n, Nat.add(12n, Mn.T(3n, id))) == _ : Nat}
      quarter(3n+Nat.double(id))

def fits.more(+a: Nat, +id: Nat, +h: Mn.Near(1n+id), +l: Gc.Le(a, 12n)) -> Mn.Fits(Nat.add(a, Mn.T(3n, id))):
  +t = Mn.T(3n, id)
  +i = {K.le.trans(id, 1n+id, Mn.T(13n, U32.to_nat(65535)), K.le.succ(id, id, K.le.refl(id)), h) : Mn.Near(id)}
  Nu.fits.le(Nm.n32(), Nat.add(a, t), Nat.add(t, U32.to_nat(65535)), (%K.add.comm(t, a) : Gc.Le(_, Nat.add(t, U32.to_nat(65535))); K.le.mono(t, a, U32.to_nat(65535), K.le.trans(a, 12n, U32.to_nat(65535), l, {==}))), Mn.near.fits(id, i))

def place.of(+n: Nat, +id: Nat, +e: {Q.halved(3n, n) == id : Nat}, +f: Mn.Fits(n), +g: Mn.Fits(id)) -> {Ec.Place(Gr.U(n)) == id : Nat}:
  %Equal.sym(U32, U32.shrn(Gr.U(n), 3n), Gr.U(Q.halved(3n, n)), Mn.right(3n, n, f)) : {U32.to_nat(_) == id : Nat}
  %Equal.sym(Nat, Q.halved(3n, n), id, e) : {U32.to_nat(Gr.U(_)) == id : Nat}
  Et.number(id, g)

def id.fits(+id: Nat, +h: Mn.Near(1n+id)) -> Mn.Fits(id):
  Nu.fits.le(Nm.n32(), id, Nat.add(0n, Mn.T(3n, id)), (%Mn.eight(id) : Gc.Le(id, _); K.le.add(id, Nat.mul(7n, id))), fits.more(0n, id, h, {==}))

# the record that the word says
def place(z: Bool, +id: Nat, +h: Mn.Near(1n+id)) -> {Ec.Place(U32.sub(Cp.Owed(id, Me.Bit(z)), 8)) == id : Nat}:
  match z:
    case False{}:
      %Equal.sym(U32, Cp.Owed(id, Me.Bit(False{})), Gr.U(Nat.add(8n, Mn.T(3n, id))), owed.word(False{}, id)) : {Ec.Place(U32.sub(_, 8)) == id : Nat}
      %Equal.sym(U32, U32.sub(Gr.U(Nat.add(8n, Mn.T(3n, id))), 8), Gr.U(Mn.T(3n, id)), less(Mn.T(3n, id))) : {Ec.Place(_) == id : Nat}
      place.of(Mn.T(3n, id), id, third(False{}, id), fits.more(0n, id, h, {==}), id.fits(id, h))
    case True{}:
      %Equal.sym(U32, Cp.Owed(id, Me.Bit(True{})), Gr.U(Nat.add(12n, Mn.T(3n, id))), owed.word(True{}, id)) : {Ec.Place(U32.sub(_, 8)) == id : Nat}
      %Equal.sym(U32, U32.sub(Gr.U(Nat.add(8n, Nat.add(4n, Mn.T(3n, id)))), 8), Gr.U(Nat.add(4n, Mn.T(3n, id))), less(Nat.add(4n, Mn.T(3n, id)))) : {Ec.Place(_) == id : Nat}
      place.of(Nat.add(4n, Mn.T(3n, id)), id, third(True{}, id), fits.more(4n, id, h, {==}), id.fits(id, h))

def more.low(z: Bool) -> Gc.Le(More(z), 12n):
  match z:
    case False{}:
      {==}
    case True{}:
      {==}

# and its word of 32 bits
def word(+z: Bool, +id: Nat, +j: U32, +h: Mn.Near(1n+id), +e: {Me.Bin.eval(Sh.Bin.shr{}, Cp.Owed(id, Me.Bit(z)), 2) == Some{j} : Maybe<&2, U32>}) -> {j == Gr.U(Is(id, z)) : U32}:
  +x = Cp.Owed(id, Me.Bit(z))
  +n = Nat.add(More(z), Mn.T(3n, id))
  Equal.trans(U32, j, U32.shrn(x, 2n), Gr.U(Is(id, z)), K.some.inj(U32, j, U32.shrn(x, 2n), Equal.trans(Maybe<&2, U32>, Some{j}, Me.Bin.eval(Sh.Bin.shr{}, x, 2), Some{U32.shrn(x, 2n)}, Equal.sym(Maybe<&2, U32>, Me.Bin.eval(Sh.Bin.shr{}, x, 2), Some{j}, e), Pu.shr2(x))),
    (%Equal.sym(U32, x, Gr.U(n), owed.word(z, id)) : {U32.shrn(_, 2n) == Gr.U(Is(id, z)) : U32};
     %four(z, id) : {U32.shrn(Gr.U(n), 2n) == Gr.U(_) : U32};
     Mn.right(2n, n, fits.more(More(z), id, h, more.low(z)))))

def aims(z: Bool, +id: Nat) -> {Gr.U(Is(id, z)) == Et.Aims(id, z) : U32}:
  match z:
    case False{}:
      Gr.nat(Nat.double(id), 2n)
    case True{}:
      Gr.nat(Nat.double(id), 3n)

# its first bit is the bank
def odd.twice(n: Nat) -> {Q.odd(Nat.double(n)) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      odd.twice(p)

def even(n: Nat) -> {Q.odd(1n+Nat.double(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      even(p)

def odd.is(z: Bool, +id: Nat) -> {Q.odd(Is(id, z)) == z : Bool}:
  match z:
    case False{}:
      %K.add.comm(2n, Nat.double(id)) : {Q.odd(_) == False{} : Bool}
      odd.twice(id)
    case True{}:
      %K.add.comm(3n, Nat.double(id)) : {Q.odd(_) == True{} : Bool}
      even(id)

def bit.nat(+n: Nat) -> {Us.Bit(Gr.U(n)) == Q.odd(n) : Bool}:
  %Equal.sym(Word(32n), Nu.from(32n, n), WCon{Q.odd(n), Nu.from(31n, Q.half(n))}, Q.from.half(n, 31n)) : {Us.Bit(U32{_}) == Q.odd(n) : Bool}
  {==}

def bank(+z: Bool, +id: Nat) -> {U32.and(Gr.U(Is(id, z)), 1) == Bool.to_u32(z) : U32}:
  %odd.is(z, id) : {U32.and(Gr.U(Is(id, z)), 1) == Bool.to_u32(_) : U32}
  %bit.nat(Is(id, z)) : {U32.and(Gr.U(Is(id, z)), 1) == Bool.to_u32(_) : U32}
  Us.and.one(Gr.U(Is(id, z)))

def other(z: Bool, b: Bool, h: {U32.is_ne(Bool.to_u32(z), Me.Bit(b)) == True{} : Bool}) -> Yes(Bool.xor(z, b)):
  match z b h:
    case True{} True{} h:
      h
    case True{} False{} h:
      {==}
    case False{} True{} h:
      {==}
    case False{} False{} h:
      h

# The list of the lanes that owe
# ------------------------------

# no two lanes owe the same offer, of the state (N.Others.now.far). It is asked of the state before the first lane (./lanes_touch_twice.bend says why)
def Sole(+bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  Ec.Sole(N.Lanes.most(), bs, two, e)

def Has(xs: Ec.Lates(), +id: Nat, +l: Nat) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == Ec.Late{id, l} : Ec.Late}, Has(rest, id, l))

def Id(x: Ec.Late) -> Nat:
  match x:
    case Ec.Late{id, _}:
      id

def late.id(+x: Nat, +k: Nat, +id: Nat, +l: Nat, e: {Ec.Late{x, k} == Ec.Late{id, l} : Ec.Late}) -> {x == id : Nat}:
  Equal.cong(Ec.Late, Nat, Id, Ec.Late{x, k}, Ec.Late{id, l}, e)

def has.ids(xs: Ec.Lates(), +id: Nat, +l: Nat, h: Has(xs, id, l)) -> Yes(S.Nats.has(Ec.Ids(xs), id)):
  match xs h:
    case Nil{} h:
      Empty.absurd(Yes(False{}), h)
    case Con{Ec.Late{+x, +k}, +rest} Inl{+e}:
      Bo.or.l(Nat.is_eq(id, x), S.Nats.has(Ec.Ids(rest), id), (%Equal.sym(Nat, x, id, late.id(x, k, id, l, e)) : Yes(Nat.is_eq(id, _)); K.eq.refl(id)))
    case Con{Ec.Late{+x, +k}, +rest} Inr{h}:
      Bo.or.r(Nat.is_eq(id, x), S.Nats.has(Ec.Ids(rest), id), has.ids(rest, id, l, h))

def Lane(x: Ec.Late) -> Nat:
  match x:
    case Ec.Late{_, l}:
      l

def late.lane(+x: Nat, +k: Nat, +id: Nat, +l: Nat, e: {Ec.Late{x, k} == Ec.Late{id, l} : Ec.Late}) -> {k == l : Nat}:
  Equal.cong(Ec.Late, Nat, Lane, Ec.Late{x, k}, Ec.Late{id, l}, e)

def find.else(c: Bool, +x: Nat, +k: Nat, +rest: Ec.Lates(), +id: Nat, +l: Nat, +e: {Nat.is_eq(id, x) == c : Bool}, +o: Yes(Bool.not(S.Nats.has(Ec.Ids(rest), x))), +h: Has(rest, id, l), g: {Pl.Find(rest, id) == 1n+l : Nat}) -> {Bool.pick(Nat, c, 1n+k, Pl.Find(rest, id)) == 1n+l : Nat}:
  match c:
    case False{}:
      g
    case True{}:
      K.ff({1n+k == 1n+l : Nat}, Equal.trans(Bool, False{}, S.Nats.has(Ec.Ids(rest), x), True{}, Equal.sym(Bool, S.Nats.has(Ec.Ids(rest), x), False{}, K.not.t(S.Nats.has(Ec.Ids(rest), x), o)), (%K.eq.nat(id, x, e) : Yes(S.Nats.has(Ec.Ids(rest), _)); has.ids(rest, id, l, h))))

def find(xs: Ec.Lates(), +id: Nat, +l: Nat, h: Has(xs, id, l), +o: Yes(S.Nats.once(Ec.Ids(xs)))) -> {Pl.Find(xs, id) == 1n+l : Nat}:
  match xs h:
    case Nil{} h:
      Empty.absurd({0n == 1n+l : Nat}, h)
    case Con{Ec.Late{+x, +k}, +rest} Inl{+e}:
      %Equal.sym(Nat, x, id, late.id(x, k, id, l, e)) : {Bool.pick(Nat, Nat.is_eq(id, _), 1n+k, Pl.Find(rest, id)) == 1n+l : Nat}
      %Equal.sym(Bool, Nat.is_eq(id, id), True{}, K.eq.refl(id)) : {Bool.pick(Nat, _, 1n+k, Pl.Find(rest, id)) == 1n+l : Nat}
      Equal.cong(Nat, Nat, n => 1n+n, k, l, late.lane(x, k, id, l, e))
    case Con{Ec.Late{+x, +k}, +rest} Inr{+h}:
      +os = Ec.Ids(rest)
      find.else(Nat.is_eq(id, x), x, k, rest, id, l, {==}, K.and.l(Bool.not(S.Nats.has(os, x)), S.Nats.once(os), o), h, find(rest, id, l, h, K.and.r(Bool.not(S.Nats.has(os, x)), S.Nats.once(os), o)))

def more.if(c: Bool, +x: Ec.Late, +rest: Ec.Lates(), +id: Nat, +l: Nat, h: Has(rest, id, l)) -> Has(Bool.pick(Ec.Lates(), c, Con{x, rest}, rest), id, l):
  match c:
    case True{}:
      Inr{h}
    case False{}:
      h

def listed.if(q: Bool, +n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +id: Nat, +l: Nat, +eq: {Nat.is_eq(l, n) == q : Bool}, +lt: Yes(Nat.is_lt(l, 1n+n)), +ow: Yes(Ec.Echo.is(bs, two, e, l)), +pl: {Ec.Place(U32.sub(Ec.Link(bs, two, l, G.At.echo()), 8)) == id : Nat}, go: @g: Yes(Nat.is_lt(l, n)) -> Has(Ec.Echoes(n, bs, two, e), id, l)) -> Has(Ec.Echoes(1n+n, bs, two, e), id, l):
  match q:
    case True{}:
      %K.eq.nat(l, n, eq) : Has(Ec.Echoes(1n+_, bs, two, e), id, l)
      %Equal.sym(Bool, Ec.Echo.is(bs, two, e, l), True{}, ow) : Has(Bool.pick(Ec.Lates(), _, Con{Ec.Late{Ec.Place(U32.sub(Ec.Link(bs, two, l, G.At.echo()), 8)), l}, Ec.Echoes(l, bs, two, e)}, Ec.Echoes(l, bs, two, e)), id, l)
      Inl{Equal.cong(Nat, Ec.Late, i => Ec.Late{i, l}, Ec.Place(U32.sub(Ec.Link(bs, two, l, G.At.echo()), 8)), id, pl)}
    case False{}:
      more.if(Ec.Echo.is(bs, two, e, n), Ec.Late{Ec.Place(U32.sub(Ec.Link(bs, two, n, G.At.echo()), 8)), n}, Ec.Echoes(n, bs, two, e), id, l, go(K.lt.before(l, n, lt, eq)))

def listed(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +id: Nat, +l: Nat, +lt: Yes(Nat.is_lt(l, n)), +ow: Yes(Ec.Echo.is(bs, two, e, l)), +pl: {Ec.Place(U32.sub(Ec.Link(bs, two, l, G.At.echo()), 8)) == id : Nat}) -> Has(Ec.Echoes(n, bs, two, e), id, l):
  match n:
    case 0n:
      K.lt.zero(Empty, l, lt)
    case 1n++p:
      listed.if(Nat.is_eq(l, p), p, bs, two, e, id, l, {==}, lt, ow, pl, +g => listed(p, bs, two, e, id, l, g, ow, pl))

# Nobody works for it
# -------------------

def none.if(c: Bool, +t: S.Task, +more: Maybe<&2, S.Task>, +b: Bool, h: {Bool.or(c, b) == False{} : Bool}, g: @r: {b == False{} : Bool} -> {more == None{} : Maybe<&2, S.Task>}) -> {Bool.pick(Maybe<&2, S.Task>, c, Some{t}, more) == None{} : Maybe<&2, S.Task>}:
  match c:
    case True{}:
      K.ft({Some{t} == None{} : Maybe<&2, S.Task>}, h)
    case False{}:
      g(h)

def task.none(ts: Pl.Tasks(), +id: Nat, h: {S.Nats.has(S.Tasks.owns(ts), id) == False{} : Bool}) -> {Pl.Task.of(ts, id) == None{} : Maybe<&2, S.Task>}:
  match ts:
    case Nil{}:
      {==}
    case Con{S.Task{None{}, _, _, _}, +rest}:
      task.none(rest, id, h)
    case Con{S.Task{Some{S.Own{+x, +o, +fs}}, +hd, +p, +es}, +rest}:
      none.if(Nat.is_eq(id, x), S.Task{Some{S.Own{x, o, fs}}, hd, p, es}, Pl.Task.of(rest, id), S.Nats.has(S.Tasks.owns(rest), id), h, r => task.none(rest, id, r))

def work.none(n: Nat, +ts: Pl.Tasks(), +said: Pl.Nats(), +id: Nat, +h: {Pl.Task.of(ts, id) == None{} : Maybe<&2, S.Task>}) -> {Pl.Work(n, ts, said, id) == 0n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+p):
      %Equal.sym(Maybe<&2, S.Task>, Pl.Task.of(ts, id), None{}, h) : {Pl.Keeper.of(_, said, Pl.Work(p, ts, said, Pl.Wait.of(_))) == 0n : Nat}
      {==}

def nobody(+ts: Pl.Tasks(), +said: Pl.Nats(), +id: Nat, +h: {S.Nats.has(S.Tasks.owns(ts), id) == False{} : Bool}) -> {Pl.Worker(ts, said, id) == 0n : Nat}:
  work.none(List.length(&2, S.Task, ts), ts, said, id, task.none(ts, id, h))

# The zones of a place
# --------------------

def Placed(xs: Dd.Places(), +s: Gc.Spot, +ps: C.Parts()) -> Data:
  match xs:
    case Nil{}:
      Empty
    case Con{x, rest}:
      Gc.Alt({x == Dd.Place{s, ps} : Dd.Place}, Placed(rest, s, ps))

def memory(xs: Dd.Places(), +s: Gc.Spot, +ps: C.Parts(), +l: Nat, +t: T.Touch, i: Placed(xs, s, ps), +h: Yes(Zo.Zones.have(D.Zones(l, C.Row(ps, 1, Nat.double(Pl.Spot.start(s)))), t))) -> Yes(Zo.Zones.have(D.Zones(l, Cu.Dealt(Dd.Mem(xs))), t)):
  match xs i:
    case Nil{} i:
      Empty.absurd(Yes(False{}), i)
    case Con{+x, +rest} Inl{+e}:
      %Equal.sym(Dd.Place, x, Dd.Place{s, ps}, e) : Yes(Zo.Zones.have(D.Zones(l, Cu.Dealt(Dd.Mem(Con{_, rest}))), t))
      %Equal.sym(D.Deals(), Cu.Dealt(Dd.Mem(Con{Dd.Place{s, ps}, rest})), List.append(&2, D.Deal, Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s)), ps}), Cu.Dealt(Dd.Mem(rest))), Ow.place(s, ps, rest)) : Yes(Zo.Zones.have(D.Zones(l, _), t))
      Dd.zones.more(C.Row(ps, 1, Nat.double(Pl.Spot.start(s))), Cu.Dealt(Dd.Mem(rest)), l, t, h)
    case Con{Dd.Place{+s2, +ps2}, +rest} Inr{i}:
      %Equal.sym(D.Deals(), Cu.Dealt(Dd.Mem(Con{Dd.Place{s2, ps2}, rest})), List.append(&2, D.Deal, Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s2)), ps2}), Cu.Dealt(Dd.Mem(rest))), Ow.place(s2, ps2, rest)) : Yes(Zo.Zones.have(D.Zones(l, _), t))
      De.behind(Cu.Parted(Cu.Cut{1, Nat.double(Pl.Spot.start(s2)), ps2}), Cu.Dealt(Dd.Mem(rest)), l, t, memory(rest, s, ps, l, t, i, h))

def noted(xs: Spots(), +x: Pl.Notes, +b: Bool, +id: Nat, h: Gc.Spots.has(xs, id, S.Record.words())) -> Placed(Pl.Noted(xs, x, b), Gc.Spot{id, 6n}, Pl.Record(x, b, id)):
  match xs h:
    case Nil{} h:
      h
    case Con{Gc.Spot{+a, +n}, +rest} Inl{Tuple{+e, +g}}:
      %Equal.sym(Nat, a, id, e) : Placed(Pl.Noted(Con{Gc.Spot{_, n}, rest}, x, b), Gc.Spot{id, 6n}, Pl.Record(x, b, id))
      %Equal.sym(Nat, n, 6n, g) : Placed(Pl.Noted(Con{Gc.Spot{id, _}, rest}, x, b), Gc.Spot{id, 6n}, Pl.Record(x, b, id))
      Inl{{==}}
    case Con{Gc.Spot{+a, +n}, +rest} Inr{h}:
      Inr{noted(rest, x, b, id, h)}

def front(xs: Dd.Places(), +ys: Dd.Places(), +s: Gc.Spot, +ps: C.Parts(), o: Placed(xs, s, ps)) -> Placed(List.append(&2, Dd.Place, xs, ys), s, ps):
  match xs o:
    case Nil{} o:
      Empty.absurd(Placed(ys, s, ps), o)
    case Con{+x, +rest} Inl{o}:
      Inl{o}
    case Con{+x, +rest} Inr{o}:
      Inr{front(rest, ys, s, ps, o)}

def back(xs: Dd.Places(), +ys: Dd.Places(), +s: Gc.Spot, +ps: C.Parts(), o: Placed(ys, s, ps)) -> Placed(List.append(&2, Dd.Place, xs, ys), s, ps):
  match xs:
    case Nil{}:
      o
    case Con{+x, +rest}:
      Inr{back(rest, ys, s, ps, o)}
