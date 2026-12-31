import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Shared/proofs/num.bend as Nm
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Shared/proofs/u32.bend as Us
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/deals.bend as D
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/cuts.bend as Cu
import ./lanes_state.bend as S
import ./lanes_owners.bend as Ow

# The echo never races
# ====================
#
# ../../Machine/proofs/echo_touched.bend says what a lane touches when it says a word a second time: its own words, and the word 2 + c of the record, only when this dispatch reads the other bank b. Here: that word is of
# this lane alone, by the owners that ./lanes_owners.bend gives to a record. Nobody works for this offer any more (N.Echo.now), so the lane that still has to say the word has the part.

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

# the word 2 + c of the record id
def Aims(+id: Nat, +c: Bool) -> U32:
  U32.add(Gr.U(Nat.double(id)), U32.add(2, Me.Bit(c)))

def fits(+id: Nat, +q: Nat, +h: Yes(Nm.fits(Nu.n32(), Nat.add(Nat.double(id), 3n))), +l: Yes(Nat.is_le(q, 3n))) -> Yes(Nm.fits(Nu.n32(), Nat.add(Nat.double(id), q))):
  Nm.fits.le(Nu.n32(), Nat.add(Nat.double(id), q), Nat.add(Nat.double(id), 3n), K.le.mono(Nat.double(id), q, 3n, l), h)

def number(+n: Nat, +h: Yes(Nm.fits(Nu.n32(), n))) -> {U32.to_nat(Gr.U(n)) == n : Nat}:
  %Nm.u32.from(n) : {U32.to_nat(_) == n : Nat}
  Us.to.from(n, h)

# its number
def at(c: Bool, +id: Nat, +h: Yes(Nm.fits(Nu.n32(), Nat.add(Nat.double(id), 3n)))) -> {U32.to_nat(Aims(id, c)) == Nat.add(Nat.double(id), Bool.pick(Nat, c, 3n, 2n)) : Nat}:
  match c:
    case False{}:
      %Gr.nat(Nat.double(id), 2n) : {U32.to_nat(_) == Nat.add(Nat.double(id), 2n) : Nat}
      number(Nat.add(Nat.double(id), 2n), fits(id, 2n, h, {==}))
    case True{}:
      %Gr.nat(Nat.double(id), 3n) : {U32.to_nat(_) == Nat.add(Nat.double(id), 3n) : Nat}
      number(Nat.add(Nat.double(id), 3n), h)

# it is in a zone of one word there, for a lane that may write it
def zone(+a: Nat, +j: U32, e: {U32.to_nat(j) == a : Nat}) -> Yes(Zo.Zone.has(D.Deal.zone(D.Deal{1, a, 1n, 0n}, True{}), T.Touch{True{}, 1, j})):
  %Equal.sym(Nat, U32.to_nat(j), a, e) : Yes(Nat.is_le(a, _) && Nat.is_lt(_, Nat.add(a, 1n)))
  K.and.i(Nat.is_le(a, a), Nat.is_lt(a, Nat.add(a, 1n)), K.le.refl(a), (%Equal.sym(Nat, Nat.add(a, 1n), 1n+a, K.add.comm(a, 1n)) : Yes(Nat.is_lt(a, _)); K.le.lt(a, 1n+a, K.le.refl(1n+a))))

def or.r(a: Bool, +b: Bool, h: Yes(b)) -> Yes(a || b):
  match a:
    case True{}:
      {==}
    case False{}:
      h

# the part of the lane l among the zones of a dispatch
def given(q: Bool, +l: Nat, +a: Nat, +rest: D.Deals(), +t: T.Touch, e: {Nat.is_eq(1n+l, 1n+l) == q : Bool}, h: Yes(Zo.Zone.has(D.Deal.zone(D.Deal{1, a, 1n, 0n}, True{}), t))) -> Yes(Zo.Zones.have(D.Give(q, False{}, D.Deal{1, a, 1n, 1n+l}, D.Zones(l, rest)), t)):
  match q:
    case True{}:
      %Equal.sym(Bool, Zo.Zone.has(D.Deal.zone(D.Deal{1, a, 1n, 0n}, True{}), t), True{}, h) : Yes(_ || Zo.Zones.have(D.Zones(l, rest), t))
      {==}
    case False{}:
      K.ff(Yes(Zo.Zones.have(D.Zones(l, rest), t)), Equal.trans(Bool, False{}, Nat.is_eq(1n+l, 1n+l), True{}, Equal.sym(Bool, Nat.is_eq(1n+l, 1n+l), False{}, e), K.eq.refl(1n+l)))

# the record, when the lane l has the two banks of the result
def record(c: Bool, b: Bool, +id: Nat, +l: Nat, +value: Nat, +left: Nat, +waits: Nat, +h: Yes(Nm.fits(Nu.n32(), Nat.add(Nat.double(id), 3n))), x: Yes(Bool.xor(c, b))) -> Yes(Zo.Zones.have(D.Zones(l, C.Row(Cu.Record(b, 1n+l, value, left, waits), 1, Nat.double(id))), T.Touch{True{}, 1, Aims(id, c)})):
  match c b x:
    case True{} True{} no:
      K.ff(Yes(Zo.Zones.have(D.Zones(l, C.Row(Cu.Record(True{}, 1n+l, value, left, waits), 1, Nat.double(id))), T.Touch{True{}, 1, Aims(id, True{})})), no)
    case False{} False{} no:
      K.ff(Yes(Zo.Zones.have(D.Zones(l, C.Row(Cu.Record(False{}, 1n+l, value, left, waits), 1, Nat.double(id))), T.Touch{True{}, 1, Aims(id, False{})})), no)
    case False{} True{} _:
      +a = Nat.add(Nat.double(id), 2n)
      +rest = {C.Row(C.And([C.Part{1n, 0n}], Con{C.Part{2n, value}, C.And(C.Banks(True{}, 1n, left), Con{C.Part{1n, waits}, C.And(C.Banks(True{}, 1n, waits), [C.Part{1n, waits}])})}), 1, Nat.add(a, 1n)) : D.Deals()}
      given(Nat.is_eq(1n+l, 1n+l), l, a, rest, T.Touch{True{}, 1, Aims(id, False{})}, {==}, zone(a, Aims(id, False{}), at(False{}, id, h)))
    case True{} False{} _:
      +a = Nat.add(Nat.add(Nat.double(id), 2n), 1n)
      +rest = {C.Row(Con{C.Part{2n, value}, C.And(C.Banks(False{}, 1n, left), Con{C.Part{1n, waits}, C.And(C.Banks(False{}, 1n, waits), [C.Part{1n, waits}])})}, 1, Nat.add(a, 1n)) : D.Deals()}
      given(Nat.is_eq(1n+l, 1n+l), l, a, rest, T.Touch{True{}, 1, Aims(id, True{})}, {==}, zone(a, Aims(id, True{}), Equal.trans(Nat, U32.to_nat(Aims(id, True{})), Nat.add(Nat.double(id), 3n), a, at(True{}, id, h), Equal.sym(Nat, a, Nat.add(Nat.double(id), 3n), K.add.assoc(Nat.double(id), 2n, 1n)))))

def Tasks(x: Ow.Lanes) -> List<&2, S.Task>:
  match x:
    case Ow.Lanes{ts, _, _, _}:
      ts

def Echoes(x: Ow.Lanes) -> Ow.Lates():
  match x:
    case Ow.Lanes{_, echoes, _, _}:
      echoes

# LAW: the lane l that still has to say the word 2 + c of the record id, of which nobody has the work, may write it in a dispatch that reads the other bank
def echo(+x: Ow.Lanes, +c: Bool, +b: Bool, +id: Nat, +l: Nat, +h: Yes(Nm.fits(Nu.n32(), Nat.add(Nat.double(id), 3n))), o: Yes(Bool.xor(c, b)), w: {Ow.Worker(Tasks(x), id) == 0n : Nat}, f: {Ow.Find(Echoes(x), id) == 1n+l : Nat}) ->
    Yes(Zo.Zones.have(D.Zones(l, C.Row(Ow.Record(x, b, id), 1, Nat.double(id))), T.Touch{True{}, 1, Aims(id, c)})):
  match x w f:
    case Ow.Lanes{+ts, +echoes, +gone, +pieces} +w0 +f0:
      %Equal.sym(Nat, Ow.Worker(ts, id), 0n, w0) : Yes(Zo.Zones.have(D.Zones(l, C.Row(Cu.Record(b, Ow.Else(_, Ow.Find(echoes, id)), _, Ow.Else(Ow.Waiter(ts, id), Ow.Find(gone, id)), Ow.Waiter(ts, id)), 1, Nat.double(id))), T.Touch{True{}, 1, Aims(id, c)}))
      %Equal.sym(Nat, Ow.Find(echoes, id), 1n+l, f0) : Yes(Zo.Zones.have(D.Zones(l, C.Row(Cu.Record(b, _, 0n, Ow.Else(Ow.Waiter(ts, id), Ow.Find(gone, id)), Ow.Waiter(ts, id)), 1, Nat.double(id))), T.Touch{True{}, 1, Aims(id, c)}))
      record(c, b, id, l, 0n, Ow.Else(Ow.Waiter(ts, id), Ow.Find(gone, id)), Ow.Waiter(ts, id), h, o)

# its premises can hold together: the lane 2 has to say the word 3 of the record 5, and this dispatch reads the bank 0
def holds() -> Yes(Zo.Zones.have(D.Zones(2n, C.Row(Ow.Record(Ow.Lanes{Nil{}, [Ow.Late{5n, 2n}], Nil{}, Nil{}}, False{}, 5n), 1, Nat.double(5n))), T.Touch{True{}, 1, Aims(5n, True{})})):
  echo(Ow.Lanes{Nil{}, [Ow.Late{5n, 2n}], Nil{}, Nil{}}, True{}, False{}, 5n, 2n, {==}, {==}, {==}, {==})
