# Sole, as the deal of the places asks for it
# ===========================================
#
# ./lanes_touch_record.bend says with the list of ./lanes_stay_places.bend that no two lanes owe the same offer. It is Sole of ./lanes_sole.bend (to), a clause of each state (N.Saids.now).

import Base
import ../../Model/shared/memory.bend as Mm
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_sole.bend as So
import ./lanes_stay_places.bend as Pl
import ./lanes_touch_record.bend as Re

def Nats() -> Data:
  List<&2, Nat>

def pick(b: Bool, +x: Nat, +l: Nat, +xs: Pl.Lates()) -> {Pl.Ids(Bool.pick(Pl.Lates(), b, Con{Pl.Late{x, l}, xs}, xs)) == Bool.pick(Nats(), b, Con{x, Pl.Ids(xs)}, Pl.Ids(xs)) : Nats()}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def ids(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> {Pl.Ids(Pl.Echoes(n, bs, two, e)) == So.Owed(n, bs, two, e) : Nats()}:
  match n:
    case 0n:
      {==}
    case 1n++(+l):
      %ids(l, bs, two, e) : {Pl.Ids(Pl.Echoes(1n+l, bs, two, e)) == Bool.pick(Nats(), So.Owes(bs, two, e, l), Con{So.Record(bs, two, l), _}, _) : Nats()}
      pick(So.Owes(bs, two, e, l), So.Record(bs, two, l), l, Pl.Echoes(l, bs, two, e))

# LEMMA
def to(+bs: Mm.Buffers, +two: Nat, +e: U32, h: So.Sole(bs, two, e)) -> Re.Sole(bs, two, e):
  %Equal.sym(Nats(), Pl.Ids(Pl.Echoes(N.Lanes.most(), bs, two, e)), So.Owed(N.Lanes.most(), bs, two, e), ids(N.Lanes.most(), bs, two, e)) : S.Yes(S.Nats.once(_))
  h
