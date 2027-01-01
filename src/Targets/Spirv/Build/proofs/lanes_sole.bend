# No two lanes owe the same offer
# ===============================
#
# A clause of the state (N.Others.now.far of ./lanes_now.bend). A lane owes the other half of a record (N.Echo.now). Two lanes that owe the two halves of one record could owe different words, and then the record would say both.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S

def Nats() -> Data:
  List<&2, Nat>

# the lane l has still to write in the record id, or has the place id
type Late is Data:
  Late{id: Nat, l: Nat}

def Lates() -> Data:
  List<&2, Late>

def Ids(xs: Lates()) -> Nats():
  match xs:
    case Nil{}:
      Nil{}
    case Con{Late{x, _}, rest}:
      Con{x, Ids(rest)}

# the word i behind the machine of the lane l
def Link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32) -> U32:
  Maybe.default(&2, U32, Bt.Slot(bs, two, l, U32.to_nat(i)), 0)

# the place whose address in bytes is x, or up to 7 more
def Place(+x: U32) -> Nat:
  U32.to_nat(U32.shrn(x, 3n))

# a lane of the epoch e that has an echo: the address of the word i of the record, where i is 2 or 3
def Echo.is(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Bool:
  Bool.and(U32.is_eq(Link(bs, two, l, G.At.epoch()), e), U32.is_ne(Link(bs, two, l, G.At.echo()), 0))

def Echoes(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Lates():
  match n:
    case 0n:
      Nil{}
    case 1n++l:
      Bool.pick(Lates(), Echo.is(bs, two, e, l), Con{Late{Place(U32.sub(Link(bs, two, l, G.At.echo()), 8)), l}, Echoes(l, bs, two, e)}, Echoes(l, bs, two, e))

# no two lanes owe the same offer. most: how many lanes there are
def Sole(+most: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  {S.Nats.once(Ids(Echoes(most, bs, two, e))) == True{} : Bool}
