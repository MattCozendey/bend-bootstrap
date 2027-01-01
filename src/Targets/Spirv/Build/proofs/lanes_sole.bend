# The records that the lanes owe
# ==============================
#
# A lane that said half of a record owes the other half until its next turn (N.Echo.now of ./lanes_now.bend). Sole: no two lanes owe a half of the same record. So a deal can give each owed word to one lane.

import Base
import ../../Model/shared/memory.bend as Mm
import ../../Machine/group.bend as G
import ../../Machine/proofs/board_text.bend as Bt
import ./lanes_state.bend as S

# the link i of the lane l, 0 when there is none
def Link(+bs: Mm.Buffers, +two: Nat, +l: Nat, +i: U32) -> U32:
  Maybe.default(&2, U32, Bt.Slot(bs, two, l, U32.to_nat(i)), 0)

# the record whose half the lane l owes, when it owes one. An address is in bytes, behind the 8 bytes of the first two words
def Record(+bs: Mm.Buffers, +two: Nat, +l: Nat) -> Nat:
  U32.to_nat(U32.shrn(U32.sub(Link(bs, two, l, G.At.echo()), 8), 3n))

# the lane l knows the epoch e, and owes a word
def Owes(+bs: Mm.Buffers, +two: Nat, +e: U32, +l: Nat) -> Bool:
  Bool.and(U32.is_eq(Link(bs, two, l, G.At.epoch()), e), U32.is_ne(Link(bs, two, l, G.At.echo()), 0))

# the records that the lanes before n owe
def Owed(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n++l:
      Bool.pick(List<&2, Nat>, Owes(bs, two, e, l), Con{Record(bs, two, l), Owed(l, bs, two, e)}, Owed(l, bs, two, e))

# no two lanes owe a half of the same record
def Sole(+bs: Mm.Buffers, +two: Nat, +e: U32) -> Data:
  S.Yes(S.Nats.once(Owed(U32.to_nat(G.Lanes()), bs, two, e)))
