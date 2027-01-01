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

# The lanes that leave without a task
# -----------------------------------
#
# A lane that said that it leaves, and whose task another lane took since (N.Lane.gone of ./lanes_now.bend), may still write in the record of the offer that it waited for. ls: the lanes that have a task.

# the word 64 + 2k of the lane l, which names the record of its entry k. j is 1 + k, so many entries the lane has
def Entry(+bs: Mm.Buffers, +two: Nat, +l: Nat, +j: Nat) -> U32:
  Maybe.default(&2, U32, Bt.Slot(bs, two, l, Nat.add(62n, Nat.double(j))), 0)

# the offer that the lane l waited for: its last entry
def Gone.id(+bs: Mm.Buffers, +two: Nat, +l: Nat) -> Nat:
  U32.to_nat(U32.shrn(Entry(bs, two, l, U32.to_nat(Link(bs, two, l, 20))), 3n))

# the lane l says in the epoch e that it leaves, and has no task
def Gone.is(+bs: Mm.Buffers, +two: Nat, +e: U32, +ls: List<&2, Nat>, +l: Nat) -> Bool:
  Bool.and(Bool.and(U32.is_eq(Link(bs, two, l, G.At.epoch()), e), Bool.and(U32.is_eq(Link(bs, two, l, 17), 4), Nat.is_le(U32.to_nat(Link(bs, two, l, 20)), 8n))), Bool.not(S.Nats.has(ls, l)))

def Gones(n: Nat, +bs: Mm.Buffers, +two: Nat, +e: U32, +ls: List<&2, Nat>) -> List<&2, Nat>:
  match n:
    case 0n:
      Nil{}
    case 1n++l:
      Bool.pick(List<&2, Nat>, Gone.is(bs, two, e, ls, l), Con{Gone.id(bs, two, l), Gones(l, bs, two, e, ls)}, Gones(l, bs, two, e, ls))

# no two such lanes waited for the same offer
def Gone.sole(+bs: Mm.Buffers, +two: Nat, +e: U32, +ls: List<&2, Nat>) -> Data:
  S.Yes(S.Nats.once(Gones(U32.to_nat(G.Lanes()), bs, two, e, ls)))

# both
def Soles(+bs: Mm.Buffers, +two: Nat, +e: U32, +ls: List<&2, Nat>) -> Data:
  Gc.And(Sole(bs, two, e), Gone.sole(bs, two, e, ls))

# what a lane has to say when it may have lost its task
def Gone.left(+bs: Mm.Buffers, +two: Nat, +e: U32, +ls: List<&2, Nat>, +l: Nat) -> Data:
  Gc.Alt({Gone.is(bs, two, e, ls, l) == False{} : Bool}, Gone.sole(bs, two, e, ls))
