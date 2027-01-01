# What the turns of a lane leave of its room
# ===========================================
#
# N.Lane.goes.far of ./lanes_now.bend says Kept from the start of the call to now, and Room.law of ./lanes_room.bend needs it. The turns that stay in a call leave the registers that say where the space of the lane is. The end of the memory of the
# first lane may grow, and then it is the end of whole pages that the memory has. The two words that count the watched frames stay numbers.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/writes.bend as W
import ../../Link/proofs/rel.bend as Lr
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S

def Same(+b: U32, +i: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  {Me.Read(u, b, i) == Me.Read(v, b, i) : Maybe<&2, U32>}

def Same.all(ps: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Same(0, p, v, u), Same.all(rest, v, u))

# it stays, or it is 0
def Zero(+b: U32, +i: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt(Same(b, i, v, u), {Me.Read(u, b, i) == Some{0} : Maybe<&2, U32>})

def Zero.all(ps: List<&2, U32>, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match ps:
    case Nil{}:
      Unit
    case Con{+p, rest}:
      Gc.And(Zero(0, p, v, u), Zero.all(rest, v, u))

# where the nursery and the old space start, the end of the room in the nursery, and where the first nursery starts
def Fixed() -> List<&2, U32>:
  [40, 41, 42, 43, 50, 51, 54, 55]

# the high halves of four registers, and the count of the gaps
def Zeros() -> List<&2, U32>:
  [17, 19, 21, 25, 44, 45]

# the end is that of p pages, which the memory has
def Paged(+u: Mm.Buffers) -> Data:
  Hp.Ex(U32, p => Hp.Ex(U32, n => Gc.And(Gc.And(S.Control.is(u, 28, U32.mul(p, 65536)), S.Control.is(u, 29, 0)), Gc.And(Gc.And(S.Yes(U32.is_lt(p, 65536)), Gc.Le(U32.to_nat(p), U32.to_nat(Gc.Pages.most()))), Gc.And({W.Size(u, 1) == Some{n} : Maybe<&2, U32>}, S.Yes(U32.is_le(U32.mul(p, 16384), n)))))))

def Up(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And(S.Control.is(v, 28, a), Gc.And(S.Control.is(u, 28, b), S.Yes(U32.is_le(a, b))))))

def Sizes(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, a => Hp.Ex(U32, b => Gc.And({W.Size(v, 1) == Some{a} : Maybe<&2, U32>}, Gc.And({W.Size(u, 1) == Some{b} : Maybe<&2, U32>}, S.Yes(U32.is_le(a, b))))))

# the end of the memory, and where a result goes. Only the first lane gets memory. Only the program sets where a result goes, and it is a word of it
def Ends(l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  match l:
    case 0n:
      Gc.And(Gc.And(Sizes(v, u), Gc.Alt(Gc.And(Same(0, 28, v, u), Same(0, 29, v, u)), Gc.And(Up(v, u), Paged(u)))), Gc.Alt(Gc.And(Same(0, 30, v, u), Same(0, 31, v, u)), Hp.Ex(Nt.Wd, x => Ls.Has(n, x, u, 0, 15n))))
    case 1n+_:
      Same.all([28, 29, 30, 31], v, u)

# a word of the memory is there as long as it was, and its high half stays or is 0
def Count(+i: U32, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Hp.Ex(U32, x => {Me.Read(u, 1, i) == Some{x} : Maybe<&2, U32>}), Zero(1, U32.add(i, 1), v, u))

# the two words that count, by the register of the first nursery: the word before the watched frames, and the last of those
def Counts(+v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Hp.Ex(U32, b => Gc.And(S.Control.is(v, 54, b), Gc.And(Count(U32.sub(U32.shrn(b, 2n), 1920), v, u), Count(U32.sub(U32.shrn(b, 2n), 2), v, u))))

# WHAT A STEP KEEPS
def Keeps(+l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.And(Gc.And(Same.all(Fixed(), v, u), Zero.all(Zeros(), v, u)), Gc.And(Ends(l, n, v, u), Counts(v, u)))

# from the start of the call, with the buffers v, to now. Steps that keep one after the other keep together: LEMMA trans of ./lanes_keeps_on.bend
def Kept(+l: Nat, +n: Lr.Nums, +v: Mm.Buffers, +u: Mm.Buffers) -> Data:
  Gc.Alt({u == v : Mm.Buffers}, Keeps(l, n, v, u))
