# What the host writes when nobody asked
# ======================================
#
# With no question open and no more memory the host writes only words of control that no turn of the program touches: the turns of the next dispatch and, as the lane saved them, the registers (Own). So a walk since a call ends at the buffers
# e, and the lane goes on from v: Rides. Track: a way as in ./lanes_track.bend, on which the host answers a question, gives more memory, or writes only such words.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Machine/proofs/blind.bend as Bl
import ../../Machine/proofs/blind_exact.bend as Bx
import ./lanes_state.bend as S
import ./lanes_now.bend as N
import ./lanes_track.bend as Tr

def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Own.is(+i: U32) -> Bool:
  U32.is_eq(i, 2) || (U32.is_eq(i, 6) || (U32.is_eq(i, 7) || (U32.is_eq(i, 8) || (U32.is_eq(i, 9) || U32.is_eq(i, 10)))))

def Owns(ms: Bl.Marks()) -> Data:
  match ms:
    case Nil{}:
      Unit
    case Con{Bl.Mark{+i, _}, rest}:
      Gc.And(Yes(Own.is(i)), Owns(rest))

def Six() -> Bl.Marks():
  [Bl.Mark{2, 0}, Bl.Mark{6, 0}, Bl.Mark{7, 0}, Bl.Mark{8, 0}, Bl.Mark{9, 0}, Bl.Mark{10, 0}]

# e: where the walk ends, v: where the lane is
def Rides(+two: Nat, +e: Mm.Buffers, +v: Mm.Buffers) -> Data:
  Gc.Alt({v == e : Mm.Buffers}, Hp.Ex(Bl.Marks(), ms => Gc.And(Owns(ms), S.View.of(v, 0n, two, Bx.On(ms, e)))))

# The way
# -------

def Next(a: Tr.Act, +two: Nat, +v: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match a:
    case Tr.Act.host{_}:
      Gc.Alt(Gc.And(Hp.Ex(Bool, b => N.Break.next(False{}, v, w, b)), N.Served(0n, v, w)), Rides(two, v, w))
    case _:
      Unit

def Track(as: Tr.Acts(), +two: Nat, +d: S.Cpu, +v: Mm.Buffers, +d2: S.Cpu, +w: Mm.Buffers, +hs: N.Halfs()) -> Data:
  match as:
    case Nil{}:
      Gc.And({d2 == d : S.Cpu}, Gc.And({w == v : Mm.Buffers}, {hs == Nil{} : N.Halfs()}))
    case Con{+a, rest}:
      Hp.Ex(S.Cpu, d1 => Hp.Ex(Mm.Buffers, u => Hp.Ex(N.Halfs(), gs => Hp.Ex(N.Halfs(), ks => Gc.And(Gc.And(Tr.Step(a, two, d, v, d1, u, gs), Next(a, two, v, u)), Gc.And({hs == List.append(&2, N.Half, gs, ks) : N.Halfs()}, Track(rest, two, d1, u, d2, w, ks)))))))
