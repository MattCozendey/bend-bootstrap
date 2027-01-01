# The old state let two lanes owe the same word
# =============================================
#
# A counterexample for Start.touch of ./lanes_stay_mine.bend, as the state was before the clause Sole of ./lanes_sole.bend. The offer 1000 has a value, and both halves of its record say 2. The lanes 1 and 2 both still owe the half 2 of this record. N.Echo.now lets each of them through (owes), and no other clause
# compares two lanes. Both write the word 2002 in the first code of a dispatch (writes). A deal gives a word to one lane, so the lane 1 is out of its zones (both, by the places of ./lanes_stay_places.bend), and no other deal can help. These are the words that the code reads, not
# a whole state. That no other clause of the state looks at two lanes that owe is by reading.
#
# No run comes there: the second lane would have to work for the offer while the first one owes, and N.Echo.now says that nobody works for it then.

import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sr
import ../../Machine/impl.bend as Ma
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as L
import ../../Machine/proofs/together.bend as T
import ../../Machine/proofs/zones.bend as Zo
import ../../Machine/proofs/control.bend as C
import ../../Machine/proofs/deals.bend as D
import ./lanes_jumps_real.bend as Jr
import ./lanes_now.bend as N
import ./lanes_state.bend as S
import ./lanes_stay_places.bend as Pc

# two is 8: a slice has 512 words, and the links of the lane l start at 512 l + 384
def Bs() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 3, Mm.Buffer{1024, Jr.Words([Jr.Spot{4, 8}]), Tr.Tree.none{}}), 1, Mm.Buffer{8388608, Jr.Words([Jr.Spot{2002, 2}, Jr.Spot{2003, 2}]), Tr.Tree.none{}}), 0, Mm.Buffer{40960,
    Jr.Words([Jr.Spot{943, 7}, Jr.Spot{1000, 8008}, Jr.Spot{1001, 2}, Jr.Spot{1455, 7}, Jr.Spot{1512, 8008}, Jr.Spot{1513, 2}]), Tr.Tree.none{}})

# what the lane l sees as its own slice
def View(+epoch: U32) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 0, Mm.Buffer{512, Jr.Words([Jr.Spot{431, epoch}, Jr.Spot{488, 8008}, Jr.Spot{489, 2}]), Tr.Tree.none{}})

def owes(+t: N.Turn, +two: Nat) -> Gc.And(N.Echo.now(t, 0n, 8n, View(7), Bs(), [Gc.Spot{1000n, 6n}], Nil{}, [1000n]), {Me.Read(View(7), 0, 488) == Me.Read(Bs(), 0, 1000) : Maybe<&2, U32>}):
  (Inr{(1000n, (2, (2, ({==}, ({==}, ((Inl{{==}}, {==}), (Inl{({==}, {==})}, ({==}, Inr{({==}, Inl{{==}})}))))))))}, {==})

def link(l: Bool, i: Bool) -> {Pc.Link(Bs(), 8n, Bool.pick(Nat, l, 1n, 2n), Bool.pick(U32, i, 47, 104)) == Bool.pick(U32, i, 7, 8008) : U32}:
  match l i:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def Vs(+l: Nat) -> List<&2, U32>:
  L.Puts([L.Known{G.Base(), U32.mul(512, U32.from_nat(l))}, L.Known{G.Me(), U32.from_nat(l)}, L.Known{G.Rel(), 384}, L.Known{Ma.Two(), 8}, L.Known{G.On(), 1}, L.Known{Ma.Run(), 1}, L.Known{G.Bank(), 1}, L.Known{G.Vars(), 4}], Sr.Zeros(90n))

def Writes(ts: T.Touches(), +i: U32) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case Con{T.Touch{w, b, j}, rest}:
      Bool.or(Bool.and(w, Bool.and(U32.is_eq(b, 1), U32.is_eq(j, i))), Writes(rest, i))

def Says(+l: Nat) -> T.Touches():
  T.Code.touches(G.Group.slice(G.Echo()), U32.from_nat(l), 0, 0, Vs(l), Bs())

def writes() -> Gc.And({Writes(Says(1n), 2002) == True{} : Bool}, {Writes(Says(2n), 2002) == True{} : Bool}):
  ({==}, {==})

def Zs(+l: Nat) -> Zo.Zones():
  D.Zones(l, C.Row(Pc.Record(Pc.Notes{Nil{}, [1000n], Pc.Echoes(64n, Bs(), 8n, 7), Nil{}, Nil{}}, True{}, 1000n), 1, 2000n))

def both() -> Gc.And({Zo.Zones.have(Zs(2n), T.Touch{True{}, 1, 2002}) == True{} : Bool}, {Zo.Zones.have(Zs(1n), T.Touch{True{}, 1, 2002}) == False{} : Bool}):
  ({==}, {==})
