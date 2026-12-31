import Base
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../../../Compiler/Runtime/proofs/gc_heap.bend as Hp
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Link/proofs/state.bend as Ls
import ../../Machine/proofs/lets.bend as Le
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J
import ./lanes_steps.bend as T

# What a lane tells others in a record: the statement
# ===================================================
#
# UNFINISHED: a statement, no proof. For "the rest of the state stays": the words that are not of the lane, and yet change in a turn after which it has another task. All of them are flags in the bank of the next dispatch, so
# nobody reads them in this one.
#
#   kind                          records                                                              links of the lane that are new too
#   lates                         none: the ready bit of the entry is set, and Drop tells nothing then
#   gets, by the ready bit        none
#   gets, by the word 2; none     the last entry
#   alone                         none                                                                 At.solo, and the phase of the last entry (65 + 2 * i)
#   fails                         the own work, and each entry on a board (before Fc) without a result  17, 104 and 105, by Save.code
#
# An entry that Late or a failure cuts off is not told of when it is not in this table: its record keeps its flags, and nobody asks for its value.

type Told is Data:
  # the lane will never give the value of its own work
  Told.own{id: Nat}
  # nobody needs the value of this offer of the lane
  Told.entry{id: Nat}

# b: the bank of this dispatch
def Told.word(k: Told, +b: U32) -> U32:
  match k:
    case Told.own{+id}:
      U32.add(Ls.At(id), U32.add(2, J.Other(b)))
    case Told.entry{+id}:
      U32.add(Ls.At(id), U32.add(9, J.Other(b)))

# the word was x and is y. The own work had no value yet
def Told.goes(k: Told, +x: U32, +y: U32) -> Data:
  match k:
    case Told.own{_}:
      Gc.And({U32.is_eq(x, 2) == False{} : Bool}, {y == 3 : U32})
    case Told.entry{_}:
      {y == 1 : U32}

def Words(ks: List<&2, Told>, +b: U32) -> List<&2, U32>:
  match ks:
    case Nil{}:
      Nil{}
    case Con{k, rest}:
      Con{Told.word(k, b), Words(rest, b)}

def Each(ks: List<&2, Told>, +b: U32, +u: Mm.Buffers, +w: Mm.Buffers) -> Data:
  match ks:
    case Nil{}:
      Unit
    case Con{+k, rest}:
      Gc.And(Hp.Ex(U32, x => Hp.Ex(U32, y => Gc.And({Me.Read(u, 1, Told.word(k, b)) == Some{x} : Maybe<&2, U32>}, Gc.And({Me.Read(w, 1, Told.word(k, b)) == Some{y} : Maybe<&2, U32>}, Told.goes(k, x, y))))), Each(rest, b, u, w))

# STATEMENT. From u to w the lane told ks, and no other word of any note is new. ps: the notes of the state
def Tells(+ks: List<&2, Told>, +ps: List<&2, Gc.Spot>, +b: U32, +u: Mm.Buffers, +w: Mm.Buffers) -> Type:
  Each(ks, b, u, w) & (@+a: Nat -> @+n: Nat -> Gc.Spots.has(ps, a, n) -> @+i: Nat -> Gc.Le(1n+i, Nat.double(n)) -> Le.Yes(T.Miss(Words(ks, b), U32.add(Ls.At(a), U32.from_nat(i)))) ->
    {Me.Read(w, 1, U32.add(Ls.At(a), U32.from_nat(i))) == Me.Read(u, 1, U32.add(Ls.At(a), U32.from_nat(i))) : Maybe<&2, U32>})
