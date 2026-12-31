# The laws of ./lanes_jumps.bend speak of states that there are
# =============================================================
#
# The slice of the lane 1 of 4, whose frames have 8 words of 64 bits: its links start at the word 384 of control.

import Base
import ../../../../Shared/proofs/num.bend as N
import ../../../../Shared/proofs/nums.bend as Nu
import ../../../../Compiler/Runtime/proofs/gc_spec.bend as Gc
import ../../Model/shared/shared/tree.bend as Tr
import ../../Model/shared/memory.bend as Mm
import ../../Shader/proofs/meaning.bend as Me
import ../../Shader/proofs/shader.bend as Sd
import ../../Machine/group.bend as G
import ../../Machine/proofs/lets.bend as Le
import ../../Link/proofs/state.bend as Ls
import ./lanes_state.bend as S
import ./lanes_jumps.bend as J

def Rel() -> U32:
  384

type Spot is Data:
  Spot{i: U32, x: U32}

# a buffer of n words with these, and 0 in all others
def Words(xs: List<&2, Spot>) -> Tr.Tree<Word(32n)>:
  match xs:
    case Nil{}:
      Tr.Tree.none{}
    case Con{Spot{i, x}, rest}:
      Tr.Tree.set(Word(32n), Words(rest), i, Me.Word.of(x))

def Buffers(+control: List<&2, Spot>, +cells: List<&2, Spot>) -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Mm.Buffer{1572864, Words(cells), Tr.Tree.none{}}), 0, Mm.Buffer{4096, Words(control), Tr.Tree.none{}})

def Vars(us: Le.Sets()) -> List<&2, U32>:
  Le.Puts(us, Sd.Zeros(87n))

# Say
# ---
# The own work of the lane has its record at the word 1000 of the memory, in the first dispatch of an even bank.

def Say.vars() -> List<&2, U32>:
  Vars([Le.Known{G.Rel(), Rel()}, Le.Known{G.Bank(), 0}])

def Say.buffers() -> Mm.Buffers:
  Buffers([Spot{U32.add(Rel(), G.At.own()), 8000}], Nil{})

def say() -> Gc.And(S.Vars.has(Say.vars(), G.Rel(), J.Link.word(8n, 0)), Gc.And(S.Vars.has(Say.vars(), G.Bank(), 0), Gc.And(S.Link.is(Say.buffers(), 8n, G.At.own(), S.Bytes(U32.to_nat(1000))),
  Gc.And({N.fits(Nu.n32(), Nat.mul(8n, U32.to_nat(1000))) == True{} : Bool}, Gc.And(J.Read.some(Say.buffers(), 1, U32.add(Ls.At(U32.to_nat(1000)), U32.add(2, J.Other(0)))),
    Gc.And(J.Read.some(Say.buffers(), 0, J.Link.word(8n, G.At.echo())), Gc.And(J.Read.some(Say.buffers(), 0, J.Link.word(8n, U32.inc(G.At.echo()))), J.Read.some(Say.buffers(), 0, J.Link.word(8n, 17))))))))):
  ({==}, ({==}, ({==}, ({==}, ((0, {==}), ((0, {==}), ((0, {==}), (0, {==}))))))))
