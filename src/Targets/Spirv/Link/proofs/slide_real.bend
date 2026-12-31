# A state that meets the premises of Slide.means
# ==============================================
#
# Seven words in a page. The words 2 and 3 are a gap, and the three words behind it go down by two: a pointer to the word 5, which
# follows the words, a pointer below them, which stays, and an empty list.

import Base
import ../../../../Shared/proofs/kit.bend as K
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../shared/place.bend as Pl
import ../../../shared/label.bend as Lb
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Shader/proofs/meaning.bend as Me
import ../../Machine/proofs/bulk_spec.bend as B
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./slide_spec.bend as Ss
import ./slide_means.bend as Sm

def Pointer(a: Nat) -> Nt.Wd:
  Nt.Wd.ptr{Nt.Cell.con{}, True{}, a, False{}}

def Words() -> List<&2, Nt.Wd>:
  [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.nil{}, Nt.Wd.nil{}, Pointer(5n), Pointer(1n), Nt.Wd.nil{}]

def Numbers() -> Re.Nums:
  Re.Nums{Pl.Places.none(), Lb.Labels.none(), Nil{}}

# the halves of the words ws from the word i of the buffer on
def Written(ws: List<&2, Nt.Wd>, +i: U32, d: Mm.Buffer) -> Mm.Buffer:
  match ws:
    case Nil{}:
      d
    case Con{+w, rest}:
      Written(rest, U32.add(i, 2), Mm.Buffer.with_word(Mm.Buffer.with_word(d, i, Me.Word.of(Re.Lo(Numbers(), Cd.Wd.ref(w)))), U32.add(i, 1), Me.Word.of(Re.Hi(Numbers(), Cd.Wd.ref(w)))))

def Memory() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Written(Words(), 0, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}))

def cells() -> Ss.Cells(Numbers(), Words(), Memory()):
  ((Re.Lo(Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Numbers(), Cd.Wd.ref(Pointer(5n))), (Re.Hi(Numbers(), Cd.Wd.ref(Pointer(5n))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Numbers(), Cd.Wd.ref(Pointer(1n))), (Re.Hi(Numbers(), Cd.Wd.ref(Pointer(1n))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    Unit{})))))))

def room() -> Ss.Room(Memory(), 1n, 7n, Words()):
  ({==}, ({==}, ({==}, {==})))

def asks() -> Ss.Asks(3n, Words(), 4n):
  ((True{}, {==}), ((True{}, {==}), ((False{}, {==}), Unit{})))

# what a turn of 8 steps leaves
def after() -> {Ss.Down(3n, 2n, 2n, 7n, Words(), 4n, 2n) == [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Pointer(3n), Pointer(1n), Nt.Wd.nil{}, Pointer(1n), Nt.Wd.nil{}] : List<&2, Nt.Wd>}:
  {==}

def real() -> Sm.End(Numbers(), 8n, 3n, Words(), Memory(), 4n, 2n, 2n, 7n):
  Sm.means()(Numbers(), 8n, 3n, 1n, Words(), Memory(), 4n, 2n, 2n, 7n, cells(), room(), {==}, {==}, {==}, {==}, asks())
