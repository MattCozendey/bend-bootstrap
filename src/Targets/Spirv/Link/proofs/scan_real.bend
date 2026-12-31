# A state that meets the premises of Scan.means
# ==============================================
#
# Two cells of a list, at 2 and at 4, and the word 6 that points to the list. The first cell goes to 7; its last word comes next, and takes
# the second cell to 9; then the scan goes on at 7, and passes a pointer to 9, which has moved already.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ../../Model/shared/memory.bend as Mm
import ../../Model/shared/shared/tree.bend as Tr
import ../../Code/impl.bend as Cd
import ./rel.bend as Re
import ./slide_real.bend as Re2
import ./scan_spec.bend as Sp
import ./scan_means.bend as Sm

def Words() -> List<&2, Nt.Wd>:
  [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.nil{}, Re2.Pointer(4n), Nt.Wd.nil{}, Nt.Wd.nil{}, Re2.Pointer(2n)]

def Memory() -> Mm.Buffers:
  Mm.Buffers.with(Mm.Buffers{Tr.Tree.none{}}, 1, Re2.Written(Words(), 0, Mm.Buffer{16384, Tr.Tree.none{}, Tr.Tree.none{}}))

def Start() -> S.Pass:
  S.Pass{Words(), 7n, 6n, False{}}

def good() -> Sp.Good(Re2.Numbers(), 1n, Words(), Memory()):
  (((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.num{0n})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(4n))), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(4n))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Nt.Wd.nil{})), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    ((Re.Lo(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(2n))), (Re.Hi(Re2.Numbers(), Cd.Wd.ref(Re2.Pointer(2n))), ((({==}, Unit{}), ({==}, {==})), ({==}, {==})))),
    Unit{}))))))), ({==}, {==}))

def fine() -> S.Fine(8n, Start(), 2n, 6n, 16n):
  (Inr{(Nt.Cell.con{}, (True{}, (2n, (False{}, ({==}, Inr{(({==}, {==}), Inr{(2n, (({==}, {==}), ({==}, ({==}, ({==}, {==})))))})})))))},
    (Inr{(Nt.Cell.con{}, (True{}, (4n, (False{}, ({==}, Inr{(({==}, {==}), Inr{(2n, (({==}, {==}), ({==}, ({==}, ({==}, {==})))))})})))))},
    (Inl{{==}},
    (Inl{{==}},
    (Inr{(Nt.Cell.con{}, (True{}, (9n, (False{}, ({==}, Inl{({==}, Inr{{==}})})))))},
    (Inl{{==}},
    (Inl{{==}},
    Unit{})))))))

# where 8 steps end
def after() -> {S.Pass.steps(8n, Start(), 2n, 6n) ==
  S.Pass{[Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.fwd{7n}, Re2.Pointer(4n), Nt.Wd.fwd{9n}, Nt.Wd.nil{}, Re2.Pointer(7n), Nt.Wd.nil{}, Re2.Pointer(9n), Nt.Wd.nil{}, Nt.Wd.nil{}], 11n, 11n, False{}} : S.Pass}:
  {==}

def real() -> Sm.Goes(Re2.Numbers(), 1n, 8n, Start(), Memory(), 2n, 6n, 6n, 16n):
  Sm.means()(Re2.Numbers(), 8n, 1n, Start(), Memory(), 2n, 6n, 6n, 16n, good(), {==}, {==}, {==}, {==}, (({==}, {==}), ({==}, Unit{})), fine())
