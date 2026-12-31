# A scan with 8 steps
# ===================
#
# Two cells of a list, at 2 and at 4, and the word 6 that points to the list. The first cell goes to 7; its last word comes next, and takes
# the second cell to 9; then the scan goes on at 7, and passes a pointer to 9, which has moved already.

import Base
import ../../../../Compiler/Native/impl.bend as Nt
import ../../../../Compiler/Runtime/proofs/scan_steps.bend as S
import ./slide_real.bend as Re2

def Words() -> List<&2, Nt.Wd>:
  [Nt.Wd.num{0n}, Nt.Wd.num{0n}, Nt.Wd.nil{}, Re2.Pointer(4n), Nt.Wd.nil{}, Nt.Wd.nil{}, Re2.Pointer(2n)]

def Start() -> S.Pass:
  S.Pass{Words(), 7n, 6n, False{}}

def fine() -> S.Fine(8n, Start(), 2n, 6n, 16n):
  (Inr{(Nt.Cell.con{}, (True{}, (2n, (False{}, ({==}, Inr{(({==}, {==}), Inr{(2n, (({==}, {==}), ({==}, ({==}, ({==}, {==})))))})})))))},
    (Inr{(Nt.Cell.con{}, (True{}, (4n, (False{}, ({==}, Inr{(({==}, {==}), Inr{(2n, (({==}, {==}), ({==}, ({==}, ({==}, {==})))))})})))))},
    (Inl{{==}},
    (Inl{{==}},
    (Inr{(Nt.Cell.con{}, (True{}, (9n, (False{}, ({==}, Inl{({==}, Inr{{==}})})))))},
    (Inl{{==}},
    (Inl{{==}},
    Unit{})))))))
