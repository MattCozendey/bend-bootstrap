import Base
import ../../../../Shared/proofs/u32_group.bend as Gr
import ../../Model/shared/memory.bend as Mm
import ./assign.bend as A
import ./board_text.bend as Bt
import ./board_case.bend as Ca
import ./board_case_run.bend as Cr
import ./takes_text.bend as T
import ./takes_run.bend as R

# Work.start on the board of ./board_case.bend
# ============================================

# the lane 3 is free and takes an offer
def last() -> T.Enters(Ca.After(3n), Ca.Memory(), Ca.Two(), 3n, True{}, Ca.Words()):
  R.works()(Ca.After(3n))(Ca.Memory())(Ca.Memory())(Ca.Two())(3n)(True{})(7)(Ca.Words())(1n)(0)(458753)({==})({==})({==})({==})(Ca.knows.after(3n, {==}))(Ca.read(3n, {==}))({==})({==})(Ca.shown())({==})({==})

# the lane 0 marks its two offers and takes none
def first() -> T.Stays(Ca.After(0n), Ca.Memory(), Cr.Given(), 0n, 1n, Ca.Words()):
  R.works()(Ca.After(0n))(Ca.Memory())(Cr.Given())(Ca.Two())(0n)(True{})(7)(Ca.Words())(1n)(0)(458760)({==})({==})({==})({==})(Ca.knows.after(0n, {==}))(Ca.read(0n, {==}))({==})({==})(Ca.shown())({==})({==})
